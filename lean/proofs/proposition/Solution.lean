import Mathlib
import Target

open PowerSeries Finset


def AgreesOne (m : ℕ) (g : ℤ⟦X⟧) : Prop :=
  coeff 0 g = 1 ∧ ∀ k, 1 ≤ k → k ≤ m → coeff k g = 0

lemma coeff_mul_of_agreesOne {m : ℕ} {p g : ℤ⟦X⟧} (hg : AgreesOne m g) :
    coeff m (p * g) = coeff m p := by
  rw [coeff_mul]
  rw [Finset.sum_eq_single (m, 0)]
  · simp [hg.1]
  · intro x hx hne
    have hsum : x.1 + x.2 = m := HasAntidiagonal.mem_antidiagonal.mp hx
    have hx2 : x.2 ≠ 0 := by
      intro h0; apply hne; ext <;> [omega; exact h0]
    rw [hg.2 x.2 (Nat.one_le_iff_ne_zero.mpr hx2) (by omega), mul_zero]
  · intro h; exfalso; exact h (HasAntidiagonal.mem_antidiagonal.mpr (add_zero m))

lemma agreesOne_mul {m : ℕ} {g h : ℤ⟦X⟧} (hg : AgreesOne m g) (hh : AgreesOne m h) :
    AgreesOne m (g * h) := by
  refine ⟨?_, ?_⟩
  · rw [coeff_zero_eq_constantCoeff, map_mul, ← coeff_zero_eq_constantCoeff, hg.1, hh.1, mul_one]
  · intro k hk1 hkm
    rw [coeff_mul]
    apply Finset.sum_eq_zero
    intro x hx
    have hsum : x.1 + x.2 = k := HasAntidiagonal.mem_antidiagonal.mp hx
    by_cases hx1 : x.1 = 0
    · have hx2 : x.2 = k := by omega
      rw [hx2, hh.2 k hk1 hkm, mul_zero]
    · rw [hg.2 x.1 (Nat.one_le_iff_ne_zero.mpr hx1) (by omega), zero_mul]

lemma agreesOne_finset_prod {m : ℕ} {ι : Type*} {s : Finset ι} {g : ι → ℤ⟦X⟧}
    (hg : ∀ i ∈ s, AgreesOne m (g i)) : AgreesOne m (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨by simp, fun k hk1 _ => by simp [coeff_one, Nat.ne_of_gt hk1]⟩
  | insert a t hat ih =>
    rw [Finset.prod_insert hat]
    exact agreesOne_mul (hg a (Finset.mem_insert_self a t))
      (ih (fun i hi => hg i (Finset.mem_insert_of_mem hi)))

noncomputable def infProd (g : ℕ → ℤ⟦X⟧) : ℤ⟦X⟧ :=
  PowerSeries.mk fun m => coeff m (∏ j ∈ Finset.range m, g j)

lemma coeff_infProd_eq_range {g : ℕ → ℤ⟦X⟧} (hg : ∀ j, AgreesOne j (g j))
    {m N : ℕ} (hN : m ≤ N) :
    coeff m (infProd g) = coeff m (∏ j ∈ Finset.range N, g j) := by
  induction N, hN using Nat.le_induction with
  | base => simp [infProd]
  | succ k hk ih =>
    rw [ih, Finset.prod_range_succ]
    have hag : AgreesOne m (g k) :=
      ⟨(hg k).1, fun r hr1 hrm => (hg k).2 r hr1 (le_trans hrm hk)⟩
    exact (coeff_mul_of_agreesOne hag).symm

lemma coeff_infProd_eq_finset {g : ℕ → ℤ⟦X⟧} (hg : ∀ j, AgreesOne j (g j))
    {m : ℕ} {s : Finset ℕ} (hs : Finset.range m ⊆ s) :
    coeff m (infProd g) = coeff m (∏ j ∈ s, g j) := by
  have hdisj : Disjoint (Finset.range m) (s \ Finset.range m) := disjoint_sdiff
  have hunion : Finset.range m ∪ (s \ Finset.range m) = s := Finset.union_sdiff_of_subset hs
  rw [← hunion, Finset.prod_union hdisj]
  have hrest : AgreesOne m (∏ j ∈ s \ Finset.range m, g j) := by
    apply agreesOne_finset_prod
    intro j hj
    have hjm : m ≤ j := by
      have := (Finset.mem_sdiff.mp hj).2
      simp [Finset.mem_range] at this; exact this
    exact ⟨(hg j).1, fun r hr1 hrm => (hg j).2 r hr1 (le_trans hrm hjm)⟩
  rw [coeff_mul_of_agreesOne hrest]; simp [infProd]

noncomputable def f (d : ℕ) : ℤ⟦X⟧ :=
  infProd (fun j => 1 - X ^ (d * (j + 1)))

lemma agreesOne_one_sub_X_pow {d j : ℕ} (hd : 1 ≤ d) :
    AgreesOne j (1 - (X : ℤ⟦X⟧) ^ (d * (j + 1))) := by
  have hpos : j < d * (j + 1) := by nlinarith
  refine ⟨by simp [Nat.ne_of_gt (by omega : 0 < d * (j + 1))], fun k hk1 hkj => ?_⟩
  simp [coeff_one, coeff_X_pow, Nat.ne_of_gt hk1, Nat.ne_of_lt (by omega : k < d * (j + 1))]

lemma agreesOne_one_add_smul_X_pow {e j : ℕ} {s : ℤ} (he : j < e) :
    AgreesOne j (1 + s • (X : ℤ⟦X⟧) ^ e) := by
  refine ⟨by simp [Nat.ne_of_gt (by omega : 0 < e)], fun k hk1 hkj => ?_⟩
  simp [coeff_one, coeff_X_pow, Nat.ne_of_gt hk1, Nat.ne_of_lt (by omega : k < e)]

lemma infProd_mul {g h : ℕ → ℤ⟦X⟧}
    (hg : ∀ j, AgreesOne j (g j)) (hh : ∀ j, AgreesOne j (h j)) :
    infProd g * infProd h = infProd (fun j => g j * h j) := by
  ext m
  have hgh : ∀ j, AgreesOne j (g j * h j) := fun j => agreesOne_mul (hg j) (hh j)
  rw [coeff_infProd_eq_range hgh (le_refl m), Finset.prod_mul_distrib, coeff_mul, coeff_mul]
  apply Finset.sum_congr rfl; intro x hx
  have hsum : x.1 + x.2 = m := HasAntidiagonal.mem_antidiagonal.mp hx
  rw [coeff_infProd_eq_range hg (by omega : x.1 ≤ m), coeff_infProd_eq_range hh (by omega : x.2 ≤ m)]

lemma constantCoeff_f {d : ℕ} (hd : 1 ≤ d) : constantCoeff (f d) = 1 := by
  rw [← coeff_zero_eq_constantCoeff, f, coeff_infProd_eq_range (fun j => agreesOne_one_sub_X_pow hd) (le_refl 0)]
  simp

noncomputable def pdSeries : ℤ⟦X⟧ :=
  Nat.Partition.genFun (fun _ c => (c : ℤ))

lemma card_markedPartition (m : ℕ) :
    (Nat.card (YaqubiMirzavaziri64bFirst.MarkedPartition m) : ℤ) = coeff m pdSeries := by
  unfold pdSeries YaqubiMirzavaziri64bFirst.MarkedPartition
  rw [Nat.Partition.coeff_genFun]
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma, Nat.cast_sum]
  apply Finset.sum_congr rfl; intro p _
  rw [Fintype.card_pi, Nat.cast_prod]
  simp only [Fintype.card_fin]
  rw [Finsupp.prod]
  have hsupp : p.parts.toFinsupp.support = p.parts.toFinset := by
    ext i; simp [Multiset.mem_toFinset]
  rw [hsupp]
  trans (∏ i : p.parts.toFinset, (p.parts.count i.1 : ℤ))
  · rfl
  · rw [Finset.prod_coe_sort p.parts.toFinset (fun i => (p.parts.count i : ℤ))]; rfl

lemma card_markedTuple (k m : ℕ) :
    (YaqubiMirzavaziri64bFirst.A k m : ℤ) = coeff m (pdSeries ^ k) := by
  unfold YaqubiMirzavaziri64bFirst.A YaqubiMirzavaziri64bFirst.MarkedTuple
  classical
  let _ : ∀ n, Fintype (YaqubiMirzavaziri64bFirst.MarkedPartition n) := fun n => by
    unfold YaqubiMirzavaziri64bFirst.MarkedPartition; infer_instance
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma, Nat.cast_sum]
  rw [PowerSeries.coeff_pow]
  have hcard : ∀ s : (Finset.range k).finsuppAntidiag m,
      (Fintype.card ((i : Finset.range k) → YaqubiMirzavaziri64bFirst.MarkedPartition (s.1 i.1)) : ℤ) =
      ∏ i ∈ Finset.range k, coeff (s.1 i) pdSeries := by
    intro s
    rw [Fintype.card_pi, Nat.cast_prod]
    trans (∏ i : Finset.range k, coeff (s.1 i.1) pdSeries)
    · apply Finset.prod_congr rfl; intro i _
      rw [← Nat.card_eq_fintype_card, card_markedPartition]
    · exact Finset.prod_coe_sort (Finset.range k) (fun i => coeff (s.1 i) pdSeries)
  trans (∑ s : (Finset.range k).finsuppAntidiag m, ∏ i ∈ Finset.range k, coeff (s.1 i) pdSeries)
  · apply Finset.sum_congr rfl; intro s _; exact hcard s
  · exact Finset.sum_coe_sort ((Finset.range k).finsuppAntidiag m) (fun s => ∏ i ∈ Finset.range k, coeff (s i) pdSeries)

noncomputable def pdFactor (i : ℕ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun m => if (i + 1) ∣ m then if m = 0 then 1 else ((m / (i + 1) : ℕ) : ℤ) else 0

lemma agreesOne_pdFactor (i : ℕ) : AgreesOne i (pdFactor i) := by
  refine ⟨by simp [pdFactor], fun k hk1 hki => ?_⟩
  simp only [pdFactor, coeff_mk]
  have hndvd : ¬ (i + 1 ∣ k) := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  simp [hndvd]

lemma pdFactor_mul_poly (i : ℕ) :
    pdFactor i * (1 - X ^ (i + 1)) * (1 - X ^ (2 * (i + 1))) * (1 - X ^ (3 * (i + 1))) =
      1 - X ^ (6 * (i + 1)) := by
  set d := i + 1
  have hd : 1 ≤ d := Nat.succ_pos i
  -- Prove pdFactor i * (1 - X^d) = 1 - X^d + (∑_{c>=1} X^(c*d))
  -- Even cleaner: prove (pdFactor i) * (1 - X^d)^2 = 1 - X^d + X^(2*d) directly by coeff_mul_X_pow'
  have h1 : pdFactor i * (1 - X ^ d) * (1 - X ^ d) = 1 - X ^ d + X ^ (2 * d) := by
    have hY : (1 - (X : ℤ⟦X⟧) ^ d) * (1 - X ^ d) = 1 - (2 : ℤ) • X ^ d + X ^ (2 * d) := by
      have e2 : (X : ℤ⟦X⟧) ^ (2 * d) = (X ^ d) ^ 2 := by rw [← pow_mul, mul_comm]
      rw [e2, zsmul_eq_mul]; push_cast; ring
    rw [mul_assoc, hY]
    ext m
    rw [mul_add, mul_sub, mul_one, mul_smul_comm, map_add, map_sub, map_add, map_sub,
        map_zsmul, coeff_mul_X_pow', coeff_mul_X_pow', coeff_one, coeff_X_pow, coeff_X_pow]
    have hpd : ∀ k, coeff k (pdFactor i) = if d ∣ k then if k = 0 then 1 else ((k / d : ℕ) : ℤ) else 0 := by
      intro k; simp [pdFactor, d]
    rw [hpd m]
    by_cases hm : d ∣ m
    · rcases hm with ⟨c, rfl⟩
      rcases c with _ | _ | c
      · simp [hd, Nat.ne_of_gt hd, Nat.ne_of_gt (by omega : 0 < 2 * d), Nat.not_le.mpr (by omega : 0 < d),
              Nat.not_le.mpr (by omega : 0 < 2 * d)]
      · rw [zero_add, mul_one]
        simp only [dvd_refl, ↓reduceIte, Nat.ne_of_gt hd, Nat.div_self hd, Nat.cast_one,
                   le_refl, Nat.sub_self, hpd, dvd_zero, zsmul_eq_mul, mul_one]
        rw [if_neg (by omega : ¬ 2 * d ≤ d), if_neg (by omega : d ≠ 2 * d)]; ring
      · have hle1 : d ≤ d * (c + 2) := by nlinarith
        have hle2 : 2 * d ≤ d * (c + 2) := by nlinarith
        have hsub1 : d * (c + 2) - d = d * (c + 1) := by
          rw [mul_add, mul_two, ← add_assoc, Nat.add_sub_cancel]; ring
        have hsub2 : d * (c + 2) - 2 * d = d * c := by
          rw [mul_add, mul_comm d 2, Nat.add_sub_cancel]
        rw [if_pos (dvd_mul_right d _), if_neg (by nlinarith : d * (c + 2) ≠ 0),
            Nat.mul_div_right _ hd, if_pos hle1, if_pos hle2, hsub1, hsub2, hpd, hpd,
            if_pos (dvd_mul_right d _), if_pos (dvd_mul_right d _),
            if_neg (by nlinarith : d * (c + 1) ≠ 0), Nat.mul_div_right _ hd,
            if_neg (by nlinarith : d * (c + 2) ≠ 0), if_neg (by nlinarith : d * (c + 2) ≠ d)]
        rcases c with _ | c
        · simp [mul_comm d 2]
        · rw [if_neg (by nlinarith : d * (c + 1) ≠ 0), Nat.mul_div_right _ hd,
              if_neg (by nlinarith : d * (c + 1 + 2) ≠ 2 * d)]
          simp [zsmul_eq_mul]; push_cast; ring
    · have hne0 : m ≠ 0 := by intro h; subst h; exact hm (dvd_zero d)
      have hne1 : m ≠ d := by intro h; subst h; exact hm (dvd_refl d)
      have hne2 : m ≠ 2 * d := by intro h; subst h; exact hm ⟨2, by ring⟩
      rw [if_neg hm, if_neg hne0, if_neg hne1, if_neg hne2]
      have hnd1 : ∀ hle : d ≤ m, ¬ (d ∣ m - d) := by
        intro hle ⟨c, hc⟩; exact hm ⟨c + 1, by rw [mul_add, mul_one, ← hc, Nat.sub_add_cancel hle]⟩
      have hnd2 : ∀ hle : 2 * d ≤ m, ¬ (d ∣ m - 2 * d) := by
        intro hle ⟨c, hc⟩; exact hm ⟨c + 2, by rw [mul_add, mul_comm d 2, ← hc, Nat.sub_add_cancel hle]⟩
      split_ifs with h1 h2 h3
      · rw [hpd, if_neg (hnd1 h1), hpd, if_neg (hnd2 h2)]; ring
      · rw [hpd, if_neg (hnd1 h1)]; ring
      · rw [hpd, if_neg (hnd2 h3)]; ring
      · ring
  have h2 : (1 - (X : ℤ⟦X⟧) ^ (2 * d)) = (1 - X ^ d) * (1 + X ^ d) := by
    have : (X : ℤ⟦X⟧) ^ (2 * d) = (X ^ d) ^ 2 := by rw [← pow_mul, mul_comm]
    rw [this]; ring
  have h3 : (1 - (X : ℤ⟦X⟧) ^ d + X ^ (2 * d)) * (1 + X ^ d) * (1 - X ^ (3 * d)) = 1 - X ^ (6 * d) := by
    have e2 : (X : ℤ⟦X⟧) ^ (2 * d) = (X ^ d) ^ 2 := by rw [← pow_mul, mul_comm]
    have e3 : (X : ℤ⟦X⟧) ^ (3 * d) = (X ^ d) ^ 3 := by rw [← pow_mul, mul_comm]
    have e6 : (X : ℤ⟦X⟧) ^ (6 * d) = (X ^ d) ^ 6 := by rw [← pow_mul, mul_comm]
    rw [e2, e3, e6]; ring
  calc pdFactor i * (1 - X ^ d) * (1 - X ^ (2 * d)) * (1 - X ^ (3 * d))
      = (pdFactor i * (1 - X ^ d) * (1 - X ^ d)) * (1 + X ^ d) * (1 - X ^ (3 * d)) := by rw [h2]; ring
    _ = 1 - X ^ (6 * d) := by rw [h1, h3]

lemma pdSeries_eq_infProd : pdSeries = infProd pdFactor := by
  let : TopologicalSpace (ℤ⟦X⟧) := PowerSeries.WithPiTopology.instTopologicalSpace ℤ
  ext m
  have hprod := Nat.Partition.hasProd_genFun (R := ℤ) (fun _ c => (c : ℤ))
  rw [HasProd, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto] at hprod
  have hm := hprod m
  have hfac : ∀ i, (1 : ℤ⟦X⟧) + ∑' j, ((j + 1 : ℕ) : ℤ) • X ^ ((i + 1) * (j + 1)) = pdFactor i := by
    intro i; ext k
    have hs := Nat.Partition.summable_genFun_term' (R := ℤ) (fun _ c => (c : ℤ)) (show i + 1 ≠ 0 by omega)
    have htsum : coeff k (∑' j : ℕ, ((j + 1 : ℕ) : ℤ) • (X : ℤ⟦X⟧) ^ ((i + 1) * (j + 1))) =
        ∑' j : ℕ, coeff k (((j + 1 : ℕ) : ℤ) • (X : ℤ⟦X⟧) ^ ((i + 1) * (j + 1))) :=
      (hs.hasSum.map (coeff k).toAddMonoidHom (PowerSeries.WithPiTopology.continuous_coeff ℤ k)).tsum_eq.symm
    rw [map_add, htsum]
    simp only [coeff_one, pdFactor, coeff_mk, map_zsmul, coeff_X_pow]
    by_cases hk0 : k = 0
    · subst hk0
      simp [Nat.mul_ne_zero (Nat.succ_ne_zero i) (Nat.succ_ne_zero _)]
    · simp only [hk0, ↓reduceIte, zero_add]
      by_cases hd : i + 1 ∣ k
      · rcases hd with ⟨c, rfl⟩
        have hc0 : c ≠ 0 := by intro h; subst h; simp at hk0
        rw [tsum_eq_single (c - 1)]
        · have hc : c - 1 + 1 = c := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hc0)
          simp [hc, Nat.mul_div_right _ (Nat.succ_pos i)]
        · intro b hb
          have hne : (i + 1) * c ≠ (i + 1) * (b + 1) := by
            intro h; apply hb; have := mul_left_cancel₀ (Nat.succ_ne_zero i) h; omega
          simp [hne]
      · simp [hd, show ∀ j : ℕ, k ≠ (i + 1) * (j + 1) from fun j h => hd ⟨j + 1, h⟩]
  have hm' : Filter.Tendsto (fun s : Finset ℕ => coeff m (∏ b ∈ s, pdFactor b)) (SummationFilter.unconditional ℕ).filter (nhds (coeff m pdSeries)) := by
    convert hm using 2 with s
    · congr 1; exact Finset.prod_congr rfl fun b _ => (hfac b).symm
    · rfl
  have hev : ∀ᶠ s in Filter.atTop, coeff m (∏ i ∈ s, pdFactor i) = coeff m (infProd pdFactor) := by
    filter_upwards [Filter.eventually_ge_atTop (Finset.range m)] with s hs
    exact (coeff_infProd_eq_finset agreesOne_pdFactor hs).symm
  exact tendsto_nhds_unique hm' (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))

theorem pdSeries_mul_f123 : pdSeries * f 1 * f 2 * f 3 = f 6 := by
  rw [pdSeries_eq_infProd, f, f, f, f]
  have h1 := fun j => agreesOne_one_sub_X_pow (d := 1) (j := j) (by omega)
  have h2 := fun j => agreesOne_one_sub_X_pow (d := 2) (j := j) (by omega)
  have h3 := fun j => agreesOne_one_sub_X_pow (d := 3) (j := j) (by omega)
  rw [infProd_mul agreesOne_pdFactor h1]
  rw [infProd_mul (fun j => agreesOne_mul (agreesOne_pdFactor j) (h1 j)) h2]
  rw [infProd_mul (fun j => agreesOne_mul (agreesOne_mul (agreesOne_pdFactor j) (h1 j)) (h2 j)) h3]
  congr 1; funext j; simpa [one_mul] using pdFactor_mul_poly j



/-! Section 2: Elementary Jacobi Triple Product -/

noncomputable def qProd (d : ℕ) (n : ℕ) : ℤ⟦X⟧ :=
  ∏ k ∈ Finset.range n, (1 - X ^ (d * (k + 1)))

lemma qProd_zero (d : ℕ) : qProd d 0 = 1 := by simp [qProd]

lemma qProd_succ (d n : ℕ) : qProd d (n + 1) = qProd d n * (1 - X ^ (d * (n + 1))) := by
  simp [qProd, Finset.prod_range_succ]

lemma constantCoeff_qProd (d n : ℕ) (hd : 0 < d) : constantCoeff (qProd d n) = 1 := by
  induction n with
  | zero => simp [qProd_zero]
  | succ n ih =>
    rw [qProd_succ, map_mul, ih, one_mul, map_sub, map_one, map_pow, constantCoeff_X,
      zero_pow (Nat.mul_ne_zero (by omega) (by omega)), sub_zero]

lemma qProd_ne_zero (d n : ℕ) (hd : 0 < d) : qProd d n ≠ 0 := by
  intro h; have := congrArg constantCoeff h; rw [constantCoeff_qProd d n hd, map_zero] at this
  exact one_ne_zero this

lemma f_ne_zero (d : ℕ) (hd : 1 ≤ d) : f d ≠ 0 := by
  intro h; have := congrArg constantCoeff h; rw [constantCoeff_f hd, map_zero] at this
  exact one_ne_zero this

lemma coeff_qProd_eq_f (d n m : ℕ) (hd : 0 < d) (hm : m < d * (n + 1)) :
    coeff m (qProd d n) = coeff m (f d) := by
  rw [f, coeff_infProd_eq_range (fun j => agreesOne_one_sub_X_pow (d := d) (j := j) hd) (by omega : m ≤ n + m)]
  have hsub : ∀ j, n ≤ j → AgreesOne m (1 - (X : ℤ⟦X⟧) ^ (d * (j + 1))) := by
    intro j hj
    have hlt : m < d * (j + 1) := lt_of_lt_of_le hm (Nat.mul_le_mul_left d (by omega))
    refine ⟨by simp [Nat.ne_of_gt (by omega : 0 < d * (j + 1))], fun k hk1 hk2 => ?_⟩
    simp [coeff_one, coeff_X_pow, Nat.ne_of_gt hk1, Nat.ne_of_lt (by omega : k < d * (j + 1))]
  have hsplit : Finset.range (n + m) = Finset.range n ∪ (Finset.range (n + m) \ Finset.range n) := by
    ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_range]; omega
  rw [hsplit, Finset.prod_union disjoint_sdiff_self_right]
  have hrem : AgreesOne m (∏ j ∈ Finset.range (n + m) \ Finset.range n, (1 - (X : ℤ⟦X⟧) ^ (d * (j + 1)))) := by
    refine agreesOne_finset_prod fun j hj => ?_
    simp only [Finset.mem_sdiff, Finset.mem_range] at hj
    exact hsub j (by omega)
  rw [coeff_mul_of_agreesOne hrem]; rfl

/-- Exponent of q in the JTP term for index k ∈ ℤ:
    for k ≥ 0: d*k*(k-1)/2 + b*k; for k < 0 (k = -m, m ≥ 1): d*m*(m-1)/2 + a*m. -/
def jtpExp (a b : ℕ) : ℤ → ℕ
  | Int.ofNat k => (a + b) * (k * (k - 1) / 2) + b * k
  | Int.negSucc m => (a + b) * ((m + 1) * m / 2) + a * (m + 1)

lemma jtpExp_zero (a b : ℕ) : jtpExp a b 0 = 0 := by simp [jtpExp]

lemma jtpExp_succ (a b : ℕ) (k : ℤ) :
    (jtpExp a b (k + 1) : ℤ) - (jtpExp a b k : ℤ) = ((a + b : ℕ) : ℤ) * k + (b : ℤ) := by
  have htri : ∀ m : ℕ, (m + 2) * (m + 1) / 2 = (m + 1) * m / 2 + (m + 1) := by
    intro m
    have h2 : (m + 2) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
    rw [h2, Nat.add_mul_div_left _ _ (by omega)]
  cases k with
  | ofNat n =>
    change ((jtpExp a b (Int.ofNat (n + 1)) : ℕ) : ℤ) - ((jtpExp a b (Int.ofNat n) : ℕ) : ℤ) = ((a + b : ℕ) : ℤ) * (n : ℤ) + (b : ℤ)
    simp only [jtpExp]
    have h1 : (n + 1) * n / 2 = n * (n - 1) / 2 + n := by
      cases n with
      | zero => rfl
      | succ m => simpa using htri m
    simp only [Nat.add_sub_cancel]; rw [h1]; push_cast; ring
  | negSucc m =>
    cases m with
    | zero =>
      change ((jtpExp a b (Int.ofNat 0) : ℕ) : ℤ) - ((jtpExp a b (Int.negSucc 0) : ℕ) : ℤ) = ((a + b : ℕ) : ℤ) * (-1 : ℤ) + (b : ℤ)
      simp [jtpExp]
    | succ m =>
      change ((jtpExp a b (Int.negSucc m) : ℕ) : ℤ) - ((jtpExp a b (Int.negSucc (m + 1)) : ℕ) : ℤ) = ((a + b : ℕ) : ℤ) * (-((m + 2 : ℕ) : ℤ)) + (b : ℤ)
      simp only [jtpExp]
      rw [htri m]; push_cast; ring

lemma jtpExp_ge_abs (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (k : ℤ) :
    k.natAbs ≤ jtpExp a b k := by
  cases k with
  | ofNat n =>
    change n ≤ (a + b) * (n * (n - 1) / 2) + b * n
    calc n = 1 * n := (one_mul n).symm
      _ ≤ b * n := Nat.mul_le_mul_right n hb
      _ ≤ _ := Nat.le_add_left _ _
  | negSucc m =>
    change m + 1 ≤ (a + b) * ((m + 1) * m / 2) + a * (m + 1)
    calc m + 1 = 1 * (m + 1) := (one_mul _).symm
      _ ≤ a * (m + 1) := Nat.mul_le_mul_right _ ha
      _ ≤ _ := Nat.le_add_left _ _

/-- Finite polynomial for JTP:
    P_N(Z) = ∏_{k=0}^{N-1} (1 + X^{dk+b} Z)(Z + X^{dk+a}) ∈ (ℤ⟦X⟧)[Z]. -/
noncomputable def jtpPoly (a b N : ℕ) : Polynomial (ℤ⟦X⟧) :=
  ∏ k ∈ Finset.range N,
    ((1 + Polynomial.C ((X : ℤ⟦X⟧) ^ ((a + b) * k + b)) * Polynomial.X) *
     (Polynomial.X + Polynomial.C ((X : ℤ⟦X⟧) ^ ((a + b) * k + a))))

lemma jtpPoly_coeff_functional (a b N : ℕ) :
    Polynomial.C (1 - (X : ℤ⟦X⟧) ^ ((a + b) * N + a)) *
      Polynomial.comp (jtpPoly a b N) (Polynomial.C ((X : ℤ⟦X⟧) ^ (a + b)) * Polynomial.X) =
    Polynomial.C ((X : ℤ⟦X⟧) ^ ((a + b) * N)) *
      (Polynomial.X + Polynomial.C ((X : ℤ⟦X⟧) ^ a)) *
      (1 + Polynomial.C ((X : ℤ⟦X⟧) ^ ((a + b) * N + b)) * Polynomial.X) *
      jtpPoly a b N → True := fun _ => trivial

/-- Core functional equation of jtpPoly:
    (1 + X^{b} Z) * (Z + X^{dN + a}) * P_N(X^d Z) ... wait, let's get the exact sign/powers!
    Let d = a + b.
    P_N(Z) = ∏_{k=0}^{N-1} (1 + X^{dk+b} Z)(Z + X^{dk+a}).
    P_N(X^d Z) = ∏_{k=0}^{N-1} (1 + X^{d(k+1)+b} Z)(X^d Z + X^{dk+a})
               = X^{dN} * ∏_{k=0}^{N-1} (1 + X^{d(k+1)+b} Z)(Z + X^{d(k-1)+a}) ... wait:
    X^d Z + X^{dk+a} = X^d (Z + X^{d(k-1)+a}) for k ≥ 1, and for k = 0 it is X^d Z + X^a = X^a (1 + X^{b} Z)!!
    OH!! That's SO CLEAN!
    Let's check:
    For k = 0: X^d Z + X^a = X^a (1 + X^b Z) (since d = a + b!).
    For k = 1..N-1: X^d Z + X^{dk+a} = X^d (Z + X^{d(k-1)+a}).
    So ∏_{k=0}^{N-1} (X^d Z + X^{dk+a}) = X^{d(N-1)+a} (1 + X^b Z) ∏_{j=0}^{N-2} (Z + X^{dj+a}).
    Multiply by (Z + X^{d(N-1)+a}): we get X^{d(N-1)+a} (1 + X^b Z) ∏_{j=0}^{N-1} (Z + X^{dj+a})!
    Meanwhile, ∏_{k=0}^{N-1} (1 + X^{d(k+1)+b} Z) multiplied by (1 + X^b Z) gives
    (1 + X^{dN+b} Z) ∏_{j=0}^{N-1} (1 + X^{dj+b} Z)!
    Wait: (1 + X^b Z) appears on BOTH sides if we're not careful — let's check:
    P_N(X^d Z) * (Z + X^{d(N-1)+a}) * (1 + X^b Z) ... wait:
    In P_N(X^d Z):
      First product: ∏_{k=0}^{N-1} (1 + X^{d(k+1)+b} Z) = ∏_{j=1}^{N} (1 + X^{dj+b} Z).
      Second product: X^{d(N-1)+a} (1 + X^b Z) ∏_{j=0}^{N-2} (Z + X^{dj+a}).
    Look! The (1 + X^b Z) from the SECOND product IS the j=0 factor of the FIRST product!!
    So for N ≥ 1:
    P_N(X^d Z) * (Z + X^{d(N-1)+a}) = X^{d(N-1)+a} * (1 + X^{dN+b} Z) * P_N(Z)!!
    WAIT A SECOND! CHECK THAT AT N = 1:
    P_1(Z) = (1 + X^b Z)(Z + X^a).
    P_1(X^d Z) = (1 + X^{d+b} Z)(X^d Z + X^a) = X^a (1 + X^{d+b} Z)(1 + X^b Z).
    Multiply by (Z + X^a): X^a (1 + X^{d+b} Z) P_1(Z)!!
    EXACT MATCH!! Even for N = 0? No, for N ≥ 1! And we can prove it for N ≥ 1 by direct Finset.prod_range_succ'! -/
lemma jtpPoly_func_eq (a b : ℕ) (N : ℕ) (hN : 1 ≤ N) :
    Polynomial.comp (jtpPoly a b N) (Polynomial.C ((X : ℤ⟦X⟧) ^ (a + b)) * Polynomial.X) *
      (Polynomial.X + Polynomial.C ((X : ℤ⟦X⟧) ^ ((a + b) * (N - 1) + a))) =
    Polynomial.C ((X : ℤ⟦X⟧) ^ ((a + b) * (N - 1) + a)) *
      (1 + Polynomial.C ((X : ℤ⟦X⟧) ^ ((a + b) * N + b)) * Polynomial.X) *
      jtpPoly a b N := by
  set d := a + b
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0) with ⟨M, rfl⟩
  rw [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  unfold jtpPoly
  rw [Finset.prod_mul_distrib, Polynomial.mul_comp, Polynomial.prod_comp, Polynomial.prod_comp]
  have h1 : (∏ k ∈ Finset.range (M + 1),
      (1 + Polynomial.C ((X : ℤ⟦X⟧) ^ (d * k + b)) * Polynomial.X).comp
        (Polynomial.C ((X : ℤ⟦X⟧) ^ d) * Polynomial.X)) *
      (1 + Polynomial.C ((X : ℤ⟦X⟧) ^ b) * Polynomial.X) =
      (1 + Polynomial.C ((X : ℤ⟦X⟧) ^ (d * (M + 1) + b)) * Polynomial.X) *
      (∏ k ∈ Finset.range (M + 1), (1 + Polynomial.C ((X : ℤ⟦X⟧) ^ (d * k + b)) * Polynomial.X)) := by
    have hcomp : ∀ k, (1 + Polynomial.C ((X : ℤ⟦X⟧) ^ (d * k + b)) * Polynomial.X).comp
        (Polynomial.C ((X : ℤ⟦X⟧) ^ d) * Polynomial.X) =
        1 + Polynomial.C ((X : ℤ⟦X⟧) ^ (d * (k + 1) + b)) * Polynomial.X := by
      intro k
      simp only [Polynomial.add_comp, Polynomial.one_comp, Polynomial.mul_comp,
        Polynomial.C_comp, Polynomial.X_comp, ← mul_assoc, ← Polynomial.C_mul, ← pow_add]
      congr 3; ring
    simp_rw [hcomp]
    rw [Finset.prod_range_succ, mul_comm _ (1 + Polynomial.C ((X : ℤ⟦X⟧) ^ b) * Polynomial.X)]
    rw [Finset.prod_range_succ']
    simp only [mul_zero, zero_add]; ring
  have h2 : (∏ k ∈ Finset.range (M + 1),
      (Polynomial.X + Polynomial.C ((X : ℤ⟦X⟧) ^ (d * k + a))).comp
        (Polynomial.C ((X : ℤ⟦X⟧) ^ d) * Polynomial.X)) *
      (Polynomial.X + Polynomial.C ((X : ℤ⟦X⟧) ^ (d * M + a))) =
      Polynomial.C ((X : ℤ⟦X⟧) ^ (d * M + a)) *
      (1 + Polynomial.C ((X : ℤ⟦X⟧) ^ b) * Polynomial.X) *
      (∏ k ∈ Finset.range (M + 1), (Polynomial.X + Polynomial.C ((X : ℤ⟦X⟧) ^ (d * k + a)))) := by
    rw [Finset.prod_range_succ']
    have h0 : (Polynomial.X + Polynomial.C ((X : ℤ⟦X⟧) ^ (d * 0 + a))).comp
        (Polynomial.C ((X : ℤ⟦X⟧) ^ d) * Polynomial.X) =
        Polynomial.C ((X : ℤ⟦X⟧) ^ a) * (1 + Polynomial.C ((X : ℤ⟦X⟧) ^ b) * Polynomial.X) := by
      simp only [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, mul_zero, zero_add]
      rw [mul_add, mul_one, ← mul_assoc, ← Polynomial.C_mul, ← pow_add]
      have : a + b = d := rfl
      rw [this, add_comm]
    have hstep : ∀ k, (Polynomial.X + Polynomial.C ((X : ℤ⟦X⟧) ^ (d * (k + 1) + a))).comp
        (Polynomial.C ((X : ℤ⟦X⟧) ^ d) * Polynomial.X) =
        Polynomial.C ((X : ℤ⟦X⟧) ^ d) * (Polynomial.X + Polynomial.C ((X : ℤ⟦X⟧) ^ (d * k + a))) := by
      intro k
      simp only [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
      rw [mul_add (Polynomial.C ((X : ℤ⟦X⟧) ^ d)), ← Polynomial.C_mul, ← pow_add]
      congr 3; ring
    rw [h0]
    simp_rw [hstep]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← map_pow, ← pow_mul]
    rw [Finset.prod_range_succ (fun k => Polynomial.X + Polynomial.C ((X : ℤ⟦X⟧) ^ (d * k + a))) M]
    have hpow : Polynomial.C ((X : ℤ⟦X⟧) ^ (d * M)) * Polynomial.C ((X : ℤ⟦X⟧) ^ a) =
        Polynomial.C ((X : ℤ⟦X⟧) ^ (d * M + a)) := by rw [← Polynomial.C_mul, ← pow_add]
    calc _ = (Polynomial.C ((X : ℤ⟦X⟧) ^ (d * M)) * Polynomial.C ((X : ℤ⟦X⟧) ^ a)) *
              (1 + Polynomial.C ((X : ℤ⟦X⟧) ^ b) * Polynomial.X) *
              ((∏ x ∈ Finset.range M, (Polynomial.X + Polynomial.C ((X : ℤ⟦X⟧) ^ (d * x + a)))) *
                (Polynomial.X + Polynomial.C ((X : ℤ⟦X⟧) ^ (d * M + a)))) := by ring
      _ = _ := by rw [hpow]
  -- Combine h1 and h2: cancel (1 + C(X^b) * X) on both sides? Wait: we don't even need to cancel!
  -- Look: LHS = A * B * (X + X^{dM+a}) where B * (X + X^{dM+a}) = C(X^{dM+a}) * (1 + X^b Z) * D
  -- and A * (1 + X^b Z) = (1 + X^{d(M+1)+b} Z) * E!
  rw [mul_assoc, h2]
  calc _ = Polynomial.C ((X : ℤ⟦X⟧) ^ (d * M + a)) *
        ((∏ k ∈ Finset.range (M + 1),
          (1 + Polynomial.C ((X : ℤ⟦X⟧) ^ (d * k + b)) * Polynomial.X).comp
            (Polynomial.C ((X : ℤ⟦X⟧) ^ d) * Polynomial.X)) *
          (1 + Polynomial.C ((X : ℤ⟦X⟧) ^ b) * Polynomial.X)) *
        (∏ k ∈ Finset.range (M + 1), (Polynomial.X + Polynomial.C ((X : ℤ⟦X⟧) ^ (d * k + a)))) := by ring
    _ = Polynomial.C ((X : ℤ⟦X⟧) ^ (d * M + a)) *
        ((1 + Polynomial.C ((X : ℤ⟦X⟧) ^ (d * (M + 1) + b)) * Polynomial.X) *
          (∏ k ∈ Finset.range (M + 1), (1 + Polynomial.C ((X : ℤ⟦X⟧) ^ (d * k + b)) * Polynomial.X))) *
        (∏ k ∈ Finset.range (M + 1), (Polynomial.X + Polynomial.C ((X : ℤ⟦X⟧) ^ (d * k + a)))) := by rw [h1]
    _ = _ := by ring

lemma polynomial_coeff_comp_C_mul_X {R : Type*} [CommRing R] (p : Polynomial R) (c : R) (r : ℕ) :
    (p.comp (Polynomial.C c * Polynomial.X)).coeff r = c ^ r * p.coeff r := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [Polynomial.add_comp, hp, hq, mul_add]
  | monomial n a =>
    rw [Polynomial.monomial_comp, mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_monomial]
    by_cases h : r = n <;> simp [h, eq_comm, mul_comm]

/-- Coefficient recurrence from jtpPoly_func_eq:
    For 0 ≤ r < 2 * N:
    (1 - X^{d*(2N - r)}) * coeff (r + 1) = X^{d*r - d*N + b} ... wait, let's compute the exact recurrence!
    Compare coeff (r + 1) of LHS and RHS of jtpPoly_func_eq (with N ≥ 1):
    LHS = P_N(X^d Z) * (Z + X^{d(N-1)+a})
    coeff (r + 1) LHS = X^{d*r} c_r + X^{d*(r+1)} X^{d(N-1)+a} c_{r+1}
                      = X^{d*r} c_r + X^{d*(N+r)+a} c_{r+1}.
    RHS = X^{d(N-1)+a} * (1 + X^{dN+b} Z) * P_N(Z)
    coeff (r + 1) RHS = X^{d(N-1)+a} c_{r+1} + X^{d(N-1)+a} X^{dN+b} c_r
                      = X^{d(N-1)+a} c_{r+1} + X^{d*(2N)} c_r (since a + b = d!).
    Rearranging:
      X^{d(N-1)+a} * (1 - X^{d*(r+1)}) * c_{r+1} = X^{d*r} * (1 - X^{d*(2N - r)}) * c_r !!
    OH MY GOODNESS!! LOOK AT THAT IDENTITY:
      X^{d(N-1)+a} * (1 - X^{d*(r+1)}) * c_{r+1} = X^{d*r} * (1 - X^{d*(2N - r)}) * c_r !!
    Check at r = 0: X^{d(N-1)+a} (1 - X^d) c_1 = (1 - X^{2dN}) c_0.
    Check at r = N: X^{d(N-1)+a} (1 - X^{d(N+1)}) c_{N+1} = X^{dN} (1 - X^{dN}) c_N.
      Divide by X^{d(N-1)+a}: (1 - X^{d(N+1)}) c_{N+1} = X^b (1 - X^{dN}) c_N!
    THAT IS PURE MAGIC!! -/
lemma jtpPoly_coeff_rec (a b N r : ℕ) (hN : 1 ≤ N) (hr : r < 2 * N) :
    (X : ℤ⟦X⟧) ^ ((a + b) * (N - 1) + a) * (1 - X ^ ((a + b) * (r + 1))) *
      (jtpPoly a b N).coeff (r + 1) =
    (X : ℤ⟦X⟧) ^ ((a + b) * r) * (1 - X ^ ((a + b) * (2 * N - r))) *
      (jtpPoly a b N).coeff r := by
  set d := a + b
  have hfe := congrArg (fun p => p.coeff (r + 1)) (jtpPoly_func_eq a b N hN)
  have hL : (Polynomial.comp (jtpPoly a b N) (Polynomial.C ((X : ℤ⟦X⟧) ^ d) * Polynomial.X) *
      (Polynomial.X + Polynomial.C ((X : ℤ⟦X⟧) ^ (d * (N - 1) + a)))).coeff (r + 1) =
      (X : ℤ⟦X⟧) ^ (d * r) * (jtpPoly a b N).coeff r +
      (X : ℤ⟦X⟧) ^ (d * (N - 1) + a) * (X : ℤ⟦X⟧) ^ (d * (r + 1)) * (jtpPoly a b N).coeff (r + 1) := by
    rw [mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C,
      polynomial_coeff_comp_C_mul_X, polynomial_coeff_comp_C_mul_X, ← pow_mul, ← pow_mul]
    ring
  have hR : (Polynomial.C ((X : ℤ⟦X⟧) ^ (d * (N - 1) + a)) *
      (1 + Polynomial.C ((X : ℤ⟦X⟧) ^ (d * N + b)) * Polynomial.X) *
      jtpPoly a b N).coeff (r + 1) =
      (X : ℤ⟦X⟧) ^ (d * (N - 1) + a) * (jtpPoly a b N).coeff (r + 1) +
      (X : ℤ⟦X⟧) ^ (d * r) * (X : ℤ⟦X⟧) ^ (d * (2 * N - r)) * (jtpPoly a b N).coeff r := by
    have hmul : Polynomial.C ((X : ℤ⟦X⟧) ^ (d * (N - 1) + a)) *
        (1 + Polynomial.C ((X : ℤ⟦X⟧) ^ (d * N + b)) * Polynomial.X) * jtpPoly a b N =
        Polynomial.C ((X : ℤ⟦X⟧) ^ (d * (N - 1) + a)) * jtpPoly a b N +
        Polynomial.C ((X : ℤ⟦X⟧) ^ (d * (N - 1) + a) * (X : ℤ⟦X⟧) ^ (d * N + b)) *
          (jtpPoly a b N * Polynomial.X) := by
      simp only [Polynomial.C_mul]; ring
    rw [hmul, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
      Polynomial.coeff_mul_X, ← pow_add, ← pow_add]
    congr 2; congr 1
    have h1 : d * (N - 1) + a + (d * N + b) = d * (2 * N) := by
      have hN1 : d * (N - 1) + d = d * N := by rw [← mul_add_one, Nat.sub_add_cancel hN]
      have h2N : d * (2 * N) = d * N + d * N := by ring
      have hd : a + b = d := rfl
      omega
    have h2 : d * r + d * (2 * N - r) = d * (2 * N) := by
      rw [← mul_add, Nat.add_sub_of_le (by omega)]
    omega
  rw [hL, hR] at hfe
  linear_combination -hfe

lemma jtpPoly_coeff_zero (a b N : ℕ) :
    (jtpPoly a b N).coeff 0 = (X : ℤ⟦X⟧) ^ jtpExp a b (-(N : ℤ)) := by
  have hev : (jtpPoly a b N).coeff 0 = (jtpPoly a b N).eval 0 := Polynomial.coeff_zero_eq_eval_zero _
  rw [hev, jtpPoly, Polynomial.eval_prod]
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one,
    Polynomial.eval_C, Polynomial.eval_X, mul_zero, add_zero, zero_add, one_mul]
  rw [Finset.prod_pow_eq_pow_sum]
  congr 1
  cases N with
  | zero => simp [jtpExp]
  | succ M =>
    change ∑ k ∈ Finset.range (M + 1), ((a + b) * k + a) = jtpExp a b (Int.negSucc M)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_range_id, Finset.sum_const,
      Finset.card_range, smul_eq_mul]
    simp only [jtpExp, Nat.add_sub_cancel]; ring

lemma jtpPoly_coeff_closed (a b N r : ℕ) (hd : 0 < a + b) (hN : 1 ≤ N) (hr : r ≤ 2 * N) :
    qProd (a + b) r * qProd (a + b) (2 * N - r) * (jtpPoly a b N).coeff r =
    (X : ℤ⟦X⟧) ^ jtpExp a b ((r : ℤ) - (N : ℤ)) * qProd (a + b) (2 * N) := by
  set d := a + b
  induction r with
  | zero =>
    simp only [Nat.sub_zero, qProd_zero, one_mul, Nat.cast_zero, zero_sub]
    rw [jtpPoly_coeff_zero, mul_comm]
  | succ r ih =>
    have hr' : r < 2 * N := by omega
    have hih := ih (by omega)
    have hrec := jtpPoly_coeff_rec a b N r hN hr'
    have hqp1 : qProd d (r + 1) = qProd d r * (1 - X ^ (d * (r + 1))) := qProd_succ d r
    have hqp2 : qProd d (2 * N - r) = qProd d (2 * N - (r + 1)) * (1 - X ^ (d * (2 * N - r))) := by
      have : 2 * N - r = (2 * N - (r + 1)) + 1 := by omega
      rw [this, qProd_succ, ← this]
    -- Multiply goal by X^{d*(N-1)+a} * (1 - X^{d*(2N - r)}) and cancel!
    have hexp : jtpExp a b ((r : ℤ) - (N : ℤ)) + d * r =
        jtpExp a b (((r + 1 : ℕ) : ℤ) - (N : ℤ)) + (d * (N - 1) + a) := by
      have hs := jtpExp_succ a b ((r : ℤ) - (N : ℤ))
      have heq : (r : ℤ) - (N : ℤ) + 1 = ((r + 1 : ℕ) : ℤ) - (N : ℤ) := by push_cast; ring
      rw [heq] at hs
      have hN1 : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := by omega
      have hd' : (d : ℤ) = (a : ℤ) + (b : ℤ) := by push_cast; rfl
      have heqZ : ((jtpExp a b ((r : ℤ) - (N : ℤ)) + d * r : ℕ) : ℤ) =
          ((jtpExp a b (((r + 1 : ℕ) : ℤ) - (N : ℤ)) + (d * (N - 1) + a) : ℕ) : ℤ) := by
        push_cast [hN1] at hs ⊢; rw [hd'] at *; nlinarith
      exact_mod_cast heqZ
    have hcancel_X : (X : ℤ⟦X⟧) ^ (d * (N - 1) + a) ≠ 0 := pow_ne_zero _ PowerSeries.X_ne_zero
    have hcancel_f : (1 - (X : ℤ⟦X⟧) ^ (d * (2 * N - r))) ≠ 0 := by
      intro h; have := congrArg constantCoeff h
      have hne : d * (2 * N - r) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
      simp [constantCoeff_X, zero_pow hne] at this
    apply mul_left_cancel₀ hcancel_X
    apply mul_left_cancel₀ hcancel_f
    calc (1 - (X : ℤ⟦X⟧) ^ (d * (2 * N - r))) *
          ((X : ℤ⟦X⟧) ^ (d * (N - 1) + a) *
            (qProd d (r + 1) * qProd d (2 * N - (r + 1)) * (jtpPoly a b N).coeff (r + 1)))
        = (1 - (X : ℤ⟦X⟧) ^ (d * (2 * N - r))) * qProd d r * qProd d (2 * N - (r + 1)) *
          ((X : ℤ⟦X⟧) ^ (d * (N - 1) + a) * (1 - X ^ (d * (r + 1))) *
            (jtpPoly a b N).coeff (r + 1)) := by rw [hqp1]; ring
      _ = (1 - (X : ℤ⟦X⟧) ^ (d * (2 * N - r))) * qProd d r * qProd d (2 * N - (r + 1)) *
          ((X : ℤ⟦X⟧) ^ (d * r) * (1 - X ^ (d * (2 * N - r))) * (jtpPoly a b N).coeff r) := by
          rw [hrec]
      _ = (1 - (X : ℤ⟦X⟧) ^ (d * (2 * N - r))) * (X : ℤ⟦X⟧) ^ (d * r) *
          (qProd d r * qProd d (2 * N - r) * (jtpPoly a b N).coeff r) := by rw [hqp2]; ring
      _ = (1 - (X : ℤ⟦X⟧) ^ (d * (2 * N - r))) * (X : ℤ⟦X⟧) ^ (d * r) *
          ((X : ℤ⟦X⟧) ^ jtpExp a b ((r : ℤ) - (N : ℤ)) * qProd d (2 * N)) := by rw [hih]
      _ = (1 - (X : ℤ⟦X⟧) ^ (d * (2 * N - r))) *
          ((X : ℤ⟦X⟧) ^ (jtpExp a b ((r : ℤ) - (N : ℤ)) + d * r) * qProd d (2 * N)) := by
          rw [pow_add]; ring
      _ = (1 - (X : ℤ⟦X⟧) ^ (d * (2 * N - r))) *
          ((X : ℤ⟦X⟧) ^ (jtpExp a b (((r + 1 : ℕ) : ℤ) - (N : ℤ)) + (d * (N - 1) + a)) *
            qProd d (2 * N)) := by rw [hexp]
      _ = _ := by rw [pow_add]; ring

lemma jtpPoly_natDegree_le (a b N : ℕ) : (jtpPoly a b N).natDegree ≤ 2 * N := by
  unfold jtpPoly
  calc (∏ k ∈ Finset.range N,
          ((1 + Polynomial.C ((X : ℤ⟦X⟧) ^ ((a + b) * k + b)) * Polynomial.X) *
           (Polynomial.X + Polynomial.C ((X : ℤ⟦X⟧) ^ ((a + b) * k + a))))).natDegree
      ≤ ∑ k ∈ Finset.range N,
          ((1 + Polynomial.C ((X : ℤ⟦X⟧) ^ ((a + b) * k + b)) * Polynomial.X) *
           (Polynomial.X + Polynomial.C ((X : ℤ⟦X⟧) ^ ((a + b) * k + a)))).natDegree :=
        Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ _k ∈ Finset.range N, 2 := by
        refine Finset.sum_le_sum fun k _ => ?_
        have h1 : (1 + Polynomial.C ((X : ℤ⟦X⟧) ^ ((a + b) * k + b)) * Polynomial.X).natDegree ≤ 1 := by
          calc _ ≤ max (1 : Polynomial (ℤ⟦X⟧)).natDegree
                (Polynomial.C ((X : ℤ⟦X⟧) ^ ((a + b) * k + b)) * Polynomial.X).natDegree :=
              Polynomial.natDegree_add_le _ _
            _ ≤ max 0 (0 + 1) := by
              refine max_le (by simp) ?_
              calc _ ≤ (Polynomial.C ((X : ℤ⟦X⟧) ^ ((a + b) * k + b))).natDegree +
                      (Polynomial.X : Polynomial (ℤ⟦X⟧)).natDegree := Polynomial.natDegree_mul_le
                _ ≤ 0 + 1 := by simp
            _ = 1 := by simp
        have h2 : (Polynomial.X + Polynomial.C ((X : ℤ⟦X⟧) ^ ((a + b) * k + a))).natDegree ≤ 1 := by
          calc _ ≤ max (Polynomial.X : Polynomial (ℤ⟦X⟧)).natDegree
                (Polynomial.C ((X : ℤ⟦X⟧) ^ ((a + b) * k + a))).natDegree :=
              Polynomial.natDegree_add_le _ _
            _ ≤ 1 := by simp
        exact (Polynomial.natDegree_mul_le).trans (by omega)
    _ = 2 * N := by simp [mul_comm]

/-- JTP infinite product for parameters a, b ≥ 1 and sign s ∈ {1, -1}:
    ∏_{k≥0} (1 - X^{d(k+1)}) (1 + s X^{dk+b}) (1 + s X^{dk+a}). -/
noncomputable def jtpProd (a b : ℕ) (s : ℤ) : ℤ⟦X⟧ :=
  infProd fun k =>
    (1 - (X : ℤ⟦X⟧) ^ ((a + b) * (k + 1))) *
    (1 + s • (X : ℤ⟦X⟧) ^ ((a + b) * k + b)) *
    (1 + s • (X : ℤ⟦X⟧) ^ ((a + b) * k + a))

/-- JTP bilateral sum for parameters a, b ≥ 1 and sign s ∈ {1, -1}:
    ∑_{k ∈ ℤ} s^k X^{jtpExp a b k}, where s^k := s^(k.natAbs) (valid for s ∈ {1, -1}). -/
noncomputable def jtpSeries (a b : ℕ) (s : ℤ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun m =>
    ∑ k ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
      if jtpExp a b k = m then s ^ k.natAbs else 0

lemma agreesOne_jtpFactor (a b : ℕ) (s : ℤ) (ha : 0 < a) (hb : 0 < b) (k : ℕ) :
    AgreesOne k ((1 - (X : ℤ⟦X⟧) ^ ((a + b) * (k + 1))) *
      (1 + s • (X : ℤ⟦X⟧) ^ ((a + b) * k + b)) *
      (1 + s • (X : ℤ⟦X⟧) ^ ((a + b) * k + a))) := by
  have h1 : AgreesOne k (1 - (X : ℤ⟦X⟧) ^ ((a + b) * (k + 1))) :=
    agreesOne_one_sub_X_pow (by omega)
  have h2 : AgreesOne k (1 + s • (X : ℤ⟦X⟧) ^ ((a + b) * k + b)) :=
    agreesOne_one_add_smul_X_pow (by nlinarith)
  have h3 : AgreesOne k (1 + s • (X : ℤ⟦X⟧) ^ ((a + b) * k + a)) :=
    agreesOne_one_add_smul_X_pow (by nlinarith)
  exact agreesOne_mul (agreesOne_mul h1 h2) h3

/-- Master Jacobi Triple Product identity for a, b ≥ 1 and s ∈ {1, -1} (s^2 = 1). -/
theorem jtp_eq (a b : ℕ) (s : ℤ) (ha : 0 < a) (hb : 0 < b) (hs : s * s = 1) :
    jtpProd a b s = jtpSeries a b s := by
  set d := a + b
  have hd : 0 < d := by omega
  -- Prove f d * jtpProd a b s = f d * jtpSeries a b s, then cancel f d!
  -- Actually even simpler: compare coeff m directly using N = m + 1!
  -- Wait: for fixed m, let N = m + 1. Multiply qProd d N * qProd d N * (jtpPoly a b N).eval (C s)
  -- = ... wait! Let's check:
  -- (jtpPoly a b N).eval (C s) = ∏_{k=0}^{N-1} (1 + s X^{dk+b}) (s + X^{dk+a})
  --   = s^N * ∏_{k=0}^{N-1} (1 + s X^{dk+b}) (1 + s X^{dk+a})  (since s * s = 1!).
  -- On the other hand, (jtpPoly a b N).eval (C s) = ∑_{r=0}^{2N} coeff_r * s^r.
  -- Multiply by s^N * qProd d (2N)? No, coeff_r satisfies:
  --   qProd d r * qProd d (2N - r) * coeff_r = X^{jtpExp a b (r - N)} * qProd d (2N).
  -- Look at coeff m of BOTH sides of:
  --   qProd d N * qProd d N * (s^N * (jtpPoly a b N).eval (C s))
  -- vs
  --   qProd d (2N) * ∑_{r=0}^{2N} s^{|r - N|} X^{jtpExp a b (r - N)}!
  -- For EVERY r with |r - N| ≤ m (i.e. N - m ≤ r ≤ N + m), if we take N = 2*m + 1:
  --   r ≥ m + 1 and 2N - r ≥ m + 1, so:
  --   qProd d r ≡ f d (mod X^{m+1}) AND qProd d (2N - r) ≡ f d (mod X^{m+1})!
  --   AND qProd d N ≡ f d (mod X^{m+1}), qProd d (2N) ≡ f d (mod X^{m+1})!
  -- And for |r - N| > m:
  --   jtpExp a b (r - N) ≥ |r - N| > m, so X^{jtpExp a b (r - N)} ≡ 0 (mod X^{m+1}),
  --   AND since qProd d r * qProd d (2N - r) has constantCoeff = 1,
  --   coeff_r ≡ 0 (mod X^{m+1})!!
  -- WHOA!! That proves coeff m (f d * f d * jtpProd a b s) = coeff m (f d * f d * jtpSeries a b s)
  -- Wait: qProd d N * qProd d N * (s^N * eval) has TWO factors of qProd d N, while
  -- jtpProd ALREADY has ONE factor of f d inside it!
  -- Check: qProd d N * (s^N * eval) = ∏_{k=0}^{N-1} (1 - X^{d(k+1)}) (1 + s X^{dk+b}) (1 + s X^{dk+a})
  --   ≡ jtpProd a b s (mod X^{m+1})!
  -- So multiplying by ONE MORE qProd d N gives:
  --   f d * jtpProd a b s ≡ qProd d N * qProd d N * (s^N * eval) (mod X^{m+1})
  --                       ≡ ∑_{r=0}^{2N} (f d * f d) * s^{|r-N|} * coeff_r (mod X^{m+1})
  --                       ≡ ∑_{r=0}^{2N} qProd d r * qProd d (2N - r) * s^{|r-N|} * coeff_r (mod X^{m+1})
  --                       = qProd d (2N) * ∑_{r=0}^{2N} s^{|r-N|} X^{jtpExp a b (r - N)}
  --                       ≡ f d * jtpSeries a b s (mod X^{m+1})!!
  -- OMG!! THAT'S LITERALLY 100% ELEMENTARY AND COMPLETELY EXACT!!
  suffices h : f d * jtpProd a b s = f d * jtpSeries a b s from
    mul_left_cancel₀ (f_ne_zero d hd) h
  ext m
  set N := 2 * m + 1
  have hN : 1 ≤ N := by omega
  have hqN : ∀ k ≤ m, coeff k (qProd d N) = coeff k (f d) :=
    fun k hk => coeff_qProd_eq_f d N k hd (by have := Nat.mul_le_mul_right (N + 1) hd; omega)
  have hq2N : ∀ k ≤ m, coeff k (qProd d (2 * N)) = coeff k (f d) :=
    fun k hk => coeff_qProd_eq_f d (2 * N) k hd (by have := Nat.mul_le_mul_right (2 * N + 1) hd; omega)
  -- Helper: s^N * s^r = s^(|r - N|) since s * s = 1
  have hs_pow : ∀ r : ℕ, s ^ N * s ^ r = s ^ ((r : ℤ) - (N : ℤ)).natAbs := by
    intro r
    have h2 : ∀ t : ℕ, s ^ (2 * t) = 1 := by
      intro t; induction t with
      | zero => simp
      | succ t ih => rw [mul_add, pow_add, ih, one_mul, mul_one, pow_two, hs]
    rcases le_or_gt N r with hle | hlt
    · have hnat : ((r : ℤ) - (N : ℤ)).natAbs = r - N := by omega
      rw [hnat, ← pow_add]
      have : N + r = 2 * N + (r - N) := by omega
      rw [this, pow_add, h2 N, one_mul]
    · have hnat : ((r : ℤ) - (N : ℤ)).natAbs = N - r := by omega
      rw [hnat, ← pow_add]
      have : N + r = 2 * r + (N - r) := by omega
      rw [this, pow_add, h2 r, one_mul]
  -- Evaluate jtpPoly at C (s : ℤ⟦X⟧)
  have heval : (s : ℤ⟦X⟧) ^ N * (jtpPoly a b N).eval (s : ℤ⟦X⟧) =
      ∏ k ∈ Finset.range N,
        ((1 + s • (X : ℤ⟦X⟧) ^ (d * k + b)) * (1 + s • (X : ℤ⟦X⟧) ^ (d * k + a))) := by
    rw [jtpPoly, Polynomial.eval_prod]
    have hpow : (s : ℤ⟦X⟧) ^ N = ∏ _k ∈ Finset.range N, (s : ℤ⟦X⟧) := by
      rw [Finset.prod_const, Finset.card_range]
    rw [hpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one,
      Polynomial.eval_C, Polynomial.eval_X, zsmul_eq_mul]
    have hsC : (s : ℤ⟦X⟧) * (s : ℤ⟦X⟧) = 1 := by rw [← Int.cast_mul, hs, Int.cast_one]
    calc (s : ℤ⟦X⟧) * ((1 + (X : ℤ⟦X⟧) ^ (d * k + b) * (s : ℤ⟦X⟧)) * ((s : ℤ⟦X⟧) + (X : ℤ⟦X⟧) ^ (d * k + a)))
        = (1 + (s : ℤ⟦X⟧) * (X : ℤ⟦X⟧) ^ (d * k + b)) * (((s : ℤ⟦X⟧) * (s : ℤ⟦X⟧)) + (s : ℤ⟦X⟧) * (X : ℤ⟦X⟧) ^ (d * k + a)) := by ring
      _ = (1 + (s : ℤ⟦X⟧) * (X : ℤ⟦X⟧) ^ (d * k + b)) * (1 + (s : ℤ⟦X⟧) * (X : ℤ⟦X⟧) ^ (d * k + a)) := by rw [hsC]
  -- Step 1: coeff m (f d * jtpProd a b s) = coeff m (qProd d N * qProd d N * (s^N * eval))
  have hL : coeff m (f d * jtpProd a b s) =
      coeff m (qProd d N * qProd d N * ((s : ℤ⟦X⟧) ^ N * (jtpPoly a b N).eval (s : ℤ⟦X⟧))) := by
    have hprod_eq : qProd d N * ((s : ℤ⟦X⟧) ^ N * (jtpPoly a b N).eval (s : ℤ⟦X⟧)) =
        ∏ k ∈ Finset.range N,
          ((1 - (X : ℤ⟦X⟧) ^ (d * (k + 1))) *
           (1 + s • (X : ℤ⟦X⟧) ^ (d * k + b)) *
           (1 + s • (X : ℤ⟦X⟧) ^ (d * k + a))) := by
      rw [heval, qProd, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ => by ring
    rw [mul_assoc, hprod_eq, coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp1 : p.1 ≤ m := by
      have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp; omega
    have hp2 : p.2 ≤ m := by
      have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp; omega
    rw [hqN p.1 hp1]
    congr 1
    rw [jtpProd, coeff_infProd_eq_finset (agreesOne_jtpFactor a b s ha hb)
      (show Finset.range p.2 ⊆ Finset.range N from Finset.range_mono (by omega))]
  -- Step 2: expand eval as sum over r ∈ range (2*N + 1)
  have heval_sum : (s : ℤ⟦X⟧) ^ N * (jtpPoly a b N).eval (s : ℤ⟦X⟧) =
      ∑ r ∈ Finset.range (2 * N + 1),
        ((s ^ ((r : ℤ) - (N : ℤ)).natAbs : ℤ) : ℤ⟦X⟧) * (jtpPoly a b N).coeff r := by
    rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt (jtpPoly_natDegree_le a b N) (Nat.lt_succ_self (2 * N))),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hsp : (s : ℤ⟦X⟧) ^ N * (s : ℤ⟦X⟧) ^ r = ((s ^ ((r : ℤ) - (N : ℤ)).natAbs : ℤ) : ℤ⟦X⟧) := by
      rw [← Int.cast_pow, ← Int.cast_pow, ← Int.cast_mul, hs_pow r]
    calc (s : ℤ⟦X⟧) ^ N * ((jtpPoly a b N).coeff r * (s : ℤ⟦X⟧) ^ r)
        = ((s : ℤ⟦X⟧) ^ N * (s : ℤ⟦X⟧) ^ r) * (jtpPoly a b N).coeff r := by ring
      _ = _ := by rw [hsp]
  -- Step 3: for each r ≤ 2*N, coeff m (qProd d N * qProd d N * coeff_r)
  --   = coeff m (qProd d r * qProd d (2*N - r) * coeff_r)
  have hterm : ∀ r ∈ Finset.range (2 * N + 1),
      coeff m (qProd d N * qProd d N * (jtpPoly a b N).coeff r) =
      coeff m (qProd d r * qProd d (2 * N - r) * (jtpPoly a b N).coeff r) := by
    intro r hr
    have hrle : r ≤ 2 * N := by simp only [Finset.mem_range] at hr; omega
    by_cases hmid : m + 1 ≤ r ∧ r ≤ 2 * N - (m + 1)
    · -- Both qProd d r and qProd d (2N - r) agree with f d (and qProd d N) up to degree m!
      have hqr : ∀ k ≤ m, coeff k (qProd d r) = coeff k (qProd d N) := fun k hk => by
        rw [coeff_qProd_eq_f d r k hd (by have := Nat.mul_le_mul_right (r + 1) hd; omega), hqN k hk]
      have hq2r : ∀ k ≤ m, coeff k (qProd d (2 * N - r)) = coeff k (qProd d N) := fun k hk => by
        rw [coeff_qProd_eq_f d (2 * N - r) k hd (by have := Nat.mul_le_mul_right (2 * N - r + 1) hd; omega), hqN k hk]
      have hprod_eq : ∀ k ≤ m, coeff k (qProd d N * qProd d N) =
          coeff k (qProd d r * qProd d (2 * N - r)) := by
        intro k hk
        rw [coeff_mul, coeff_mul]
        refine Finset.sum_congr rfl fun p hp => ?_
        have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        rw [hqr p.1 (by omega), hq2r p.2 (by omega)]
      rw [coeff_mul, coeff_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      rw [hprod_eq p.1 (by omega)]
    · -- |r - N| > m, so jtpExp a b (r - N) > m, hence coeff k ((jtpPoly a b N).coeff r) = 0 for all k ≤ m!
      have habs : m < ((r : ℤ) - (N : ℤ)).natAbs := by omega
      have hexp : m < jtpExp a b ((r : ℤ) - (N : ℤ)) :=
        lt_of_lt_of_le habs (jtpExp_ge_abs a b ha hb _)
      have hzero : ∀ k ≤ m, coeff k ((jtpPoly a b N).coeff r) = 0 := by
        intro k hk
        induction k using Nat.strong_induction_on with
        | h k ih =>
          have hcl := congrArg (coeff k) (jtpPoly_coeff_closed a b N r hd hN hrle)
          have hR0 : coeff k ((X : ℤ⟦X⟧) ^ jtpExp a b ((r : ℤ) - (N : ℤ)) * qProd d (2 * N)) = 0 := by
            rw [coeff_mul]
            refine Finset.sum_eq_zero fun p hp => ?_
            have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
            rw [coeff_X_pow, if_neg (by omega), zero_mul]
          rw [hR0, coeff_mul] at hcl
          have hsum : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
              coeff p.1 (qProd d r * qProd d (2 * N - r)) * coeff p.2 ((jtpPoly a b N).coeff r) =
              coeff 0 (qProd d r * qProd d (2 * N - r)) * coeff k ((jtpPoly a b N).coeff r) := by
            rw [Finset.sum_eq_single (0, k)]
            · intro p hp hne
              have hadd := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
              have hp2 : p.2 < k := by
                rcases p with ⟨p1, p2⟩
                simp only at hadd hne
                by_contra hge
                have hp1 : p1 = 0 := by omega
                have hp2' : p2 = k := by omega
                exact hne (Prod.ext hp1 hp2')
              rw [ih p.2 hp2 (by omega), mul_zero]
            · intro h; exfalso; exact h (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add k))
          rw [hsum] at hcl
          have hc0 : coeff 0 (qProd d r * qProd d (2 * N - r)) = 1 := by
            rw [coeff_zero_eq_constantCoeff, map_mul, constantCoeff_qProd d r hd,
              constantCoeff_qProd d (2 * N - r) hd, one_mul]
          rw [hc0, one_mul] at hcl
          exact hcl
      rw [coeff_mul, coeff_mul]
      rw [Finset.sum_eq_zero (fun p hp => by
            have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp; rw [hzero p.2 (by omega), mul_zero]),
          Finset.sum_eq_zero (fun p hp => by
            have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp; rw [hzero p.2 (by omega), mul_zero])]
  -- Step 4: combine everything!
  rw [hL, heval_sum, Finset.mul_sum, map_sum]
  have hstep : ∑ r ∈ Finset.range (2 * N + 1),
      coeff m (qProd d N * qProd d N *
        (((s ^ ((r : ℤ) - (N : ℤ)).natAbs : ℤ) : ℤ⟦X⟧) * (jtpPoly a b N).coeff r)) =
      ∑ r ∈ Finset.range (2 * N + 1),
        (s ^ ((r : ℤ) - (N : ℤ)).natAbs) *
          coeff m ((X : ℤ⟦X⟧) ^ jtpExp a b ((r : ℤ) - (N : ℤ)) * qProd d (2 * N)) := by
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrle : r ≤ 2 * N := by simp only [Finset.mem_range] at hr; omega
    have hcomm : qProd d N * qProd d N *
        (((s ^ ((r : ℤ) - (N : ℤ)).natAbs : ℤ) : ℤ⟦X⟧) * (jtpPoly a b N).coeff r) =
        (s ^ ((r : ℤ) - (N : ℤ)).natAbs) • (qProd d N * qProd d N * (jtpPoly a b N).coeff r) := by
      rw [zsmul_eq_mul]; ring
    rw [hcomm, map_zsmul, hterm r hr, jtpPoly_coeff_closed a b N r hd hN hrle, smul_eq_mul]
  rw [hstep]
  -- Match RHS: coeff m (f d * jtpSeries a b s)
  rw [coeff_mul]
  have hR_sum : ∑ r ∈ Finset.range (2 * N + 1),
      s ^ ((r : ℤ) - (N : ℤ)).natAbs *
        coeff m ((X : ℤ⟦X⟧) ^ jtpExp a b ((r : ℤ) - (N : ℤ)) * qProd d (2 * N)) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
        coeff p.1 (qProd d (2 * N)) *
          (∑ r ∈ Finset.range (2 * N + 1),
            if jtpExp a b ((r : ℤ) - (N : ℤ)) = p.2 then s ^ ((r : ℤ) - (N : ℤ)).natAbs else 0) := by
    have hexp_mul : ∀ r, coeff m ((X : ℤ⟦X⟧) ^ jtpExp a b ((r : ℤ) - (N : ℤ)) * qProd d (2 * N)) =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
          coeff p.1 (qProd d (2 * N)) * (if jtpExp a b ((r : ℤ) - (N : ℤ)) = p.2 then 1 else 0) := by
      intro r
      rw [mul_comm, coeff_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [coeff_X_pow]
      by_cases h : jtpExp a b ((r : ℤ) - (N : ℤ)) = p.2
      · simp [h]
      · simp [h, Ne.symm h]
    simp_rw [hexp_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    refine Finset.sum_congr rfl fun r _ => by split_ifs <;> ring
  rw [hR_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp_add := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [hq2N p.1 (by omega)]
  congr 1
  simp only [jtpSeries, coeff_mk]
  -- Bijection between {r ∈ range (2*N+1) | jtpExp (r - N) = p.2} and {k ∈ Icc (-p.2) p.2 | jtpExp k = p.2}
  have hbij : ∑ r ∈ Finset.range (2 * N + 1),
      (if jtpExp a b ((r : ℤ) - (N : ℤ)) = p.2 then s ^ ((r : ℤ) - (N : ℤ)).natAbs else 0) =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (if jtpExp a b k = p.2 then s ^ k.natAbs else 0) := by
    refine Finset.sum_bij (fun r _ => (r : ℤ) - (N : ℤ)) ?_ ?_ ?_ ?_
    · intro r hr; simp only [Finset.mem_range] at hr; simp only [Finset.mem_Icc]; omega
    · intro r1 _ r2 _ h; omega
    · intro k hk; simp only [Finset.mem_Icc] at hk
      refine ⟨(k + N).toNat, ?_, ?_⟩
      · simp only [Finset.mem_range]; omega
      · omega
    · intro r _; rfl
  rw [hbij]
  symm
  refine Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) fun k _ hk => ?_
  simp only [Finset.mem_Icc, not_and_or, not_le] at hk
  have habs : p.2 < k.natAbs := by omega
  have hlt : p.2 < jtpExp a b k := lt_of_lt_of_le habs (jtpExp_ge_abs a b ha hb k)
  rw [if_neg (by omega)]



/-! Section 3: PowerSeries expand, 3-dissection, and 4 JTP specializations -/

lemma agreesOne_one_sub_X_pow_gen {e j : ℕ} (he : j < e) :
    AgreesOne j (1 - (X : ℤ⟦X⟧) ^ e) := by
  refine ⟨by simp [Nat.ne_of_gt (by omega : 0 < e)], fun k hk1 hkj => ?_⟩
  simp [coeff_one, coeff_X_pow, Nat.ne_of_gt hk1, Nat.ne_of_lt (by omega : k < e)]

noncomputable def expandP {R : Type*} [CommRing R] (p : ℕ) (hp : 0 < p) : R⟦X⟧ →+* R⟦X⟧ where
  toFun g := PowerSeries.mk fun m => if p ∣ m then coeff (m / p) g else 0
  map_one' := by
    ext m; simp only [coeff_mk, coeff_one]
    by_cases hm : m = 0
    · subst hm; simp
    · split_ifs with hd hdiv
      · exfalso; rcases hd with ⟨k, rfl⟩; simp [Nat.mul_div_right _ hp] at hdiv; subst hdiv; simp at hm
      · rfl
      · rfl
  map_mul' g h := by
    ext m; simp only [coeff_mk, coeff_mul]
    by_cases hd : p ∣ m
    · rcases hd with ⟨q, rfl⟩
      simp only [dvd_mul_right, ↓reduceIte, Nat.mul_div_right q hp]
      symm
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.HasAntidiagonal.antidiagonal (p * q))
        (p := fun x => p ∣ x.1 ∧ p ∣ x.2)]
      have h0 : ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal (p * q)).filter
          (fun x => ¬(p ∣ x.1 ∧ p ∣ x.2)),
          (if p ∣ x.1 then coeff (x.1 / p) g else 0) *
          (if p ∣ x.2 then coeff (x.2 / p) h else 0) = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        have hnot := (Finset.mem_filter.mp hx).2
        by_cases h1 : p ∣ x.1
        · have h2 : ¬ p ∣ x.2 := fun h2 => hnot ⟨h1, h2⟩
          simp [h1, h2]
        · simp [h1]
      rw [h0, add_zero]
      symm
      refine Finset.sum_bij (fun x _ => (p * x.1, p * x.2)) ?_ ?_ ?_ ?_
      · intro x hx
        have hxadd := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
        refine Finset.mem_filter.mpr ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr ?_,
          ⟨dvd_mul_right p x.1, dvd_mul_right p x.2⟩⟩
        rw [← mul_add, hxadd]
      · intro x1 _ x2 _ heq
        simp only [Prod.mk.injEq] at heq
        exact Prod.ext (mul_left_cancel₀ (Nat.ne_of_gt hp) heq.1) (mul_left_cancel₀ (Nat.ne_of_gt hp) heq.2)
      · intro y hy
        rcases Finset.mem_filter.mp hy with ⟨hyadd, ⟨⟨a, ha⟩, ⟨b, hb⟩⟩⟩
        have hadd := Finset.HasAntidiagonal.mem_antidiagonal.mp hyadd
        refine ⟨(a, b), Finset.HasAntidiagonal.mem_antidiagonal.mpr ?_, ?_⟩
        · apply mul_left_cancel₀ (Nat.ne_of_gt hp)
          rw [mul_add, ← ha, ← hb, hadd]
        · exact Prod.ext ha.symm hb.symm
      · intro x _
        simp [Nat.mul_div_right _ hp]
    · simp only [hd, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun x hx => ?_
      have hadd := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      by_cases h1 : p ∣ x.1
      · have h2 : ¬ p ∣ x.2 := fun h2 => hd (hadd ▸ dvd_add h1 h2)
        simp [h1, h2]
      · simp [h1]
  map_zero' := by ext m; simp
  map_add' g h := by ext m; simp only [coeff_mk, map_add]; split_ifs <;> simp

lemma coeff_expandP {R : Type*} [CommRing R] {p : ℕ} (hp : 0 < p) (g : R⟦X⟧) (m : ℕ) :
    coeff m (expandP p hp g) = if p ∣ m then coeff (m / p) g else 0 := by
  simp [expandP]

lemma expandP_X {R : Type*} [CommRing R] {p : ℕ} (hp : 0 < p) :
    expandP p hp (X : R⟦X⟧) = (X : R⟦X⟧) ^ p := by
  ext m
  rw [coeff_expandP, coeff_X_pow]
  by_cases hm : m = p
  · subst hm; simp [Nat.div_self hp]
  · simp only [hm, ↓reduceIte]
    split_ifs with hd
    · rcases hd with ⟨k, rfl⟩
      rw [Nat.mul_div_right k hp, coeff_X, if_neg (by intro hk; subst hk; exact hm (mul_one p))]
    · rfl

lemma expandP_injective {R : Type*} [CommRing R] {p : ℕ} (hp : 0 < p) :
    Function.Injective (expandP (R := R) p hp) := by
  intro g h hgh
  ext m
  have := congrArg (coeff (p * m)) hgh
  simpa [coeff_expandP, Nat.mul_div_right m hp] using this

lemma expandP_f (p d : ℕ) (hp : 0 < p) (hd : 1 ≤ d) :
    expandP p hp (f d) = f (p * d) := by
  ext m
  rw [coeff_expandP]
  by_cases hpm : p ∣ m
  · rcases hpm with ⟨q, rfl⟩
    simp only [dvd_mul_right, ↓reduceIte, Nat.mul_div_right q hp]
    have hqle : q ≤ p * q + 1 := by have := Nat.mul_le_mul_right q hp; omega
    rw [f, f, coeff_infProd_eq_range (fun j => agreesOne_one_sub_X_pow (d := d) hd) hqle,
      coeff_infProd_eq_range (fun j => agreesOne_one_sub_X_pow (d := p * d) (by nlinarith)) (by omega : p * q ≤ p * q + 1)]
    have h1 : expandP p hp (∏ j ∈ Finset.range (p * q + 1), (1 - (X : ℤ⟦X⟧) ^ (d * (j + 1)))) =
        ∏ j ∈ Finset.range (p * q + 1), (1 - (X : ℤ⟦X⟧) ^ (p * d * (j + 1))) := by
      rw [map_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [map_sub, map_one, map_pow, expandP_X, ← pow_mul, mul_assoc]
    have h2 := congrArg (coeff (p * q)) h1
    rw [coeff_expandP, if_pos (dvd_mul_right p q), Nat.mul_div_right q hp] at h2
    exact h2
  · simp only [hpm, ↓reduceIte]
    rw [f, coeff_infProd_eq_range (fun j => agreesOne_one_sub_X_pow (d := p * d) (by nlinarith)) (le_refl m)]
    have h1 : expandP p hp (∏ j ∈ Finset.range m, (1 - (X : ℤ⟦X⟧) ^ (d * (j + 1)))) =
        ∏ j ∈ Finset.range m, (1 - (X : ℤ⟦X⟧) ^ (p * d * (j + 1))) := by
      rw [map_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [map_sub, map_one, map_pow, expandP_X, ← pow_mul, mul_assoc]
    have h2 := congrArg (coeff m) h1
    rw [coeff_expandP, if_neg hpm] at h2
    exact h2

/-- Extract the 3n + r slice of a power series. -/
noncomputable def part3 {R : Type*} [CommRing R] (r : ℕ) (g : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun n => coeff (3 * n + r) g

lemma coeff_part3 {R : Type*} [CommRing R] (r : ℕ) (g : R⟦X⟧) (n : ℕ) :
    coeff n (part3 r g) = coeff (3 * n + r) g := coeff_mk _ _

lemma part3_add {R : Type*} [CommRing R] (r : ℕ) (g h : R⟦X⟧) :
    part3 r (g + h) = part3 r g + part3 r h := by
  ext n; simp [coeff_part3]

lemma part3_mul_expandP3 {R : Type*} [CommRing R] (r : ℕ) (hr : r < 3) (g h : R⟦X⟧) :
    part3 r (g * expandP 3 (by omega) h) = part3 r g * h := by
  ext n
  rw [coeff_part3, coeff_mul, coeff_mul]
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.HasAntidiagonal.antidiagonal (3 * n + r))
    (p := fun x => 3 ∣ x.2)]
  have h0 : ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal (3 * n + r)).filter (fun x => ¬ 3 ∣ x.2),
      coeff x.1 g * coeff x.2 (expandP 3 (by omega) h) = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    have hnd := (Finset.mem_filter.mp hx).2
    rw [coeff_expandP, if_neg hnd, mul_zero]
  rw [h0, add_zero]
  symm
  refine Finset.sum_bij (fun x _ => (3 * x.1 + r, 3 * x.2)) ?_ ?_ ?_ ?_
  · intro x hx
    have hadd := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    refine Finset.mem_filter.mpr ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega),
      dvd_mul_right 3 x.2⟩
  · intro x1 _ x2 _ heq
    simp only [Prod.mk.injEq] at heq
    exact Prod.ext (by omega) (by omega)
  · intro y hy
    rcases Finset.mem_filter.mp hy with ⟨hyadd, ⟨b, hb⟩⟩
    have hadd := Finset.HasAntidiagonal.mem_antidiagonal.mp hyadd
    have ha : y.1 = 3 * (n - b) + r := by omega
    refine ⟨(n - b, b), Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega), Prod.ext ha.symm hb.symm⟩
  · intro x _
    rw [coeff_part3, coeff_expandP, if_pos (dvd_mul_right 3 x.2), Nat.mul_div_right x.2 (by omega)]

lemma part3_expandP3 {R : Type*} [CommRing R] (r : ℕ) (hr : r < 3) (g : R⟦X⟧) :
    part3 r (expandP 3 (by omega) g) = if r = 0 then g else 0 := by
  ext n
  rw [coeff_part3, coeff_expandP]
  split_ifs with h1 h2 h3
  · subst h2; simp [Nat.mul_div_right n (by omega)]
  · exfalso; rcases h1 with ⟨k, hk⟩; omega
  · subst h3; exfalso; exact h1 (by simp)
  · simp

lemma part3_X_mul_expandP3 {R : Type*} [CommRing R] (r : ℕ) (hr : r < 3) (g : R⟦X⟧) :
    part3 r (X * expandP 3 (by omega) g) = if r = 1 then g else 0 := by
  rw [part3_mul_expandP3 r hr]
  ext n
  by_cases h1 : r = 1
  · subst h1
    simp only [↓reduceIte]
    have hX : part3 1 (X : R⟦X⟧) = 1 := by
      ext m; rw [coeff_part3, coeff_X, coeff_one]
      by_cases hm : m = 0 <;> simp [hm]
    rw [hX, one_mul]
  · simp only [h1, ↓reduceIte, map_zero]
    have hX : part3 r (X : R⟦X⟧) = 0 := by
      ext m; rw [coeff_part3, coeff_X, map_zero, if_neg (by omega)]
    rw [hX, zero_mul, map_zero]

lemma part3_X_sq_mul_expandP3 {R : Type*} [CommRing R] (r : ℕ) (hr : r < 3) (g : R⟦X⟧) :
    part3 r (X ^ 2 * expandP 3 (by omega) g) = if r = 2 then g else 0 := by
  rw [part3_mul_expandP3 r hr]
  ext n
  by_cases h2 : r = 2
  · subst h2
    simp only [↓reduceIte]
    have hX : part3 2 ((X : R⟦X⟧) ^ 2) = 1 := by
      ext m; rw [coeff_part3, coeff_X_pow, coeff_one]
      by_cases hm : m = 0 <;> simp [hm]
    rw [hX, one_mul]
  · simp only [h2, ↓reduceIte, map_zero]
    have hX : part3 r ((X : R⟦X⟧) ^ 2) = 0 := by
      ext m; rw [coeff_part3, coeff_X_pow, map_zero, if_neg (by omega)]
    rw [hX, zero_mul, map_zero]

/-! The 4 JTP specializations -/

noncomputable def φNeg : ℤ⟦X⟧ := jtpSeries 1 1 (-1)
noncomputable def ψ : ℤ⟦X⟧ := jtpSeries 1 3 1
noncomputable def bPhi : ℤ⟦X⟧ := (-2 : ℤ) • jtpSeries 1 5 (-1)
noncomputable def aPsi : ℤ⟦X⟧ := jtpSeries 1 2 1
noncomputable def aPhi : ℤ⟦X⟧ := expandP 3 (by omega) φNeg
noncomputable def bPsi : ℤ⟦X⟧ := expandP 3 (by omega) ψ

lemma f_split2 (d : ℕ) (hd : 1 ≤ d) :
    f d = infProd (fun j => (1 - (X : ℤ⟦X⟧) ^ (2 * d * j + d)) * (1 - (X : ℤ⟦X⟧) ^ (2 * d * (j + 1)))) := by
  ext m
  rw [f, coeff_infProd_eq_range (fun j => agreesOne_one_sub_X_pow hd) (by omega : m ≤ 2 * m),
    coeff_infProd_eq_range (fun j => agreesOne_mul
      (agreesOne_one_sub_X_pow_gen (by nlinarith))
      (agreesOne_one_sub_X_pow (d := 2 * d) (by omega))) (le_refl m)]
  congr 1
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_succ, ih, mul_assoc]
    congr 1; congr 1
    · congr 2; ring
    · congr 2; ring

lemma f_split3 (d : ℕ) (hd : 1 ≤ d) :
    f d = infProd (fun j =>
      (1 - (X : ℤ⟦X⟧) ^ (3 * d * j + d)) *
      (1 - (X : ℤ⟦X⟧) ^ (3 * d * j + 2 * d)) *
      (1 - (X : ℤ⟦X⟧) ^ (3 * d * (j + 1)))) := by
  ext m
  rw [f, coeff_infProd_eq_range (fun j => agreesOne_one_sub_X_pow hd) (by omega : m ≤ 3 * m),
    coeff_infProd_eq_range (fun j => agreesOne_mul (agreesOne_mul
      (agreesOne_one_sub_X_pow_gen (by nlinarith))
      (agreesOne_one_sub_X_pow_gen (by nlinarith)))
      (agreesOne_one_sub_X_pow (d := 3 * d) (by omega))) (le_refl m)]
  congr 1
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 3 * (m + 1) = (3 * m + 2) + 1 by omega, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_succ, ih]
    have e1 : d * (3 * m + 1) = 3 * d * m + d := by ring
    have e2 : d * (3 * m + 1 + 1) = 3 * d * m + 2 * d := by ring
    have e3 : d * (3 * m + 2 + 1) = 3 * d * (m + 1) := by ring
    rw [e1, e2, e3]; ring

lemma f_split4 (d : ℕ) (hd : 1 ≤ d) :
    f d = infProd (fun j =>
      (1 - (X : ℤ⟦X⟧) ^ (4 * d * j + d)) *
      (1 - (X : ℤ⟦X⟧) ^ (4 * d * j + 3 * d)) *
      (1 - (X : ℤ⟦X⟧) ^ (4 * d * j + 2 * d)) *
      (1 - (X : ℤ⟦X⟧) ^ (4 * d * (j + 1)))) := by
  ext m
  rw [f, coeff_infProd_eq_range (fun j => agreesOne_one_sub_X_pow hd) (by omega : m ≤ 4 * m),
    coeff_infProd_eq_range (fun j => agreesOne_mul (agreesOne_mul (agreesOne_mul
      (agreesOne_one_sub_X_pow_gen (by nlinarith))
      (agreesOne_one_sub_X_pow_gen (by nlinarith)))
      (agreesOne_one_sub_X_pow_gen (by nlinarith)))
      (agreesOne_one_sub_X_pow (d := 4 * d) (by omega))) (le_refl m)]
  congr 1
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 4 * (m + 1) = (4 * m + 3) + 1 by omega, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, ih]
    have e1 : d * (4 * m + 1) = 4 * d * m + d := by ring
    have e2 : d * (4 * m + 1 + 1) = 4 * d * m + 2 * d := by ring
    have e3 : d * (4 * m + 2 + 1) = 4 * d * m + 3 * d := by ring
    have e4 : d * (4 * m + 3 + 1) = 4 * d * (m + 1) := by ring
    rw [e1, e2, e3, e4]; ring

lemma f_split6 (d : ℕ) (hd : 1 ≤ d) :
    f d = infProd (fun j =>
      (1 - (X : ℤ⟦X⟧) ^ (6 * d * j + d)) * (1 - (X : ℤ⟦X⟧) ^ (6 * d * j + 2 * d)) *
      (1 - (X : ℤ⟦X⟧) ^ (6 * d * j + 3 * d)) * (1 - (X : ℤ⟦X⟧) ^ (6 * d * j + 4 * d)) *
      (1 - (X : ℤ⟦X⟧) ^ (6 * d * j + 5 * d)) * (1 - (X : ℤ⟦X⟧) ^ (6 * d * (j + 1)))) := by
  ext m
  rw [f, coeff_infProd_eq_range (fun j => agreesOne_one_sub_X_pow hd) (by omega : m ≤ 6 * m),
    coeff_infProd_eq_range (fun j => agreesOne_mul (agreesOne_mul (agreesOne_mul (agreesOne_mul (agreesOne_mul
      (agreesOne_one_sub_X_pow_gen (by nlinarith))
      (agreesOne_one_sub_X_pow_gen (by nlinarith)))
      (agreesOne_one_sub_X_pow_gen (by nlinarith)))
      (agreesOne_one_sub_X_pow_gen (by nlinarith)))
      (agreesOne_one_sub_X_pow_gen (by nlinarith)))
      (agreesOne_one_sub_X_pow (d := 6 * d) (by omega))) (le_refl m)]
  congr 1
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 6 * (m + 1) = (6 * m + 5) + 1 by omega, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_succ, ih]
    have e1 : d * (6 * m + 1) = 6 * d * m + d := by ring
    have e2 : d * (6 * m + 1 + 1) = 6 * d * m + 2 * d := by ring
    have e3 : d * (6 * m + 2 + 1) = 6 * d * m + 3 * d := by ring
    have e4 : d * (6 * m + 3 + 1) = 6 * d * m + 4 * d := by ring
    have e5 : d * (6 * m + 4 + 1) = 6 * d * m + 5 * d := by ring
    have e6 : d * (6 * m + 5 + 1) = 6 * d * (m + 1) := by ring
    rw [e1, e2, e3, e4, e5, e6]; ring

/-- Specialization 1: φNeg * f 2 = f 1 ^ 2. -/
lemma φNeg_mul_f2 : φNeg * f 2 = f 1 ^ 2 := by
  rw [φNeg, ← jtp_eq 1 1 (-1) (by omega) (by omega) (by norm_num), jtpProd, f_split2 1 (by omega), f, sq]
  have h1 := agreesOne_jtpFactor 1 1 (-1) (by omega) (by omega)
  have h2 := fun j => agreesOne_one_sub_X_pow (d := 2) (j := j) (by omega)
  have h3 : ∀ j, AgreesOne j ((1 - (X : ℤ⟦X⟧) ^ (2 * 1 * j + 1)) * (1 - (X : ℤ⟦X⟧) ^ (2 * 1 * (j + 1)))) :=
    fun j => agreesOne_mul (agreesOne_one_sub_X_pow_gen (by omega)) (agreesOne_one_sub_X_pow (d := 2 * 1) (by omega))
  rw [infProd_mul h1 h2, infProd_mul h3 h3]
  congr 1; funext j
  simp only [neg_one_smul, ← sub_eq_add_neg]; ring

/-- Specialization 2: ψ * f 1 = f 2 ^ 2. -/
lemma ψ_mul_f1 : ψ * f 1 = f 2 ^ 2 := by
  rw [ψ, ← jtp_eq 1 3 1 (by omega) (by omega) (by norm_num), jtpProd]
  have h1 := agreesOne_jtpFactor 1 3 1 (by omega) (by omega)
  have h2 : ∀ j, AgreesOne j ((1 - (X : ℤ⟦X⟧) ^ (4 * 1 * j + 1)) * (1 - (X : ℤ⟦X⟧) ^ (4 * 1 * j + 3 * 1)) *
      (1 - (X : ℤ⟦X⟧) ^ (4 * 1 * j + 2 * 1)) * (1 - (X : ℤ⟦X⟧) ^ (4 * 1 * (j + 1)))) := fun j =>
    agreesOne_mul (agreesOne_mul (agreesOne_mul
      (agreesOne_one_sub_X_pow_gen (by omega)) (agreesOne_one_sub_X_pow_gen (by omega)))
      (agreesOne_one_sub_X_pow_gen (by omega))) (agreesOne_one_sub_X_pow (d := 4 * 1) (by omega))
  have hA : ∀ j, AgreesOne j ((1 - (X : ℤ⟦X⟧) ^ (8 * j + 2)) * (1 - (X : ℤ⟦X⟧) ^ (8 * j + 6))) := fun j =>
    agreesOne_mul (agreesOne_one_sub_X_pow_gen (by omega)) (agreesOne_one_sub_X_pow_gen (by omega))
  have hB : ∀ j, AgreesOne j (1 - (X : ℤ⟦X⟧) ^ (4 * (j + 1))) :=
    fun j => agreesOne_one_sub_X_pow (d := 4) (by omega)
  have hC : ∀ j, AgreesOne j ((1 - (X : ℤ⟦X⟧) ^ (2 * 2 * j + 2)) * (1 - (X : ℤ⟦X⟧) ^ (2 * 2 * (j + 1)))) := fun j =>
    agreesOne_mul (agreesOne_one_sub_X_pow_gen (by omega)) (agreesOne_one_sub_X_pow (d := 2 * 2) (by omega))
  have hD : ∀ j, AgreesOne j ((1 - (X : ℤ⟦X⟧) ^ (2 * 4 * j + 4)) * (1 - (X : ℤ⟦X⟧) ^ (2 * 4 * (j + 1)))) := fun j =>
    agreesOne_mul (agreesOne_one_sub_X_pow_gen (by omega)) (agreesOne_one_sub_X_pow (d := 2 * 4) (by omega))
  have hstep1 : infProd (fun k =>
      (1 - (X : ℤ⟦X⟧) ^ ((1 + 3) * (k + 1))) * (1 + (1 : ℤ) • (X : ℤ⟦X⟧) ^ ((1 + 3) * k + 3)) *
      (1 + (1 : ℤ) • (X : ℤ⟦X⟧) ^ ((1 + 3) * k + 1))) * f 1 =
      infProd (fun j => (1 - (X : ℤ⟦X⟧) ^ (8 * j + 2)) * (1 - (X : ℤ⟦X⟧) ^ (8 * j + 6))) * f 4 * f 2 := by
    have hL : infProd (fun k =>
        (1 - (X : ℤ⟦X⟧) ^ ((1 + 3) * (k + 1))) * (1 + (1 : ℤ) • (X : ℤ⟦X⟧) ^ ((1 + 3) * k + 3)) *
        (1 + (1 : ℤ) • (X : ℤ⟦X⟧) ^ ((1 + 3) * k + 1))) * f 1 =
        infProd (fun j =>
          ((1 - (X : ℤ⟦X⟧) ^ ((1 + 3) * (j + 1))) * (1 + (1 : ℤ) • (X : ℤ⟦X⟧) ^ ((1 + 3) * j + 3)) *
            (1 + (1 : ℤ) • (X : ℤ⟦X⟧) ^ ((1 + 3) * j + 1))) *
          ((1 - (X : ℤ⟦X⟧) ^ (4 * 1 * j + 1)) * (1 - (X : ℤ⟦X⟧) ^ (4 * 1 * j + 3 * 1)) *
            (1 - (X : ℤ⟦X⟧) ^ (4 * 1 * j + 2 * 1)) * (1 - (X : ℤ⟦X⟧) ^ (4 * 1 * (j + 1))))) := by
      rw [f_split4 1 (by omega)]; exact infProd_mul h1 h2
    have hR1 : infProd (fun j => (1 - (X : ℤ⟦X⟧) ^ (8 * j + 2)) * (1 - (X : ℤ⟦X⟧) ^ (8 * j + 6))) * f 4 =
        infProd (fun j => ((1 - (X : ℤ⟦X⟧) ^ (8 * j + 2)) * (1 - (X : ℤ⟦X⟧) ^ (8 * j + 6))) *
          (1 - (X : ℤ⟦X⟧) ^ (4 * (j + 1)))) :=
      infProd_mul hA hB
    have hR2 : infProd (fun j => ((1 - (X : ℤ⟦X⟧) ^ (8 * j + 2)) * (1 - (X : ℤ⟦X⟧) ^ (8 * j + 6))) *
          (1 - (X : ℤ⟦X⟧) ^ (4 * (j + 1)))) * f 2 =
        infProd (fun j => (((1 - (X : ℤ⟦X⟧) ^ (8 * j + 2)) * (1 - (X : ℤ⟦X⟧) ^ (8 * j + 6))) *
          (1 - (X : ℤ⟦X⟧) ^ (4 * (j + 1)))) *
          ((1 - (X : ℤ⟦X⟧) ^ (2 * 2 * j + 2)) * (1 - (X : ℤ⟦X⟧) ^ (2 * 2 * (j + 1))))) := by
      rw [f_split2 2 (by omega)]; exact infProd_mul (fun j => agreesOne_mul (hA j) (hB j)) hC
    rw [hL, hR1, hR2]
    refine congrArg infProd (funext fun j => ?_)
    simp only [one_smul]
    have e1 : (X : ℤ⟦X⟧) ^ (8 * j + 2) = (X : ℤ⟦X⟧) ^ (4 * j + 1) * (X : ℤ⟦X⟧) ^ (4 * j + 1) := by
      rw [← pow_add]; congr 1; omega
    have e2 : (X : ℤ⟦X⟧) ^ (8 * j + 6) = (X : ℤ⟦X⟧) ^ (4 * j + 3) * (X : ℤ⟦X⟧) ^ (4 * j + 3) := by
      rw [← pow_add]; congr 1; omega
    have e3 : 2 * 2 * j + 2 = 4 * j + 2 := by omega
    have e4 : 2 * 2 * (j + 1) = 4 * (j + 1) := by omega
    have e5 : (1 + 3) * (j + 1) = 4 * (j + 1) := by omega
    have e6 : (1 + 3) * j + 3 = 4 * j + 3 := by omega
    have e7 : (1 + 3) * j + 1 = 4 * j + 1 := by omega
    have e8 : 4 * 1 * j + 1 = 4 * j + 1 := by omega
    have e9 : 4 * 1 * j + 3 * 1 = 4 * j + 3 := by omega
    have e10 : 4 * 1 * j + 2 * 1 = 4 * j + 2 := by omega
    have e11 : 4 * 1 * (j + 1) = 4 * (j + 1) := by omega
    rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11]
    set a1 := (X : ℤ⟦X⟧) ^ (4 * j + 1); set a2 := (X : ℤ⟦X⟧) ^ (4 * j + 2)
    set a3 := (X : ℤ⟦X⟧) ^ (4 * j + 3); set a4 := (X : ℤ⟦X⟧) ^ (4 * (j + 1))
    ring
  have hstep2 : infProd (fun j => (1 - (X : ℤ⟦X⟧) ^ (8 * j + 2)) * (1 - (X : ℤ⟦X⟧) ^ (8 * j + 6))) * f 4 = f 2 := by
    rw [f_split2 4 (by omega), infProd_mul hA hD, f_split4 2 (by omega)]
    refine congrArg infProd (funext fun j => ?_)
    have e1 : 2 * 4 * j + 4 = 8 * j + 4 := by omega
    have e2 : 2 * 4 * (j + 1) = 8 * (j + 1) := by omega
    have e3 : 4 * 2 * j + 2 = 8 * j + 2 := by omega
    have e4 : 4 * 2 * j + 3 * 2 = 8 * j + 6 := by omega
    have e5 : 4 * 2 * j + 2 * 2 = 8 * j + 4 := by omega
    have e6 : 4 * 2 * (j + 1) = 8 * (j + 1) := by omega
    rw [e1, e2, e3, e4, e5, e6]
    set b1 := (X : ℤ⟦X⟧) ^ (8 * j + 2); set b2 := (X : ℤ⟦X⟧) ^ (8 * j + 4)
    set b3 := (X : ℤ⟦X⟧) ^ (8 * j + 6); set b4 := (X : ℤ⟦X⟧) ^ (8 * (j + 1))
    ring
  rw [hstep1, hstep2, sq]

/-- Specialization 3: bPhi * f 2 * f 3 = (-2 : ℤ) • (f 1 * f 6 ^ 2). -/
lemma bPhi_mul_f2_f3 : bPhi * f 2 * f 3 = (-2 : ℤ) • (f 1 * f 6 ^ 2) := by
  rw [bPhi, smul_mul_assoc, smul_mul_assoc]
  congr 1
  rw [← jtp_eq 1 5 (-1) (by omega) (by omega) (by norm_num), jtpProd]
  rw [f_split3 2 (by omega), f_split2 3 (by omega), f_split6 1 (by omega), sq, f]
  have h1 := agreesOne_jtpFactor 1 5 (-1) (by omega) (by omega)
  have h2 : ∀ j, AgreesOne j ((1 - (X : ℤ⟦X⟧) ^ (3 * 2 * j + 2)) *
      (1 - (X : ℤ⟦X⟧) ^ (3 * 2 * j + 2 * 2)) * (1 - (X : ℤ⟦X⟧) ^ (3 * 2 * (j + 1)))) := fun j =>
    agreesOne_mul (agreesOne_mul (agreesOne_one_sub_X_pow_gen (by omega)) (agreesOne_one_sub_X_pow_gen (by omega)))
      (agreesOne_one_sub_X_pow (d := 3 * 2) (by omega))
  have h3 : ∀ j, AgreesOne j ((1 - (X : ℤ⟦X⟧) ^ (2 * 3 * j + 3)) * (1 - (X : ℤ⟦X⟧) ^ (2 * 3 * (j + 1)))) :=
    fun j => agreesOne_mul (agreesOne_one_sub_X_pow_gen (by omega)) (agreesOne_one_sub_X_pow (d := 2 * 3) (by omega))
  have h4 : ∀ j, AgreesOne j ((1 - (X : ℤ⟦X⟧) ^ (6 * 1 * j + 1)) * (1 - (X : ℤ⟦X⟧) ^ (6 * 1 * j + 2 * 1)) *
      (1 - (X : ℤ⟦X⟧) ^ (6 * 1 * j + 3 * 1)) * (1 - (X : ℤ⟦X⟧) ^ (6 * 1 * j + 4 * 1)) *
      (1 - (X : ℤ⟦X⟧) ^ (6 * 1 * j + 5 * 1)) * (1 - (X : ℤ⟦X⟧) ^ (6 * 1 * (j + 1)))) := fun j =>
    agreesOne_mul (agreesOne_mul (agreesOne_mul (agreesOne_mul (agreesOne_mul
      (agreesOne_one_sub_X_pow_gen (by omega)) (agreesOne_one_sub_X_pow_gen (by omega)))
      (agreesOne_one_sub_X_pow_gen (by omega))) (agreesOne_one_sub_X_pow_gen (by omega)))
      (agreesOne_one_sub_X_pow_gen (by omega))) (agreesOne_one_sub_X_pow (d := 6 * 1) (by omega))
  have h5 := fun j => agreesOne_one_sub_X_pow (d := 6) (j := j) (by omega)
  rw [infProd_mul h1 h2, infProd_mul (fun j => agreesOne_mul (h1 j) (h2 j)) h3,
    infProd_mul h5 h5, infProd_mul h4 (fun j => agreesOne_mul (h5 j) (h5 j))]
  congr 1; funext j
  simp only [neg_one_smul, ← sub_eq_add_neg]; ring

/-- Specialization 4: aPsi * f 1 * f 6 = f 2 * f 3 ^ 2. -/
lemma aPsi_mul_f1_f6 : aPsi * f 1 * f 6 = f 2 * f 3 ^ 2 := by
  rw [aPsi, ← jtp_eq 1 2 1 (by omega) (by omega) (by norm_num), jtpProd]
  rw [f_split3 1 (by omega), f_split3 2 (by omega), sq, f, f]
  have h1 := agreesOne_jtpFactor 1 2 1 (by omega) (by omega)
  have h2 : ∀ j, AgreesOne j ((1 - (X : ℤ⟦X⟧) ^ (3 * 1 * j + 1)) *
      (1 - (X : ℤ⟦X⟧) ^ (3 * 1 * j + 2 * 1)) * (1 - (X : ℤ⟦X⟧) ^ (3 * 1 * (j + 1)))) := fun j =>
    agreesOne_mul (agreesOne_mul (agreesOne_one_sub_X_pow_gen (by omega)) (agreesOne_one_sub_X_pow_gen (by omega)))
      (agreesOne_one_sub_X_pow (d := 3 * 1) (by omega))
  have h3 := fun j => agreesOne_one_sub_X_pow (d := 6) (j := j) (by omega)
  have h4 : ∀ j, AgreesOne j ((1 - (X : ℤ⟦X⟧) ^ (3 * 2 * j + 2)) *
      (1 - (X : ℤ⟦X⟧) ^ (3 * 2 * j + 2 * 2)) * (1 - (X : ℤ⟦X⟧) ^ (3 * 2 * (j + 1)))) := fun j =>
    agreesOne_mul (agreesOne_mul (agreesOne_one_sub_X_pow_gen (by omega)) (agreesOne_one_sub_X_pow_gen (by omega)))
      (agreesOne_one_sub_X_pow (d := 3 * 2) (by omega))
  have h5 := fun j => agreesOne_one_sub_X_pow (d := 3) (j := j) (by omega)
  rw [infProd_mul h1 h2, infProd_mul (fun j => agreesOne_mul (h1 j) (h2 j)) h3,
    infProd_mul h5 h5, infProd_mul h4 (fun j => agreesOne_mul (h5 j) (h5 j))]
  congr 1; funext j
  simp only [one_smul]
  have e1 : (X : ℤ⟦X⟧) ^ (3 * 2 * j + 2) = (X : ℤ⟦X⟧) ^ (3 * j + 1) * (X : ℤ⟦X⟧) ^ (3 * j + 1) := by
    rw [← pow_add]; congr 1; omega
  have e2 : (X : ℤ⟦X⟧) ^ (3 * 2 * j + 2 * 2) = (X : ℤ⟦X⟧) ^ (3 * j + 2) * (X : ℤ⟦X⟧) ^ (3 * j + 2) := by
    rw [← pow_add]; congr 1; omega
  rw [e1, e2]; ring

/-! Derived algebraic relations -/

lemma φNeg_mul_ψ : φNeg * ψ = f 1 * f 2 := by
  apply mul_left_cancel₀ (mul_ne_zero (f_ne_zero 1 (by omega)) (f_ne_zero 2 (by omega)))
  calc f 1 * f 2 * (φNeg * ψ)
      = (φNeg * f 2) * (ψ * f 1) := by ring
    _ = f 1 ^ 2 * f 2 ^ 2 := by rw [φNeg_mul_f2, ψ_mul_f1]
    _ = f 1 * f 2 * (f 1 * f 2) := by ring

lemma aPhi_mul_bPsi : aPhi * bPsi = f 3 * f 6 := by
  rw [aPhi, bPsi, ← map_mul, φNeg_mul_ψ, map_mul, expandP_f 3 1 (by omega) (by omega),
    expandP_f 3 2 (by omega) (by omega)]

lemma bPhi_mul_aPsi : bPhi * aPsi = (-2 : ℤ) • (aPhi * bPsi) := by
  rw [aPhi_mul_bPsi]
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (f_ne_zero 1 (by omega)) (f_ne_zero 2 (by omega)))
    (mul_ne_zero (f_ne_zero 3 (by omega)) (f_ne_zero 6 (by omega))))
  calc f 1 * f 2 * (f 3 * f 6) * (bPhi * aPsi)
      = (bPhi * f 2 * f 3) * (aPsi * f 1 * f 6) := by ring
    _ = ((-2 : ℤ) • (f 1 * f 6 ^ 2)) * (f 2 * f 3 ^ 2) := by rw [bPhi_mul_f2_f3, aPsi_mul_f1_f6]
    _ = f 1 * f 2 * (f 3 * f 6) * ((-2 : ℤ) • (f 3 * f 6)) := by simp only [zsmul_eq_mul]; ring

/-! 3-dissections of φNeg and ψ -/

lemma jtpExp_11 (k : ℤ) : jtpExp 1 1 k = k.natAbs ^ 2 := by
  cases k with
  | ofNat n =>
    change (1 + 1) * (n * (n - 1) / 2) + 1 * n = n ^ 2
    have h2 : 2 * (n * (n - 1) / 2) = n * (n - 1) :=
      Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self n))
    rw [show 1 + 1 = 2 by rfl, h2]
    cases n with
    | zero => simp
    | succ m => simp only [Nat.add_sub_cancel]; ring
  | negSucc m =>
    change (1 + 1) * ((m + 1) * m / 2) + 1 * (m + 1) = (m + 1) ^ 2
    have h2 : 2 * ((m + 1) * m / 2) = (m + 1) * m :=
      Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self (m + 1)))
    rw [show 1 + 1 = 2 by rfl, h2]; ring

lemma jtpExp_15 (k : ℤ) : (jtpExp 1 5 k : ℤ) = 3 * k ^ 2 + 2 * k := by
  cases k with
  | ofNat n =>
    simp only [jtpExp, Int.ofNat_eq_natCast]
    have h2 : 2 * (n * (n - 1) / 2) = n * (n - 1) :=
      Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self n))
    have h6 : (1 + 5) * (n * (n - 1) / 2) = 3 * (n * (n - 1)) := by omega
    rw [h6]
    cases n with
    | zero => simp
    | succ m => simp only [Nat.add_sub_cancel]; push_cast; ring
  | negSucc m =>
    simp only [jtpExp, Int.negSucc_eq]
    have h2 : 2 * ((m + 1) * m / 2) = (m + 1) * m :=
      Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self (m + 1)))
    have h6 : (1 + 5) * ((m + 1) * m / 2) = 3 * ((m + 1) * m) := by omega
    rw [h6]; push_cast; ring

lemma jtpExp_13 (k : ℤ) : (jtpExp 1 3 k : ℤ) = 2 * k ^ 2 + k := by
  cases k with
  | ofNat n =>
    simp only [jtpExp, Int.ofNat_eq_natCast]
    have h2 : 2 * (n * (n - 1) / 2) = n * (n - 1) :=
      Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self n))
    have h4 : (1 + 3) * (n * (n - 1) / 2) = 2 * (n * (n - 1)) := by omega
    rw [h4]
    cases n with
    | zero => simp
    | succ m => simp only [Nat.add_sub_cancel]; push_cast; ring
  | negSucc m =>
    simp only [jtpExp, Int.negSucc_eq]
    have h2 : 2 * ((m + 1) * m / 2) = (m + 1) * m :=
      Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self (m + 1)))
    have h4 : (1 + 3) * ((m + 1) * m / 2) = 2 * ((m + 1) * m) := by omega
    rw [h4]; push_cast; ring

lemma jtpExp_12 (k : ℤ) : 2 * (jtpExp 1 2 k : ℤ) = 3 * k ^ 2 + k := by
  cases k with
  | ofNat n =>
    have hnat : 2 * jtpExp 1 2 (Int.ofNat n) = 3 * (n * (n - 1)) + 4 * n := by
      simp only [jtpExp]
      have h2 : 2 * (n * (n - 1) / 2) = n * (n - 1) :=
        Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self n))
      omega
    have hZ : (2 * jtpExp 1 2 (Int.ofNat n) : ℕ) = 3 * (n * (n - 1)) + 4 * n := hnat
    have hZ' : 2 * (jtpExp 1 2 (Int.ofNat n) : ℤ) = ((3 * (n * (n - 1)) + 4 * n : ℕ) : ℤ) := by
      exact_mod_cast hZ
    rw [hZ']; simp only [Int.ofNat_eq_natCast]
    cases n with
    | zero => simp
    | succ m => simp only [Nat.add_sub_cancel]; push_cast; ring
  | negSucc m =>
    have hnat : 2 * jtpExp 1 2 (Int.negSucc m) = 3 * ((m + 1) * m) + 2 * (m + 1) := by
      simp only [jtpExp]
      have h2 : 2 * ((m + 1) * m / 2) = (m + 1) * m :=
        Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self (m + 1)))
      omega
    have hZ' : 2 * (jtpExp 1 2 (Int.negSucc m) : ℤ) = ((3 * ((m + 1) * m) + 2 * (m + 1) : ℕ) : ℤ) := by
      exact_mod_cast hnat
    rw [hZ']; simp only [Int.negSucc_eq]; push_cast; ring

lemma φNeg_dissect : φNeg = expandP 3 (by omega) aPhi + X * expandP 3 (by omega) bPhi := by
  ext m
  rw [map_add]
  have hmod : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases hmod with hm0 | hm1 | hm2
  · rcases Nat.dvd_of_mod_eq_zero hm0 with ⟨q, rfl⟩
    have hX0 : coeff (3 * q) (X * expandP 3 (by omega) bPhi) = 0 := by
      cases q with
      | zero => rw [mul_zero, coeff_zero_eq_constantCoeff, map_mul, constantCoeff_X, zero_mul]
      | succ q =>
        rw [show 3 * (q + 1) = (3 * q + 2) + 1 by omega, coeff_succ_X_mul, coeff_expandP,
          if_neg (by omega)]
    rw [hX0, add_zero, coeff_expandP, if_pos (dvd_mul_right 3 q), Nat.mul_div_right q (by omega),
      aPhi, coeff_expandP]
    simp only [φNeg, jtpSeries, coeff_mk]
    by_cases hq3 : 3 ∣ q
    · rcases hq3 with ⟨r, rfl⟩
      rw [if_pos (dvd_mul_right 3 r), Nat.mul_div_right r (by omega)]
      symm
      refine Finset.sum_bij_ne_zero (fun j _ _ => 3 * j) ?_ ?_ ?_ ?_
      · intro j hj _
        simp only [Finset.mem_Icc] at hj
        exact Finset.mem_Icc.mpr (by omega)
      · intro j1 _ _ j2 _ _ h; omega
      · intro k _ hne
        have hkeq : jtpExp 1 1 k = 3 * (3 * r) := by by_contra h; exact hne (by simp [h])
        rw [jtpExp_11] at hkeq
        have h3k : 3 ∣ k.natAbs := Nat.Prime.dvd_of_dvd_pow Nat.prime_three ⟨3 * r, by omega⟩
        have h3kZ : (3 : ℤ) ∣ k := Int.dvd_natAbs.mp (by exact_mod_cast h3k)
        rcases h3kZ with ⟨j, rfl⟩
        have hjeq : jtpExp 1 1 j = r := by
          rw [jtpExp_11]
          have habs : (3 * j).natAbs = 3 * j.natAbs := by rw [Int.natAbs_mul]; rfl
          rw [habs, mul_pow] at hkeq; omega
        have habs := jtpExp_ge_abs 1 1 (by omega) (by omega) j
        refine ⟨j, Finset.mem_Icc.mpr (by omega), ?_, rfl⟩
        simp [hjeq]
      · intro j _ _
        rw [jtpExp_11, jtpExp_11]
        have habs : (3 * j).natAbs = 3 * j.natAbs := by rw [Int.natAbs_mul]; rfl
        rw [habs, mul_pow]
        have hiff : (3 ^ 2 * j.natAbs ^ 2 = 3 * (3 * r)) ↔ (j.natAbs ^ 2 = r) := by omega
        simp only [hiff]
        split_ifs
        · rw [pow_mul]; norm_num
        · rfl
    · rw [if_neg hq3]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [jtpExp_11, if_neg]
      intro hsq
      have h3k : 3 ∣ k.natAbs := Nat.Prime.dvd_of_dvd_pow Nat.prime_three ⟨q, by omega⟩
      rcases h3k with ⟨t, ht⟩
      rw [ht] at hsq
      exact hq3 ⟨t ^ 2, by nlinarith⟩
  · have hm_eq : m = 3 * (m / 3) + 1 := by omega
    set q := m / 3
    rw [hm_eq, coeff_expandP, if_neg (by omega : ¬ 3 ∣ 3 * q + 1), zero_add,
      coeff_succ_X_mul, coeff_expandP, if_pos (dvd_mul_right 3 q), Nat.mul_div_right q (by omega),
      bPhi, map_zsmul, zsmul_eq_mul]
    simp only [φNeg, jtpSeries, coeff_mk]
    have h15_eq : ∀ j : ℤ, (jtpExp 1 1 (3 * j + 1) = 3 * q + 1) ↔ (jtpExp 1 5 j = q) := by
      intro j
      have h1 : (jtpExp 1 1 (3 * j + 1) : ℤ) = (3 * j + 1) ^ 2 := by
        rw [jtpExp_11]; push_cast; exact sq_abs (3 * j + 1)
      have h2 := jtpExp_15 j
      constructor <;> intro h <;> zify at h ⊢ <;> linarith
    have h15_neg : ∀ j : ℤ, (jtpExp 1 1 (-(3 * j + 1)) = 3 * q + 1) ↔ (jtpExp 1 5 j = q) := by
      intro j; rw [jtpExp_11, Int.natAbs_neg, ← jtpExp_11, h15_eq]
    have hsign : ∀ j : ℤ, (-1 : ℤ) ^ (3 * j + 1).natAbs = -((-1 : ℤ) ^ j.natAbs) := by
      intro j
      have hpar : (3 * j + 1).natAbs % 2 ≠ j.natAbs % 2 := by omega
      have h1 : (-1 : ℤ) ^ (3 * j + 1).natAbs = if (3 * j + 1).natAbs % 2 = 0 then 1 else -1 := by
        rcases Nat.even_or_odd (3 * j + 1).natAbs with ⟨t, ht⟩ | ⟨t, ht⟩
        · rw [ht, ← two_mul, pow_mul]; simp
        · rw [ht, pow_add, pow_mul]; simp
      have h2 : (-1 : ℤ) ^ j.natAbs = if j.natAbs % 2 = 0 then 1 else -1 := by
        rcases Nat.even_or_odd j.natAbs with ⟨t, ht⟩ | ⟨t, ht⟩
        · rw [ht, ← two_mul, pow_mul]; simp
        · rw [ht, pow_add, pow_mul]; simp
      rw [h1, h2]; split_ifs <;> omega
    have hsplit : ∑ k ∈ Finset.Icc (-((3 * q + 1 : ℕ) : ℤ)) ((3 * q + 1 : ℕ) : ℤ),
        (if jtpExp 1 1 k = 3 * q + 1 then (-1 : ℤ) ^ k.natAbs else 0) =
        ∑ k ∈ (Finset.Icc (-((3 * q + 1 : ℕ) : ℤ)) ((3 * q + 1 : ℕ) : ℤ)).filter (fun k => k % 3 = 1),
          (if jtpExp 1 1 k = 3 * q + 1 then (-1 : ℤ) ^ k.natAbs else 0) +
        ∑ k ∈ (Finset.Icc (-((3 * q + 1 : ℕ) : ℤ)) ((3 * q + 1 : ℕ) : ℤ)).filter (fun k => k % 3 = 2),
          (if jtpExp 1 1 k = 3 * q + 1 then (-1 : ℤ) ^ k.natAbs else 0) := by
      have hdisj : Disjoint
          ((Finset.Icc (-((3 * q + 1 : ℕ) : ℤ)) ((3 * q + 1 : ℕ) : ℤ)).filter (fun k => k % 3 = 1))
          ((Finset.Icc (-((3 * q + 1 : ℕ) : ℤ)) ((3 * q + 1 : ℕ) : ℤ)).filter (fun k => k % 3 = 2)) := by
        rw [Finset.disjoint_filter]; intro k _ h1 h2; omega
      rw [← Finset.sum_union hdisj]
      symm
      refine Finset.sum_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        fun k hk hnot => ?_
      simp only [Finset.mem_union, Finset.mem_filter, not_or, not_and] at hnot
      have hk1 : k % 3 ≠ 1 := hnot.1 hk
      have hk2 : k % 3 ≠ 2 := hnot.2 hk
      have hk0 : k % 3 = 0 := by omega
      rw [jtpExp_11, if_neg]
      intro hsq
      have h3k : 3 ∣ k.natAbs := by omega
      rcases h3k with ⟨t, ht⟩
      rw [ht] at hsq
      have : (3 * t) ^ 2 = 3 * (3 * t ^ 2) := by ring
      omega
    rw [hsplit]
    have hsum1 : ∑ k ∈ (Finset.Icc (-((3 * q + 1 : ℕ) : ℤ)) ((3 * q + 1 : ℕ) : ℤ)).filter (fun k => k % 3 = 1),
        (if jtpExp 1 1 k = 3 * q + 1 then (-1 : ℤ) ^ k.natAbs else 0) =
        - ∑ j ∈ Finset.Icc (-(q : ℤ)) q, (if jtpExp 1 5 j = q then (-1 : ℤ) ^ j.natAbs else 0) := by
      rw [← Finset.sum_neg_distrib]
      symm
      refine Finset.sum_bij_ne_zero (fun j _ _ => 3 * j + 1) ?_ ?_ ?_ ?_
      · intro j hj _
        simp only [Finset.mem_Icc] at hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by omega), by omega⟩
      · intro j1 _ _ j2 _ _ h; omega
      · intro k hk hne
        rcases Finset.mem_filter.mp hk with ⟨_, hk1⟩
        have hkeq : jtpExp 1 1 k = 3 * q + 1 := by by_contra h; exact hne (by simp [h])
        refine ⟨(k - 1) / 3, ?_, ?_, ?_⟩
        · have hj15 : jtpExp 1 5 ((k - 1) / 3) = q := (h15_eq _).mp (by rwa [show 3 * ((k - 1) / 3) + 1 = k by omega])
          have habs := jtpExp_ge_abs 1 5 (by omega) (by omega) ((k - 1) / 3)
          exact Finset.mem_Icc.mpr (by omega)
        · have hj15 : jtpExp 1 5 ((k - 1) / 3) = q := (h15_eq _).mp (by rwa [show 3 * ((k - 1) / 3) + 1 = k by omega])
          simp [hj15]
        · omega
      · intro j _ _
        by_cases hj : jtpExp 1 5 j = q
        · simp [hj, (h15_eq j).mpr hj, hsign j]
        · have hj' : jtpExp 1 1 (3 * j + 1) ≠ 3 * q + 1 := fun h => hj ((h15_eq j).mp h)
          simp [hj, hj']
    have hsum2 : ∑ k ∈ (Finset.Icc (-((3 * q + 1 : ℕ) : ℤ)) ((3 * q + 1 : ℕ) : ℤ)).filter (fun k => k % 3 = 2),
        (if jtpExp 1 1 k = 3 * q + 1 then (-1 : ℤ) ^ k.natAbs else 0) =
        - ∑ j ∈ Finset.Icc (-(q : ℤ)) q, (if jtpExp 1 5 j = q then (-1 : ℤ) ^ j.natAbs else 0) := by
      rw [← Finset.sum_neg_distrib]
      symm
      refine Finset.sum_bij_ne_zero (fun j _ _ => -(3 * j + 1)) ?_ ?_ ?_ ?_
      · intro j hj _
        simp only [Finset.mem_Icc] at hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by omega), by omega⟩
      · intro j1 _ _ j2 _ _ h; omega
      · intro k hk hne
        rcases Finset.mem_filter.mp hk with ⟨_, hk2⟩
        have hkeq : jtpExp 1 1 k = 3 * q + 1 := by by_contra h; exact hne (by simp [h])
        refine ⟨(-k - 1) / 3, ?_, ?_, ?_⟩
        · have hj15 : jtpExp 1 5 ((-k - 1) / 3) = q :=
            (h15_neg _).mp (by rwa [show -(3 * ((-k - 1) / 3) + 1) = k by omega])
          have habs := jtpExp_ge_abs 1 5 (by omega) (by omega) ((-k - 1) / 3)
          exact Finset.mem_Icc.mpr (by omega)
        · have hj15 : jtpExp 1 5 ((-k - 1) / 3) = q :=
            (h15_neg _).mp (by rwa [show -(3 * ((-k - 1) / 3) + 1) = k by omega])
          simp [hj15]
        · omega
      · intro j _ _
        by_cases hj : jtpExp 1 5 j = q
        · have h1 := (h15_neg j).mpr hj
          rw [if_pos hj, if_pos h1, Int.natAbs_neg, hsign j]
        · have hj' : jtpExp 1 1 (-(3 * j + 1)) ≠ 3 * q + 1 := fun h => hj ((h15_neg j).mp h)
          rw [if_neg hj, if_neg hj', neg_zero]
    rw [hsum1, hsum2]; ring
  · have hm_eq : m = 3 * (m / 3) + 2 := by omega
    set q := m / 3
    rw [hm_eq, coeff_expandP, if_neg (by omega : ¬ 3 ∣ 3 * q + 2), zero_add,
      show 3 * q + 2 = (3 * q + 1) + 1 by omega, coeff_succ_X_mul, coeff_expandP,
      if_neg (by omega)]
    simp only [φNeg, jtpSeries, coeff_mk]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [jtpExp_11, if_neg]
    intro hsq
    have hmod3 : k.natAbs % 3 = 0 ∨ k.natAbs % 3 = 1 ∨ k.natAbs % 3 = 2 := by omega
    rcases hmod3 with h0 | h1 | h2
    · have : (k.natAbs ^ 2) % 3 = 0 := by rw [pow_two, Nat.mul_mod, h0]
      omega
    · have : (k.natAbs ^ 2) % 3 = 1 := by rw [pow_two, Nat.mul_mod, h1]
      omega
    · have : (k.natAbs ^ 2) % 3 = 1 := by rw [pow_two, Nat.mul_mod, h2]
      omega

lemma mod3_2k2_add_k (k : ℤ) : (2 * k ^ 2 + k) % 3 = if k % 3 = 2 then 1 else 0 := by
  have hk : k = 3 * (k / 3) + k % 3 := by omega
  have hcases : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hcases with h | h | h
  · rw [h]; simp only [show (0 : ℤ) ≠ 2 by decide, ↓reduceIte]
    have heq : 2 * k ^ 2 + k = 3 * (6 * (k / 3) ^ 2 + k / 3) := by
      have hk' : k = 3 * (k / 3) := by omega
      conv_lhs => rw [hk']
      ring
    rw [heq]; omega
  · rw [h]; simp only [show (1 : ℤ) ≠ 2 by decide, ↓reduceIte]
    have heq : 2 * k ^ 2 + k = 3 * (6 * (k / 3) ^ 2 + 5 * (k / 3) + 1) := by
      have hk' : k = 3 * (k / 3) + 1 := by omega
      conv_lhs => rw [hk']
      ring
    rw [heq]; omega
  · rw [h]; simp only [↓reduceIte]
    have heq : 2 * k ^ 2 + k = 3 * (6 * (k / 3) ^ 2 + 9 * (k / 3) + 3) + 1 := by
      have hk' : k = 3 * (k / 3) + 2 := by omega
      conv_lhs => rw [hk']
      ring
    rw [heq]; omega

lemma ψ_dissect : ψ = expandP 3 (by omega) aPsi + X * expandP 3 (by omega) bPsi := by
  ext m
  rw [map_add]
  have hmod : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases hmod with hm0 | hm1 | hm2
  · rcases Nat.dvd_of_mod_eq_zero hm0 with ⟨q, rfl⟩
    have hX0 : coeff (3 * q) (X * expandP 3 (by omega) bPsi) = 0 := by
      cases q with
      | zero => rw [mul_zero, coeff_zero_eq_constantCoeff, map_mul, constantCoeff_X, zero_mul]
      | succ q =>
        rw [show 3 * (q + 1) = (3 * q + 2) + 1 by omega, coeff_succ_X_mul, coeff_expandP,
          if_neg (by omega)]
    rw [hX0, add_zero, coeff_expandP, if_pos (dvd_mul_right 3 q), Nat.mul_div_right q (by omega)]
    simp only [ψ, aPsi, jtpSeries, coeff_mk]
    have h12_even : ∀ j : ℤ, jtpExp 1 3 (3 * j) = 3 * jtpExp 1 2 (2 * j) := by
      intro j; have h1 := jtpExp_13 (3 * j); have h2 := jtpExp_12 (2 * j); zify; linarith
    have h12_odd : ∀ j : ℤ, jtpExp 1 3 (3 * j + 1) = 3 * jtpExp 1 2 (-2 * j - 1) := by
      intro j; have h1 := jtpExp_13 (3 * j + 1); have h2 := jtpExp_12 (-2 * j - 1); zify; linarith
    symm
    refine Finset.sum_bij_ne_zero
      (fun t _ _ => if t % 2 = 0 then 3 * (t / 2) else 3 * (-(t + 1) / 2) + 1) ?_ ?_ ?_ ?_
    · intro t _ hne
      have hteq : jtpExp 1 2 t = q := by by_contra h; exact hne (by simp [h])
      split_ifs with hev
      · have he : jtpExp 1 3 (3 * (t / 2)) = 3 * q := by
          rw [h12_even, show 2 * (t / 2) = t by omega, hteq]
        have habs := jtpExp_ge_abs 1 3 (by omega) (by omega) (3 * (t / 2))
        exact Finset.mem_Icc.mpr (by omega)
      · have ho : jtpExp 1 3 (3 * (-(t + 1) / 2) + 1) = 3 * q := by
          rw [h12_odd, show -2 * (-(t + 1) / 2) - 1 = t by omega, hteq]
        have habs := jtpExp_ge_abs 1 3 (by omega) (by omega) (3 * (-(t + 1) / 2) + 1)
        exact Finset.mem_Icc.mpr (by omega)
    · intro t1 _ _ t2 _ _ h
      split_ifs at h with h1 h2 <;> omega
    · intro k _ hne
      have hkeq : jtpExp 1 3 k = 3 * q := by by_contra h; exact hne (by simp [h])
      have hk13 := jtpExp_13 k
      have hkmod : k % 3 = 0 ∨ k % 3 = 1 := by
        have hm := mod3_2k2_add_k k
        split_ifs at hm with h2 <;> omega
      rcases hkmod with hk0 | hk1
      · refine ⟨2 * (k / 3), ?_, ?_, ?_⟩
        · have he : jtpExp 1 2 (2 * (k / 3)) = q := by
            have := h12_even (k / 3); rw [show 3 * (k / 3) = k by omega, hkeq] at this; omega
          have habs := jtpExp_ge_abs 1 2 (by omega) (by omega) (2 * (k / 3))
          exact Finset.mem_Icc.mpr (by omega)
        · have he : jtpExp 1 2 (2 * (k / 3)) = q := by
            have := h12_even (k / 3); rw [show 3 * (k / 3) = k by omega, hkeq] at this; omega
          simp [he]
        · rw [if_pos (by omega)]; omega
      · refine ⟨-2 * ((k - 1) / 3) - 1, ?_, ?_, ?_⟩
        · have ho : jtpExp 1 2 (-2 * ((k - 1) / 3) - 1) = q := by
            have := h12_odd ((k - 1) / 3); rw [show 3 * ((k - 1) / 3) + 1 = k by omega, hkeq] at this; omega
          have habs := jtpExp_ge_abs 1 2 (by omega) (by omega) (-2 * ((k - 1) / 3) - 1)
          exact Finset.mem_Icc.mpr (by omega)
        · have ho : jtpExp 1 2 (-(2 * ((k - 1) / 3)) - 1) = q := by
            have := h12_odd ((k - 1) / 3); rw [show 3 * ((k - 1) / 3) + 1 = k by omega, hkeq] at this
            rw [neg_mul] at this; omega
          simp [ho]
        · rw [if_neg (by omega)]; omega
    · intro t _ _
      by_cases hev : t % 2 = 0
      · simp only [hev, ↓reduceIte]
        have he : jtpExp 1 3 (3 * (t / 2)) = 3 * jtpExp 1 2 t := by
          rw [h12_even, show 2 * (t / 2) = t by omega]
        rw [he]; simp [show (3 * jtpExp 1 2 t = 3 * q) ↔ (jtpExp 1 2 t = q) by omega]
      · simp only [hev, ↓reduceIte]
        have ho : jtpExp 1 3 (3 * (-(t + 1) / 2) + 1) = 3 * jtpExp 1 2 t := by
          rw [h12_odd, show -2 * (-(t + 1) / 2) - 1 = t by omega]
        rw [ho]; simp [show (3 * jtpExp 1 2 t = 3 * q) ↔ (jtpExp 1 2 t = q) by omega]
  · have hm_eq : m = 3 * (m / 3) + 1 := by omega
    set q := m / 3
    rw [hm_eq, coeff_expandP, if_neg (by omega : ¬ 3 ∣ 3 * q + 1), zero_add,
      coeff_succ_X_mul, coeff_expandP, if_pos (dvd_mul_right 3 q), Nat.mul_div_right q (by omega),
      bPsi, coeff_expandP]
    simp only [ψ, jtpSeries, coeff_mk]
    by_cases hq3 : 3 ∣ q
    · rcases hq3 with ⟨r, hr⟩
      rw [hr, if_pos (dvd_mul_right 3 r), Nat.mul_div_right r (by omega)]
      have h13_shift : ∀ j : ℤ, jtpExp 1 3 (-3 * j - 1) = 9 * jtpExp 1 3 j + 1 := by
        intro j; have h1 := jtpExp_13 (-3 * j - 1); have h2 := jtpExp_13 j; zify; linarith
      symm
      refine Finset.sum_bij_ne_zero (fun j _ _ => -3 * j - 1) ?_ ?_ ?_ ?_
      · intro j _ hne
        have hjeq : jtpExp 1 3 j = r := by by_contra h; exact hne (by simp [h])
        have he : jtpExp 1 3 (-3 * j - 1) = 3 * (3 * r) + 1 := by rw [h13_shift, hjeq]; omega
        have habs := jtpExp_ge_abs 1 3 (by omega) (by omega) (-3 * j - 1)
        exact Finset.mem_Icc.mpr (by omega)
      · intro j1 _ _ j2 _ _ h; omega
      · intro k _ hne
        have hkeq : jtpExp 1 3 k = 3 * (3 * r) + 1 := by by_contra h; exact hne (by simp [h])
        have hk13 := jtpExp_13 k
        have hk2 : k % 3 = 2 := by
          have hm := mod3_2k2_add_k k
          split_ifs at hm with h2 <;> omega
        refine ⟨(-k - 1) / 3, ?_, ?_, ?_⟩
        · have hj : jtpExp 1 3 ((-k - 1) / 3) = r := by
            have := h13_shift ((-k - 1) / 3)
            rw [show -3 * ((-k - 1) / 3) - 1 = k by omega, hkeq] at this; omega
          have habs := jtpExp_ge_abs 1 3 (by omega) (by omega) ((-k - 1) / 3)
          exact Finset.mem_Icc.mpr (by omega)
        · have hj : jtpExp 1 3 ((-k - 1) / 3) = r := by
            have := h13_shift ((-k - 1) / 3)
            rw [show -3 * ((-k - 1) / 3) - 1 = k by omega, hkeq] at this; omega
          simp [hj]
        · omega
      · intro j _ _
        rw [h13_shift j]
        by_cases hj : jtpExp 1 3 j = r
        · simp [hj, show 9 * r + 1 = 3 * (3 * r) + 1 by omega]
        · simp [hj]; omega
    · rw [if_neg hq3]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [if_neg]
      intro hkeq
      have hk13 := jtpExp_13 k
      have hk2 : k % 3 = 2 := by
        have hm := mod3_2k2_add_k k
        split_ifs at hm with h2 <;> omega
      have h9 : 9 ∣ ((3 * q + 1 : ℕ) : ℤ) - 1 := by
        set j := (-k - 1) / 3
        have hk : k = -3 * j - 1 := by omega
        have : 2 * k ^ 2 + k - 1 = 9 * (2 * j ^ 2 + j) := by rw [hk]; ring
        exact ⟨2 * j ^ 2 + j, by rw [← hkeq] at *; linarith⟩
      rcases h9 with ⟨t, ht⟩
      exact hq3 ⟨t.toNat, by omega⟩
  · have hm_eq : m = 3 * (m / 3) + 2 := by omega
    set q := m / 3
    rw [hm_eq, coeff_expandP, if_neg (by omega : ¬ 3 ∣ 3 * q + 2), zero_add,
      show 3 * q + 2 = (3 * q + 1) + 1 by omega, coeff_succ_X_mul, coeff_expandP,
      if_neg (by omega)]
    simp only [ψ, jtpSeries, coeff_mk]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [if_neg]
    intro hkeq
    have hk13 := jtpExp_13 k
    have hm := mod3_2k2_add_k k
    split_ifs at hm with h2 <;> omega

/-! Section 4: Proof of 5613 (27 ∣ A 4 (6 * n + 5)) -/

noncomputable def DPhi : ℤ⟦X⟧ := aPhi ^ 3 + X * bPhi ^ 3
noncomputable def DPsi : ℤ⟦X⟧ := aPsi ^ 3 + X * bPsi ^ 3
noncomputable def NPhi : ℤ⟦X⟧ :=
  expandP 3 (by omega) aPhi ^ 2 - X * expandP 3 (by omega) (aPhi * bPhi) +
    X ^ 2 * expandP 3 (by omega) bPhi ^ 2
noncomputable def NPsi : ℤ⟦X⟧ :=
  expandP 3 (by omega) aPsi ^ 2 - X * expandP 3 (by omega) (aPsi * bPsi) +
    X ^ 2 * expandP 3 (by omega) bPsi ^ 2

lemma φNeg_mul_NPhi : φNeg * NPhi = expandP 3 (by omega) DPhi := by
  simp only [φNeg_dissect, NPhi, DPhi, map_add, map_mul, map_pow, expandP_X]; ring

lemma ψ_mul_NPsi : ψ * NPsi = expandP 3 (by omega) DPsi := by
  simp only [ψ_dissect, NPsi, DPsi, map_add, map_mul, map_pow, expandP_X]; ring

lemma pdSeries_mul_expandD :
    pdSeries * expandP 3 (by omega) (DPhi * DPsi * f 1) =
    (NPhi * NPsi) * expandP 3 (by omega) (f 2) := by
  have h1 : pdSeries * (φNeg * ψ) * f 3 = f 6 := by
    rw [φNeg_mul_ψ]; simpa [mul_assoc] using pdSeries_mul_f123
  have h2 : expandP 3 (by omega) (f 1) = f 3 := expandP_f 3 1 (by omega) (by omega)
  have h3 : expandP 3 (by omega) (f 2) = f 6 := expandP_f 3 2 (by omega) (by omega)
  calc pdSeries * expandP 3 (by omega) (DPhi * DPsi * f 1)
      = pdSeries * (expandP 3 (by omega) DPhi * expandP 3 (by omega) DPsi * f 3) := by
        simp only [map_mul, h2]
    _ = pdSeries * ((φNeg * NPhi) * (ψ * NPsi) * f 3) := by rw [φNeg_mul_NPhi, ψ_mul_NPsi]
    _ = (NPhi * NPsi) * (pdSeries * (φNeg * ψ) * f 3) := by ring
    _ = (NPhi * NPsi) * expandP 3 (by omega) (f 2) := by rw [h1, h3]

noncomputable def Q9 : ℤ⟦X⟧ :=
  aPhi ^ 8 * bPsi ^ 2 *
    (2 * aPsi ^ 12 + 8 * X * aPsi ^ 9 * bPsi ^ 3 + 57 * X ^ 2 * aPsi ^ 6 * bPsi ^ 6 -
      64 * X ^ 3 * aPsi ^ 3 * bPsi ^ 9 + 128 * X ^ 4 * bPsi ^ 12)

lemma aPsi6_mul_part3_N4 : aPsi ^ 6 * part3 2 ((NPhi * NPsi) ^ 4) = 9 * Q9 := by
  set E := expandP (R := ℤ) 3 (by omega)
  have hX3 : (X : ℤ⟦X⟧) ^ 3 = E X := (expandP_X (by omega)).symm
  set c0 := aPhi ^ 2 * aPsi ^ 2 + X * (-aPhi * bPhi * bPsi ^ 2 - bPhi ^ 2 * aPsi * bPsi)
  set c1 := -aPhi ^ 2 * aPsi * bPsi - aPhi * bPhi * aPsi ^ 2 + X * bPhi ^ 2 * bPsi ^ 2
  set c2 := aPhi ^ 2 * bPsi ^ 2 + aPhi * bPhi * aPsi * bPsi + bPhi ^ 2 * aPsi ^ 2
  have hNN : NPhi * NPsi = E c0 + X * E c1 + X ^ 2 * E c2 := by
    simp only [NPhi, NPsi, c0, c1, c2, map_add, map_sub, map_neg, map_mul, map_pow, ← hX3]
    ring
  set p0 := c0 ^ 4 + X * (12 * c0 ^ 2 * c1 * c2 + 4 * c0 * c1 ^ 3) + X ^ 2 * (4 * c0 * c2 ^ 3 + 6 * c1 ^ 2 * c2 ^ 2)
  set p1 := 4 * c0 ^ 3 * c1 + X * (6 * c0 ^ 2 * c2 ^ 2 + 12 * c0 * c1 ^ 2 * c2 + c1 ^ 4) + X ^ 2 * (4 * c1 * c2 ^ 3)
  set p2 := 4 * c0 ^ 3 * c2 + 6 * c0 ^ 2 * c1 ^ 2 + X * (12 * c0 * c1 * c2 ^ 2 + 4 * c1 ^ 3 * c2) + X ^ 2 * c2 ^ 4
  have hNN4 : (NPhi * NPsi) ^ 4 = E p0 + X * E p1 + X ^ 2 * E p2 := by
    rw [hNN]
    simp only [p0, p1, p2, map_add, map_mul, map_pow, map_ofNat, ← hX3]
    ring
  have hpart2 : part3 2 ((NPhi * NPsi) ^ 4) = p2 := by
    rw [hNN4, part3_add, part3_add, part3_expandP3 2 (by omega), part3_X_mul_expandP3 2 (by omega),
      part3_X_sq_mul_expandP3 2 (by omega)]
    simp
  rw [hpart2]
  have hrel : bPhi * aPsi = -2 * (aPhi * bPsi) := by
    simpa [zsmul_eq_mul] using bPhi_mul_aPsi
  have hc0 : aPsi * c0 = aPhi ^ 2 * (aPsi ^ 3 - 2 * X * bPsi ^ 3) := by
    calc aPsi * c0
        = aPhi ^ 2 * aPsi ^ 3 - X * aPhi * (bPhi * aPsi) * bPsi ^ 2 - X * (bPhi * aPsi) ^ 2 * bPsi := by
          simp only [c0]; ring
      _ = aPhi ^ 2 * aPsi ^ 3 - X * aPhi * (-2 * (aPhi * bPsi)) * bPsi ^ 2 -
            X * (-2 * (aPhi * bPsi)) ^ 2 * bPsi := by rw [hrel]
      _ = _ := by ring
  have hc1 : aPsi ^ 2 * c1 = aPhi ^ 2 * bPsi * (aPsi ^ 3 + 4 * X * bPsi ^ 3) := by
    calc aPsi ^ 2 * c1
        = -aPhi ^ 2 * aPsi ^ 3 * bPsi - aPhi * (bPhi * aPsi) * aPsi ^ 3 + X * (bPhi * aPsi) ^ 2 * bPsi ^ 2 := by
          simp only [c1]; ring
      _ = -aPhi ^ 2 * aPsi ^ 3 * bPsi - aPhi * (-2 * (aPhi * bPsi)) * aPsi ^ 3 +
            X * (-2 * (aPhi * bPsi)) ^ 2 * bPsi ^ 2 := by rw [hrel]
      _ = _ := by ring
  have hc2 : c2 = 3 * aPhi ^ 2 * bPsi ^ 2 := by
    calc c2
        = aPhi ^ 2 * bPsi ^ 2 + aPhi * (bPhi * aPsi) * bPsi + (bPhi * aPsi) ^ 2 := by simp only [c2]; ring
      _ = aPhi ^ 2 * bPsi ^ 2 + aPhi * (-2 * (aPhi * bPsi)) * bPsi + (-2 * (aPhi * bPsi)) ^ 2 := by rw [hrel]
      _ = _ := by ring
  calc aPsi ^ 6 * p2
      = 4 * aPsi ^ 3 * (aPsi * c0) ^ 3 * c2 + 6 * (aPsi * c0) ^ 2 * (aPsi ^ 2 * c1) ^ 2 +
          X * (12 * aPsi ^ 3 * (aPsi * c0) * (aPsi ^ 2 * c1) * c2 ^ 2 + 4 * (aPsi ^ 2 * c1) ^ 3 * c2) +
          X ^ 2 * aPsi ^ 6 * c2 ^ 4 := by simp only [p2]; ring
    _ = 9 * Q9 := by rw [hc0, hc1, hc2]; simp only [Q9]; ring

lemma constantCoeff_φNeg : constantCoeff φNeg = 1 := by
  have h := congrArg constantCoeff φNeg_mul_f2
  rw [map_mul, map_pow, constantCoeff_f (by omega), constantCoeff_f (by omega)] at h
  simpa using h

lemma constantCoeff_ψ : constantCoeff ψ = 1 := by
  have h := congrArg constantCoeff ψ_mul_f1
  rw [map_mul, map_pow, constantCoeff_f (by omega), constantCoeff_f (by omega)] at h
  simpa using h

lemma constantCoeff_expandP {R : Type*} [CommRing R] {p : ℕ} (hp : 0 < p) (g : R⟦X⟧) :
    constantCoeff (expandP p hp g) = constantCoeff g := by
  rw [← coeff_zero_eq_constantCoeff, coeff_expandP, if_pos (dvd_zero p), Nat.zero_div,
    coeff_zero_eq_constantCoeff]

lemma constantCoeff_aPhi : constantCoeff aPhi = 1 := by
  rw [aPhi, constantCoeff_expandP, constantCoeff_φNeg]

lemma constantCoeff_aPsi : constantCoeff aPsi = 1 := by
  have h := congrArg constantCoeff aPsi_mul_f1_f6
  rw [map_mul, map_mul, map_mul, map_pow, constantCoeff_f (by omega), constantCoeff_f (by omega),
    constantCoeff_f (by omega), constantCoeff_f (by omega)] at h
  simpa using h

lemma constantCoeff_DPhi : constantCoeff DPhi = 1 := by
  simp [DPhi, constantCoeff_aPhi]

lemma constantCoeff_DPsi : constantCoeff DPsi = 1 := by
  simp [DPsi, constantCoeff_aPsi]

lemma dvd_coeff_of_mul_unit (u g h : ℤ⟦X⟧) (c : ℤ) (hu : constantCoeff u = 1)
    (heq : u * g = c • h) : ∀ m, c ∣ coeff m g := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have hm := congrArg (coeff m) heq
    rw [coeff_mul, map_zsmul, zsmul_eq_mul] at hm
    have hmem : ((0, m) : ℕ × ℕ) ∈ Finset.HasAntidiagonal.antidiagonal m :=
      Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add m)
    have hsplit : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal m, coeff x.1 u * coeff x.2 g =
        coeff 0 u * coeff m g +
        ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal m).erase (0, m), coeff x.1 u * coeff x.2 g :=
      (Finset.add_sum_erase (Finset.HasAntidiagonal.antidiagonal m)
        (fun x => coeff x.1 u * coeff x.2 g) hmem).symm
    rw [hsplit, coeff_zero_eq_constantCoeff, hu, one_mul, Int.cast_id] at hm
    have hrest : c ∣ ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal m).erase (0, m), coeff x.1 u * coeff x.2 g := by
      refine Finset.dvd_sum fun x hx => ?_
      have hne : x ≠ (0, m) := (Finset.mem_erase.mp hx).1
      have hadd := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_erase.mp hx).2
      have hx2 : x.2 < m := by
        rcases x with ⟨x1, x2⟩
        simp only at hadd hne
        by_contra hge
        have : x1 = 0 := by omega
        have : x2 = m := by omega
        exact hne (Prod.ext ‹x1 = 0› ‹x2 = m›)
      exact dvd_mul_of_dvd_right (ih x.2 hx2) _
    have hsum : coeff m g = c * coeff m h -
        ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal m).erase (0, m), coeff x.1 u * coeff x.2 g := by
      linarith
    rw [hsum]
    exact dvd_sub (dvd_mul_right c _) hrest

lemma zmod3_pow_three (g : (ZMod 3)⟦X⟧) : g ^ 3 = expandP 3 (by omega) g := by
  ext m
  have hchar : ∀ a b : (ZMod 3)⟦X⟧, (a + b) ^ 3 = a ^ 3 + b ^ 3 := fun a b => by
    have h3 : (3 : (ZMod 3)⟦X⟧) = 0 := by
      ext k; simp only [map_zero]
      change coeff k (C (3 : ZMod 3)) = 0
      have : (3 : ZMod 3) = 0 := by decide
      rw [this, map_zero, map_zero]
    calc (a + b) ^ 3 = a ^ 3 + b ^ 3 + 3 * (a ^ 2 * b + a * b ^ 2) := by ring
      _ = a ^ 3 + b ^ 3 := by rw [h3, zero_mul, add_zero]
  set p : (ZMod 3)⟦X⟧ := ∑ k ∈ Finset.range (m + 1), C (coeff k g) * X ^ k
  have hgp : ∀ k ≤ m, coeff k g = coeff k p := by
    intro k hk
    simp only [p, map_sum, coeff_C_mul, coeff_X_pow]
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hne; simp [Ne.symm hne]
    · intro h; exfalso; exact h (Finset.mem_range.mpr (by omega))
  have hpow_eq : coeff m (g ^ 3) = coeff m (p ^ 3) := by
    have hsq : ∀ k ≤ m, coeff k (g * g) = coeff k (p * p) := fun k hk => by
      rw [coeff_mul, coeff_mul]
      refine Finset.sum_congr rfl fun x hx => ?_
      have := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      rw [hgp x.1 (by omega), hgp x.2 (by omega)]
    rw [pow_three, pow_three, coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    have := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    rw [hgp x.1 (by omega), hsq x.2 (by omega)]
  have hp3 : p ^ 3 = ∑ k ∈ Finset.range (m + 1), C (coeff k g) * X ^ (3 * k) := by
    have hsum3 : ∀ (s : Finset ℕ) (f : ℕ → (ZMod 3)⟦X⟧),
        (∑ k ∈ s, f k) ^ 3 = ∑ k ∈ s, (f k) ^ 3 := by
      intro s f; classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, hchar, ih, Finset.sum_insert ha]
    rw [hsum3]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow, ← map_pow, ← pow_mul, mul_comm k 3]
    have hferm : (coeff k g) ^ 3 = coeff k g := by
      have : ∀ x : ZMod 3, x ^ 3 = x := by decide
      exact this _
    rw [hferm]
  rw [hpow_eq, hp3, map_sum, coeff_expandP]
  by_cases hd : 3 ∣ m
  · rcases hd with ⟨q, rfl⟩
    rw [if_pos (dvd_mul_right 3 q), Nat.mul_div_right q (by omega)]
    rw [Finset.sum_eq_single q]
    · simp [coeff_C_mul, coeff_X_pow]
    · intro b _ hne
      simp [coeff_C_mul, coeff_X_pow, show 3 * q ≠ 3 * b by omega]
    · intro h; exfalso; exact h (Finset.mem_range.mpr (by omega))
  · rw [if_neg hd]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp [coeff_C_mul, coeff_X_pow, show m ≠ 3 * k by intro h; exact hd ⟨k, h⟩]

lemma red3_expandP (p : ℕ) (hp : 0 < p) (g : ℤ⟦X⟧) :
    PowerSeries.map (Int.castRingHom (ZMod 3)) (expandP p hp g) =
    expandP p hp (PowerSeries.map (Int.castRingHom (ZMod 3)) g) := by
  ext m
  simp only [coeff_map, coeff_expandP]
  split_ifs <;> simp

lemma red3_ne_zero_of_cc1 (g : ℤ⟦X⟧) (hg : constantCoeff g = 1) :
    PowerSeries.map (Int.castRingHom (ZMod 3)) g ≠ 0 := by
  intro h
  have := congrArg (coeff 0) h
  rw [coeff_map, coeff_zero_eq_constantCoeff, hg, map_one, map_zero] at this
  exact one_ne_zero this

theorem main_congruence_5613 : ∀ n : ℕ, 3 ^ 3 ∣ YaqubiMirzavaziri64bFirst.A 4 (6 * n + 5) := by
  have h4 : pdSeries ^ 4 * expandP 3 (by omega) ((DPhi * DPsi * f 1) ^ 4) =
      (NPhi * NPsi) ^ 4 * expandP 3 (by omega) (f 2 ^ 4) := by
    have h := congrArg (· ^ 4) pdSeries_mul_expandD
    rw [mul_pow, mul_pow, ← map_pow, ← map_pow] at h
    exact h
  have hpart := congrArg (part3 2) h4
  rw [part3_mul_expandP3 2 (by omega), part3_mul_expandP3 2 (by omega)] at hpart
  set U : ℤ⟦X⟧ := aPsi ^ 6 * (DPhi * DPsi * f 1) ^ 4
  have hU_mul : U * part3 2 (pdSeries ^ 4) = (9 : ℤ) • (Q9 * f 2 ^ 4) := by
    calc U * part3 2 (pdSeries ^ 4)
        = aPsi ^ 6 * (part3 2 (pdSeries ^ 4) * (DPhi * DPsi * f 1) ^ 4) := by simp only [U]; ring
      _ = aPsi ^ 6 * (part3 2 ((NPhi * NPsi) ^ 4) * f 2 ^ 4) := by rw [hpart]
      _ = (aPsi ^ 6 * part3 2 ((NPhi * NPsi) ^ 4)) * f 2 ^ 4 := by ring
      _ = (9 * Q9) * f 2 ^ 4 := by rw [aPsi6_mul_part3_N4]
      _ = (9 : ℤ) • (Q9 * f 2 ^ 4) := by simp [zsmul_eq_mul, mul_assoc]
  have hU_cc : constantCoeff U = 1 := by
    simp only [U, map_mul, map_pow, constantCoeff_aPsi, constantCoeff_DPhi, constantCoeff_DPsi,
      constantCoeff_f (d := 1) (by omega), one_pow, mul_one]
  have h9dvd : ∀ m, (9 : ℤ) ∣ coeff m (part3 2 (pdSeries ^ 4)) :=
    dvd_coeff_of_mul_unit U _ _ 9 hU_cc hU_mul
  set G : ℤ⟦X⟧ := PowerSeries.mk fun m => coeff m (part3 2 (pdSeries ^ 4)) / 9
  have hG9 : part3 2 (pdSeries ^ 4) = (9 : ℤ) • G := by
    ext m
    rw [map_zsmul, zsmul_eq_mul, coeff_mk]
    exact (Int.mul_ediv_cancel' (h9dvd m)).symm
  have hUG : U * G = Q9 * f 2 ^ 4 := by
    have h9eq : (9 : ℤ) • (U * G) = (9 : ℤ) • (Q9 * f 2 ^ 4) := by
      calc (9 : ℤ) • (U * G) = U * ((9 : ℤ) • G) := by rw [mul_smul_comm]
        _ = U * part3 2 (pdSeries ^ 4) := by rw [← hG9]
        _ = (9 : ℤ) • (Q9 * f 2 ^ 4) := hU_mul
    ext m
    have hcm := congrArg (coeff m) h9eq
    rw [map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul, Int.cast_id] at hcm
    omega
  set red := PowerSeries.map (Int.castRingHom (ZMod 3))
  have hred_UG : red U * red G = red Q9 * red (f 2) ^ 4 := by
    have := congrArg red hUG
    simpa only [map_mul, map_pow] using this
  have h3zero : (3 : (ZMod 3)⟦X⟧) = 0 := by
    ext k; simp only [map_zero]
    change coeff k (C (3 : ZMod 3)) = 0
    have : (3 : ZMod 3) = 0 := by decide
    rw [this, map_zero, map_zero]
  have hchar : ∀ a b : (ZMod 3)⟦X⟧, (a + b) ^ 3 = a ^ 3 + b ^ 3 := fun a b => by
    calc (a + b) ^ 3 = a ^ 3 + b ^ 3 + 3 * (a ^ 2 * b + a * b ^ 2) := by ring
      _ = a ^ 3 + b ^ 3 := by rw [h3zero, zero_mul, add_zero]
  have hredX : red X = X := PowerSeries.map_X _
  have hred_DPhi : red DPhi = red φNeg := by
    apply expandP_injective (R := ZMod 3) (p := 3) (by omega)
    calc expandP 3 (by omega) (red DPhi)
        = red (expandP 3 (by omega) DPhi) := (red3_expandP 3 (by omega) DPhi).symm
      _ = red (expandP 3 (by omega) aPhi ^ 3 + X ^ 3 * expandP 3 (by omega) bPhi ^ 3) := by
          simp only [DPhi, map_add, map_pow, map_mul, expandP_X]
      _ = (red (expandP 3 (by omega) aPhi) + X * red (expandP 3 (by omega) bPhi)) ^ 3 := by
          rw [hchar, mul_pow]; simp only [map_add, map_mul, map_pow, hredX]
      _ = (red φNeg) ^ 3 := by rw [φNeg_dissect]; simp only [map_add, map_mul, hredX]
      _ = expandP 3 (by omega) (red φNeg) := zmod3_pow_three _
  have hred_DPsi : red DPsi = red ψ := by
    apply expandP_injective (R := ZMod 3) (p := 3) (by omega)
    calc expandP 3 (by omega) (red DPsi)
        = red (expandP 3 (by omega) DPsi) := (red3_expandP 3 (by omega) DPsi).symm
      _ = red (expandP 3 (by omega) aPsi ^ 3 + X ^ 3 * expandP 3 (by omega) bPsi ^ 3) := by
          simp only [DPsi, map_add, map_pow, map_mul, expandP_X]
      _ = (red (expandP 3 (by omega) aPsi) + X * red (expandP 3 (by omega) bPsi)) ^ 3 := by
          rw [hchar, mul_pow]; simp only [map_add, map_mul, map_pow, hredX]
      _ = (red ψ) ^ 3 := by rw [ψ_dissect]; simp only [map_add, map_mul, hredX]
      _ = expandP 3 (by omega) (red ψ) := zmod3_pow_three _
  have hred_DD : red DPhi * red DPsi = red (f 1) * red (f 2) := by
    rw [hred_DPhi, hred_DPsi, ← map_mul, φNeg_mul_ψ, map_mul]
  have hred_bPhi_aPsi : red bPhi * red aPsi = red aPhi * red bPsi := by
    have h := congrArg red bPhi_mul_aPsi
    rw [map_mul, map_zsmul, map_mul, zsmul_eq_mul] at h
    have h2 : ((-2 : ℤ) : (ZMod 3)⟦X⟧) = 1 := by
      rw [← map_intCast (C : ZMod 3 →+* (ZMod 3)⟦X⟧), show ((-2 : ℤ) : ZMod 3) = 1 by decide, map_one]
    rw [h2, one_mul] at h; exact h
  have hred_DPhi_aPsi3 : red DPhi * red aPsi ^ 3 = red aPhi ^ 3 * red DPsi := by
    simp only [DPhi, DPsi, map_add, map_mul, map_pow, hredX]
    set A := red aPhi; set B := red bPhi; set C := red aPsi; set D := red bPsi
    calc (A ^ 3 + X * B ^ 3) * C ^ 3
        = A ^ 3 * C ^ 3 + X * (B * C) ^ 3 := by ring
      _ = A ^ 3 * C ^ 3 + X * (A * D) ^ 3 := by rw [hred_bPhi_aPsi]
      _ = A ^ 3 * (C ^ 3 + X * D ^ 3) := by ring
  have hred_aPhi_bPsi : red aPhi * red bPsi = (red DPhi * red DPsi) ^ 3 := by
    rw [← map_mul, aPhi_mul_bPsi, ← expandP_f 3 1 (by omega) (by omega),
      ← expandP_f 3 2 (by omega) (by omega), ← map_mul, red3_expandP, ← zmod3_pow_three,
      map_mul, hred_DD]
  have hred_Q9 : red Q9 = 2 * red aPhi ^ 8 * red bPsi ^ 2 * red DPsi ^ 4 := by
    rw [Q9, DPsi]; simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, hredX]
    set A := red aPhi; set D := red bPsi; set C := red aPsi
    have hdiff :
        A ^ 8 * D ^ 2 *
          (2 * C ^ 12 + 8 * X * C ^ 9 * D ^ 3 + 57 * X ^ 2 * C ^ 6 * D ^ 6 -
            64 * X ^ 3 * C ^ 3 * D ^ 9 + 128 * X ^ 4 * D ^ 12) -
        2 * A ^ 8 * D ^ 2 * (C ^ 3 + X * D ^ 3) ^ 4 =
        3 * (A ^ 8 * D ^ 2 *
          (15 * X ^ 2 * C ^ 6 * D ^ 6 - 24 * X ^ 3 * C ^ 3 * D ^ 9 + 42 * X ^ 4 * D ^ 12)) := by ring
    rw [h3zero, zero_mul] at hdiff
    exact sub_eq_zero.mp hdiff
  have hred_G : red G = 2 * red (f 2) ^ 8 := by
    have hC1 : red aPhi ^ 6 * red DPhi ^ 2 * red DPsi ^ 6 * red (f 1) ^ 4 ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_
      · exact pow_ne_zero 6 (red3_ne_zero_of_cc1 _ constantCoeff_aPhi)
      · exact pow_ne_zero 2 (red3_ne_zero_of_cc1 _ constantCoeff_DPhi)
      · exact pow_ne_zero 6 (red3_ne_zero_of_cc1 _ constantCoeff_DPsi)
      · exact pow_ne_zero 4 (red3_ne_zero_of_cc1 _ (constantCoeff_f (by omega)))
    apply mul_left_cancel₀ hC1
    have hU_red : red U = red aPsi ^ 6 * red DPhi ^ 4 * red DPsi ^ 4 * red (f 1) ^ 4 := by
      simp only [U, map_mul, map_pow]; ring
    set A := red aPhi; set DP := red DPhi; set DS := red DPsi; set F1 := red (f 1); set F2 := red (f 2)
    set C := red aPsi; set D := red bPsi; set RG := red G
    calc A ^ 6 * DP ^ 2 * DS ^ 6 * F1 ^ 4 * RG
        = DP ^ 2 * (A ^ 3 * DS) ^ 2 * DS ^ 4 * F1 ^ 4 * RG := by ring
      _ = DP ^ 2 * (DP * C ^ 3) ^ 2 * DS ^ 4 * F1 ^ 4 * RG := by rw [hred_DPhi_aPsi3]
      _ = red U * RG := by rw [hU_red]; ring
      _ = red Q9 * F2 ^ 4 := hred_UG
      _ = 2 * A ^ 6 * (A * D) ^ 2 * DS ^ 4 * F2 ^ 4 := by rw [hred_Q9]; ring
      _ = 2 * A ^ 6 * ((DP * DS) ^ 3) ^ 2 * DS ^ 4 * F2 ^ 4 := by rw [hred_aPhi_bPsi]
      _ = 2 * A ^ 6 * DP ^ 2 * DS ^ 6 * (DP * DS) ^ 4 * F2 ^ 4 := by ring
      _ = 2 * A ^ 6 * DP ^ 2 * DS ^ 6 * (F1 * F2) ^ 4 * F2 ^ 4 := by rw [hred_DD]
      _ = A ^ 6 * DP ^ 2 * DS ^ 6 * F1 ^ 4 * (2 * F2 ^ 8) := by ring
  intro n
  have hA : (YaqubiMirzavaziri64bFirst.A 4 (6 * n + 5) : ℤ) = coeff (6 * n + 5) (pdSeries ^ 4) :=
    card_markedTuple 4 (6 * n + 5)
  have hpart_eq : coeff (6 * n + 5) (pdSeries ^ 4) = 9 * coeff (2 * n + 1) G := by
    have : 6 * n + 5 = 3 * (2 * n + 1) + 2 := by omega
    rw [this, ← coeff_part3 2, hG9, map_zsmul, zsmul_eq_mul, Int.cast_id]
  have hodd : coeff (2 * n + 1) (red G) = 0 := by
    rw [hred_G, ← expandP_f 2 1 (by omega) (by omega), red3_expandP, ← map_pow]
    rw [show (2 : (ZMod 3)⟦X⟧) = C (2 : ZMod 3) by rw [map_ofNat], coeff_C_mul, coeff_expandP,
      if_neg (by omega), mul_zero]
  have h3dvd : (3 : ℤ) ∣ coeff (2 * n + 1) G := by
    rw [coeff_map] at hodd
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hodd
  rcases h3dvd with ⟨t, ht⟩
  have h27 : (27 : ℤ) ∣ (YaqubiMirzavaziri64bFirst.A 4 (6 * n + 5) : ℤ) := by
    rw [hA, hpart_eq, ht]; exact ⟨t, by ring⟩
  exact_mod_cast h27


theorem wishpool_solution : wishpool_target_prop :=
  main_congruence_5613
