module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AbsoluteValues
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesGrowth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SecBasic

/-!
## Coefficient lengths

On sections of any tuple of pencils we use a coefficient norm:
max at finite places, L¹ at infinite places. We bound multiplication
with uniform loss, none at finite places.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

lemma BSD.P2.AbsPlace.IsArch.not_nonarch {v : BSD.P2.AbsPlace} (hv : v.IsArch) :
    ¬ IsNonarchimedean v.abs := by
  intro h
  have ht : v.abs (↑(2:ℕ)) ≤ 1 := h.apply_natCast_le_one (by simp) (map_one _)
  rw [hv.abs_natCast] at ht
  norm_num at ht

namespace BSD.P2.Sec
open Finset
open scoped Classical

variable {ι : Type} {P : ι → Pencil}
variable (v : AbsPlace)

/-- Coefficient norm of a section. -/
def l1 (s : Sec P) : ℝ :=
  if IsNonarchimedean v.abs then
    (insert (MMon.one P) s.support).sup' (insert_nonempty ..)
      (fun m => v.abs (s.coeff m))
  else ∑ m ∈ s.support, v.abs (s.coeff m)

lemma l1_eq_sum (hv : ¬IsNonarchimedean v.abs) (s : Sec P) :
    s.l1 v = ∑ m ∈ s.support, v.abs (s.coeff m) := _root_.ite_eq_right hv

lemma l1_eq_sum_of_subset (hv : ¬IsNonarchimedean v.abs) (s : Sec P)
    {t : Finset _} (ht : s.support ⊆ t) :
    s.l1 v = ∑ m ∈ t, v.abs (s.coeff m) := by
  rw [l1_eq_sum v hv]
  exact sum_subset ht (by simp [mem_support])

lemma exists_l1 (hv : IsNonarchimedean v.abs) (s : Sec P) :
    ∃ m, s.l1 v = v.abs (s.coeff m) := by
  rw [l1, _root_.ite_eq_left hv]
  obtain ⟨m,_,h⟩ := exists_mem_eq_sup' (insert_nonempty (MMon.one P) s.support)
    (fun m => v.abs (s.coeff m))
  exact ⟨m,h⟩

lemma l1_nonneg (s : Sec P) : 0 ≤ s.l1 v := by
  by_cases hv : IsNonarchimedean v.abs
  · obtain ⟨_,h⟩ := exists_l1 v hv s
    rw [h]; exact v.abs.nonneg _
  · rw [l1_eq_sum v hv]
    exact sum_nonneg (fun _ _ => v.abs.nonneg _)

lemma abs_coeff_le (s : Sec P) (m) : v.abs (s.coeff m) ≤ s.l1 v := by
  by_cases hm : s.coeff m = 0
  · rw [hm, map_zero]; exact s.l1_nonneg v
  replace hm := (s.mem_support _).mpr hm
  rw [l1]; split
  · exact le_sup' (fun m => v.abs (s.coeff m)) (mem_insert_of_mem hm)
  · exact single_le_sum (f := fun i => v.abs (s.coeff i)) (fun _ _ => v.abs.nonneg _) hm

lemma l1_le_iff (hv : IsNonarchimedean v.abs) {s : Sec P} {r : ℝ} :
    s.l1 v ≤ r ↔ ∀ m, v.abs (s.coeff m) ≤ r := by
  obtain ⟨m,h⟩ := exists_l1 v hv s
  exact ⟨fun a i => (s.abs_coeff_le v i).trans a, fun a => h.trans_le (a m)⟩

@[simp] lemma l1_zero : l1 v (0:Sec P) = 0 := by
  by_cases hv : IsNonarchimedean v.abs
  · obtain ⟨_,h⟩ := exists_l1 v hv (0:Sec P); simpa using h
  · simp [l1_eq_sum v hv]

@[simp] lemma l1_eq_zero (s : Sec P) : s.l1 v = 0 ↔ s = 0 := by
  refine ⟨fun h => ?_, by rintro rfl; simp⟩
  ext m; simpa [h] using s.abs_coeff_le v m

lemma l1_mono {s t : Sec P} (h : ∀ m, v.abs (s.coeff m) ≤ v.abs (t.coeff m)) :
    s.l1 v ≤ t.l1 v := by
  by_cases hv : IsNonarchimedean v.abs
  · exact (l1_le_iff v hv).mpr fun i => (h i).trans (t.abs_coeff_le ..)
  · rw [l1_eq_sum_of_subset v hv s (subset_union_left (s₂ := t.support)),
        l1_eq_sum_of_subset v hv t (subset_union_right (s₁ := s.support))]
    exact sum_le_sum fun _ _ => h _

@[simp] lemma l1_smul (x : Qbar) (s : Sec P) : (x • s).l1 v = v.abs x * s.l1 v := by
  by_cases hv : IsNonarchimedean v.abs
  · apply le_antisymm
    · rw [l1_le_iff v hv]
      intro m
      simp only [coeff_smul, Finsupp.smul_apply, smul_eq_mul, map_mul]
      exact mul_le_mul_of_nonneg_left (s.abs_coeff_le ..) (v.abs.nonneg _)
    · obtain ⟨m,h⟩ := exists_l1 v hv s
      simpa [h] using (x • s).abs_coeff_le v m
  · have hs : (x • s).support ⊆ s.support := by intro m; simp [mem_support]
    rw [l1_eq_sum_of_subset v hv _ hs, l1_eq_sum v hv]; simp [mul_sum]

@[simp] lemma l1_neg (s : Sec P) : (-s).l1 v = s.l1 v := by
  simpa using l1_smul v (-1) s

lemma l1_nonarch (hv : IsNonarchimedean v.abs) : IsNonarchimedean (l1 (P := P) v) := by
  intro s t
  rw [l1_le_iff v hv]
  intro m
  simp only [coeff_add, Finsupp.add_apply]
  exact (hv _ _).trans (max_le_max (abs_coeff_le ..) (abs_coeff_le ..))

lemma l1_add_le (s t : Sec P) : (s+t).l1 v ≤ s.l1 v + t.l1 v := by
  by_cases hv : IsNonarchimedean v.abs
  · exact (l1_nonarch v hv s t).trans
      (max_le (le_add_of_nonneg_right (t.l1_nonneg v)) (le_add_of_nonneg_left (s.l1_nonneg v)))
  · have h : (s + t).support ⊆ s.support ∪ t.support := by
      intro m; contrapose!; simp +contextual [mem_support]
    rw [l1_eq_sum_of_subset v hv _ h,
      l1_eq_sum_of_subset v hv s (subset_union_left (s₂ := t.support)),
      l1_eq_sum_of_subset v hv t (subset_union_right (s₁ := s.support)), ← sum_add_distrib]
    exact sum_le_sum fun i _ => by rw [coeff_add, Finsupp.add_apply]; exact v.abs.add_le ..

lemma l1_sum_le {I : Type*} (w : Finset I) (f : I → Sec P) :
    l1 v (∑ i ∈ w, f i) ≤ ∑ i ∈ w, (f i).l1 v := by
  induction w using Finset.induction with
  | empty => simp
  | @insert i w hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (l1_add_le ..).trans (add_le_add le_rfl ih)

lemma l1_sum_le_of_nonarch (hv : IsNonarchimedean v.abs)
    {I : Type*} {w : Finset I} {f : I → Sec P} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i ∈ w, (f i).l1 v ≤ r) :
    l1 v (∑ i ∈ w, f i) ≤ r := by
  induction w using Finset.induction with
  | empty => simpa
  | @insert i w hi ih =>
    rw [sum_insert hi]
    rw [forall_mem_insert] at h
    exact (l1_nonarch v hv _ _).trans (max_le h.1 (ih h.2))

lemma l1_map_le {κ : Type} {Q : κ → Pencil} (f : Sec P →ₗ[Qbar] Sec Q) (s : Sec P)
    {r : ℝ} (hr : 0 ≤ r) (h : ∀ m ∈ s.support, (f (ofMon P m)).l1 v ≤ r) :
    (f s).l1 v ≤ r * s.l1 v := by
  conv_lhs => rw [← s.sum_ofMon, map_sum]
  by_cases hv : IsNonarchimedean v.abs
  · apply l1_sum_le_of_nonarch v hv (mul_nonneg hr (s.l1_nonneg v))
    intro i hi
    rw [map_smul, l1_smul, mul_comm]
    exact mul_le_mul (h i hi) (abs_coeff_le ..) (v.abs.nonneg _) hr
  · rw [l1_eq_sum v hv s, mul_sum]
    refine (l1_sum_le ..).trans (sum_le_sum ?_)
    intro i hi
    rw [map_smul, l1_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (h i hi) (v.abs.nonneg _)

@[simp] lemma l1_ofMon (m : MMon P) : (ofMon P m).l1 v = 1 := by
  by_cases hv : IsNonarchimedean v.abs
  · apply le_antisymm
    · rw [l1_le_iff v hv]; intro i; by_cases h : i = m <;> simp [*]
    · simpa using (ofMon P m).abs_coeff_le v m
  · simp [l1_eq_sum v hv]

@[simp] lemma l1_one : l1 v (1:Sec P) = 1 := l1_ofMon ..

variable [Finite ι]

lemma ofMon_shift (m : MMon P) (x y : ι → ℕ) :
    ofMon P (fun i => (m i).shift (x i) (y i)) =
      ofMon P m * ofMon P (fun i => (P i).mOne.shift (x i) (y i)) := by
  let := Fintype.ofFinite ι
  ext n
  rw [coeff_ofMon_mul_ofMon]
  simp_rw [coeff_ofMon, Pencil.times_mOne_shift, Finsupp.single_apply]
  split
  next h => subst n; simp
  next h =>
    obtain ⟨i,h⟩ := Function.ne_iff.mp h
    exact (prod_eq_zero (mem_univ i) (_root_.ite_eq_right h)).symm

lemma l1_shift (s : Sec P) (x y : ι → ℕ) :
    l1 v (s * ofMon P (fun i => (P i).mOne.shift (x i) (y i))) ≤ s.l1 v := by
  rw [← one_mul (s.l1 v)]
  apply l1_map_le v (LinearMap.mulRight Qbar _) s zero_le_one
  intro m _
  simp [← ofMon_shift]

private lemma drop_monomial (s : Sec P) (m : MMon P) :
    (s * ofMon P m).l1 v ≤ (s * ofMon P (fun i => (P i).mGen (m i).gen)).l1 v := by
  have e := ofMon_shift (P := P) (fun i => (P i).mGen (m i).gen)
    (fun i => (m i).x) (fun i => (m i).y)
  have em : _ = m := show (fun i => ((P i).mGen (m i).gen).shift (m i).x (m i).y) = m by
    funext i; simp [PencilMon.shift, PencilData.mGen]
  rw [em] at e
  rw [e, ← mul_assoc]
  exact l1_shift ..

private lemma l1_mul_core (s t : Sec P) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ m n : MMon P, (ofMon P m * ofMon P n).l1 v ≤ r) :
    (s*t).l1 v ≤ r * s.l1 v * t.l1 v := by
  apply l1_map_le v (LinearMap.mulLeft Qbar s) t (mul_nonneg hr (s.l1_nonneg v))
  intro n _
  exact l1_map_le v (LinearMap.mulRight Qbar (ofMon P n)) s hr fun m _ => h m n

omit [Finite ι] in
lemma Entire.l1_le_one (hv : IsNonarchimedean v.abs) {s : Sec P} (hs : s.Entire) :
    s.l1 v ≤ 1 := by
  rw [l1_le_iff v hv]
  intro m
  exact AbsPlace.abs_le_one (fun h => h.not_nonarch hv) (hs m)

lemma l1_mul_nonarch (hv : IsNonarchimedean v.abs) (s t : Sec P) :
    (s*t).l1 v ≤ s.l1 v * t.l1 v := by
  rw [← one_mul (s.l1 v)]
  exact l1_mul_core v s t zero_le_one fun m n =>
    ((entire_ofMon P m).mul (entire_ofMon P n)).l1_le_one v hv

omit [Finite ι] in
lemma l1_bdd (s : Sec P) : ∃ r, ∀ v, s.l1 v ≤ r := by
  have h (m) : ∃ r, ∀ v : AbsPlace, v.abs (s.coeff m) ≤ r := by
    obtain ⟨r,h⟩ := (AbsPlace.finite_range_abs (s.coeff m)).bddAbove
    exact ⟨r, fun v => h (Set.mem_range_self _)⟩
  choose r hr using h
  refine ⟨∑ m ∈ s.support, r m, fun v => ?_⟩
  conv_lhs => rw [← s.sum_ofMon]
  refine (l1_sum_le ..).trans (sum_le_sum (fun m _ => ?_))
  simpa using hr m v

variable (P) in
private lemma exists_loss : ∃ r ≥ 1, ∀ v (s t : Sec P), (s*t).l1 v ≤ r * s.l1 v * t.l1 v := by
  let mon (g : ∀ i, (P i).Gen) : MMon P := fun i => (P i).mGen (g i)
  choose f hf using fun z : _ × _ => l1_bdd (ofMon P (mon z.1) * ofMon P (mon z.2))
  obtain ⟨r,hr⟩ := (Set.finite_range f).bddAbove
  refine ⟨max 1 r, le_max_left .., fun v s t => l1_mul_core v s t (by positivity) ?_⟩
  intro m n
  refine (drop_monomial v _ n).trans ?_
  rw [mul_comm]
  exact (drop_monomial v _ m).trans
    ((hf (fun i => (n i).gen,fun i => (m i).gen) v).trans
      ((hr (Set.mem_range_self _)).trans (le_max_right ..)))

/-- A length distortion constant for multiplication. -/
def loss (P : ι → Pencil) : ℝ := (exists_loss P).choose

lemma one_le_loss (P : ι → Pencil) : 1 ≤ loss P := (exists_loss P).choose_spec.1

lemma l1_mul_le (s t : Sec P) : (s*t).l1 v ≤ loss P * s.l1 v * t.l1 v :=
  (exists_loss P).choose_spec.2 v s t

end BSD.P2.Sec

end OAI.NumberTheory.BirchSwinnertonDyer
