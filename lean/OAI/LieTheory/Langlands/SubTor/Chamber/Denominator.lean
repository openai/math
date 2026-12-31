module

public import OAI.LieTheory.Langlands.HWAPI

/-!
# Denominator and sign
-/

@[expose] public noncomputable section

namespace OAI.LieTheory.Langlands.SubTor.Chamber

open NumberTheory.Langlands

open AddMonoidAlgebra Classical Function _root_.MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate
open Complex (I)

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] {T : SubTor G} (C : T.Chamber)


lemma sq_sign (w : T.W) : C.sign w ^ 2 = 1 := by
  rw [sign, pow_right_comm]; simp

lemma sign_ne_zero (w : T.W) : C.sign w ≠ 0 := by simp [sign]

section Det

variable [IsCompactLie G] [RootGeometry.{u}] [ConnectedSpace G] (hT : T.IsMax)
include hT

lemma sign_eq_det (w : T.W) :
    (C.sign w : ℝ) = w.val.toLinearEquiv.toLinearMap.det := by
  simp [C.det_eq hT, sign]

lemma sign_one : C.sign 1 = 1 := by
  rw [← Int.cast_inj (α := ℝ), C.sign_eq_det hT, Int.cast_one]
  exact LinearMap.det_id

lemma sign_mul (w w' : T.W) : C.sign (w * w') = C.sign w * C.sign w' := by
  rw [← Int.cast_inj (α := ℝ), Int.cast_mul, C.sign_eq_det hT, C.sign_eq_det hT,
    C.sign_eq_det hT]
  exact LinearMap.det_comp _ _

lemma sign_inv (w : T.W) : C.sign w⁻¹ = C.sign w := by
  apply mul_right_cancel₀ (C.sign_ne_zero w)
  rw [← C.sign_mul hT, inv_mul_cancel, C.sign_one hT, ← sq, C.sq_sign]

end Det

lemma inner_w_symm (w : T.W) (a z : T.h) :
    ⟪w.val.symm a, z⟫ = ⟪a, w.val z⟫ := by
  rw [← w.val.inner_map_map, LinearIsometryEquiv.apply_symm_apply]

lemma eval_denominator_prod (z : T.h) :
    T.eval z C.denominator =
      ∏ a ∈ C.pos, (Complex.exp (⟪a, z⟫ * I / 2) - Complex.exp (-⟪a, z⟫ * I / 2)) := by
  have he : (⟪C.rho, z⟫ : ℂ) * I = ∑ a ∈ C.pos, (⟪a, z⟫ : ℂ) * I / 2 := by
    rw [rho, real_inner_smul_left, sum_inner, ← Finset.sum_div, ← Finset.sum_mul]
    push_cast
    ring
  rw [C.eval_denominator, he, Complex.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [mul_sub, mul_one, ← Complex.exp_add]
  congr 2
  ring

lemma eval_mapDomain_w (f : ℤ[T.h]) (w : T.W) (z : T.h) :
    T.eval z (f.mapDomain w.val.symm) = T.eval (w.val z) f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp [mapDomain_zero]
  | add f g hf hg => rw [mapDomain_add, map_add, map_add, hf, hg]
  | single a r => rw [mapDomain_single, eval_single, eval_single, inner_w_symm]

variable [IsCompactLie G] [RootGeometry.{u}]

lemma prod_pos_w_symm_of_odd (w : T.W) (f : T.h → ℂ) (hf : ∀ a, f (-a) = - f a) :
    ∏ a ∈ C.pos, f (w.val.symm a) = C.sign w * ∏ a ∈ C.pos, f a := by
  let P := fun a ↦ -w.val.symm a ∈ C.pos
  let i := fun a ↦ if P a then -w.val.symm a else w.val.symm a
  obtain ⟨z, hz⟩ := C.exists_strict
  have hneg {a b : T.h} (ha : a ∈ C.pos) (hb : b ∈ C.pos) : -w.val.symm a ≠ w.val.symm b := by
    rw [← map_neg, w.val.symm.injective.ne_iff]
    rintro rfl
    have := hz _ hb
    rw [inner_neg_left] at this
    exact (hz _ ha).not_ge (neg_nonneg.mp this.le)
  have hi : Set.InjOn i ↑C.pos := by
    intro a ha b hb
    dsimp only [i]
    split_ifs
    · exact fun h ↦ w.val.symm.injective (neg_inj.mp h)
    · exact fun h ↦ (hneg ha hb h).elim
    · exact fun h ↦ (hneg hb ha h.symm).elim
    · exact fun h ↦ w.val.symm.injective h
  have he : C.pos.image i = C.pos := by
    refine Finset.eq_of_subset_of_card_le ?_ (Finset.card_image_of_injOn hi).ge
    intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    have : w.val.symm a ∈ T.roots := (T.w_mem_roots w⁻¹).mpr (C.pos_subset ha)
    dsimp only [i]
    split
    · assumption
    · exact (C.pos_or_neg this).resolve_right (by assumption)
  have hs : (C.sign w : ℂ) = ∏ a ∈ C.pos, if P a then -1 else 1 := by
    rw [← Finset.prod_filter, Finset.prod_const, sign]
    push_cast
    rfl
  have hp : ∏ a ∈ C.pos, f a = ∏ a ∈ C.pos, f (i a) :=
    (congrArg (fun s ↦ ∏ a ∈ s, f a) he.symm).trans (Finset.prod_image hi)
  rw [hs, hp, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  by_cases h : P a <;> simp [i, h, hf]

lemma eval_denominator_w (w : T.W) (z : T.h) :
    T.eval (w.val z) C.denominator = C.sign w * T.eval z C.denominator := by
  simp_rw [C.eval_denominator_prod, ← inner_w_symm]
  refine C.prod_pos_w_symm_of_odd w
    (fun a ↦ Complex.exp (⟪a, z⟫ * I / 2) - Complex.exp (-⟪a, z⟫ * I / 2)) ?_
  intro a
  rw [inner_neg_left, Complex.ofReal_neg, neg_neg, neg_sub]

lemma coeff_denominator_mul_formalChar_w (x : URep.Class G) (w : T.W) (m : T.h) :
    (C.denominator * T.formalChar x).coeff (w.val m) =
      C.sign w * (C.denominator * T.formalChar x).coeff m := by
  let f := C.denominator * T.formalChar x
  have he : f.mapDomain w.val.symm = C.sign w • f := by
    apply T.eval_ext
    intro z
    rw [eval_mapDomain_w, map_zsmul, zsmul_eq_mul]
    unfold f
    rw [map_mul, map_mul, eval_formalChar, eval_formalChar, C.eval_denominator_w,
      ← T.onS_exp, T.char_onS_invariant, mul_assoc]
  calc
    _ = (f.mapDomain w.val.symm).coeff (w.val.symm (w.val m)) :=
      (Finsupp.mapDomain_apply_of_injective w.val.symm.injective ..).symm
    _ = _ := by rw [he, w.val.symm_apply_apply, coeff_smul, Finsupp.smul_apply, smul_eq_mul]

/-- Triangularity of the Weyl denominator transform on coefficients. -/
lemma coeff_denominator_mul_of_maximal (f : ℤ[T.h]) (m : T.h)
    (hm : ∀ n, f.coeff n ≠ 0 → C.RootLE m n → m = n) :
    (C.denominator * f).coeff (m + C.rho) = f.coeff m := by
  rw [denominator, mul_assoc, add_comm, coeff_single_mul_add, one_mul]
  generalize hs : C.pos = s
  replace hs := hs.symm.subset
  induction s using Finset.induction generalizing m with
  | empty => simp
  | @insert a s ha ih =>
    obtain ⟨hap, hs'⟩ := Finset.insert_subset_iff.mp hs
    have hle : C.RootLE m (a + m) := by
      rw [RootLE, add_sub_cancel_right]
      exact AddSubmonoid.subset_closure hap
    have hne : m ≠ a + m := Ne.symm (by
      simpa using (T.mem_roots.mp (C.pos_subset hap)).1)
    have hlt (n : T.h) (hn : f.coeff n ≠ 0) (hl : C.RootLE (a + m) n) : False := by
      obtain rfl := hm n hn (hle.trans hl)
      exact hne (hle.antisymm hl)
    have hz : f.coeff (a + m) = 0 :=
      by_contra fun hn ↦ hlt _ hn (RootLE.refl C _)
    rw [Finset.prod_insert ha, mul_assoc, sub_mul, one_mul, coeff_sub,
      Finsupp.sub_apply, coeff_single_mul_apply, neg_neg, ih m hm hs',
      ih (a + m) (fun n hn hl ↦ (hlt n hn hl).elim) hs', hz, mul_zero, sub_zero]

lemma support_denominator_mul (f : ℤ[T.h]) (hf : ∀ n, f.coeff n ≠ 0 → n ∈ T.X)
    (m : T.h) (hm : (C.denominator * f).coeff m ≠ 0) : m - C.rho ∈ T.X := by
  by_contra h
  have hx (n : T.h) (hn : f.coeff n ≠ 0) (hle : C.RootLE (m - C.rho) n) : False :=
    h (by simpa using T.X.sub_mem (hf n hn) hle.mem_X)
  rw [← sub_add_cancel m C.rho, C.coeff_denominator_mul_of_maximal f _
    (fun n hn hle ↦ (hx n hn hle).elim)] at hm
  exact hx _ hm (RootLE.refl C _)

lemma coeff_denominator_mul_formalChar_of_maximal (x : URep.Class G) (m : T.h)
    (hm : ∀ n ∈ T.weights x, C.RootLE m n → m = n) :
    (C.denominator * T.formalChar x).coeff (m + C.rho) = (T.weights x).count m := by
  rw [C.coeff_denominator_mul_of_maximal, coeff_formalChar]
  intro n hn
  exact hm _ (by simpa [coeff_formalChar] using hn)

end OAI.LieTheory.Langlands.SubTor.Chamber
