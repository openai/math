module
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.Defs
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.Gauss
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Integral

/-! # Scalar action by color -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

open scoped Quaternion

/-! ## Reading coefficients -/

section
variable {q r : ℍ}

@[simp] theorem gaussRe_zero : gaussRe 0 = 0 := by simp [gaussRe]
@[simp] theorem gaussIm_zero : gaussIm 0 = 0 := by simp [gaussIm]

@[simp] theorem gaussRe_one : gaussRe 1 = 1 := by simp [gaussRe]
@[simp] theorem gaussIm_one : gaussIm 1 = 0 := by simp [gaussIm]

@[simp] theorem gaussRe_intCast (n : ℤ) : gaussRe n = n := by simp [gaussRe]
@[simp] theorem gaussIm_intCast (n : ℤ) : gaussIm n = 0 := by simp [gaussIm]

@[simp] theorem gaussRe_natCast (n : ℕ) : gaussRe n = n := by simp [gaussRe]
@[simp] theorem gaussIm_natCast (n : ℕ) : gaussIm n = 0 := by simp [gaussIm]

@[simp] theorem gaussRe_qi : gaussRe qi = 0 := by simp [gaussRe]
@[simp] theorem gaussIm_qi : gaussIm qi = 1 := by simp [gaussIm]

@[simp] theorem gaussRe_star (q : ℍ) : gaussRe (star q) = gaussRe q := by simp [gaussRe]

theorem gaussIm_of_qInt (hq : q ∈ qInt) : gaussIm q = 0 := by
  obtain ⟨n, rfl⟩ := mem_qInt.mp hq
  exact gaussIm_intCast n

theorem cast_gaussRe (hq : q ∈ qIntI) : (gaussRe q : ℝ) = q.re := by
  obtain ⟨a, b, rfl⟩ := mem_qIntI.mp hq
  simp [gaussRe]

theorem cast_gaussIm (hq : q ∈ qIntI) : (gaussIm q : ℝ) = q.imI := by
  obtain ⟨a, b, rfl⟩ := mem_qIntI.mp hq
  simp [gaussIm]

theorem gaussRe_add_gaussIm (hq : q ∈ qIntI) :
    (gaussRe q : ℍ) + gaussIm q * qi = q := by
  obtain ⟨a, b, rfl⟩ := mem_qIntI.mp hq
  simp [gaussRe, gaussIm]

theorem gaussIm_star (hq : q ∈ qIntI) :
    gaussIm (star q) = -gaussIm q := by
  unfold gaussIm
  rw [Quaternion.imI_star, ← cast_gaussIm hq, ← Int.cast_neg,
    Int.floor_intCast, Int.floor_intCast]

theorem gaussRe_add (hr : r ∈ qIntI) :
    gaussRe (q + r) = gaussRe q + gaussRe r := by
  rw [gaussRe, Quaternion.re_add, ← cast_gaussRe hr, Int.floor_add_intCast]
  rfl

theorem gaussIm_add (hr : r ∈ qIntI) :
    gaussIm (q + r) = gaussIm q + gaussIm r := by
  rw [gaussIm, Quaternion.imI_add, ← cast_gaussIm hr, Int.floor_add_intCast]
  rfl

theorem gaussRe_mul (hq : q ∈ qIntI) (hr : r ∈ qIntI) :
    gaussRe (q*r) = gaussRe q * gaussRe r - gaussIm q * gaussIm r := by
  apply_fun ((↑) : ℤ → ℝ)
  · rw [Int.cast_sub, Int.cast_mul, Int.cast_mul, cast_gaussRe (mul_mem hq hr),
      cast_gaussRe hq, cast_gaussRe hr, cast_gaussIm hq, cast_gaussIm hr,
      Quaternion.re_mul]
    obtain ⟨_,_,hj,hk⟩ := mem_qIntI_iff.mp hq
    simp [hj, hk]
  · exact Int.cast_injective

theorem gaussIm_mul (hq : q ∈ qIntI) (hr : r ∈ qIntI) :
    gaussIm (q*r) = gaussRe q * gaussIm r + gaussIm q * gaussRe r := by
  apply_fun ((↑) : ℤ → ℝ)
  · rw [Int.cast_add, Int.cast_mul, Int.cast_mul, cast_gaussIm (mul_mem hq hr),
      cast_gaussRe hq, cast_gaussRe hr, cast_gaussIm hq, cast_gaussIm hr,
      Quaternion.imI_mul]
    obtain ⟨_,_,hj,hk⟩ := mem_qIntI_iff.mp hq
    simp [hj, hk]
  · exact Int.cast_injective

end

namespace Curve
open AG AG.Space CategoryTheory
variable (E : Curve) {A : Type} [CommRing A] [E.Smooth A]
  {B : Type} [CommRing B] [E.Smooth B]

/-! ## Across colors -/

section
variable (A)

@[simp] theorem colorId_self (a : Color) : E.colorId A a a = 𝟙 _ := by simp [colorId]

theorem colorId_of_ne {a b : Color} (h : a ≠ b) : E.colorId A a b = 0 := by
  simp [colorId, Ne.symm h]

theorem colorId_additive (a b : Color) : (E.colorId A a b).Additive := by
  rcases eq_or_ne a b with rfl|h
  · rw [colorId_self]; exact .id
  · rw [colorId_of_ne _ _ h]; exact .zero

theorem base_colorId (a b : Color) (f : A →+* B) :
    (E.colorId A a b).base f = E.colorId B a b := by
  rcases eq_or_ne a b with rfl|h
  · rw [colorId_self, colorId_self]; rfl
  · rw [colorId_of_ne _ _ h, colorId_of_ne _ _ h]; rfl

end

variable (I : OptI A)

@[simp] theorem colorI_E : E.colorI I .E = 0 := rfl

theorem colorI_M (h : I.isSome) : E.colorI I .M = (I.get h).hom := by simp [colorI, h]

@[simp] theorem colorI_some_M (i : RootI A) : E.colorI (.some i) .M = i.hom :=
  E.colorI_M _ trivial

theorem colorI_of_not (h : ¬I.isSome) (a : Color) : E.colorI I a = 0 := by
  cases a <;> simp [colorI, h]

@[simp] theorem colorI_none (a : Color) : E.colorI (.none : OptI A) a = 0 :=
  E.colorI_of_not _ OptI.isSome_none _

@[simp] theorem colorI_neg (a : Color) : E.colorI (-I) a = - E.colorI I a := by
  cases I using OptI.cases with
  | none => rw [OptI.neg_none, colorI_none, neg_zero]
  | some i =>
    have := E.smooth_aux (R := A)
    cases a
    · rw [colorI_E, colorI_E, neg_zero]
    rw [OptI.neg_some, colorI_some_M, colorI_some_M]
    exact i.neg_hom

theorem colorI_additive (a : Color) : (E.colorI I a).Additive := by
  cases a
  · exact .zero
  by_cases h : I.isSome
  · have := E.smooth_aux (R := A)
    rw [colorI_M E I h]; exact (I.get h).additive
  rw [colorI_of_not E I h]; exact .zero

theorem colorI_sq (h : I.isSome) :
    E.colorI I .M ≫ E.colorI I .M = -𝟙 _ := by
  rw [colorI_M E I h]
  have := E.smooth_aux (R := A)
  exact (I.get h).hom_hom

theorem base_colorI (a : Color) (f : A →+* B) :
    (E.colorI I a).base f = E.colorI (I.map f) a := by
  cases a
  · rfl
  by_cases h : I.isSome
  · rw [colorI_M E I h, colorI_M E (I.map f) h]
    exact (I.get h).base_hom f
  rw [colorI_of_not E I h, colorI_of_not E (I.map f) h]
  rfl

/-! ## Scalar -/

variable (a b : Color)

theorem scalar_additive (q : ℍ) : (E.scalar I a b q).Additive :=
  .add ((E.colorId_additive A a b).zsmul _)
    (((E.colorId_additive A a b).comp (E.colorI_additive I a)).zsmul _)

theorem scalar_of_ne {a b : Color} (h : a ≠ b) (q : ℍ) : E.scalar I a b q = 0 := by
  rw [scalar, colorId_of_ne _ _ h, (E.colorI_additive I a).zero_comp]
  simp

theorem scalar_self (q : ℍ) :
    E.scalar I a a q = gaussRe q • 𝟙 _ + gaussIm q • E.colorI I a := by
  rw [scalar, colorId_self, Category.id_comp]

@[simp] theorem scalar_zero : E.scalar I a b 0 = 0 := by simp [scalar]
@[simp] theorem scalar_one : E.scalar I a b 1 = E.colorId A a b := by simp [scalar]

@[simp] theorem scalar_intCast (n : ℤ) : E.scalar I a b n = n • E.colorId A a b := by
  simp [scalar]

@[simp] theorem scalar_natCast (n : ℕ) : E.scalar I a b n = n • E.colorId A a b := by
  simp [scalar]

theorem scalar_qi : E.scalar I a b qi = E.colorId A a b ≫ E.colorI I a := by
  simp [scalar]

@[simp] theorem scalar_same_qi : E.scalar I a a qi = E.colorI I a := by simp [scalar_qi]

theorem base_scalar (q : ℍ) (f : A →+* B) :
    (E.scalar I a b q).base f = E.scalar (I.map f) a b q := by
  rw [scalar, scalar, ← E.base_colorId A a b f, ← E.base_colorI I a f]
  rfl

variable {q r : ℍ}

theorem scalar_indep (J : OptI A) (hq : q ∈ qInt) :
    E.scalar I a b q = E.scalar J a b q := by
  simp [scalar, gaussIm_of_qInt hq]

theorem scalar_neg_star (hq : q ∈ qIntI) :
    E.scalar (-I) a b (star q) = E.scalar I a b q := by
  simp [scalar, gaussIm_star hq]

theorem scalar_add (hr : r ∈ qIntI) :
    E.scalar I a b (q+r) = E.scalar I a b q + E.scalar I a b r := by
  simp only [scalar, gaussRe_add hr, gaussIm_add hr, add_smul]
  exact add_add_add_comm ..

theorem scalar_neg (hq : q ∈ qIntI) :
    E.scalar I a b (-q) = - E.scalar I a b q := by
  rw [eq_neg_iff_add_eq_zero, ← scalar_add _ _ _ _ hq, neg_add_cancel, scalar_zero]

theorem scalar_sum {ι : Type*} (s : Finset ι) (f : ι → ℍ) (hf : ∀ i ∈ s, f i ∈ qIntI) :
    E.scalar I a b (∑ i ∈ s, f i) = ∑ i ∈ s, E.scalar I a b (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have ht : ∀ j ∈ s, _ := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, scalar_add _ _ _ _ (sum_mem ht), ih ht]

theorem scalar_mul_same (hq : q ∈ a.intCoeff I.isSome) (hr : r ∈ qIntI) :
    E.scalar I a a (q*r) = E.scalar I a a r ≫ E.scalar I a a q := by
  obtain ⟨hm, him⟩ := Color.mem_intCoeff.mp hq
  have add := E.colorI_additive I a
  simp only [scalar_self, gaussRe_mul hm hr, gaussIm_mul hm hr, Hom.comp_add,
    Hom.comp_zsmul, Category.comp_id, add.add_comp, add.zsmul_comp, Category.id_comp,
    add_smul, sub_smul, smul_add, mul_smul]
  by_cases h : q.imI = 0
  · have hz : gaussIm q = 0 := by simp [gaussIm, h]
    simp only [hz, zero_smul, sub_zero, add_zero]
  · have hs : E.colorI I a ≫ E.colorI I a = -𝟙 _ := by
      obtain ⟨rfl, hI⟩ := him h
      exact E.colorI_sq I hI
    rw [hs, smul_neg, smul_neg]
    abel

theorem scalar_mul (c : Color) (hq : q ∈ a.intCoeff I.isSome)
    (hc : q ≠ 0 → a = b) (hr : r ∈ qIntI) :
    E.scalar I a c (q*r) = E.scalar I b c r ≫ E.scalar I a b q := by
  by_cases hz : q = 0
  · simp [hz]
  obtain rfl := hc hz
  rcases eq_or_ne a c with rfl|h
  · exact E.scalar_mul_same I a hq hr
  rw [scalar_of_ne _ _ h, scalar_of_ne _ _ h, (E.scalar_additive ..).zero_comp]

end Curve
end OAI.NumberTheory.BSD.RADCOM
