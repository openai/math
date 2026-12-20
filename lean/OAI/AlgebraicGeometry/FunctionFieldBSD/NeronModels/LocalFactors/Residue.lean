module
public import Mathlib.RingTheory.Henselian
public import Mathlib.FieldTheory.AlgebraicClosure
import OAI.NumberTheory.Transcendence.Deep.Et.Integral
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Instances

/-!
# Constant action and residue action agree

For an equal-positive-characteristic henselian local ring with finite
residue field and an algebraically closed field over it, the residue
field of the integral closure there is just the algebraic constants.
Thus automorphism action on the residue field can be tested on roots
of unity. This justifies our inertia and geometric Frobenius conventions.
-/

@[expose] public section

open IsLocalRing

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.LocalPoly

def Root {R : Type*} [CommRing R] (x : R) : Prop :=
  ∃ n : ℕ, 0 < n ∧ x^n = 1

lemma Root.integral (A : Type*) [CommRing A] {R : Type*} [CommRing R]
    [Algebra A R] {x : R} (hx : Root x) : IsIntegral A x := by
  obtain ⟨n, hn, h⟩ := hx
  exact IsIntegral.of_pow hn (by rw [h]; exact isIntegral_one)

lemma Root.map {A B : Type*} [CommRing A] [CommRing B]
    {x : A} (hx : Root x) (f : A →+* B) : Root (f x) :=
  let ⟨n, hn, h⟩ := hx
  ⟨n, hn, by rw [← map_pow, h, map_one]⟩

variable {k Ω : Type*} [Field k] [Field Ω]

lemma Root.mem [IsAlgClosed k] (f : k →+* Ω) {x : Ω} (hx : Root x) :
    x ∈ Set.range f := by
  let := f.toAlgebra
  have h : x ∈ algebraicClosure k Ω :=
    mem_algebraicClosure_iff.mpr (hx.integral k).isAlgebraic
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic
    (algebraicClosure k Ω)] at h
  exact h

open IntermediateField in
lemma root_of_algebraic (k : Type*) [Field k] [Finite k] [Algebra k Ω]
    [Algebra.IsAlgebraic k Ω] {x : Ω} (hx : x ≠ 0) : Root x := by
  let L := k⟮x⟯
  have : FiniteDimensional k L := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  have : Finite L := Module.finite_of_finite k
  let y : L := ⟨x, mem_adjoin_simple_self k x⟩
  let u := Units.mk0 y (fun h => hx (congrArg Subtype.val h))
  have e : u ^ Nat.card Lˣ = 1 := pow_card_eq_one'
  refine ⟨_, Nat.card_pos (α := Lˣ), ?_⟩
  exact congrArg (fun t : Lˣ => t.val.val) e

private lemma residueRoot (R : Type*) [CommRing R] [IsLocalRing R] [Finite (ResidueField R)]
    {A : Type*} [CommRing A] [IsLocalRing A] [Algebra R A] [Algebra.IsIntegral R A]
    {x : ResidueField A} (hx : x ≠ 0) : Root x := by
  have : Algebra.IsIntegral R (ResidueField A) := Algebra.IsIntegral.trans A
  let : Algebra (ResidueField R) (ResidueField A) :=
    ResidueField.algebraOfIsIntegral
  have : IsScalarTower R (ResidueField R) (ResidueField A) :=
    ResidueField.isScalarTowerOfIsIntegral
  have : Algebra.IsIntegral (ResidueField R) (ResidueField A) := Algebra.IsIntegral.tower_top R
  exact root_of_algebraic (ResidueField R) hx

variable (R Ω : Type*) [CommRing R] [HenselianLocalRing R] [Field Ω] [Algebra R Ω]

lemma local_integralClosure : IsLocalRing (integralClosure R Ω) :=
  OAI.NumberTheory.Transcendence.Hensel.local_of_domain R

variable {Ω}

lemma residue_action_iff [Finite (ResidueField R)] [IsAlgClosed Ω]
    (p : ℕ) [Fact p.Prime] [CharP Ω p] {m : ℕ} (hm : m ≠ 0) (σ : Ω ≃ₐ[R] Ω) :
    (∀ x : integralClosure R Ω, ∃ y : integralClosure R Ω,
      y.val = σ x.val ∧ ¬ IsUnit (y^m - x)) ↔
    (∀ x : Ω, (∃ n : ℕ, 0 < n ∧ x^n = 1) → (σ x)^m = x) := by
  let := (ZMod.castHom (dvd_refl p) Ω).toAlgebra
  let C := algebraicClosure (ZMod p) Ω
  let A := integralClosure R Ω
  have : IsLocalRing A := local_integralClosure R Ω
  have : IsAlgClosed C := IsAlgClosure.isAlgClosed (ZMod p)
  have rt (z : C) (hz : z ≠ 0) : Root z.val :=
    (root_of_algebraic (ZMod p) hz).map C.val.toRingHom
  have int (z : C) : z.val ∈ A := by
    rcases eq_or_ne z 0 with rfl|hz
    · exact A.zero_mem
    · exact (rt z hz).integral R
  let i := C.val.toRingHom.codRestrict A int
  let res := residue A
  constructor
  · intro h x hx
    change Root x at hx
    obtain ⟨z, hz⟩ := hx.mem C.val.toRingHom
    obtain ⟨w, hw⟩ := (hx.map σ).mem C.val.toRingHom
    change z.val = x at hz
    change w.val = σ x at hw
    obtain ⟨y, hy, hy'⟩ := h (i z)
    have eq : y = i w := Subtype.ext (hy.trans ((congrArg σ hz).trans hw.symm))
    have hz' := (residue_eq_zero_iff (R := A) _).mpr hy'
    rw [eq, ← map_pow, map_sub, sub_eq_zero] at hz'
    have e := (res.comp i).injective hz'
    rw [← hw, ← hz]
    exact congrArg Subtype.val e
  · intro h x
    have surj : Function.Surjective (res.comp i) := by
      intro y
      rcases eq_or_ne y 0 with rfl|hy
      · exact ⟨0, map_zero _⟩
      · exact (residueRoot R hy).mem _
    let τ : A →+* A := σ.mapIntegralClosure
    have : IsLocalHom τ := by unfold τ; infer_instance
    refine ⟨τ x, rfl, (residue_eq_zero_iff (R := A) _).mp ?_⟩
    obtain ⟨z, hz⟩ := surj (res x)
    change residue A (i z) = residue A x at hz
    rw [map_sub, sub_eq_zero, map_pow, ← ResidueField.map_residue, ← hz,
      ResidueField.map_residue, ← map_pow]
    congr 1
    rcases eq_or_ne z 0 with rfl|hz
    · rw [map_zero, map_zero, zero_pow hm]
    · exact Subtype.ext (h z.val (rt z hz))

end OAI.AlgebraicGeometry.FunctionFieldBSD.LocalPoly
