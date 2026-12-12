module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GrowthBounds.Matrix
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GrowthBounds.FunctionAlgebras
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GrowthBounds

/-!
# Finite algebra coordinates and fields

The left regular representation gives another BoundedScalars+BoundedArithmetic price;
thus coordinates of a WithinBound element are WithinBound. Field inversion follows.
-/

open Matrix Module

variable {K : Type*} [CommRing K] [Algebra ℚ K] {n : Type*} [DecidableEq n] [Fintype n]

private lemma cheap_matrix (M : K →ₐ[ℚ] Matrix n n ℚ) [pk : HeightBound K] [fk : BoundedGenerators K] :
    Cheap M := by
  let p : HeightBound K := .map M
  have sh : @BoundedArithmetic K _ p := by
    let := p
    constructor
    · apply Cheap.intro; start_ticket; intro r x h
      change WithinBound r (M x.1,M x.2) .base at h
      change WithinBound r (M _) _
      rw [_root_.map_add]
      exact WithinBound.mat (fun i j => (h.fst.entry i j).add (h.snd.entry i j))
    · apply Cheap.intro; start_ticket; intro r x h
      change WithinBound r (M x.1,M x.2) .base at h
      change WithinBound r (M _) _
      rw [_root_.map_mul]
      exact WithinBound.matMul .fixed h.fst h.snd
  have mk : @BoundedScalars K _ _ p := by
    let := p
    constructor
    apply Cheap.intro; start_ticket; intro r x h
    change WithinBound r (M (algebraMap ℚ K x)) _
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    exact WithinBound.mat fun i j => h.mul (WithinBound.fixed (x := (1 : Matrix n n ℚ)) |>.entry i j)
  exact @farm_sale K K _ _ _ _ p mk sh pk fk (.id _)

omit [DecidableEq n] in
lemma cheap_repr [HeightBound K] [BoundedGenerators K] (b : Basis n ℚ K) :
    Cheap (fun x i => b.repr x i) := by
  classical
  apply Cheap.intro; start_ticket; intro r x h
  change WithinBound _ ⇑(b.repr x) _
  rw [← mul_one x, ← Algebra.leftMulMatrix_mulVec_repr]
  exact WithinBound.mulVec .fixed ((cheap_matrix _).run h) .fixed

universe u

lemma WithinBound.nonsingPaid {F : Type*} [Field F] [HeightBound F] [BoundedArithmetic F] [BoundedInverse F] {s q : GrowthTerm} :
    BoundExists fun t => ∀ {r} {I : Type u} [DecidableEq I] [Fintype I] {A : Matrix I I F},
    WithinBound r (Fintype.card I) q → WithinBound r A s → WithinBound r A⁻¹ t := by
  start_ticket; intro r I _ _ A hc ha
  rw [Matrix.inv_def, Ring.inverse_eq_inv']
  exact WithinBound.mat fun i j => (WithinBound.det hc ha).inv.mul ((WithinBound.adjugate hc ha).entry i j)

lemma farm_refill (F : Type*) [Field F] [Algebra ℚ F] [FiniteDimensional ℚ F]
    [HeightBound F] [BoundedArithmetic F] [BoundedScalars F] [BoundedGenerators F] : BoundedInverse F where
  inv := by
    let b := finBasis ℚ F
    let M := Algebra.leftMulMatrix b
    apply Cheap.intro; start_ticket; intro r x h
    apply WithinBound.split (x = 0)
    · rintro rfl
      exact .fixed
    intro hx
    have e : (M x)⁻¹ = M x⁻¹ :=
      Matrix.inv_eq_left_inv (by rw [← _root_.map_mul,inv_mul_cancel₀ hx,_root_.map_one])
    have j := WithinBound.nonsingPaid.pay .fixed ((cheap_matrix M).run h)
    rw [e] at j
    have k := WithinBound.mulVec .fixed j (WithinBound.fixed (x := ⇑(b.repr 1)))
    unfold M at k
    rw [Algebra.leftMulMatrix_mulVec_repr,mul_one] at k
    rw [← b.sum_repr x⁻¹]
    simp only [Algebra.smul_def]
    exact WithinBound.sumAll .fixed fun i =>
      (BoundedScalars.rat.run (k.ap i)).mul ((WithinBound.fixed (x:=⇑b)).ap i)

instance (F : IntermediateField ℚ ℂ) [FiniteDimensional ℚ F] : BoundedInverse F := farm_refill F
