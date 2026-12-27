module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.TwistDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RepFinite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TwistAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.PolarizationIsogeny
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.NatHom.IsIsogeny.Isogeny
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Finite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FrobOps
import OAI.NumberTheory.BirchSwinnertonDyer.Representation.Character
import OAI.NumberTheory.BirchSwinnertonDyer.Representation.Equiv
import Mathlib.LinearAlgebra.TensorProduct.Prod
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Rational.Bridge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Rational.Linear
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Euler.Analytic

/-!
# Additive formalism for the Euler logarithms

Write `T A i U` for the Euler product with identity projector and twist
`U` (inflated via `i`). Use polarization to write factors in terms of
`Vℓ(A)`, just as in the definition of the untwisted factors. Check
multiplicativity in `U`. Apply the clearing-denominators lemma to see
that any rational relation of characters holds on Euler logarithms.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Rational

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common _root_.Representation Representation
open scoped RepNotation

variable {K F : Type} [Field K] [NumberField K] [Places K]
    [Field F] [NumberField F] [Algebra K F] [IsGalois K F]
    (A : AV K) (i : F →ₐ[K] AlgebraicClosure K)

section distribute

variable {G X Y Z : Type} [Group G]
    [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup Z] [Module ℂ Z]
    (ρ : Representation ℂ G X) (σ : Representation ℂ G Y) (τ : Representation ℂ G Z)

private lemma right :
    Nonempty (ρ.tprod (σ.prod τ) ≃ᵣ (ρ.tprod σ).prod (ρ.tprod τ)) := by
  refine ⟨.ofLinearEquiv (TensorProduct.prodRight ℂ ℂ X Y Z) (fun g x => ?_)⟩
  induction x using _root_.TensorProduct.inductionOn with
  | add _ _ h k => simp only [map_add, h, k]
  | tmul => simp

lemma distribute_left :
    Nonempty ((ρ.prod σ).tprod τ ≃ᵣ (ρ.tprod τ).prod (σ.tprod τ)) := by
  refine ⟨.ofLinearEquiv (TensorProduct.prodLeft ℂ ℂ X Y Z) (fun g x => ?_)⟩
  induction x using _root_.TensorProduct.inductionOn with
  | add _ _ h k => simp only [map_add, h, k]
  | tmul x y => cases x; simp

end distribute

variable (U V : FiniteRep ℂ Gal(F/K))

/-- Inflate to the absolute Galois group. -/
abbrev inflate : Representation ℂ (GalAbs K) U :=
  U.ρ.pull (GalAbs.quotient i).toMonoidHom

/-- Euler product of the twist. -/
abbrev T : Euler (FPlace K) :=
  A.twistEuler 1 (inflate i U)

lemma good : (T A i U).Good (-1/2) :=
  A.twistEuler_good (.one) (openKer_pull_quotient U.ρ i)

lemma factor (v : FPlace K) :
    letI := padicComplex (auxPrime v)
    T A i U v = frobPoly true ((A.ρVC (auxPrime v)).tprod (inflate i U)) v := by
  let := padicComplex (auxPrime v)
  obtain ⟨_, h⟩ := A.isogenous_dual
  refine (A.twistEuler_one_eq_frobPoly (openKer_pull_quotient U.ρ i)
    v _ (auxPrime_ne v)).trans (frobPoly_equiv true ?_ v)
  exact (h.equivVpC _).symm.tensorEquiv (.refl _)

lemma equiv (h : U.character = V.character) : T A i U = T A i V := by
  obtain ⟨e⟩ := equiv_of_character_eq h
  exact A.twistEuler_equiv 1 (e.pullEquiv _)

lemma prod : T A i (U.prod V) = T A i U * T A i V := by
  funext v
  let := padicComplex (auxPrime v)
  change _ = T A i U v * T A i V v
  obtain ⟨e⟩ := right (A.ρVC (auxPrime v)) (inflate i U) (inflate i V)
  rw [factor, factor, factor, ← frobPoly_prod]
  exact frobPoly_equiv true e v

lemma logL_linear {ι : Type*} [Fintype ι]
    (W : ι → FiniteRep ℂ Gal(F/K)) (b : ι → ℚ)
    (h : ∀ g, U.character g - V.character g = ∑ d, (b d : ℂ) * (W d).character g)
    {z : ℂ} (hz : 1/2 < z.re) :
    (T A i U).logL z - (T A i V).logL z = ∑ d, (b d : ℂ) * (T A i (W d)).logL z := by
  apply linear (f := fun M => (T A i M).logL z) _ _ h
  · intros
    rw [prod, logL_mul (good ..) (good ..) (by linarith)]
  · intro _ _ h
    rw [equiv _ _ _ _ h]

lemma exp_logL {z : ℂ} (hz : 1/2 < z.re) :
    Complex.exp ((T A i U).logL z) = (T A i U).L z :=
  (good A i U).exp_logL (by linarith)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Rational
