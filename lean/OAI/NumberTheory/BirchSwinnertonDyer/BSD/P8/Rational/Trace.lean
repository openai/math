module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.TwistDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.WeilTrace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RepFinite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Rational.Induced
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FrobOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateProduct
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.NatHom.IsIsogeny.Isogeny
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Finite
import OAI.NumberTheory.BirchSwinnertonDyer.Representation.Equiv
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Rational.Cyclic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Rational.Bridge


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Rational

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common _root_.Representation Representation
open scoped RepNotation

variable {K F : Type} [Field K] [NumberField K] [Places K]
    [Field F] [NumberField F] [Algebra K F] [IsGalois K F]
    (A : AV K) (i : F →ₐ[K] AlgebraicClosure K)

private abbrev regular (G : Type) [Group G] [Finite G] : FiniteRep ℂ G :=
  .of (leftRegular ℂ G)

variable (U : FiniteRep ℂ Gal(F/K))

omit [Places K] in
private lemma equiv_trace (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] :
    Nonempty ((A.ρVC ℓ).tprod (inflate i ((regular _).tprod U)) ≃ᵣ
      (((A.traceKernel F).ρVC ℓ).tprod (inflate i U)).prod
        ((A.ρVC ℓ).tprod (inflate i U))) := by
  obtain ⟨e⟩ := equiv_regular A i ℓ
  obtain ⟨_, h⟩ := A.traceKernel_isogenous F
  obtain ⟨g⟩ := distribute_left ((A.traceKernel F).ρVC ℓ) (A.ρVC ℓ) (inflate i U)
  refine ⟨(Representation.TensorProduct.assoc (A.ρVC ℓ) (inflate i (regular _))
    (inflate i U)).symm.trans ((Representation.Equiv.tensorEquiv ?_ (.refl _)).trans g)⟩
  exact e.trans ((h.equivVpC ℓ).symm.trans (GS.prodVpC ℓ _ _))

private lemma trace_eq :
    T A i ((regular _).tprod U) = T (A.traceKernel F) i U * T A i U := by
  funext v
  let := padicComplex (auxPrime v)
  obtain ⟨e⟩ := equiv_trace A i U (auxPrime v)
  change _ = T _ i U v * T _ i U v
  rw [factor, factor, factor, ← frobPoly_prod]
  exact frobPoly_equiv true e v

variable (ψ : Gal(F/K) →* ℂ) (hψ : Function.Injective ψ)
    {d : ℕ} (hd : Module.finrank K F = d) (j : Fin d)
    {z : ℂ} (hz : 1/2 < z.re)

private abbrev power (j : Fin d) : FiniteRep ℂ Gal(F/K) :=
  .of (line (ψ ^ j.val))

include hψ hd hz

private lemma trace_logL :
    (T (A.traceKernel F) i (power ψ j)).logL z =
      ∑ k : {k : Fin d // k ≠ j}, (T A i (power ψ k.val)).logL z := by
  have h := logL_linear A i ((regular _).tprod (power ψ j)) (power ψ j)
    (fun k : {k : Fin d // k ≠ j} => power ψ k.val) (fun _ => 1)
    (fun g => by
      simp only [Rat.cast_one, one_mul]
      exact character_cycle ψ hψ ((IsGalois.card_aut_eq_finrank K F).trans hd) j g) hz
  rw [trace_eq, logL_mul (good ..) (good ..) (by linarith)] at h
  simpa using h

/-- Twisting the trace kernel by any power of a faithful character gives
the product over all other powers on the original AV. -/
theorem traceKernel_L :
    ((A.traceKernel F).twistEuler 1
      ((line (ψ ^ j.val)).pull (GalAbs.quotient i).toMonoidHom)).L z =
      ∏ k : {k : Fin d // k ≠ j},
        (A.twistEuler 1 ((line (ψ ^ k.val.val)).pull (GalAbs.quotient i).toMonoidHom)).L z := by
  have h := congrArg Complex.exp (trace_logL A i ψ hψ hd j hz)
  simp only [Complex.exp_sum, exp_logL _ _ _ hz] at h
  exact h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Rational
