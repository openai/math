module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Mark.CabinDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Mark.Route
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Mark.Lattice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LatticeWeil
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BettiCoord.Cof
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.WeilBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Inclusion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ByPlace

/-!
# Existence of cabin
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Mark
open BSD Common CategoryTheory Abelian _root_.Matrix Matrix

variable {K : Type} [Field K] [NumberField K] [Places K] [Algebra K ℂ]
variable {A : Points K} {η : AlgebraicClosure K →ₐ[K] ℂ}

open BettiCoord

private lemma aux (B : AV K) (M : Mark B.spec η)
    (X : AV ℚ) (f : B.toGS ⟶ X.toGS.bc (algebraMap ℚ K))
    (u : X.toGS.bc (algebraMap ℚ K) ⟶ B.toGS)
    (h : f ≫ u = 𝟙 _) : Nonempty M.Cabin := by
  obtain ⟨i,hi⟩ := qbar_link η
  let b := bettiBasis B M.b M.periods
  let c := cofBasis X.toGS K
  refine ⟨{
    X := X
    j := (GalAbs.restrict i).toMonoidHom
    inj := GalAbs.restrict_injective i
    opens := (GalAbs.restrict_isOpenEmbedding i).isOpenMap
    cont := (GalAbs.restrict i).continuous
    cyclo := fun ℓ _ g => congrArg
      (fun a : ℤ_[ℓ]ˣ => algebraMap ℚ_[ℓ] ℂ (a.val : ℚ_[ℓ])) (cyc_galRestrict i ℓ g)
    route := route_restrict i
    I := mat _ _ b c f
    R := mat _ _ c b u
    retract := mat_retract _ _ b c f u h
    i_move := fun ℓ g => ?_
    r_move := fun ℓ g => ?_
    i_lie := ?_
    r_lie := ?_ }⟩
  · have z := move _ _ b c η ℓ f g
    rw [rhoZ_eq B M, rhoZ_cof _ _ i hi] at z
    exact z
  · have z := move _ _ c b η ℓ u g
    rw [rhoZ_eq B M, rhoZ_cof _ _ i hi] at z
    exact z
  · refine ⟨(cofLie X.toGS K).symm.toLinearMap ∘ₗ f.lieOver ℂ ∘ₗ
        (chart B M.b).symm.toLinearMap, fun x => ?_⟩
    apply (cofLie X.toGS K).injective
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← period_eq B]
    simp only [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      LinearEquiv.apply_symm_apply, cofLie_per]
    exact BettiCoord.lie _ _ b c f x
  · refine ⟨(chart B M.b).toLinearMap ∘ₗ u.lieOver ℂ ∘ₗ
        (cofLie X.toGS K).toLinearMap, fun x => ?_⟩
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← period_eq B,
      LinearEquiv.coe_coe, LinearEquiv.coe_coe, cofLie_per, BettiCoord.lie _ _ c b]

attribute [local instance] Algebra.FormallyUnramified.of_isSeparable

/-- Common retract in an ambient abelian variety over ℚ (take Weil restriction). -/
lemma cabin (M : Mark A η) (h : A.IsAV) : Nonempty M.Cabin :=
  aux h.av M (h.av.res ℚ) (h.av.resIncl ℚ) (h.av.resEval ℚ) h.av.resIncl_resEval

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Mark
