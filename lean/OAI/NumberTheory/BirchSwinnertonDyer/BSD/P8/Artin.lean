module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TwistAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HasLead
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Meromorphic.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.ZeroFree
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Projection
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Projected


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open BSD.Common _root_.CategoryTheory CategoryTheory
open scoped TensorProduct

theorem projected (A : AV ℚ) (e : ℂ ⊗[ℤ] End A.toGS) (he : IsIdempotentElem e) :
    (∃ c, HasLead (A.projEuler e).L (A.projRank e) c) ∧
    (∃ q, MeromorphicOn q Set.univ ∧
      Set.EqOn q (logDeriv (A.projEuler e).L) {z | 1/2 < z.re}) := by
  have hmod : (P5.ZeroFree (A.projEuler e).L → ∃ c, HasLead (A.projEuler e).L (A.projRank e) c) ∧
      ∃ q, MeromorphicOn q Set.univ ∧
        Set.EqOn q (logDeriv (A.projEuler e).L) {z | 1/2 < z.re} := by
    exact P5.projected A e he
  obtain ⟨h,k⟩ := hmod
  obtain ⟨_,hl⟩ := P7.projected_log A e he
  exact ⟨h hl.exists_extension,k⟩

theorem artin {K : Type} [Field K] [NumberField K] [Places K]
    {F : Type} [Field F] [NumberField F] [Algebra K F] [IsGalois K F]
    (A : AV K) (e : ℂ ⊗[ℤ] End A.toGS) (he : IsIdempotentElem e)
    {T : Type*} [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
    (τ : Representation ℂ Gal(F/K) T) (i : F →ₐ[K] AlgebraicClosure K) :
    let L := (A.twistEuler e (τ.pull (GalAbs.quotient i).toMonoidHom)).L
    (∃ c, HasLead L (A.twistMultiplicity e τ) c) ∧
    (∃ q, MeromorphicOn q Set.univ ∧
      Set.EqOn q (logDeriv L) {z | 1/2 < z.re}) := by
  intro L
  obtain ⟨Y, b, hb, h, hr⟩ := A.exists_proj_twistEuler_multiplicity τ he i
  obtain ⟨⟨c,hc⟩,q,hq,hz⟩ := projected Y b hb
  rw [hr]
  refine ⟨⟨c, hc.congr fun z hz => (h z hz).symm⟩, q, hq, ?_⟩
  intro z hz'
  have heq : Filter.EventuallyEq (nhds z) L (Y.projEuler b).L := by
    filter_upwards [Complex.continuous_re.continuousAt
      (lt_mem_nhds (show 1/2 < z.re from hz'))] with w hw using h w hw
  rw [hz hz', logDeriv, logDeriv, Pi.div_apply, Pi.div_apply,
    heq.deriv_eq, heq.self_of_nhds]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8
