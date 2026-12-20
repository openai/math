module

public import OAI.NumberTheory.BSD.C07.Profile.API
public import OAI.NumberTheory.BSD.C07.Separator.Spec
import OAI.NumberTheory.BSD.C07.Profile.Rigidity

/-!
# Interpolation on good systems

Propagation plus equidistribution gives vanishing for excess mass, forcing
the Haar law and hence exact rank.
-/

open OAI.NumberTheory.HeckeWeil.AR Filter

namespace OAI.NumberTheory.BSD.Masks

variable [GenericAPI] [PropagationAPI] [C07.Haar]

private theorem Good.results
    {A : AC} [A.Tensor] [A.Ambient]
    {pr : Set Nat.Primes} {x : RDiag A pr} {V : PlaceEnv A pr}
    {G : PhaseGroup} {M : Masks x G} {R : Rot V G}
    (h : M.Good R) :
    (0 < x.rho → M.law = LayerLaw.haar G) ∧
      ∀ (w : ℝ) (P : Profile G), len (M.tapeKer w P) = x.rho * max (w - P.mass) 0 := by
  apply h.interpolate
  intro _ w P hw hc hm
  obtain ⟨l,hl⟩ := Ultrafilter.exists_le (atTop : Filter ℝ)
  apply len_eq_zero.mp
  refine h.propagation.zero l hl w hw P hc ?_
  let := h.eqDist
  rw [C07.Haar.excess_univ R.law Rot.EqDist.proof l hl w P hc hm]
  exact fun _ => Set.mem_univ _

public theorem interpolationAPI : InterpolationAPI where
  haar h := h.results.1
  len_tapeKer h := h.results.2

end OAI.NumberTheory.BSD.Masks
