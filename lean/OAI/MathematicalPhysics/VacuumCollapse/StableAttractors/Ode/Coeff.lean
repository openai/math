module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Linear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFirstZero

-- internal

/-!
# Affine flow and Duhamel derivative

Two ways to solve an affine IVP, with coefficients and source continuous near the
closed time interval: use generic flow, or write the propagator formula explicitly.
In either case the solution satisfies the ODE even at the endpoints (full derivative).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Coeff

set_option autoImplicit false

open Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {A : ℝ → E →L[ℝ] E} {s t : ℝ} {g : ℝ → E}

-- begin internal

private theorem sol_affine (h : Coeff A s t) (hg : ∀ r ∈ uIcc s t, ContDiffAt ℝ 0 g r) (x : E) :
    Sol (fun r y => A r y + g r)
      (fun r => prop A s r x + ∫ u in s..r, prop A u r (g u)) (uIcc s t) := by
  have cont : ContinuousOn g (uIcc s t) := fun r hr =>
    (hg r hr).continuousAt.continuousWithinAt
  refine fun r hr => ⟨?_, h.duhamel_hasDerivWithinAt cont x r hr⟩
  suffices ∀ y, Regular (fun r y => A r y + g r) r y from this _
  intro y
  obtain ⟨hc, L, hL⟩ := (h.mono left_mem_uIcc hr).regular y
  refine ⟨?_, L, ?_⟩
  · filter_upwards [hc, continuousAt_fst.eventually ((hg _ hr).eventually (by decide))]
      with z hz g'
    exact hz.add (g'.continuousAt.comp continuousAt_fst)
  · simpa using hL

-- end internal

public theorem flows_affine (h : Coeff A s t) (hg : ∀ r ∈ uIcc s t, ContDiffAt ℝ 0 g r)
    (x : E) :
    Flows (fun r y => A r y + g r) s t x := /-impl-/
  ⟨_, h.sol_affine hg x, by simp⟩

public theorem duhamel_hasDerivAt (h : Coeff A s t) (hg : ∀ r ∈ uIcc s t, ContDiffAt ℝ 0 g r)
    (x : E) :
    let f := fun r => prop A s r x + ∫ u in s..r, prop A u r (g u)
    HasDerivAt f (A t (f t) + g t) t := /-impl-/ by
  intro f
  have c : ∀ᶠ v in 𝓝 t, ∀ r ∈ uIcc s v, ContDiffAt ℝ 0 g r :=
    eventually_all_uIcc continuousAt_const continuousAt_id fun r hr =>
      continuousAt_snd.eventually ((hg _ hr).eventually (by decide))
  have e : f =ᶠ[𝓝 t] fun r => flow (fun u y => A u y + g u) s r x := by
    filter_upwards [c, h.localCoeff] with r cg cr
    simpa using ((h.trans cr).sol_affine cg x).flow_eq.symm
  rw [e.eq_of_nhds]
  exact (h.flows_affine hg x).hasDerivAt.congr_of_eventuallyEq e

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Coeff
