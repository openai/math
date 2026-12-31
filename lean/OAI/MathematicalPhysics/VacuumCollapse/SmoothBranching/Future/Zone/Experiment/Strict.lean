module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future.Zone.Experiment.Trial
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix

/-!
# Input bound option

The feature `Concrete` already ensures the cutoffs of our constraint solver.
Here we can impose, in addition, any finite-order smallness on the pair control
— in particular as at An2 (Sobolev level 40). As throughout, these are the
variables **of the local experiment**, i.e. with coordinates and units
normalized as in `BoxLab`. Use the same Smooth Futures theorem with the
restricted trial set.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future.Zone.Experiment

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

noncomputable section

open Filter Constraint PDE
open scoped ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

/-- Still concrete; require also small pair input (bound ε) in the
pair ball of index k (orders k+1 and k). E.g. use k=39. -/
@[expose] public def strictSet (k : ℕ) (ε : ℝ) : TrialSet :=
  fun _ _ _ _ => {e | Concrete e ∧ ∀ u, e.u.Small u → PairBall k (pair u) ε}

private theorem restrict_trial (k : ℕ) {ε τ Λ : ℝ} (hε : 0 < ε) {m P}
    (e : Trial τ Λ m P) (ok : Concrete e) :
    (strictSet k ε τ Λ m P).Nonempty := by
  obtain ⟨d, s, hs, hm, hσ, ho, hr⟩ := ok
  let c : Controls Control := {
    e.u with
    Small u := e.u.Small u ∧ PairBall k (pair u) ε
    small_zero := ⟨e.u.small_zero, PairBall.zero.mono hε.le⟩
    allowed hu := e.u.allowed hu.1
    eventually_small := by
      intro ι l u ha ht
      have he := e.u.eventually_small ha ht
      have hp : ∀ᶠ i in l, IsPeriodic (pair (u i)) :=
        he.mono fun i hi => (hr _ hi).2.ready.allowed.regular.fst.per
      have ht' : TendsCOn ∞ l (fun i => pair (u i)) 0 Set.univ := fun x hx => (ht x hx).fst
      exact he.and ((ht'.shrinks_hBall (le_inf (k+1)) hp _ hε).mono fun _ hi =>
        PairBall.of_both hi)
  }
  let f : Trial τ Λ m P := {
    e with
    u := c
    a := {
      e.a with
      continuous_g hx hu := e.a.continuous_g hx.1 (hu.mono fun _ h => h.1)
      dD_allowed hx := e.a.dD_allowed hx.1
      dD_slope hx hu := e.a.dD_slope hx.1 (hu.mono fun _ h => h.1)
      track hx hu t hv := e.a.track hx.1 (hu.mono fun _ h => h.1) t (hv.mono fun _ h => h.1)
    }
    valid hx := e.valid hx.1
    agree b hx hy := e.agree b hx.1 hy.1
  }
  exact ⟨f, ⟨d, s, hs, hm, hσ, ho, fun x h => hr x h.1⟩, fun _ h => h.2⟩

/-- One can use `strictSet k ε` for the Smooth Futures theorem. -/
public theorem strictSupply (h : Supplies concreteSet)
    (k : ℕ) {ε : ℝ} (hε : 0 < ε) : Supplies (strictSet k ε) :=
  h.mono fun _ good m Λ _ hm ht hΛ hp =>
    (good m Λ hm ht hΛ hp).mono fun _ ht' => by
      obtain ⟨e, ok⟩ := ht'
      exact restrict_trial k hε e ok

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future.Zone.Experiment
