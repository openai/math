module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Run
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSafe
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzADM
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.RunAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance

-- internal

/-!
# Slowly compact temporal metrics

On a Run we can absorb any fixed function of `bank` in a subpower loss.
This is used in the first vacuum construction [V] D to encode that e.g.
metric values stay in a suitable compact, where the compact itself can
vary, but slowly.

Here `InBank` expresses the condition, and `InBank.safe` interfaces to
generic Calc results: subpower bounds, symbol estimates, etc.
Symmetric power-small perturbations preserve it.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First

set_option autoImplicit false

open scoped Dominance

attribute [local instance] Run.curr
variable [Run] {g g' : ℋ (Mat 4)} {e : ℝ}

/-- The metric lies in a temporal compact set varying with bank. -/
structure InBank (g : ℋ (Mat 4)) : Prop where
  temporal : Ev (Temporal g)
  bound : ∃ F : ℝ → ℝ, Ev (temporalSize g ≤ F bank)

lemma bank_nat_slow (f : ℝ → ℕ) : N.g.Slow (f bank) := /-impl-/
  fun h => by dominance only [N_bank_fun (fun x => h (f x))]

lemma InBank.safe (h : InBank g) : N.g.Safe {g | Temporal g} g := /-impl-/ by
  obtain ⟨F, hf⟩ := h.bound
  exact ⟨_, bank_nat_slow (fun b => ⌈F b⌉₊), _, fun n =>
    ⟨isCompact_temporal 3 n, fun _ h => h.1⟩,
    h.temporal.and (hf.mono fun h => h.trans (Nat.le_ceil _))⟩

lemma InBank.cost (h : InBank g) : N.g.Dom (temporalSize g) 1 := /-impl-/
  h.safe.dom_of_continuousOn (fun _ hg => hg.temporalSize_cont.continuousWithinAt)

lemma InBank.det (h : InBank g) : N.g.Dom (1 : ℋ ℝ) g.det := /-impl-/ by
  have hd : N.g.Safe (Set.Ioi 0) |g.det| :=
    h.safe.map Mat.continuous_det.continuousOn.abs (fun _ t => abs_pos.mpr t.lorentz.det)
  dominance only [hd.dom_one_left]

lemma temporal_stable_bank (F : ℝ → ℝ)
    (hg : Ev (Temporal g ∧ temporalSize g ≤ F bank))
    (hs : Ev (g'.Symm)) (he : e < 0) (hd : N.Bd e (g' - g)) :
    Ev (Temporal g' ∧ temporalSize g' ≤ F bank + 1) := /-impl-/ by
  choose ε hp h using fun b => temporal_stable 3 (F b)
  have hpos : Ev (0 < ε bank) := Ev.all (hp _)
  have hn : Ev (‖g'-g‖ < ε bank) := by
    dominance only [hd, he, hpos, N_bank_fun (fun b => (ε b)⁻¹)]
  evt [hg, hs, hn]
  exact h _ _ _ hg.1 hg.2 hs (by rwa [dist_eq_norm])

lemma InBank.perturb (hg : InBank g) (hs : Ev (g'.Symm)) (he : e < 0) (hd : N.Bd e (g' - g)) :
    InBank g' := /-impl-/ by
  obtain ⟨F, hf⟩ := hg.bound
  have h := temporal_stable_bank F (hg.temporal.and hf) hs he hd
  exact ⟨h.mono And.left, fun x => F x + 1, h.mono And.right⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First
