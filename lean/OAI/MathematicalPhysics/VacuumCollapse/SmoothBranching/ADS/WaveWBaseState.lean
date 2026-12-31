module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWBaseNormal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveTreeAPICoreProject

/-!
# Linearity of the state condition
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

public section

namespace Grav.State

alias smul_real := State.smul
alias sum := Grav.state_sum

end Grav.State

namespace GravPair.State

variable {a b : GravPair}

theorem zero : (0 : GravPair).State where
  pos := .zero
  neg := by rw [Prod.snd_zero, star_zero]; exact .zero

theorem add (ha : a.State) (hb : b.State) : (a + b).State where
  pos := ha.pos.add hb.pos
  neg := by rw [Prod.snd_add, star_add]; exact ha.neg.add hb.neg

theorem smul (ha : a.State) (c : ℂ) : (c • a).State where
  pos := ha.pos.csmul c
  neg := by rw [Prod.smul_snd, star_smul]; exact ha.neg.csmul _

theorem smul_real (ha : State a) (r : ℝ) : State (r • a) := by
  simpa only [Complex.coe_smul] using ha.smul (r : ℂ)

theorem negate (ha : State a) : State (-a) := by
  simpa only [neg_one_smul] using ha.smul (-1)

theorem sub (ha : State a) (hb : State b) : State (a - b) := by
  rw [sub_eq_add_neg]; exact ha.add hb.negate

theorem sum {ι : Type*} {s : Finset ι} {f : ι → GravPair} (h : ∀ i ∈ s, State (f i)) :
    State (∑ i ∈ s, f i) :=
  Finset.sum_induction _ State (fun _ _ => add) zero h

end GravPair.State

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
