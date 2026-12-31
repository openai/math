module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondTailIncoming
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailDeck
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJet
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.Venue.SecondTailWinding
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Clock.Site -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailUpgrade -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Settings.SixthChannelsRepBase

-- internal

/-!
# Tail transport asymptotics in rig coordinates

The normalized generator and the amplitude lift, for the base. [V] H5/K2.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

public section
noncomputable section
section
namespace Focus.Job.Venue
open Veil ER Set

variable {c : Source.Config} {j : Job c}

@[expose] section
variable (v : Venue j)

/-- Unit lifts. -/
def lifts (j : Job c) (k : Fin 2) (t : ℝ) :=
  Tail.raise j.base t t (Pi.single k 1)

/-- For the rig-time generator `Wind.gen`: its leading approximation
R deep down the rig, and good evolution of R: a growth bound at the
characteristic exponent, and the lift as an exact solution compatible in the
deep limit with the polarization constraints (`close`). -/
structure Clocked (i : j.Id) (R : ℝ → Wind.MatrixE) : Prop where
  bounded (t : ℋ ℝ) : ordinary.Sym ⊤ R t 1 1
  growth : ∃ C : ℝ, ∀ s t : ℝ, s ≤ t →
    ‖Ode.prop R s t‖ ≤ C * Real.exp (j.D.b.κ * j.m * (t-s))
  lift (k) (t : ℋ ℝ) : ordinary.Sym ⊤ (lifts j k) t 1 (depthSize j t j.m)
  evolve (k) (t : ℝ) : HasDerivAt (lifts j k) (R t (lifts j k t)) t
  approx : v.RigBd ordinary univ i 0 (24*j.w) (bonus c) (fun z => Wind.gen v i z - R (z 0))
  sweep_inv : v.RigBd ordinary univ i 0 (24*j.w) 1 (fun z => (sweep j i (v.fly i z))⁻¹)
  det_inv : v.RigBd ordinary univ i 0 (24*j.w) 0 (fun z => (Raw.det (j.base.pull (v.fly i z)))⁻¹)
  close (z : ℋ Pt) (hz : Ev (z ∈ v.rig univ i 0 (24*j.w))) (hd : Cv (depthSize j (z 0) 1) 0) :
    let x : ℋ Pt := v.fly i z
    let g : ℋ (Ten ℝ) := j.base.pull x
    let b : ℋ ℝ := depthSize j (z 0) j.m
    ∃ w : ℋ (Fin 2 → Ten ℝ),
      Ev (Carve.Stereo g (grad4 (j.beam i).phase x) w) ∧
      (∀ k, Cv (b⁻¹ • lifts j k (z 0) - w k) 0) ∧
      ordinary.Dom (1 : ℋ ℝ) (Raw.deWitt (invTen g) (w 0) (w 0))
  inverse (z : ℋ Pt) (hz : Ev (z ∈ v.rig univ i 0 (24*j.w))) :
    ordinary.Dom (invTen (j.base.pull (v.fly i z))) 1

end

theorem Sound.clocked [c.Ready] {v : Venue j}
    (hv : v.Sound) (hd : j.root.Deck j.D) (i) : ∃ R, v.Clocked i R := /-impl-/ by
  let a : Tail.Clock.Site c := ⟨j, v, hv, hd, i⟩
  refine ⟨a.R, {
    bounded := a.bound
    growth := a.forward
    lift := fun k t => a.lift_bound t k
    evolve := a.lift_deriv
    approx := a.approx
    sweep_inv := ?_
    det_inv := ?_
    close := ?_
    inverse := fun _ hz => a.inverse hz
  }⟩
  · intro z hz
    simp only [depthSize, Real.rpow_one]
    exact a.sweep_inv hz
  · intro z hz
    simp only [depthSize, Real.rpow_zero]
    exact a.det_inv hz
  · intro z hz hc
    simp only [depthSize, Real.rpow_one] at hc
    obtain ⟨h⟩ := a.deep hz hc
    exact h.close a

end Focus.Job.Venue
end

open ER

variable {c : Source.Config} [c.Ready]

/-- Supplement: scale covector in the aligned frozen settings.
As used on the wedge; the calculation itself is global. -/
theorem Station.Deck.ice_z {s : Station c} {D : Wedge.Drum} (h : s.Deck D)
    {x} (_hx : x ∈ D.wedge) :
    Raw.z (s.orbit.ice.a x) = grad4 (fun y => -y 0) x := /-impl-/ by
  let p := s.deckPlay D
  have hs : p.Settings := h.host.settings
  have he : p.par.ell = fun y => -y 0 := h.good.bg.setup.ell .inner
  have hz : Raw.z ∘ p.frozen.a = grad4 p.par.ell := by
    obtain ⟨_, _, hc⟩ := hs.channels
    funext y
    change Raw.z (((p.par.repeated 0 p.L).freeze p.g).a y) = _
    rw [hc.rep_a hs.noScale]
    rfl
  have hp : CAt ⊤ p.phi x := h.phi x trivial
  change pullCov p.phi (Raw.z ∘ p.frozen.a) x = _
  rw [hz, he, ← pull_cov_grad (hp.diff le_top) (by fun_prop)]
  rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
