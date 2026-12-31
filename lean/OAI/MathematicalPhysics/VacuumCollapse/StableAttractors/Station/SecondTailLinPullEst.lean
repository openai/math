module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondKernelReading
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailHistory
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailDeck
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailPullEstimate -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailRuns -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailUpgrade -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.SecondTailLinPull -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEPeriodLimits -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Drift.GeoTensorJacSym

-- internal

/-!
# Estimates on the variation of the pulled tensor

Two useful regimes while working with [V] H wedge regularity.

1. Low: through the axis, without any wedge hypotheses. Use
   local symbol bounds and the variation formula.
2. High: on a wedge, with loss near the axis, as a consequence
   of upgrade for the composed components.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station

set_option autoImplicit false
public section

open scoped Source.Config

open Aug Wedge Tail Cyl
open scoped Accelerate
open Tail.Pull Filter Topology -- internal

variable {c : Source.Config} [c.Ready] {s : Station c} {D : Drum}
variable {G : Gauge} {I : ℋ (Set ℝ)} {w : ℋ (ℝ → ℝ)}
variable {u : ℋ (Feed ℝ)} {x : ℋ (Run c ℝ)}

/-- Through order W−1 with unit derivative costs; local in the charted point. -/
theorem Good.linPull_pointwise (hs : s.Good) {m : ℋ ℝ} {z : ℋ (X 4)}
    (hz : Ev (z ∈ tube 1))
    (hx : G.Sym c.W x.slots (z 0) 1 m)
    (hg : G.Sym c.W x.g (s.orbit.phi z) 1 m) :
    G.Sym ↑(c.W - 1 : ℕ) (s.orbit.linPull x) z 1 m := /-impl-/ by
  let k : ℕ∞ := ↑(c.W - 1 : ℕ)
  have h1 : k+1 ≤ c.W := by budget c [] [k]
  have hw : k ≤ c.W := le_trans (le_self_add ..) h1
  have leW : (c.W : ℕ∞) ≤ mid c := by exact_mod_cast c.W_mid
  have ch : s.orbit.Charts c.W := hs.solves.charts.lower leW
  have φ : G.Drift c.W s.orbit.phi z 1 1 := drift_phi ch hs.pos
  have δ := sym_linPhi ch hs.pos hx
  have hy : Ev (s.orbit.phi z ∈ tube 1) :=
    hz.mono fun hy => (ch.phi_tube (by norm_num)).mpr hy
  have gc : COn c.W s.orbit.g (tube 1) := hs.inner.lower leW
  have g : G.Sym c.W s.orbit.g (s.orbit.phi z) 1 1 := hs.solves.periodic.g.sym_tube hs.pos gc hy
  have germs : Ev (∀ᶠ y in 𝓝 z, Spot 2 s.orbit x y) := by
    evt [hy, hx.uc 2 c.two_W, hg.uc 2 c.two_W] with y a b
    refine Spot.ev ?_ (by decide)
    exact ⟨ch.pose_valid _, (hs.solves.sol.reg.slots _ trivial).lower c.two_W, a,
      (gc _ y).lower c.two_W, b⟩
  have comp : G.Sym k s.orbit.G z 1 1 :=
    (g.comp (f := s.orbit.phi) φ.fits_one).lower hw
  have lin : G.Sym k (s.orbit.linG x) z 1 m := by
    have gf := (g.drift.fderiv_one h1).comp (f := s.orbit.phi) (φ.lower hw).fits_one
    have d := gf.eval (δ.lower hw)
    simp only [one_mul] at d
    refine (((hg.comp (f := s.orbit.phi) φ.fits_one).lower hw).add d).congr ?_
    exact germs.mono fun h => h.mono fun _ h => h.linG_eq (by decide)
  have jac := φ.along_jac h1
  have b := ((δ.drift.along_jac h1).bilinear jac bi).eval comp
  have d := (jac.bilinear jac bi).eval lin
  simp only [mul_one] at b
  simp only [one_mul] at d
  refine ((b.add b).add d).congr ?_
  exact germs.mono fun h => h.mono fun _ h => by rw [h.formula le_rfl, two_smul]

namespace Deck
variable (hs : s.Deck D)
include hs

/-- High estimate after upgrade. -/
theorem linPull_clear (hi : Ev (Past I))
    (hx : LinClear G s.v D (s.deckPlay D) I w u x) :
    WSmooth G D I w (Source.m s.v) (s.orbit.linPull x) := /-impl-/
  (Pull.dressed_line hs hx hi).1

/-- For a history, upgrade may change the extension off the slab.
Hence we give a representative with the high estimate. -/
theorem linPull_interior
    (hx : History G D s.orbit I w u x) (hw : Envelope G s.v.κ I w)
    (hf : WSmooth G D I w (order c - 1) (u.force ∘ s.orbit.phi)) :
    ∃ f : ℋ ER.TenF, WSmooth G D I w (Source.m s.v) f ∧
      Ev (∀ y : X 4, y 0 ∈ I → y ∈ D.wedge → s.orbit.linPull x y = f y) := /-impl-/ by
  have hr := hs.restrict_history hx
  refine ⟨_, hs.linPull_clear hr.past (hs.upgrade hw hr hf), ?_⟩
  evt [hr.past, hr.lin] with hi hx
  intro y ht hy
  exact (hs.host.solves.linPull_congr (hs.extend_lin hi hx).reg
    ⟨hy, ht⟩ hx.reg (hi.open_set.uniqueDiffOn _ ht) (hs.extend_same _ _)).symm

end Deck

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station
