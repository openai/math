module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeLedger
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.PriceTide
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeMotifScript
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineDegreeDivision
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveMachineEngineAD

/-!
# Nonlinear spin averaging

Reflecting proof; compare the simultaneous shifts in `ADS`. This file is the contract.

* `Spin.Feature` for gradient-like quantities (also differences, errors)
  with equivariances, including through labeling permutations and deletion
  of vacant sites. We only need inputs on a particular aperture `Fair`.
* `Spin.Readout` similar, for the sensor.
* `SpinLaw`: axiality, slowness in non-axial windows,
  tilt-weighted estimates, and cancellation of torque on **each**
  excursion (sector). The last uses a reciprocity condition.

At a station input, the ordinary packets are slowly varying apart from
fast spins, and apart from regions allowed to vary less slowly because
they are already (phase-corrected) axial. The mechanism simulates
rotations on excursions by small displacements in all parameters on
that excursion simultaneously (think of shifting lattice labels).
Equivariance + slow interpolation for these inputs gives rotation
independence of observables.

We implement this at the full nonlinear level. To handle boundaries
and tapering we introduce vacant windows (packet identically zero)
which allow the reindexing cleanly. We can then interpolate out
these modifications *without any vacancies left in the conclusions*.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Request] [Design] [Block] [Loom] [Loft]

namespace Spin

structure Fair (v : Boat) (lam : Dose) (plate : Tray) : Prop where
  deck : v.Deck plate false 1.1
  ridge : v.Ridge
  cabin : v.Cabin
  occ : lam ∈ occPool
  axial : v.Axial

structure Feature (Y : Boat → Dose → Bank) : Prop where
  arc {V : K → Boat} {lam : K → Dose} {plate} :
    Boat.Move V → Arc lam → (∀ t ∈ delta, Fair (V t) (lam t) plate) →
    Arc (fun t => Y (V t) (lam t))
  joint {V : K → Boat} {lam} :
    Boat.Joint V Set.univ → (∀ t, ∃ plate, Fair (V t) lam plate) →
    Bank.Joint (fun t => Y (V t) lam) Set.univ
  plain {v lam plate} : Fair v lam plate → Bank.Plain (Y v lam)
  phase {v lam plate plate' φ} :
    Fair v lam plate → Fair (v.phase φ) lam plate' →
    Y (v.phase φ) lam = Bank.phase φ (Y v lam)
  rotate {v lam plate} :
    Fair v lam plate → (∀ θ, ∃ plate', Fair (v.rotate θ) lam plate') →
    ∀ θ, Y (v.rotate θ) lam = Bank.rotate θ (Y v lam)
  reindex {v w lam plate plate'} {e : Site ≃ Site} :
    Fair v lam plate → Fair w (lam ∘ e) plate' → Boat.Reindex e v w →
    ∀ i, Y w (lam ∘ e) i = Y v lam (e i)
  ghost {v w lam lam' plate plate'} :
    Fair v lam plate → Fair w lam' plate' → Boat.Flux v w →
    (∀ i, v.x i ≠ 0 → lam' i = lam i) → Y w lam' = Y v lam

/-- Reciprocity in packet variations. -/
def Closed (Y : Boat → Dose → Bank) : Prop :=
  ∀ {v : Boat} {lam plate} {X Z : K → Bank},
    Arc X → Arc Z → X 0 = Z 0 →
    (∀ t ∈ delta, Fair {v with x := X t} lam plate) →
    (∀ t ∈ delta, Fair {v with x := Z t} lam plate) →
    Bank.costPair lam (difZ (fun t => Y {v with x := X t} lam) 0 1) (difZ Z 0 1) =
    Bank.costPair lam (difZ (fun t => Y {v with x := Z t} lam) 0 1) (difZ X 0 1)

def Bound {E : Type} [Prices E] (p : ℝ) (Y : Boat → Dose → E) : Prop :=
  ∀ {v lam plate}, Fair v lam plate → Price p (Y v lam)

structure Readout (Y : Boat → Dose → KS2 → K) : Prop where
  arc {V : K → Boat} {lam : K → Dose} {plate} :
    Boat.Move V → Arc lam → (∀ t ∈ delta, Fair (V t) (lam t) plate) →
    Arc (fun t => Y (V t) (lam t))
  lifts {V : K → Boat} {lam} :
    Boat.Joint V Set.univ → (∀ t, ∃ plate, Fair (V t) lam plate) →
    ∀ n, Lifts (fun t => Y (V t) lam n)
  phase {v lam plate plate' φ} :
    Fair v lam plate → Fair (v.phase φ) lam plate' →
    Y (v.phase φ) lam = Y v lam
  rotate {v lam plate} :
    Fair v lam plate → (∀ θ, ∃ plate', Fair (v.rotate θ) lam plate') →
    ∀ θ n, Y (v.rotate θ) lam (KS2.rotate (KS3.az θ) n) = Y v lam n
  reindex {v w lam plate plate'} {e : Site ≃ Site} :
    Fair v lam plate → Fair w (lam ∘ e) plate' → Boat.Reindex e v w →
    Y w (lam ∘ e) = Y v lam
  ghost {v w lam lam' plate plate'} :
    Fair v lam plate → Fair w lam' plate' → Boat.Flux v w →
    (∀ i, v.x i ≠ 0 → lam' i = lam i) → Y w lam' = Y v lam

end Spin

open Wave.Spin

class SpinLaw [Vapor] [Script] : Prop where
  tipped {r x Y p} : Sh.Coast r x → Feature Y → Bound p Y →
    Tipped (p - 0.001 * Jj) (Y x.day x.lam)
  slow {r x Y p} : Sh.Coast r x → Feature Y → Bound p Y →
    SpinSlow (Y x.day x.lam)
  torque {r x Y p} : Sh.Coast r x → Feature Y → Bound p Y → Closed Y →
    ∀ i, i ≠ 0 →
    (∫ᶻ j, (if Script.lo i ≤ j ∧ (j : K) ≤ Script.hi i then
      budPair (x.lam j) (Y x.day x.lam j)
        (Sheaf.rTurn axisZ (x.X j) + Sheaf.rPhase (Loft.wind j) (x.X j)) else 0) ∂siteZ) = 0
  axial {r x Y p} : Sh.Coast r x → Readout Y → Bound p Y →
    KS2.Axial (Y x.day x.lam)

namespace Spin.Feature
variable [FitTheory] {Y Z : Boat → Dose → Bank}

theorem add (h : Feature Y) (g : Feature Z) : Feature (fun v l => Y v l + Z v l) where
  arc a b c := (h.arc a b c).gadd (g.arc a b c)
  joint a b := Bank.Joint.addJ (h.joint a b) (g.joint a b)
  plain a := Bank.solid_plain.add (h.plain a) (g.plain a)
  phase a b := by rw [h.phase a b, g.phase a b]; simp only [← Bank.act_one, Bank.act_add]
  rotate a b θ := by rw [h.rotate a b, g.rotate a b]; exact (Bank.act_add ..).symm
  reindex a b c i := congrArg₂ (· + ·) (h.reindex a b c i) (g.reindex a b c i)
  ghost a b c d := congrArg₂ (· + ·) (h.ghost a b c d) (g.ghost a b c d)

theorem smul (h : Feature Y) (s : K) : Feature (fun v l => s • Y v l) where
  arc a b c := .gsmul (.const s) (h.arc a b c)
  joint a b := Bank.Joint.smulJ (h.joint a b) (.const s)
  plain a := Bank.solid_plain.smul (h.plain a) s
  phase a b := by rw [h.phase a b]; simp only [← Bank.act_one, Bank.act_smul]
  rotate a b θ := by rw [h.rotate a b]; exact (Bank.act_smul ..).symm
  reindex a b c i := congrArg (s • ·) (h.reindex a b c i)
  ghost a b c d := congrArg (s • ·) (h.ghost a b c d)

theorem sub (h : Feature Y) (g : Feature Z) : Feature (fun v l => Y v l - Z v l) := by
  simpa only [sub_eq_add_neg, neg_one_smul] using h.add (g.smul (-1))

end Spin.Feature

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
