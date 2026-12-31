module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Domain
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Estimate
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.EntropyAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.KP.Model
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.StretchBasic
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.State.SolveSpeed

/-!
# Weighted estimates for a wing

A finite-order interior estimate for either AP gauge, including Lipschitz
estimates for pairs, on finite wedges and on the full wing after continuation.
Zooming by the current radius makes t-weights transparent, and gives both a
nondegenerate connection and a Bianchi system degenerate only in x.

Quantifiers in the ultrapower sections below express **uniform estimates**
over all seeds with the indicated bounds. In particular the aperture cutoff A
is there infinite; this will let us fix it at a sufficiently large standard value
at the end.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching

open AP Set
open SmoothBranching.Ultra
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-- AP model with unit mass, physical spin a. -/
def lk (a : V 3) : Raw := KP.model 1 ((-3:ℝ) • a)

/-- A field in scale-invariant components on a cylinder. -/
def cyl (s : Raw) (p : Pt) : State :=
  (s p.ap).zoom (Real.exp p.t)

def connErr (a : V 3) (s : Raw) (p : Pt) : Conn :=
  (cyl s p).conn - (cyl (lk a) p).conn

def weylErr (a : V 3) (H : Crit) (s : Raw) (p : Pt) : Fin 5 → ℂ :=
  ((cyl s p).psi - (cyl (lk a) p).psi) - Real.exp (-p.t) • H p

def critCost (d : ℝ) (k : ℕ) (H : Bool → Crit) : Estimate :=
  .all (fun p : Pt => p.Work ∧ p.Regular) fun p => .jet d k 1 H p

/-- Estimates at entry. Only full for the profile itself; on the initial
section, the jets are tangential, and we can drop the degenerate component
on the scri of the past wing. For that wing we need estimates also in a left
collar, now on *all* components (even at x→0). -/
def seedCost (w : Wing) (A : ℝ) (a : V 3) (d : ℝ) (k : ℕ)
    (seeds : Bool → Seed) : Estimate :=
  let H := fun i => (seeds i).crit
  let cmp0 := fun i => connErr a ((seeds i).foot w)
  let cmp1 := fun i => weylErr a (H i) ((seeds i).foot w)
  let foot : Estimate := .all (fun p : Pt => w.domain A p ∧ p.Regular ∧ p.x = w.base) fun p =>
    .both (.jet d k (σ p.t ^ (w.h+1)) (fun i y => cmp0 i (p.freeze y)) p)
      (.jet d k (σ p.t ^ (w.κ+1)) (fun i y => Entropy.control w (cmp1 i (p.freeze y))) p)
  let band : Estimate := .all (fun p : Pt => w = .past ∧ w.band A p ∧ p.Regular) fun p =>
    .both (.jet d k (σ p.t ^ w.h)
      (fun i y => connErr a (seeds i).collar (p.zoom y)) p)
      (.jet d k (σ p.t ^ w.κ)
      (fun i y => weylErr a (H i) (seeds i).collar (p.zoom y)) p)
  .both (critCost d k H) (.both foot band)

/-- Output bounds; for future we only keep the worse x-weight for Weyl. -/
def interiorCost (w : Wing) (P : Pt → Prop) (a : V 3) (d : ℝ) (k : ℕ)
    (H : Bool → Crit) (s : Bool → Raw) : Estimate :=
  .all (fun p : Pt => P p ∧ p.Regular ∧ 0 < p.x) fun p =>
    .both (.jet d k (σ p.t ^ w.h) (fun i y => connErr a (s i) (p.zoom y)) p)
      (.jet d k (σ p.t ^ w.κ * p.x ^ w.maxVPower)
        (fun i y => weylErr a (H i) (s i) (p.zoom y)) p)

/-- A strict spacelikeness margin down to small x (gap proportional to x). -/
def Safe (P : Pt → Prop) (s : Raw) : Prop :=
  ∀ p, P p →
    1/2 ≤ (s p.ap).det p.ap.w ∧
    -(3/4) * p.x * Real.exp (-2 * p.t) ≤ (s p.ap).speed p.ap.w 1

/-- A box suitable for seeking a partial solution. -/
structure ValidBox (w : Wing) (A : ℝ) (b : Box) : Prop where
  box : b.Ok w
  lo : b.lo = Real.log (w.start A)

/-- A finite wedge solution. -/
structure Partial (w : Wing) (A : ℝ) (seed : Seed) (b : Box) (s : Raw) : Prop
    extends ValidBox w A b where
  works : Works (b.Within w) s
  band (p) : b.Within w p → w.band A p → s p.ap = seed.collar p.ap
  foot (p) : b.Within w p → p.x = w.base → s p.ap = seed.foot w p.ap
  equiv : IsEquiv s

/-- Ultrapower parameters: aperture, physical spin, pair difference price
and size. -/
structure BaseRegime (a : Hy (V 3)) (d α : Hy ℝ) : Prop where
  pair : Ev (0 < d ∧ d ≤ 1)
  pos : Ev (0 < α)
  small : α ≺ 1
  spin : ‖a‖ ^ 2 ≲ α

structure Regime (A : Hy ℝ) (a : Hy (V 3)) (d α : Hy ℝ) : Prop
    extends BaseRegime a d α where
  large : Near Filter.atTop A

/-- Uniform a priori bound. -/
class WingTheory : Prop where
  estimate : ∀ {w : Wing} {A : Hy ℝ} {a : Hy (V 3)} {d α : Hy ℝ}, Regime A a d α →
    ∀ {k : ℕ} {seeds : Hy (Bool → Seed)},
    Ev (∀ i, Seed.Ok w A (seeds i)) →
    Estimate.O α (seedCost w A a d (k+36) seeds) →
    ∀ {b : Hy Box} {s : Hy (Bool → Raw)},
    Ev (∀ i, Partial w A (seeds i) b (s i)) →
    Ev (∀ i, Safe (b.Within w) (s i)) ∧
    Estimate.O α (interiorCost w (b.Within w) a d k (fun i => (seeds i).crit) s)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial
