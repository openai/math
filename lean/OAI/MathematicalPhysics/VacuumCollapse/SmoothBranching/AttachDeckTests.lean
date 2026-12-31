module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Signal.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Middle.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MergerRun
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Panel.Coords
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPush

/-!
# Communication tests through the creased corridor

Here are **finite** tests at the station that can be verified with
the second slab, and suffice even when we have to restart at the
actual, perturbed fold data. They involve strict margins and strict
chronological conditions, considered on the exact trimmed region
(e.g., we test signals to the exact artificial side, not beyond).
The stop is to meet this side exactly.

`Probe` is the actual set of tests. "Finite" refers to using only
bounded chamber times once the seam, delay, etc. are fixed. The room
and reference match conditions on `Shaft` use all chamber times,
but these are not tested on restarted data by `Probe`.

The tests consist of:

* High exit test, so paths from early E seams continue above rounding.
* Low-label exclusion and side illumination, used to trap the last
  scri cut.
* Exposure or signaling for points on the middle deck except possibly
  in a narrow shaft (a cylinder through the chamber portion). Useful
  also for testing whether a trapped set is still in the middle deck.
* Signaling from the front and the low inner region, used for observation
  from the initial surface. We test against gate points that are themselves
  causally reachable from an early E seam. We don't have to test
  a precise extremal gate label.

Compare Ii, Ij.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section

section
namespace Middle

open Set

/-- The trimmed product in the crease case. -/
def Base.hold (B : Base) : Set (V 4) :=
  {p | p 0 ∈ Icc 0 1 ∧ B.A (sp p) ≤ B.last}

/-- Path properties also used in the reference verification. -/
structure Base.SafePaths (B : Base) (gm : Met) : Prop where
  push : (Lor.ofSlice gm).PushUp B.hold
  future (p) : IsCompact {q | (Lor.ofSlice gm).Causal B.hold p q}
  past (q) : IsCompact {p | (Lor.ofSlice gm).Causal B.hold p q}

class SafePathsAPI : Prop where
  ref {B : Base} {k : ℕ} {μ : ℝ} :
    10 ≤ k → B.Ok 1 k → B.StaticTail μ → B.SafePaths B.gm

end Middle
end

namespace Attach

open World World.Panel Middle Set Filter

/-- From seam `s` caustics immaterial: test on the gate for all
points reachable by causal curves. `z` is a gate mark (middle
coordinates). -/
def Reached (ge gm : Met) (B : Middle.Base) (s : ℝ) (z : V 3) : Prop :=
  ∃ p : V 4, ∃ x : V 3, p 0 = s ∧
    (Lor.ofSlice ge).Causal eCoords p (tx 0 x) ∧
    (Lor.ofSlice gm).Causal B.hold (tx 0 (invert x)) (tx 1 z)

/-- An early-cylinder region extending through a middle chart.
`e` is on the unphysical scale as on the station, so that we restore
the vacuum scale by the factor exp(2t). We only require this match at
the reference; for a restarted fold the coordinates `mid` will be
unchanged, sufficient for open tests.

`T` is a cut-off chosen before the seam. -/
structure Shaft where
  T : ℝ
  D : ℝ
  e : Met
  mid : OpenPartialHomeomorph (V 4) (V 4)

namespace Shaft
variable (w : Shaft)
open scoped Topology

def slab := Geometry.tube 0.135 0.184 (Icc 0 w.T)

/-- Inner portion where we potentially still need to use the
room test for a source. -/
def shafted : Set (V 4) :=
  w.mid '' {x | x 0 ∈ Ico 0 (w.T - 3 * w.D) ∧ rad (sp x) ∈ Ioo 0.135 0.183}

structure Valid (ge : Met) (B : Middle.Base) : Prop where
  delay : 0 < w.D
  head : 3 * w.D < w.T

  tube : Geometry.Setup w.e 0.135 0.184
  room : Signal.Room w.e w.D

  base {p} : p ∈ Geometry.tube 0.135 0.184 (Iic 0) →
    w.e =ᶠ[𝓝 p] ge
  chart {p} : p ∈ w.slab → p ∈ w.mid.source ∧
    w.mid p 0 ∈ Ico 0 1 ∧ B.A (sp (w.mid p)) < B.last
  cd {p} : p ∈ w.slab → ContDiffAt ℝ 4 w.mid p
  det {p} : p ∈ w.slab → (jacmat w.mid p).det ≠ 0
  physical {p} : p ∈ w.slab → ∀ᶠ q in 𝓝 p,
    (Cone.ofSlice (B.gm (w.mid q))).pull (jacmat w.mid q) =
      Cone.ofSlice (Real.exp (2 * q 0) • w.e q)
  floor {p} : p ∈ w.slab → ∀ᶠ q in 𝓝 p,
    (0 ≤ w.mid q 0 ↔ 0 ≤ q 0) ∧ (w.mid q 0 = 0 ↔ q 0 = 0)
  pier {x} : rad x ∈ Icc 0.135 0.184 → ∀ᶠ y in 𝓝 x,
    w.mid (tx 0 y) = tx 0 (invert y)

end Shaft

/-- Exposure through both layers, with second segment allowed to collapse. -/
def LitUp (ge gm : Met) (B : Middle.Base) (s : ℝ) (y : V 3) (q : V 4) : Prop :=
  ∃ x, (Lor.ofSlice ge).Chron eCoords (tx s y) (tx 0 x) ∧
    (tx 0 (invert x) = q ∨ (Lor.ofSlice gm).Chron B.hold (tx 0 (invert x)) q)

/-- Finite tests. Seam time `s`, low label `m`, delay `D`, pin mark `y`.
E signals are tested on the side t ≤ 0 only. -/
structure Probe (ge gm : Met) (B : Middle.Base) (w : Shaft) (s m D : ℝ) (y : V 3) : Prop where
  low : m < B.last

  early {p : V 4} {x} : p 0 = s → (Lor.ofSlice ge).Causal eCoords p (tx 0 x) →
    0.135 < rad x

  exclude {z} : Reached ge gm B s z → m < L (B.Z z)

  side {q} : q ∈ B.hold → B.A (sp q) = B.last → LitUp ge gm B s y q

  front {z} : B.A z ≤ B.last → -1 ≤ radClock z →
    (∃ u, L (B.Z u) < m ∧ (Lor.ofSlice gm).Chron B.hold (tx 0 z) (tx 1 u)) ∨
      ∀ u, Reached ge gm B s u → (Lor.ofSlice gm).Chron B.hold (tx 0 z) (tx 1 u)

  inner {p} : p ∈ eCoords → -D ≤ p 0 → rad (sp p) ≤ 0.135 →
    (∃ x, radClock x < 1 ∧ (p = tx 0 x ∨ (Lor.ofSlice ge).Chron eCoords p (tx 0 x))) ∨
      ∀ u, Reached ge gm B s u →
        ∃ x, 1 / 20 < radClock x ∧ (p = tx 0 x ∨ (Lor.ofSlice ge).Chron eCoords p (tx 0 x)) ∧
          (Lor.ofSlice gm).Chron B.hold (tx 0 (invert x)) (tx 1 u)

  high {p} : p ∈ eCoords → -D ≤ p 0 → 0.183 ≤ rad (sp p) →
    (Lor.ofSlice ge).Chron eCoords (tx s y) p

  center {q} : q ∈ B.hold → q 0 < 1 →
    LitUp ge gm B s y q ∨ q ∈ w.shafted ∨
      (∃ u, B.A u < B.last ∧ (Lor.ofSlice gm).Chron B.hold q (tx 1 u)) ∨
        ∀ u, Reached ge gm B s u → (Lor.ofSlice gm).Chron B.hold q (tx 1 u)

/-- The reference tests can be met (arbitrarily early seams). -/
def Safe (ge : Met) (P : ℝ) (y : V 3) (B : Middle.Base) : Prop :=
  ∃ w : Shaft, w.Valid ge B ∧
    ∀ D > 0, ∀ᶠ k : ℕ in atTop, ∃ m, Probe ge B.gm B w (-k * P) m D y

/-- Calibrated station interface in the creased case. -/
class DeckTests [BaseStation] [ECore] [Deck] : Prop where
  safe : Safe BaseStation.e BaseStation.P (ECore.src 0) Deck.ref

lemma Probe.transport {ge ge' gm : Met} {B : Middle.Base} {w s m D y}
    (h : Probe ge gm B w s m D y)
    (ca : (Lor.ofSlice ge).Causal eCoords = (Lor.ofSlice ge').Causal eCoords)
    (ch : (Lor.ofSlice ge).Chron eCoords = (Lor.ofSlice ge').Chron eCoords) (q) :
    Probe ge' gm {B with hi := q} w s m D y := by
  have re : Reached ge' gm {B with hi := q} s = Reached ge gm B s := by
    unfold Reached; rw [ca]; rfl
  constructor
  · exact h.low
  · rw [← ca]; exact h.early
  · rw [re]; exact h.exclude
  · unfold LitUp; rw [← ch]; exact h.side
  · rw [re]; exact h.front
  · rw [re, ← ch]; exact h.inner
  · rw [← ch]; exact h.high
  · unfold LitUp; rw [re, ← ch]; exact h.center

open scoped Topology in
lemma Shaft.Valid.transport {w : Shaft} {ge ge' : Met} {B : Middle.Base}
    (v : w.Valid ge B) (eq : ∀ x ∈ eCoords, ge =ᶠ[𝓝 x] ge') (q) :
    w.Valid ge' {B with hi := q} := by
  refine {v with base := fun {x} hx => (v.base hx).trans (eq x ?_) }
  exact ⟨hx.1, le_trans (by norm_num [rim]) hx.2.1, hx.2.2.trans (by norm_num [stop])⟩

end Attach

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
