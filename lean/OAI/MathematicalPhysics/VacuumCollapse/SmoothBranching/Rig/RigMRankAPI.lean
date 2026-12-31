module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Dials
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Probe.Aperture
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.MarkAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Probe.Sleeve

/-!
# Rank test

The infinitesimal criterion of Ma3 holds for successful optical marks,
in the precise joint-reading and clearance setting given here. See
Md1, Md4, Md5 and Xg3.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig

set_option autoImplicit false
@[expose] public section

noncomputable section

open Cyl Hb Code Filter Set
open scoped Topology

/-! ## Optical probe clearance

Geometry needed for the joint optical rank test: private apertures
for probing selected arcs while keeping other relevant data fixed.

The triangular test order in Md4–5 is
1. arms (sockets),
2. bridges,
3. logic metric,
4. red,
5. pin.

Everything in earlier groups can be disturbed without constraint. In
particular, to test the metric at a logic gate we don't ask for privacy
from bridges.

Arcs can be arbitrarily short, at times anywhere in an open subinterval
(this allows moving off caustics). Apertures are for actual rays. Tubes
used here can be chosen before making any mark kit.
-/

namespace Rank

/-- Available apertures along an orbit `x` in chamber `c`, on the time
interval `I`. A probe can use a short arc and avoid both the rest of
the orbit and further protected sets. -/
def Band (α : ℝ) (p : ℕ) (g : Fabric) (ν : ℝ)
    (c : Ch) (I : Set ℝ) (x : ℝ → V 4) (protect : Set (V 4) → Prop) : Prop :=
  ∃ r s : ℝ, r < s ∧ Ioo r s ⊆ I ∧
    ∀ a t b : ℝ, t ∈ uIoo a b → uIcc a b ⊆ Ioo r s →
      ∃ Z, Probe.Aperture α p g ν (place c (x t)) ((place c ∘ x) '' uIcc a b) Z ∧
        (∀ u ∈ I, u ∉ uIoo a b → place c (x u) ∈ Z) ∧ protect Z

variable (α : ℝ) (p : ℕ) (g : Fabric) (ν : ℝ)

/-- Pin test, also without any Hb marks. -/
def PinClear (P : ℝ) (e : Bichar.Phase) : Prop :=
  Band α p g ν .e (Icc 0 P) (Frame.point (ge g) e) fun _ => True

variable (j : Job) (q : Hb.Program) (e : Bichar.Phase)

/-- Clearances with chosen bridge tubes. -/
structure ClearWith (tube : Node → Set (V 4)) : Prop where
  around : ∀ n ∈ j.c.nodes, ∀ t ∈ Icc 0 j.P, q.bridgePoint (gi g) n t ∈ interior (tube n)

  arm : ∀ x ∈ j.c.sockets, Band α p g ν .i (q.half x) (q.point (gi g) x.cord) fun Z =>
    (∀ y ∈ j.c.sockets, y ≠ x → ∀ t ∈ q.half y, ofI (q.point (gi g) y.cord t) ∈ Z) ∧
    (∀ n ∈ j.c.nodes, ∀ z ∈ tube n, ofI z ∈ Z) ∧
    (∀ a ∈ j.c.emitters, ofI (logicEvent q.knob a) ∈ Z) ∧
    (∀ t ∈ Icc 0 j.P, ofI (Frame.point (gi g) q.source t) ∈ Z) ∧
    (j.pinned = true → ∀ t ∈ Icc 0 j.P, ofE (Frame.point (ge g) e t) ∈ Z)

  bridge : ∀ n ∈ j.c.nodes, Band α p g ν .i (Icc 0 j.P) (q.bridgePoint (gi g) n) fun Z =>
    (∀ m ∈ j.c.nodes, m ≠ n → ∀ z ∈ tube m, ofI z ∈ Z) ∧
    (∀ a ∈ j.c.emitters, ofI (logicEvent q.knob a) ∈ Z) ∧
    (∀ t ∈ Icc 0 j.P, ofI (Frame.point (gi g) q.source t) ∈ Z) ∧
    (j.pinned = true → ∀ t ∈ Icc 0 j.P, ofE (Frame.point (ge g) e t) ∈ Z)

  logic : j.tier = .top → ∀ a ∈ j.c.emitters, ∃ Z,
    Probe.Aperture α p g ν (ofI (logicEvent q.knob a)) {ofI (logicEvent q.knob a)} Z ∧
    (∀ b ∈ j.c.emitters, b ≠ a → ofI (logicEvent q.knob b) ∈ Z) ∧
    (∀ t ∈ Icc 0 j.P, ofI (Frame.point (gi g) q.source t) ∈ Z) ∧
    (j.pinned = true → ∀ t ∈ Icc 0 j.P, ofE (Frame.point (ge g) e t) ∈ Z)

  red : j.tier = .top →
    Band α p g ν .i (Icc 0 j.P) (Frame.point (gi g) q.source) fun Z =>
      j.pinned = true → ∀ t ∈ Icc 0 j.P, ofE (Frame.point (ge g) e t) ∈ Z

  pin : j.pinned = true → PinClear α p g ν j.P e

/-- Geometric input of the joint rank test. -/
def Clearance : Prop :=
  ∃ tube, ClearWith α p g ν j q e tube

end Rank

/-! ## Rank test statement -/
namespace Rank

/-- The pin alone (with dummy auxiliary variables). -/
def pinning (D : Pin.Device) (P : ℝ) (g : Fabric) (_ _ : ℝ) : ℝ :=
  D.read (ge g) P

/-- Rank test statements at a good metric. -/
structure Tests (α : ℝ) (p n : ℕ) (g : Fabric) (ν : ℝ) : Prop where
  pin {D : Pin.Device} {W} {e}
      (hm : D.Centered (ge g) (shift p) W e)
      (hw : ∀ y ∈ interior W, Sliced (ge g y))
      (hc : PinClear α p g ν (shift p) e) :
    Probe.Active α p n (pinning D (shift p)) g 0 0

  /-- Joint rank test in some kit. Given a footprint with slicing and
  containing the marked orbits. No bound needed on the circuit size or
  the chosen kit budget `m`. -/
  joint {j : Job} (hP : j.P = shift p) (hn : j.loss + 10 ≤ n)
      {D : Pin.Device} {W} {e}
      (hm : j.pinned = true → D.Centered (ge g) j.P W e)
      (hw : ∀ y ∈ interior W, Sliced (ge g y))
      {U} {q} (hq : IsMarked j (gi g) q)
      (hr : protectedRays j.c (gi g) q ⊆ interior U)
      (hu : ∀ y ∈ interior U, Sliced (gi g y))
      (hc : Clearance α p g ν j q e)
      (m : ℕ) :
    ∃ d : Dials, ∃ x a, d.pin = D ∧ d.kit.Works j m ∧
      d.Mounted j U W g x a q e ∧ Probe.Active α p n (d.eval j) g x a

/-- Rank test with thresholds. -/
class API : Prop where
  threshold (n : ℕ) (hn : Render.coreLevel ≤ n) (hn' : 10 ≤ n) :
    ∃ k : ℕ, ∃ ε : ℝ, 0 < ε ∧
      ∀ {α : ℝ} {p : ℕ}, 0 < p → ∀ {g : Fabric}, Render.Reg α p g → Echo p g →
        IsCd k g → ∀ {ν : ℝ}, ν ∈ Ioo 0 ε → Tests α p n g ν

end Rank

/-! ## Using disks in joint optical readings

Wrappers for mark recovery and adjustment of spins.
The latter uses a disk (full rank in joint readings): keep all
readings but link-spin fixed, and adjust individual link spins, thus
getting separation, while keeping a disk.
-/

class DialAPI : Prop where
  recover {d : Dials} {j m U W g x a q e}
      (hw : d.kit.Works j m) (hm : d.Mounted j U W g x a q e)
      {ι : Type} {l : Filter ι} {gs : ι → Fabric} {qs : ι → Hb.Program} {es : ι → Bichar.Phase}
      (hg : TendsMetric j j.loss (interior U) l (gi ∘ gs) (gi g))
      (hq : Tendsto qs l (𝓝 q))
      (hi : ∀ᶠ i in l, IsMarked j (gi (gs i)) (qs i))
      (hb : ProgramBundle j l (gi ∘ gs) qs q)
      (he : ∀ᶠ i in l, j.pinned = true → d.pin.Centered (ge (gs i)) j.P W (es i)) :
    ∃ xs bs, Tendsto xs l (𝓝 x) ∧ Tendsto bs l (𝓝 a) ∧
      ∀ᶠ i in l, d.Mounted j U W (gs i) (xs i) (bs i) (qs i) (es i)

  adjust {d : Dials} {j m U W g x a q e α p h}
      (hw : d.kit.Works j m) (hm : d.Mounted j U W g x a q e)
      (hd : Probe.Disc α p h (fun G => d.eval j G x) g a)
      (hP : j.P = shift p) (hh : j.loss ≤ h) (ht : j.tier = .top)
      (hi : ∀ y ∈ interior U, Sliced (gi g y))
      (he : ∀ y ∈ interior W, Sliced (ge g y)) :
    ∃ gs : ℕ → Fabric, ∃ bs qs es,
      TendsCOn h atTop gs g Cyl.X ∧
      Tendsto bs atTop (𝓝 a) ∧ Tendsto qs atTop (𝓝 q) ∧
      (j.pinned = true → Tendsto es atTop (𝓝 e)) ∧
      ∀ᶠ i in atTop, d.Mounted j U W (gs i) x (bs i) (qs i) (es i) ∧
        SpinOK j (gi (gs i)) (qs i) ∧ Probe.Disc α p h (fun G => d.eval j G x) (gs i) (bs i)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig
