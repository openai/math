module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Dials
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Probe.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.MarkAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.ReadingAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Probe.Sleeve
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig

/-!
# Rank test

The infinitesimal criterion of Ma3 holds for successful optical marks,
in the precise joint-reading and clearance setting given here. See
Md1, Md4, Md5 and Xg3.
-/

set_option autoImplicit false
@[expose] public section

noncomputable section

open SmoothBranching SmoothBranching.Rig

open SmoothBranching.Cyl SmoothBranching.Hb SmoothBranching.Code Filter Set
open scoped Topology

/-! ## Optical probe clearance

Geometry needed for the joint optical rank test: private apertures
for probing selected arcs while keeping other relevant data fixed.

The triangular test order in Md4–5 is
1. arms (sockets),
2. bridges,
3. logic metric,
4. red,
5. opposite red.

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

/-- Clearance and shield for playing an opposite-red probe. -/
def OppBand (P : ℝ) (e : Bichar.Phase) : Prop :=
  Band α p (PRS.face true g) ν .i (Icc 0 P)
    (Frame.point (gi (PRS.face true g)) e) fun _ => True

def oppShield (P : ℝ) (e : Bichar.Phase) (Z : Set (V 4)) : Prop :=
  ∀ t ∈ Icc 0 P, PRS.into true (Frame.point (gi (PRS.face true g)) e t) ∈ Z

variable (j : Job) (q : Hb.Program) (shield : Set (V 4) → Prop)

/-- Clearances with chosen bridge tubes. -/
structure ClearWith (tube : Node → Set (V 4)) : Prop where
  around : ∀ n ∈ j.c.nodes, ∀ t ∈ Icc 0 j.P, q.bridgePoint (gi g) n t ∈ interior (tube n)

  arm : ∀ x ∈ j.c.sockets, Band α p g ν .i (q.half x) (q.point (gi g) x.cord) fun Z =>
    (∀ y ∈ j.c.sockets, y ≠ x → ∀ t ∈ q.half y, ofI (q.point (gi g) y.cord t) ∈ Z) ∧
    (∀ n ∈ j.c.nodes, ∀ z ∈ tube n, ofI z ∈ Z) ∧
    (∀ a ∈ j.c.emitters, ofI (logicEvent q.knob a) ∈ Z) ∧
    (∀ t ∈ Icc 0 j.P, ofI (Frame.point (gi g) q.source t) ∈ Z) ∧
    shield Z

  bridge : ∀ n ∈ j.c.nodes, Band α p g ν .i (Icc 0 j.P) (q.bridgePoint (gi g) n) fun Z =>
    (∀ m ∈ j.c.nodes, m ≠ n → ∀ z ∈ tube m, ofI z ∈ Z) ∧
    (∀ a ∈ j.c.emitters, ofI (logicEvent q.knob a) ∈ Z) ∧
    (∀ t ∈ Icc 0 j.P, ofI (Frame.point (gi g) q.source t) ∈ Z) ∧
    shield Z

  logic : j.tier = .top → ∀ a ∈ j.c.emitters, ∃ Z,
    Probe.Aperture α p g ν (ofI (logicEvent q.knob a)) {ofI (logicEvent q.knob a)} Z ∧
    (∀ b ∈ j.c.emitters, b ≠ a → ofI (logicEvent q.knob b) ∈ Z) ∧
    (∀ t ∈ Icc 0 j.P, ofI (Frame.point (gi g) q.source t) ∈ Z) ∧
    shield Z

  red : j.tier = .top →
    Band α p g ν .i (Icc 0 j.P) (Frame.point (gi g) q.source) shield

/-- Geometric input of the joint rank test. -/
def Clearance : Prop :=
  ∃ tube, ClearWith α p g ν j q shield tube

end Rank

/-! ## Rank test statement -/
namespace Rank

/-- Hypotheses on the auxiliary readings in the joint rank test.
They should admit a rank test on their own, and be undisturbed if their
shield is respected. -/
structure Extra (α : ℝ) (p n : ℕ) (g : Fabric) {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (obs : Fabric → E) (shield : Set (V 4) → Prop) : Prop where
  cd : ContDiffAt ℝ 2 (fun u => obs u.val) (Cyc.lift p n g)
  test (r : E →L[ℝ] ℝ) : Probe.CanProbe α p n (fun u => r (obs u.val)) g → r = 0
  held {m : Probe.Cell p n} : m.val = g → ∀ {Z} {D : Probe.Dot m}, shield Z →
    D.In (Probe.away Z) → D.on (fun u => obs u.val) = 0

/-- Rank test statements at a good metric. -/
structure Tests (α : ℝ) (p n : ℕ) (g : Fabric) (ν : ℝ) : Prop where
  /-- Joint rank test in some kit. Given a footprint with slicing and
  containing the marked orbits. No bound needed on the circuit size or
  the chosen kit budget `m`. -/
  joint {j : Job} (hP : j.P = shift p) (hn : j.loss + 10 ≤ n)
      {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {obs : Fabric → E} {shield}
      (ho : Extra α p n g obs shield)
      {U} {q} (hq : IsMarked j (gi g) q)
      (hr : protectedRays j.c (gi g) q ⊆ interior U)
      (hu : ∀ y ∈ interior U, Sliced (gi g y))
      (hc : Clearance α p g ν j q shield)
      (m : ℕ) :
    ∃ d : Dials, ∃ x a, d.kit.Works j m ∧
      d.Mounted j U g x a q ∧ Probe.Active α p n (d.eval j obs) g x a

  opposite {j : Job} (hP : j.P = shift p) (hα : 1 < α)
      (hg : Render.Reg α p (PRS.face true g))
      {e} (hm : Frame.Present j.a j.P (gi (PRS.face true g)) e)
      (hc : OppBand α p g ν j.P e) :
    Extra α p n g (Dials.revRates j e) (oppShield g j.P e)

/-- Rank test with thresholds. -/
class API : Prop where
  threshold (n : ℕ) (hn : Render.coreLevel ≤ n) (hn' : 10 ≤ n) :
    ∃ k : ℕ, ∃ ε : ℝ, 0 < ε ∧
      ∀ {α : ℝ} {p : ℕ}, 0 < p → ∀ {g : Fabric}, Render.Reg α p g →
        IsCd k g → ∀ {ν : ℝ}, ν ∈ Ioo 0 ε → Tests α p n g ν

end Rank

/-! ## Using disks in joint optical readings

Wrappers for mark recovery and adjustment of spins.
The latter uses a disk (full rank in joint readings): keep all
readings but link-spin fixed, and adjust individual link spins, thus
getting separation, while keeping a disk.
-/

class DialAPI : Prop where
  recover {d : Dials} {j m U g x a q}
      (hw : d.kit.Works j m) (hm : d.Mounted j U g x a q)
      {ι : Type} {l : Filter ι} {gs : ι → Fabric} {qs : ι → Hb.Program}
      (hg : TendsMetric j j.loss (interior U) l (gi ∘ gs) (gi g))
      (hq : Tendsto qs l (𝓝 q))
      (hi : ∀ᶠ i in l, IsMarked j (gi (gs i)) (qs i))
      (hb : ProgramBundle j l (gi ∘ gs) qs q) :
    ∃ xs bs, Tendsto xs l (𝓝 x) ∧ Tendsto bs l (𝓝 a) ∧
      ∀ᶠ i in l, d.Mounted j U (gs i) (xs i) (bs i) (qs i)

  adjust {d : Dials} {j m U g x a q α p h}
      {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {obs : Fabric → E}
      (hw : d.kit.Works j m) (hm : d.Mounted j U g x a q)
      (hd : Probe.Disc α p h (fun G => d.eval j obs G x) g a)
      (hP : j.P = shift p) (hh : j.loss ≤ h) (ht : j.tier = .top)
      (hi : ∀ y ∈ interior U, Sliced (gi g y)) :
    ∃ gs : ℕ → Fabric, ∃ bs qs,
      TendsCOn h atTop gs g Cyl.X ∧
      Tendsto bs atTop (𝓝 a) ∧ Tendsto qs atTop (𝓝 q) ∧
      ∀ᶠ i in atTop, d.Mounted j U (gs i) x (bs i) (qs i) ∧
        SpinOK j (gi (gs i)) (qs i) ∧ obs (gs i) = obs g ∧
        Probe.Disc α p h (fun G => d.eval j obs G x) (gs i) (bs i)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig
