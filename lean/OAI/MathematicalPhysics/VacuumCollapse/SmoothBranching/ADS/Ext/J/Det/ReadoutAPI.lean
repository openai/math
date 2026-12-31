module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Recognition

/-!
# Two steps of recognition

We split the recognition argument:

* Action and phase readout: use chirped Latin campaigns to recover
  the geometric part of a test.
* Tanner power readout: also recover the frequency response measured
  through power corrections.

This file:

* Fixing a view: the test data at a given position.
* Pre-power responses for Tanner probes.
* The action and phase readout interface. As well as the reserve and
  fast-tone conclusions, it includes bounds on pre-power responses
  and campaign conclusions when their Latin sums are tiny.

See ADS (jbelt/jfabric).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc Soft

variable [Request] [Design] [Forecast] [Zoom]

structure View where
  T : MF
  z : K
  p : Portrait

/-- The seen condition from the exhibition, specialized to actual
tests. -/
abbrev Seen (s : Stage) (G : Rest) (i : Beat) (v : Ribbon) (o : View) :=
  let H := test s G i v
  o.p.Seen s i.1.val o.T s.siteF (i = 0 ∧ revR v = v)
    (paint s G H) (Dead s G H) o.z

/-- A view of a unit test at normalized position z. -/
structure Viewed [Temper] (s : Stage) (G : Rest) (i : Beat) (v : Ribbon) (o : View) :
    Prop where
  eligible : Eligible s i v
  sized : Sized s G i v
  lawn : Lawn s i.1.val (test s G i v) o.T
  dark : i = 0 → Lawn s i.1.val (dark (test s G i v)) (dark o.T)
  position : Price 0 o.z
  seen : Seen s G i v o

namespace Viewed

variable [Temper] {s : Stage} {G : Rest} {i : Beat} {v : Ribbon} {o : View}

theorem size (h : Viewed s G i v o) : Size s o.p.A :=
  h.seen.center.choose_spec.size

theorem scale (h : Viewed s G i v o) : Price 0 o.p.χ :=
  h.seen.center.choose_spec.scale

theorem bud (h : Viewed s G i v o) : Bud s (tag s i.1.val).ell o.p.L :=
  h.seen.center.choose_spec.bud

variable [TemperLaw] (hs : s.Valid) (hg : Calm s G) (he : Eligible s i v)
    (hz : Sized s G i v)

include hs hg he hz

theorem every {z : K} (hp : Price 0 z) :
    ∃ o, Viewed s G i v o ∧ o.z = z := by
  obtain ⟨T, ht, hd, ha⟩ := TemperLaw.exhibit hs hg he hz
  obtain ⟨p, hv⟩ := ha.every z hp
  exact ⟨⟨T, z, p⟩, ⟨he, hz, ht, hd, hp, hv⟩, rfl⟩

theorem seat {d : K} (hp : Sits s d) :
    ∃ o, Viewed s G i v o ∧ near s o.z d := by
  obtain ⟨o, ho, e⟩ := every hs hg he hz hp
  exact ⟨o, ho, e.symm ▸ near_seat _ _⟩

theorem bold {z : Node s → K} (hr : Roomy z) :
    ∃ j o, Viewed s G i v o ∧ o.z = z j ∧ ¬o.p.Faint s := by
  obtain ⟨T, ht, hd, ha⟩ := TemperLaw.exhibit hs hg he hz
  obtain ⟨j, p, hv, hf⟩ := ha.bold z hr
  exact ⟨j, ⟨T, _, p⟩, ⟨he, hz, ht, hd, hr.price j, hv⟩, rfl, hf⟩

end Viewed

namespace Tanner

variable (a : Album) (k : a.Net) (u : Input a.toBook)

/-- Pre-power response ratio (for non-fast probes). -/
def pre (p : a.Probe) (v : Ribbon) : KC :=
  u.tP p v / u.jP p - phase a k u p v

variable [Temper] [Stencil] [Chime]

/-- Latin campaign in which pre-power responses have small Latin
sums. -/
def Scrambled (s : Stage) (v : Ribbon) (z : K) : Prop :=
  Campaign s fun N g =>
    ∃ b : Line → Booth a.toBook N,
      Match a s k b ∧
      (∀ l, Offered k s (fun p => (a.tone p).1 = 0) z (b l) ∧ (b l).score s = g l) ∧
      Price (s.ny (s.v 230.16)) (alternating fun l => pre a k u (b l).p v)

structure EarlyReadout (s : Stage) (G : Rest) (a : Album) (k : a.Net)
    (r : Roster a.Probe) (u : Input a.toBook) : Prop where
  lock (h) : a.lockTeam h = .tanner →
    LockSize s G (tScale s (a.lock h).len) (u.j h) (u.t h)
  probe (p) : Price 0 ((tScale s (a.probe p).len)⁻¹ • u.jP p)
  tested (p v) : Eligible s (ear (a.tone p)) v → Sized s G (ear (a.tone p)) v →
    Price (-feeGross s) ((tScale s (a.probe p).len)⁻¹ • u.tP p v)
  fast_upper (p v) : (a.tone p).1 ≠ 0 →
    Eligible s (ear (a.tone p)) v → Sized s G (ear (a.tone p)) v →
    Price (-feeCost s) ((tScale s (a.probe p).len)⁻¹ • signal a k s G u p v)
  fast_lower (l t v) : s.Need l t → t.1 ≠ 0 → Eligible s (ear t) v →
    Sized s G (ear t) v → ∀ i : r.Bin,
    ∃ p, accept r l t i p ∧
      Low (feeCost s) ((tScale s (a.probe p).len)⁻¹ • signal a k s G u p v)
  low (p) : (a.tone p).1 = 0 → Low (s.ny 1) ((tScale s (a.probe p).len)⁻¹ • u.jP p)
  cheap (p v) : (a.tone p).1 = 0 → Eligible s 0 v → Sized s G 0 v →
    Price (s.ny (-2)) (pre a k u p v)
  decode {v o} : Viewed s G 0 v o → Scrambled a k u s v o.z →
    Price (s.ny (s.v 230.14)) o.p.A
  scale {v o N} {b : Booth a.toBook N} :
    Viewed s G 0 v o → Price (s.ny (s.v 230.14)) o.p.A →
    b.Valid k s → near s o.z b.d → (a.tone b.p).1 = 0 →
    Price (s.ny (s.v 230.132))
      (pre a k u b.p v - (1 - ((a.probe b.p).len : KC) / 2) * o.p.χ)

end Tanner

class Readout [Temper] [Stencil] [Chime] : Prop where
  reserve [Zoom] {s : Stage} {G : Rest} {t : ℝ}
      {b : Book} {r : Roster b.Lock} {u : Input b} :
    s.Valid → Calm s G → Bond.TrueScale s t →
    ReserveLayout b s t r → u.Renders s G →
    ReserveRecognition s G b r u
  tanner [Zoom] {s : Stage} {G : Rest}
      {a : Album} {k : a.Net} {r : Roster a.Probe} {u : Input a.toBook} :
    s.Valid → Calm s G → a.Valid s →
    TannerLayout a s k r → u.Renders s G →
    Tanner.EarlyReadout s G a k r u

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det
