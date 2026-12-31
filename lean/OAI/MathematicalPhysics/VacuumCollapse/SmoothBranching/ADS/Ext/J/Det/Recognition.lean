module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.DetLayout
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Temper
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysValid

/-!
# Trace recognition

ADS jfabric ("The trace measurements"), jbelt.

* The input coefficients: per oriented interaction, normalized
  to unit powers, and with the slope counterterms for test responses.
* The measurements for Tanner probes. These include the phase
  and power corrections.
* The recognition claims (interface): on a unit test we have
  power control and a lower bound for the measurements. Including
  the analogous claim when measuring at the reserve locks.

These are pointwise claims, to be used at possibly different catalogs
and pilots.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc Soft

variable [Zoom]

/-- The beat of a test: for tone `t` use the opposite fast component.
Thus we must remove the slow component for calibration. -/
def ear (t : Beat) : Beat := (-t.1, 0)

theorem ear_zero_iff (t : Beat) : ear t = 0 ↔ t.1 = 0 := by
  change (-t.1, 0) = ((0, 0) : Beat) ↔ _
  simp

theorem ear_zero : ear 0 = 0 := (ear_zero_iff 0).mpr rfl

def dimmer (v : Ribbon) : Ribbon :=
  (1/2 : KC) • (v - revR v)

/-! ## Input -/

/-- Input data for detection:

* Notes for determining bond coefficients;
* Responses j and tested responses t at locks and probes.

All per orientation, amplitudes one. -/
structure Input (b : Book) where
  n : b.Wave → Note
  j : b.Lock → KC
  jP : b.Probe → KC
  t : b.Lock → Ribbon → KC
  tP : b.Probe → Ribbon → KC

variable [Request] [Design] [Forecast]

namespace Input

variable {b : Book} (u : Input b)

/-- Calibration by an action computation, with test beat i.

This allows the actual notes to vary from interaction to
interaction. The notes for a given cast just need to be in the
regime of validity and yield a calibrated frequency. -/
def Calibrated (s : Stage) (G : Rest) (i : Beat) (w : Word b.Wave)
    (j : KC) (t : Ribbon → KC) : Prop :=
  ∀ {N} (σ : Cast b N), σ.Represents w →
    ∃ (f : Quire N → Note) (g : Duel (Quire N)),
      let B := Battle.full (s.keys G) f
      (∀ l, Fresh s (f l)) ∧
      (∀ l, s.frame.reed (f l) = b.sreed s (σ l)) ∧
      B.Ready s ∧
      (∃ y, B.Near y) ∧
      Neutral (B.topLabel + tag s i.1.val) ∧
      (B.Still ↔ i = 0) ∧
      HardCombat s B g ∧
      j = B.signal g ∧
      ∀ v, Eligible s i v → t v = B.test g (test s G i v)

/-- Input conditions. -/
structure Renders (s : Stage) (G : Rest) : Prop where
  fresh (i) : Fresh s (u.n i)
  reed (i) : s.frame.reed (u.n i) = b.reed s i
  lock (h) : Calibrated s G 0 (b.lock h) (u.j h) (u.t h)
  probe (p) : Calibrated s G (ear (b.tone p)) (b.probe p) (u.jP p) (u.tP p)
  lifts_j : Lifts u.j
  lifts_t (v) : Eligible s 0 v → Lifts (fun h => u.t h v)

end Input

/-! ## Measurements -/

namespace Tanner

section

variable (a : Album) (k : a.Net)

/-- The correction from compensating in phase. -/
def phase (u : Input a.toBook) (p : a.Probe) (v : Ribbon) : KC :=
  ∫ᶻ h, k.link p h • (u.t h (dimmer v) / u.j h) ∂tabZ a.Lock

/-!
In the next formulas, on wave i:

* m is the swap coefficient;
* κ the relative variation from a test;
* P the frequency response.
-/
variable (m : a.Wave → K) (κ P : a.Wave → KC)

/-- Cost, at one leg of the probe, for the DC correction. -/
def perLeg (i : a.Wave) : KC :=
  κ i + (m i * a.power i)⁻¹ • P (a.bond i)

/-- Cost of changing a power. -/
def perPower (i : a.Wave) : KC :=
  P i + (m i * a.power (a.bond i)) • κ i

/-- The DC power correction. -/
def dc (p : a.Probe) : KC :=
  (∑ i ∈ (a.probe p).support, perLeg a m κ P i) / 2

/-- The slow power correction (non-DC). -/
def slow (p : a.Probe) : KC :=
  ((a.probe p).dot (fun i => (a.power i)⁻¹) / (2 * k.cross m p)) •
    (k.dummy p).dot (perPower a m κ P)

end

variable (a : Album) (k : a.Net) (s : Stage) (G : Rest)
  (u : Input a.toBook)

/-- Power correction for a non-fast probe. -/
def power (p : a.Probe) (v : Ribbon) : KC :=
  let H := test s G 0 v
  let m := a.swap s G u.n
  let κ := a.kappa s G u.n H
  let P := (s.keys G).P H ∘ a.reed s
  if a.tone p = 0 then dc a m κ P p else slow a k m κ P p

/-- Tanner measurement. -/
def signal (p : a.Probe) (v : Ribbon) : KC :=
  if (a.tone p).1 = 0 then
    u.tP p v - u.jP p * (phase a k u p v + power a k s G u p v)
  else u.tP p v

end Tanner

/-! ## Scales and bounds -/

def tScale (s : Stage) (n : ℕ) : K :=
  s.n / s.scale ^ n

def rScale (s : Stage) : K :=
  tScale s 5 * (mon (-prefixGap s)) ^ (s.L - 1)

abbrev feeCost (s : Stage) := s.ny (s.v 230.19)
abbrev feeGross (s : Stage) := s.ny (s.v 230.46)

theorem tScale_pos {s : Stage} (hs : s.Valid) (n : ℕ) : 0 < tScale s n := by
  have h : 0 < s.scale := K.sqrt_pos.mpr (mul_pos (n_pos s) hs.frame.drift.τ_pos)
  exact div_pos (n_pos s) (pow_pos h n)

theorem rScale_pos {s : Stage} (hs : s.Valid) : 0 < rScale s :=
  mul_pos (tScale_pos hs 5) (pow_pos (mon_pos _) _)

variable [Temper]

/-- Size of lock coefficients. -/
structure LockSize (s : Stage) (G : Rest) (C : K) (j : KC) (t : Ribbon → KC) : Prop where
  price : Price (-feeCost s) (C⁻¹ • j)
  low : Low (feeCost s) (C⁻¹ • j)
  tested (v) : Eligible s 0 v → Sized s G 0 v →
    Price (-feeGross s) (C⁻¹ • t v)
  dim (v) : Eligible s 0 v → Sized s G 0 v →
    Price (-feeGross s) (C⁻¹ • t (dimmer v))

/-- Tests for reserve measurements. -/
structure ReserveTest (s : Stage) (G : Rest) (v : Ribbon) : Prop where
  eligible : Eligible s 0 v
  sized : Sized s G 0 v
  rev : revR v = v
  dead : Dead s G (test s G 0 v)

/-- Recognition by reserve measurements. -/
structure ReserveRecognition (s : Stage) (G : Rest)
    (b : Book) (r : Roster b.Lock) (u : Input b) : Prop where
  lock (h) : b.lockTeam h = .reserve →
    LockSize s G (rScale s) (u.j h) (u.t h)
  upper (h v) : b.lockTeam h = .reserve → ReserveTest s G v →
    Price (-feeCost s) ((rScale s)⁻¹ • u.t h v)
  lower (v) : ReserveTest s G v → ∀ i : r.Bin,
    ∃ h, b.lockTeam h = .reserve ∧ r.assign h = i ∧
      Low (feeCost s) ((rScale s)⁻¹ • u.t h v)

/-- Recognition by Tanner measurements. -/
structure TannerRecognition (s : Stage) (G : Rest)
    (a : Album) (k : a.Net) (r : Roster a.Probe) (u : Input a.toBook) : Prop where
  lock (h) : a.lockTeam h = .tanner →
    LockSize s G (tScale s (a.lock h).len) (u.j h) (u.t h)
  probe (p) : Price (-feeCost s) ((tScale s (a.probe p).len)⁻¹ • u.jP p)
  tested (p v) : Eligible s (ear (a.tone p)) v → Sized s G (ear (a.tone p)) v →
    Price (-feeGross s) ((tScale s (a.probe p).len)⁻¹ • u.tP p v)
  upper (p v) : Eligible s (ear (a.tone p)) v → Sized s G (ear (a.tone p)) v →
    Price (-feeCost s) ((tScale s (a.probe p).len)⁻¹ • Tanner.signal a k s G u p v)
  lower (l t v) : s.Need l t → Eligible s (ear t) v → Sized s G (ear t) v → ∀ i : r.Bin,
    ∃ p, a.layer p = l ∧ a.tone p = t ∧ r.assign p = i ∧
      Low (feeCost s) ((tScale s (a.probe p).len)⁻¹ • Tanner.signal a k s G u p v)

class Recognizer [Stencil] [Chime] : Prop where
  reserve [Zoom] {s : Stage} {G : Rest} {t : ℝ}
      {b : Book} {r : Roster b.Lock} {u : Input b} :
    s.Valid → Calm s G → Bond.TrueScale s t →
    ReserveLayout b s t r → u.Renders s G →
    ReserveRecognition s G b r u
  tanner [Zoom] {s : Stage} {G : Rest} {t : ℝ}
      {a : Album} {k : a.Net} {r : Roster a.Probe} {u : Input a.toBook} :
    s.Valid → Calm s G → Bond.TrueScale s t →
    a.Valid s → a.Pairs s t →
    TannerLayout a s k r → u.Renders s G →
    TannerRecognition s G a k r u

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det
