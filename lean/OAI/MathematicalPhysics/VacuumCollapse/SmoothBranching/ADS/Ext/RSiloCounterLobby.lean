module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloCounterLeaflet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.BLinkSnap
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.Print

/-!
# Setting up a year's pens

Low level data for a year of ordinary packets.
Based on ADS design (`bchirp`, `breact`).

* The annual geometry in the lobby determines the snapshots for the pens;
  it is accompanied by licensing (e.g., evidence of geometry quality) and
  used to process various programs.
* The wallet indexes the stamps.
* Alongside canonical snapshots we prepare the amplitudes for the staff.
* The key supplies width shelves for verifying separation and price facts.
  Depends on the year and cell, not on the geometry.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Pen Ultra ZoomCalc

variable [Request] [Design]

/-- Geometry for running the packets. -/
structure Lobby (A : Type) where
  stave : Year.Cell → Stave A
  base : (Fin 4 → A) → Matrix (Fin 4) (Fin 4) A
  glass : Year.Cell → Glass A

/-- Rendering geometry for some active cells. -/
structure Lobby.Link [Zoom] (p : Lobby K) (cells : Finset Year.Cell)
    (q : Hy (Lobby ℝ)) : Prop where
  base : Models p.base q.base
  stave : ∀ a ∈ cells, (p.stave a).Renders (q.stave a)
  glass : ∀ a ∈ cells, (p.glass a).Renders (q.glass a)

variable [Forecast]

abbrev Wallet (m : Menu) := Year.Cell × Coin (Print.size m)

set_option exponentiation.threshold 4096 in
def Year.key (y : Year) (a : Year.Cell) : Key where
  w := y.pen a
  pos := y.width_pos _
  mono := y.width_mono _
  gap i j h hi := by
    apply le_trans _ (y.width_gap _ i j h hi)
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ (y.width_pos ..).le
    rw [← Nat.cast_ofNat (R := ℝ) (n := 10), ← Nat.cast_pow, Nat.cast_le]
    exact le_trans (by decide) ((Slot.base_step _).le.trans (c_start (by decide)))

variable {A : Type} [Field A]

/-- Build the mill at some menu (normally the annual menu). -/
def Leaflet.mill [Algebra ℝ A] [Press] (l : Leaflet A) (m : Menu) (a : Year.Cell) :
    Mill (Print.staff m) A :=
  Print.build m (l.knob a)

def Lobby.snap [Algebra ℝ A] [Press] (p : Lobby A) (l : Leaflet A) (m : Menu)
    (a : Year.Cell) : Snap (Print.staff m) A :=
  ⟨l.mill m a, p.stave a, p.base, p.glass a⟩

namespace Year

/-- Fare at the batch. -/
abbrev batchFare (y : Year) (a : Cell) {n : ℕ} (b : Bool × Fin n) : ℝ :=
  y.fare a.rank (muted b) b.1

end Year

namespace Leaflet

variable [LinearOrder A]

/-- Corresponding amplitude (one per batch). -/
abbrev amp (l : Leaflet A) (a : Year.Cell) {n : ℕ} (b : Bool × Fin n) : A :=
  l.amplitude a.rank (muted b) b.1

def beat (l : Leaflet A) (m : Menu) (a : Year.Cell) (k : ℕ) : A :=
  if h : k < (Print.staff m).lanes then l.amp a ((Print.staff m).batch ⟨k, h⟩) else 0

theorem beat_lane (l : Leaflet A) (m : Menu) (a : Year.Cell) (k : (Print.staff m).Lane) :
    l.beat m a k = l.amp a ((Print.staff m).batch k) :=
  dite_eq_left k.isLt

def drumR (l : Leaflet ℝ) (m : Menu) (a : Year.Cell) : Drum ℂ :=
  fun k _ _ _ => l.beat m a k

variable [Zoom]

def drum (l : Leaflet K) (m : Menu) (a : Year.Cell) : Drum KC :=
  fun k _ _ _ => l.beat m a k

variable {l : Leaflet K} {r : Hy (Leaflet ℝ)} {y : Year}

theorem drum_lane (l : Leaflet K) (m : Menu) (a : Year.Cell) (k : (Print.staff m).Lane)
    (e i t) : l.drum m a k e i t = l.amp a ((Print.staff m).batch k) :=
  congrArg _ (beat_lane ..)

theorem Good.drum (h : l.Good y) (m : Menu) (a : Year.Cell) (k : (Print.staff m).Lane)
    (e i t) :
    ExactPrice (y.batchFare a ((Print.staff m).batch k)) (l.drum m a k e i t) := by
  rw [drum_lane]
  exact (h.amplitude ..).ofK

theorem Link.beat (h : l.Link r) (g : l.Good y) (m : Menu) (a : Year.Cell) (k : ℕ) :
    Reads (l.beat m a k) (r.beat m a k) := by
  unfold Leaflet.beat
  split
  · exact h.amplitude g ..
  · exact .zero

theorem Link.drum (h : l.Link r) (g : l.Good y) (m : Menu) (a : Year.Cell) :
    (l.drum m a).Renders (r.drumR m a) :=
  fun k _ _ _ => (h.beat g m a k).ofK

end Leaflet

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
