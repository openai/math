module

public import OAI.NumberTheory.Langlands.BlochKato.SW.Knobs
public import OAI.NumberTheory.Langlands.BlochKato.SW.Bill

/-!
# Hall realizing a layout

Bind seats to band and axis tags. The pitch coordinate for a band is
always its scaled pitch magnitude, positive; for a clip it is the
coordinate in the side of its move.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open _root_.MeasureTheory Filter
open scoped Classical Topology
open Test

def bit : Side → Bool
| .low => true
| .high => false

/-- Coordinate x from actual pitch y. -/
def coord (s : Scale) (e : Side) (y : ℝ) := e.pitch y / s.X

@[fun_prop] lemma continuous_coord (s e) : Continuous (coord s e) := by
  cases e <;> unfold coord Side.pitch <;> fun_prop

lemma pitch_pitch (e : Side) (y) : e.pitch (e.pitch y) = y := by
  cases e <;> simp [Side.pitch]

lemma pitch_coord (s : Scale) (e : Side) (y) : e.pitch (coord s e y) = y / s.X := by
  cases e <;> simp [coord,Side.pitch,neg_div]

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n : ℕ} {B : Movie K n 1}

def Seat.temp (s : Seat) (k : Gear B) (y : ℝ) : Temp :=
  ⟨s.τ y, s.weight k y⟩

variable {R A : Type} {d : Knobs B} (g : Layout d.input R A)

/-- Routing for band r. -/
def loc (r : R) := coord g.s (g.band r).side

@[fun_prop] lemma continuous_loc (r) : Continuous (loc g r) := continuous_coord ..

/-- Seat tags, including the prime at an axis. -/
abbrev Tag (_g : Layout d.input R A) := R ⊕ A × B.C.split

structure BandSeat (k : Gear B) (r : R) (s : Seat) : Prop where
  patch : s.patch = .rel
  low : s.low = bit (g.band r).side
  span {y} : y ∈ s.arc → loc g r y ∈ (g.band r).span
  valid (m : Bool) {y} :
    y ∈ closure {z | z ∈ s.arc ∧ g.Req r m (loc g r z)} →
    g.Valid r m (loc g r y) (s.temp k y)

structure AxisSeat (k : Gear B) (a : A) (p : B.C.split) (s : Seat) : Prop where
  mem : p ∈ g.primes
  patch : s.patch = .axis (bit (g.axis a).side) p
  temp : s.temp k 0 = (g.axis a).temp p

def shown := g.primes.map (Function.Embedding.subtype _)

@[simp] lemma shown_mem (p : B.C.split) : p.val ∈ shown g ↔ p ∈ g.primes :=
  Finset.mem_map' ..

lemma shown_split : ∀ p ∈ shown g, p ∈ B.C.split := by
  intro p hp
  obtain ⟨q,_,rfl⟩ := Finset.mem_map.mp hp
  exact q.prop

variable {T : Type}

structure Manifest (_H : Hall B T) where
  tag : T → Tag g

variable {g} {H : Hall B T}

structure Manifest.Valid (M : Manifest g H) : Prop where
  movie : B.SW
  input : d.input.Good
  layout : g.Good
  hall : H.Sound
  primes : H.primes = shown g
  t : H.t = g.s.t
  cap : H.cap = d.input.C
  tax : H.tax = d.input.kernel g.s.Δ g.s.φ
  band {r s} : M.tag s = .inl r → BandSeat g H.gear r (H.seat s)
  axis {a p s} : M.tag s = .inr (a,p) → AxisSeat g H.gear a p (H.seat s)
  cover {r y} : loc g r y ∈ (g.band r).span →
    ∃! s, M.tag s = .inl r ∧ y ∈ (H.seat s).arc
  assign (a) {p} : p ∈ g.primes → ∃! s, M.tag s = .inr (a,p)

lemma coord_mul {s : Scale} (p : 0 < s.X) (e y) :
    coord s e y * s.X = e.pitch y := div_mul_cancel₀ _ p.ne'

lemma S_coord {s : Scale} (p : 0 < s.X) (e y) :
    s.S (coord s e y) = Real.exp (e.pitch y) := by
  rw [Scale.S,coord_mul p]

end OAI.NumberTheory.Langlands.BlochKato.SW
