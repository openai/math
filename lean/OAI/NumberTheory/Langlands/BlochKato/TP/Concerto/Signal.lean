module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Concerto.Range
public import OAI.NumberTheory.Langlands.BlochKato.TP.Concerto.Track
public import OAI.NumberTheory.Langlands.BlochKato.TP.Amp.RowMap

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Set Filter Scale Amp
open scoped NNReal ENNReal Topology

namespace Concerto

variable {E : Point} (C : Concerto E Amp.w)
variable (T : Zoom E) (I : ℕ → Type)

abbrev Pulse (x : ℕ) (k : ℕ → ℕ) :=
  Chorus T I fun n => C.X x (k n)

abbrev Song (x : ℕ) :=
  Chorus T I fun _ => C.Stream x

abbrev Signal :=
  Chorus T I fun _ => C.Score

variable {T I} {x y : ℕ} {j k : ℕ → ℕ}

def readSong (x : ℕ) (k : ℕ → ℕ) :
    C.Song T I x →ₗ[T.target.R] C.Pulse T I x k :=
  row T I fun n => LinearMap.proj (k n)

def solo (x : ℕ) :
    C.Signal T I →ₗ[T.target.R] C.Song T I x :=
  row T I fun _ => LinearMap.proj x

/-- Prefix of a signal. -/
def pre (x : ℕ) (k : ℕ → ℕ) :
    C.Signal T I →ₗ[T.target.R] C.Pulse T I x k :=
  (C.readSong x k).comp (C.solo x)

def stepDown (x : ℕ) (j k : ℕ → ℕ) :
    C.Pulse T I x k →ₗ[T.target.R] C.Pulse T I x j :=
  row T I fun n =>
    if h : j n ≤ k n then C.lower x h else 0

/-- Gear at one level, on all rows. -/
def AtGear (e : ℕ → C.Edge x y) (k : ℕ → ℕ)
    (u : C.Pulse T I x k) (v : C.Pulse T I y (C.later e k)) : Prop :=
  ∀ᶠ s in T.env, ∀ i : I (T.idx s),
    (T.rep u s i, T.rep v s i) ∈ C.gear (e (T.idx s)) (k (T.idx s))

section
variable (T I)
/-! Tracks at each granularity. -/
abbrev PulseTrack (x : ℕ) (k : ℕ → ℕ) :=
  Track T I fun n => C.X x (k n)
abbrev SongTrack (x : ℕ) :=
  Track T I fun _ => C.Stream x
abbrev SignalTrack :=
  Track T I fun _ => C.Score
end

namespace Track
variable {C}

def read (u : C.SongTrack T I x) (k : ℕ → ℕ) : C.PulseTrack T I x k :=
  u.map fun n => LinearMap.proj (k n)

def solo (z : C.SignalTrack T I) (x : ℕ) : C.SongTrack T I x :=
  z.map fun _ => LinearMap.proj x

def pre (z : C.SignalTrack T I) (x : ℕ) (k : ℕ → ℕ) : C.PulseTrack T I x k :=
  (z.solo x).read k

def down (v : C.PulseTrack T I x k) (j : ℕ → ℕ) : C.PulseTrack T I x j :=
  v.map fun n => if h : j n ≤ k n then C.lower x h else 0

theorem val_read (u : C.SongTrack T I x) (k) :
    (u.read k).val = C.readSong x k u.val := rfl

theorem val_solo (z : C.SignalTrack T I) (x) :
    (z.solo x).val = C.solo x z.val := rfl

theorem val_pre (z : C.SignalTrack T I) (x k) :
    (z.pre x k).val = C.pre x k z.val := rfl

theorem val_down (v : C.PulseTrack T I x k) (j) :
    (v.down j).val = C.stepDown x j k v.val := rfl

theorem down_at (v : C.PulseTrack T I x k) {s : Slot T I} (le : j s.n ≤ k s.n) :
    (v.down j) s = C.lower x le (v s) := by
  change (if h : j s.n ≤ k s.n then C.lower x h else 0) (v s) = _
  rw [dite_eq_left le]

theorem step_read (u : C.SongTrack T I x) (le : j ≤ᶠ[uf.f] k)
    (compat : ∀ᶠ s in roll T I, C.Compatible (u s)) :
    C.stepDown x j k (u.read k).val = (u.read j).val := by
  refine ((u.read k).down j).eq_of (u.read j) ?_
  filter_upwards [atSlots T I le,compat] with s h q
  exact ((u.read k).down_at h).trans (q h)

theorem atGear {e : ℕ → C.Edge x y} (u : C.PulseTrack T I x k)
    (v : C.PulseTrack T I y (C.later e k)) :
    C.AtGear e k u.val v.val ↔
      ∀ᶠ s in roll T I, (u s,v s) ∈ C.gear (e s.n) (k s.n) :=
  u.test₂ v (fun s a b => (a,b) ∈ C.gear (e s.n) (k s.n))

end Track

theorem rep_readSong (u : C.Song T I x) (k) :
    ∀ᶠ ω in T.env, ∀ i,
      T.rep (C.readSong x k u) ω i = T.rep u ω i (k (T.idx ω)) :=
  ((Track.raw u).read k).agrees

theorem rep_solo (z : C.Signal T I) (x) :
    ∀ᶠ ω in T.env, ∀ i, T.rep (C.solo x z) ω i = T.rep z ω i x :=
  ((Track.raw z).solo x).agrees

theorem rep_pre (z : C.Signal T I) (x k) :
    ∀ᶠ ω in T.env, ∀ i,
      T.rep (C.pre x k z) ω i = T.rep z ω i x (k (T.idx ω)) :=
  ((Track.raw z).pre x k).agrees

theorem rep_stepDown (v : C.Pulse T I x k) (j : ℕ → ℕ) :
    ∀ᶠ ω in T.env, ∀ (h : j (T.idx ω) ≤ k (T.idx ω)) i,
      T.rep (C.stepDown x j k v) ω i = C.lower x h (T.rep v ω i) := by
  have a : ∀ᶠ ω in T.env, ∀ i, T.rep (C.stepDown x j k v) ω i =
      ((Track.raw v).down j) ⟨ω,i⟩ := ((Track.raw v).down j).agrees
  exact a.mono fun _ e h i => (e i).trans ((Track.raw v).down_at h)

namespace Track
variable {X : ℕ → Type} [∀ n, MulAction E.M (X n)] [∀ n, Nonempty (X n)] (u : Track T I X)

theorem rows {D : ∀ n, Set (X n)} :
    Rows T D u.val ↔ ∀ᶠ s in roll T I, u s ∈ D s.n :=
  u.test (fun s a => a ∈ D s.n)

theorem silent [∀ n, Zero (X n)] {a : ∀ n, Finset (I n)} :
    Silent T a u.val ↔ ∀ᶠ s in roll T I, s.i ∉ a s.n → u s = 0 :=
  u.test (fun s b => s.i ∉ a s.n → b = 0)

end Track
