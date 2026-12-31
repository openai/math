module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Cadence
public import OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Reprise

/-!
# Booking interface

Arc info needed to execute the entire arithmetic-protocol layer.
Raw bands, with camera representative point for every cell
(even unused ones; may assign arbitrarily). Glyph then payable
on every cell.

One common input aperture, and a finite stock of extras.
A shift booking: cross an input with output via a priced flag.
A full booking includes all axis and third-input comparisons
needed for the D,T route. Finally medium booking, to shift
by a moderately small prime from a bounded arc to positive
outputs.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal.Pit
open _root_.Filter Grant

variable {μ : Mission}
variable {K : Keyboard μ}

structure Snap (K : Keyboard μ) (o : Bands K.toKit.drum) where
  point (k) : (o k).Cell → Point μ k
  quiet (c : ∀ k, (o k).Cell) : Muted (fun k => point k (c k))

structure Hoop (K : Keyboard μ) where
  band : Bands K.toKit.drum
  snap : Snap K band

def Receives (H : Hoop K) := ∀ t : Mark, Hot t.t true H.band

structure Bank (K : Keyboard μ) where
  common : Hoop K
  warm : Warm common.band
  I : Type
  [finite : Fintype I]
  extra : I → Hoop K
  hot (i) : Warm (extra i).band
  engines : Campaigns

attribute [instance] Bank.finite

namespace Bank
variable (B : Bank K)

abbrev pit : Floor μ :=
  ⟨K,folio μ.D,B.common.band,B.warm,B.engines⟩

/-- Whether to add the full menu of extra negative arcs. -/
abbrev Menu : Bool → Type
| false => Empty
| true => B.I

instance (t) : Fintype (B.Menu t) := by cases t <;> unfold Menu <;> infer_instance

abbrev idx : (t : Bool) → B.Menu t → B.I
| false, i => Empty.elim i
| true, i => i

abbrev side (t i) := (B.extra (B.idx t i)).band
abbrev shelf (t) := extras B.pit (B.side t)

def snap (t) : (i : Option (B.Menu t)) → Snap K (B.shelf t i)
| none => B.common.snap
| some i => (B.extra (B.idx t i)).snap

abbrev input (t : Bool) (i : Option (B.Menu t)) : Hoop K := ⟨_,B.snap t i⟩

end Bank

/-- Exact points at belt witnesses. -/
abbrev Plume (μ : Mission) := ∀ k, Pump.Sky (μ.C.G k) → Point μ k

def Hoop.Seen {b a : Bands K.toKit.drum} (H : Hoop K)
    (w : Belts b a) (c : Locator H.band) (g : Plume μ) :=
  ∀ i, Active w i → Rubs (fun k => H.snap.point k (c k (i k))) (fun k => g k (i k))

structure Playbill {b a : Bands K.toKit.drum} (w : Belts b a) (H : Hoop K) (g : Plume μ) where
  c : Locator H.band
  quotes : Quotes w H.band c
  seen : H.Seen w c g

abbrev nearSide {d : Drum} {b a : Bands d} (w : Belts b a) : Locator b :=
  fun k => (w k).l

abbrev offSide {d : Drum} {b a : Bands d} (w : Belts b a) : Locator a :=
  fun k => (w k).r

abbrev Shifted (f g : Plume μ) : Plume μ := fun k i => f k i * g k i

abbrev Follows (n : ℕ) (f g : Plume μ) : Plume μ := fun k i => (f k i)^n * g k i

abbrev Returns (n : ℕ) (f g : Plume μ) : Plume μ := fun k i => ((f k i)⁻¹)^n * g k i

structure Footing (H J : Hoop K) where
  receives : Receives J
  w : Belts H.band J.band
  bridges (t : Mark) : Bridges t.t w
  f : Plume μ
  notes : ∀ i, Active w i → Notes (fun k => f k (i k))
  g : Plume μ
  seen : H.Seen w (nearSide w) g

structure Shift (H J : Hoop K) extends Footing H J where
  off : J.Seen w (offSide w) (Shifted f g)

def AllShifts (B : Bank K) (J : Hoop K) :=
  Nonempty (Shift B.common J) ∧ ∀ i, Nonempty (Shift (B.extra i) J)

lemma AllShifts.input {B : Bank K} {J} (h : AllShifts B J) (t i) :
    Nonempty (Shift (B.input t i) J) := by
  cases i
  · exact h.1
  · exact h.2 _

structure BridgeShow (B : Bank K) (V : Hoop K) extends Footing B.common V where
  axis : V.Seen w (offSide w) f
  third (r : Face μ) (i : Fin (rank μ r)) : ∃ j, Nonempty
    (Playbill w (B.input true j) (Returns i.val f g))

structure Booking (B : Bank K) (J : Hoop K) where
  shift : Shift B.common J
  vertical : Hoop K
  axis : BridgeShow B vertical
  third : Playbill shift.w vertical shift.f

structure Prelude (B : Bank K) (H : Hoop K) where
  a : Bands K.toKit.drum
  w : Belts H.band a
  mild : Reprise.Mild (F := B.pit) w
  g : Plume μ
  seen : H.Seen w (nearSide w) g
  f : Plume μ
  notes : ∀ i, Active w i → Notes (fun k => f k (i k))
  p : ∀ k, Pump.Sky (μ.C.G k) → Nat.Primes
  flag : ∀ i, Active w i → ∀ᶠ k in home.f, Flag 0 (p k (i k)) (f k (i k))
  size (N : ℕ) : ∀ i, Active w i → ∀ᶠ k in home.f, ((p k (i k)).val : ℝ)^N ≤ EE 0.4105 k
  third (r : Face μ) (i : Fin (rank μ r)) :
    ∃ J, Nonempty (Booking B J) ∧ Nonempty (Playbill w J (Follows (jump i) f g))


variable {m n : ℕ}

abbrev Box (K : Keyboard μ) (n) := Carton K.toKit.drum (pair μ.D n)

namespace Hoop

variable (H : Hoop K)

abbrev ink (G : Glyph μ m n) (k c) := G.castAt (H.snap.point k c)

lemma tracks (p) (G : Glyph μ m n) (c : ∀ k, (H.band k).Cell) :
    Tracks (folio μ.D) p (fun k => H.ink G k (c k))
      (fun k => G.mark (H.snap.point k (c k))) :=
  G.casts (H.snap.quiet c) p

lemma Seen.follows {H : Hoop K} {b a} {w : Belts b a} {c g}
    (h : H.Seen w c g) (G : Glyph μ m n) {i} (e : Active w i) :
    Tracks (folio μ.D) 1 (fun k => H.ink G k (c k (i k)))
      (fun k => G.mark (g k (i k))) :=
  G.rub_cast (h i e) (H.snap.quiet _) _

lemma toned (B : Bank K) (G : Glyph μ m n) :
    Toned B.pit H.band (H.ink G) :=
  fun c => (H.tracks 1 G c).sound

abbrev Inlet (h : Horn) (x : Box K m) (G : Glyph μ m 1) :=
  Sounds (tiny home) (K.probe h) x H.band (fun k c => beltIn (H.ink G k c))

abbrev Outlet (x : Box K n) (h : Horn) (G : Glyph μ 1 n) :=
  Sounds (tiny home) x (K.probe h) H.band (fun k c => beltOut (H.ink G k c))

abbrev Plays (v) (x : Box K n) (y : Box K m) (G : Glyph μ m n) :=
  Sounds v x y H.band (fun k c => play (H.ink G k c))

end Hoop

namespace Bank

variable (B : Bank K)

/-- Principal recipe by face, power, pure price, menu. -/
def solo (t : Bool) (p : ℕ) (r : Face μ) (c : ℕ) :
    Recipe B.pit (B.Menu t) p (rank μ r) where
  extra := B.side t
  warm i := B.hot (B.idx t i)
  primary i := (B.input t i).ink (primary r c)
  toned i := (B.input t i).toned B _

abbrev aid (r : Face μ) : Recipe B.pit Empty 1 (rank μ r) :=
  B.solo false 1 r μ.d

def second (r : Face μ) (e : ℕ) : Echo B.pit (rank μ r) where
  source := B.aid r
  duo := B.common.ink (burin r e)
  toned := B.common.toned B _

abbrev lead (e : ℕ) : Recipe B.pit Empty 2 1 := B.solo false 2 none (μ.d+e)
abbrev first (r : Face μ) (e : ℕ) : Recipe B.pit Empty 1 (rank μ r) :=
  B.solo false 1 r (μ.d+e)
abbrev target (r : Face μ) := B.solo true 1 r μ.d

lemma in_primary (t p r c a) :
    B.common.Inlet a.h ((B.solo t p r c).player a) (primary r c) :=
  (B.solo t p r c).receive a
    ((by norm_num : (0.39:ℝ) < 0.401).trans a.price.1) none none

lemma in_second (r e) (a : Double) :
    B.common.Plays (tiny home) ((B.aid r).player a.b)
      ((B.second r e).player a) (burin r e) :=
  (B.second r e).receive a
    ((by norm_num : (0.39:ℝ) < 0.401).trans a.price.1) false

lemma out_primary {J} (h : AllShifts B J)
    (t) {p} (hp : 1 ≤ p) (r) {c : ℕ} (l : μ.d ≤ c)
    {a : Beat} {m : Horn} (s : a.h.level < m.level) :
    J.Outlet ((B.solo t p r c).player a) m (chirp r c) := by
  let q (i) := (h.input t i).some
  refine ((B.solo t p r c).row hp s
    ((q none).receives a.toMark) (fun i => (q i).w)
    (fun i => (q i).bridges a.toMark)
    (J.toned B (chirp r c)) ?_).weaken a.toMark.tiny
  intro j i u
  have row := (q j).off.follows (chirp r c) u
  have src := (q j).seen.follows (primary r c) u
  have paid := ((q j).notes i u).trace r l
  exact ⟨_,(row.mm src).err (Tracks.crest paid.aliasing 1)
    (.of_forall fun _ => fax_id ..)⟩

lemma col_tracks (p n) :
    Tracks (folio μ.D) p (fun _ => colPin (1 : Tabloid n _))
      (fun _ => colPin 1) := by
  intro i j
  simp only [colPin,Matrix.of_apply,Matrix.one_apply]
  split
  · exact .one
  · exact .zero

lemma from_lead (r e) {a : Beat} {b : Double} (s : a.Step b.b) (t : a.t < b.t) :
    Sings (tiny home) ((B.lead e).player a) ((B.second r e).player b)
      (fun _ => play (colPin 1)) := by
  have h := col_tracks (μ := μ) 2 (rank μ r)
  refine (Echo.source_into (B.lead e) (B.second r e) s t h.sound ?_).weaken a.toMark.tiny
  intro j
  exact (h.mm (B.common.tracks 2 (primary none (μ.d + e : ℕ)) j)).err
    ((B.common.tracks 2 (burin r e) j).mm (B.common.tracks 2 (primary r μ.d) j))
    (.of_forall fun _ => by rw [Nat.cast_add]; exact etch_id ..)

end Bank

end OAI.NumberTheory.Langlands.BlochKato.Cal.Pit
