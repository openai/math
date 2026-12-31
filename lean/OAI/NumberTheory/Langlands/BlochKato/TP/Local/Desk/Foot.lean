module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Desk.Spectator
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Desk.Cursor

/-! # Operators with a marker footprint -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open scoped ENNReal

open Pad Binomial MPoly MvPolynomial
namespace Desk


variable (D : Desk)

/-- The needle is supported on S. -/
def Within (S : Set Q) (p : Needle) : Prop := ∀ x ∉ S, D.Out x p

variable {D} {S T : Set Q} {p q : Needle}

theorem Within.center (h : D.Within S p) : p.x ∈ S := by
  by_contra hn; exact (h _ hn).ne rfl

theorem Within.mono (h : D.Within S p) (g : S ⊆ T) : D.Within T p :=
  fun _ hn => h _ (mt (@g _) hn)

theorem Within.stamp' {x} (hx : x ∈ S) (b) : D.Within S (stamp x b) :=
  fun _ h => D.out_stamp (ne_of_mem_of_not_mem hx h).symm b

theorem Within.latch {g : Latch} (hx : g.x ∈ S) (hy : g.y ∈ S) :
    D.Within S g.needle :=
  fun _ h => D.out_latch (ne_of_mem_of_not_mem hx h).symm (ne_of_mem_of_not_mem hy h).symm

variable {G H : Coef}

/-- An ambient additive map preserving the marker tests internal to S. -/
structure Tracks (S : Set Q) (f : D.Folio G →+ D.Folio H) : Prop where
  initial {x s v} : x ∈ S → v ∈ D.initial x s → f v ∈ D.initial x s
  final {p s v} : D.Within S p → v ∈ D.finalGap p s → f v ∈ D.finalGap p s

variable {f : D.Folio G →+ D.Folio H}

theorem Tracks.mono (h : Tracks T f) (k : S ⊆ T) : Tracks S f :=
  ⟨fun hx => h.initial (k hx), fun hp => h.final (hp.mono k)⟩

theorem Tracks.freq (h : Tracks S f) {x} (hx : x ∈ S) {s v} :
    v ∈ D.finalFreq x s → f v ∈ D.finalFreq x s :=
  h.final (.stamp' hx _)

theorem Tracks.seek [D.Cursor] (h : Tracks S f) (hp : D.Within S p) (s v) :
    D.seek p s H (f v) = f (D.seek p s G v) :=
  (D.edges p s G).map (D.edges p s H) f
    (fun _ => h.initial hp.center) (fun _ => h.final hp) v

theorem tracks [D.Cursor]
    (h : ∀ p, D.Within S p → ∀ s v, D.seek p s H (f v) = f (D.seek p s G v)) :
    Tracks S f where
  initial hx hv := cut_fix.mp ((h _ (.stamp' hx 0) _ _).trans (congrArg f (cut_fix.mpr hv)))
  final hp hv := seek_ker.mp (by rw [h _ hp,seek_ker.mpr hv,map_zero])

/-- A marker footprint S: the operator commutes with all transports of
tests internal to S. -/
def Foot (S : Set Q) (A : D.Pool) : Prop :=
  ∀ ⦃G H : Coef⦄ ⦃f : D.Folio G →+ D.Folio H⦄, Tracks S f →
    ∀ v, A H (f v) = f (A G v)

namespace Foot

variable {A B : D.Pool}

theorem mono (h : Foot S A) (k : S ⊆ T) : Foot T A :=
  fun _ _ _ hf => h (hf.mono k)

theorem zero : Foot S (0 : D.Pool) := fun _ _ f _ _ => (map_zero f).symm

theorem one : Foot S (1 : D.Pool) := fun _ _ _ _ _ => rfl

theorem neg (h : Foot S A) : Foot S (-A) :=
  fun _ _ f hf v => (congrArg _ (h hf v)).trans (map_neg f _).symm

theorem add (h : Foot S A) (k : Foot S B) : Foot S (A+B) :=
  fun _ _ f hf v => (congrArg₂ _ (h hf v) (k hf v)).trans (map_add f _ _).symm

theorem sub (h : Foot S A) (k : Foot S B) : Foot S (A-B) := by
  rw [sub_eq_add_neg]; exact h.add k.neg

theorem mul (h : Foot S A) (k : Foot S B) : Foot S (A*B) :=
  fun _ H _ hf v => (congrArg (A H) (k hf v)).trans (h hf _)

variable [D.Cursor]

theorem seek (hp : D.Within S p) (s) : Foot S (D.seek p s) :=
  fun _ _ _ hf => hf.seek hp s

theorem cut {x} (hx : x ∈ S) (s) : Foot S (D.cut x s) :=
  seek (.stamp' hx 0) s

theorem strip {x} (hx : x ∈ S) (s t) : Foot S (D.strip x s t) :=
  (cut hx t).sub (cut hx s)

end Foot

variable (D) [D.Cursor]

/-- Commutation seed for ambient operations. Unrestricted needles:
each reading on p
* preserves initial frequency in markers not involved;
* preserves gaps at other needles not involving the central marker.
-/
class Mobile : Prop where
  high {p : Needle} {x : Q} {G : Coef} {s t v} :
    D.Out x p → v ∈ D.initial x t → D.seek p s G v ∈ D.initial x t
  low {p q : Needle} {G : Coef} {s t v} :
    D.Out p.x q → v ∈ D.finalGap q t → D.seek p s G v ∈ D.finalGap q t

variable {D} [D.Mobile] {A B : D.Pool}

theorem seek_high {x s t v} (h : D.Out x p) (hv : v ∈ D.initial x t) :
    D.seek p s G v ∈ D.initial x t := Mobile.high h hv

theorem seek_low {s t v} (h : D.Out p.x q) (hv : v ∈ D.finalGap q t) :
    D.seek p s G v ∈ D.finalGap q t := Mobile.low h hv

/-- Pushing a reading disjointly. -/
theorem tracks_seek (h : Disjoint S T) (hp : D.Within T p) (s G) :
    Tracks S (D.seek p s G) where
  initial hx := seek_high (hp _ (Set.disjoint_left.mp h hx))
  final hq := seek_low (hq _ (Set.disjoint_right.mp h hp.center))

theorem Foot.outside (h : Foot S A) (g : Disjoint S T) (G) : Tracks T (A G) :=
  tracks (fun _ hp s v => (h (tracks_seek g hp s G) v).symm)

theorem Foot.comm (h : Foot S A) (k : Foot T B) (g : Disjoint S T) (G v) :
    A G (B G v) = B G (A G v) :=
  h (k.outside g.symm G) v

end Desk
end OAI.NumberTheory.Langlands.BlochKato.TP.Local
