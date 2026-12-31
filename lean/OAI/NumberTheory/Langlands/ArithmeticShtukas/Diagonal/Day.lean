module

public import OAI.NumberTheory.Langlands.DiagonalStage

/-!
# Day: JP double comparison on a diagonal stage

* Finite double-slot filtration on a through arrow (`Span`, cloud-local).
* Slot reading correlated with the vertical arrow (`Day`, widths t ≥ d > 0).
* Entry extraction rule.

Part of Paper 5, double-slot comparison. We use a version on free columns;
writes marks explicitly.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal

open scoped Ac Topology
open Filter

section
variable (D : Cloud)

/-- Slot on the right, with finite filtration. Indices k = 0,…,n−1.
Cuts are kernels on width t. On each grade, the map into a wire is injective. -/
structure Span (L : D.N) where
  n : ℕ
  tail : ℕ → D.N
  high (k : ℕ) : D.W.Mat L (tail k)
  V : ℕ → D.N
  port (k : ℕ) : D.W.Mat L (V k)

namespace Span
variable {D} {L X Y : D.N} (s : Span D L) (t d : ℝ)

def cut (k : ℕ) : Sb (D.W.eval t L) :=
  (D.W.coeff (s.high k) t).ker

def onLeft (X : D.N) (k : ℕ) : Sb (D.W.eval t (X ⊗ₒ L)) :=
  (D.W.coeff (D.R.active.wl X (s.high k)) t).ker

def grade (k : ℕ) : Sb (D.W.eval t (s.V k)) :=
  (D.W.coeff (s.port k) t).push (s.cut t (k+1))

def excess (k : ℕ) : ℝ :=
  len D.C (s.grade t k).obj - len D.C (s.grade t k ⊓ Depths.D (t-d) _).obj

variable (f : D.W.Mat X Y) (h : D.W.Mat (X ⊗ₒ L) (Y ⊗ₒ L))

/-- Failure to intertwine on a grade. -/
def flaw (k : ℕ) : ℝ :=
  let gap := (h ≫ₐ D.R.active.wl Y (s.port k)) -
    (D.R.active.wl X (s.port k) ≫ₐ D.R.active.wr f (s.V k))
  len D.C ((D.W.coeff gap t).push (s.onLeft t X (k+1))).obj

/-- Double-slot filtration with total errors < ε. -/
structure Good (ε : ℝ) : Prop where
  low : s.cut t 0 = ⊥
  top : s.cut t s.n = ⊤
  grade_mono (k : ℕ) (hk : k < s.n) :
    s.cut t (k+1) ⊓ (D.W.coeff (s.port k) t).ker = s.cut t k
  high_supports (k : ℕ) : D.R.stored.Supports ⊥ (s.high k)
  port_supports (k : ℕ) : D.R.stored.Supports ⊥ (s.port k)
  filtered (k : ℕ) (hk : k ≤ s.n) :
    (D.W.coeff h t).push (s.onLeft t X k) ≤ s.onLeft t Y k
  mass : ∑ k ∈ Finset.range s.n, D.W.rank (s.V k) = 1 + 2 * d / t
  excess : ∑ k ∈ Finset.range s.n, s.excess t d k < ε
  flaw : ∑ k ∈ Finset.range s.n, s.flaw t f h k < ε

end Span
end

variable {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}} (s : Stage σ S)

namespace Stage

abbrev Ray (X Y : K) := s.D.W.Mat (s.root X) (s.root Y)

abbrev rightWire (A : s.D.N) (X : K) : s.D.N := s.root X ⊗ₒ A

abbrev SunRay (A : s.D.N) (X Y : K) :=
  s.D.W.Mat (s.rightWire A X) (s.rightWire A Y)

/-- Attach an external wire to an arrow on a slot. -/
def extendRay (Z : K) {A : s.D.N} {X Y : K} (f : s.SunRay A X Y) :
    s.SunRay A (Z ⊗ₒ X) (Z ⊗ₒ Y) :=
  s.D.W.wire.map (tAssoc (s.root Z) (s.root X) A).hom ≫ₐ
    s.D.R.active.wl (s.root Z) f ≫ₐ
    s.D.W.wire.map (tAssoc (s.root Z) (s.root Y) A).inv

/-- Comparisons at a chosen pair of windows. -/
structure Day (t : ℝ) where
  big : s.D.N
  small : s.D.N
  inc : s.D.W.Mat small big
  /-- Relate entries: vertical, horizontal big slot, horizontal small slot. -/
  Sun (X Y : K) : s.Ray X Y → s.SunRay big X Y → s.SunRay small X Y → Prop
  /-- Auxiliary PP relation. -/
  Tied (X : K) : Sb (s.D.W.eval t (s.root X)) →
    Sb (s.D.W.eval t (s.rightWire big X)) → Prop

namespace Day
variable {s} {t : ℝ} (j : s.Day t)

def incX (X : K) : s.D.W.Mat (s.rightWire j.small X) (s.rightWire j.big X) :=
  s.D.R.active.wl (s.root X) j.inc

structure Laws (d : ℝ) : Prop where
  rank_big : s.D.W.rank j.big = 1
  rank_small : s.D.W.rank j.small = d/t
  supports_inc : s.D.R.stored.Supports ⊥ j.inc
  split_inc : ∃ r : s.D.W.Mat j.big j.small, s.D.R.stored.Supports ⊥ r ∧ j.inc ≫ₐ r = aid _
  mono_inc (e : ℝ) : (s.D.W.coeff j.inc e).Monic
  square {X Y f g h} : j.Sun X Y f g h →
    j.incX X ≫ₐ g = h ≫ₐ j.incX Y
  wire {X Y} (f : Mor X Y) :
    j.Sun X Y (s.D.W.wire.map (s.root.map f))
      (s.D.W.wire.map (s.root.map f ▷ₐ j.big))
      (s.D.W.wire.map (s.root.map f ▷ₐ j.small))
  seq {X Y Z f g h a b c} :
    j.Sun X Y f g h → j.Sun Y Z a b c →
    j.Sun X Z (f ≫ₐ a) (g ≫ₐ b) (h ≫ₐ c)
  add {X Y f g h a b c} :
    j.Sun X Y f g h → j.Sun X Y a b c →
    j.Sun X Y (f + a) (g + b) (h + c)
  left (Z) {X Y f g h} :
    j.Sun X Y f g h →
    j.Sun (Z ⊗ₒ X) (Z ⊗ₒ Y) (s.D.R.active.wl (s.root Z) f)
      (s.extendRay Z g) (s.extendRay Z h)
  move (m : S.Move) {X Y f g h} :
    j.Sun X Y f g h →
    j.Sun X Y
      (s.D.R.stored.move (s.U.cls fun _ => m) f)
      (s.D.R.stored.move (s.U.cls fun _ => m) g)
      (s.D.R.stored.move (s.U.cls fun _ => m) h)
  tied_len {X a b} : j.Tied X a b → len s.D.C a.obj = len s.D.C b.obj
  tied_bot (X) : j.Tied X ⊥ ⊥
  tied_top (X) : j.Tied X ⊤ ⊤
  tied_inf {X a b a' b'} : j.Tied X a b → j.Tied X a' b' →
    j.Tied X (a ⊓ a') (b ⊓ b')
  tied_sup {X a b a' b'} : j.Tied X a b → j.Tied X a' b' →
    j.Tied X (a ⊔ a') (b ⊔ b')
  tied_mark (X) :
    j.Tied X (Depths.D (t-d) _) (s.D.W.coeff (j.incX X) t).range
  tied_push {X Y f g h} (hf : j.Sun X Y f g h) {a b} (hab : j.Tied X a b) :
    j.Tied Y ((s.D.W.coeff f t).push a) ((s.D.W.coeff g t).push b)
  tied_pull {X Y f g h} (hf : j.Sun X Y f g h) {a b} (hab : j.Tied Y a b) :
    j.Tied X ((s.D.W.coeff f t).pull a) ((s.D.W.coeff g t).pull b)
  filtration {X Y f g h} (hf : j.Sun X Y f g h) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : Span s.D j.small, w.Good t d f h ε

/-- Interaction with horizontal arrows. `horizontal` column-by-column.
Row witnesses in the last clauses can be moved into any supporting bank by
`Floor.Laws.move` and fixation of small support. -/
structure Horizontal {C : Ac.{0}} {H : AF K C} (b : s.Floor H) : Prop where
  fixed {X Y} (f : Mor (H X) (H Y)) :
    j.Sun X Y (b.fixed f)
      (s.D.R.active.wr (b.fixed f) j.big)
      (s.D.R.active.wr (b.fixed f) j.small)
  inc : ∃ x, b.hmat _ _ x = j.inc
  big {X Y f g h} (hs : j.Sun X Y f g h) : ∃ x, b.hmat _ _ x = g
  small {X Y f g h} (hs : j.Sun X Y f g h) : ∃ x, b.hmat _ _ x = h

/-- Extraction after repetition. After precomposing with a unit,
the expanded matrix comes from entries admitting comparison.
We keep this region-agnostic; when a bank is given, everything can be
moved into the bank (including JP arrows), since move comparison is
for all raw moves and `Sun` respects them. -/
def Extracts [Serre.Available.{0}] [Brew] (r : s.Repeat) : Prop :=
  ∀ (X Y : s.D.N) (m : s.D.W.Mat X Y),
    ∃ (a : s.D.W.Mat X X) (f : ∀ i, s.Ray (s.atAngle i X) (s.atAngle i Y)),
      a.IsIso ∧
      r.ex.mat (a ≫ₐ m) =
        s.U.bmat (fun _ => s.D) (s.spread X) (s.spread Y) f ∧
      ∀ i, ∃ g h, j.Sun (s.atAngle i X) (s.atAngle i Y) (f i) g h

end Day
end Stage
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal
