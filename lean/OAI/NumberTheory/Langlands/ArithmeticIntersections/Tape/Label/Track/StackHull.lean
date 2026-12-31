module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Stack
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Track.Accurate
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.RowGeometry.Tail.Enlarge
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.RowGeometry.Account
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.RowGeometry.Flag.Mesh

/-!
# Stack enlargement

The hypothesis in induction on the number of columns says two things
for shorter stacks: rank exact for sufficiently large duration; containment
of root triangles at sufficiently large duration. It applies also with
varying ages. Resize and take the stable front parts as in `RowGeometry.Tail.Enlarge` to
produce a flag; it shares triangles with the root.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Track

open RowGeometry
open Arith Profile Set
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {l : t.Label G} {p : Nat.Primes} {h : P.Eval p → G} {e : P.Eval p}
variable [LengthComplete R.G] [EvalRank] (r : Track l h e)
variable {U V W : Tile G L} {a b d : ℝ}
variable (s : Stride p)

def block (U : Tile G L) (a : Ages) (N : ℕ) (d : ℝ) : r.S :=
  r.panel d (s.stack (h e) U.cell a N)

lemma block_zero (a N) : r.block s U a N 0 = ⊥ := by
  apply bot_unique
  rw [block,← r.panel_zero]
  apply gap_nonpos.mp
  exact (r.panel_gap le_rfl _ _).trans (by simp)

lemma block_halves (q : Halves U.cell V.cell W.cell) (a N d) :
    r.block s U a N d = r.block s V a N d ⊔ r.block s W a N d := by
  unfold block
  rw [s.stack_halves _ q,r.panel_sup]

lemma block_succ (U : Tile G L) (a : Ages) (N d) :
    r.block s U a (N+1) d = (r.tile U).rect (a.col 0) d ⊔
      r.block s (U.forward s (h e)) a.tail N d := r.panel_sup _ _ _

lemma block_home (U : Tile G L) (a : Ages) (N) (d0 : 0 ≤ d) :
    (r.tile U).Home (r.block s U a N d) := by
  induction N generalizing U a with
  | zero => exact (r.tile U).home_rect (a.nn 0) d0
  | succ N ih =>
    rw [block_succ]
    exact ((r.tile U).home_rect (a.nn 0) d0).sup (r.forward_home U s (ih ..))

structure Paid (N : ℕ) : Prop where
  rank (U : Tile G L) (a : Ages) {d : ℝ}
      (long : U.H p * s.span N * a.total N ≤ d) :
    rk (r.block s U a N d) = (r.tile U).rate * a.total N * d -
      t.mult * s.cost a N * U.load p
  contains (U : Tile G L) (a : Ages) :
    ∃ d ≥ 0, (r.tile U).tri (U.D p) (a.total N) ≤ r.block s U a N d

def bill (N : ℕ) (a : ℝ) (t' : Ages) (d : ℝ) (U : Tile G L) : Account r.S where
  flag := r.tile U
  x := (r.tile U).rect a d
  y := r.block s (U.forward s (h e)) t' N d

variable {s} {N : ℕ} {t' : Ages}

lemma bill_good (a0 : 0 ≤ a) (d0 : 0 ≤ d) : (r.bill s N a t' d U).Good :=
  ⟨(r.tile U).home_rect a0 d0,r.forward_home U s (r.block_home s _ _ _ d0)⟩

lemma bill_split (s : Stride p) (N : ℕ) (a0 : 0 ≤ a) (t' : Ages) (d0 : 0 ≤ d)
    (q : Halves U.cell V.cell W.cell) :
    (r.bill s N a t' d U).Split (r.bill s N a t' d V) (r.bill s N a t' d W) where
  flags := r.tile_split q
  x := (r.tile_split q).rect a0 d0
  y := r.block_halves s (q.shift _) ..
  left := r.bill_good a0 d0
  right := r.bill_good a0 d0

namespace Paid

variable {r} (ih : Paid r s N) (U : Tile G L) (t' : Ages)

def hull : Tail r.S where
  body b d := r.block s U (t'.resize N b) N d
  rate := (r.tile U).rate
  threshold b := U.H p * s.span N * b
  threshold_nn b0 := mul_nonneg (mul_nonneg U.Hpos.le (s.span_nn _)) b0
  mono _ d0 ab de := (r.panel_duration d0 de _).trans
    (r.panel_mono _ (s.stack_mono _ _ _ (t'.resize_mono N ab)))
  skip_short _ d0 de := r.skip_panel d0 de _
  killed _ d0 := by
    rw [block,r.skip_panel d0 le_rfl,sub_self]
    exact r.block_zero s _ _
  gain {b u d} b0 long d0 := by
    have lg : U.H p * s.span N * (t'.resize N b).total N ≤ u := by
      simpa only [t'.total_resize N b0] using long
    rw [ih.rank _ _ (lg.trans (le_add_of_nonneg_left d0)),ih.rank _ _ lg,t'.total_resize N b0]
    ring

lemma share : (ih.hull U t').flag.Share (r.tile U) (U.D p) := by
  apply (ih.hull U t').share (r.tile U) U.Dpos rfl
  intro b b0
  have h := ih.contains U (t'.resize N b)
  rw [t'.total_resize N b0] at h
  exact h

lemma body_self (d) :
    (ih.hull U t').body (t'.total N) d = r.block s U t' N d := by
  change r.block s U _ _ _ = _
  rw [t'.resize_self]

abbrev next := ih.hull (U.forward s (h e)) t'

lemma root_share :
    (r.tile U).Share (ih.next U t').flag (U.D p) :=
  (r.forward_share U s).trans (((ih.share _ t').shrink U.Dpos (by
    rw [U.D_forward]; exact le_mul_of_one_le_right U.Dpos.le (by linarith [s.two_le]))).symm)

end Paid

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Track
