module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Mount
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Sharp
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeDepth.Depth
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure

/-!
# Kernel of a row, at finite thickness

Supplement: explicit `transfer:row` rule in finite slots.
All statements in primal orientation and for normalized lengths
times tape multiplicity.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

open RowGeometry Arith Profile
open scoped Ac
variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {l : t.Label G} {p : Nat.Primes} {h : P.Eval p → G} {e : P.Eval p}

variable {B C : Box L} {u w a b c d : ℝ}

/-- Joint placement, i.e., sum in dual orientation. -/
def lineUp (l : t.Label G) (p : Nat.Primes) (B : Box L) (w a b : ℝ)
    (s : Stride p) (g : G) (U : Tile G L) (A : Ages) : ℕ → t.SlotCut p B w a b
  | 0 => l.mount p B w a b U (A.col 0)
  | N+1 => l.mount p B w a b U (A.col 0) ⊓
      l.lineUp p B w a b s g (U.forward s g) A.tail N

/-- Intersect dual subobject with a prefix of the dual root. -/
def early (d : ℝ) (x : t.SlotCut p B w a b) : t.SlotCut p B w a b :=
  x ⊔ ((P.place p).slide a b (b-d) b (t.S B w).obj).ker

variable [LengthComplete R.G]

namespace Track

variable [EvalRank] (r : Track l h e) (k : Balloon t p)

lemma shown_lineUp (ab : a ≤ b) (s : Stride p) (U : Tile G L)
    (g : Ahead p B U.band) (A : Ages) (N : ℕ)
    (deep : ∀ i ≤ N, A.col i + (b-a) / (logPrime p * B.band.lower) < B.age) :
    r.Shown k (show b-a = _ from rfl)
      (l.lineUp p B w a b s (h e) U A N) (r.block s U A N (b-a)) := by
  induction N generalizing U A with
  | zero => exact r.shown_mount k g (A.nn 0) ab (deep 0 le_rfl)
  | succ N ih =>
    rw [lineUp,block_succ]
    exact (r.shown_mount k g (A.nn 0) ab (deep 0 (Nat.zero_le _))).sup
      (ih _ (g.shift s) A.tail fun i hi => deep (i+1) (Nat.succ_le_succ hi))

variable {r k} {x : t.SlotCut p B w a b} {X : r.S}
variable (hx : r.Shown k (show b-a = _ from rfl) x X)
include hx

omit [LengthComplete R.G] [EvalRank] in
lemma Shown.colength : e.gap ⊤ x = rk X := by
  rw [hx.gap (r.shown_top k rfl), gap_eq, sup_bot_eq, Flow.rk_bot, sub_zero]

lemma Shown.le_band : X ≤ (r.band B.band).rect B.age (b-a) := by
  rw [r.full, ← gap_nonpos, ← hx.gap (r.shown_bot k rfl)]
  exact le_of_eq (e.gap_of_le bot_le)

lemma Shown.early (d0 : 0 ≤ d) (le : d ≤ b-a) :
    r.Shown k (show b-a = _ from rfl) (early d x) (front d X) := by
  have cut := hx.inf (r.shown_slide k (show a ≤ b-d by linarith))
  rw [sub_sub_cancel, ← (r.band _).front_short B.pos.le d0 le] at cut
  have eq : X ⊓ front d ((r.band B.band).rect B.age (b-a)) = front d X :=
    le_antisymm
      (le_front d0 inf_le_left (killed_of_le d0 inf_le_right (skip_front_self d0 _)))
      (le_inf (front_le d0 _) (front_mono d0 le_rfl hx.le_band))
  rw [← eq]
  exact cut

end Track

namespace ValidAt

variable (v : l.ValidAt p h) (e : P.Eval p) (w : ℝ)
include v

/-- One placed column has the expected length; also on a prefix. -/
lemma mount_size (ab : a ≤ b) (U : Tile G L) (g : Ahead p B U.band) (u0 : 0 ≤ u)
    (deep : u + (b-a) / (logPrime p * B.band.lower) < B.age) :
    let x := l.mount p B w a b U u
    e.gap ⊤ x = t.mult * U.cell.size * u * (b-a) ∧
      ∀ z, 0 ≤ z → z ≤ b-a → e.gap ⊤ (early z x) = t.mult * U.cell.size * u * z := by
  have := EvalRank.proved
  obtain ⟨k⟩ := v.tape.balloon v.mem
  let r := v.testTrack e
  have x := r.shown_mount (w := w) k g u0 ab deep
  refine ⟨x.colength.trans ((r.tile U).rank u0 (sub_nonneg.mpr ab)), ?_⟩
  intro z z0 le
  refine (x.early z0 le).colength.trans ?_
  rw [(r.tile U).front_short u0 z0 le]
  exact (r.tile U).rank u0 z0

/-- Sum of column lengths minus length of sum, i.e. kernel length. -/
theorem row_length (ab : a ≤ b) (s : Stride p) (U : Tile G L) (A : Ages) (N : ℕ)
    (root : B.band = U.band)
    (deep : ∀ i ≤ N, A.col i + (b-a) / U.D p < B.age)
    (lag : U.H p * s.delay A N ≤ b-a) :
    t.mult * U.cell.size * A.total N * (b-a) -
        e.gap ⊤ (l.lineUp p B w a b s (h e) U A N) =
      t.mult * s.cost A N * U.load p := by
  have := EvalRank.proved
  have := HaveTapeDepth.proved
  obtain ⟨k⟩ := v.tape.balloon v.mem
  let r := v.testTrack e
  rw [Tile.D, ← root] at deep
  have x := r.shown_lineUp (w := w) k ab s U (Ahead.start root) A N deep
  rw [x.colength, Track.onTime _ lag]
  exact sub_sub_cancel _ _

/-- Two columns: their sum contains the indicated prefix of either
band’s column of thickness `z`. All three placements need to fit. -/
theorem row_pair (s : Stride p) (U : Tile G L)
    {x y z : ℝ} (x0 : 0 ≤ x) (y0 : 0 ≤ y)
    (lag : U.H p * (x+y) ≤ b-a) (z0 : 0 ≤ z) (len : z ≤ x+y)
    (root : B.band = U.band)
    (deep : max (max x y) z + (b-a) / U.D p < B.age) :
    let V := U.forward s (h e)
    let sum := l.mount p B w a b U x ⊓ l.mount p B w a b V y
    let d := U.D p * (x+y-z)
    e.gap sum (early d (l.mount p B w a b U z)) = 0 ∧
      e.gap sum (early d (l.mount p B w a b V z)) = 0 := by
  have := EvalRank.proved
  have := HaveTapeDepth.proved
  obtain ⟨k⟩ := v.tape.balloon v.mem
  let r := v.testTrack e
  intro V sum d
  have d0 : 0 ≤ d := mul_nonneg U.Dpos.le (sub_nonneg.mpr len)
  have le : d ≤ b-a :=
    (mul_le_mul U.Dle (sub_le_self _ z0) (sub_nonneg.mpr len) U.Hpos.le).trans lag
  have ab := sub_nonneg.mp (d0.trans le)
  have g : Ahead p B U.band := Ahead.start root
  have g' : Ahead p B V.band := g.shift s
  rw [Tile.D, ← root] at deep
  simp only [← max_add_add_right, max_lt_iff] at deep
  have showSum := (r.shown_mount (w := w) k g x0 ab deep.1.1).sup
    (r.shown_mount k g' y0 ab deep.1.2)
  have tri := (r.pair U s x0 y0 lag).2.1
  constructor
  · apply ((r.shown_mount k g z0 ab deep.2).early d0 le).of_le showSum
    rw [(r.tile U).front_short z0 d0 le]
    exact le_trans ((r.tile U).into_tri U.Dpos z0 d0 le_rfl) tri
  · apply ((r.shown_mount k g' z0 ab deep.2).early d0 le).of_le showSum
    rw [(r.tile V).front_short z0 d0 le]
    rw [(r.forward_share U s).tri] at tri
    exact le_trans ((r.tile V).into_tri U.Dpos z0 d0 le_rfl) tri

end ValidAt

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label
