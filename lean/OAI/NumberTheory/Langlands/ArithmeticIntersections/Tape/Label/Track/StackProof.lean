module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Track.StackHull

/-!
# The stack charge

The overlap of the head and the tail costs at most the head-tile
contact with all later columns (strict mesh). At a long duration,
both triangles fit separately in the head and in the tail. This forces
saturation, and pins the overlap and the sum to the triangle at total
age. These statements are exact after subdivision.

Then induct. The resulting calculation includes the two-column rule
with Grade.
-/

public section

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
open Filter
open scoped Topology

namespace Paid

variable {r} {s : Stride p} {N : ℕ} (ih : Paid r s N)
variable (U : Tile G L) (a0 : 0 ≤ a) (t' : Ages) (d0 : 0 ≤ d)
include ih a0 d0

section Upper

variable [HaveTapeDepth]

lemma upper_local {b} (byond : t'.total N ≤ b) (n : ℕ)
    (high : a + b ≤ n * (b - t'.total N))
    (enough : d ≤ U.D p * (n * (b - t'.total N) - a)) :
    (r.bill s N a t' d U).charge - t.mult * a * b * U.load p ≤
      (n * (t.mult * a * b * logPrime p)) * U.band.len * U.band.moment := by
  have b0 := (t'.total_nn _).trans byond
  let V := U.forward s (h e)
  have c2 : 0 < 2 * U.D p := mul_pos (by norm_num) U.Dpos
  have ratio : 2 * U.D p ≤ V.D p := by
    rw [U.D_forward,mul_comm]
    exact mul_le_mul_of_nonneg_left s.two_le U.Dpos.le
  have past := (ih.hull V t').body_at (t'.total_nn N) d0
  rw [ih.body_self] at past
  rw [sub_le_iff_le_add']
  refine le_trans (RowGeometry.Flag.mesh (r.tile_lowers U U.Dpos le_rfl b0)
    (r.tile_lowers V c2 ratio b0)
    (ih.root_share U t') ((ih.share V t').shrink c2 ratio)
    ((r.down b).forward_share U s).symm
    a0 byond (r.tile_accurate U a0 b0) past n high d0 enough) ?_
  rw [tile,sheet_rate]
  have m : 0 ≤ t.mult * a * b :=
    mul_nonneg (mul_nonneg r.val.tape.mult_pos.le a0) b0
  linarith [mul_le_mul_of_nonneg_left (U.load_low (p := p)) m]

lemma upper :
    (r.bill s N a t' d U).charge ≤ t.mult * a * t'.total N * U.load p := by
  have tend : Tendsto (fun b => t.mult * a * b * U.load p) (𝓝[>] (t'.total N))
      (𝓝 (t.mult * a * t'.total N * U.load p)) :=
    (tendsto_const_nhds.mul (tendsto_id.mono_left nhdsWithin_le_nhds)).mul tendsto_const_nhds
  apply ge_of_tendsto tend
  filter_upwards [self_mem_nhdsWithin] with b hb
  replace hb := mem_Ioi.mp hb
  obtain ⟨n,hn⟩ := exists_nat_gt ((a + max b (d / U.D p)) / (b - t'.total N))
  have gt := (div_lt_iff₀ (sub_pos.mpr hb)).mp hn
  have high : a+b ≤ n * (b-t'.total N) := le_trans (by gcongr; exact le_max_left ..) gt.le
  have target : d / U.D p ≤ n * (b-t'.total N) - a := by
    linarith [le_max_right b (d/U.D p)]
  rw [← sub_nonpos]
  refine U.vanish
    (fun V => (r.bill s N a t' d V).charge - t.mult * a * b * V.load p)
    (n * (t.mult * a * b * logPrime p)) ?_ ?_
  · intro V vu
    apply ih.upper_local V a0 t' d0 hb.le n high
    rw [← div_le_iff₀' V.Dpos]
    exact (div_le_div_of_nonneg_left d0 U.Dpos (Tile.Danti vu)).trans target
  · intro V X Y j
    rw [(r.bill_split s N a0 t' d0 j).charge,Tile.load_halves j]
    exact le_of_eq (by ring)

end Upper

variable (long : U.H p * (a+t'.total N) +
              (U.H p * s.ratio) * s.span N * t'.total N ≤ d)
include long
omit d0

lemma lower_local :
    let A := r.bill s N a t' d U
    t.mult * a * t'.total N * U.load p +
      A.debt (U.D p) (U.D p) (a+t'.total N) - A.charge ≤
      (t.mult * a * t'.total N * logPrime p) * U.band.len * U.band.moment := by
  intro A
  let V := U.forward s (h e)
  have b0 := t'.total_nn N
  have c0 := add_nonneg a0 b0
  have front0 := mul_nonneg (U.Dpos (p := p)).le c0
  have paid :
      U.D p * (a+t'.total N) + (ih.hull V t').threshold (t'.total N) ≤ d := by
    refine le_trans ?_ long
    rw [← U.H_forward s (h e)]
    exact add_le_add (mul_le_mul_of_nonneg_right U.Dle c0) le_rfl
  have front := (le_add_of_nonneg_right ((ih.hull V t').threshold_nn b0)).trans paid
  have late := (ih.hull V t').rect_le b0 front0 paid
  rw [ih.body_self] at late
  have stat :
      (r.tile U).rate * U.D p * a * t'.total N + A.debt (U.D p) (U.D p) (a+t'.total N) ≤
        A.charge := by
    rw [Account.debt,← add_assoc]
    exact (ih.root_share U t').cap_bill a0 b0 ((r.tile U).mono a0 front0 le_rfl front) late
  rw [tile,sheet_rate] at stat
  linarith [mul_le_mul_of_nonneg_left (U.load_error (p := p))
    (mul_nonneg (mul_nonneg r.val.tape.mult_pos.le a0) b0)]

include d0

lemma lower :
    t.mult * a * t'.total N * U.load p +
      (r.bill s N a t' d U).debt (U.D p) (U.H p) (a+t'.total N) ≤
        (r.bill s N a t' d U).charge := by
  rw [← sub_nonpos]
  refine U.vanish
    (fun V => t.mult * a * t'.total N * V.load p +
      (r.bill s N a t' d V).debt (U.D p) (U.H p) (a+t'.total N) -
        (r.bill s N a t' d V).charge)
    (t.mult * a * t'.total N * logPrime p) ?_ ?_
  · intro V vu
    have hu := Tile.Hmono (p := p) vu
    have b0 := t'.total_nn N
    have lg := le_trans (add_le_add (mul_le_mul_of_nonneg_right hu (add_nonneg a0 b0))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hu s.ratio_pos.le) (s.span_nn N)) b0)) long
    refine le_trans ?_ (ih.lower_local V a0 t' lg)
    exact sub_le_sub_right (add_le_add le_rfl
      (Account.debt_le _ U.Dpos (Tile.Danti vu) (V.Dle.trans hu) _)) _
  · intro V X Y j
    have cut := r.bill_split s N a0 t' d0 j
    rw [cut.charge,Tile.load_halves j]
    linarith [cut.debt (U.Dpos (p := p)) (U.Hpos (p := p)) (a+t'.total N)]

variable [HaveTapeDepth]

lemma exact_overlap :
    let X := (r.tile U).rect a d
    let Y := r.block s (U.forward s (h e)) t' N d
    rk (X ⊓ Y) = t.mult * a * t'.total N * U.load p ∧
      (r.tile U).tri (U.D p) (a+t'.total N) ≤ X ⊔ Y ∧
      X ⊓ Y ≤ (r.tile U).tri (U.H p) (a+t'.total N) :=
  (r.bill s N a t' d U).conclude (ih.upper U a0 t' d0) (ih.lower U a0 t' d0 long)

omit long d0 a0

lemma pay_succ (a : Ages) (d : ℝ)
    (lag : U.H p * s.span (N+1) * a.total (N+1) ≤ d) :
    rk (r.block s U a (N+1) d) = (r.tile U).rate * a.total (N+1) * d -
      t.mult * s.cost a (N+1) * U.load p ∧
    (r.tile U).tri (U.D p) (a.total (N+1)) ≤ r.block s U a (N+1) d := by
  have d0 := (mul_nonneg (mul_nonneg U.Hpos.le (s.span_nn _)) (a.total_nn _)).trans lag
  have long :
      U.H p * (a.col 0 + a.tail.total N) +
        (U.H p * s.ratio) * s.span N * a.tail.total N ≤ d := by
    rw [Stride.span,Ages.total] at lag
    have nn := mul_nonneg
      (mul_nonneg (mul_pos (U.Hpos (p := p)) s.ratio_pos).le (s.span_nn N)) (a.nn 0)
    linarith
  obtain ⟨charge,contain,_⟩ := ih.exact_overlap U (a.nn 0) a.tail d0 long
  rw [block_succ,Ages.total,Stride.cost]
  refine ⟨?_,contain⟩
  have smaller : (U.forward s (h e)).H p * s.span N * a.tail.total N ≤ d := by
    rw [U.H_forward]
    exact (le_add_of_nonneg_left (mul_nonneg U.Hpos.le (a.total_nn (N+1)))).trans long
  have sum := rk_sup_add_rk_inf ((r.tile U).rect (a.col 0) d)
    (r.block s (U.forward s (h e)) a.tail N d)
  rw [charge,(r.tile U).rank (a.nn 0) d0,
      ih.rank _ _ smaller,U.load_forward,← (r.forward_share U s).rate] at sum
  linarith

end Paid

variable [HaveTapeDepth]

lemma paid (s : Stride p) (N : ℕ) : Paid r s N := by
  induction N with
  | zero =>
    constructor
    · intro U a d lag
      simp only [Stride.span,mul_zero,zero_mul] at lag
      rw [Stride.cost,mul_zero,zero_mul,sub_zero]
      exact (r.tile U).rank (a.nn 0) lag
    · intro U a
      refine ⟨U.D p * a.col 0,mul_nonneg U.Dpos.le (a.nn 0),?_⟩
      rw [Ages.total]
      exact (r.tile U).cap_le U.Dpos fun _ _ b0 d0 ba _ len =>
        (r.tile U).mono b0 d0 ba (len.trans
          (mul_le_mul_of_nonneg_left (sub_le_self _ b0) U.Dpos.le))
  | succ N ih =>
    constructor
    · exact fun U a _ lag => (ih.pay_succ U a _ lag).1
    · intro U a
      exact ⟨_, mul_nonneg (mul_nonneg U.Hpos.le (s.span_nn _)) (a.total_nn _),
        (ih.pay_succ U a _ le_rfl).2⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Track
