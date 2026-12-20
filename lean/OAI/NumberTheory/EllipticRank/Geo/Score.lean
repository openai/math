module

public import OAI.NumberTheory.EllipticRank.Geo.Tone

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

namespace Rise
open scoped Stage Shape Classical
variable {p : Stage} (r : Rise p)

open Finset Apex

/-- Lexicographic weighting. -/
def volume (i : Fin p.e.d) := (p.e.s ^ 500)^i.val

theorem volume_pos (i : Fin p.e.d) : 0 < volume i := by grows unfold [volume]

theorem volume_decay {i m : Fin p.e.d} (lt : i < m) :
    volume m ≤ volume i * p.e.s^500 := by
  unfold volume
  rw [←pow_succ]
  exact pow_le_pow_of_le_one (by grows) (by grows) lt

abbrev Coord (p : Stage) := Fin p.e.d → ℝ

/-- Affine score on a y tile, summing over thresholds and coordinates. -/
def yScore (u : r.YID) (y : Coord p) :=
  ∑ i, ∑ t, volume i * r.yTone (u i) t (y i)

def zScore (σ : Design p) (a : r.Pass) (j : RID p) (z : Coord p) :=
  ∑ i, ∑ t, volume i * r.zTone σ i (r.state a j i) (j i) t (z i)

def xScore (σ : Design p) (a : r.Pass) (j : RID p) (x : Coord p) :=
  ∑ i, ∑ t, volume i * r.xTone σ i (r.state a j i) (j i) t (x i)

/-- Score identity for matched tiles. -/
theorem xScore_add (σ a j y z) :
    r.xScore σ a j (y+z) = r.yScore (r.assign a j) y + r.zScore σ a j z := by
  simp [xScore,xTone_add,yScore,zScore,mul_add,sum_add_distrib,assign]

@[fun_prop] theorem xScore_cont (σ a j) : Continuous (r.xScore σ a j) := by
  unfold xScore xTone
  fun_prop

@[fun_prop] theorem yScore_cont (u) : Continuous (r.yScore u) := by
  unfold yScore yTone
  fun_prop

@[fun_prop] theorem zScore_cont (σ a j) : Continuous (r.zScore σ a j) := by
  unfold zScore zTone
  fun_prop

variable {σ : Design p} {a : r.Pass} {j l : RID p} {u v : r.YID} {x y z : Coord p}

/-- Control with common prefix, allowing loss later where z
separators may differ (automaton states may diverge). -/
theorem zScore_dom {i} (pre : ∀ m, m < i → j m = l m)
    (hz : Inside r.row (r.cz σ l) z) :
    r.zScore σ a j z < r.zScore σ a l z + volume i * r.gap := by
  calc
    _ ≤ ∑ m, ∑ t, (volume m * r.zTone σ m (r.state a l m) (l m) t (z m) +
        volume i * p.e.s^500 * 2) := by
      refine sum_le_sum fun m _ => sum_le_sum fun t _ => ?_
      rcases le_or_gt m i with le|lt
      · rw [r.state_prefix a m.isLt.le (fun k h => pre k (lt_of_lt_of_le (show k < m from h) le))]
        exact (mul_le_mul_of_nonneg_left (r.zTone_dom _ _ _ (hz m)) (volume_pos m).le).trans
          (le_add_of_nonneg_right (by grows [volume_pos i]))
      · apply (mul_le_mul_of_nonneg_left (r.zTone_cost _ (r.state a l m) _ _ (hz m))
          (volume_pos m).le).trans
        rw [mul_add]
        gcongr
        exact volume_decay lt
    _ < _ := by
      simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, zScore,
        add_lt_add_iff_left]
      grows [volume_pos i]

theorem yScore_gap {i} (ne : u i ≠ v i)
    (hy : Inside ((1-p.e.margin)*r.span) (r.cy v) y) :
    volume i * r.gap ≤ r.yScore v y - r.yScore u y := by
  obtain ⟨t,h⟩ : ∃ t, ¬ (t < u i ↔ t < v i) := by
    rcases ne.lt_or_gt with l|l
    · exact ⟨_, fun e => lt_irrefl _ (e.mpr l)⟩
    · exact ⟨_, fun e => lt_irrefl _ (e.mp l)⟩
  have pos (m t) : 0 ≤ volume m * (r.yTone (v m) t (y m) - r.yTone (u m) t (y m)) :=
    mul_nonneg (volume_pos m).le (sub_nonneg.mpr (r.yTone_dom _ _ (hy m)))
  simp only [yScore, ←sum_sub_distrib, ←mul_sub]
  apply le_trans _ (single_le_sum (fun m _ => sum_nonneg fun t _ => pos m t) (mem_univ i))
  apply le_trans _ (single_le_sum (fun t _ => pos i t) (mem_univ t))
  exact mul_le_mul_of_nonneg_left (le_sub_comm.mp
    (le_sub_iff_add_le.mpr (r.yTone_gap (hy i) h))) (volume_pos i).le

/-- Hence matched tiles only, as a y-score penalty would dominate
starting at a first difference (geometry forces y index to differ there). -/
theorem select
    (hx : Inside ((1-p.e.margin)*r.side) (r.cx σ a j) x)
    (hy : Inside ((1-p.e.margin)*r.span) (r.cy u) y)
    (hz : Inside r.row (r.cz σ l) z)
    (eq : x = y+z)
    (le : r.yScore u y + r.zScore σ a l z ≤ r.xScore σ a j x) :
    j = l ∧ r.assign a j = u := by
  rw [eq,xScore_add] at le
  have both (i) : j i = l i ∧ r.assign a j i = u i := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have E : r.assign a j i = u i := by
        by_contra ne
        cash only [le,r.zScore_dom (a := a) (fun m h => (ih m h).1) hz, r.yScore_gap ne hy]
      refine ⟨?_, E⟩
      have decomp : r.cx σ a j i = r.cz σ j i + r.cy u i := by
        rw [r.cx_eq,cy,E]
        rfl
      have sum : x i = y i + z i := congrFun eq i
      have loc : |z i - r.cz σ j i| < r.row/2 := by
        cash only [hx i,hy i,sum,decomp,r.row_split,show 0 < p.e.margin by grows,
          show 0 < r.side by grows, show 0 < r.span by grows]
      have h := hz i
      unfold cz zmid row at loc h
      rw [← sub_sub] at loc h
      exact knot_unique loc h
  exact ⟨funext (fun i => (both i).1), funext (fun i => (both i).2)⟩

end Rise
end OAI.NumberTheory.EllipticRank.Geo
