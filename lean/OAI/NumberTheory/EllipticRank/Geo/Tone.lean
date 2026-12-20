module

public import OAI.NumberTheory.EllipticRank.Geo.Tiles

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

namespace Rise
open scoped Stage Shape Classical
variable {p : Stage} (r : Rise p)

open Apex Finset

def ysep (t : Fin r.T) := r.ymid t + r.span/2

/-- For fixed automaton state, threshold on assigned y index
pulls back to a threshold on z, with a separating location in z-coordinate. -/
theorem zsep_exists (σ : Design p) (i : Fin p.e.d) (s : ℕ) (t : Fin r.T) :
    ∃ b : ℝ, |b| ≤ 1 ∧ ∀ k : Fin p.K,
      (t < r.send i s k → b ≤ r.zmid σ i k - r.row/2) ∧
      (¬ t < r.send i s k → r.zmid σ i k + r.row/2 ≤ b) := by
  let M : Finset (Fin p.K) := {k | ¬ t < r.send i s k}
  have mem (k) : k ∈ M ↔ ¬ t < r.send i s k := by simp only [M,mem_filter,mem_univ,true_and]
  have bounds (k) := r.zmid_bound σ i k
  by_cases h : M.Nonempty
  · let m := M.max' h
    have hm : ¬ t < r.send i s m := (mem m).mp (M.max'_mem h)
    refine ⟨r.zmid σ i m + r.row/2,
      by cash only [bounds m,r.h_rule,show 0 < r.row by grows], fun k => ⟨?_,?_⟩⟩
    · intro pos
      have : m < k := lt_of_not_ge (fun le => hm (pos.trans_le (r.send_mono _ _ le)))
      cash only [knot_gap (w := r.zone) (by grows) this] unfold [zmid,row]
    · intro neg
      have : k ≤ m := M.le_max' k ((mem k).mpr neg)
      cash only [knot_mono (w := r.zone) (by grows) this] unfold [zmid]
  · refine ⟨-1, by norm_num, fun k => ⟨fun _ => ?_, fun neg => ?_⟩⟩
    · cash only [bounds k,r.h_rule]
    · exact (h ⟨k,(mem k).mpr neg⟩).elim

def zsep (σ i s t) := (r.zsep_exists σ i s t).choose

def gap := p.e.margin*r.span/2

@[scoped lcash_rule lhs] theorem gap_eq : r.gap = p.e.margin*r.span/2 := rfl

/-- Affine branch of positive-part about y separator. -/
def yTone (u t : Fin r.T) (y : ℝ) := yn (t < u) * (y - r.ysep t)

/-- Corresponding branch on z, with same slope for matched intervals. -/
def zTone (σ : Design p) (i : Fin p.e.d) (s : ℕ) (k : Fin p.K) (t : Fin r.T) (z : ℝ) :=
  yn (t < r.send i s k) * (z - r.zsep σ i s t)

def xTone (σ : Design p) (i : Fin p.e.d) (s : ℕ) (k : Fin p.K) (t : Fin r.T) (x : ℝ) :=
  yn (t < r.send i s k) * (x - (r.ysep t + r.zsep σ i s t))

theorem xTone_add (σ i s k t y z) :
    r.xTone σ i s k t (y+z) = r.yTone (r.send i s k) t y + r.zTone σ i s k t z := by
  unfold xTone yTone zTone; ring

variable {σ : Design p} {i : Fin p.e.d} {s : ℕ} {k l : Fin p.K}
  {u v t : Fin r.T} {y z : ℝ}

theorem zTone_dom (s k t) (h : |z - r.zmid σ i l| ≤ r.row/2) :
    r.zTone σ i s k t z ≤ r.zTone σ i s l t z := by
  obtain ⟨a,b⟩ := (r.zsep_exists σ i s t).choose_spec.2 l
  unfold zTone yn zsep
  split_ifs <;> first | exact le_rfl | cash only [a ‹_›,h] | cash only [b ‹_›,h]

theorem zTone_cost (s s' k t) (h : |z - r.zmid σ i l| ≤ r.row/2) :
    r.zTone σ i s k t z ≤ r.zTone σ i s' l t z + 2 := by
  have e : r.zTone σ i s k t z ≤ yn (t < r.send i s k) * (z-r.zsep σ i s' t) + 2 := by
    unfold zTone zsep yn
    split_ifs <;>
      cash only [(r.zsep_exists σ i s t).choose_spec.1,(r.zsep_exists σ i s' t).choose_spec.1]
  apply e.trans
  obtain ⟨a,b⟩ := (r.zsep_exists σ i s' t).choose_spec.2 l
  unfold zTone yn zsep
  split_ifs <;> first | exact le_rfl | cash only [a ‹_›,h] | cash only [b ‹_›,h]

theorem yTone_gap (h : |y-r.ymid v| ≤ (1-p.e.margin)*r.span/2)
    (ne : ¬ (t < u ↔ t < v)) :
    r.yTone u t y + r.gap ≤ r.yTone v t y := by
  unfold yTone yn ysep gap
  by_cases p : t < v
  · have : ¬ t < u := by tauto
    rw [ite_eq_left p, ite_eq_right this]
    have e : r.ymid t + r.span ≤ r.ymid v := by
      rw [← r.field_div]
      exact knot_gap (by grows) p
    cash only [h,e]
  · have : t < u := by tauto
    rw [ite_eq_right p, ite_eq_left this]
    have e : r.ymid v ≤ r.ymid t := knot_mono (by grows) (not_lt.mp p)
    cash only [h,e]

theorem yTone_dom (u t) (h : |y-r.ymid v| ≤ (1-p.e.margin)*r.span/2) :
    r.yTone u t y ≤ r.yTone v t y := by
  by_cases ne : t < u ↔ t < v
  · unfold yTone
    rw [ne]
  · exact (le_add_of_nonneg_right (by grows)).trans (r.yTone_gap h ne)

end Rise
end OAI.NumberTheory.EllipticRank.Geo
