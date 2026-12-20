module

public import OAI.NumberTheory.EllipticRank.Geo.Pitch

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

namespace Shape

open Hue
open scoped Stage
variable {p : Stage} (s : Shape p)

def drift := p.path (s.n red) + p.path (s.n blue) - p.path p.w

/-- Leading interaction. -/
def pair := 2 * p.path p.w * p.path p.marker +
  2 * s.drift * p.path (s.n mark)

theorem pair_nonneg : 0 ≤ s.pair := by
  have dm : p.path (s.n mark) ≤ p.path p.marker :=
    mul_le_mul_of_nonneg_right s.mark_bound p.chip_pos.le
  unfold pair drift
  cash only [dm,p.path_nn (s.n red),p.path_nn (s.n blue),p.path_nn (s.n mark),p.path_nn p.w]

@[scoped lcash_rule lhs] theorem pair_hi :
    s.pair ≤ 1000/p.N^180 ∧ 0 ≤ s.pair := by
  refine ⟨?_,s.pair_nonneg⟩
  unfold pair drift; grows

namespace Cal

def dx := p.x (s.n red) + p.x (s.n blue) - p.ox
def dy := p.y (s.n red) + p.y (s.n blue) - p.oy

theorem identity (h₀ : s.n fog = 0) :
    s.defect - (s.pair + 1/p.N^186) =
      (dx s * dy s - p.x (s.n red) * p.y (s.n red) -
        p.x (s.n blue) * p.y (s.n blue)) +
      (dx s * p.y (s.n mark) - s.drift * p.path (s.n mark)) +
      (dy s * p.x (s.n mark) - s.drift * p.path (s.n mark)) := by
  simp only [defect,P,B,Hue.sum,Function.comp_apply,h₀,Stage.x_zero,Stage.y_zero,
    dx,dy,pair,Stage.oy,Stage.bias]
  linear_combination -p.collision (s.n red) - p.collision (s.n blue) - p.collision (s.n mark)

theorem low :
    |dx s * dy s - p.x (s.n red) * p.y (s.n red) -
      p.x (s.n blue) * p.y (s.n blue)| ≤ 1/p.N^198 := by
  have a : |dx s| ≤ 10000/p.N^100 := by unfold dx; grows
  have b : |dy s| ≤ 10000/p.N^100 := by unfold dy; grows
  grows [a,b]

theorem drift_le : |s.drift| ≤ 1/p.N^99 := by unfold drift; grows

theorem width (i) : s.n i ≤ p.spec := (s.le i).trans (p.full_hi i)

theorem dx_close : |dx s - s.drift| ≤ 1/p.N^109 := by
  unfold dx drift
  rw [sub_sub_sub_comm, add_sub_add_comm]
  grows [p.x_close _ (width s red),p.x_close _ (width s blue),p.ox_small]

theorem err_x :
    |dx s * p.y (s.n mark) - s.drift * p.path (s.n mark)| ≤ 1/p.N^188 := by
  rw [← sub_add_sub_cancel _ (s.drift * p.y (s.n mark)),← sub_mul,←mul_sub]
  grows [dx_close s, drift_le s, p.y_close _ (width s mark)]

theorem dy_close : |dy s - s.drift| ≤ 1/p.N^109 := by
  unfold dy drift
  rw [sub_sub_sub_comm, add_sub_add_comm]
  grows [p.y_close _ (width s red),p.y_close _ (width s blue),p.oy_small]

theorem err_y :
    |dy s * p.x (s.n mark) - s.drift * p.path (s.n mark)| ≤ 1/p.N^188 := by
  rw [← sub_add_sub_cancel _ (s.drift * p.x (s.n mark)),← sub_mul,←mul_sub]
  grows [dy_close s, drift_le s, p.x_close _ (width s mark)]

/-- Clear defect calibrated to `pair` plus a small positive offset. -/
theorem estimate (h₀ : s.n fog = 0) :
    |s.defect - (s.pair + 1/p.N^186)| ≤ 1/p.N^187 := by
  rw [identity s h₀]
  grows [low s,err_x s,err_y s]

end Cal

theorem clear_close (h₀ : s.n fog = 0) :
    |s.defect - s.pair| ≤ 2/p.N^186 ∧ s.pair ≤ s.defect := by
  have h : 1/p.N^187 ≤ 1/p.N^186 := by grows
  constructor <;> cash only [h,Cal.estimate s h₀]

theorem clear_bound (h₀ : s.n fog = 0) :
    0 ≤ s.defect ∧ s.defect ≤ 2000/p.N^180 := by
  have h := s.clear_close h₀
  constructor
  · exact s.pair_nonneg.trans h.2
  · have hl : 2/p.N^186 ≤ 1000/p.N^180 := by grows
    cash only [hl,h.1,s.pair_hi]

theorem nonneg : 0 ≤ s.defect := by
  rw [s.fog_move.defect_eq s.erase_fog]
  exact add_nonneg (add_nonneg ((s.erase fog).clear_bound s.erase_fog).1
    (mul_nonneg (p.y_nn _) (sub_nonneg.mpr (s.erase fog).P_ge)))
    (mul_nonneg (p.x_nn _) (sub_nonneg.mpr (s.erase fog).B_le))

theorem clear_dial (h₀ : s.n fog = 0) :
    |s.P - 2| ≤ 1000/p.N^80 ∧ |2 - s.B| ≤ 1000/p.N^80 := by
  rw [P,B,add_sub_cancel_left,sub_sub_cancel]
  simp only [Hue.sum,Function.comp_apply,h₀,Stage.x_zero,Stage.y_zero,add_zero]
  constructor <;> grows

@[scoped lcash_rule lhs] theorem defect_rule :
    s.defect ≤ 1/p.N^139 ∧ 0 ≤ s.defect := by
  refine ⟨?_,s.nonneg⟩
  rw [s.fog_move.defect_eq s.erase_fog]
  grows [(s.erase fog).clear_bound s.erase_fog,(s.erase fog).clear_dial s.erase_fog]

end Shape
end OAI.NumberTheory.EllipticRank.Geo
