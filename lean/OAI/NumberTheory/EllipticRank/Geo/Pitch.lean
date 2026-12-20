module

public import OAI.NumberTheory.EllipticRank.Geo.Chip

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

namespace Shape

open Hue
open scoped Stage
variable {p : Stage} (s : Shape p)

/-- Relative nominal level. -/
def P : ℝ := 2 + (Hue.sum (p.x ∘ s.n) - p.ox)

/-- Relative state width. -/
def B : ℝ := 2 - (Hue.sum (p.y ∘ s.n) - p.oy)

/-- Measured against reciprocity after subtracting one. -/
def defect : ℝ := 1 - (s.P - 1) * (s.B - 1)

theorem P_tight : |s.P - 2| ≤ 1/p.N^59 := by
  rw [P,add_sub_cancel_left]
  dsimp [Hue.sum]; grows

theorem B_tight : |s.B - 2| ≤ 1/p.N^59 := by
  rw [B,sub_right_comm,sub_self,zero_sub,abs_neg]
  dsimp [Hue.sum]; grows

@[scoped lcash_rule] theorem P_rule :
    (3:ℝ)/2 ≤ s.P ∧ s.P ≤ 5/2 := by
  have h : |s.P - 2| ≤ 1/2 := s.P_tight.trans (by grows)
  constructor <;> cash

@[scoped lcash_rule] theorem B_rule :
    (3:ℝ)/2 ≤ s.B ∧ s.B ≤ 5/2 := by
  have h : |s.B - 2| ≤ 1/2 := s.B_tight.trans (by grows)
  constructor <;> cash

theorem P_pos : 0 < s.P := by grows
theorem B_pos : 0 < s.B := by grows

theorem P_rise : 2 + 20*p.path p.cat ≤ s.P := by
  obtain ⟨i,_,hi⟩ := s.hit
  have hw : (p.w : ℝ) ≤ s.n i := by rw [hi]; exact_mod_cast p.full_lo i
  have hw' : p.path p.w ≤ p.x (s.n i) :=
    (mul_le_mul_of_nonneg_right hw p.chip_pos.le).trans (p.x_lo _)
  unfold P; rw [Stage.ox]
  have hn (i) := p.x_nn (s.n i)
  cases i <;> dsimp [Hue.sum] <;> cash only [hw',hn red,hn blue,hn mark,hn fog]

theorem P_ge : 2 ≤ s.P :=
  (le_add_of_nonneg_right (by grows)).trans s.P_rise

theorem B_le : s.B ≤ 2 := by
  obtain ⟨i,_,hi⟩ := s.hit
  have hw : (p.w : ℝ) ≤ s.n i := by rw [hi]; exact_mod_cast p.full_lo i
  have hw' : p.path p.w ≤ p.path (s.n i) := mul_le_mul_of_nonneg_right hw p.chip_pos.le
  have hx : |p.y (s.n i) - p.path (s.n i)| ≤ p.path p.cat :=
    (p.y_close _ ((s.le i).trans (p.full_hi i))).trans (by grows)
  have ho : p.oy ≤ p.y (s.n i) := by
    apply p.oy_le.trans
    rw [Stage.ox]
    cash only [hx,hw']
  unfold B
  have hn (i) := p.y_nn (s.n i)
  cases i <;> dsimp [Hue.sum] <;> cash only [ho,hn red,hn blue,hn mark,hn fog]

variable {s t : Shape p} {i : Hue} {k : ℕ}

theorem Move.P_eq (h : s.Move t i k) :
    t.P = s.P + p.q (s.n i) * p.x k := by
  have hd : (p.x ∘ t.n) i = (p.x ∘ s.n) i + p.q (s.n i) * p.x k := by
    simpa [h.on] using p.x_add (s.n i) k
  unfold P
  rw [Hue.bump (g:=p.x ∘ t.n) (f:=p.x ∘ s.n)
    (fun j hj => congrArg p.x (h.off j hj)) hd]
  ring

theorem Move.B_eq (h : s.Move t i k) :
    t.B = s.B - (p.q (s.n i))⁻¹ * p.y k := by
  have hd : (p.y ∘ t.n) i = (p.y ∘ s.n) i + (p.q (s.n i))⁻¹ * p.y k := by
    simpa [h.on] using p.y_add (s.n i) k
  unfold B
  rw [Hue.bump (g:=p.y ∘ t.n) (f:=p.y ∘ s.n)
    (fun j hj => congrArg p.y (h.off j hj)) hd]
  ring

theorem Move.P_le (h : s.Move t i k) : s.P ≤ t.P := by rw [h.P_eq]; exact le_add_of_nonneg_right (by grows)
theorem Move.B_le (h : s.Move t i k) : t.B ≤ s.B := by rw [h.B_eq]; exact sub_le_self _ (by grows)

/-- Defect increment from a zero input. -/
theorem Move.defect_eq (h : s.Move t i k) (h₀ : s.n i = 0) :
    t.defect = s.defect + p.y k * (s.P-2) + p.x k * (2-s.B) := by
  unfold defect
  rw [h.P_eq,h.B_eq,h₀,p.q_zero,inv_one]
  linear_combination -p.collision k

theorem erase_move (hi : s.n i < p.full i) : (s.erase i).Move s i (s.n i) where
  off j h := (s.erase_off i j h).symm
  on := by rw [erase_self s i hi,zero_add]

/-- Exact defect identity for any positive step. -/
theorem Move.reciprocity (h : s.Move t i k) :
    t.P * s.B - p.q k * s.P * t.B = p.x k * (s.erase i).defect := by
  rcases Nat.eq_zero_or_pos k with hk|hk
  · subst k; rw [h.zero,p.q_zero,p.x_zero]; ring
  have he := erase_move (h.lt hk)
  rw [h.P_eq,h.B_eq,he.P_eq,he.B_eq,erase_self s i (h.lt hk),p.q_zero,
    p.y_eq,p.y_eq,Stage.x,Stage.x,defect]
  field_simp [ne_of_gt (p.q_pos _)]
  ring

end Shape
end OAI.NumberTheory.EllipticRank.Geo
