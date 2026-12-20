module

public import OAI.NumberTheory.BSD.RADCOM.C12.Line.HN
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.Poincare

/-! # Theta heights -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.LineAction.Ex
open CategoryTheory AG

variable {W : Coh} [W.Metric] [W.Strict] {X : Space KB}
  {F : W.LineAction X} (h : F.Ex) (h0 : W.Neutral (F.obj 0))

include h0

omit [W.Metric] [W.Strict] in
theorem gain_zero (l) : gain (fun k => W.d (F.obj k)) 0 l = W.d (F.obj l) := by
  rw [gain, zero_add, h0.eq, sub_zero]

include h

theorem d_sub {l m} (hl : l ∈ pencilSpan X) (hm : m ∈ pencilSpan X) :
    W.d (F.obj (l-m)) = W.d (F.obj l) - W.d (F.obj m) := by
  simpa only [gain_zero h0] using h.pencilDegree.gain_sub 0 hl hm

theorem d_nsmul {l} (hl : l ∈ pencilSpan X) (n : ℕ) :
    W.d (F.obj (n • l)) = n * W.d (F.obj l) := by
  simpa only [gain_zero h0, nsmul_eq_mul] using h.pencilDegree.gain_nsmul 0 hl n

theorem d_zsmul {l} (hl : l ∈ pencilSpan X) (n : ℤ) :
    W.d (F.obj (n • l)) = n * W.d (F.obj l) := by
  simpa only [gain_zero h0, zsmul_eq_mul] using h.pencilDegree.gain_zsmul 0 hl n

theorem d_nonneg {l : AG.Line X} (p : l.HasPencil) : 0 ≤ W.d (F.obj l) := by
  rw [← gain_zero h0]
  exact h.pencilDegree.gain_nonneg 0 p

theorem d_theta_nonneg {E : Curve} (x : X ⟶ E.X KB) :
    0 ≤ W.d (F.obj ((E.theta KB).pull x)) := by
  rw [← gain_zero h0]
  exact h.pencilDegree.theta_nonneg 0 x

theorem d_theta_para [CubeLaw] (E : Curve) [E.Smooth KB] :
    C11.Para (fun x : X ⟶ E.X KB => W.d (F.obj ((E.theta KB).pull x))) := by
  have t := h.pencilDegree.gain_para 0 (fun x => (E.theta KB).pull x) theta_mem_pencilSpan
    (fun x y => by simp only [Line.pic_pull]; exact E.parallelogram x y)
  simpa only [gain_zero h0] using t

end OAI.NumberTheory.BSD.RADCOM.Coh.LineAction.Ex
