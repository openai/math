module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Collision.Global

/-! Estimates from the shape of the columns. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Real
namespace BSD.P2.Collision
open scoped Classical

def tax (h : ℝ) := 20 * log h + 100

namespace Outline
variable {F : Level} {v : IPlace F} {h : ℝ} {c : Columns F} (hh : 8 ≤ h) (o : Outline v h c)
include hh o

lemma near : (ag F v).av (c.y - c.x) ≤ exp (-h) := by
  rw [(ag F v).av.map_sub,c.difference,one_div,map_inv₀,map_mul,exp_neg]
  refine inv_anti₀ (exp_pos _) ?_
  have hm : 2 ≤ (ag F v).av c.m :=
    (show 2 ≤ (h:ℝ)^6 from by exact le_trans (by norm_num : (2:ℝ) ≤ 8^6) (by gcongr)).trans
      (o.m_win v).1
  exact le_trans (by linarith)
    (mul_le_mul hm o.t_win.1 (by positivity) ((ag F v).av.nonneg _))

lemma x_small (w : IPlace F) : (ag F w).av c.x ≤ 2 := by
  by_cases hw : w = v
  · subst w
    exact o.x_win.2.trans (by
      linarith [inv_le_one_of_one_le₀ (one_le_pow₀ (n := 5) (show 1 ≤ h by linarith))])
  · exact (o.x_far w hw).trans (by field_simp;linarith)

lemma x_ne : c.x ≠ 0 := (ag F v).av.pos_iff.mp ((show 0 < 1 - (h^5)⁻¹ from by
    rw [sub_pos]; field_simp; exact one_lt_pow₀ (by linarith) (by decide)).trans_le o.x_win.1)

lemma y_far (w : IPlace F) (hw : w ≠ v) : h ≤ (ag F w).av c.y := by
  let G := ag F w
  have lower : 2*h ≤ G.av (c.x - c.y) := by
    rw [c.difference,map_div₀,map_one,map_mul,
      le_div_iff₀ (mul_pos (G.av.pos c.m_ne) (G.av.pos c.t_ne))]
    have : 2*h*(2*h^6*(h^30)⁻¹) ≤ 1 := by
      field_simp
      exact (show (2:ℝ)^2 ≤ 8^23 by norm_num).trans (by gcongr)
    apply le_trans _ this
    have := G.av.nonneg c.t
    gcongr
    · exact (o.m_win w).2
    · exact o.t_far w hw
  rw [sub_eq_add_neg] at lower
  have hx := lower.trans (G.av.add_le ..)
  rw [AbsoluteValue.map_neg] at hx
  linarith [show G.av c.x ≤ 2 from o.x_small hh w]

lemma separation : (ag F v).av (c.y-c.x)⁻¹ ≤ exp (h + 6 * log h + 2) := by
  rw [map_inv₀,(ag F v).av.map_sub,c.difference,one_div,map_inv₀,inv_inv,map_mul]
  refine (mul_le_mul (o.m_win v).2 o.t_win.2 ((ag F v).av.nonneg _) (by positivity)).trans ?_
  rw [exp_add,exp_add,show (6:ℝ) = ((6:ℕ):ℝ) by norm_num,exp_nat_mul,exp_log (by positivity)]
  calc
    _ = exp h * h^6 * (2*2) := by ring
    _ ≤ _ := by
      gcongr
      rw [show (2:ℝ) = 1+1 by norm_num,exp_add]
      gcongr <;> exact add_one_le_exp 1

lemma fee (w : IPlace F) (k l : ℕ) :
    (ag F w).Fits (c.both k l)
      (((k:ℝ)+l)*tax h + if w = v then l*h else 0) := by
  let G := ag F w
  have one : G.H = 1 := gauge_infinite _
  let d := if w = v then h else 0
  have hd : 0 ≤ d := by unfold d; split <;> positivity
  have he : (1:ℝ) ≤ exp d := one_le_exp hd
  have h₁ := o.m_win w
  have h₂ : G.av c.t ≤ 2*exp d := by
    by_cases hw : w = v
    · subst w; simpa [d] using o.t_win.2
    · exact (o.t_far w hw).trans (by linarith [inv_le_one_of_one_le₀ (one_le_pow₀ (n := 30) (show 1 ≤ h by linarith))])
  have h₃ : G.av c.r ≤ 4*h^6 := by
    rw [show c.r = c.x * c.m by rw [Columns.x,div_mul_cancel₀ _ c.m_ne],map_mul]
    exact (mul_le_mul (o.x_small hh w) h₁.2 (G.av.nonneg _) (by norm_num)).trans (by linarith)
  have h₄ : G.av c.s ≤ 5*exp d := by
    have e : c.s = c.x * c.t + -(c.m)⁻¹ := by
      rw [Columns.x]
      field_simp [c.m_ne]
      linear_combination -c.det
    rw [e]
    refine (G.av.add_le ..).trans ?_
    rw [map_mul,AbsoluteValue.map_neg,map_inv₀]
    have mm : (G.av c.m)⁻¹ ≤ 1 := inv_le_one_of_one_le₀
      ((one_le_pow₀ (show 1 ≤ h by linarith)).trans h₁.1)
    linarith [mul_le_mul (show G.av c.x ≤ 2 from o.x_small hh w)
      h₂ (G.av.nonneg _) (by norm_num)]
  have loose : 5*h^6 ≤ exp (tax h - 1) := by
    rw [← exp_log (by positivity : 0 < 5*h^6), log_mul (by norm_num) (by positivity),
      log_pow,exp_le_exp,tax]
    push_cast
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<5),log_nonneg (show 1 ≤ h by linarith)]
  have lin (r m) (t : ℝ) (hr : G.av r ≤ exp t) (hm : G.av m ≤ exp t) :
      G.Fits (Columns.lin r m) (t+1) := by
    rw [← one]
    exact (G.C_fit hr).sub (by simpa using (G.C_fit hm).mul G.X_fit)
  have lx := lin c.r c.m (tax h-1)
    (by linarith [show 0 ≤ h^6 by positivity]) ((show G.av c.m ≤ 2*h^6 from h₁.2).trans
      (by linarith [show 0 ≤ h^6 by positivity]))
  have slack : 5 * exp d ≤ exp (tax h-1+d) := by
    rw [exp_add]
    gcongr
    linarith [one_le_pow₀ (n := 6) (show 1 ≤ h by linarith)]
  have ly := lin c.s c.t _ (h₄.trans slack) (by linarith)
  refine ((lx.pow k).mul (ly.pow l)).mono ?_
  unfold d
  split <;> apply le_of_eq <;> ring

end Outline
end BSD.P2.Collision

end OAI.NumberTheory.BirchSwinnertonDyer
