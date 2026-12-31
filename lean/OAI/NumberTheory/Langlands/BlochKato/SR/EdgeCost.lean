module

public import OAI.NumberTheory.Langlands.BlochKato.SR.EdgeChoice
public import OAI.NumberTheory.Langlands.BlochKato.SR.Transfer
import OAI.NumberTheory.Langlands.Concave.MoreauEnvelope

/-! # Displacement costs for the edge estimate -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR
open Real
variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : Spectrum ι} {K : ℝ}

lemma Shot.span_move (z : Shot R K) (x y) :
    (z.st x).span ≤ (z.st y).span + 8 * dist x y := by
  have up (f : Concave z.p.D.X) :
      dist x (f.prox z.t x) ≤ dist y (f.prox z.t y) + 2 * dist x y := by
    have h := (f.lipschitz_prox z.ht).dist_le_mul y x
    rw [NNReal.coe_one,one_mul,dist_comm y x] at h
    linear_combination h + dist_triangle x y (f.prox z.t x) +
      dist_triangle y (f.prox z.t y) (f.prox z.t x)
  simp only [Station.span,Shot.st,Station.p,Station.q]
  linear_combination 2 * up z.p.D.d.h + 2 * up z.p.D.d.v

namespace Verge

def base (z : Shot R K) (M L : ℝ) := (128*M) * √(z.τ/L)

namespace Edge

variable {z : Shot R K} {A M h L P s r a : ℝ} (e : Edge z A M h L P s r a)
include e

lemma bnn : 0 ≤ base z M L :=
  mul_nonneg (mul_nonneg (by norm_num) e.mPos.le) (sqrt_nonneg _)

lemma bsq : (base z M L)^2 = (128*M)^2 * (z.τ/L) := by
  rw [base,mul_pow,sq_sqrt (div_nonneg z.τpos.le e.lPos.le)]

lemma bmax : base z M L ≤ (128*M)*M := by
  have hu : z.τ/L ≤ M := (div_le_self z.τpos.le e.lOne).trans e.time
  exact mul_le_mul_of_nonneg_left ((sqrt_le_sqrt hu).trans (sqrt_le_left e.mPos.le |>.mpr
    (by nlinarith [e.one]))) (mul_nonneg (by norm_num) e.mPos.le)

lemma cost {x f u : ℝ} (hx : x^2 ≤ 4*z.τ*f) (hu : 0 ≤ u)
    (hf : f ≤ 2*(64*M)*u^2/L) :
    4*x ≤ base z M L * u := by
  apply le_of_sq_le_sq _ (mul_nonneg e.bnn hu)
  rw [mul_pow (base ..),e.bsq]
  have ht := z.τpos
  have hl := e.lPos
  have hc : 8192*M ≤ (128*M)^2 := by nlinarith [e.one]
  linear_combination 16 * hx + 64*z.τ * hf + (z.τ*u^2/L) * hc

lemma cost' {x f} (hx : x^2 ≤ 4*z.τ*f) (hf : f ≤ (64*M)/L) :
    4*x ≤ base z M L := by
  simpa using e.cost hx zero_le_one (hf.trans
    (div_le_div_of_nonneg_right (by linarith [e.mPos]) e.lPos.le))

lemma src : (z.st (z.ax (s-a) (r+1))).span ≤ base z M L := by
  change 2 * (dist (z.ax (s-a) (r+1)) _ + dist (z.ax (s-a) (r+1)) _) ≤ _
  linear_combination (e.cost' (z.sq_p _ (r+1)) e.dh₀) / 2 + (e.cost' (z.sq_q (s-a) _) e.dv₀) / 2

lemma vertical_cost : 4*dist (z.ax s r) (z.st (z.ax s r)).q ≤ base z M L :=
  e.cost' (z.sq_q ..) e.dv

lemma dst : (z.st (z.ax s r)).span ≤ base z M L * P^18 := by
  have v := e.vertical_cost.trans (le_mul_of_one_le_right e.bnn
    (one_le_pow₀ e.pOne : 1 ≤ P^18))
  have u := e.cost (z.sq_p s r) (u := P^18) (by positivity) (by rw [← pow_mul]; exact e.dh)
  change 2 * (dist (z.ax s r) _ + dist (z.ax s r) _) ≤ _
  linear_combination u/2 + v/2

lemma save :
    2 * dist (z.ax s r) (z.st (z.ax s r)).q * (z.st (z.ax s r)).span ≤
      (base z M L * P^9)^2 :=
  calc
    _ ≤ base z M L * (base z M L * P^18) := mul_le_mul
      (by linarith only [e.vertical_cost,e.bnn]) e.dst (Station.span_nn _) e.bnn
    _ = _ := by ring

lemma cross :
    (z.st (z.ax s r)).span * (base z M L + base z M L * P^9)/z.τ ≤
      2*(128*M)^2*P^28/L := by
  rw [div_le_iff₀ z.τpos]
  calc
    _ ≤ base z M L * P^18 * (base z M L * P^9 + base z M L * P^9) :=
      mul_le_mul e.dst
        (add_le_add (le_mul_of_one_le_right e.bnn (one_le_pow₀ e.pOne)) le_rfl)
        (add_nonneg e.bnn (mul_nonneg e.bnn (pow_nonneg e.pPos.le _)))
        (mul_nonneg e.bnn (by positivity))
    _ ≤ 2*(base z M L)^2 * P^28 := by
      linear_combination
        2*(base z M L)^2 * (pow_le_pow_right₀ e.pOne (by decide : 27 ≤ 28))
    _ = _ := by rw [e.bsq]; ring

lemma long : A ≤ a := by linarith [e.horizontal.1,e.source.2,e.pos]
lemma ann : 0 ≤ a := by linarith [e.big,e.long]
lemma short : a ≤ (A+1)*L := by
  rw [e.len]
  nlinarith [e.source.1,e.horizontal.2,e.big,e.pos]

end Edge

def cap (A M : ℝ) := ((128*M)*M)*(2 + 2^18) + 16*(A+1)

namespace Edge
variable {z : Shot R K} {A M h L P s r a : ℝ} (e : Edge z A M h L P s r a)
include e

lemma vol_bound : L ≤ 8*vol (h/4) := by
  unfold vol
  linarith [add_one_le_exp (h/4/2),e.len]

lemma one_vol : 1 ≤ vol (h/4) := one_le_exp (by linarith [e.pos])

lemma cap_large : 16*(A+1) ≤ cap A M := by
  have := e.mPos
  exact le_add_of_nonneg_left (by positivity)

lemma size : a ≤ vol (h/4)*cap A M := by
  calc
    _ ≤ (A+1)*(8*vol (h/4)) :=
      e.short.trans (mul_le_mul_of_nonneg_left e.vol_bound (by linarith [e.big]))
    _ ≤ _ := by
      rw [← mul_assoc,mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith [e.cap_large,e.big])
        (zero_le_one.trans e.one_vol)

lemma pSmall (hh : 1 ≤ h) : P ≤ 2 := by
  have hfour : P^4 ≤ 2^4 := by
    apply le_of_mul_le_mul_right _ (show 0 < h/2 by linarith)
    rw [e.pLen,e.len]
    linarith
  exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by norm_num) hfour

variable [Nonempty ι]

lemma small :
    base z M L + (z.st (z.ax s r)).span ≤ cap A M := by
  have nn : 0 ≤ (128*M)*M := e.bnn.trans e.bmax
  unfold cap
  rcases le_total 1 h with hh|hh
  · have up := e.dst.trans
      (mul_le_mul e.bmax (pow_le_pow_left₀ e.pPos.le (e.pSmall hh) _) (by positivity) nn)
    linarith only [up,e.bmax,e.big,nn]
  · have dist' : dist (z.ax s r) (z.ax (s-a) (r+1)) ≤ a := by
      apply le_of_sq_le_sq _ e.ann
      rw [z.ax_dist]
      nlinarith [show 1 ≤ a by linarith [e.long,e.big]]
    have short' : a ≤ (A+1)*2 :=
      e.short.trans (mul_le_mul_of_nonneg_left (by linarith [e.len]) (by linarith [e.big]))
    linarith only [z.span_move (z.ax s r) (z.ax (s-a) (r+1)),
      dist',short',e.src,e.bmax,nn]

lemma terms :
    Terms (z.st (z.ax (s-a) (r+1))) (z.st (z.ax s r)) (vol (h/4))
      (base z M L) (z.st (z.ax s r)).span (base z M L * P^9)
      (vol (h/4) * cap A M) where
  scale := e.one_vol
  src := e.src
  dst := le_rfl
  mpos := mul_nonneg e.bnn (pow_nonneg e.pPos.le _)
  saving := e.save
  space := le_trans (by linarith [e.long,e.big]) e.size
  size := mul_le_mul_of_nonneg_left e.small (zero_le_one.trans e.one_vol)
  aspect := le_rfl
  ratio := le_mul_of_one_le_left z.ht.le e.one_vol

end Edge
end Verge
end OAI.NumberTheory.Langlands.BlochKato.SR
