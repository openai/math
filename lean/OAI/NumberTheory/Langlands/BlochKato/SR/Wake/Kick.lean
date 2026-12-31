module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Cruise
public import OAI.NumberTheory.Langlands.BlochKato.SR.Dive

/-!
# Transfer kick for witness

SR §47. At bounded-loss cruises, the horizontal envelope at higher
precision (and more time) dominates that at lower precision, up to a
bounded loss.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR.Wake

open Analysis.Langlands
open Real Filter
open scoped RealInnerProductSpace

variable {D : Deck}

def t (k n : ℝ) := exp (-k*n)
def u (k n : ℝ) := exp ((30-k)*n)
def s (n : ℝ) := -300*n
def r (n : ℝ) := -(100*n) - 1
def gap (k n : ℝ) := (4*k - 300)*n
def x (n : ℝ) := 100*n

lemma tpos (k n : ℝ) : 0 < t k n := exp_pos _
lemma upos (k n : ℝ) : 0 < u k n := exp_pos _
lemma volx (n : ℝ) : vol (x n) = exp (50*n) := by unfold vol x; ring_nf

structure Kick (k : ℝ) (i j : ℝ → Station D) : Prop where
  hk : 200 ≤ k
  src : Station.Cruises i (-k) (-k)
  dst : Station.Cruises j (30-k) (-k)
  a (n) : (j n).a = u k n
  b (n) : (j n).b = t k n
  surplus : Grows (fun n => (j n).S) 2

namespace Kick
variable {k : ℝ} {i j : ℝ → Station D}

def m (z : Station D) := √(2 * dist z.x z.q * z.span)
def err (k n : ℝ) (p q : Station D) :=
  gap k n * √(2 * q.S) + vol (x n)/q.a * (q.span * (p.span + m q))

lemma sq_nn (z : Station D) : 0 ≤ 2 * dist z.x z.q * z.span :=
  mul_nonneg (by positivity) z.span_nn

lemma grows_err (h : Kick k i j) :
    Grows (fun n => err k n (i n) (j n)) 44 := by
  have head := (Grows.arg.scale_left (4*k - 300)).mul
    ((h.surplus.scale_left 2).root (fun n => mul_nonneg (by norm_num) (j n).S_nonneg))
  have gm := ((h.dst.vert.2.scale_left 2).mul h.dst.span).root (fun n => sq_nn _)
  have tail := (Grows.e (20+k)).mul (h.dst.span.mul (h.src.span.add gm))
  have low := (head.add tail).mono (b := 44) (by
    rcases max_choice ((-k+1)/2) (((-k+1)/2 + (30-k+1)/2)/2) with e|e <;> rw [e] <;>
      exact max_le (by norm_num) (by linarith))
  apply low.congr
  refine Eventually.of_forall fun n => ?_
  have e : vol (x n)/(j n).a = exp ((20+k)*n) := by
    rw [volx,h.a,u,← exp_sub]; ring_nf
  rw [err,e]; rfl

lemma terms (h : Kick k i j) :
    ∀ᶠ n in atTop, Terms (i n) (j n) (vol (x n)) (i n).span (j n).span (m (j n)) (gap k n) := by
  have van := ((Grows.e 50).mul (h.src.span.add h.dst.span)).bound (b := 0) (by
    rw [max_eq_right (by linarith)]; linarith [h.hk])
  filter_upwards [eventually_ge_atTop 1, van] with n hn hvan
  have enough : 1 ≤ gap k n := one_le_mul_of_one_le_of_one_le (by linarith [h.hk]) hn
  rw [volx]
  refine ⟨one_le_exp (by linarith), le_rfl, le_rfl, sqrt_nonneg _, ?_, enough, ?_, ?_, ?_⟩
  · exact (sq_sqrt (sq_nn _)).ge
  · rw [zero_mul,exp_zero] at hvan; exact hvan.trans enough
  · rw [h.a,h.b,t,u,exp_le_exp]; linarith
  · rw [h.a,h.b,t,u,← exp_add,exp_le_exp]; linarith

end Kick

variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : Spectrum ι}

def residue (w : D.X → R.M.Space) (f : Age R.G) (z : Station D) (n : ℝ) :=
  Age.H (f.slide (x n)) * z.v - ⟪R.M.vec (f.slide (x n)), w z.z⟫

lemma rate_eq (w : D.X → R.M.Space) (f : Age R.G) (z : Station D) (n : ℝ) :
    R.rate w (f.slide (x n)) z = Age.V (f.slide (x n)) * z.h + residue w f z n := by
  unfold Spectrum.rate residue
  ring

lemma grows_residue {w : D.X → R.M.Space} {i : ℝ → Station D} {a b : ℝ}
    (hw : HS.Trace D.d w 0) (h : Station.Cruises i a b) (f : Age R.G) :
    Grows (fun n => residue w f (i n) n) 1 := by
  unfold residue
  apply Grows.minus
  · simp_rw [slide_H, volx, ← exp_neg, ← neg_mul]
    exact (((Grows.e (-50)).scale _).mul h.vert.1).mono (by norm_num)
  · apply ((h.field hw).scale_left ‖R.M.vec f‖).cover
    refine Eventually.of_forall fun n => ?_
    exact (abs_real_inner_le_norm ..).trans_eq (by rw [slide_norm])

variable [Nonempty ι] {G : Ground} {p : Ports ι G} {w : p.D.X → R.M.Space}
  {k K : ℝ} {i j : ℝ → Station p.D}

lemma kick (h : Kick k i j) (hK : 0 ≤ K) (hb : p.Bright K w) {y : ℝ → G.X}
    (hi : ∀ n, (i n).x = p.ax (y n) (s n - gap k n) (r n + 1))
    (hj : ∀ n, (j n).x = p.ax (y n) (s n) (r n)) :
    ∀ᶠ n in atTop, (i n).h ≤ (j n).h + 1 := by
  have hw : HS.Trace p.D.d w 0 := by obtain ⟨_,_,hw⟩ := hb; exact hw.1
  obtain ⟨d⟩ := dive R hK 0
  have slow := (((h.grows_err.scale_left d.C).add
    ((grows_residue hw h.dst d.f).minus (grows_residue hw h.src d.f))).div_const
      (Age.V d.f)).bound (b := 50) (by norm_num)
  have near : Tendsto (fun n => exp (-gap k n)) atTop (nhds 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_id.const_mul_atTop (by linarith [h.hk] : 0 < 4*k - 300)))
  filter_upwards [eventually_ge_atTop 0, h.terms, near.eventually (gt_mem_nhds d.pos), slow]
    with n hn ht hnear herr
  have p1 := d.transfer (by linarith [ht.space])
    (by rwa [sub_zero,abs_of_pos (exp_pos _)])
    (by unfold s r x; linarith) hb (hi n) (hj n) ht le_rfl
  rw [rate_eq,rate_eq,slide_V,volx] at p1
  rw [div_le_iff₀ d.v,Kick.err,volx] at herr
  apply le_of_mul_le_mul_left _ (mul_pos (exp_pos (50*n)) d.v)
  linear_combination p1 + herr

end OAI.NumberTheory.Langlands.BlochKato.SR.Wake
