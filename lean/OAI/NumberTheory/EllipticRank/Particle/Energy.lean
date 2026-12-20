module
public import OAI.NumberTheory.EllipticRank.Particle.Panel

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Particle

open OAI.NumberTheory.RankCircuits.NSA
open Finset
open scoped Classical

namespace Game

variable (g : Game)

theorem Rpos : 0 < (g.R : ℝ) := by exact_mod_cast (show 0 < g.R by have := g.ok.two; omega)

variable (y : g.Panel)

theorem err_bound (t v i b c) : (g.err y t v i b c)^2 ≤ 1 := by
  rw [← sq_abs,← one_pow 2]
  apply pow_le_pow_left₀ (abs_nonneg _)
  unfold err
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (g.Q_nonneg ..)).trans (g.Q_le ..),
    (sub_le_self _ (g.Q_nonneg ..)).trans (g.Q_le ..)⟩

def offset (t v i c) := (fair g.S).eval (fun b => g.err y t v i b c)

theorem variance (h : g.Diagonal y) {t} (ht : t < g.R) (v i) :
    (y v t i).eval (fun c => g.offset y t v i c ^ 2) ≤ 1 / (g.R:ℝ)^2 := by
  have eq c : g.offset y t v i c ^ 2 =
      (fair g.S).eval (fun b => (fair g.S).eval
        (fun d => g.err y t v i b c * g.err y t v i d c)) := by
    simp only [FMeasure.eval_mul, eval_mul_right, offset, pow_two]
  simp_rw [eq]
  rw [FMeasure.eval_comm]
  refine eval_le _ (fun b => ?_)
  rw [FMeasure.eval_comm,eval_fair]
  change (∑ d, g.cross y t v i b d)/_ ≤ _
  rw [card_S,Nat.cast_pow,sum_eq_single b]
  · exact div_le_div_of_nonneg_right (eval_le _ (fun c => by
      simpa only [pow_two] using g.err_bound y t v i b c)) (sq_nonneg _)
  · exact fun _ _ hd => h t ht v i _ _ hd.symm
  · simp

variable {w : g.Cost}

theorem error (h : g.Diagonal y) {t} (ht : t < g.R) (v i)
    (hw : g.Box w) :
    (y v t i).eval (fun c => g.offset y t v i c * w i c) ≤ g.M / g.R := by
  apply le_of_sq_le_sq _ (div_nonneg g.Mpos.le g.Rpos.le)
  refine ((y v t i).cs _ _).trans ?_
  rw [div_pow,div_eq_inv_mul,← one_div]
  exact mul_le_mul (g.variance y h ht v i)
    (eval_le _ (fun c => pow_le_pow_left₀ (zero_le_one.trans (hw i c).1) (hw i c).2 _))
    ((y v t i).nonneg (fun _ => sq_nonneg _)) (by positivity)

def pool (t : ℕ) : g.Plan :=
  (fair g.S).bind (fun b => (fair g.V).bind (g.exhibit y t b))

theorem eval_pool t f : (g.pool y t).eval f =
    (fair g.S).eval (fun b => (fair g.V).eval (fun u => (g.exhibit y t b u).eval f)) := rfl

private def cell (w : g.Cost) t i v b :=
  (y v t i).eval fun c => g.Q (g.sight y t b (g.through v i b)) i c * w i c

private theorem incur_pool t (w : g.Cost) :
    (g.pool y t).eval (g.incur w) =
      (fair g.V).eval (fun v => ∑ i, (fair g.S).eval (g.cell y w t i v)) := by
  rw [eval_pool]
  simp only [exhibit, incur_joint, FMeasure.eval_sum]
  refine sum_congr rfl fun i _ => ?_
  conv => rhs; rw [FMeasure.eval_comm]
  refine (fair g.S).congr fun b _ => ?_
  rw [fair_perm _ (g.visit b i).symm]
  refine (fair g.V).congr fun v _ => ?_
  have : g.sight y t b ((g.visit b i).symm v) i = y v t i := by
    unfold sight line; rw [Equiv.apply_symm_apply]
  rw [this]; rfl

private theorem cell_le (h : g.Diagonal y) {t} (ht : t < g.R) (i v)
    (hw : g.Box w) :
    (fair g.S).eval (g.cell y w t i v) ≤
      (y v t i).eval (fun c => g.q t i c * w i c) + g.M/g.R := by
  have := g.error y h ht v i hw
  simp only [offset,err,FMeasure.eval_sub,FProb.eval_const,sub_mul] at this
  unfold cell
  rw [FMeasure.eval_comm]
  simp only [eval_mul_right]
  exact (sub_le_iff_le_add'.mp this)

theorem exposure (h : g.Diagonal y)
    (hw : g.Box w) {B} (hb : ∀ v, g.bill (y v) w ≤ g.R*B) :
    ∑ t ∈ range g.R, (g.pool y t).eval (g.incur w) ≤ g.R*B + g.n*g.M := by
  simp_rw [incur_pool]
  rw [← (fair g.V).eval_sum _ (fun v t => ∑ i, (fair g.S).eval (g.cell y w t i v))]
  refine eval_le _ (fun v => ?_)
  refine (sum_le_sum (fun t ht => sum_le_sum (fun i _ =>
    g.cell_le y h (mem_range.mp ht) i v hw))).trans ?_
  simp only [sum_add_distrib,sum_const,card_range,card_univ,nsmul_eq_mul]
  apply add_le_add (hb v)
  rw [mul_left_comm,mul_div_cancel₀ _ g.Rpos.ne']
