module

public import OAI.NumberTheory.BSD.RADCOM.C05.Law.AvgLimits
public import Mathlib.Data.Fintype.Prod

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Deck
open Filter Topology

structure Coupling (D E : Deck) where
  w : D.α → E.α → ℝ
  nonneg : ∀ a b, 0 ≤ w a b
  left : ∀ a, ∑ b, w a b = D.w a
  right : ∀ b, ∑ a, w a b = E.w b

namespace Coupling

section
variable {D E : Deck} (c : Coupling D E)

def joint : Deck where
  α := D.α × E.α
  w p := c.w p.1 p.2
  nonneg _ := c.nonneg ..
  sum := by rw [Fintype.sum_prod_type]; simp only [c.left, D.sum]

theorem avg_joint (f : D.α × E.α → ℝ) :
    c.joint.avg f = ∑ a, ∑ b, c.w a b * f (a,b) :=
  Fintype.sum_prod_type _

theorem avg_joint' (f : D.α × E.α → ℝ) :
    c.joint.avg f = ∑ b, ∑ a, c.w a b * f (a,b) := by
  rw [avg_joint]
  exact Finset.sum_comm

theorem avg_left (f : D.α → ℝ) :
    (c.joint.avg fun p => f p.1) = D.avg f := by
  rw [avg_joint]
  simp only [← Finset.sum_mul, c.left, avg]

theorem avg_right (f : E.α → ℝ) :
    (c.joint.avg fun p => f p.2) = E.avg f := by
  rw [avg_joint']
  simp only [← Finset.sum_mul, c.right, avg]

variable (wpos : ∀ b, 0 < E.w b)

def given (b : E.α) : Deck where
  α := D.α
  w a := (E.w b)⁻¹ * c.w a b
  nonneg _ := mul_nonneg (inv_nonneg.mpr (wpos _).le) (c.nonneg ..)
  sum := by rw [← Finset.mul_sum, c.right, inv_mul_cancel₀ (wpos b).ne']

def cond (f : D.α → ℝ) (b : E.α) : ℝ := (c.given wpos b).avg f

theorem avg_given (f : D.α → E.α → ℝ) :
    (E.avg fun b => (c.given wpos b).avg fun a => f a b) =
    c.joint.avg fun p => f p.1 p.2 := by
  rw [avg_joint']
  unfold avg
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.mul_sum]
  change ∑ a : D.α, E.w b * ((E.w b)⁻¹ * c.w a b * f a b) = _
  simp only [← mul_assoc, mul_inv_cancel₀ (wpos b).ne', one_mul]

theorem avg_cond_pow_le (f : D.α → ℝ) (n : ℕ) :
    (E.avg fun b => |c.cond wpos f b| ^ n) ≤ D.avg fun a => |f a| ^ n := by
  rw [← c.avg_left]
  rw [← c.avg_given wpos (fun a _ => |f a| ^ n)]
  exact E.avg_le fun b => (c.given wpos b).avg_pow_le f n

theorem avg_cond_dist_sq_le (f : D.α → ℝ) (g : E.α → ℝ) :
    (E.avg fun b => (c.cond wpos f b - g b) ^ 2) ≤
      c.joint.avg fun p => (f p.1 - g p.2) ^ 2 := by
  rw [← c.avg_given wpos (fun a b => (f a - g b) ^ 2)]
  apply E.avg_le
  intro b
  simpa only [cond, avg_sub, avg_const] using (c.given wpos b).avg_sq_le (fun a => f a - g b)

end
end Coupling

section
variable {ι : Type*}

/-- Two scalar variables on varying finite distributions are asymptotically
matchable in mean square. -/
def Match (l : Filter ι) (D E : ι → Deck) (f : ∀ i, (D i).α → ℝ)
    (g : ∀ i, (E i).α → ℝ) : Prop :=
  ∃ c : ∀ i, Coupling (D i) (E i), Tiny l (fun i => (c i).joint)
    fun i p => f i p.1 - g i p.2

variable {l : Filter ι} {D E : ι → Deck} {f : ∀ i, (D i).α → ℝ}
  {g h : ∀ i, (E i).α → ℝ}

theorem Match.trans (hm : Match l D E f g)
    (hd : Tiny l E fun i b => h i b - g i b) :
    Match l D E f h := by
  obtain ⟨c, hc⟩ := hm
  refine ⟨c, hc.sub_trans ?_⟩
  apply Tendsto.congr _ hd.sub_symm
  intro i
  exact ((c i).avg_right _).symm

theorem Match.compare (hm : Match l D E f g) (hf : Moments l D f)
    (hg : Moments l E g) (n : ℕ) :
    Tendsto (fun i => (E i).avg (fun b => g i b ^ n) -
      (D i).avg (fun a => f i a ^ n)) l (𝓝 0) := by
  obtain ⟨c, hc⟩ := hm
  have hf' : Moments l (fun i => (c i).joint) (fun i p => f i p.1) := by
    intro j
    obtain ⟨C,hC⟩ := hf j
    refine ⟨C, ?_⟩
    filter_upwards [hC] with i hi
    exact ((c i).avg_left (fun a => |f i a| ^ j)).trans_le hi
  have hg' : Moments l (fun i => (c i).joint) (fun i p => g i p.2) := by
    intro j
    obtain ⟨C,hC⟩ := hg j
    refine ⟨C, ?_⟩
    filter_upwards [hC] with i hi
    exact ((c i).avg_right (fun b => |g i b| ^ j)).trans_le hi
  apply (moments_compare hg' hf' hc.sub_symm n).congr
  intro i
  rw [(c i).avg_left (fun a => f i a ^ n), (c i).avg_right (fun b => g i b ^ n)]

theorem Match.exists_label (hm : Match l D E f g)
    (wpos : ∀ i b, 0 < (E i).w b) :
    ∃ h : ∀ i, (E i).α → ℝ,
      (∀ i n, ((E i).avg fun b => |h i b| ^ n) ≤ ((D i).avg fun a => |f i a| ^ n)) ∧
      Tiny l E fun i b => h i b - g i b := by
  obtain ⟨c, hc⟩ := hm
  refine ⟨fun i => (c i).cond (wpos i) (f i),
    fun i n => (c i).avg_cond_pow_le .., small_of_le ?_ hc⟩
  exact .of_forall fun i => (c i).avg_cond_dist_sq_le ..

end

def clip (T x : ℝ) : ℝ := min T (max (-T) x)

private theorem tail {T : ℝ} (hT : 0 < T) (x y : ℝ) :
    (x-y)^2 ≤ 2 * (y^2 - x^2) + 4 * (clip T x * (x-y)) + 4 * (x^4 / T^2) := by
  have hT' : 0 ≤ x^2 / T := div_nonneg (sq_nonneg _) hT.le
  have h : |x - clip T x| ≤ x^2 / T := by
    by_cases hlo : x ≤ -T
    · rw [clip, max_eq_left hlo, min_eq_right (by linarith only [hT]),
        abs_of_nonpos (sub_nonpos.mpr hlo), le_div_iff₀ hT]
      linarith only [sq_nonneg (x+T), sq_nonneg x, sq_nonneg T]
    rw [clip, max_eq_right (le_of_not_ge hlo)]
    rcases le_total x T with h | h
    · rw [min_eq_right h, sub_self, abs_zero]; exact hT'
    rw [min_eq_left h, abs_of_nonneg (sub_nonneg.mpr h), le_div_iff₀ hT]
    linarith only [sq_nonneg (x-T), sq_nonneg x, sq_nonneg T]
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, div_pow, ← pow_mul] at h2
  linarith only [h2, sq_nonneg (2*(x - clip T x) - (x-y))]

/-- A clipped-prefix criterion. -/
theorem match_of_clip {ι : Type*}
    {l : Filter ι} {D E : ι → Deck} {f : ∀ i, (D i).α → ℝ}
    {g : ∀ i, (E i).α → ℝ}
    (mom : Moments l D f)
    (diag : Tendsto (fun i => (E i).avg (fun b => g i b ^ 2) -
      (D i).avg (fun a => f i a ^ 2)) l (𝓝 0))
    (c : ∀ i, Coupling (D i) (E i)) {err : ι → ℝ}
    (herr : Tendsto err l (𝓝 0))
    (bound : ∀ i T, 0 < T →
      ((c i).joint.avg fun p => clip T (f i p.1) * (f i p.1 - g i p.2)) ≤ 2*T * err i) :
    Match l D E f g := by
  obtain ⟨C,hC⟩ := mom 4
  refine ⟨c, ?_⟩
  apply tendsto_order.2
  refine ⟨fun b hb => .of_forall fun i => hb.trans_le (avg_nonneg _ fun _ => sq_nonneg _), ?_⟩
  intro b hb
  have ht : Tendsto (fun T : ℝ => 4 * (C / T^2)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := C) |>.div_atTop (tendsto_pow_atTop (by decide : 2 ≠ 0))).const_mul 4
  obtain ⟨T,hT,hTb⟩ := (eventually_gt_atTop (0:ℝ) |>.and (ht.eventually (gt_mem_nhds hb))).exists
  have lim := ((diag.const_mul 2).add ((herr.const_mul (2*T)).const_mul 4)).add_const (4*(C/T^2))
  rw [mul_zero, mul_zero, mul_zero, add_zero, zero_add] at lim
  filter_upwards [hC, lim.eventually (gt_mem_nhds hTb)] with i hi hlim
  have hbnd := (c i).joint.avg_le (fun p => tail hT (f i p.1) (g i p.2))
  rw [avg_add, avg_add, avg_const_mul (c i).joint 2, avg_sub, avg_const_mul (c i).joint 4,
    avg_const_mul (c i).joint 4, avg_div, (c i).avg_left (fun a => f i a ^ 2),
    (c i).avg_left (fun a => f i a ^ 4), (c i).avg_right (fun b => g i b ^ 2)] at hbnd
  simp only [(by decide : Even 4).pow_abs] at hi
  exact hbnd.trans_lt <| lt_of_le_of_lt
    (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (bound i T hT) (by norm_num)))
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hi (sq_nonneg _)) (by norm_num))) hlim

end OAI.NumberTheory.BSD.RADCOM.C05.Deck
