module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Trade
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Gain tails
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row

open Flat
open Mat hiding pull pull_one
open scoped Classical

variable {J K : Type} [Field K] {A B C A' B' C' D : Shape J} {m : Hub J K}

variable {g l : Lot J} {e : Axis}
open Band Plane

variable {x y x' y' : Band m A} {z w : Band m B}
variable {p q : Plane m A} {u : Plane m B}

open Filter Topology MeasureTheory
variable {a : Mat B A K} {d : ℝ} {v : Plane m B}

def curve (e : Axis) (g : Lot J) (x : Band m A) (a : Mat B A K) (z : Band m B) (s : ℝ) :=
  gain e g (raise s x) a z

namespace curve

theorem nonneg (hx : Ready e g x) (hz : Ready e g z) (ha : m.Limited a) (s) :
    0 ≤ curve e g x a z s := gain.nonneg (hx.raise s) hz ha

theorem mono (hx : Ready e g x) (hz : Ready e g z) (ha : m.Limited a) :
    Monotone (curve e g x a z) :=
  fun _ _ h => gain.mono (hx.raise _) (hx.raise _) hz ha (hx.raise_le h)

theorem diff (hx : Ready e g x) (hz : Ready e g z) (ha : m.Limited a)
    {s t : ℝ} (h : s ≤ t) :
    curve e g x a z t - curve e g x a z s ≤ (t - s) * g.size m A := by
  have := gain.diff (hx.raise _) (hx.raise _) hz ha (hx.raise_le h)
  rw [hx.value_raise,hx.value_raise] at this
  exact this.trans_eq (by ring)


theorem continuous (hx : Ready e g x) (hz : Ready e g z) (ha : m.Limited a) :
    Continuous (curve e g x a z) := by
  refine (LipschitzWith.of_dist_le_mul (K := NNReal.mk (g.size m A) hx.fits.nonneg) ?_).continuous
  intro s t
  rw [NNReal.coe_mk,mul_comm]
  wlog h : t ≤ s generalizing s t
  · rw [dist_comm,dist_comm s]; exact this _ _ (le_of_not_ge h)
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (mono hx hz ha h)), Real.dist_eq,
    abs_of_nonneg (sub_nonneg.mpr h)]
  exact diff hx hz ha h

/-- Sharp exponential call bound via the partner. -/
theorem sharp (hp : Frayed e g p) (h : Opp e g u v) (ha : m.Limited a)
    (hd : 0 < d) (s) :
    curve e g (sheet p) a (sheet u) s ≤ d * Real.exp (s/d) * Q e g d (act a p) v := by
  rw [curve, raise_sheet, gain.sheets (hp.shift s) h.aligned.frayed ha, act_shift]
  have hg := hp.full.good.act h.fits ha
  have hj := h.full.sup (hg.shift s)
  have ht := (separation hj h.flip.full).bound hj.good h.right hd
  have hq := Q_sup hd h.left (hg.shift s) h.right
  rw [Q_shift hd, h.equal hd] at hq
  unfold slope at ht
  linarith [h.opposite, mul_le_mul_of_nonneg_left hq hd.le]


private theorem lift (hp : Frayed e g p) (hu : Frayed e g u) (ha : m.Limited a)
    (hd : 0 < d) :
    ∃ c, ∀ s, curve e g (sheet p) a (sheet u) s ≤ d * Real.exp (s/d) * c := by
  obtain ⟨D,q,⟨v,h⟩,rfl⟩ := hu.out
  have hi := (m.limited_inl B D).mm ha
  have k : gain e g (sheet q) (fst B D K) (sheet (act (fst B D K) q)) = 0 :=
    gain.vanishes ((m.split_right B D).pushes q).le
  refine ⟨_,fun s => le_trans ?_ (sharp hp h hi hd s)⟩
  have := gain.mm ((hp.ready).raise s) h.aligned.frayed.ready hu.ready hi (m.limited_fst B D)
  rwa [fst_inl_assoc,k,add_zero] at this

theorem tail (hx : Ready e g x) (hz : Ready e g z) (ha : m.Limited a)
    (hd : 0 < d) :
    ∃ c, ∀ s, curve e g x a z s ≤ d * Real.exp (s/d) * c := by
  obtain ⟨C,p,hp,rfl⟩ := hx.out
  obtain ⟨D,u,hu,rfl⟩ := hz.out
  have hi := (m.limited_inl B D).mm ha
  have hj := hi.mm (m.limited_fst A C)
  obtain ⟨c,k⟩ := lift hp hu hj hd
  refine ⟨c,fun s => le_trans ?_ (k s)⟩
  unfold curve
  rw [gain.loss (hx.raise _) hz ha, pull_pull, ← gain.loss (hx.raise _) hu.ready hi]

  have t := gain.mm (hx.raise s) (hp.ready.raise s) hu.ready (m.limited_inl A C) hj
  rw [mm_assoc,fst_inl,mm_one] at t
  refine t.trans_eq ?_
  rw [gain.vanishes, zero_add]
  rw [push_le,pull_raise]

theorem tendsto (hx : Ready e g x) (hz : Ready e g z) (ha : m.Limited a) :
    Tendsto (curve e g x a z) atBot (𝓝 0) := by
  obtain ⟨c,h⟩ := tail hx hz ha zero_lt_one
  simp only [div_one,one_mul] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using Real.tendsto_exp_atBot.mul_const c) (nonneg hx hz ha) h

theorem tail_neg (hx : Ready e g x) (hz : Ready e g z) (ha : m.Limited a) (c) :
    IntegrableOn (fun s => curve e g x a z (-s)) (Set.Ioi c) := by
  obtain ⟨k,h⟩ := tail hx hz ha zero_lt_one
  refine (((integrableOn_exp_mul_Ioi (a := -1) (by norm_num) c).integrable.mul_const k).mono'
    ((continuous hx hz ha).comp continuous_neg).aestronglyMeasurable ?_)
  exact .of_forall fun s => by
    simpa [Real.norm_of_nonneg (nonneg hx hz ha (-s))] using h (-s)

end curve

/-- Mellin kernel in shift variable. -/
def kernel (d s : ℝ) := Real.exp (-s/d) / d ^ 2

/-- Weighted rank integral. -/
def earnings (e : Axis) (g : Lot J) (d : ℝ) (x : Band m A) (a : Mat B A K) (z : Band m B) :=
  ∫ s, kernel d s * curve e g x a z s

theorem kernel_nonneg (d s) : 0 ≤ kernel d s := by unfold kernel; positivity

@[fun_prop] theorem continuous_kernel (d) : Continuous (kernel d) := by unfold kernel; fun_prop

namespace curve

/-- Bound integrand by a pure exponential using separation t. -/
theorem weighted_le {t} (c) (s)
    (h : curve e g x a z s ≤ t * Real.exp (s/t) * c) :
    kernel d s * curve e g x a z s ≤ Real.exp ((t⁻¹-d⁻¹)*s) * (t*c/d^2) := by
  apply (mul_le_mul_of_nonneg_left h (kernel_nonneg ..)).trans_eq
  rw [show (t⁻¹-d⁻¹)*s = -s/d+s/t by ring,Real.exp_add,kernel]
  ring


theorem integrable (hx : Ready e g x) (hz : Ready e g z) (ha : m.Limited a)
    (hd : 0 < d) :
    Integrable (fun s => kernel d s * curve e g x a z s) := by
  have part (t : ℝ) (ht : 0 < t) (S : Set ℝ)
      (hi : IntegrableOn (fun s => Real.exp ((t⁻¹-d⁻¹)*s)) S) :
      IntegrableOn (fun s => kernel d s * curve e g x a z s) S := by
    obtain ⟨c,h⟩ := tail hx hz ha ht
    refine (hi.integrable.mul_const (t*c/d^2)).mono'
      ((continuous_kernel d).mul (continuous hx hz ha)).aestronglyMeasurable (.of_forall fun s => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (kernel_nonneg ..) (nonneg hx hz ha s))]
    exact weighted_le _ _ (h s)
  rw [← integrableOn_univ,← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact (part (d/2) (by positivity) _ (integrableOn_exp_mul_Iic
    (sub_pos.mpr ((inv_lt_inv₀ hd (by positivity)).mpr (by linarith))) 0)).union
    (part (d+d) (by positivity) _ (integrableOn_exp_mul_Ioi
      (sub_neg.mpr ((inv_lt_inv₀ (by positivity) hd).mpr (by linarith))) 0))

end curve

theorem kernel_add (d s t : ℝ) :
    kernel d s = kernel d t * Real.exp ((t-s)/d) := by
  rw [kernel,kernel,div_mul_eq_mul_div,← Real.exp_add]; ring_nf

namespace earnings

theorem nonneg (hx : Ready e g x) (hz : Ready e g z) (ha : m.Limited a) (d : ℝ) :
    0 ≤ earnings e g d x a z :=
  integral_nonneg (fun _ => mul_nonneg (kernel_nonneg ..) (curve.nonneg hx hz ha _))

theorem raised (hx : Ready e g x) (a : Mat B A K) (z : Band m B) (d t : ℝ) :
    earnings e g d (raise t x) a z = Real.exp (t/d) * earnings e g d x a z := by
  unfold earnings curve
  rw [← integral_const_mul]
  conv_rhs => rw [← integral_add_right_eq_self _ t]
  apply integral_congr_ae
  exact .of_forall fun s => by
    dsimp only
    rw [hx.raise_raise,kernel_add d s (s+t),add_sub_cancel_left]; ring

theorem continuous (hx : Ready e g x) (hz : Ready e g z) (ha : m.Limited a) (hd : 0 < d) :
    ContinuousAt (fun t => earnings e g t x a z) d := by
  let F := curve e g x a z
  let L t s := Real.exp (-s/t) * F s
  have eq t s (h : 0 < t) : L t s = t^2 * (kernel t s * F s) := by
    unfold L kernel; field_simp
  have i t (h : 0 < t) : Integrable (L t) := by
    rw [show L t = _ from funext (fun s => eq t s h)]
    exact (curve.integrable hx hz ha h).const_mul _

  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
    (((i (d/2) (by positivity)).add (i (d+d) (by positivity))).div_const ((d/2)^2)) ?_
  · exact (lt_mem_nhds hd).mono fun _ h => (curve.integrable hx hz ha h).aestronglyMeasurable
  · filter_upwards [Icc_mem_nhds (half_lt_self hd) (show d < d+d by linarith)] with t ht
    have ht0 := (half_pos hd).trans_le ht.1
    refine .of_forall fun s => ?_
    change ‖kernel t s * F s‖ ≤ (L (d/2) s + L (d+d) s) / (d/2)^2
    have hf : 0 ≤ F s := curve.nonneg hx hz ha s
    rw [Real.norm_of_nonneg (mul_nonneg (kernel_nonneg ..) hf),kernel,div_mul_eq_mul_div]
    unfold L
    rw [← add_mul]
    gcongr
    · rcases le_total 0 (-s) with h|h
      · exact le_add_of_le_of_nonneg (Real.exp_le_exp.mpr
          (div_le_div_of_nonneg_left h (half_pos hd) ht.1)) (by positivity)
      · exact le_add_of_nonneg_of_le (by positivity)
          (Real.exp_le_exp.mpr ((div_le_div_iff₀ ht0 (by positivity)).mpr
             (mul_le_mul_of_nonpos_left ht.2 h)))
    · exact ht.1
  · exact .of_forall fun s => by
      exact (((tendsto_const_nhds.div tendsto_id hd.ne').rexp).div
        (tendsto_id.pow 2) (by positivity)).mul_const _

/-- Absorb a map into the source. -/
theorem out (x : Band m A) (a : Mat B C K) (p : Mat C A K) (z : Band m B) :
    earnings e g d x (a ◆ p) z = earnings e g d (push p x) a z := by
  simp only [earnings,curve,gain, ← push_push, push_raise]

end earnings
theorem kernel_mgf {d : ℝ} (hd : 0 < d) (t : ℝ) :
    ∫ s, kernel d s * (t - -s)⁺ = Real.exp (t/d) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (show (0 : ℝ) < 1+1 by norm_num) (inv_pos.mpr hd)
  rw [Real.Gamma_add_one (by norm_num),Real.Gamma_one] at h
  norm_num at h
  rw [← integral_add_left_eq_self _ (-t),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Set.Ioi 0)]
  · simp
    calc
      _ = ∫ s in Set.Ioi 0, (Real.exp (t/d) / d^2) * (s * Real.exp (-(d⁻¹*s))) :=
        setIntegral_congr_fun measurableSet_Ioi (fun s hs => by
          rw [kernel,show -(-t+s)/d=t/d+ -(d⁻¹*s) by ring,Real.exp_add,
            posPart_of_nonneg (le_of_lt hs)]
          ring)
      _ = _ := by rw [integral_const_mul,h, div_mul_cancel₀ _ (by positivity)]
  · intro s hs
    simp [show s ≤ 0 from le_of_not_gt hs]

theorem mgf_transfer_of (μ : Measure ℝ) [SFinite μ]
    (pay : ℝ → ℝ → ℝ) (hp : Continuous (Function.uncurry pay)) (hp₀ : ∀ s t, 0 ≤ pay s t)
    (moment : ℝ → ℝ) (k : ∀ t, ∫ s, kernel d s * pay s t = moment t)
    (f : ℝ → ℝ) (hf : Integrable (fun s => kernel d s * f s))
    (he : ∀ s : ℝ, Integrable (fun t => pay s t) μ ∧
      ∫ t, pay s t ∂μ = f s) :
    Integrable (fun t => moment t) μ ∧
      ∫ t, moment t ∂μ = ∫ s, kernel d s * f s := by
  let F s t := kernel d s * pay s t
  have hn s t : ‖F s t‖ = F s t :=
    Real.norm_of_nonneg (mul_nonneg (kernel_nonneg ..) (hp₀ s t))
  have eq s : ∫ t, F s t ∂μ = kernel d s * f s := by
    rw [← (he s).2, ← integral_const_mul]
  have hi : Integrable (Function.uncurry F) (volume.prod μ) := by
    rw [integrable_prod_iff]
    · constructor
      · exact .of_forall fun s => (he s).1.const_mul (kernel d s)
      · simpa only [Function.uncurry, hn, eq]
    · unfold F Function.uncurry
      exact ((continuous_kernel _ |>.comp continuous_fst).mul hp).aestronglyMeasurable
  simp_rw [← k]
  refine ⟨hi.integral_prod_right,?_⟩
  rw [← integral_integral_swap hi]
  simp_rw [eq]

theorem mgf_transfer (hd : 0 < d) (μ : Measure ℝ) [SFinite μ]
    (f : ℝ → ℝ) (hf : Integrable (fun s => kernel d s * f s))
    (he : ∀ s : ℝ, Integrable (fun t => (t - -s)⁺) μ ∧
      ∫ t, (t - -s)⁺ ∂μ = f s) :
    Integrable (fun t => Real.exp (t/d)) μ ∧
      ∫ t, Real.exp (t/d) ∂μ = ∫ s, kernel d s * f s := by
  exact mgf_transfer_of μ _ (by unfold Function.uncurry; fun_prop) (fun _ _ => posPart_nonneg _)
    _ (kernel_mgf hd) f hf he

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row
