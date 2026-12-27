module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Fourier
import Mathlib.Analysis.Complex.OpenMapping

/-!
Zero estimate geometry: transformed triples cover a disk.
Grid approximation by modular transforms.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi

open UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

open Filter Topology
open scoped Real Manifold
open Function.Periodic (qParam)

open PowerSeries (coeff)
namespace ZeroTest

abbrev Space := ℂ × ℂ × ℂ

def point (τ : ℍ) : Space := (A τ, X τ, Y τ)

def twist (τ : ℍ) (c d : ℂ) : Space :=
  let j := c*τ+d
  (j^2*A τ + 12/ω*c*j, X τ*j^12, Y τ*j^12)

theorem modular (γ : SL(2,ℤ)) (τ : ℍ) :
    point (γ • τ) = twist τ (γ 1 0) (γ 1 1) := by
  rw [point,transformA,transform formX (by trivial),transform formY (by trivial),zpow_ofNat]
  rfl

private theorem ratio {τ : ℍ} (h : X τ ≠ 0) :
    𝓝 (Y τ / X τ) ≤ Filter.map (fun z => Y z / X z) (𝓝 τ) := by
  have x := expX.control.holo
  have y := expY.control.holo
  have ana (f : ℍ → ℂ) (hf : MDiff f) : AnalyticAt ℂ (f ∘ ofComplex) τ :=
    (UpperHalfPlane.mdifferentiable_iff.mp hf).analyticOnNhd isOpen_upperHalfPlaneSet _ τ.im_pos
  have t := ((ana _ y).div (ana _ x) (by simpa)).eventually_constant_or_nhds_le_map_nhds
  rw [← isOpenEmbedding_coe.map_nhds_eq] at t
  simp only [eventually_map, map_map, Function.comp_def, Pi.div_apply, ofComplex_apply] at t
  refine t.resolve_left fun e => independentXY (Y τ / X τ) (sub_eq_zero.mp ?_)
  refine eq_zero_of_frequently (τ:=τ) (y.sub (x.const_smul _)) ?_
  apply Eventually.frequently
  filter_upwards [e.filter_mono nhdsWithin_le_nhds,
    (x.continuous.continuousAt.eventually_ne h).filter_mono nhdsWithin_le_nhds] with z hz hn
  exact sub_eq_zero.mpr ((div_eq_iff hn).mp hz)

/-- Points obtained with bounded parameters. -/
def Reached (R : ℝ) (p : Space) : Prop :=
  ∃ (τ : ℍ) (c d : ℂ), ‖(τ:ℂ)‖ ≤ R ∧ τ.im⁻¹ ≤ R ∧ ‖c‖ ≤ R ∧ ‖d‖ ≤ R ∧ twist τ c d = p

private theorem solve {τ : ℍ} {p : Space} (hx : X τ ≠ 0) (hp : p.2.1 ≠ 0)
    (ratio : Y τ / X τ = p.2.2 / p.2.1) :
    let j := (p.2.1 / X τ) ^ ((12:ℂ)⁻¹)
    let c := (p.1 - j^2*A τ) / (12/ω*j)
    twist τ c (j - c*τ) = p := by
  intro j c
  rw [twist,add_sub_cancel]
  have jj : j^12 = p.2.1 / X τ := by
    unfold j; rw [← Complex.cpow_mul_nat]; norm_num
  have ne : j ≠ 0 := by
    intro h; apply div_ne_zero hp hx; rw [← jj,h]; norm_num
  rw [jj,mul_div_cancel₀ _ hx]
  refine Prod.ext ?_ (Prod.ext rfl ?_)
  · dsimp
    rw [mul_right_comm]
    unfold c
    rw [mul_div_cancel₀,add_sub_cancel]
    exact mul_ne_zero (div_ne_zero (by norm_num) ω_ne) ne
  · dsimp
    field_simp at ratio ⊢
    linear_combination ratio

private theorem reachLocal {τ : ℍ} (h : X τ ≠ 0) :
    ∃ R > 0, ∀ᶠ w : Space × ℍ in 𝓝 (point τ,τ),
      Y w.2 / X w.2 = w.1.2.2 / w.1.2.1 → Reached R w.1 := by
  let w₀ := (point τ,τ)
  let j (w : Space × ℍ) := (w.1.2.1 / X w.2) ^ ((12:ℂ)⁻¹)
  let c w := (w.1.1 - j w ^2*A w.2) / (12/ω*j w)
  let d w := j w - c w * w.2
  have x : ContinuousAt (fun w => X w.2) w₀ :=
    (expX.control.holo.continuous.comp continuous_snd).continuousAt
  have a : ContinuousAt (fun w => A w.2) w₀ :=
    (expA.control.holo.continuous.comp continuous_snd).continuousAt
  have z : ContinuousAt (fun w => (w.2:ℂ)) w₀ :=
    (continuous_coe.comp continuous_snd).continuousAt
  have b : ContinuousAt (fun w => w.1.2.1) w₀ := by fun_prop
  have j0 : j w₀ = 1 := by simp [j,w₀,point,h]
  have hj : ContinuousAt j w₀ := (b.div x h).cpow continuousAt_const (by simp [w₀,point,h])
  have hc : ContinuousAt c w₀ :=
    (continuousAt_fst.fst.sub ((hj.pow _).mul a)).div (continuousAt_const.mul hj)
      (mul_ne_zero (div_ne_zero (by norm_num) ω_ne) (by rw [j0]; exact one_ne_zero))
  have hd : ContinuousAt d w₀ := hj.sub (hc.mul z)
  let r w := max (max ‖(w.2:ℂ)‖ w.2.im⁻¹) (max ‖c w‖ ‖d w‖)
  have hr : ContinuousAt r w₀ :=
    (z.norm.max (((continuous_im.comp continuous_snd).continuousAt).inv₀ τ.im_pos.ne')).max
      (hc.norm.max hd.norm)
  obtain ⟨R,hR⟩ := exists_gt (max 0 (r w₀))
  obtain ⟨h0,hR⟩ := max_lt_iff.mp hR
  refine ⟨R,h0, ?_⟩
  filter_upwards [hr.eventually (gt_mem_nhds hR), x.eventually_ne h, b.eventually_ne h]
    with w hw hx hb hy
  have le : r w ≤ R := le_of_lt hw
  simp only [r,max_le_iff] at le
  exact ⟨w.2,c w,d w,le.1.1,le.1.2,le.2.1,le.2.2,solve hx hb hy⟩

theorem disk : ∃ R > 0, ∃ p : Space, ∃ r > 0, ∀ w ∈ Metric.closedBall p r, Reached R w := by
  have : ∃ τ, X τ ≠ 0 := by
    by_contra! h
    exact X_ne (funext h)
  obtain ⟨τ,h⟩ := this
  obtain ⟨R,h0,l⟩ := reachLocal h
  obtain ⟨U,hu,V,hv,H⟩ := mem_nhds_prod_iff.mp l
  have b : ContinuousAt (fun w => w.2.2 / w.2.1) (point τ) :=
    continuousAt_snd.snd.div continuousAt_snd.fst h
  have t : ∀ᶠ w in 𝓝 (point τ), Reached R w := by
    filter_upwards [hu,b (ratio h (image_mem_map hv))] with w hw e
    obtain ⟨z,hz,e⟩ := e
    exact H (a:=(w,z)) ⟨hw,hz⟩ e
  exact ⟨R,h0,_,Metric.nhds_basis_closedBall.eventually_iff.mp t⟩

/-- The grid is reached by modular transforms at not-too-small height. -/
theorem grid {R : ℝ} (h : 0 < R) :
    ∀ᶠ n : ℕ in atTop, ∀ τ : ℍ, ‖(τ:ℂ)‖ ≤ R → τ.im⁻¹ ≤ R →
      ∀ i ≤ 30*n, ∀ j ≤ 30*n, ∃ z : ℍ,
        2 * (n^5 : ℝ)⁻¹ ≤ z.im ∧ point z = twist τ i (1+i*j) := by
  let B := 30*R+1+30*30
  filter_upwards [eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2 * (B^2 * R)))]
    with n hn hC τ ht hi i hi' j hj
  let γ : SL(2,ℤ) := ⟨!![1,(j:ℤ);(i:ℤ),1+i*j], by simp [Matrix.det_fin_two]; ring⟩
  refine ⟨γ • τ, ?_, by rw [modular]; simp [γ]⟩
  have n1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have bound : ‖J γ τ‖ ≤ B*n^2 := by
    have e : J γ τ = i*τ+(1+(i:ℂ)*j) := by simp [J,γ]
    rw [e]
    refine (norm_add_le ..).trans ((add_le_add le_rfl (norm_add_le ..)).trans ?_)
    simp only [norm_mul,norm_one,Complex.norm_natCast]
    calc
      _ ≤ (30*n^2)*R + ((n:ℝ)^2 + (30*n)*(30*n)) := by
        have a : (i:ℝ) ≤ 30*n := by exact_mod_cast hi'
        have b : (j:ℝ) ≤ 30*n := by exact_mod_cast hj
        gcongr
        all_goals nlinarith
      _ = _ := by unfold B; ring
  rw [← inv_le_inv₀ (γ • τ).im_pos (by positivity), ModularGroup.im_smul_eq_div_normSq,
    ModularGroup.denom_apply, ← J, Complex.normSq_eq_norm_sq, inv_div,
    ← div_eq_mul_inv, inv_div, le_div_iff₀ (by norm_num : (0:ℝ) < 2), div_eq_mul_inv]
  have := τ.im_pos
  calc
    _ ≤ (B*n^2)^2 * R * 2 := by gcongr
    _ = 2 * (B^2 * R) * n^4 := by ring
    _ ≤ (n:ℝ) * n^4 := by gcongr
    _ = _ := by ring

/-- Polynomial size at the needed height. -/
theorem vertical :
    ∃ D : ℕ, ∀ᶠ n : ℕ in atTop, ∀ τ : ℍ, τ.im = (n^5 : ℝ)⁻¹ → ‖point τ‖ ≤ (n:ℝ)^D := by
  obtain ⟨a,ha⟩ := expA.vertical 5
  obtain ⟨x,hx⟩ := expX.vertical 5
  obtain ⟨y,hy⟩ := expY.vertical 5
  refine ⟨a+x+y, ?_⟩
  filter_upwards [ha,hx,hy,eventually_ge_atTop 1] with n ha hx hy hn τ h
  have : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  simp only [point, Prod.norm_def,max_le_iff]
  refine ⟨(ha τ h).trans ?_, (hx τ h).trans ?_, (hy τ h).trans ?_⟩
  all_goals exact pow_le_pow_right₀ this (by omega)

/-! ## Exponential smallness -/

open Metric Function.Periodic Real

private theorem maximum {a : ℕ → ℂ} {g : ℍ → ℂ} (h : QSeries 1 g a) {y B : ℝ}
    (hy : 0 < y) (hb : ∀ τ : ℍ, τ.im = y → ‖g τ‖ ≤ B) (τ : ℍ) (ht : y ≤ τ.im) :
    ‖g τ‖ ≤ B := by
  let r := exp (-2*π*y)
  have hr : 0 < r := exp_pos _
  have np : -2*π < 0 := by linarith [pi_pos]
  have r1 : r < 1 := exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos np hy)
  have p := (h.period one_ne_zero).periodic
  have hd := differentiableOn_cuspFunction_ball zero_lt_one p
    (h.holo zero_lt_one) (h.bounded zero_lt_one)
  rw [← eq_cuspFunction τ one_ne_zero p]
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (U:=ball 0 r)
    isBounded_ball (hd.diffContOnCl_ball (closedBall_subset_ball r1)) ?_ ?_
  · intro z hz
    rw [frontier_ball _ hr.ne',mem_sphere,dist_zero_right] at hz
    have e := qParam_right_inv (h:=1) one_ne_zero (norm_pos_iff.mp (hz.symm ▸ hr))
    rw [← e,norm_qParam,div_one] at hz
    have hi := mul_left_cancel₀ np.ne (exp_injective hz)
    let w : ℍ := ⟨invQParam 1 z, by rwa [hi]⟩
    rw [← e,eq_cuspFunction w one_ne_zero p]
    exact hb w hi
  · rw [closure_ball _ hr.ne',mem_closedBall_zero_iff,norm_qParam,coe_im,div_one]
    exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left ht np.le)

/-- A zero to order n^8 gives a gain exp(-2π n^3) in crossing a height n^(-5). -/
theorem tiny {F : CS} {g : ℍ → ℂ} (h : Expansion F g)
    {n : ℕ} (hn : 0 < n) (low : ∀ k < n^8, coeff k F = 0)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ τ : ℍ, τ.im = (n^5 : ℝ)⁻¹ → ‖g τ‖ ≤ B)
    (τ : ℍ) (ht : 2 * (n^5 : ℝ)⁻¹ ≤ τ.im) :
    ‖g τ‖ ≤ B * exp (-2*π*n^3) := by
  let y := (n^5 : ℝ)⁻¹
  have hy : 0 < y := by unfold y; positivity
  change 2*y ≤ τ.im at ht
  let r (t : ℝ) := exp (n^8*(-2*π*t))
  have eq (τ : ℍ) : ‖g τ / qParam 1 τ ^ (n^8)‖ = ‖g τ‖ / r τ.im := by
    rw [norm_div,norm_pow,norm_qParam,coe_im,div_one, ← exp_nat_mul,Nat.cast_pow]
  have hb' : ∀ τ : ℍ, τ.im = y → ‖g τ / qParam 1 τ ^ (n^8)‖ ≤ B / r y := by
    intro z hz; rw [eq,hz]; exact div_le_div_of_nonneg_right (hb z hz) (exp_pos _).le
  have t := maximum (tail_series h.series _ low) hy hb' τ (by linarith)
  rw [eq, div_le_iff₀ (exp_pos _), div_mul_eq_mul_div, mul_div_assoc] at t
  refine t.trans (mul_le_mul_of_nonneg_left ?_ hB)
  unfold r
  rw [← exp_sub,exp_le_exp, ← mul_sub, ← mul_sub,mul_left_comm]
  apply mul_le_mul_of_nonpos_left _ (by linarith [pi_pos])
  have eq : (n:ℝ)^3 = n^8*y := by unfold y; field_simp
  rw [eq]; gcongr; linarith

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.ZeroTest
