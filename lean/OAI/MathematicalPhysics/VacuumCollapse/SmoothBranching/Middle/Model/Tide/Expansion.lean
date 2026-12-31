module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.UpSpec
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Taylor expansion on parabolic approaches
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Middle.Model.Tide

set_option autoImplicit false

public section
noncomputable section

open SmoothBranching.Extensions
open _root_.Filter
open scoped Topology _root_.ContDiff

variable {X P E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {ι : Type*} {l : Filter ι} {k : ℕ∞ω} {x : X}
  {q : ι → P} {f : P → X → E} {s : ι → ℝ}

lemma first (hk : k ≠ ω) (hf : ContDiffAt ℝ (k+1) (Function.uncurry f) (0, x))
    (hq : Tendsto q l (𝓝 0)) (hs : Tendsto (fun i => s i • q i) l (𝓝 0)) :
    TendsCAt k l (fun i y => s i • (f (q i) y - f 0 y)) 0 x := by
  have hd : TendsCAt k l (fun i y => s i • ((q i, y) - (0, y))) (fun _ => 0) x := by
    simpa using! ((tendsCAt_const hs (x := x) (n := k)).prodMk
      (tendsCAt_const (tendsto_const_nhds (x := (0 : X)))))
  refine ((tendsCAt_fixed.prodMk tendsCAt_id).smul_sub_post
    ((tendsCAt_const hq).prodMk tendsCAt_id) hd hf.tendsCAt le_rfl hk).congr
      (.of_forall fun _ => rfl) ?_
  exact .of_forall fun _ => map_zero _

/-- Ignore quadratic terms in parameters vanishing faster than inverse-root weight. -/
lemma taylor (hk : k ≠ ω) (hf : ContDiffAt ℝ (k+1+1) (Function.uncurry f) (0, x))
    (hq : Tendsto q l (𝓝 0)) (hs : Tendsto (fun i => s i • q i) l (𝓝 0)) :
    TendsCAt k l (fun i y => s i ^ 2 • (f (q i) y - f 0 y -
      fderiv ℝ (Function.uncurry f) (0, y) (q i, 0))) 0 x := by
  let F := Function.uncurry f
  let d p y := segDeriv F (0, y) (p, y)
  have hd : ContDiffAt ℝ (k+1) (Function.uncurry d) (0, x) := by
    have h : TendsCOn (k+1+1) l (fun _ => F) F (segment ℝ (0, x) (0, x)) := by
      rw [segment_same]; rintro _ rfl; exact hf.tendsCAt
    exact ((tendsCAt_fixed.prodMk tendsCAt_snd).segDeriv tendsCAt_id h le_rfl
      (by simp [hk])).contDiffAt
  refine ((first hk hd hq hs).clm_apply
    (tendsCAt_const (hs.prodMk_nhds (tendsto_const_nhds (x := (0 : X)))))).congr ?_ .rfl
  have cd := hf.tendsCAt (l := l)
  have lim : Tendsto (fun iy => ((0 : P), iy.2)) (l ×ˢ 𝓝 x) (𝓝 (0, x)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_snd
  filter_upwards [(tendsto_fst.prodMk
    (lim.prodMk_nhds ((hq.comp tendsto_fst).prodMk_nhds tendsto_snd))).eventually
    (cd.of_le le_add_self).eventually_segDeriv] with ⟨i, y⟩ he
  simp only [Function.comp_apply, Prod.mk_sub_mk, sub_zero, sub_self] at he
  dsimp only [d, F]
  rw [show (s i • q i, (0 : X)) = s i • (q i, 0) by simp, map_smul,
    smul_apply, smul_smul, ← sq, sub_apply,
    segDeriv_self, he]
  rfl

@[expose] def Small (l : Filter ι) (s : ι → ℝ) (q : ι → P) :=
  Tendsto q l (𝓝 0) ∧ Tendsto (fun i => s i • q i) l (𝓝 0)

lemma Small.pair {r : ι → ℝ} (h : Small l s q) (h' : Small l s r) :
    Small l s (fun i => (q i, r i)) :=
  ⟨h.1.prodMk_nhds h'.1, h.2.prodMk_nhds h'.2⟩

lemma small_zero : Small l s (fun _ => (0 : P)) :=
  ⟨tendsto_const_nhds, by simp [tendsto_const_nhds]⟩

lemma Small.mass (h : Small l s q) (m : ℝ) : Small l s (fun i => m • q i) :=
  ⟨by simpa using ((tendsto_const_nhds (x := m)).smul h.1),
   by simpa only [smul_comm _ m, smul_zero] using
     ((tendsto_const_nhds (x := m)).smul h.2)⟩

/-- Combine a direction constrained by exact zeros and one specified by
first derivative. -/
lemma blend {f : P × ℝ → X → E} {v : X → E} {r : ι → ℝ}
    (hk : k ≠ ω) (hf : ContDiffAt ℝ (k+1+1) (Function.uncurry f) (0, x))
    (hq : Small l s q) (hr : Small l s r)
    (ha : ∀ᶠ p : ι × X in l ×ˢ 𝓝 x, f (q p.1, 0) p.2 = 0)
    (hb : ∀ᶠ y in 𝓝 x, f 0 y = 0 ∧ HasDerivAt (fun t => f (0, t) y) (v y) 0)
    (m : ℝ) :
    TendsCAt k l (fun i y => s i ^ 2 • (f (m • q i, r i) y - r i • v y)) 0 x := by
  have a := hq.pair small_zero
  have b := (hq.mass m).pair hr
  refine ((taylor hk hf b.1 b.2).sub
    ((tendsCAt_fixed (c := m)).smul (taylor hk hf a.1 a.2))).congr ?_
      (.of_forall fun _ => by simp)
  have lim := (tendsto_const_nhds (x := (0 : P × ℝ))).prodMk_nhds
    (show Tendsto id (𝓝 x) _ from tendsto_id)
  filter_upwards [ha, tendsto_snd.eventually (hb.and
    (lim.eventually ((hf.of_le le_add_self).eventually (by simp))))]
      with ⟨i, y⟩ hy ⟨⟨hz, hd⟩, hc⟩
  have d := ((hc.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (f := fun t => (((0 : P), t), y)) ((hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : P) (0 : ℝ)).prodMk
      (hasFDerivAt_const y (0 : ℝ))).hasDerivAt).unique hd
  change fderiv ℝ (Function.uncurry f) (0, y) ((0, 1), 0) = v y at d
  dsimp only at hy hz ⊢
  simp only [hz, hy, sub_zero, zero_sub, smul_neg, sub_neg_eq_add]
  rw [show ((m • q i, r i), (0 : X)) = m • ((q i, 0), 0) + r i • ((0, 1), 0) by simp,
    map_add, map_smul, map_smul, d, smul_comm m, ← smul_add, add_comm (m • _), ← sub_sub,
    sub_add_cancel]

open Far.Model Real

lemma par_rpow {a : ℝ} (ha : a < 1) :
    Tendsto (fun R : ℝ => R ^ a • par R) atTop (𝓝 0) := by
  have hr := sub_pos.mpr ha
  refine Tendsto.congr' ?_ ((tendsto_rpow_atTop hr).inv_tendsto_atTop.prodMk_nhds
    (isLittleO_log_rpow_atTop hr).tendsto_div_nhds_zero)
  filter_upwards [eventually_gt_atTop 0] with R hR
  simp only [Pi.inv_apply, par, Prod.smul_mk, smul_eq_mul, rpow_sub hR, rpow_one]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  congr 1 <;> ring

lemma par_limit : Tendsto par atTop (𝓝 0) := by
  simpa using par_rpow zero_lt_one

lemma par_thin : Tendsto (fun R => √R • par R) atTop (𝓝 0) := by
  simp_rw [sqrt_eq_rpow]
  exact par_rpow (by norm_num)

lemma par_decay : Tendsto (fun R => √(R * √R) • par R) atTop (𝓝 0) := by
  refine Tendsto.congr' ?_ (par_rpow (a := 3 / 4) (by norm_num))
  filter_upwards [eventually_gt_atTop 0] with R hR
  rw [sqrt_mul hR.le, sqrt_eq_rpow, sqrt_eq_rpow, ← rpow_mul hR.le, ← rpow_add hR]
  norm_num

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Middle.Model.Tide
