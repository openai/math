module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Packet.Stencil
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOExact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEBanach
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Packet

open scoped Names

open_stabilization_methods

/-!
# The packet's physical representative: transport

Off the seam hypersurface divide through by the weight. We use
the weight cubed: the resulting quantity has a classical
derivative along paths, just by Sobolev embedding.

If bounded, strip estimates and interpolation then give improved
Sobolev regularity.

Provides TraceAPI (Hg3).
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix

section
open SmoothBranching.Extensions
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Packet

open SmoothBranching.Geometry SmoothBranching.Micro _root_.Set _root_.Filter Function
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

namespace Floe

open MeasureTheory

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Static coefficient at one time. -/
structure Satin {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : V 3 → E) : Prop where
  per : TPer a
  cd : ContDiff ℝ 10 a

lemma satin {k : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℝ → V 3 → E} (h : Smooth k a) (t) (hk : 10 ≤ k := by decide) :
    Satin (a t) :=
  ⟨h.per t,(h.of_le hk).slice t⟩

/-- Real scalar multiplier written as a matrix. -/
def tone (a : V 3 → ℝ) : V 3 → Matrix I I ℂ := fun x => a x • 1

def paint (a : V 3 → ℝ) : FOp 3 I I := vmulOp (tone a)

variable {a b : V 3 → ℝ} {X : V 3 → V 3} {w : FSeq 3 I} {s : ℝ}

lemma paint_eq (a) : paint (I := I) a = multiply (fun x => (a x : ℂ)) := by
  unfold paint multiply tone
  simp

lemma paint_add (a b) :
    paint (I := I) (a+b) = paint a + paint b := by
  unfold paint tone; simp [add_smul, ← map_add]
  rfl

lemma paint_zero : paint (I := I) 0 = 0 := by
  simpa using (paint_add (I := I) 0 0).symm

lemma paint_one (w : FSeq 3 I) : paint 1 w = w := by
  unfold paint tone; simp [vmulOp_const]
  exact DFunLike.congr_fun mmulOp_one w

lemma paint_comp (ha : Continuous a) (hb : Continuous b) (hw : Fits 1 w) :
    paint a (paint b w) = paint (a*b) w := by
  unfold paint tone
  rw [vmulOp_vmulOp _ _ hw]
  · simp [mul_comm,smul_smul]
  · exact ha.smul continuous_const
  · exact hb.smul continuous_const

namespace Satin

lemma tone_ok (ha : Satin a) : Satin (tone (I := I) a) :=
  ⟨fun x j => by unfold tone; rw [ha.per x j], ha.cd.smul contDiff_const⟩

lemma pow (ha : Satin a) (n : ℕ) : Satin (a^n) :=
  ⟨fun x j => by simp [ha.per x j], ha.cd.pow n⟩

lemma coord (h : Satin X) (i) : Satin (fun x => X x i) :=
  ⟨fun x j => by rw [h.per x j], contDiff_pi.mp h.cd i⟩

variable {L : V 3 → Matrix I I ℂ}

omit [DecidableEq I] in
lemma maps (h : Satin L) (s) (hs : |s| ≤ 10 := by norm_num) :
    Maps (vsob s) (vsob s) (vmulOp L) :=
  maps_vmulOp_sob (k := 10) h.per h.cd (by simpa using hs)

lemma maps_paint (ha : Satin a) (s) (hs : |s| ≤ 10 := by norm_num) :
    Maps (vsob s) (vsob s) (paint (I := I) a) :=
  ha.tone_ok.maps s hs

lemma comm (ha : Satin a) (hL : Satin L) (hw : Fits (vsob (-1)) w) :
    vmulOp L (paint a w) = paint a (vmulOp L w) := by
  have h := ha.tone_ok (I := I)
  have h₁ := matLp h.cd.continuous 2
  have h₂ := matLp hL.cd.continuous 2
  unfold paint
  rw [((hL.maps (-1)).comp (h.maps (-1))).vmulOp_comp h₂ h₁ hw,
    ((h.maps (-1)).comp (hL.maps (-1))).vmulOp_comp h₁ h₂ hw]
  simp [tone]

lemma pd_paint (ha : Satin a) (i) (w : FSeq 3 I) :
    vdiffOp i (paint a w) = paint (pd i a) w + paint a (vdiffOp i w) := by
  have h := ha.tone_ok (I := I)
  unfold paint
  rw [vdiffOp_vmulOp h.per (h.cd.of_le (by decide))]
  have he : pd i (tone (I := I) a) = tone (pd i a) := by
    funext x
    change pd i (a • fun _ : V 3 => (1 : Matrix I I ℂ)) x = _
    rw [pd_smul (ha.cd.differentiable (by decide) x) (differentiableAt_const _)]
    simp [tone,pd_const]
  rw [he]

lemma act_apply (X) (w : FSeq 3 I) :
    actField X w = ∑ i, paint (fun x => X x i) (vdiffOp i w) := by
  simp [actField,LinearMap.sum_apply,paint_eq]

lemma comm_field (ha : Satin a) (hX : Satin X) (hw : Fits 1 w) :
    actField X (paint a w) = paint (fun x => fderiv ℝ a x (X x)) w +
      paint a (actField X w) := by
  have hder i := (ha.cd.pd (m := 0) i (by decide)).continuous
  have he : paint (I := I) (fun x => fderiv ℝ a x (X x)) =
      ∑ i, paint ((fun x => X x i) * pd i a) := by
    unfold paint
    rw [← map_sum]
    congr 1
    funext x
    simp only [tone,fderiv_apply_eq_sum_pd,Finset.sum_apply,Finset.sum_smul,
      Pi.mul_apply,smul_eq_mul]
  rw [act_apply,act_apply,map_sum,he,LinearMap.sum_apply,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := hX.coord i
  rw [ha.pd_paint,map_add,paint_comp hi.cd.continuous (hder i) hw,add_right_inj]
  exact ha.comm hi.tone_ok ((bd_vdiffOp_sob _ _).maps.ap (by simpa using hw))

omit [DecidableEq I] in
lemma eval (h : Satin L) (hw : Fits (vsob 2) w) (x) :
    vsynth (vmulOp L w) x = L x *ᵥ vsynth w x :=
  congrFun (hw.vsynth_vmulOp (k := 10) (by norm_num) h.per h.cd (by norm_num)) x

lemma eval_paint (ha : Satin a) (hw : Fits (vsob 2) w) (x) :
    vsynth (paint a w) x = a x • vsynth w x := by
  rw [paint,ha.tone_ok.eval hw]
  simp [tone,Matrix.smul_mulVec]

lemma eval_field (hX : Satin X) (hw : Fits (vsob 3) w) (x) :
    vsynth (actField X w) x = fderiv ℝ (vsynth w) x (X x) := by
  rw [act_apply,map_sum,Finset.sum_apply,fderiv_apply_eq_sum_pd]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd j := (bd_vdiffOp_sob 2 j).maps.ap (x := w) (by norm_num; exact hw)
  rw [(hX.coord i).eval_paint (hd i),pd_vsynth (hw.summable_vsob (by norm_num))
    (fun j => (hd j).summable_vsob (by norm_num))]

end Satin

section
omit [DecidableEq I]

lemma reg3 (hw : Fits (vsob 3) w) : ContDiff ℝ 1 (vsynth w) :=
  hw.contDiff_vsynth (k := 1) (by norm_num)

omit [Fintype I] in
lemma norm2 (r : ℝ) : ∃ C : ℝ, ∀ w : FSeq 3 I, Ball (vsob 2) w r → ∀ x i, ‖vsynth w x i‖ ≤ C := by
  obtain ⟨d,hd⟩ : Fits (sob 2 (n := 3))⁻¹ 1 := fits_one_sob (by norm_num)
  exact ⟨_,fun w hw x i => (hw.pr i).synth_le hd x⟩

lemma bound2 (r : ℝ) : ∃ C : ℝ, ∀ w : FSeq 3 I, Ball (vsob 2) w r → ∀ x, ‖vsynth w x‖ ≤ C := by
  obtain ⟨C,hC⟩ := norm2 (I := I) r
  refine ⟨|C|,fun w hw x => (pi_norm_le_iff_of_nonneg (abs_nonneg C)).mpr fun i =>
    (hC w hw x i).trans (le_abs_self _)⟩

lemma chain {T : Set ℝ} (hT : Convex ℝ T) {f g : ℝ → FSeq 3 I}
    (hd : PathDerivOn T f g) (hg : FitsOn T (vsob 2) g)
    {t} (ht : t ∈ T) (hf : Fits (vsob 3) (f t))
    {x : ℝ → V 3} {v} (hx : HasDerivWithinAt x v T t) :
    HasDerivWithinAt (fun s => vsynth (f s) (x s))
      (vsynth (g t) (x t) + fderiv ℝ (vsynth (f t)) (x t) v) T t := by
  have hspace := ((reg3 hf).differentiable (by decide) (x t)).hasFDerivAt.comp_hasDerivWithinAt t hx
  rw [hasDerivWithinAt_iff_tendsto_slope] at hspace ⊢
  have htime : Tendsto (fun s => vsynth (slope f t s) (x s)) (𝓝[T \ {t}] t)
      (𝓝 (vsynth (g t) (x t))) := by
    rw [tendsto_pi_nhds]
    intro i
    have hq := (hg.fits ht).pr i
    obtain ⟨r,hr⟩ := hg
    have hp : Tendsto (fun s => pr i (slope f t s)) _ (𝓝 (pr i (g t))) :=
      tendsto_pi_nhds.mpr fun k => tendsto_pi_nhds.mp (hd.slope_lim ht) (k,i)
    have hm := synth_uniform (fits_one_sob (by norm_num)) hp
      ((hd.slope_eventually hT hr ht).mono fun s hs => hs.pr i)
    exact hm.tendsto_comp (continuous_synth (hq.summable_sob (by norm_num))).continuousAt
      (hx.continuousWithinAt.mono sdiff_subset)
  apply (htime.add hspace).congr
  intro s
  simp only [slope_def_module,LinearMap.map_smul_of_tower,map_sub,
    Pi.smul_apply,Pi.sub_apply,Function.comp_apply,← smul_add,sub_add_sub_cancel]

end

/-! ## Space-time -/

variable {a : ℝ → V 3 → ℝ} {X : ℝ → V 3 → V 3} {P : ℝ}

/-- Total derivative. -/
def melt (a : ℝ → V 3 → ℝ) (X : ℝ → V 3 → V 3) (t x) :=
  fderiv ℝ (uncurry a) (t,x) (1,X t x)

lemma split (ha : Smooth 11 a) (X t) :
    melt a X t = melt a 0 t + fun x => fderiv ℝ (a t) x (X t x) := by
  funext x
  have h := (ha.cd.differentiable (by decide) (t,x)).hasFDerivAt.comp x
    ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
  change HasFDerivAt (a t) _ x at h
  rw [Pi.add_apply,h.fderiv]
  change _ = (fderiv ℝ _ (t,x)) (1,0) + (fderiv ℝ _ (t,x)) (0,X t x)
  rw [← map_add]
  simp [melt]

lemma jac {k : ℕ} (ha : Smooth (k+1) a) :
    Smooth k (fun t x => fderiv ℝ (uncurry a) (t,x)) := by
  refine ⟨ha.cd.fderiv_right (by simp),fun t x j => ?_⟩
  have he : (fun z => uncurry a (z + (0,grid j))) = uncurry a := by
    funext z
    simpa [uncurry] using ha.per z.1 z.2 j
  have h := congrArg (fun f => fderiv ℝ f (t,x)) he
  simpa [fderiv_comp_add_right] using h

lemma smooth_rate (ha : Smooth 11 a) (hX : Smooth 10 X) :
    Smooth 10 (melt a X) :=
  ⟨(jac (k := 10) ha).cd.clm_apply (contDiff_const.prodMk hX.cd),
    fun t x j => by unfold melt; rw [hX.per t x j]; exact DFunLike.congr_fun ((jac (k := 10) ha).per t x j) _⟩

lemma smooth_time (ha : Smooth 11 a) : Smooth 10 (melt a 0) :=
  smooth_rate ha ⟨contDiff_const,fun _ _ _ => rfl⟩

lemma paint_maps (ha : Smooth 10 a) (s) (hs : |s| ≤ 10 := by norm_num) :
    MapsOn (Slab P) (vsob s) (vsob s) (fun t => paint (I := I) (a t)) :=
  physical_maps (ha.post (f := fun u => u • 1) (contDiff_id.smul contDiff_const)) s (by simpa using hs)

lemma paint_path (ha : Smooth 11 a) :
    EntryDerivOn (Slab P) (fun t => paint (I := I) (a t)) (fun t => paint (melt a 0 t)) := by
  rintro ⟨k,i⟩ ⟨l,j⟩ t ht
  let c := (1 : Matrix I I ℂ) i j
  simp only [paint, mat_vmulOp]
  refine analyze_param_deriv isPreconnected_Icc
    (f := fun t x => a t x • c) (g := fun t x => melt a 0 t x • c)
    (ha.cd.continuous.smul continuous_const).continuousOn
    ((smooth_time ha).cd.continuous.smul continuous_const).continuousOn ?_ ht _
  intro t _ x
  have h := (ha.cd.differentiable (by decide) (t,x)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id _).prodMk (hasDerivAt_const t x))
  exact h.hasDerivWithinAt.smul_const c

lemma field_maps (hX : Smooth 10 X) (s) (hs : |s| ≤ 10 := by norm_num) :
    MapsOn (Slab P) (vsob (s+1)) (vsob s) (fun t => actField (I := I) (X t)) := by
  have he : (fun t => actField (I := I) (X t)) =
      ∑ i, fun t => paint (fun x => X t x i) ∘ₗ vdiffOp i := by
    funext t
    simp [actField,paint_eq,Finset.sum_apply]
  rw [he]
  refine Finset.sum_induction _ _ (fun _ _ => MapsOn.add) MapsOn.zero fun i _ => ?_
  exact (paint_maps (hX.post (f := (· i)) (by fun_prop)) s hs).comp
    (MapsOn.const (bd_vdiffOp_sob _ _).maps)

end Floe

/-! ## Evolution of the weighted quantity -/
namespace Singular
open SmoothBranching.Stab.Packet.Singular

open Floe

variable {I : Type} [Fintype I] [DecidableEq I]
variable (u : Singular I)

def layer (n : ℕ) (t) := paint (u.b t ^ n) (u.y t)

def frost (t) := paint (u.b t ^ 2) (u.e t)

def glint (t x) := ((u.b t x)^3)⁻¹ • vsynth (u.layer 3 t) x

def fleck (t x) := ((u.b t x)^2)⁻¹ • vsynth (u.frost t) x

def cross (t x) := 3 * melt u.b u.v t x

def rhs (t) :=
  paint (u.cross t) (u.layer 2 t) +
    (vmulOp (u.L t) (u.layer 3 t) - actField (u.v t) (u.layer 3 t) +
      paint (u.b t) (u.frost t))

namespace Good
open SmoothBranching.Stab.Packet.Singular.Good
variable {u} (h : u.Good)
include h

lemma b11 : Smooth 11 u.b := h.reg_b.of_le (by decide)
lemma b10 : Smooth 10 u.b := h.reg_b.of_le (by decide)
lemma b (t) : Satin (u.b t) := satin h.reg_b t
lemma v10 : Smooth 10 u.v := h.reg_v.of_le (by decide)

lemma cross10 : Smooth 10 u.cross :=
  (smooth_rate h.b11 h.v10).post (f := (3 * ·)) (by fun_prop)

lemma path_fits (s) (hs : s ≤ 12/100 := by norm_num) :
    FitsOn u.T (vsob s) u.y :=
  (wpg_fitsOn h.path).wmono (vsob_mono hs)

variable {t : ℝ}

lemma L2 (ht : t ∈ u.T) : Fits 1 (u.y t) := by
  rw [← vsob_zero]; exact (h.path_fits 0).fits ht

lemma layers (n : ℕ) (s : ℝ) (hs : s ≤ n := by norm_num) (hn : n ≤ 3 := by decide) :
    FitsOn u.T (vsob s) (u.layer n) := by
  unfold layer
  simpa only [paint_eq,Pi.pow_apply,Complex.ofReal_pow] using
    (wpg_fitsOn (h.weights n hn)).wmono (vsob_mono hs)

lemma frost_fits (s) (hs : s ≤ 3 := by norm_num) : FitsOn u.T (vsob s) u.frost := by
  unfold frost
  simpa only [paint_eq,Pi.pow_apply,Complex.ofReal_pow] using
    (wpg_fitsOn h.err_weight).wmono (vsob_mono hs)

lemma rhs_fits : FitsOn u.T (vsob 2) u.rhs :=
  ((paint_maps h.cross10 2).ap (h.layers 2 2)).add
    ((((physical_maps h.reg_L 2).ap (h.layers 3 2)).sub
      ((field_maps h.v10 2).ap (h.layers 3 (2+1)))).add
      ((paint_maps h.b10 2).ap (h.frost_fits 2)))

lemma melt_pow (t) : melt (u.b ^ 3) u.v t = u.cross t * u.b t ^ 2 := by
  funext x
  change fderiv ℝ (uncurry u.b ^ 3) _ _ = _
  rw [fderiv_pow _ (h.b11.cd.differentiable (by decide) _)]
  norm_num [cross,melt,uncurry]
  ring

lemma layer_path : PathDerivOn u.T (u.layer 3) u.rhs := by
  have hc : Smooth 11 (u.b ^ 3) := h.b11.post (f := (· ^ 3)) (by fun_prop)
  have he := wpg_fitsOn h.err
  have hder := (paint_path hc).apply (convex_Icc _ _)
    (paint_maps (hc.of_le (by decide)) (-1)) (paint_maps (smooth_time hc) (-1))
    h.ode (h.path_fits (-1))
    ((((physical_maps h.reg_L (-1)).ap (h.path_fits (-1))).sub
      ((field_maps h.v10 (-1)).ap (h.path_fits (-1+1)))).add
      (he.wmono (vsob_mono (by norm_num))))
  refine hder.congr_deriv fun t ht => ?_
  simp only [Pi.add_apply,instant_apply,rhs,layer,frost]
  have hy := h.L2 ht
  have he₀ : Fits 1 (u.e t) := by rw [← vsob_zero]; exact (he.fits ht).vmono (by norm_num)
  have hb := h.b t
  have hd := hb.pow 3
  have hb2 := (hb.pow 2).cd.continuous
  rw [map_add,map_sub,
    paint_comp (satin h.cross10 t).cd.continuous hb2 hy, ← h.melt_pow,Floe.split hc u.v,
    paint_add, LinearMap.add_apply,
    paint_comp hb.cd.continuous hb2 he₀,← pow_succ',
    hd.comm (satin h.reg_L t) ((h.path_fits (-1)).fits ht),
    hd.comm_field (satin h.v10 t) hy]
  simp only [Pi.pow_apply]
  abel

omit h in
lemma restore (t x) (hb : u.b t x ≠ 0) :
    vsynth (u.layer 3 t) x = (u.b t x)^3 • u.glint t x := by
  rw [glint,smul_smul,mul_inv_cancel₀ (pow_ne_zero _ hb),one_smul]

lemma restore_two (ht : t ∈ u.T) (x) (hb : u.b t x ≠ 0) :
    vsynth (u.layer 2 t) x = (u.b t x)^2 • u.glint t x := by
  have h₀ := h.b t
  have he : paint (u.b t) (u.layer 2 t) = u.layer 3 t := by
    unfold layer
    rw [paint_comp h₀.cd.continuous (h₀.pow 2).cd.continuous (h.L2 ht),← pow_succ']
  apply smul_right_injective _ hb
  dsimp only
  rw [← h₀.eval_paint ((h.layers 2 2).fits ht),he,restore t x hb,smul_smul,← pow_succ']

lemma transport (ht : t ∈ u.T) {x} (hx : HasDerivWithinAt x (u.v t (x t)) u.T t)
    (hb : u.b t (x t) ≠ 0) :
    HasDerivWithinAt (fun s => u.glint s (x s))
      (u.L t (x t) *ᵥ u.glint t (x t) + u.fleck t (x t)) u.T t := by
  have hc : Smooth 11 (u.b ^ 3) := h.b11.post (f := (· ^ 3)) (by fun_prop)
  have hd : HasDerivWithinAt (fun s => u.b s (x s)^3)
      (melt (u.b ^ 3) u.v t (x t)) u.T t := by
    have hk := (hc.cd.differentiable (by decide) (t,x t)).hasFDerivAt.comp_hasDerivWithinAt t
      ((hasDerivWithinAt_id t _).prodMk hx)
    exact hk
  have hy := (h.layers 3 3).fits ht
  have hm := chain (convex_Icc _ _) h.layer_path h.rhs_fits ht hy hx
  rw [h.melt_pow] at hd
  apply ((hd.inv (pow_ne_zero _ hb)).smul hm).congr_deriv
  simp only [rhs,map_add,map_sub,Pi.add_apply,Pi.sub_apply,Pi.inv_apply,fleck,Pi.mul_apply,
    Pi.pow_apply]
  rw [(satin h.cross10 t).eval_paint ((h.layers 2 2).fits ht),
    (satin h.reg_L t).eval ((h.layers 3 2).fits ht),
    (satin h.v10 t).eval_field hy,(h.b t).eval_paint ((h.frost_fits 2).fits ht),
    restore _ _ hb,h.restore_two ht _ hb,Matrix.mulVec_smul]
  match_scalars <;> field_simp <;> ring

lemma right : u.P ∈ u.T := right_mem_Icc.mpr h.pos.le

lemma periodic (t) : TPer (u.glint t) := by
  intro x j
  rw [glint,glint,(h.b t).per x j,tper_vsynth _ x j]

lemma cont (ht : t ∈ u.T) : ContinuousOn (u.glint t) {x | u.b t x ≠ 0} :=
  ((h.b t).cd.continuous.continuousOn.pow 3).inv₀ (fun _ hx => pow_ne_zero _ hx) |>.smul
    (reg3 ((h.layers 3 3).fits ht)).continuous.continuousOn

lemma bounded_jump : ∃ C, ∀ x, u.b u.P x ≠ 0 → ‖u.glint u.P x - u.z • u.glint 0 x‖ ≤ C := by
  have hj := h.jump.vmono (show (2:ℝ) ≤ 3 by norm_num)
  obtain ⟨r,hr⟩ := id hj
  obtain ⟨C,hC⟩ := bound2 (I := I) r
  refine ⟨C,fun x hx => ?_⟩
  have hx' : u.b 0 x ≠ 0 := by rwa [← h.seam_b]
  have he := ((h.b u.P).pow 3).eval_paint hj x
  rw [Pi.pow_apply,map_sub,map_smul,map_sub,map_smul,Pi.sub_apply,Pi.smul_apply] at he
  change vsynth (u.layer 3 u.P) x - _ = _ at he
  rw [restore _ _ hx,h.seam_b] at he
  change _ - u.z • vsynth (u.layer 3 0) x = _ at he
  rw [restore _ _ hx',smul_comm u.z,← smul_sub] at he
  rw [smul_right_injective _ (pow_ne_zero _ hx') he]
  exact hC _ hr x

end Good
end Singular

/-! ## Strip estimate -/
namespace Floe

open MeasureTheory

def strip (t x : ℝ) := t^2 / (x^2 + t^2)

structure Edge (b : V 3 → ℝ) extends Satin b where
  grad (x) : b x = 0 → grad b x ≠ 0

namespace Edge

variable {b : V 3 → ℝ} (h : Edge b)
include h

lemma cd' (i) : ContDiff ℝ 1 (pd i b) := h.cd.pd i (by decide)

lemma pos : ∃ c, 0 < c ∧ ∀ x, c ≤ b x ^ 2 + ∑ i, pd i b x ^ 2 := by
  let D x := b x ^ 2 + ∑ i, pd i b x ^ 2
  have hc : Continuous D :=
    (h.cd.continuous.pow 2).add (continuous_finsetSum _ (fun i _ => (h.cd' i).continuous.pow 2))
  obtain ⟨x,_,hx⟩ := cell_compact.exists_isMinOn ⟨0, by simp [cell]⟩ hc.continuousOn
  refine ⟨D x, ?_,fun y => ?_⟩
  · by_cases he : b x = 0
    · obtain ⟨i,hi⟩ := Function.ne_iff.mp (h.grad x he)
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (Finset.sum_pos' (fun _ _ => sq_nonneg _)
        ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩)
    unfold D
    positivity
  · obtain ⟨y,hy,j,rfl⟩ := cell_repr y
    simp only [h.per y j,h.per.pd _ y j]
    exact hx hy

lemma cont_strip {t : ℝ} (ht : 0 < t) : Continuous (fun x => strip t (b x)) :=
  continuous_const.div ((h.cd.continuous.pow 2).add continuous_const) fun _ => by positivity

lemma by_parts (i) :
    ∃ C : ℝ, ∀ t : ℝ, 0 < t → ∫ x, strip t (b x) * pd i b x ^ 2 ∂tvol ≤ t*C := by
  have hc := ((h.cd' i).pd (m := 0) i (by decide)).continuous
  refine ⟨∫ x, 2 * |pd i (pd i b) x| ∂tvol, fun t ht => ?_⟩
  let g (y : ℝ) := t * Real.arctan (y / t)
  have hg y : HasDerivAt g (strip t y) y := by
    apply ((((hasDerivAt_id' y).div_const t).arctan).const_mul t).congr_deriv
    unfold strip
    field_simp
    ring
  have hd : ContDiff ℝ 1 (g ∘ b) := contDiff_const.mul
    (Real.contDiff_arctan.comp ((h.cd.of_le (by decide)).div_const t))
  let f := (g ∘ b) * pd i b
  have hp : TPer f := fun x j => by simp only [f,Pi.mul_apply,comp_apply,h.per x j,h.per.pd i x j]
  have hf : ContDiff ℝ 1 f := hd.mul (h.cd' i)
  have e (x) : pd i f x = strip t (b x) * pd i b x ^ 2 + g (b x) * pd i (pd i b) x := by
    rw [pd_mul (hd.differentiable (by decide) x) ((h.cd' i).differentiable (by decide) x),
      pd_comp (hg _).differentiableAt (h.cd.differentiable (by decide) x),
      (hg _).hasFDerivAt.fderiv]
    simp; ring
  have hint := integrable_tvol (hf.pd (m := 0) i (by decide)).continuous
  have hj : Integrable (fun x => t * (2 * |pd i (pd i b) x|)) tvol :=
    integrable_tvol (continuous_const.mul (continuous_const.mul hc.abs))
  conv_rhs => rw [← integral_const_mul, ← zero_add (∫ _, _ ∂tvol : ℝ), ← hp.integral_pd hf i]
  rw [← integral_add hint hj]
  refine integral_mono (integrable_tvol ((h.cont_strip ht).mul ((h.cd' i).continuous.pow 2)))
    (hint.add hj) fun x => ?_
  rw [e,add_assoc,le_add_iff_nonneg_right,← neg_le_iff_add_nonneg']
  refine (neg_le_abs _).trans ?_
  rw [abs_mul, ← mul_assoc]
  gcongr
  unfold g
  rw [abs_mul,abs_of_pos ht]
  apply mul_le_mul_of_nonneg_left _ ht.le
  rw [abs_le]
  constructor
  · linarith [Real.neg_pi_div_two_lt_arctan (b x/t),Real.pi_le_four]
  · linarith [Real.arctan_lt_pi_div_two (b x/t),Real.pi_le_four]

lemma bound :
    ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 → ∫ x, strip t (b x) ∂tvol ≤ t*C := by
  choose C hC using h.by_parts
  obtain ⟨c,hc,hc'⟩ := h.pos
  refine ⟨(1 + ∑ i, C i)/c,fun t ht ht' => ?_⟩
  rw [← mul_div_assoc,le_div_iff₀ hc,mul_add,mul_one,Finset.mul_sum]
  apply le_trans _ (add_le_add le_rfl (Finset.sum_le_sum fun i _ => hC i t ht))
  have he (i) : Integrable (fun x => strip t (b x) * pd i b x ^ 2) tvol :=
    integrable_tvol ((h.cont_strip ht).mul ((h.cd' i).continuous.pow 2))
  have hj := integrable_finsetSum Finset.univ (fun i _ => he i)
  have hu : t = ∫ _ : V 3, t ∂tvol := by simp
  rw [← integral_mul_const, ← integral_finsetSum _ (fun i _ => he i)]
  conv_rhs => lhs; rw [hu]
  rw [← integral_add (integrable_const _) hj]
  refine integral_mono ((integrable_tvol (h.cont_strip ht)).mul_const _)
    ((integrable_const t).add hj) fun x => ?_
  apply le_trans (mul_le_mul_of_nonneg_left (hc' x) (by unfold strip; positivity))
  rw [mul_add,Finset.mul_sum]
  apply add_le_add _ le_rfl
  apply le_trans _ (show t^2 ≤ t by nlinarith)
  unfold strip
  field_simp
  exact le_add_of_nonneg_right (sq_nonneg _)

lemma outside : ∀ᵐ x ∂tvol, b x ≠ 0 := by
  let f := Set.indicator {x | b x = 0} (fun _ => (1 : ℝ))
  have hi : Integrable f tvol :=
    (integrable_const 1).indicator (measurableSet_eq_fun h.cd.continuous.measurable measurable_const)
  have hp : 0 ≤ f := fun x => Set.indicator_nonneg (fun _ _ => zero_le_one) x
  obtain ⟨C,hC⟩ := h.bound
  have hz : (∫ x, f x ∂tvol) ≤ 0 := by
    have hc : Tendsto (fun t => t*C) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x := 𝓝 (0 : ℝ)))).mul_const C)
    apply ge_of_tendsto hc
    filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t ht
    apply le_trans _ (hC t ht.1 ht.2)
    refine integral_mono hi (integrable_tvol (h.cont_strip ht.1)) fun x => ?_
    by_cases hx : b x = 0
    · simp [f,hx,strip,ht.1.ne']
    · simp [f,hx,strip]; positivity
  filter_upwards [(integral_eq_zero_iff_of_nonneg hp hi).mp
    (hz.antisymm (integral_nonneg hp))] with x hx he
  simp [f,he] at hx

end Edge

variable {I : Type} [Fintype I] [DecidableEq I]

open scoped ENNReal

lemma multiply_mem {a : V 3 → ℂ} (ha : Continuous a)
    {f : V 3 → I → ℂ} (hf : MemLp f 2 tvol) :
    MemLp (fun x => a x • f x) 2 tvol ∧
    multiply a (vanalyze f) = vanalyze (fun x => a x • f x) := by
  let L (x) := a x • (1 : Matrix I I ℂ)
  have h : Continuous L := ha.smul continuous_const
  have hm : MemLp (fun x => L x *ᵥ f x) 2 tvol := (matLp h ∞).mulVec hf
  rw [multiply,vmulOp_vanalyze (matLp h _) hf]
  simp only [L,Matrix.smul_mulVec,Matrix.one_mulVec] at *
  exact ⟨hm,trivial⟩

lemma paint_mem {a : V 3 → ℝ} (ha : Continuous a)
    {f : V 3 → I → ℂ} (hf : MemLp f 2 tvol) :
    MemLp (fun x => a x • f x) 2 tvol ∧
    paint a (vanalyze f) = vanalyze (fun x => a x • f x) := by
  simpa only [paint_eq,Function.comp_def,Complex.coe_smul] using multiply_mem (Complex.continuous_ofReal.comp ha) hf

end Floe

/-! ## Identification -/
namespace Singular.Good
open SmoothBranching.Stab.Packet.Singular SmoothBranching.Stab.Packet.Singular.Good
open MeasureTheory Floe
variable {I : Type} [Fintype I] [DecidableEq I] {u : Singular I} (h : u.Good)
include h

lemma edge (t) : Edge (u.b t) := ⟨h.b _,h.grad _⟩

lemma grain {t} (ht : t ∈ u.T) :
    MemLp (u.glint t) 2 tvol ∧ vanalyze (u.glint t) = u.y t := by
  obtain ⟨f,_,hf,he⟩ := (h.L2 ht).exists_vanalyze
  obtain ⟨hm,hp⟩ := paint_mem ((h.b t).pow 3).cd.continuous hf
  rw [he] at hp
  have hy := (h.layers 3 3).fits ht
  have hv := (vanalyze_inj (memLp_tvol (reg3 hy).continuous _) hm).mp
    ((vanalyze_vsynth (fun i => (hy.pr i).summable_sob (by norm_num))).trans hp)
  have hd : f =ᵐ[tvol] u.glint t := by
    filter_upwards [hv, (h.edge t).outside] with x hd hb
    rw [glint,hd,Pi.pow_apply,smul_smul,inv_mul_cancel₀ (pow_ne_zero _ hb),one_smul]
  have hg := hf.ae_eq hd
  exact ⟨hg, ((vanalyze_inj hg hf).mpr hd.symm).trans he⟩

lemma test {a : V 3 → ℂ} {f : V 3 → I → ℂ}
    (ha : TPer a) (hac : Continuous a) (hf : TPer f) (hfc : Continuous f) :
    pair (multiply a (u.y u.P)) (vanalyze f) =
      ∫ x in cell, star (a x • u.glint u.P x) ⬝ᵥ f x := by
  obtain ⟨hm,hp⟩ := h.grain h.right
  obtain ⟨hn,hq⟩ := multiply_mem hac hm
  rw [← hp,hq,pair_vanalyze hn (memLp_tvol hfc _)]
  rw [show cell = Metric.closedBall 0 (1/2) by ext; simp [cell]]
  symm
  exact TPer.integral_closedBall (fun x j => by rw [ha x j,h.periodic _ x j,hf x j]) _

end Singular.Good

/-! ## From bounded to improved Sobolev -/
namespace Floe

open MeasureTheory

variable {I : Type} [Fintype I] [DecidableEq I]
variable {b : V 3 → ℝ} {t : ℝ} {y : FSeq 3 I}

lemma paint_bd (hb : Continuous b) {c} (hc : ∀ x, |b x| ≤ c) :
    Bd 1 1 (paint (I := I) b) c := by
  apply bd_vmulOp_of_sq (matLp (hb.smul continuous_const) _) ((abs_nonneg _).trans (hc 0))
  refine Eventually.of_forall fun x v => ?_
  rw [Finset.mul_sum]
  change ∑ j, ‖((b x • (1 : Matrix I I ℂ)) *ᵥ v) j‖ ^ 2 ≤ _
  simp only [Pi.smul_apply,Matrix.smul_mulVec,Matrix.one_mulVec,norm_smul,Real.norm_eq_abs,mul_pow]
  gcongr
  exact hc _

def stripInv (t x : ℝ) := x/(x^2+t^2)

def blur (b : V 3 → ℝ) (y : FSeq 3 I) (t) := paint (stripInv t ∘ b) (paint b y)

lemma strip_mem (ht : 0 < t) (x) : strip t x ∈ Icc 0 1 := by
  unfold strip
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (sq_nonneg _))⟩

lemma stripInv_le (ht : 0 < t) (x) : |stripInv t x| ≤ 1/t := by
  rw [abs_le]
  unfold stripInv
  constructor <;> field_simp <;> nlinarith [sq_nonneg (x+t),sq_nonneg (x-t)]

lemma shine (hb : Satin b) (ht : 0 < t) : Satin (stripInv t ∘ b) :=
  ⟨fun x j => by simp only [comp_apply,hb.per x j],
   hb.cd.div ((hb.cd.pow 2).add contDiff_const) fun x => by positivity⟩

lemma shine_pd (hb : Satin b) (i : Fin 3) :
    ∃ C : ℝ, ∀ t : ℝ, 0 < t → ∀ x, |pd i (stripInv t ∘ b) x * b x| ≤ C/t := by
  obtain ⟨C,hC⟩ := (hb.per.pd i).exists_bound
    ((hb.cd.pd (m := 0) i (by decide)).continuous)
  refine ⟨C,fun t ht x => ?_⟩
  have hd (z : ℝ) :
      HasDerivAt (stripInv t) ((2 * strip t z - 1) / (z^2+t^2)) z := by
    apply ((hasDerivAt_id' z).div (((hasDerivAt_id' z).pow 2).add_const (t^2))
      (by dsimp; positivity)).congr_deriv
    unfold strip
    dsimp
    field_simp
    ring
  rw [pd_comp (hd _).differentiableAt (hb.cd.differentiable (by decide) x),
    (hd _).hasFDerivAt.fderiv]
  have hh : |2 * strip t (b x) - 1| ≤ 1 := by
    obtain ⟨_,_⟩ := strip_mem ht (b x)
    rw [abs_le]
    constructor <;> linarith
  change |pd i b x * ((2 * strip t (b x) - 1) / (b x^2+t^2)) * b x| ≤ _
  rw [mul_assoc, div_mul_eq_mul_div, mul_div_assoc, abs_mul,abs_mul]
  rw [show C/t = C*(1*(1/t)) by ring]
  gcongr
  · exact (norm_nonneg _).trans (hC x)
  · exact hC x
  · exact stripInv_le ht _

lemma blur_one (hb : Satin b) (hy : Fits 1 y) (hz : Fits (vsob 1) (paint b y)) :
    ∃ C : ℝ, ∀ t, 0 < t → Ball (vsob 1) (blur b y t) (C/t) := by
  obtain ⟨A,ha⟩ := hy
  obtain ⟨B,hB⟩ := hz
  have h₀ := hB.vmono (show (0:ℝ) ≤ 1 by norm_num)
  rw [vsob_zero] at h₀
  choose M hM using shine_pd hb
  let m i := M i * A + B
  refine ⟨Real.sqrt (B^2 + ∑ i, m i^2),fun t ht => ?_⟩
  have h := shine hb ht
  have hd := paint_bd (I := I) h.cd.continuous (fun x => stripInv_le ht _)
  rw [← one_mul (vsob 1)]
  apply (hd.ap h₀).of_vdiffOp (b := fun i => m i/t) _ (by positivity)
  · simp_rw [div_pow, ← Finset.sum_div]
    rw [Real.sq_sqrt (by positivity)]
    exact le_of_eq (by ring)
  intro i
  have hc := (h.cd.pd (m := 0) i (by decide)).continuous
  have hi := (bd_vdiffOp_sob 0 i).ap (x := paint b y) (r := B) (by simpa using hB)
  rw [vsob_zero,one_mul] at hi
  rw [h.pd_paint, paint_comp hc hb.cd.continuous ha.fits]
  exact (((paint_bd (hc.mul hb.cd.continuous) (hM i t ht)).ap ha).add
    (hd.ap hi)).mono (by unfold m; exact le_of_eq (by ring))

lemma blur_surplus (hb : Edge b) {f : V 3 → I → ℂ}
    (hf : MemLp f 2 tvol) {M : ℝ} (hm : ∀ᵐ x ∂tvol, ‖f x‖ ≤ M) :
    ∃ C : ℝ, ∀ t, 0 < t → t ≤ 1 →
      Ball 1 (vanalyze f - blur b (vanalyze f) t) (C * Real.sqrt t) := by
  obtain ⟨B,hB⟩ := hb.bound
  let d : ℝ := Fintype.card I * M^2
  have hd : 0 ≤ d := by unfold d; positivity
  refine ⟨Real.sqrt (d*|B|), fun t ht ht' => ?_⟩
  obtain ⟨hg,hg'⟩ := paint_mem (hb.cont_strip ht) hf
  have he : (strip t ∘ b) + (stripInv t ∘ b) * b = 1 := by
    funext x
    simp only [Pi.add_apply,Pi.mul_apply,comp_apply,strip,stripInv,Pi.one_apply]
    field_simp
    ring
  have he' : vanalyze f - blur b (vanalyze f) t = paint (fun x => strip t (b x)) (vanalyze f) := by
    rw [sub_eq_iff_eq_add,blur,paint_comp (shine hb.toSatin ht).cd.continuous
      hb.cd.continuous (fits_vanalyze hf),← LinearMap.add_apply,← paint_add]
    rw [show (fun x => strip t (b x)) + _ = _ from he,paint_one]
  rw [he',hg',(ball_vanalyze_iff hg)]
  refine ⟨by positivity,?_⟩
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt ht.le]
  calc
    _ ≤ ∫ x, strip t (b x) * d ∂tvol := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun x =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _) ((integrable_tvol
          (hb.cont_strip ht)).mul_const _) ?_
      filter_upwards [hm] with x hx
      rw [show d = ∑ _i : I, M^2 by simp [d], Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Pi.smul_apply,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
      obtain ⟨h₁,h₂⟩ := strip_mem ht (b x)
      gcongr
      · nlinarith
      · exact (norm_le_pi_norm _ _).trans hx
    _ ≤ _ := by
      rw [integral_mul_const, show d * |B| * t = t * |B| * d by ring]
      exact mul_le_mul_of_nonneg_right ((hB t ht ht').trans
        (mul_le_mul_of_nonneg_left (le_abs_self _) ht.le)) hd

omit [Fintype I] [DecidableEq I] in
lemma dyad {g : ℝ → FSeq 3 I} {A B : ℝ}
    (h : ∀ t : ℝ, 0 < t → Ball (vsob 1) (g t) (A/t))
    (k : ∀ t : ℝ, 0 < t → t ≤ 1 → Ball 1 (y - g t) (B * Real.sqrt t)) :
    Fits (vsob (29/100)) y := by
  let s : ℝ := 29/100
  let a : ℝ := (1-s)/2 - s
  have hs : s ∈ Icc (0:ℝ) 1 := by constructor <;> norm_num [s]
  have ha : 0 < a := by norm_num [a,s]
  have hA := h 1 one_pos
  have hB := k 1 one_pos le_rfl
  rw [div_one] at hA
  rw [Real.sqrt_one,mul_one] at hB
  have h₁ := hA.nonneg
  have h₂ := hB.nonneg
  let C := (2*B)^(1-s)*(3*A)^s
  have step {t} (ht : 0 < t) (ht' : t ≤ 1) :
      Ball (vsob s) (g (t/2) - g t) (C * t^a) := by
    have hh : Ball (vsob 0) (g (t/2) - g t) (2*B * Real.sqrt t) := by
      rw [vsob_zero, ← sub_sub_sub_cancel_left _ _ y, mul_assoc, two_mul]
      exact ((k t ht ht').sub (k _ (by positivity) (by linarith))).mono
        (by gcongr; linarith)
    have hd := hh.interp ((h (t/2) (by positivity)).sub (h _ ht)) hs
    rw [mix_vsob,mul_zero,mul_one,zero_add] at hd
    apply hd.mono
    apply le_of_eq
    rw [Real.mul_rpow (by positivity) (by positivity),Real.sqrt_eq_rpow,← Real.rpow_mul ht.le,
      show A/(t/2)+A/t = 3*A / t by ring,Real.div_rpow (by positivity) ht.le]
    unfold C a
    rw [Real.rpow_sub ht, show (1/2:ℝ)*(1-s)=(1-s)/2 by ring]
    ring
  let t (n : ℕ) : ℝ := (1/2)^n
  have hp n : 0 < t n := by unfold t; positivity
  have hq n : t n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hr : Tendsto t atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hc : WTendsto 1 (fun n => g (t n)) atTop y :=
    .of_ball (ρ := fun n => B * Real.sqrt (t n))
      (by simpa using hr.sqrt.const_mul B)
      (Eventually.of_forall fun n => by
        rw [← neg_sub]; exact (k _ (hp n) (hq n)).neg)
  let d := 1-(1/2:ℝ)^a
  have hd : 0 < d := sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) ha)
  refine ⟨A + C/d,(isClosed_ball (vsob s) _).mem_of_tendsto hc.tendsto
    (Eventually.of_forall fun n => ?_)⟩
  suffices Ball (vsob s) (g (t n)) (A + C/d - C/d * (t n)^a) from
    this.mono (sub_le_self _ (by unfold t C; positivity))
  induction n with
  | zero => simpa [t] using hA.vmono hs.2
  | succ n ih =>
    rw [show t (n+1) = t n / 2 by unfold t; rw [pow_succ]; ring,
      ← sub_add_cancel (g _) (g (t n))]
    apply ((step (hp n) (hq n)).add ih).mono
    apply le_of_eq
    rw [show t n / 2 = t n * (1/2) by ring,Real.mul_rpow (hp n).le (by norm_num)]
    field_simp
    unfold d; ring

end Floe

open MeasureTheory Floe in
lemma Singular.Good.improve {I : Type} [Fintype I] [DecidableEq I] {u : Singular I}
    (h : u.Good) (hb : ∃ C, ∀ x, u.b u.P x ≠ 0 → ‖u.glint u.P x‖ ≤ C) :
    Fits (vsob (29/100)) (u.y u.P) := by
  obtain ⟨M,hM⟩ := hb
  obtain ⟨hf,hg⟩ := h.grain h.right
  obtain ⟨_,ha⟩ := blur_one (h.b u.P) (h.L2 h.right)
    (by simpa [layer] using (h.layers 1 1).fits h.right)
  obtain ⟨_,hk⟩ := blur_surplus (h.edge u.P) hf ((h.edge u.P).outside.mono hM)
  rw [hg] at hk
  exact dyad ha hk

end

/-!
# Line trace and uniform bound on the packet transport error

Along unit-coordinate graphs of time-length at most one, integration
defines a uniformly bounded functional on `H^{1.03}`: use Parseval
in that coordinate. Follow short graphs tangent to a level surface,
on which we can cancel powers of the weight under the integral.
This controls the integral of the error and the integral of its
derivative along the curve, over all subintervals: hence a pointwise
bound.

This concludes TraceAPI.
-/

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Packet

open SmoothBranching.Geometry SmoothBranching.Micro Set Filter Function
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

namespace Floe

open MeasureTheory
open scoped ComplexConjugate

local notation "q" => (103/100:ℝ)

structure Stroke (γ : ℝ → V 3) (d : ℝ) : Prop where
  len : d ∈ Icc (0:ℝ) 1
  cont : ContinuousOn γ (Icc 0 d)
  slope : ∃ i c, ∀ t ∈ Icc (0:ℝ) d, γ t i = c + t

def kernel (γ : ℝ → V 3) (d : ℝ) (k : Λ 3) : ℂ :=
  ∫ t in Ioc 0 d, osc (-k) (γ t)

variable {γ : ℝ → V 3} {d : ℝ}

/-- Bessel on a short interval, in rank-one Micro conventions. -/
lemma bessel (hd : d ≤ 1) {f : ℝ → ℂ} (hc : ContinuousOn f (Ioc 0 d)) (hb : ∀ x, ‖f x‖ ≤ 1) :
    Ball 1 (fun k : Λ 1 => ∫ t in Ioc 0 d, osc (-k) (fun _ => t) * f t) 1 := by
  classical
  let F : V 1 → ℂ := fun x => (Ioc 0 d).indicator f (x 0)
  have h₀ : Measurable ((Ioc 0 d).indicator f) := by
    simpa [Set.piecewise_eq_indicator] using
      hc.measurable_piecewise (g := 0) continuousOn_const measurableSet_Ioc
  have hm : Measurable F := h₀.comp (measurable_pi_apply 0)
  have hh (x) : ‖F x‖ ≤ 1 := (norm_indicator_le_norm_self _ _).trans (hb _)
  have hf : MemLp F 2 tvol :=
    MemLp.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall hh)
  have ha : Ball 1 (analyze F) 1 := by
    refine (ball_analyze_iff hf).mpr ⟨zero_le_one,?_⟩
    exact (integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
      (integrable_const _) (Eventually.of_forall fun x => pow_le_pow_left₀
        (norm_nonneg _) (hh x) 2)).trans (by simp)
  convert ha using 1
  funext k
  rw [analyze_eq (hf.integrable (by norm_num)), tvol]
  refine Eq.trans ?_ (((volume_preserving_funUnique (Fin 1) ℝ).symm _).setIntegral_preimage_emb
    (MeasurableEquiv.measurableEmbedding _) (fun x => osc (-k) x * F x) (Icc 0 1))
  change _ = ∫ t in ((fun t : ℝ => fun _ : Fin 1 => t) ⁻¹' Icc 0 1),
    osc (-k) (fun _ => t) * (Ioc 0 d).indicator f t
  have hs : Ioc 0 d ⊆ ((fun t : ℝ => fun _ : Fin 1 => t) ⁻¹' Icc 0 1) :=
    fun _ ht => ⟨fun _ => ht.1.le,fun _ => ht.2.trans hd⟩
  simp_rw [← Set.indicator_mul_right _ (fun t => osc (-k) (fun _ => t))]
  rw [setIntegral_indicator measurableSet_Ioc, inter_eq_self_of_subset_right hs]

def splice (i : Fin 3) : Λ 2 × Λ 1 ≃ Λ 3 :=
  ((Equiv.prodComm ..).trans
    (Equiv.prodCongr (Equiv.funUnique _ _) (Equiv.refl _))).trans
    (Fin.insertNthEquiv (fun _ => ℤ) i)

lemma splice_top (i k l) : splice i (k,l) i = l 0 :=
  Fin.insertNth_apply_same (α := fun _ => ℤ) i _ k

lemma splice_rest (i k l j) : splice i (k,l) (i.succAbove j) = k j :=
  Fin.insertNth_apply_succAbove (α := fun _ => ℤ) i _ k _

lemma kernel_slice (h : Stroke γ d) (i : Fin 3) (c : ℝ)
    (hi : ∀ t ∈ Icc (0:ℝ) d, γ t i = c + t) (k : Λ 2) :
    Ball 1 (fun l => kernel γ d (splice i (k,l))) 1 := by
  let f t := osc (-k) (fun j => γ t (i.succAbove j))
  have hc : ContinuousOn f (Ioc 0 d) :=
    (continuous_osc _).comp_continuousOn (continuousOn_pi.mpr fun j =>
      (continuous_apply _).comp_continuousOn (h.cont.mono Ioc_subset_Icc_self))
  have hb := bessel h.len.2 hc (fun t => by simp [f])
  have he l : kernel γ d (splice i (k,l)) =
      cis (freq (-l) 0 * c) * ∫ t in Ioc 0 d, osc (-l) (fun _ => t) * f t := by
    rw [kernel, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    simp only [f,osc, dotProduct, ← cis_add]
    rw [Fin.sum_univ_succAbove _ i]
    simp [freq,splice_top,splice_rest,hi _ (Ioc_subset_Icc_self ht),mul_add,add_assoc]
  exact hb.of_le fun l => by simp [he]

lemma ball_of_rows {I J : Type} {w : Wt I} {B : ℝ} (hw : Ball w 1 B)
    {f : Arr (I × J)} (hf : ∀ i, Ball 1 (fun j => f (i,j)) 1) :
    Ball w.fiber f B := by
  classical
  refine ⟨hw.nonneg,fun s => ?_⟩
  have hs : s ⊆ s.image Prod.fst ×ˢ s.image Prod.snd :=
    fun _ hu => Finset.mem_product.mpr
      ⟨Finset.mem_image_of_mem _ hu, Finset.mem_image_of_mem _ hu⟩
  apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _))
  rw [Finset.sum_product]
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) (hw.bound _)
  simpa [mul_pow,← Finset.mul_sum] using
    mul_le_mul_of_nonneg_left ((hf i).bound (s.image Prod.snd)) (sq_nonneg (w i))

lemma kernel_bound :
    ∃ B, ∀ γ d, Stroke γ d → Ball (sob q)⁻¹ (kernel γ d) B := by
  obtain ⟨B,hB⟩ := fits_one_sob (n := 2) (s := q) (by norm_num)
  refine ⟨B,fun γ d h => ?_⟩
  obtain ⟨i,c,hi⟩ := h.slope
  rw [← ball_reindex_equiv (splice i)]
  refine (ball_of_rows hB (f := reindexOp _ (kernel γ d)) (kernel_slice h i c hi)).wmono ?_
  rintro ⟨k,l⟩
  change (sob q (splice i (k,l)))⁻¹ ≤ (sob q k)⁻¹
  rw [← one_div,← one_div]; apply one_div_le_one_div_of_le ((sob q).pos _)
  rw [sob_apply,sob_apply]
  refine Real.rpow_le_rpow (brk_pos _).le ?_ (by norm_num)
  unfold brk
  gcongr
  conv_rhs => rw [Fin.sum_univ_succAbove _ i]
  simp only [freq,splice_rest]
  exact le_add_of_nonneg_left (sq_nonneg _)

lemma kernel_fits (h : Stroke γ d) : Fits (sob q)⁻¹ (kernel γ d) :=
  let ⟨_,hb⟩ := kernel_bound
  (hb _ _ h).fits

lemma pair_kernel (h : Stroke γ d) {a : Arr (Λ 3)} (ha : Fits (sob 2) a) :
    pair (kernel γ d) a = ∫ t in Ioc 0 d, synth a (γ t) := by
  apply ((kernel_fits h).hasSum_pair (ha.wmono (sob_mono (by norm_num)))).unique
  have hs := ha.summable_sob (by norm_num)
  have hc k : Integrable (fun t => osc k (γ t) * a k) (volume.restrict (Ioc 0 d)) :=
    (((continuous_osc _).comp_continuousOn h.cont).mul continuousOn_const).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hm := hasSum_integral_of_summable_integral_norm hc (by
    simp only [norm_mul,norm_osc,one_mul,setIntegral_const]
    exact hs.norm.const_smul _)
  simpa only [(hasSum_synth hs _).tsum_eq, integral_mul_const,kernel,← integral_conj,
    conj_osc,neg_neg] using hm

variable {I : Type} [Fintype I] [DecidableEq I]
variable {w : FSeq 3 I} {b : V 3 → ℝ} {r : ℝ}

lemma pair_cancel (h : Stroke γ d) (hb : Satin b) (hr : ∀ t ∈ Icc 0 d, b (γ t) = r)
    (hw : Fits (vsob q) w) (i) :
    pair (kernel γ d) (pr i (paint b w)) = r • pair (kernel γ d) (pr i w) := by
  let f (s : Finset (Λ 3 × I)) := projOp s w
  have hf : Tendsto f atTop (𝓝 w) := hw.tendsto_proj.tendsto
  have hp {g : Finset (Λ 3 × I) → FSeq 3 I} {v} {C} (hg : Tendsto g atTop (𝓝 v))
      (hc : ∀ s, Ball (vsob q) (g s) C) :
      Tendsto (fun s => pair (kernel γ d) (pr i (g s))) atTop (𝓝 (pair (kernel γ d) (pr i v))) :=
    (kernel_fits h).tendsto_pair (tendsto_pi_nhds.mpr fun k => tendsto_pi_nhds.mp hg (k,i))
      (Eventually.of_forall fun s => (hc s).pr _)
  obtain ⟨_,hw⟩ := hw
  obtain ⟨_,hm⟩ := hb.maps_paint (I := I) q
  apply tendsto_nhds_unique (hp (hm.maps.tendsto hf (Eventually.of_forall fun s => hw.proj _))
    (fun s => hm.ap (hw.proj _)))
  apply ((hp hf (fun s => hw.proj _)).const_smul r).congr
  intro s
  have hd : Fits (vsob 2) (f s) := (FinSupp.proj_finset _ _).fits _
  rw [pair_kernel h (hd.pr i), pair_kernel h (((hb.maps_paint 2).ap hd).pr i),← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioc (fun t ht => ?_)
  exact congrFun ((hb.eval_paint hd (γ t)).trans
    (by rw [hr t (Ioc_subset_Icc_self ht)])) i |>.symm

lemma stroke_trace (h : Stroke γ d)
    {A C} (hA : Ball (sob q)⁻¹ (kernel γ d) A)
    (hb : Satin b) (hr : ∀ t ∈ Icc 0 d, b (γ t) = r)
    (hw : Ball (vsob q) w C) (hh : Fits (vsob 2) (paint b w)) :
    ‖∫ t in (0:ℝ)..d, vsynth (paint b w) (γ t)‖ ≤ |r| * (A*C) := by
  rw [intervalIntegral.integral_of_le h.len.1]
  have hc := continuous_vsynth (hh.summable_vsob (by norm_num))
  have hi : Integrable (fun t => vsynth (paint b w) (γ t)) (volume.restrict (Ioc 0 d)) :=
    (hc.comp_continuousOn h.cont).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (abs_nonneg _) (mul_nonneg hA.nonneg hw.nonneg))).mpr
    fun i => ?_
  rw [eval_integral (integrable_pi_iff.mp hi)]
  change ‖∫ t in Ioc 0 d, synth (pr i (paint b w)) (γ t)‖ ≤ _
  rw [← pair_kernel h (hh.pr _), pair_cancel h hb hr hw.fits,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hA.pair_le (hw.pr i)) (abs_nonneg _)

/-! ## Short integral curves -/

lemma fixed {f : ℝ → ℝ}
    (h : ∀ s ∈ Icc 0 d, HasDerivWithinAt f 0 (Icc 0 d) s)
    {s} (hs : s ∈ Icc 0 d) : f s = f 0 := by
  simpa [sub_eq_zero] using (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
    h (fun _ _ => norm_zero.le)
    (left_mem_Icc.mpr (hs.1.trans hs.2)) hs

def IntegralStroke (X : V 3 → V 3) (γ : ℝ → V 3) (d : ℝ) : Prop :=
  Stroke γ d ∧ ∀ s ∈ Icc 0 d, HasDerivWithinAt γ (X (γ s)) (Icc 0 d) s

lemma patch {X : ℝ → V 3 → V 3} (hx : Smooth 100000 X)
    {p : ℝ × V 3} (i : Fin 3) (hi : ∀ᶠ z in 𝓝 p, X z.1 z.2 i = 1) :
    ∃ d, 0 < d ∧ ∀ᶠ z in 𝓝 p, ∃ γ, IntegralStroke (X z.1) γ d ∧ γ 0 = z.2 := by
  let v : ℝ × ℝ × V 3 → ℝ × V 3 := fun z => (0, X z.2.1 z.2.2)
  have hv : OdeAt v (0,p) := OdeAt.of_contDiffAt
    (contDiff_const.prodMk ((hx.cd.of_le (by decide)).comp contDiff_snd)).contDiffAt
  obtain ⟨_,he⟩ := hv.exists_local ((continuous_snd.tendsto (0,p)) hi)
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp he
  let d := min 1 (ε/2)
  have hd : 0 < d := by unfold d; positivity
  refine ⟨d,hd,?_⟩
  filter_upwards [Metric.ball_mem_nhds p hε] with z hz
  have ht : ((0:ℝ),z,d) ∈ Metric.ball ((0:ℝ),p,(0:ℝ)) ε := by
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
    refine ⟨by simpa,?_⟩
    rw [Prod.dist_eq,max_lt_iff]
    exact ⟨hz,by simp [abs_of_pos hd]; exact lt_of_le_of_lt (min_le_right ..) (by linarith)⟩
  obtain ⟨_,g,hg,h0,_⟩ := hball ht
  dsimp only at hg h0
  rw [uIcc_of_le hd.le] at hg
  have hm (s) (hs : s ∈ Icc 0 d) : (g s).1 = z.1 := by
    rw [← h0]
    refine fixed (f := fun s => (g s).1) (fun u hu => ?_) hs
    exact (ContinuousLinearMap.fst ℝ ℝ (V 3)).hasFDerivAt.comp_hasDerivWithinAt u (hg u hu).2
  let γ s := (g s).2
  have hp (s) (hs : s ∈ Icc 0 d) :
      HasDerivWithinAt γ (X (g s).1 (γ s)) (Icc 0 d) s :=
    (ContinuousLinearMap.snd ℝ ℝ (V 3)).hasFDerivAt.comp_hasDerivWithinAt s (hg s hs).2
  refine ⟨γ,⟨⟨⟨hd.le,min_le_left ..⟩,fun s hs => (hp s hs).continuousWithinAt,
    ⟨i,γ 0 i,fun s hs => ?_⟩⟩,fun s hs => by rw [← hm s hs]; exact hp s hs⟩,
    congrArg Prod.snd h0⟩
  apply sub_eq_iff_eq_add.mp
  simpa using fixed (f := fun t => γ t i - t) (fun t ht =>
    ((hasDerivWithinAt_pi.mp (hp t ht) i).sub (hasDerivWithinAt_id t _)).congr_deriv
      (sub_eq_zero.mpr (hg t ht).1)) hs

variable {b : ℝ → V 3 → ℝ}

lemma smooth_pd (hb : Smooth 110000 b) (i) :
    Smooth 100000 (fun t x => pd i (b t) x) := by
  have he : (fun t x => pd i (b t) x) = fun t x =>
      fderiv ℝ (uncurry b) (t,x) (0,Pi.single i 1) := by
    funext t x
    have hd := (hb.cd.differentiable (by decide) (t,x)).hasFDerivAt.comp x
      ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id _))
    change HasFDerivAt (b t) _ x at hd
    rw [pd,hd.fderiv]
    rfl
  rw [he]
  exact (jac (k := 100000) (hb.of_le (by decide))).post
    (f := (· (0,Pi.single i 1))) (by fun_prop)

lemma recip {y : ℝ} (hy : y ≠ 0) :
    ∃ f : ℝ → ℝ, ContDiff ℝ 100000 f ∧ ∀ᶠ x in 𝓝 y, f x * x = 1 := by
  let g : ContDiffBump (0 : ℝ) :=
    ⟨|y|/4,|y|/2,by positivity,by linarith [abs_pos.mpr hy]⟩
  have h x : x^2 + g x ≠ 0 := by
    by_cases hx : x = 0
    · simp [hx,g.one_of_mem_closedBall (Metric.mem_closedBall_self g.rIn_pos.le)]
    · exact (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) g.nonneg).ne'
  refine ⟨_,contDiff_id.div ((contDiff_id.pow 2).add g.contDiff) h,?_⟩
  filter_upwards [(continuous_abs.tendsto y).eventually (lt_mem_nhds
    (show |y|/2 < |y| by linarith [abs_pos.mpr hy]))] with x hx
  change x / (x^2 + g x) * x = 1
  rw [div_mul_eq_mul_div, div_eq_one_iff_eq (h x),
    g.zero_of_le_dist (by simpa using hx.le)]
  ring

lemma choose_X (hb : Smooth 110000 b) {p : ℝ × V 3} (hp : grad (b p.1) p.2 ≠ 0) :
    ∃ X d, Tangent b X ∧ 0 < d ∧
      ∀ᶠ z in 𝓝 p, ∃ γ, IntegralStroke (X z.1) γ d ∧ γ 0 = z.2 := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hp
  obtain ⟨i,hi⟩ := exists_ne j
  let g k t x := pd k (b t) x
  have hs k : Smooth 100000 (g k) := smooth_pd hb k
  obtain ⟨f,hf,hfe⟩ := recip (show g j p.1 p.2 ≠ 0 from hj)
  let X t x := f (g j t x) •
    (g j t x • Pi.single i 1 - g i t x • Pi.single j 1 : V 3)
  have ht : Tangent b X := by
    refine ⟨⟨(hf.comp (hs j).cd).smul (((hs j).cd.smul contDiff_const).sub
      ((hs i).cd.smul contDiff_const)),fun t x k => ?_⟩,fun t x => ?_⟩
    · unfold X; rw [(hs j).per t x k,(hs i).per t x k]
    · unfold X; rw [dotProduct_smul,dotProduct_sub,dotProduct_smul,dotProduct_smul,
        dotProduct_single,dotProduct_single]
      simp [grad,g,mul_comm]
  have he : ∀ᶠ z in 𝓝 p, X z.1 z.2 i = 1 := by
    filter_upwards [((hs j).cd.continuous.tendsto p).eventually hfe] with z hz
    simpa [X,hi,uncurry] using hz
  obtain ⟨d,hd,he'⟩ := patch ht.smooth i he
  exact ⟨_,d,ht,hd,he'⟩

lemma Stroke.mono (h : Stroke γ d) {t} (ht : t ∈ Icc 0 d) : Stroke γ t := by
  have hs := Icc_subset_Icc (le_refl 0) ht.2
  obtain ⟨i,c,hc⟩ := h.slope
  exact ⟨⟨ht.1,ht.2.trans h.len.2⟩,h.cont.mono hs,⟨i,c,fun s h' => hc s (hs h')⟩⟩

/-- Trace, plus trace of one tangential derivative, gives control
at a point. -/
lemma sharp (X : V 3 → V 3) (hX : Satin X)
    (h : IntegralStroke X γ d) (hd : 0 < d)
    (b : V 3 → ℝ) (hb : Satin b) (ht : ∀ x, fderiv ℝ b x (X x) = 0)
    {A C D : ℝ}
    (hA : ∀ s ∈ Icc 0 d, Ball (sob q)⁻¹ (kernel γ s) A)
    (hw : Ball (vsob q) w C) (hw' : Ball (vsob q) (actField X w) D)
    (hz : Fits (vsob 3) (paint b w)) :
    ‖vsynth (paint b w) (γ 0)‖ ≤ |b (γ 0)| * (A*C/d + A*D) := by
  have hr := @fixed d (b ∘ γ) (fun s hs =>
    ((hb.cd.differentiable (by decide) _).hasFDerivAt.comp_hasDerivWithinAt s
      (h.2 s hs)).congr_deriv (ht _))
  have hl : Fits 1 w := by rw [← vsob_zero]; exact hw.fits.vmono (by norm_num)
  have he := hb.comm_field hX hl
  rw [show (fun x => fderiv ℝ b x (X x)) = 0 from funext ht, paint_zero,
    LinearMap.zero_apply,zero_add] at he
  have hz' : Fits (vsob 2) (paint b (actField X w)) := by
    rw [← he,Satin.act_apply]
    exact Fits.sum fun i _ => ((hX.coord i).maps_paint 2).ap
      ((bd_vdiffOp_sob _ _).maps.ap (hz.vmono (by norm_num)))
  let f t := vsynth (paint b w) (γ t)
  let g t := vsynth (paint b (actField X w)) (γ t)
  have hf : ContinuousOn f (Icc 0 d) := (reg3 hz).continuous.comp_continuousOn h.1.cont
  have hg : ContinuousOn g (Icc 0 d) :=
    (continuous_vsynth (hz'.summable_vsob (by norm_num))).comp_continuousOn h.1.cont
  have hvar s (hs : s ∈ Icc (0:ℝ) d) :
      ‖f 0 - f s‖ ≤ |b (γ 0)| * (A*D) := by
    have hm := Icc_subset_Icc (le_refl 0) hs.2
    rw [norm_sub_rev, ← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
      (hf.mono hm) _ ((hg.mono hm).intervalIntegrable_of_Icc hs.1)]
    · exact stroke_trace (h.1.mono hs) (hA s hs) hb (fun _ hu => hr (hm hu)) hw' hz'
    · intro t ht'
      dsimp only [g]
      rw [← he,hX.eval_field hz]
      exact ((reg3 hz).differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt t
        ((h.2 t (hm (Ioo_subset_Icc_self ht'))).hasDerivAt
          (mem_of_superset (Icc_mem_nhds ht'.1 ht'.2) hm))
  have h₁ : ‖∫ s in (0:ℝ)..d, f 0 - f s‖ ≤ |b (γ 0)| * (A*D) * |d-0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun s hs =>
      hvar s (Ioc_subset_Icc_self (by rwa [uIoc_of_le hd.le] at hs))
  have h₂ : ‖∫ s in (0:ℝ)..d, f s‖ ≤ |b (γ 0)| * (A*C) :=
    stroke_trace h.1 (hA d ⟨hd.le,le_rfl⟩) hb (@hr) hw (hz.vmono (by norm_num))
  have hi := (norm_add_le _ _).trans (add_le_add h₁ h₂)
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    (hf.intervalIntegrable_of_Icc hd.le), sub_add_cancel,
    intervalIntegral.integral_const, norm_smul, Real.norm_eq_abs, sub_zero,
    abs_of_pos hd] at hi
  apply (mul_le_mul_iff_of_pos_left hd).mp (hi.trans _)
  exact le_of_eq (by field_simp; ring)

end Floe

namespace Singular.Good
open SmoothBranching.Stab.Packet.Singular SmoothBranching.Stab.Packet.Singular.Good
open Floe

variable {I : Type} [Fintype I] [DecidableEq I] {u : Singular I} (h : u.Good)
include h

lemma near (p : ℝ × V 3) :
    ∃ C, ∀ᶠ z in 𝓝 p, z.1 ∈ u.T →
      ‖vsynth (u.frost z.1) z.2‖ ≤ u.b z.1 z.2 ^ 2 * C := by
  by_cases hp : u.b p.1 p.2 = 0
  · obtain ⟨X,d,hX,hd,he⟩ := choose_X h.reg_b (h.grad _ _ hp)
    obtain ⟨A,hA⟩ := kernel_bound
    obtain ⟨C,hC⟩ := (wpg_fitsOn h.err).wmono (vsob_mono (show (103:ℝ)/100 ≤ _ by norm_num))
    obtain ⟨D,hD⟩ := wpg_fitsOn (h.err_field hX)
    refine ⟨A*C/d + A*D, ?_⟩
    filter_upwards [he] with z hz ht
    obtain ⟨γ,hγ,h0⟩ := hz
    have hx := satin hX.smooth z.1
    have hb := h.b z.1
    have this := sharp _ hx hγ hd _ (hb.pow 2) ?_
      (fun s hs => hA γ s (hγ.1.mono hs)) (hC _ ht) (hD _ ht)
      ((h.frost_fits 3).fits ht)
    · rwa [h0, Pi.pow_apply, abs_of_nonneg (sq_nonneg _)] at this
    intro x
    have hzero : fderiv ℝ (u.b z.1) x (X z.1 x) = 0 := by
      rw [fderiv_apply_eq_sum_pd]
      exact (dotProduct_comm _ (SmoothBranching.grad _ x)).trans (hX.field _ x)
    rw [fderiv_pow _ (hb.cd.differentiable (by decide) _)]
    simp [hzero]
  · obtain ⟨r,hr⟩ := h.frost_fits 2
    obtain ⟨C,hC⟩ := bound2 (I := I) r
    obtain ⟨d,hd,hd'⟩ := exists_between (sq_pos_of_ne_zero hp)
    refine ⟨|C|/d, ?_⟩
    filter_upwards [((h.reg_b.cd.continuous.tendsto p).pow 2).eventually
      (lt_mem_nhds hd')] with z hz ht
    apply (hC _ (hr _ ht) _).trans
    rw [← mul_div_assoc, le_div_iff₀ hd,mul_comm C]
    exact mul_le_mul_of_nonneg_right hz.le (by positivity) |>.trans' (by gcongr; exact le_abs_self _)

lemma bound_cell :
    ∃ C, ∀ z ∈ u.T ×ˢ cell, ‖vsynth (u.frost z.1) z.2‖ ≤ u.b z.1 z.2 ^ 2 * C := by
  refine (isCompact_Icc.prod cell_compact).induction_on
    (p := fun s => ∃ C, ∀ z ∈ s, ‖vsynth (u.frost z.1) z.2‖ ≤ u.b z.1 z.2 ^ 2 * C)
    ⟨0,fun _ => False.elim⟩ (fun _ _ hs ⟨C,hC⟩ => ⟨C,fun _ hz => hC _ (hs hz)⟩) ?_ ?_
  · rintro _ _ ⟨C,hC⟩ ⟨D,hD⟩
    refine ⟨max C D,fun _ hz => ?_⟩
    rcases hz with hz|hz
    · exact (hC _ hz).trans (mul_le_mul_of_nonneg_left (le_max_left ..) (sq_nonneg _))
    · exact (hD _ hz).trans (mul_le_mul_of_nonneg_left (le_max_right ..) (sq_nonneg _))
  · intro p _
    obtain ⟨C,hC⟩ := h.near p
    exact ⟨_,inter_mem_nhdsWithin _ hC,C,fun z hz => hz.2 hz.1.1⟩

lemma representative : u.Representative u.glint where
  per := h.periodic
  cont := h.cont h.right
  jump := h.bounded_jump
  transport := by
    obtain ⟨C,hC⟩ := h.bound_cell
    refine ⟨C,fun t ht x hx hb => ⟨_,?_,h.transport ht hx hb⟩⟩
    rw [fleck,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_nonneg (sq_nonneg _),
      inv_mul_le_iff₀ (sq_pos_of_ne_zero hb)]
    obtain ⟨y,hy,j,he⟩ := cell_repr (x t)
    rw [he,tper_vsynth _ y j,(h.b t).per y j]
    exact hC (t,y) ⟨ht,hy⟩
  test ha hac hf hfc _ := h.test ha hac.continuous hf hfc.continuous
  regularize := h.improve

end Singular.Good

theorem traceAPI : TraceAPI where
  representative h := ⟨_,h.representative⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Packet.traceAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Packet
