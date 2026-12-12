import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import OAI.Geometry.Manifold.Surface

/-!
A smooth planar germ fixing the origin with nonzero complex derivative extends to a diffeomorphism
supported in any prescribed disk about the origin.
-/

/-!
## Varying height changes inside a wall collar

Constructed via smooth increasing interpolation.
-/

namespace OAI.Geometry.Manifold.Surface.ChartExtension

open Function Set Real Filter _root_.Topology
open scoped _root_.Manifold ContDiff
open Gluing
noncomputable section

structure IsIncreasingDiffeomorph (f : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  deriv_pos : ∀ s, 0 < deriv f s
  surjective : Surjective f

namespace IsIncreasingDiffeomorph
variable {f g : ℝ → ℝ}
variable (F : IsIncreasingDiffeomorph f) (G : IsIncreasingDiffeomorph g)
include F
lemma strictMono : StrictMono f := strictMono_of_deriv_pos F.deriv_pos

def homeomorph : ℝ ≃ₜ ℝ := (F.strictMono.orderIsoOfSurjective f F.surjective).toHomeomorph

def diffeomorph : realLine.Diffeo realLine where
  toEquiv := F.homeomorph
  contMDiff_toFun := F.smooth.contMDiff
  contMDiff_invFun := (F.homeomorph.contDiff_symm_deriv (fun x => (F.deriv_pos x).ne') (fun x => (F.smooth.differentiable (by norm_num) x).hasDerivAt) F.smooth).contMDiff

lemma tendsto_atTop : Tendsto f atTop atTop :=
  (F.strictMono.orderIsoOfSurjective f F.surjective).tendsto_atTop

lemma tendsto_atBot : Tendsto f atBot atBot :=
  (F.strictMono.orderIsoOfSurjective f F.surjective).tendsto_atBot

omit F
lemma affine {a b : ℝ} (h : 0 < a) : IsIncreasingDiffeomorph (fun x : ℝ => a*x+b) := by
  constructor
  · fun_prop
  · intro s; convert h; simp
  exact (Gluing.affine a b h.ne').surjective

def smoothStep (a b : ℝ) (x : ℝ) := Real.smoothTransition ((x-a)/(b-a))

lemma smooth_smoothStep (a b : ℝ) : ContDiff ℝ ∞ (smoothStep a b) :=
  Real.smoothTransition.contDiff.comp (show ContDiff ℝ ∞ (fun x :
        ℝ => (x-a)/(b-a)) from ContDiff.div_const (by fun_prop) _)

variable {a b : ℝ} (h : a < b)
include h
lemma monotone_smoothStep : Monotone (smoothStep a b) :=
  fun x y k => Real.smoothTransition.monotone (by
  simpa only [div_le_div_iff_of_pos_right (sub_pos.2 h)] using (sub_le_sub_right k a))

lemma smoothStep_eq_zero (x : ℝ) (k : x ≤ a) : smoothStep a b x = 0 :=
  smoothTransition.zero_of_nonpos
  (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr k) (sub_pos.mpr h).le)

lemma smoothStep_eq_one (x : ℝ) (k : b ≤ x) : smoothStep a b x = 1 := smoothTransition.one_of_one_le
  ((one_le_div (sub_pos.mpr h)).2 (sub_le_sub_right k a))

def blend (a b : ℝ) (f g : ℝ → ℝ) (x : ℝ) : ℝ := f x + smoothStep a b x*(g x - f x)

lemma blend_left {x} (k : x ≤ a) : blend a b f g x = f x := by
  rw [blend, smoothStep_eq_zero h _ k, zero_mul, add_zero]

lemma blend_right {x} (k : b ≤ x) : blend a b f g x = g x := by
  rw [blend, smoothStep_eq_one h _ k]; ring

include F G
lemma of_blend (p : ∀ x ∈ Icc a b, f x ≤ g x) : IsIncreasingDiffeomorph (blend a b f g) := by
  have hd : ContDiff ℝ ∞ (blend a b f g) :=
    F.smooth.add ((smooth_smoothStep a b).mul (G.smooth.sub F.smooth))
  refine ⟨hd, ?_, hd.continuous.surjective ?_ ?_⟩
  · intro x; rcases lt_or_ge x a with h'|h'
    · rw [EventuallyEq.deriv_eq (show blend a b f g =ᶠ[𝓝 x] _ from (eventually_lt_nhds h').mono
            fun y hy => blend_left h hy.le)]
      exact F.deriv_pos _
    rcases le_or_gt x b with k|k
    · have U : 0 ≤ smoothStep a b x := smoothTransition.nonneg _
      have V : smoothStep a b x ≤ 1 := smoothTransition.le_one _
      have S := (monotone_smoothStep h).deriv_nonneg (x := x)
      have A := F.deriv_pos x; have B := G.deriv_pos x; have H := p x ⟨h', k⟩
      have Df := (F.smooth.differentiable (by norm_num) x).hasDerivAt
      have Dg := (G.smooth.differentiable (by norm_num) x).hasDerivAt
      have Dw := ((smooth_smoothStep a b).differentiable (by norm_num) x).hasDerivAt
      have w : HasDerivAt (blend a b f g) _ x := Df.add (Dw.mul (Dg.sub Df))
      have wt :
          deriv (blend a b f g) x = deriv f x + (deriv (smoothStep a b) x * (g x-f x) +
              smoothStep a b x*(deriv g x-deriv f x)) :=
        w.deriv.trans (by ring)
      rw [wt]; have H : 0 ≤ deriv (smoothStep a b) x * (g x - f x) := mul_nonneg S (sub_nonneg.mpr H)
      rcases le_or_gt (deriv f x) (deriv g x) with L|L
      · exact add_pos_of_pos_of_nonneg A (add_nonneg H (mul_nonneg U (by linarith)))
      nlinarith only [H, B, mul_nonneg (sub_nonneg.mpr V) (sub_nonneg.mpr L.le)]
    rw [EventuallyEq.deriv_eq (show blend a b f g =ᶠ[𝓝 x] _ from (eventually_gt_nhds k).mono fun y
          hy => blend_right h hy.le)]
    exact G.deriv_pos _
  · exact G.tendsto_atTop.congr' ((eventually_ge_atTop b).mono fun x hx => (blend_right h hx).symm)
  exact F.tendsto_atBot.congr' ((eventually_le_atBot a).mono fun x hx => (blend_left h hx).symm)

end IsIncreasingDiffeomorph

-- Main radius choice when adjoining a small common chart.
structure RadialProfile (f : ℝ → ℝ) (cap : ℝ) : Prop extends IsIncreasingDiffeomorph f where
  eq_self_above : ∀ a, cap ≤ a → f a = a
  translates_below : ∃ u v : ℝ, ∀ a, a ≤ u → f a = a + v

namespace RadialProfile
open IsIncreasingDiffeomorph

lemma exists_contraction (x s : ℝ) (hx : s ≤ 0) :
    ∃ f : ℝ → ℝ, RadialProfile f x ∧ (∀ y, y ≤ x-1 → f y = y+s) := by
  let f (y : ℝ) := y+s
  have h : IsIncreasingDiffeomorph f := by
    rw [show f = fun x : ℝ => 1*x+s by ext x; simp [f]]; exact IsIncreasingDiffeomorph.affine zero_lt_one
  let g (y : ℝ) := y
  have k : IsIncreasingDiffeomorph g := by
    rw [show g = fun x : ℝ => 1*x+0 by ext x; simp [g]]; exact IsIncreasingDiffeomorph.affine zero_lt_one
  have L : x-1 < x := by linarith
  let j := blend (x-1) x f g
  have A : IsIncreasingDiffeomorph j := of_blend h k L (fun y _ => by change y+s ≤ y; linarith)
  exact ⟨j, ⟨A, fun y D => blend_right L D, x-1, s, fun y q => blend_left L q⟩,
      fun y q => blend_left L q⟩

lemma exists_rescaling {d c : ℝ} (p : 0 < d) (q : d < c) :
    ∃ b, ∀ s : ℝ, s ≤ b → ∃ f : ℝ → ℝ, RadialProfile f c ∧ ∀ w ∈ Icc (-1 : ℝ) 1, f (d*w) = w+s := by
  refine ⟨d⁻¹*(-c) + d, fun s hs => ?_⟩
  let m := fun x : ℝ => d⁻¹*x+s
  have M : IsIncreasingDiffeomorph m := IsIncreasingDiffeomorph.affine (inv_pos.2 p)
  let k := fun x : ℝ => x
  have K : IsIncreasingDiffeomorph k := by
    rw [show k = fun x : ℝ => 1*x+0 by ext x; simp [k]]; exact IsIncreasingDiffeomorph.affine zero_lt_one
  let l : ℝ := -d-1
  have D : l < -d := by dsimp only [l]; linarith
  let t := m l + d
  let g := fun x : ℝ => 1*x+t
  have L : IsIncreasingDiffeomorph g := IsIncreasingDiffeomorph.affine zero_lt_one
  let a := blend l (-d) g m
  have S : IsIncreasingDiffeomorph a := of_blend L M D fun x h => calc
    g x = x+(m l+d) := by dsimp [g,t]; ring
    _ ≤ m l := by linarith only [show x ≤ -d from h.2]
    _ ≤ m x := M.strictMono.monotone h.1
  let f := blend d c a k
  have F : IsIncreasingDiffeomorph f := of_blend S K q fun x h => calc
    a x = m x := blend_right D (by linarith only [p, show d ≤ x from h.1])
    _ ≤ m c := M.strictMono.monotone h.2
    _ ≤ d := by change d⁻¹*c+s ≤ d; rw [mul_neg] at hs; linarith only [hs]
    _ ≤ k x := h.1
  refine ⟨f, ⟨F, fun x hx => blend_right q hx, l, t, fun x hx => ?_⟩, fun x hx => ?_⟩
  ·
    exact (blend_left (f := a) (g := k) q (le_trans hx (by linarith only [D, p]))).trans
      ((blend_left (f := g) (g := m) D hx).trans (by change 1*x+t = _; rw [one_mul]))
  · exact calc
      _ = a (d*x) := blend_left q (by nlinarith only [show x ≤ 1 from hx.2, p])
      _ = m (d*x) := blend_right D (by nlinarith only [show -1 ≤ x from hx.1, p])
      _ = x+s := by simp [m, p.ne']

end RadialProfile
end

end OAI.Geometry.Manifold.Surface.ChartExtension

namespace OAI.Geometry.Manifold.Surface.ChartExtension

open Set Function Filter Metric _root_.Manifold _root_.Topology Real
open scoped ContDiff
open Gluing
noncomputable section

-- Linear complex multiplication & translation.

def affineEquiv (z : ℂ) (h : z ≠ 0) (t : ℂ) : planeStructure.Diffeo planeStructure where
  toFun x := t+z*x
  invFun y := z⁻¹ * (y-t)
  left_inv x := by dsimp; field_simp; ring
  right_inv y := by dsimp; field_simp; ring
  contMDiff_toFun := (show ContDiff ℝ ∞ (fun x : ℂ => t+z*x) from by fun_prop).contMDiff
  contMDiff_invFun := (show ContDiff ℝ ∞ (fun y : ℂ => z⁻¹*(y-t)) from by fun_prop).contMDiff

variable {f : ℝ → ℝ} {w cap : ℝ} {W : ℝ → Circle} {α : Circle}

structure AngularProfile (W : ℝ → Circle) (cap : ℝ) (α : Circle) : Prop where
  smooth : realLine.SmoothMap circleStructure W
  eq_one_above : ∀ t, cap ≤ t → W t = 1
  constant_below : ∃ d, ∀ t, t ≤ d → W t = α

variable (P : RadialProfile f cap) (K : AngularProfile W cap α)

def cylinderEquiv : (circleStructure.prod realLine).Diffeo (circleStructure.prod realLine) := by
  let g := P.toIsIncreasingDiffeomorph.diffeomorph.symm
  let w : ℝ → Circle := W
  refine {
    toFun := fun x => ((w x.2)*x.1, P.toIsIncreasingDiffeomorph.diffeomorph x.2)
    invFun := fun x => ((w (g x.2))⁻¹ * x.1, g x.2)
    left_inv := fun x => ?_
    right_inv := fun x => ?_
    contMDiff_toFun := ?_
    contMDiff_invFun := ?_ }
  · change ((w (g _))⁻¹ * (w x.2*x.1), g _) = _
    rw [show g (P.toIsIncreasingDiffeomorph.diffeomorph x.2) =
        x.2 from Diffeomorph.symm_apply_apply .., inv_mul_cancel_left]
  · change (w (g x.2) * ((w (g x.2))⁻¹ * x.1), _) = _
    rw [mul_inv_cancel_left]; exact Prod.ext rfl (P.toIsIncreasingDiffeomorph.diffeomorph.apply_symm_apply _)
  · change ContMDiff (circleStructure.I.prod realLine.I) (circleStructure.I.prod realLine.I) ∞
      (fun x : Cylinder => (w x.2*x.1, P.toIsIncreasingDiffeomorph.diffeomorph x.2))
    have s : ContMDiff realLine.I circleStructure.I ∞ w := K.smooth
    exact ((s.comp contMDiff_snd).mul contMDiff_fst).prodMk
      (P.toIsIncreasingDiffeomorph.diffeomorph.contMDiff.comp contMDiff_snd)
  · change ContMDiff (circleStructure.I.prod realLine.I) (circleStructure.I.prod realLine.I) ∞
      (fun x : Cylinder => ((w (g x.2))⁻¹*x.1, g x.2))
    have s : ContMDiff realLine.I circleStructure.I ∞ w := K.smooth
    exact (((contMDiff_inv circleStructure.I ∞).comp (s.comp (g.contMDiff.comp contMDiff_snd))).mul
        contMDiff_fst).prodMk (g.contMDiff.comp contMDiff_snd)

def spiral (x : ℂ) : ℂ := if h : x = 0 then 0 else logPolar (cylinderEquiv P K (logPolarInv ⟨x, h⟩))
include P K
@[simp] lemma spiral_center : spiral P K 0 = 0 := by rw [spiral, dite_eq_left rfl]

lemma spiral_logPolar (x : Circle × ℝ) : spiral P K (logPolar x) = logPolar (W x.2*x.1, f x.2) := by
  rw [spiral, dite_eq_right (logPolar_ne_zero x)]; exact congrArg (logPolar ∘ cylinderEquiv P K) (logPolarInv_apply x)

lemma spiral_eventuallyEq_linear {u d : ℝ} (h : ∀ t, t ≤ u → f t = t+d) :
    spiral P K =ᶠ[𝓝 (0 : ℂ)] (fun x => (α : ℂ) * ((exp d : ℂ)*x)) := by
  obtain ⟨b, H⟩ := K.constant_below
  let L := min b u; filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (exp_pos L)] with x hx
  by_cases k : x = 0
  · rw [k, spiral_center, mul_zero, mul_zero]
  obtain ⟨⟨x, t⟩, rfl⟩ := mem_range_logPolar _ k
  rw [spiral_logPolar]; rw [Metric.mem_ball, dist_zero_right, norm_logPolar] at hx
  rcases lt_min_iff.1 (exp_lt_exp.mp hx) with ⟨a, y⟩
  change exp (f t) • ((W t*x : Circle) : ℂ) = _
  rw [H _ a.le, h _ y.le]; unfold logPolar; rw [real_smul_eq_mul, real_smul_eq_mul, Circle.coe_mul, exp_add, Complex.ofReal_mul]; ring

lemma spiral_eq_self (x : ℂ) (h : exp cap ≤ ‖x‖) : spiral P K x = x := by
  obtain ⟨⟨x, t⟩, rfl⟩ := mem_range_logPolar x (norm_pos_iff.mp ((exp_pos cap).trans_le h))
  have E : cap ≤ t := exp_le_exp.mp (h.trans_eq (norm_logPolar _))
  rw [spiral_logPolar]; congr 1
  exact Prod.ext (by change W t*x = x; rw [K.eq_one_above _ E, one_mul]) (P.eq_self_above t E)

private lemma localDiffeomorph_spiral :
    planeStructure.LocalDiffeo planeStructure (spiral P K) := fun x => by
  by_cases h : x = 0
  · subst x; obtain ⟨u, d, h⟩ := P.translates_below
    let c : ℂ := (α : ℂ)*(exp d : ℂ)
    have H : c ≠ 0 := mul_ne_zero α.coe_ne_zero (Complex.ofReal_ne_zero.mpr (exp_pos _).ne')
    apply SmoothStructure.LocalDiffeoAt.congr_of_eventuallyEq
      ((affineEquiv c H 0).isLocalDiffeomorph 0)
    filter_upwards [spiral_eventuallyEq_linear P K h] with y k; rw [k]
    change 0 + ((α : ℂ) * (exp d : ℂ))* y = _; ring
  obtain ⟨a, rfl⟩ := mem_range_logPolar x h
  apply SmoothStructure.LocalDiffeoAt.cancel_right (isLocalDiffeomorph_logPolar a)
  rw [show spiral P K ∘ logPolar = logPolar ∘ cylinderEquiv P K from funext fun x => spiral_logPolar
      P K x]
  exact SmoothStructure.LocalDiffeo.comp (cylinderEquiv P K).isLocalDiffeomorph
    isLocalDiffeomorph_logPolar _

theorem bijective_spiral : Bijective (spiral P K) := by
  have F : ∀ x, spiral P K (logPolar x) = logPolar (cylinderEquiv P K x) := spiral_logPolar P K
  refine ⟨?_, ?_⟩
  · intro x y e; by_cases h : x = 0 <;> by_cases k : y = 0
    · rw [h, k]
    · obtain ⟨w, rfl⟩ := mem_range_logPolar _ k; exact ((logPolar_ne_zero _) ((F w).symm.trans (e.symm.trans (by rw [h, spiral_center])))).elim
    · obtain ⟨w, rfl⟩ := mem_range_logPolar _ h; exact ((logPolar_ne_zero _) ((F w).symm.trans (e.trans (by rw [k, spiral_center])))).elim
    obtain ⟨a, rfl⟩ := mem_range_logPolar _ h; obtain ⟨b, rfl⟩ := mem_range_logPolar _ k
    rw [F, F] at e; rw [(cylinderEquiv P K).injective (isOpenEmbedding_logPolar.injective e)]
  intro x; by_cases h : x = 0
  · subst x; exact ⟨0, spiral_center ..⟩
  obtain ⟨t, rfl⟩ := mem_range_logPolar x h; obtain ⟨b, rfl⟩ := (cylinderEquiv P K).surjective t
  exact ⟨_, F b⟩

def spiralEquiv : planeStructure.Diffeo planeStructure :=
  IsLocalDiffeomorph.diffeomorphOfBijective (localDiffeomorph_spiral P K) (bijective_spiral P K)

end

end OAI.Geometry.Manifold.Surface.ChartExtension

/-! Extend rotations and (complex) linear frame changes near a leg center over the plane. -/

namespace OAI.Geometry.Manifold.Surface.ChartExtension

open Set Function Filter _root_.Topology Metric _root_.Manifold
open scoped ContDiff
open Gluing Real
noncomputable section

def FixesExterior (f : planeStructure.Diffeo planeStructure) (r : ℝ) := ∀ x, r ≤ ‖x‖ → f x = x

lemma FixesExterior.symm {f : planeStructure.Diffeo planeStructure} {r : ℝ}
    (h : FixesExterior f r) :
    FixesExterior f.symm r :=
  fun x k => (Equiv.symm_apply_eq (e := f.toEquiv)).2 (h x k).symm

lemma FixesExterior.trans {f g : planeStructure.Diffeo planeStructure} {r : ℝ}
    (h : FixesExterior f r) (k : FixesExterior g r) :
    FixesExterior (f.trans g) r :=
  fun x l => (congrArg g (h x l)).trans (k x l)

def angularCutoff (α : Circle) (c x : ℝ) :=
  Circle.exp (argument α * (1 - IsIncreasingDiffeomorph.smoothStep (c-1) c x))

theorem angularProfile_cutoff (α : Circle) (c : ℝ) : AngularProfile (angularCutoff α c) c α where
  smooth := by
    let f (x : ℝ) := argument α * (1 - IsIncreasingDiffeomorph.smoothStep (c-1) c x)
    have H : ContDiff ℝ ∞ f :=
      contDiff_const.mul (contDiff_const.sub (IsIncreasingDiffeomorph.smooth_smoothStep ..))
    exact (IsLocalDiffeomorph.contMDiff isLocalDiffeomorph_circle_exp).comp H.contMDiff
  constant_below := ⟨c-1, fun x hx => by
    rw [angularCutoff, IsIncreasingDiffeomorph.smoothStep_eq_zero (by linarith) x hx, sub_zero,mul_one]; exact Circle.exp_arg α⟩
  eq_one_above x hx := by rw [angularCutoff,IsIncreasingDiffeomorph.smoothStep_eq_one (by linarith) x hx, sub_self,mul_zero,Circle.exp_zero]

private lemma extend_contracting_scalar (z : ℂ) (H : z ≠ 0) (h : ‖z‖ ≤ 1) (r : ℝ) (hr : 0 < r) :
    ∃ f : planeStructure.Diffeo planeStructure, FixesExterior f r ∧ (f =ᶠ[𝓝 0] fun x => z*x) := by
  let s := log ‖z‖; let R := log r; let x := normalize z H
  have e : z = (x : ℂ) * ((exp s : ℂ)) := by
    rw [exp_log (norm_pos_iff.mpr H), mul_comm]; exact (norm_smul_normalize z H).symm.trans (real_smul_eq_mul ..)
  have A : s ≤ 0 := Real.log_nonpos (norm_nonneg _) h
  obtain ⟨f, v, p⟩ := RadialProfile.exists_contraction R s A
  let a := angularProfile_cutoff x R
  refine ⟨spiralEquiv v a, fun w u => ?_, ?_⟩
  · apply spiral_eq_self v a w; simpa only [R, exp_log hr] using u
  filter_upwards [spiral_eventuallyEq_linear v a p] with w y

  refine y.trans ?_
  rw [e, mul_assoc]

theorem extend_scalar (z : ℂ) (H : z ≠ 0) (r : ℝ) (hr : 0 < r) :
    ∃ f : planeStructure.Diffeo planeStructure, FixesExterior f r ∧ (f =ᶠ[𝓝 0] fun x => z*x) := by
  rcases le_or_gt ‖z‖ 1 with h|h
  · exact extend_contracting_scalar z H h r hr
  obtain ⟨f, S, e⟩ := extend_contracting_scalar z⁻¹ (inv_ne_zero H)
    (by rw [norm_inv]; exact inv_le_one_of_one_le₀ h.le) r hr
  refine ⟨f.symm, S.symm, ?_⟩
  have k : Tendsto (fun x : ℂ => z*x) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero] using (show Continuous (fun a : ℂ => z*a) from continuous_const.mul
        continuous_id).tendsto (x := (0 : ℂ))
  filter_upwards [k e] with x hx
  refine Equiv.symm_apply_eq (e := f.toEquiv) |>.2 ?_
  exact (hx.trans (inv_mul_cancel_left₀ H x)).symm

end

end OAI.Geometry.Manifold.Surface.ChartExtension

/-! ## Performing local frame changes across a finite family of hole charts -/

namespace OAI.Geometry.Manifold.Surface.ChartExtension

open Filter Function Set _root_.Topology TopologicalSpace _root_.Manifold
open scoped ContDiff
open Gluing
noncomputable section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {k m : ℕ} (U : Set X) {K : SmoothStructure X k} {T : SmoothStructure Y m}

def FixesOutside (e : K.Diffeo K) : Prop := ∀ x ∉ U, e x = x

variable {U}
namespace FixesOutside
variable {e : K.Diffeo K} (h : FixesOutside U e)
include h
lemma symm : FixesOutside U e.symm :=
  fun x k => (Equiv.symm_apply_eq (e := e.toEquiv)).2 (h x k).symm

lemma maps_into {x : X} (k : x ∈ U) : e x ∈ U := by
  by_contra g
  have j := h.symm _ g
  rw [Diffeomorph.symm_apply_apply] at j; exact g (j ▸ k)

end FixesOutside

private def extendById (f : X → Y) (e : K.Diffeo K) (y : Y) : Y := by
  classical
  exact if h : y ∈ range f then f (e h.choose) else y

omit [TopologicalSpace Y] in
private lemma extendById_of_not_mem (f : X → Y) (e : K.Diffeo K) (y : Y) (h : y ∉ range f) :
    extendById f e y = y := by
  rw [extendById, dite_eq_right h]

omit [TopologicalSpace Y] in
private lemma extendById_apply (f : X → Y) (e : K.Diffeo K) (x : X) (h : Injective f) :
    extendById f e (f x) = f (e x) := by
  rw [extendById, dite_eq_left (mem_range_self x), h (mem_range_self _).choose_spec]

lemma exists_extension_by_id [T2Space Y] (f : X → Y) (F : K.LocalDiffeo T f) (I : Injective f)
    (e : K.Diffeo K)
    (h : IsCompact U) (k : FixesOutside U e) : ∃ E : T.Diffeo T, FixesOutside (range f) E ∧
      (∀ x, E (f x) = f (e x)) := by
  have b : Bijective (extendById f e) := by
    have l (g : K.Diffeo K) : LeftInverse (extendById f g.symm) (extendById f g) := fun y => by
      by_cases k : y ∈ range f
      · obtain ⟨x, rfl⟩ := k; rw [extendById_apply f g _ I, extendById_apply f g.symm _ I, Diffeomorph.symm_apply_apply]
      rw [extendById_of_not_mem _ _ y k, extendById_of_not_mem _ _ y k]
    exact ⟨(l e).injective, (show RightInverse (extendById f e.symm) (extendById f e) from l
          e.symm).surjective⟩
  have l : T.LocalDiffeo T (extendById f e) := by
    intro x; by_cases g : x ∈ range f
    · obtain ⟨t, rfl⟩ := g; apply SmoothStructure.LocalDiffeoAt.cancel_right (F t)
      rw [show extendById f e ∘ f = f ∘ e from funext fun x => extendById_apply f e x I]
      exact (SmoothStructure.LocalDiffeo.comp e.isLocalDiffeomorph F) _
    apply SmoothStructure.LocalDiffeoAt.congr_of_eventuallyEq (T.id_local x)
    have hx : x ∈ (f '' U)ᶜ := fun k => g (image_subset_range _ _ k)
    filter_upwards [(h.image (SmoothStructure.LocalDiffeo.isOpenEmbedding F
            I).continuous).isClosed.isOpen_compl.mem_nhds hx] with y hy
    by_cases K' : y ∈ range f
    · obtain ⟨y, rfl⟩ := K'; rw [extendById_apply f e y I, k y (fun a => hy (mem_image_of_mem f a))]; rfl
    exact (extendById_of_not_mem _ _ y K').symm
  exact ⟨IsLocalDiffeomorph.diffeomorphOfBijective l b, extendById_of_not_mem f e,
      fun x => extendById_apply f e x I⟩

private theorem exists_disjoint_extension {ι : Type} [Finite ι] (U : ι → Set X)
    (D : Pairwise (fun i j => Disjoint (U i) (U j)))
    (e : ι → K.Diffeo K) (H : ∀ i, FixesOutside (U i) (e i)) : ∃ E : K.Diffeo K, ∀ i x,
      x ∈ U i → E x = (e i x) := by
  classical
  have part (s : Finset ι) :
      ∃ E : K.Diffeo K, FixesOutside (⋃ i ∈ s, U i) E ∧ (∀ i ∈ s, ∀ x ∈ U i, E x = e i x) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨Diffeomorph.refl ..,fun _ _ => rfl,by simp⟩
    | @insert i s h ih =>
      obtain ⟨V, w, W⟩ := ih
      have a {x : X} (k : x ∈ U i) : x ∉ (⋃ i ∈ s, U i) := by
        simp only [mem_iUnion, not_exists]
        intro i' m e; apply disjoint_left.mp (D (show i ≠ i' from fun E => h (E.symm ▸ m))) k e
      refine ⟨(e i).trans V, fun x A => ?_, ?_⟩
      · simp only [Finset.set_biUnion_insert, mem_union, not_or] at A
        exact (congrArg V (H i x A.1)).trans (w x A.2)
      · simp only [Finset.mem_insert]; intro j Hj x Hx
        rcases Hj with rfl|m
        · exact w _ (a ((H j).maps_into Hx))
        exact (congrArg V (H i x (fun t => a t (mem_iUnion₂.mpr ⟨j, m, Hx⟩)))).trans (W j m x Hx)
  have := Fintype.ofFinite ι; obtain ⟨V, -, v⟩ := part Finset.univ; exact ⟨V, fun i => v i (Finset.mem_univ _)⟩

variable {M : Type} [TopologicalSpace M] [T2Space M] {B : SmoothStructure M 2}

structure SupportedInChart (C : DiskChart B) (e : planeStructure.Diffeo planeStructure) : Prop where
  exists_support_radius : ∃ t, t < C.radius ∧ FixesExterior e t

namespace SupportedInChart
variable {C : DiskChart B} {e : planeStructure.Diffeo planeStructure} (D : SupportedInChart C e)
include D
omit [T2Space M]
lemma symm : SupportedInChart C e.symm := by
  obtain ⟨t, h, k⟩ := D.exists_support_radius; exact ⟨t, h, k.symm⟩

lemma maps_into_disk (x : openDisk C.radius) : e x.val ∈ openDisk C.radius := by
  obtain ⟨t, h, k⟩ := D.exists_support_radius
  by_contra g
  have j := k.symm (e x.val) (le_trans h.le (le_of_not_gt (mem_openDisk.not.1 g)))
  rw [Diffeomorph.symm_apply_apply] at j; exact g (j ▸ x.2)

def restrictDisk :
    (planeStructure.restrict (openDisk C.radius)).Diffeo (planeStructure.restrict
        (openDisk C.radius)) := by
  let g := fun x : openDisk C.radius => (⟨e (x : ℂ), D.maps_into_disk x⟩ : openDisk C.radius)
  have b : Bijective g := by
    constructor
    · exact fun x y h => Subtype.ext (e.injective (congrArg Subtype.val h))
    intro x; exact ⟨⟨e.symm x, D.symm.maps_into_disk x⟩, Subtype.ext (Diffeomorph.apply_symm_apply e _)⟩
  exact IsLocalDiffeomorph.diffeomorphOfBijective (f := g)
    (show (planeStructure.restrict (openDisk C.radius)).LocalDiffeo _ g from fun x => SmoothStructure.cancel_left (SmoothStructure.localDiffeoAt_inclusion (A := planeStructure) (openDisk C.radius) (g x)) Subtype.val_injective
      (SmoothStructure.LocalDiffeoAt.comp (SmoothStructure.localDiffeoAt_inclusion (A := planeStructure) _ x) (e.isLocalDiffeomorph x.val))) b

variable [T2Space M]

lemma exists_extension :
    ∃ E : B.Diffeo B, FixesOutside (range C.map) E ∧ ∀ x, E (C.map x) =
      C.map (D.restrictDisk x) := by
  obtain ⟨t, h, k⟩ := D.exists_support_radius
  let U : Set ↥(openDisk C.radius) := Subtype.val ⁻¹' (Metric.closedBall 0 t)
  have hu : IsCompact U := by
    apply IsEmbedding.subtypeVal.isCompact_iff.mpr
    rw [show Subtype.val '' U = Metric.closedBall (0 : ℂ) t by
      ext x; constructor; rintro ⟨u, w, rfl⟩; exact w
      intro W; exact ⟨⟨x,mem_openDisk.mpr (lt_of_le_of_lt (by simpa using W) h)⟩,W,rfl⟩]
    exact isCompact_closedBall ..
  exact exists_extension_by_id C.map C.localDiffeomorph C.injective D.restrictDisk hu
    (fun x H => Subtype.ext (k x.val (show t < ‖x.val‖ from by simpa [U] using H).le))

end SupportedInChart

lemma extend_on_disks {θ : Type} [Finite θ] (P : DiskFamily B θ)
    (e : θ → planeStructure.Diffeo planeStructure) (h : ∀ i, SupportedInChart (P.chart i) (e i)) :
    ∃ E : B.Diffeo B, ∀ i x, E ((P.chart i).map x) = (P.chart i).map ((h i).restrictDisk x) := by
  choose Es u v using fun i => (h i).exists_extension
  obtain ⟨E, k⟩ :=
    exists_disjoint_extension (fun i => range (P.chart i).map) P.pairwise_disjoint Es u
  exact ⟨E, fun i x => (k i _ (mem_range_self x)).trans (v i x)⟩

end

end OAI.Geometry.Manifold.Surface.ChartExtension

/-! ## Keep a perturbation in a coordinate disk -/

namespace OAI.Geometry.Manifold.Surface.ChartExtension.Bump

open Set Function Filter _root_.Topology _root_.Manifold Real Metric
open scoped ContDiff NNReal
open Gluing
noncomputable section
abbrev PlaneEnd := ℂ →L[ℝ] ℂ

private theorem isUnit_one_add {A : PlaneEnd} (h : ‖A‖ ≤ 1/2) : IsUnit (1+A) := by
  rw [show 1+A = 1-(-A) by abel]
  apply isUnit_one_sub_of_norm_lt_one; rw [norm_neg]; exact lt_of_le_of_lt h (by norm_num)

theorem exists_equiv_of_deriv_bound (f : ℂ → ℂ) (D : ContDiff ℝ ∞ f)
    (H : ∀ x, ‖fderiv ℝ f x‖ ≤ 1/2) :
    ∃ e : planeStructure.Diffeo planeStructure, ∀ x, e x = x + f x := by
  let g : ℂ → ℂ := fun x => x + f x
  let i := ContinuousLinearEquiv.refl ℝ ℂ
  let r : ℝ≥0 := ⟨1/2, by norm_num⟩
  have v : Differentiable ℝ f := D.differentiable (by norm_num)
  have K : LipschitzWith r f :=
    lipschitzWith_of_nnnorm_fderiv_le v (fun x => (show ‖_‖ ≤ _ from H x))
  have P : ApproximatesLinearOn g (i : PlaneEnd) univ r := by
    apply ApproximatesLinearOn.approximatesLinearOn_iff_lipschitzOnWith.2
    rw [show g - ⇑(i : PlaneEnd) = f from funext fun x => (show x+f x-x = f x by abel)]
    exact K.lipschitzOnWith
  let h : Subsingleton ℂ ∨ r < ‖(i.symm : PlaneEnd)‖₊⁻¹ := Or.inr (by
    change r < ‖ContinuousLinearMap.id ℝ ℂ‖₊⁻¹
    rw [ContinuousLinearMap.nnnorm_id, inv_one]; exact (show (1/2:ℝ) < 1 by norm_num))
  let G := P.toHomeomorph _ h
  have gder (x : ℂ) : HasFDerivAt g (1+fderiv ℝ f x) x := (hasFDerivAt_id x).add (v x).hasFDerivAt
  have w (x : ℂ) : ∃ l : ℂ ≃L[ℝ] ℂ, HasFDerivAt g (l : PlaneEnd) x := by
    obtain ⟨w, e⟩ := isUnit_one_add (H x); exact ⟨ContinuousLinearEquiv.unitsEquiv ℝ ℂ w, by rw [show (((ContinuousLinearEquiv.unitsEquiv ℝ ℂ) w) : PlaneEnd) = (w : PlaneEnd) from rfl, e]; exact gder x⟩
  have sm : ContDiff ℝ ∞ g := contDiff_id.add D
  exact ⟨{ __ := (G : ℂ ≃ ℂ)
           contMDiff_toFun := sm.contMDiff
           contMDiff_invFun := (Homeomorph.contDiff_symm G (fun x => (w x).choose_spec) sm).contMDiff }, fun _ => rfl⟩

private def cutoff : ContDiffBump (0 : ℂ) := ⟨1, 2, by norm_num, by norm_num⟩

private lemma exists_fderiv_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ closedBall (0 : ℂ) 2, ‖fderiv ℝ (cutoff : ℂ → ℝ) x‖ ≤ B := by
  let f := fun x => ‖fderiv ℝ (cutoff : ℂ → ℝ) x‖
  have p : ContDiff ℝ 1 (cutoff : ℂ → ℝ) := cutoff.contDiff
  obtain ⟨A, W⟩ :=
    ((isCompact_closedBall (0 : ℂ) 2).image (show Continuous f from (p.continuous_fderiv
            (by norm_num)).norm)).bddAbove
  exact ⟨max A 0, le_max_right .., fun x H => le_trans (W (mem_image_of_mem _ H)) (le_max_left ..)⟩

private def localize (r : ℝ) (g : ℂ → ℂ) (x : ℂ) := cutoff (r⁻¹ • x) • g x

variable {r B d : ℝ} {g : ℂ → ℂ}

private lemma norm_inv_smul (X : ℂ) (hr : 0 < r) : ‖r⁻¹ • X‖ = r⁻¹ * ‖X‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]

lemma localize_eq_zero (hr : 0 < r) (g : ℂ → ℂ) {x : ℂ} (h : 2*r ≤ ‖x‖) : localize r g x = 0 := by
  have hs : (2 : ℝ) ≤ dist (r⁻¹ • x) 0 := by
    rw [dist_zero_right, norm_inv_smul x hr, le_inv_mul_iff₀ hr]; rw [mul_comm]; exact h
  rw [localize, cutoff.zero_of_le_dist hs, zero_smul]

lemma localize_eq (hr : 0 < r) (g : ℂ → ℂ) {x : ℂ} (h : ‖x‖ ≤ r) : localize r g x = g x := by
  have hs : r⁻¹ • x ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall, dist_zero_right, norm_inv_smul x hr, inv_mul_le_iff₀ hr, mul_one]; exact h
  rw [localize, cutoff.one_of_mem_closedBall hs, one_smul]

-- First derivative estimate localized to a closed ball.
private lemma norm_fderiv_localize_le (hr : 0 < r) (hB : ∀ x ∈ closedBall (0 : ℂ) 2,
      ‖fderiv ℝ (cutoff : ℂ → ℝ) x‖ ≤ B)
    (u : 0 ≤ B) (K : ∀ x ∈ closedBall (0 : ℂ) (2*r), ContDiffAt ℝ ∞ g x)
    (V : ∀ x ∈ closedBall (0 : ℂ) (2*r), ‖fderiv ℝ g x‖ ≤ d)
    (h : 0 ≤ d) (gx : g 0 = 0) (x : ℂ) :
    ContDiffAt ℝ ∞ (localize r g) x ∧ ‖fderiv ℝ (localize r g) x‖ ≤ (1+2*B)*d := by
  let U := closedBall (0 : ℂ) (2*r)
  by_cases k : x ∈ U
  · have f (x : ℂ) (k : x ∈ U) := ((K x k).differentiableAt (by norm_num)).hasFDerivAt
    have hx := mem_closedBall.mp k
    rw [dist_zero_right] at hx
    have he := (convex_closedBall (0 : ℂ) (2*r)).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun y k => (f y k).hasFDerivWithinAt) V (mem_closedBall_self (by positivity)) k
    rw [gx, sub_zero, sub_zero] at he
    have M : ‖g x‖ ≤ d*(2*r) := he.trans (mul_le_mul_of_nonneg_left hx h)
    let L := r⁻¹ • ContinuousLinearMap.id ℝ ℂ
    have l : L x = r⁻¹ • x := rfl
    have p : ContDiff ℝ ∞ (cutoff : ℂ → ℝ) := cutoff.contDiff
    have H := (p.differentiable (by norm_num) (L x)).hasFDerivAt
    let F := fderiv ℝ (cutoff : ℂ → ℝ) (L x)
    let T := cutoff (L x) • fderiv ℝ g x + (F.comp L).smulRight (g x)
    have J : HasFDerivAt (localize r g) T x := (H.comp x L.hasFDerivAt).smul (f x k)
    refine ⟨(p.comp L.contDiff).contDiffAt.smul (K x k), ?_⟩
    have hs : ‖cutoff (L x)‖ ≤ 1 := by rw [Real.norm_eq_abs,abs_of_nonneg cutoff.nonneg]; exact cutoff.le_one
    have hs' : ‖F‖ ≤ B := hB (L x) (by
      rw [mem_closedBall, dist_zero_right, l, norm_inv_smul _ hr, inv_mul_le_iff₀ hr]; simpa only [mul_comm r] using hx)
    have Hl : ‖F.comp L‖ ≤ B*r⁻¹ := by
      apply le_trans (ContinuousLinearMap.opNorm_comp_le ..)
      rw [show ‖L‖ = r⁻¹ by simp [L, norm_smul, Real.norm_eq_abs, abs_of_pos hr]]; exact mul_le_mul_of_nonneg_right hs' (by positivity)
    rw [J.fderiv]
    calc
      ‖T‖ ≤ _ := norm_add_le ..
      _ = ‖cutoff (L x)‖ * ‖fderiv ℝ g x‖ + ‖F.comp L‖ * ‖g x‖ := by
        rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply]
      _ ≤ 1*d + B*r⁻¹*(d*(2*r)) := add_le_add (mul_le_mul hs (V x k) (norm_nonneg _) (by positivity))
        (mul_le_mul Hl M (norm_nonneg _) (by positivity))
      _ = _ := by field_simp
  have l : localize r g =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [(isClosed_closedBall (x := (0 : ℂ)) (ε := 2*r)).isOpen_compl.mem_nhds k] with x
      hx
    exact localize_eq_zero hr g (le_of_not_ge (fun h => hx (by simpa using h)))
  refine ⟨contDiffAt_const.congr_of_eventuallyEq l, ?_⟩
  rw [l.fderiv_eq, show fderiv ℝ (fun _ : ℂ => (0 : ℂ)) x = 0 from (hasFDerivAt_const (c := (0 : ℂ)) (𝕜 := ℝ) (x := x)).fderiv, norm_zero]; positivity

private theorem extend_tangent_to_id (f : ℂ → ℂ) {t : Set ℂ} (h : t ∈ 𝓝 (0 : ℂ))
    (k : ∀ x ∈ t, ContDiffAt ℝ ∞ f x) (X : f 0 = 0) (Y : HasFDerivAt f (0 : PlaneEnd) 0)
    {r : ℝ} (p : 0 < r) : ∃ w : planeStructure.Diffeo planeStructure, FixesExterior w r ∧
      (w =ᶠ[𝓝 0] fun x => x+f x) := by
  obtain ⟨B, B0, Bh⟩ := exists_fderiv_bound
  let d := (2 : ℝ)⁻¹ / (1+2*B)
  have D : 0 < d := div_pos (by norm_num) (by linarith)
  have I := ((k 0 (mem_of_mem_nhds h)).continuousAt_fderiv (by norm_num))
  have H : ∀ᶠ x in 𝓝 (0 : ℂ), ‖fderiv ℝ f x‖ < d :=
    I.norm.preimage_mem_nhds (Iio_mem_nhds (by simpa [Y.fderiv] using D))
  obtain ⟨e, e0, ke⟩ := Metric.mem_nhds_iff.mp h
  obtain ⟨u, u0, ku⟩ := Metric.mem_nhds_iff.mp H
  let R := min (min e u) r / 3
  have R0 : 0 < R := by positivity
  have l : 2*R < min (min e u) r := by dsimp only [R] at *; linarith
  have i := l.trans_le ((min_le_left _ _).trans (min_le_left e u))
  have A :=
    fun x => norm_fderiv_localize_le (g := f) R0 Bh B0 (fun y hy => k y
        (ke (closedBall_subset_ball i hy)))
    (fun y hy => (show ‖fderiv ℝ f y‖ < d from ku (closedBall_subset_ball (l.trans_le ((min_le_left _ _).trans (min_le_right e u))) hy)).le) D.le X x
  obtain ⟨w, h⟩ := exists_equiv_of_deriv_bound _ (contDiff_iff_contDiffAt.mpr fun x => (A x).1) (fun x => (A x).2.trans_eq (by dsimp only [d]; field_simp))
  refine ⟨w, fun x hx => ?_, ?_⟩
  · rw [h, localize_eq_zero R0 f (l.le.trans ((min_le_right _ _).trans hx)), add_zero]
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) R0] with x hx
  exact (h x).trans (by rw [localize_eq R0 f (le_of_lt (show ‖x‖ < R from by simpa using hx))])

/-- The local extension lemma, assuming complex derivative at the point (smooth at all points of
a neighborhood over `ℝ`). -/
theorem extend_germ (f : ℂ → ℂ) (t : Set ℂ) (h : t ∈ 𝓝 (0 : ℂ))
    (k : ∀ x ∈ t, ContDiffAt ℝ ∞ f x) {g : ℂ} (Hg : g ≠ 0) (X : f 0 = 0)
    (H : HasDerivAt f g 0) (r : ℝ) (p : 0 < r) : ∃ w : planeStructure.Diffeo planeStructure,
      FixesExterior w r ∧ (w =ᶠ[𝓝 0] f) := by
  obtain ⟨w, P, hP⟩ := extend_scalar g Hg r p
  let u (x : ℂ) := g⁻¹ * f x - x
  have hs : HasDerivAt u 0 0 := by
    convert! (H.const_mul g⁻¹).sub (hasDerivAt_id (0 : ℂ)) using 1; simp [Hg]
  have hr : HasFDerivAt u (0 : PlaneEnd) 0 := by
    convert! hs.hasFDerivAt.restrictScalars ℝ using 1 ; ext ; simp
  obtain ⟨W, T, F⟩ := extend_tangent_to_id u h (fun x hx =>
    (contDiffAt_const.mul (k x hx)).sub contDiffAt_id) (by simp [u,X]) hr p
  refine ⟨W.trans w, T.trans P, ?_⟩
  have d : W 0 = 0 := by simpa only [u,X,mul_zero,sub_zero,zero_add] using F.eq_of_nhds
  have l : Tendsto W (𝓝 0) (𝓝 0) := by nth_rw 2 [← d]; exact W.continuous.continuousAt (x := 0)
  filter_upwards [F, l hP] with x hx e
  change w (W x) = _
  rw [show w (W x) = _ from (e : _ = g*W x), hx]
  dsimp only [u]; field_simp; ring

end

end OAI.Geometry.Manifold.Surface.ChartExtension.Bump
