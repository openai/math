module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex.PatchVolume
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex.Projection
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsMetricBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsTensor

/-!
# Geometry of a patch

Limiting projection out of the extension-chart magnification into a window.
Although the actual maps only converge continuously locally, one can substitute
the limiting frame coordinate change and project by limits of smooth maps.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Matrix
open scoped ContDiff Topology Matrix.Norms.Elementwise

open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

open SmoothBranching.Coord Projection

@[elab_without_expected_type]
lemma at_point {ι E Y : Type} [TopologicalSpace E] {l : Filter ι} {x : E}
    {f : ι × E → Y} {k : Filter Y} (h : Tendsto f (l ×ˢ 𝓝 x) k) : Tendsto (fun i => f (i,x)) l k :=
  h.comp (tendsto_id.prodMk tendsto_const_nhds)

lemma near_prod {ι E : Type} [TopologicalSpace E] {l : Filter ι} {x : E} {P : ι × E → Prop}
    (h : ∀ᶠ t in l ×ˢ 𝓝 x, P t) : ∀ᶠ y in 𝓝 x, ∀ᶠ t in l ×ˢ 𝓝 y, P t := by
  obtain ⟨A,a,B,b,g⟩ := mem_prod_iff.mp h
  exact (eventually_eventually_nhds.mpr b).mono fun _ d =>
    mem_of_superset (prod_mem_prod a d) g

def Lands (l : Filter ℕ) (z : ℕ → Zoom) (w : Window) (x p : X) :=
  Tendsto (fun t => (z t.1).f t.2 - w.shift t.1) (l ×ˢ 𝓝 x) (𝓝 p)

def Cell.Vacuum (c : Cell) :=
  c.Regular ∧ ∀ x ∈ c.U, ricci c.g x = 0

structure Scene (c : Cell) (d : Device) (u : Ultrafilter ℕ) (z : ℕ → Zoom)
    (w : Window) (F : X → X) (x : X) (s : Patch) : Prop where
  vacuum : c.Vacuum
  zoom : ∀ᶠ i in u, (z i).In c
  domain : ∀ᶠ t in (u : Filter ℕ) ×ˢ 𝓝 x, t.2 ∈ (z t.1).U
  lands : ∀ᶠ y in 𝓝 x, Lands u z w y (F y)
  window : w.Good c u (F x)
  valid : s.Valid c d u z x w (F x)

variable {c : Cell} {d : Device} {l : Filter ℕ} {z : ℕ → Zoom} {x p : X}
  {w : Window} {s : Patch}

lemma Lands.point (h : Lands l z w x p) :
    Tendsto (fun i => (z i).f x - w.shift i) l (𝓝 p) :=
  h.comp (tendsto_id.prodMk tendsto_const_nhds)

namespace Patch.Valid

variable (h : s.Valid c d l z x w p)
include h

lemma loc : Local s.H x :=
  ⟨h.conf.self_of_nhds.1.of_le (by decide), h.conf.self_of_nhds.2.1⟩

lemma tends_H : Tendsto s.H (𝓝 x) (𝓝 0) := h.center ▸ h.loc.1.continuousAt.tendsto

lemma lands : ∀ᶠ y in 𝓝 x, Lands l z w y (s.P (s.H y)) := by
  filter_upwards [h.read, h.tends_H.eventually h.proj, near_prod h.emit] with y hr hp he
  refine (hp.tendsto.comp (tendsto_fst.prodMk hr)).congr' ?_
  filter_upwards [he] with t ht
  exact congrArg (· - w.shift t.1) ht.1

lemma center_cone : ∃ r : ℝ, 0 < r ∧
    (Cone.minkowski 4).pull (jacmat s.H x) = (Cone.minkowski 4).scale r := by
  have h' := h.conf.self_of_nhds.2.2
  rw [h.center,h.mink] at h'
  exact h'

end Patch.Valid

lemma Frame.Valid.pull {b : Frame} (h : b.Valid c) :
    SmoothBranching.pull (c.g b.p) b.A = b.len^2 • eta 4 :=
  congrArg Cone.g h.cone

private lemma target (hv : c.Vacuum) (hw : w.Good c l p) :
    ∀ᶠ t in l ×ˢ 𝓝 p, IsMetricAt 2 (w.localize c t.1) t.2 ∧
      ricci (w.localize c t.1) t.2 = 0 := by
  filter_upwards [hw.2.1, tendsto_fst.eventually hw.1] with t ht hl
  refine ⟨(isMetricAt_window _ _ hl.ne' _).mpr ((hv.1.metric ht).of_le (by decide)), ?_⟩
  have e : w.localize c t.1 = ((w.L t.1)^2)⁻¹ • (fun x => c.g (x + w.shift t.1)) :=
    funext fun x => by rw [Pi.smul_apply, add_comm x]; rfl
  rw [e, ricci_smul (inv_ne_zero (pow_ne_zero _ hl.ne')), ricci_comp_add_right, add_comm]
  exact hv.2 _ ht

namespace Patch

private def T (s : Patch) (d : Device) (w : Window) (i : ℕ) := s.proj d w i ∘ s.H
private def src (s : Patch) (c : Cell) (d : Device) (i : ℕ) := pullback s.H (s.metric c d i)

private lemma jproj (i : ℕ) (x : X) :
    jacmat (s.proj d w i) x = jacmat ((s.b i).emit d) x := by
  unfold jacmat pd proj
  rw [fderiv_sub_const]

private lemma rel {i : ℕ} (dp : DifferentiableAt ℝ (s.proj d w i) (s.H x))
    (dh : DifferentiableAt ℝ s.H x) (n : (s.b i).len ≠ 0) :
    pullback (s.T d w i) (w.localize c i) x = ((s.b i).len / w.L i)^2 • s.src c d i x := by
  have a : tx (w.a i) 0 + s.proj d w i (s.H x) = (s.b i).emit d (s.H x) :=
    add_sub_cancel _ _
  rw [pullback, T, jacmat_comp dp dh, jproj, Window.localize, Coord.window, Function.comp_apply,
    a, smul_pull, pull_mul, src, pullback, metric, Frame.metric, Pi.smul_apply, smul_pull, smul_smul,
    pullback, div_pow, div_eq_mul_inv]
  rw [mul_comm ((s.b i).len ^ 2), mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ n), mul_one]

private lemma center_src (h : s.Valid c d l z x w p) :
    ∀ᶠ i in l, s.src c d i x = s.model x := by
  filter_upwards [h.frame] with i hi
  obtain ⟨hp,v,e,j⟩ := hi
  rw [src,model,pullback,pullback,h.center,h.mink,metric,Frame.metric,Pi.smul_apply,
    pullback,e,← hp,j,v.pull, inv_smul_smul₀ (pow_ne_zero _ v.positive.ne')]

end Patch

variable {u : Ultrafilter ℕ} {F : X → X}

namespace Scene

variable (h : Scene c d u z w F x s)
include h

lemma eq : s.P ∘ s.H =ᶠ[𝓝 x] F := by
  filter_upwards [h.valid.lands,h.lands] with y hy h'
  exact tendsto_nhds_unique hy.point h'.point

private lemma proj : ∀ᶠ y in 𝓝 x, TendsCAt 3 u (s.T d w) F y := by
  filter_upwards [h.valid.conf, h.valid.tends_H.eventually h.valid.proj,
    h.eq.eventuallyEq_nhds] with y hd hp e
  have t := hd.1.tendsCAt.andThen hp
  exact (t.of_le (by decide)).congr (Eventually.of_forall fun _ => rfl) e

private lemma conf : ∀ᶠ y in 𝓝 x, ∃ r : ℝ, 0 < r ∧ s.model y = r • eta 4 := by
  filter_upwards [h.valid.conf] with y hy
  obtain ⟨r,hr,e⟩ := hy.2.2
  exact ⟨r,hr,congrArg Cone.g e⟩

/-- The smooth approximants T satisfy the homothety relation on a neighborhood. -/
private lemma move :
    ∀ᶠ t in (u : Filter ℕ) ×ˢ 𝓝 x,
      Move (s.src c d t.1) (s.T d w t.1) (w.localize c t.1) t.2 := by
  have dp := h.valid.proj.self_of_nhds.eventually_contDiffAt le_rfl (by decide)
  have hd := ((tendsto_fst.prodMk (h.valid.tends_H.comp tendsto_snd)).eventually dp).and
    (tendsto_snd.eventually h.valid.conf)
  have tt := (tendsto_fst.prodMk h.proj.self_of_nhds.tendsto).eventually
    (target h.vacuum h.window)
  filter_upwards [hd.eventually_snd, tt, tendsto_fst.eventually (h.valid.frame.and h.window.1)]
    with t hd' ht hi
  have len := hi.1.2.1.positive.ne'
  refine ⟨ht.1, ht.2, _, div_ne_zero len hi.2.ne', ?_⟩
  filter_upwards [hd'] with y hy
  exact Patch.rel (hy.1.differentiableAt (by decide)) (hy.2.1.differentiableAt (by decide)) len

private lemma limit :
    ∀ᶠ y in 𝓝 x, Limit u (s.src c d) s.model (s.T d w) F (w.localize c) w.g y := by
  have sliced : ∀ᶠ y in 𝓝 x, Sliced (s.model y) := by
    filter_upwards [h.conf]
    rintro y ⟨r,hr,e⟩
    rw [e]
    exact (sliced_eta _).smul hr
  have tgt := h.proj.self_of_nhds.contDiffAt.continuousAt.tendsto.eventually h.window.2.2
  filter_upwards [tgt, h.proj, near_prod h.move, h.valid.conf, sliced.eventually_nhds,
    h.valid.tends_H.eventually h.valid.metric] with y ht hp hv hc sl hm
  have src := (hm.1.of_le (show (3:ℕ∞ω) ≤ _ from by decide)).coord_pullback hc.1.tendsCAt
  exact ⟨src, ⟨src.contDiffAt, sl.mono fun _ s => s.isSymm, sl.self_of_nhds.det_ne⟩,
    hp, ht.1.of_le (by decide), ht.2.det_ne, hv.curry.mono fun _ h => h.self_of_nhds⟩

theorem profile [CurvatureAPI] [ConformalAPI] :
    ∃ q, Sharp q ∧ Shape s.model q x ∧ Projects q F w.g x ∧
      ∃ S ∈ 𝓝 x, Vague S u (fun i => (z i).volume c) q s.unit := by
  have vacuum := shape_of_vacuum ((h.limit.and h.conf).mono fun y e =>
    ⟨e.1.metric, e.1.vacuum, e.2⟩)
  obtain ⟨flat,q,sh,sq⟩ := vacuum
  exact ⟨q,sq,sh,h.limit.self_of_nhds.projects (Patch.center_src h.valid) sh flat,
    h.valid.vague h.vacuum.1 h.zoom h.domain sh⟩

lemma jac :
    Tendsto (fun i => (s.b i).A * jacmat s.H x) u (𝓝 (jacmat F x)) := by
  refine h.limit.self_of_nhds.tends_jac.congr' ?_
  have dp := h.valid.proj.self_of_nhds.eventually_contDiffAt le_rfl (by decide)
  filter_upwards [h.valid.frame,dp.curry] with i hi hd
  have d' : DifferentiableAt ℝ (s.proj d w i) (s.H x) := by
    rw [h.valid.center]
    exact hd.self_of_nhds.differentiableAt (by decide)
  rw [Patch.T, jacmat_comp d' (h.valid.loc.1.differentiableAt one_ne_zero),h.valid.center,
    Patch.jproj,hi.2.2.2]

end Scene

/-! ## Frames and the projection differential -/

def vertical : X := Pi.single 0 1

lemma vertical_time : (Cone.minkowski 4).time vertical := Cone.minkowski_time_single_zero _

/-- Unless zero, the linear map points strictly forward (test vertically). -/
def Points (B : Matrix4) := B ≠ 0 → 0 < (B *ᵥ vertical) 0

private lemma points {B g : Matrix4} (hg : Sliced g)
    (h : ∀ v, (Cone.minkowski 4).time v → (Cone.ofSlice g).causal (B *ᵥ v)) : Points B := by
  intro n
  apply hg.causal_pos (h _ vertical_time)
  intro e
  have z (v : X) : B *ᵥ v = 0 := by
    have plus (w : X) : ∀ᶠ t : ℝ in 𝓝 0, (Cone.ofSlice g).causal (t • (B *ᵥ w)) := by
      have ht : Tendsto (fun t : ℝ => vertical + t • w) (𝓝 0) (𝓝 vertical) := by
        simpa only [zero_smul,add_zero,id_eq] using!
          (tendsto_const_nhds (x := vertical)).add
            ((tendsto_id (α := ℝ) (x := 𝓝 0)).smul (tendsto_const_nhds (x := w)))
      filter_upwards [ht ((Cone.good_minkowski _).isOpen_time.mem_nhds vertical_time)] with t ht'
      have hy := h _ (show (Cone.minkowski 4).time (vertical + t • w) from ht')
      rwa [mulVec_add, e, zero_add, mulVec_smul] at hy
    obtain ⟨t,⟨a,b⟩,ne⟩ := ((((plus v).and (plus (-v))).filter_mono
      nhdsWithin_le_nhds).and (eventually_mem_nhdsWithin (a := (0:ℝ)) (s := {0}ᶜ))).exists
    rw [mulVec_neg, smul_neg] at b
    exact (smul_eq_zero.mp (hg.good.eq_zero a b)).resolve_left ne
  exact n (ext_of_mulVec_single fun _ => by rw [zero_mulVec,z])

lemma Frame.Valid.nz {b : Frame} (h : b.Valid c) : b.A ≠ 0 := by
  intro e
  exact h.det (by rw [e,det_zero])

namespace Scene

variable (h : Scene c d u z w F x s)
include h

private def here (c : Cell) (z : ℕ → Zoom) (w : Window) (x : X) (i : ℕ) :=
  ((w.L i)^2)⁻¹ • c.g ((z i).f x)

private lemma metric : Tendsto (here c z w x) u (𝓝 (w.g (F x))) := by
  refine (h.window.2.2.self_of_nhds.1.tendsto_apply h.lands.self_of_nhds.point).congr fun i => ?_
  rw [Window.localize,Coord.window,Window.shift,add_sub_cancel]
  rfl

lemma points_scaled {r : ℕ → ℝ} {B : Matrix4} (hr : ∀ᶠ i in u, 0 < r i)
    (t : Tendsto (fun i => r i • ((s.b i).A * jacmat s.H x)) u (𝓝 B)) : Points B := by
  have hg := h.window.2.2.self_of_nhds.2
  apply points hg
  intro v hv
  have hv' : (Cone.minkowski 4).time (jacmat s.H x *ᵥ v) := by
    obtain ⟨_,_,eq⟩ := h.valid.center_cone
    rwa [← Cone.pull_time, eq, Cone.scale_time]
  have tk := t.matrix_mulVec (tendsto_const_nhds (x := v))
  let k i := (r i • ((s.b i).A * jacmat s.H x)) *ᵥ v
  have tm : ∀ᶠ i in u, bil (here c z w x i) (k i) (k i) < 0 ∧ 0 < k i 0 := by
    filter_upwards [hr,h.window.1,h.valid.frame] with i ri wi hi
    have ht : (c.lor.cone (s.b i).p).time ((s.b i).A *ᵥ jacmat s.H x *ᵥ v) := by
      rwa [← Cone.pull_time,hi.2.1.cone,Cone.scale_time]
    unfold here k
    rw [← hi.1, smul_mulVec, ← mulVec_mulVec, smul_bil, bil_smul_smul, Pi.smul_apply]
    exact ⟨mul_neg_of_pos_of_neg (inv_pos_of_pos (pow_pos wi _))
      (mul_neg_of_pos_of_neg (pow_pos ri _) ht.1), mul_pos ri ht.2⟩
  exact hg.causal_iff.mpr
    ⟨le_of_tendsto (h.metric.bil tk tk) (tm.mono fun _ e => e.1.le),
     ge_of_tendsto (tendsto_pi_nhds.mp tk 0) (tm.mono fun _ e => e.2.le)⟩

lemma points_jac : Points (jacmat F x) :=
  h.points_scaled (r := fun _ => 1) (Eventually.of_forall fun _ => one_pos)
    (h.jac.congr fun _ => (one_smul ℝ _).symm)

lemma normalized : ∃ B : Matrix4,
    Tendsto (fun i => ‖(s.b i).A‖⁻¹ • (s.b i).A) u (𝓝 B) ∧
    0 < ((B * jacmat s.H x) *ᵥ vertical) 0 := by
  have hn := h.valid.frame.mono fun i e => norm_pos_iff.mpr e.2.1.nz
  have one : ∀ᶠ i in u, ‖(s.b i).A‖⁻¹ • (s.b i).A ∈ Metric.sphere 0 1 := by
    filter_upwards [hn] with i hi
    rw [Metric.mem_sphere, dist_zero_right,norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos_of_pos hi), inv_mul_cancel₀ hi.ne']
  obtain ⟨B,hb,t⟩ := compact_lim (isCompact_sphere ..) one
  refine ⟨B,t,h.points_scaled (hn.mono fun i hi => inv_pos_of_pos hi)
    ((t.matrix_mul tendsto_const_nhds).congr fun i => smul_mul_assoc ..) ?_⟩
  intro e
  have z : B = 0 := by
    simpa only [mul_assoc, mat_mul_inv h.valid.loc.2, mul_one, zero_mul]
      using congrArg (· * (jacmat s.H x)⁻¹) e
  rw [z,Metric.mem_sphere,dist_self] at hb
  exact zero_ne_one hb

private lemma frame_limit :
    Tendsto (fun i => (s.b i).A) u (𝓝 (jacmat F x * (jacmat s.H x)⁻¹)) :=
  (h.jac.matrix_mul tendsto_const_nhds).congr fun i => by
    rw [mul_assoc, mat_mul_inv h.valid.loc.2, mul_one]

lemma unit (tl : Tendsto w.L u (𝓝 0)) : Tendsto s.unit u (𝓝 0) := by
  have tv := (h.frame_limit.matrix_det.abs.mul ((vol_continuous.tendsto _).comp h.metric)).mul
    (tl.pow 4)
  rw [zero_pow (by decide), mul_zero] at tv
  refine tv.congr' ?_
  filter_upwards [h.valid.frame,h.window.1] with i hi hl
  simp only [Function.comp_apply]
  rw [← vol_pull,here,← hi.1,smul_pull,hi.2.1.pull,vol_smul,vol_smul,vol_eta,
    inv_pow,mul_one,mul_comm _ ((w.L i)^4),
    show (w.L i)^4 = _ from pow_mul _ 2 2, ← mul_assoc,mul_inv_cancel₀ (pow_ne_zero _
      (pow_ne_zero _ hl.ne')), one_mul]
  exact (pow_mul _ 2 2).symm

lemma small (e : jacmat F x = 0) : Tendsto (fun i => (s.b i).A) u (𝓝 0) :=
  by simpa only [e,zero_mul] using h.frame_limit

/-! If a frame has zero limiting height, F is locally constant.
This is immediate from the first-order expansion; we record the finer
expansion for use again in the dyadic argument. -/

lemma fine (e : jacmat F x = 0) {B : Matrix4}
    (t : Tendsto (fun i => ‖(s.b i).A‖⁻¹ • (s.b i).A) u (𝓝 B))
    {y v : X} (tr : Tendsto (fun i => s.coords d z i y) u (𝓝 v))
    (emit : ∀ᶠ i in u, (s.b i).emit d (s.coords d z i y) = (z i).f y) :
    Tendsto (fun i => ‖(s.b i).A‖⁻¹ • ((z i).f y - (z i).f x)) u (𝓝 (B *ᵥ v)) := by
  have tf := ((h.valid.small (h.small e)).first v).comp (tendsto_id.prodMk tr)
  have ts := tf.add (t.matrix_mulVec tr)
  rw [zero_add] at ts
  refine ts.congr' ?_
  filter_upwards [h.valid.frame,emit] with i hi he
  dsimp only [Function.comp_apply,id_eq]
  rw [he,hi.1,smul_mulVec, smul_sub,sub_add_cancel]

lemma locally_constant (e : jacmat F x = 0) : ∀ᶠ y in 𝓝 x, F y = F x := by
  obtain ⟨B,t,-⟩ := h.normalized
  filter_upwards [h.lands,h.valid.read,near_prod h.valid.emit] with y hy hr he
  have tr : Tendsto (fun i => s.coords d z i y) u (𝓝 (s.H y)) :=
    at_point hr
  have tf := h.fine e t tr (he.curry.mono fun _ hi => hi.self_of_nhds.1)
  have tv := (h.small e).norm.smul tf
  rw [norm_zero,zero_smul] at tv
  refine sub_eq_zero.mp (tendsto_nhds_unique_of_eventuallyEq
    (hy.point.sub h.lands.self_of_nhds.point) tv ?_)
  filter_upwards [h.valid.frame] with i hi
  rw [sub_sub_sub_cancel_right,smul_inv_smul₀ (norm_ne_zero_iff.mpr hi.2.1.nz)]

end Scene

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex
