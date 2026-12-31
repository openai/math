module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer.Stages
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManWeyl
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorLorentz

/-!
# The boost coordinate charts

We go between three spaces:

* macro, the canvas coordinates of the actual compact spacetime;
* tag space, describing a region of interest using depth, angle (which
  reference ray), and U (vertical displacement from the reference sheet,
  measured in core units);
* PEC, the boost coordinates in which we do the PDE.

Here we develop the real charts and first differential formulas. We also
prove validity of solutions under boost (`Sound`, `Exact`) and Weyl scaling,
including the particularly simple law for all-lower divided Weyl across
the change of boost. None of this needs estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

sb_fix_matrix

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open _root_.Set _root_.Filter
open Ultra
open scoped Topology _root_.ContDiff Real _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

section

/-! ## Diffeomorphisms of germs -/

structure Arrow (f g : V 4 → V 4) (x y : V 4) : Prop where
  forward : f x = y
  backward : g y = x
  left : ∀ᶠ z in 𝓝 x, g (f z) = z
  right : ∀ᶠ z in 𝓝 y, f (g z) = z
  smooth : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ f z
  smooth' : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ ∞ g z

namespace Arrow

variable {f g : V 4 → V 4} {x y : V 4} (a : Arrow f g x y)
include a

lemma symm : Arrow g f y x :=
  ⟨a.backward, a.forward, a.right, a.left, a.smooth', a.smooth⟩

lemma cd : ContDiffAt ℝ ∞ f x := a.smooth.self_of_nhds

lemma diff : DifferentiableAt ℝ f x := a.cd.differentiableAt (by decide)

lemma tends : Tendsto f (𝓝 x) (𝓝 y) := a.forward ▸ a.cd.continuousAt

lemma map_nhds : map f (𝓝 x) = 𝓝 y := by
  apply le_antisymm a.tends
  calc 𝓝 y = map (f ∘ g) (𝓝 y) := by
        rw [map_congr (show f ∘ g =ᶠ[𝓝 y] id from a.right), map_id]
    _ ≤ _ := by rw [← map_map]; exact map_mono a.symm.tends

lemma event_iff {P : V 4 → Prop} :
    (∀ᶠ z in 𝓝 y, P z) ↔ ∀ᶠ z in 𝓝 x, P (f z) := by rw [← a.map_nhds]; rfl

lemma eventually : ∀ᶠ z in 𝓝 x, Arrow f g z (f z) := by
  filter_upwards [a.left.eventually_nhds, a.tends.eventually a.right.eventually_nhds,
    a.smooth.eventually_nhds, a.tends.eventually a.smooth'.eventually_nhds]
    with z hl hr hf hg using ⟨rfl, hl.self_of_nhds, hl, hr, hf, hg⟩

lemma trans {f' g' : V 4 → V 4} {z} (c : Arrow f' g' y z) :
    Arrow (f' ∘ f) (g ∘ g') x z where
  forward := by rw [Function.comp_apply, a.forward, c.forward]
  backward := by rw [Function.comp_apply, c.backward, a.backward]
  left := by
    filter_upwards [a.left, a.tends.eventually c.left]
      with t h k using (congrArg g k).trans h
  right := by
    filter_upwards [c.right, c.symm.tends.eventually a.right]
      with t h k using (congrArg f' k).trans h
  smooth := (a.smooth.and (a.tends.eventually c.smooth)).mono (fun _ h => h.2.comp _ h.1)
  smooth' := (c.smooth'.and (c.symm.tends.eventually a.smooth')).mono
    (fun _ h => h.2.comp _ h.1)

lemma jac : jacmat g y * jacmat f x = 1 := by
  rw [← a.forward, ← jacmat_comp _ a.diff,
    (show g ∘ f =ᶠ[𝓝 x] id from a.left).jacmat_eq, jacmat_id]
  rw [a.forward]
  exact a.symm.diff

lemma inv : (jacmat f x)⁻¹ = jacmat g y :=
  Matrix.inv_eq_left_inv a.jac

lemma det : (jacmat f x).det ≠ 0 :=
  right_ne_zero_of_mul (by rw [← Matrix.det_mul (jacmat g y), a.jac, Matrix.det_one]; exact one_ne_zero)

end Arrow

lemma Rig.Source.arrow {A : Rig} {α : ℝ} {t : V 4}
    (h : A.Source α t) : Arrow (A.cast α) (A.tag α) t (A.cast α t) where
  forward := rfl
  backward := h.tag_cast
  left := h.eventually.mono (fun _ h => h.tag_cast)
  right := h.target.eventually.mono (fun _ h => h.cast_tag)
  smooth := h.eventually.mono (fun _ h => A.cd_cast h.pos)
  smooth' := h.target.eventually.mono (fun _ h => A.cd_tag h.pos)

/-! ## Scale identities -/

structure Boost.Regular (b : Boost) : Prop where
  ang : 0 < b.α
  mu : 0 < b.μ
  C : b.rig.C ≠ 0
  kappa : b.κ = (b.α * b.μ) ^ 2

lemma Boost.Regular.kpos {b : Boost} (h : b.Regular) : 0 < b.κ :=
  h.kappa.symm ▸ pow_pos (mul_pos h.ang h.mu) _

section
variable [Request] [Design] [Moment] {L : Plan} {k : ℕ}

lemma eps_pos : 0 < eps := div_pos m_pos r0_pos
lemma zeta_pos : 0 < zeta := mul_pos m_pos r0_pos
lemma eps_mul : eps * r0 = m := div_mul_cancel₀ _ r0_pos.ne'
lemma eps_zeta : eps * zeta = m ^ 2 := by rw [zeta, mul_left_comm, eps_mul, sq]

lemma Plan.Ok.reg_inc (h : L.Ok k) : L.inc.Regular where
  ang := Real.sqrt_pos_of_pos eps_pos
  mu := r0_pos
  C := (zero_lt_one.trans h.C).ne'
  kappa := by
    change zeta = (√eps * r0) ^ 2
    rw [mul_pow, Real.sq_sqrt eps_pos.le, sq, ← mul_assoc, eps_mul, zeta]

lemma Plan.reg_ref (L : Plan) : L.ref.Regular where
  ang := m_pos
  mu := inv_pos.mpr m_pos
  C := one_ne_zero
  kappa := by
    change 1 = (m * m⁻¹) ^ 2
    rw [mul_inv_cancel₀ m_pos.ne', one_pow]

end

/-! ## Radius and depth -/

namespace Boost
open Real

variable {b : Boost} {s : ℝ} {k : ℕ∞ω}

lemma range_toRadius (b : Boost) (s : ℝ) : b.toRadius s ∈ Ioo 0 π := by
  refine ⟨sub_pos.mpr (arctan_lt_pi_div_two _), ?_⟩
  rw [toRadius, sub_lt_comm, show π / 2 - π = -(π / 2) from by ring]
  exact neg_pi_div_two_lt_arctan _

lemma Regular.depth_radius (h : b.Regular) (s : ℝ) :
    b.toDepth (b.toRadius s) = s := by
  rw [toDepth, toRadius, cos_pi_div_two_sub, sin_pi_div_two_sub,
    ← tan_eq_sin_div_cos, tan_arctan, mul_div_cancel₀ _ h.mu.ne']

lemma Regular.radius_depth (h : b.Regular) (hs : s ∈ Ioo 0 π) :
    b.toRadius (b.toDepth s) = s := by
  rw [toRadius, toDepth, mul_div_cancel_left₀ _ h.mu.ne']
  have : tan (π / 2 - s) = cos s / sin s := by
    rw [tan_eq_sin_div_cos, sin_pi_div_two_sub, cos_pi_div_two_sub]
  rw [← this, arctan_tan, sub_sub_cancel]
  · linarith only [hs.2]
  · exact sub_lt_self _ hs.1

lemma cd_toDepth (b : Boost) (hs : s ∈ Ioo 0 π) : ContDiffAt ℝ k b.toDepth s :=
  contDiffAt_const.mul (contDiff_cos.contDiffAt.div contDiff_sin.contDiffAt
    (sin_pos_of_mem_Ioo hs).ne')

lemma cd_toRadius (b : Boost) : ContDiff ℝ k b.toRadius :=
  contDiff_const.sub (contDiff_arctan.comp (contDiff_id.div_const _))

lemma deriv_toRadius (b : Boost) (s : ℝ) :
    HasDerivAt b.toRadius (-(sin (b.toRadius s) ^ 2 / b.μ)) s := by
  rw [toRadius, sin_pi_div_two_sub, cos_sq_arctan, ← mul_one_div ..]
  exact ((hasDerivAt_arctan _).comp s ((hasDerivAt_id _).div_const _)).const_sub _

lemma Regular.radius_anti (h : b.Regular) : StrictAnti b.toRadius :=
  fun _ _ hs => sub_lt_sub_left
    (arctan_strictMono (div_lt_div_of_pos_right hs h.mu)) _

lemma Regular.depth_anti (h : b.Regular) : StrictAntiOn b.toDepth (Ioo 0 π) := by
  intro s hs r hr hsr
  rwa [← h.radius_anti.lt_iff_gt, h.radius_depth hs, h.radius_depth hr]

lemma radius_zero (b : Boost) : b.toRadius 0 = π / 2 := by
  rw [toRadius, zero_div, arctan_zero, sub_zero]

lemma Regular.radius_le_half (h : b.Regular) : b.toRadius s ≤ π / 2 ↔ 0 ≤ s := by
  rw [← radius_zero b, h.radius_anti.le_iff_ge]

lemma Regular.depth_nonneg (h : b.Regular) (hs : s ∈ Ioo 0 π) :
    0 ≤ b.toDepth s ↔ s ≤ π / 2 := by
  rw [← h.radius_le_half, h.radius_depth hs]

variable (b : Boost) {t : V 4}

lemma range_x (t : V 4) : b.x t ∈ Ioo 0 π := range_toRadius ..

lemma pos_x (t : V 4) : 0 < b.x t := (b.range_x t).1

lemma cd_x (ht : 0 < radius t) : ContDiffAt ℝ k b.x t :=
  b.cd_toRadius.comp_contDiffAt t (cd_depth ht)

lemma cd_ray (ht : 0 < radius t) : ContDiffAt ℝ k b.ray t :=
  (b.cd_x ht).smul (cd_angle ht)

lemma rad_ray (ht : 0 < radius t) : rad (b.ray t) = b.x t := by
  rw [ray, rad_smul, rad_angle ht, abs_of_pos (b.pos_x t), mul_one]

lemma dir_ray (ht : 0 < radius t) : dir (b.ray t) = angle t := by
  rw [ray, dir_smul (b.pos_x t), dir_eq (rad_angle ht)]

lemma cd_stretch {p} (hp : 0 < radius p) : ContDiffAt ℝ k b.stretch p :=
  contDiffAt_const.mul (cd_radius hp).sin

end Boost

/-! ## Navigation -/

namespace Nav

/-- Spatial navigation is valid on a neighborhood, linking y (ray) to z (canvas). -/
structure Pair (n : Nav) (y z : V 3) : Prop where
  forward : sp (n.shoot y) = z
  backward : n.back z = y
  source : ∀ᶠ w in 𝓝 y, ContDiffAt ℝ ∞ n.shoot w ∧
    radius (n.shoot w) = rad w ∧ n.back (sp (n.shoot w)) = w
  target : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ n.back w ∧
    rad (n.back w) = rad w ∧ sp (n.shoot (n.back w)) = w

variable {n : Nav} {y z : V 3}

namespace Pair
variable (h : n.Pair y z)
include h

lemma cd : ContDiffAt ℝ ∞ n.shoot y := h.source.self_of_nhds.1

lemma cd_back : ContDiffAt ℝ ∞ n.back z := h.target.self_of_nhds.1

lemma radius_eq : radius (n.shoot y) = rad y := h.source.self_of_nhds.2.1

lemma rad_eq : rad z = rad y := h.forward ▸ h.radius_eq

lemma tends : Tendsto (sp ∘ n.shoot) (𝓝 y) (𝓝 z) :=
  h.forward ▸ h.cd.sp.continuousAt

lemma tends_back : Tendsto n.back (𝓝 z) (𝓝 y) :=
  h.backward ▸ h.cd_back.continuousAt

lemma eventually : ∀ᶠ w in 𝓝 y, n.Pair w (sp (n.shoot w)) := by
  filter_upwards [h.source.eventually_nhds, h.tends.eventually h.target.eventually_nhds]
    with w hs ht using ⟨rfl, hs.self_of_nhds.2.2, hs, ht⟩

lemma eventually_back : ∀ᶠ w in 𝓝 z, n.Pair (n.back w) w := by
  filter_upwards [h.target.eventually_nhds, h.tends_back.eventually h.source.eventually_nhds]
    with w ht hs using ⟨ht.self_of_nhds.2.2, rfl, hs, ht⟩

end Pair

variable [Request] [Design] [Moment]

lemma Sound.pair (h : n.Sound) (hy : y ∈ box) : n.Pair y (sp (n.shoot y)) := by
  have h1 := h.source _ hy
  refine ⟨rfl, h1.self_of_nhds.2.2, h1, h.target _ ?_⟩
  change radius (n.shoot y) ∈ Icc _ _
  rw [h1.self_of_nhds.2.1]
  exact hy

lemma Sound.pair_back (h : n.Sound) (hz : z ∈ box) : n.Pair (n.back z) z := by
  have h1 := h.target _ hz
  refine ⟨h1.self_of_nhds.2.2, rfl, h.source _ ?_, h1⟩
  change rad (n.back z) ∈ Icc _ _
  rw [h1.self_of_nhds.2.1]
  exact hz

lemma Pair.cd_U {p : V 4} (h : n.Pair y (sp p)) : ContDiffAt ℝ ∞ n.U p := by
  have h1 := h.cd
  rw [← h.backward] at h1
  exact (cd_zero.contDiffAt.sub (cd_zero.comp_contDiffAt p
    (h1.comp p (h.cd_back.comp p contDiff_sp.contDiffAt)))).div_const _

end Nav

/-! ## Tag to canvas -/

variable [Request] [Design] [Moment]

namespace Boost

/-- Valid match between tag t and macro point p. -/
structure Link (b : Boost) (n : Nav) (t p : V 4) : Prop where
  regular : b.Regular
  pos : 0 < radius t
  point_eq : b.point n t = p
  pair : n.Pair (b.ray t) (sp p)

variable {b : Boost} {n : Nav} {t p : V 4}

lemma point_zero (b : Boost) (n : Nav) (t : V 4) :
    b.point n t 0 = n.shoot (b.ray t) 0 + m * t 0 := rfl

lemma sp_point (b : Boost) (n : Nav) (t : V 4) :
    sp (b.point n t) = sp (n.shoot (b.ray t)) := by
  rw [point, sp_add, sp_tx, add_zero]

lemma Regular.link (hb : b.Regular) (hn : n.Sound) (ht : 0 < radius t)
    (hx : b.x t ∈ Icc (1.96 * r0) (π / 2)) :
    b.Link n t (b.point n t) where
  regular := hb
  pos := ht
  point_eq := rfl
  pair := by rw [sp_point]; rw [← b.rad_ray ht] at hx; exact hn.pair hx

lemma Regular.link_of_pair (hb : b.Regular)
    {y : V 3} (hy : n.Pair y (sp p)) (hp : radius p ∈ Ioo 0 π)
    (hd : 0 < 1 + b.toDepth (radius p)) :
    b.Link n (b.locate n p) p := by
  have hrad : rad y = radius p := hy.rad_eq.symm
  have hθ : rad (dir y) = 1 := rad_dir (rad_pos_iff.mp (hrad.symm ▸ hp.1))
  rw [locate, hy.backward]
  let t := label (n.U p) (b.toDepth (radius p)) (dir y)
  change b.Link n t p
  have hx : b.x t = radius p := (congrArg b.toRadius (depth_label hd hθ)).trans
    (hb.radius_depth hp)
  have he : b.ray t = y := by
    rw [ray, hx, angle_label hd hθ, ← hrad, rad_smul_dir]
  refine ⟨hb, by rw [radius_label hd hθ]; exact hd, ?_, he.symm ▸ hy⟩
  have h1 : sp (b.point n t) = sp p := by rw [sp_point, he, hy.forward]
  have h0 : b.point n t 0 = p 0 := by
    unfold t
    rw [point_zero, he, label_zero, Nav.U, hy.backward, mul_div_cancel₀ _ m_pos.ne', add_sub_cancel]
  exact (tx_sp (b.point n t)).symm.trans (by rw [h0, h1, tx_sp])

lemma box_range (hp : sp p ∈ box) : radius p ∈ Ioo 0 π :=
  ⟨(mul_pos (by norm_num) r0_pos).trans_le hp.1, hp.2.trans_lt (half_lt_self Real.pi_pos)⟩

lemma Regular.link_back (hb : b.Regular) (hn : n.Sound) (hp : sp p ∈ box) :
    b.Link n (b.locate n p) p :=
  hb.link_of_pair (hn.pair_back hp) (box_range hp) (add_pos_of_pos_of_nonneg
    zero_lt_one ((hb.depth_nonneg (box_range hp)).mpr hp.2))

namespace Link
variable (h : b.Link n t p)
include h

lemma time : p 0 = n.shoot (b.ray t) 0 + m * t 0 := h.point_eq ▸ point_zero ..

lemma radius_eq : radius p = b.x t := h.pair.rad_eq.trans (b.rad_ray h.pos)

lemma range : radius p ∈ Ioo 0 π := h.radius_eq.symm ▸ b.range_x t

lemma depth_eq : b.toDepth (radius p) = depth t := by
  rw [h.radius_eq]; exact h.regular.depth_radius _

lemma U_eq : n.U p = t 0 := by
  rw [Nav.U, h.pair.backward, h.time, add_sub_cancel_left, mul_div_cancel_left₀ _ m_pos.ne']

lemma dir_eq : dir (n.back (sp p)) = angle t := by rw [h.pair.backward, b.dir_ray h.pos]

lemma locate_eq : b.locate n p = t := by
  rw [locate, h.U_eq, h.depth_eq, h.dir_eq, label_depth]

lemma sin_pos : 0 < Real.sin (radius p) := Real.sin_pos_of_mem_Ioo h.range

lemma stretch_pos : 0 < b.stretch p := mul_pos h.regular.ang h.sin_pos

lemma depth_nonneg : 0 ≤ depth t ↔ radius p ≤ π / 2 := by
  rw [← h.depth_eq, h.regular.depth_nonneg h.range]

lemma factor : Canvas.factor 1 p = depth t * Real.sin (radius p) / b.μ := by
  rw [← h.depth_eq, toDepth, mul_assoc, div_mul_cancel₀ _ h.sin_pos.ne',
    mul_div_cancel_left₀ _ h.regular.mu.ne', Canvas.factor, one_mul]
  rfl

lemma cd_point : ContDiffAt ℝ ∞ (b.point n) t :=
  (h.pair.cd.comp _ (b.cd_ray h.pos)).add
    ((contDiffAt_const.mul cd_zero.contDiffAt).tx contDiffAt_const)

lemma cd_locate : ContDiffAt ℝ ∞ (b.locate n) p := by
  have hr : rad (n.back (sp p)) = radius p := by rw [h.pair.backward]; exact h.pair.rad_eq.symm
  have hθ : ContDiffAt ℝ ∞ dir (n.back (sp p)) :=
    contDiffAt_dir (rad_pos_iff.mp (hr.symm ▸ h.range.1))
  exact h.pair.cd_U.tx ((contDiffAt_const.add ((b.cd_toDepth h.range).comp p
    (cd_radius h.range.1))).smul (hθ.comp (f := n.back ∘ sp) p (h.pair.cd_back.comp p contDiff_sp.contDiffAt)))

lemma eventually : ∀ᶠ s in 𝓝 t, b.Link n s (b.point n s) := by
  filter_upwards [near_radius h.pos,
    (b.cd_ray (k := 0) h.pos).continuousAt.eventually h.pair.eventually]
    with s hs hy using ⟨h.regular, hs, rfl, by rw [sp_point]; exact hy⟩

lemma eventually_back : ∀ᶠ y in 𝓝 p, b.Link n (b.locate n y) y := by
  have hd : 0 < 1 + b.toDepth (radius p) := by rw [h.depth_eq, one_add_depth]; exact h.pos
  have hc : ContinuousAt (fun y => 1 + b.toDepth (radius y)) p :=
    continuousAt_const.add ((b.cd_toDepth (k := 0) h.range).continuousAt.comp
      continuous_radius.continuousAt)
  filter_upwards [continuous_sp.continuousAt.eventually h.pair.eventually_back,
    continuous_radius.continuousAt (isOpen_Ioo.mem_nhds h.range), hc.eventually (lt_mem_nhds hd)]
    with y hy hr hd' using h.regular.link_of_pair hy hr hd'

lemma arrow : Arrow (b.point n) (b.locate n) t p where
  forward := h.point_eq
  backward := h.locate_eq
  left := h.eventually.mono (fun _ h => h.locate_eq)
  right := h.eventually_back.mono (fun _ h => h.point_eq)
  smooth := h.eventually.mono (fun _ h => h.cd_point)
  smooth' := h.eventually_back.mono (fun _ h => h.cd_locate)

end Link

/-! ## PEC to canvas -/

/-- The boost applies: valid match, and the PEC coordinates exist. -/
structure Bridge (b : Boost) (n : Nav) (t p : V 4) : Prop extends b.Link n t p where
  source : b.rig.Source b.α t

namespace Bridge
variable (h : b.Bridge n t p)
include h

lemma tag_eq : b.tag (b.cast t) = t := h.source.tag_cast

lemma omega : b.Ω (b.cast t) = depth t := h.source.D_cast

lemma cd_omega {k : ℕ∞ω} : ContDiffAt ℝ k b.Ω (b.cast t) :=
  b.rig.cd_D h.source.target.pos

lemma atlas : Arrow (b.world n) (b.chart n) (b.cast t) p :=
  h.source.arrow.symm.trans h.toLink.arrow

lemma world_eq : b.world n (b.cast t) = p := h.atlas.forward

lemma chart_eq : b.chart n p = b.cast t := h.atlas.backward

lemma tag_arrow : Arrow b.cast b.tag t (b.cast t) := h.source.arrow

lemma near_tag : ∀ᶠ s in 𝓝 t, b.Bridge n s (b.point n s) := by
  filter_upwards [h.toLink.eventually, h.source.eventually]
    with s hl hs using ⟨hl, hs⟩

lemma near_point : ∀ᶠ y in 𝓝 p, b.Bridge n (b.locate n y) y := by
  filter_upwards [h.toLink.eventually_back,
    h.toLink.arrow.symm.tends.eventually h.source.eventually] with y hl hs using ⟨hl, hs⟩

/-- To show a germ statement in PEC, it's enough on the image from tag space. -/
lemma near_cast {P : V 4 → Prop}
    (hp : ∀ᶠ s in 𝓝 t, b.Bridge n s (b.point n s) → P (b.cast s)) :
    ∀ᶠ q in 𝓝 (b.cast t), P q :=
  h.tag_arrow.event_iff.mpr (h.near_tag.mp hp)

lemma scale : Canvas.factor 1 p = b.Ω (b.cast t) * (b.stretch p / (b.α * b.μ)) := by
  rw [h.toLink.factor, h.omega, stretch,
    mul_div_mul_left _ _ h.regular.ang.ne', mul_div_assoc]

lemma factor_pos : 0 < Canvas.factor 1 p ↔ 0 < b.Ω (b.cast t) := by
  rw [h.scale, mul_pos_iff_of_pos_right
    (div_pos h.stretch_pos (mul_pos h.regular.ang h.regular.mu))]

lemma factor_nonneg : 0 ≤ Canvas.factor 1 p ↔ 0 ≤ b.Ω (b.cast t) := by
  rw [h.scale, mul_nonneg_iff_of_pos_right
    (div_pos h.stretch_pos (mul_pos h.regular.ang h.regular.mu))]

lemma factor_zero : Canvas.factor 1 p = 0 ↔ b.Ω (b.cast t) = 0 := by
  rw [h.scale, mul_eq_zero, or_iff_left
    (div_pos h.stretch_pos (mul_pos h.regular.ang h.regular.mu)).ne']

end Bridge

/-! ## Differential of world -/

section
omit [Request] [Design] [Moment]

/-- Normalized PEC radius. -/
def N (b : Boost) (t : V 4) := 1 + b.α * b.rig.L t

lemma cd_N (b : Boost) {k : ℕ∞ω} (ht : 0 < radius t) : ContDiffAt ℝ k b.N t :=
  contDiffAt_const.add (contDiffAt_const.mul (b.rig.cd_L ht))

lemma Regular.norm_R (hb : b.Regular) (t : V 4) :
    b.α * b.rig.R b.α t = b.N t := Rig.norm_R hb.ang.ne'

lemma Regular.inv_R (hb : b.Regular) (t : V 4) :
    (b.rig.R b.α t)⁻¹ = b.α / b.N t := by
  rw [← hb.norm_R, div_mul_eq_div_div, div_self hb.ang.ne', one_div]

/-- Positive speed of the change to depth variables. -/
def speed (b : Boost) (t : V 4) : ℝ := Real.sin (b.x t) ^ 2 / b.μ

lemma Regular.speed_pos (hb : b.Regular) (t : V 4) : 0 < b.speed t :=
  div_pos (pow_pos (Real.sin_pos_of_mem_Ioo (b.range_x _)) _) hb.mu

end

namespace Bridge
open ContinuousLinearMap
variable (h : b.Bridge n t p)
include h

lemma pos_N : 0 < b.N t :=
  h.regular.norm_R _ ▸ mul_pos h.regular.ang h.source.R

lemma fderiv_omega (v : V 4) :
    fderiv ℝ b.Ω (b.cast t) v = b.rig.dD (angle t) ⬝ᵥ v := by
  unfold cast Ω
  rw [b.rig.fderiv_D h.source.target.pos, h.source.angle_cast]

lemma fderiv_ray (v : V 4) :
    fderiv ℝ (b.ray ∘ b.tag) (b.cast t) v =
      (-b.speed t * (b.rig.dD (angle t) ⬝ᵥ v)) • angle t +
        (b.x t * (b.α / b.N t)) • screen (angle t) v := by
  have eq : b.ray ∘ b.tag =ᶠ[𝓝 (b.cast t)] (b.toRadius ∘ b.Ω) • angle := by
    filter_upwards [h.source.target.eventually] with q hq
    change b.toRadius (depth (b.rig.tag _ q)) • angle (b.rig.tag _ q) = _
    rw [hq.depth_tag, hq.angle_tag]
    rfl
  have hd := ((b.deriv_toRadius _).comp_hasFDerivAt _
    (h.cd_omega.differentiableAt one_ne_zero).hasFDerivAt).smul
    ((cd_angle h.source.target.pos).differentiableAt one_ne_zero).hasFDerivAt
  rw [eq.fderiv_eq, hd.fderiv, add_apply, smul_apply, smulRight_apply,
    smul_apply, smul_eq_mul, fderiv_angle h.source.target.pos, h.fderiv_omega,
    Function.comp_apply, h.omega]
  unfold cast
  rw [h.source.radius_cast, h.source.angle_cast, h.regular.inv_R, smul_smul, add_comm]
  rfl

/-- Differential of world. -/
lemma jac_world (v : V 4) :
    jacmat (b.world n) (b.cast t) *ᵥ v =
      jacmat n.shoot (b.ray t) *ᵥ
        ((-b.speed t * (b.rig.dD (angle t) ⬝ᵥ v)) • angle t +
         (b.x t * (b.α / b.N t)) • screen (angle t) v) +
      tx (m * (b.rig.dU (angle t) ⬝ᵥ v)) 0 := by
  rw [jacmat_mulVec, jacmat_mulVec]
  have hr : DifferentiableAt ℝ (b.ray ∘ b.tag) (b.cast t) :=
    DifferentiableAt.comp _ (by rw [h.tag_eq]; exact (b.cd_ray h.pos).differentiableAt one_ne_zero)
      h.tag_arrow.symm.diff
  have hs : DifferentiableAt ℝ n.shoot ((b.ray ∘ b.tag) (b.cast t)) := by
    rw [Function.comp_apply, h.tag_eq]; exact h.pair.cd.differentiableAt (by decide)
  have hu : ContDiffAt ℝ 1 (b.rig.U b.α) (b.cast t) := b.rig.cd_U h.source.target.pos
  have ht : DifferentiableAt ℝ (fun q => tx (m * b.rig.U b.α q) (0 : V 3)) (b.cast t) :=
    ((contDiffAt_const.mul hu).tx contDiffAt_const).differentiableAt one_ne_zero
  change fderiv ℝ (fun q => (n.shoot ∘ (b.ray ∘ b.tag)) q + tx (m * b.rig.U b.α q) 0)
    (b.cast t) v = _

  rw [fderiv_fun_add (hs.comp _ hr) ht, fderiv_comp _ hs hr,
    add_apply, comp_apply, Function.comp_apply, h.tag_eq, h.fderiv_ray,
    fderiv_tx ((hu.differentiableAt one_ne_zero).const_mul m) (differentiableAt_const _),
    fderiv_const_mul (hu.differentiableAt one_ne_zero), smul_apply, smul_eq_mul,
    fderiv_fun_const]
  unfold cast
  rw [b.rig.fderiv_U h.source.target.pos, h.source.angle_cast]
  rfl

lemma jac_vU :
    jacmat (b.world n) (b.cast t) *ᵥ b.rig.vU (angle t) = tx m 0 := by
  have hθ := rad_angle h.pos
  rw [h.jac_world, Rig.dD_vU hθ, Rig.dU_vU h.regular.C hθ, Rig.screen_vU hθ,
    mul_zero, zero_smul, smul_zero, add_zero, mul_one, Matrix.mulVec_zero, zero_add]

lemma jac_vD :
    jacmat (b.world n) (b.cast t) *ᵥ b.rig.vD (angle t) =
      -b.speed t • (jacmat n.shoot (b.ray t) *ᵥ angle t) := by
  have hθ := rad_angle h.pos
  rw [h.jac_world, Rig.dD_vD h.regular.C hθ, Rig.dU_vD hθ, Rig.screen_vD hθ,
    mul_one, smul_zero, add_zero, Matrix.mulVec_smul, mul_zero, tx_zero_zero, add_zero]

lemma jac_screen {z : V 3} (hz : angle t ⬝ᵥ z = 0) :
    jacmat (b.world n) (b.cast t) *ᵥ tx 0 z =
      (b.x t * (b.α / b.N t)) • (jacmat n.shoot (b.ray t) *ᵥ z) := by
  rw [h.jac_world, Rig.dD_dot, Rig.dU_dot, screen, tx_zero, sp_tx, hz]
  simp only [sub_zero, mul_zero, zero_smul, zero_add, Matrix.mulVec_smul, tx_zero_zero, add_zero]

end Bridge
end Boost

/-! ## Zoom -/

/-- Rescale depth by λ. -/
def rescale (r : ℝ) (t : V 4) := label (t 0) (r * depth t) (angle t)

section
omit [Request] [Design] [Moment]

variable {t : V 4} {r : ℝ}

lemma cd_rescale {k : ℕ∞ω} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : E} {f : E → ℝ} {g : E → V 4} (hf : ContDiffAt ℝ k f p)
    (hg : ContDiffAt ℝ k g p) (hp : 0 < radius (g p)) :
    ContDiffAt ℝ k (fun y => rescale (f y) (g y)) p :=
  (cd_zero.comp_contDiffAt _ hg).tx
    ((contDiffAt_const.add (hf.mul ((cd_depth hp).comp _ hg))).smul ((cd_angle hp).comp _ hg))

structure Rescalable (r : ℝ) (t : V 4) : Prop where
  ne : r ≠ 0
  pos : 0 < radius t
  pos' : 0 < 1 + r * depth t

namespace Rescalable
variable (h : Rescalable r t)
include h

lemma depth_eq : depth (rescale r t) = r * depth t :=
  depth_label h.pos' (rad_angle h.pos)

lemma angle_eq : angle (rescale r t) = angle t :=
  angle_label h.pos' (rad_angle h.pos)

lemma symm : Rescalable r⁻¹ (rescale r t) where
  ne := inv_ne_zero h.ne
  pos := by rw [← one_add_depth, h.depth_eq]; exact h.pos'
  pos' := by rw [h.depth_eq, inv_mul_cancel_left₀ h.ne, one_add_depth]; exact h.pos

lemma cancel : rescale r⁻¹ (rescale r t) = t := by
  rw [rescale, h.depth_eq, h.angle_eq, inv_mul_cancel_left₀ h.ne]
  exact label_depth t

lemma eventually : ∀ᶠ s in 𝓝 t, Rescalable r s := by
  filter_upwards [near_radius h.pos, (continuous_const.add
    (continuous_const.mul continuous_depth)).continuousAt.eventually (lt_mem_nhds h.pos')]
    with s hp hd using ⟨h.ne, hp, hd⟩

lemma arrow : Arrow (rescale r) (rescale r⁻¹) t (rescale r t) where
  forward := rfl
  backward := h.cancel
  left := h.eventually.mono (fun _ h => h.cancel)
  right := h.symm.eventually.mono (fun _ h => by simpa only [inv_inv] using h.cancel)
  smooth := h.eventually.mono (fun _ h => cd_rescale contDiffAt_const contDiffAt_id h.pos)
  smooth' := h.symm.eventually.mono (fun _ h => cd_rescale contDiffAt_const contDiffAt_id h.pos)

end Rescalable
end

@[simp] lemma zoom_zero (t : V 4) : zoom t 0 = t 0 := rfl

/-- Zoom applies. -/
def Focus (t : V 4) : Prop := Rescalable zeta t

namespace Focus
variable {t : V 4}

lemma of_nonneg (ht : 0 ≤ depth t) : Focus t where
  ne := zeta_pos.ne'
  pos := by rw [← one_add_depth]; exact add_pos_of_pos_of_nonneg zero_lt_one ht
  pos' := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg zeta_pos.le ht)

variable (h : Focus t)
include h

lemma depth_zoom : depth (zoom t) = zeta * depth t := Rescalable.depth_eq h

lemma angle_zoom : angle (zoom t) = angle t := Rescalable.angle_eq h

lemma pos_zoom : 0 < radius (zoom t) := (Rescalable.symm h).pos

lemma arrow : Arrow zoom (rescale zeta⁻¹) t (zoom t) := Rescalable.arrow h

lemma eventually : ∀ᶠ s in 𝓝 t, Focus s := Rescalable.eventually h

lemma x_zoom (L : Plan) : L.inc.x (zoom t) = L.ref.x t := by
  have : zeta * depth t / r0 = depth t / m⁻¹ := by
    rw [mul_comm, mul_div_assoc, zeta, mul_div_cancel_right₀ _ r0_pos.ne', div_inv_eq_mul]
  unfold Boost.x Boost.toRadius
  rw [h.depth_zoom, show L.inc.μ = r0 from rfl, this]
  rfl

lemma ray_zoom (L : Plan) : L.inc.ray (zoom t) = L.ref.ray t := by
  unfold Boost.ray
  rw [h.x_zoom, h.angle_zoom]

lemma point_zoom (L : Plan) (n : Nav) : L.inc.point n (zoom t) = L.ref.point n t := by
  unfold Boost.point
  rw [h.ray_zoom, zoom_zero]

end Focus

lemma Plan.depth_zoom (L : Plan) (x : ℝ) : L.inc.toDepth x = zeta * L.ref.toDepth x := by
  have he : zeta * m⁻¹ = r0 := by
    rw [zeta, mul_comm, inv_mul_cancel_left₀ m_pos.ne']
  unfold Boost.toDepth
  rw [← mul_assoc, show L.ref.μ = m⁻¹ from rfl, he]
  rfl

/-! ## Switching between boosts -/

lemma eps_sqrt_mul : √eps * √zeta = m := by
  rw [← Real.sqrt_mul eps_pos.le, eps_zeta, Real.sqrt_sq m_pos.le]

lemma sqrt_zeta_pos : 0 < √zeta := Real.sqrt_pos_of_pos zeta_pos

namespace Plan

lemma stretch_ref (L : Plan) (p : V 4) : L.ref.stretch p = √zeta * L.inc.stretch p := by
  unfold Boost.stretch
  rw [← mul_assoc, mul_comm _ L.inc.α, show L.inc.α = √eps from rfl, eps_sqrt_mul]
  rfl

def unswitch (L : Plan) (q : V 4) := L.ref.cast (rescale zeta⁻¹ (L.inc.tag q))

structure Switch (L : Plan) (t : V 4) : Prop where
  focus : Focus t
  large : L.inc.rig.Source L.inc.α (zoom t)
  small : L.ref.rig.Source L.ref.α t

namespace Switch
variable {L : Plan} {t : V 4} (h : L.Switch t)
include h

lemma arrow : Arrow L.switch L.unswitch (L.ref.cast t) (L.inc.cast (zoom t)) :=
  h.small.arrow.symm.trans (h.focus.arrow.trans h.large.arrow)

lemma cast : L.switch (L.ref.cast t) = L.inc.cast (zoom t) := h.arrow.forward

lemma eventually : ∀ᶠ s in 𝓝 t, L.Switch s := by
  filter_upwards [h.focus.eventually,
    h.focus.arrow.tends.eventually h.large.eventually,
    h.small.eventually] with s hf hl hs using ⟨hf, hl, hs⟩

lemma near_cast {P : V 4 → Prop}
    (hp : ∀ᶠ s in 𝓝 t, L.Switch s → P (L.ref.cast s)) :
    ∀ᶠ q in 𝓝 (L.ref.cast t), P q :=
  h.small.arrow.event_iff.mpr (h.eventually.mp hp)

lemma near_world (n : Nav) :
    L.inc.world n ∘ L.switch =ᶠ[𝓝 (L.ref.cast t)] L.ref.world n := by
  apply h.near_cast
  refine Eventually.of_forall (fun s hs => ?_)
  rw [Function.comp_apply, hs.cast]
  unfold Boost.world Boost.tag Boost.cast
  rw [hs.large.tag_cast, hs.small.tag_cast, hs.focus.point_zoom]

lemma near_omega :
    L.inc.Ω ∘ L.switch =ᶠ[𝓝 (L.ref.cast t)] fun q => zeta * L.ref.Ω q := by
  apply h.near_cast
  refine Eventually.of_forall (fun s hs => ?_)
  rw [Function.comp_apply, hs.cast]
  unfold Boost.Ω Boost.cast
  dsimp only
  rw [hs.large.D_cast, hs.small.D_cast, hs.focus.depth_zoom]

lemma near_U :
    L.inc.rig.U L.inc.α ∘ L.switch =ᶠ[𝓝 (L.ref.cast t)] L.ref.rig.U L.ref.α := by
  apply h.near_cast
  refine Eventually.of_forall (fun s hs => ?_)
  rw [Function.comp_apply, hs.cast]
  unfold Boost.cast
  rw [hs.large.U_cast, hs.small.U_cast, zoom_zero]

lemma near_angle :
    angle ∘ L.switch =ᶠ[𝓝 (L.ref.cast t)] angle := by
  apply h.near_cast
  refine Eventually.of_forall (fun s hs => ?_)
  rw [Function.comp_apply, hs.cast]
  unfold Boost.cast
  rw [hs.large.angle_cast, hs.small.angle_cast, hs.focus.angle_zoom]

end Switch

/-- Ratio incident PEC radius / layer PEC radius, after removing √ζ. -/
def ratio (L : Plan) (t : V 4) := L.inc.N (zoom t) / L.ref.N t

lemma radius_ratio (L : Plan) (t : V 4) :
    L.inc.rig.R L.inc.α (zoom t) * (L.ref.rig.R L.ref.α t)⁻¹ =
      √zeta * L.ratio t := by
  have hi : L.inc.N (zoom t) = √eps * L.inc.rig.R L.inc.α (zoom t) :=
    (Rig.norm_R (α := L.inc.α) (Real.sqrt_pos_of_pos eps_pos).ne').symm
  rw [ratio, hi, ← mul_div_assoc, mul_left_comm,
    L.reg_ref.inv_R, ← mul_div_assoc, show L.ref.α = m from rfl]
  rw [← mul_assoc, eps_sqrt_mul, mul_comm _ m]

end Plan

omit [Request] [Design] [Moment] in
lemma Arrow.fderiv {f g : V 4 → V 4} {x y : V 4} (a : Arrow f g x y)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G : V 4 → E} (hd : DifferentiableAt ℝ F y) (he : F ∘ f =ᶠ[𝓝 x] G) (v : V 4) :
    fderiv ℝ F y (jacmat f x *ᵥ v) = fderiv ℝ G x v := by
  rw [← he.fderiv_eq, fderiv_comp _ (by rwa [a.forward]) a.diff, a.forward,
    ContinuousLinearMap.comp_apply, jacmat_mulVec]

namespace Plan.Switch
variable {L : Plan} {t : V 4} (h : L.Switch t)
include h

lemma jac_dU (v : V 4) :
    L.first.dU (angle t) ⬝ᵥ (jacmat L.switch (L.ref.cast t) *ᵥ v) =
      L.last.dU (angle t) ⬝ᵥ v := by
  have he := h.arrow.fderiv ((Rig.cd_U _ h.large.target.pos).differentiableAt one_ne_zero)
    h.near_U v
  unfold Boost.cast at he
  rw [Rig.fderiv_U _ h.large.target.pos, Rig.fderiv_U _ h.small.target.pos,
    h.large.angle_cast, h.small.angle_cast, h.focus.angle_zoom] at he
  exact he

lemma jac_dD (v : V 4) :
    L.first.dD (angle t) ⬝ᵥ (jacmat L.switch (L.ref.cast t) *ᵥ v) =
      zeta * (L.last.dD (angle t) ⬝ᵥ v) := by
  have he := h.arrow.fderiv ((Rig.cd_D _ h.large.target.pos).differentiableAt one_ne_zero)
    h.near_omega v
  unfold Boost.cast Boost.Ω at he
  rw [Rig.fderiv_D _ h.large.target.pos,
    fderiv_const_mul ((Rig.cd_D _ h.small.target.pos).differentiableAt one_ne_zero),
    smul_apply, Rig.fderiv_D _ h.small.target.pos,
    h.large.angle_cast, h.small.angle_cast, h.focus.angle_zoom] at he
  exact he

lemma jac_proj (v : V 4) :
    screen (angle t) (jacmat L.switch (L.ref.cast t) *ᵥ v) =
      (√zeta * L.ratio t) • screen (angle t) v := by
  have he := h.arrow.fderiv ((cd_angle h.large.target.pos).differentiableAt one_ne_zero)
    h.near_angle v
  unfold Boost.cast at he ⊢
  rw [fderiv_angle h.large.target.pos, fderiv_angle h.small.target.pos,
    h.large.angle_cast, h.small.angle_cast, h.focus.angle_zoom,
    h.large.radius_cast, h.small.radius_cast] at he
  rw [← L.radius_ratio, ← smul_smul, ← he, smul_inv_smul₀ h.large.R.ne']

/-- Differential of switching. -/
lemma jac (v : V 4) :
    jacmat L.switch (L.ref.cast t) *ᵥ v =
      (L.last.dU (angle t) ⬝ᵥ v) • L.first.vU (angle t) +
      (zeta * (L.last.dD (angle t) ⬝ᵥ v)) • L.first.vD (angle t) +
      (√zeta * L.ratio t) • tx 0 (screen (angle t) v) := by
  rw [← h.jac_dD, ← h.jac_dU, ← tx_smul, ← h.jac_proj, mul_zero]
  exact (Rig.split h.large.C _ _).symm

lemma jac_vU :
    jacmat L.switch (L.ref.cast t) *ᵥ L.last.vU (angle t) = L.first.vU (angle t) := by
  have hθ := rad_angle h.small.pos
  rw [h.jac, Rig.dU_vU (show L.last.C ≠ 0 from h.small.C) hθ, Rig.dD_vU hθ, Rig.screen_vU hθ,
    mul_zero, zero_smul, tx_zero_zero, smul_zero, add_zero, add_zero, one_smul]

lemma jac_vD :
    jacmat L.switch (L.ref.cast t) *ᵥ L.last.vD (angle t) =
      zeta • L.first.vD (angle t) := by
  have hθ := rad_angle h.small.pos
  rw [h.jac, Rig.dU_vD hθ, Rig.dD_vD (show L.last.C ≠ 0 from h.small.C) hθ, Rig.screen_vD hθ,
    mul_one, zero_smul, tx_zero_zero, smul_zero, add_zero, zero_add]

lemma jac_screen {z : V 3} (hz : angle t ⬝ᵥ z = 0) :
    jacmat L.switch (L.ref.cast t) *ᵥ tx 0 z = (√zeta * L.ratio t) • tx 0 z := by
  rw [h.jac, Rig.dU_dot, Rig.dD_dot, screen, tx_zero, sp_tx, hz]
  simp only [sub_zero, mul_zero, zero_smul, zero_add]

end Plan.Switch

section
omit [Request] [Design] [Moment]

lemma dual_of {J : Mat 4 4} {p q : V 4}
    (h : ∀ v, p ⬝ᵥ J *ᵥ v = q ⬝ᵥ v) : Jᵀ *ᵥ p = q := by
  funext i
  rw [← dotProduct_single_one (Jᵀ *ᵥ p), Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec,
    h, dotProduct_single_one]

lemma dot_screen {θ z : V 3} (hz : θ ⬝ᵥ z = 0) (v : V 4) :
    tx 0 z ⬝ᵥ v = z ⬝ᵥ screen θ v := by
  rw [Rig.tx_dot, zero_mul, zero_add, screen, dotProduct_sub, dotProduct_smul,
    dotProduct_comm z θ, hz, smul_zero, sub_zero]

end

namespace Plan.Switch
variable {L : Plan} {t : V 4} (h : L.Switch t)
include h

lemma dual_dU :
    (jacmat L.switch (L.ref.cast t))ᵀ *ᵥ L.first.dU (angle t) = L.last.dU (angle t) :=
  dual_of h.jac_dU

lemma dual_dD :
    (jacmat L.switch (L.ref.cast t))ᵀ *ᵥ L.first.dD (angle t) =
      zeta • L.last.dD (angle t) :=
  dual_of (fun v => by rw [h.jac_dD, smul_dotProduct, smul_eq_mul])

lemma dual_screen {z : V 3} (hz : angle t ⬝ᵥ z = 0) :
    (jacmat L.switch (L.ref.cast t))ᵀ *ᵥ tx 0 z = (√zeta * L.ratio t) • tx 0 z :=
  dual_of (fun v => by rw [smul_dotProduct, dot_screen hz, h.jac_proj,
    dotProduct_smul, dot_screen hz v])

end Plan.Switch

end

/-! ## Local exactness -/

variable {Ω : V 4 → ℝ} {κ : ℝ} {G H : Rep} {x y : V 4} {k : ℕ∞ω}

namespace Sound

lemma of_le (h : Sound Ω κ k G x) {i} (hi : i ≤ k) : Sound Ω κ i G x :=
  ⟨h.regular.mono (fun _ h => h.of_le hi), h.lorentz, h.ricci⟩

lemma eventually (h : Sound Ω κ k G x) : ∀ᶠ z in 𝓝 x, Sound Ω κ k G z := by
  filter_upwards [h.regular.eventually_nhds, h.lorentz.eventually_nhds,
    h.ricci.eventually_nhds] with z h₁ h₂ h₃ using ⟨h₁, h₂, h₃⟩

lemma cd (h : Sound Ω κ k G x) : ContDiffAt ℝ k G x := h.regular.self_of_nhds

lemma lor (h : Sound Ω κ k G x) : Lorentz (G x) := h.lorentz.self_of_nhds

lemma ric (h : Sound Ω κ k G x) (hp : 0 < Ω x) :
    Coord.ricci (physical Ω G) x = (-3 * κ) • physical Ω G x :=
  h.ricci.self_of_nhds hp

lemma metric (h : Sound Ω κ k G x) : Coord.IsMetricAt k G x :=
  ⟨h.cd, h.lorentz.mono (fun _ h => h.isSymm), h.lor.det_ne⟩

lemma physical_congr (e : H =ᶠ[𝓝 x] G) : physical Ω H =ᶠ[𝓝 x] physical Ω G := by
  filter_upwards [e] with z hz
  rw [physical, physical, hz]

lemma congr (h : Sound Ω κ k G x) (e : H =ᶠ[𝓝 x] G) : Sound Ω κ k H x where
  regular := by
    filter_upwards [h.regular, e.eventually_nhds] with z hg he
    exact hg.congr_of_eventuallyEq he
  lorentz := by filter_upwards [h.lorentz, e] with z hg he; rwa [he]
  ricci := by
    filter_upwards [h.ricci, e.eventually_nhds] with z hg he hp
    have he' : physical Ω H =ᶠ[𝓝 z] physical Ω G := physical_congr he
    rw [Coord.ricci_congr he', hg hp, he'.eq_of_nhds]

lemma scale_metric {s : V 4 → ℝ} (hg : Coord.IsMetricAt k G x)
    (hs : ContDiffAt ℝ k s x) (hp : s x ≠ 0) :
    Coord.IsMetricAt k (fun z => s z • G z) x where
  contDiffAt := hs.smul hg.contDiffAt
  eventually_isSymm := hg.eventually_isSymm.mono (fun _ hy => hy.smul _)
  det_ne := by
    rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ hp) hg.det_ne

lemma physical_metric (h : Sound Ω κ k G x)
    (hd : ContDiffAt ℝ k Ω x) (hp : 0 < Ω x) :
    Coord.IsMetricAt k (physical Ω G) x :=
  scale_metric h.metric ((hd.inv hp.ne').pow _)
    (pow_ne_zero _ (inv_ne_zero hp.ne'))

end Sound

/-! ## Pullback with change of scale -/

namespace Sound

variable {f g : V 4 → V 4}

lemma ricci_pull [CurvatureAPI] {c κ' : ℝ} (hc : c ≠ 0) (hk : κ' * c = κ)
    (a : Arrow f g x (f x))
    (hg : Coord.IsMetricAt 2 G (f x))
    (hr : Coord.ricci G (f x) = (-3 * κ) • G (f x))
    (e : H =ᶠ[𝓝 x] c • Coord.pullback f G) :
    Coord.ricci H x = (-3 * κ') • H x := by
  rw [Coord.ricci_congr e, Coord.ricci_smul hc,
    hg.ricci_pullback (a.cd.of_le (by decide)) a.det, e.eq_of_nhds,
    Pi.smul_apply, smul_smul, mul_assoc, hk]
  rw [Coord.pullback, hr, smul_pull]
  rfl

private lemma scale_sq {A B d s c : ℝ} (hd : 0 < d) (hA : A = B * d)
    (hc : s * d ^ 2 = c) : B⁻¹ ^ 2 * s = c * A⁻¹ ^ 2 := by
  rw [← hc, hA, mul_inv_rev, mul_pow, inv_pow d, mul_assoc,
    mul_inv_cancel_left₀ (pow_ne_zero _ hd.ne'), mul_comm]

/-- Transport local exactness under a germ diffeomorphism and change of scale. -/
lemma transport [CurvatureAPI] {c κ' : ℝ} {Ω' s : V 4 → ℝ}
    (h : Sound Ω κ k G y) (h2 : 2 ≤ k) (hk : k ≤ ∞)
    (a : Arrow f g x y)
    (hd : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ 2 Ω z)
    (hc : c ≠ 0) (hk' : κ' * c = κ)
    (hs : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ k s z ∧ 0 < s z)
    (he : ∀ᶠ z in 𝓝 x, ∃ d : ℝ, 0 < d ∧ Ω (f z) = Ω' z * d ∧ s z * d ^ 2 = c) :
    Sound Ω' κ' k (fun z => s z • Coord.pullback f G z) x where
  regular := by
    have hk1 : k + 1 ≤ ∞ := (add_le_add_left hk 1).trans (by decide)
    filter_upwards [hs, a.eventually, a.tends.eventually h.eventually]
      with z hs a hg
    exact hs.1.smul (hg.metric.pullback (a.cd.of_le hk1) a.det).contDiffAt
  lorentz := by
    filter_upwards [hs, a.eventually, a.tends.eventually h.lorentz] with z hs a hg
    exact (hg.pull a.det).smul hs.2
  ricci := by
    let H : Rep := fun z => s z • Coord.pullback f G z
    have ef : physical Ω' H =ᶠ[𝓝 x] c • Coord.pullback f (physical Ω G) := by
      filter_upwards [he] with z hz
      obtain ⟨d, hp, hf, hs⟩ := hz
      dsimp only [physical, H, Coord.pullback, Pi.smul_apply]
      rw [smul_pull, smul_smul, smul_smul, scale_sq hp hf hs]
    filter_upwards [a.eventually, a.tends.eventually h.eventually, a.tends.eventually hd,
      he, ef.eventually_nhds] with z a hg hd he ef hp
    have hpf : 0 < Ω (f z) := by
      obtain ⟨d, hd, hf, -⟩ := he
      rw [hf]; exact mul_pos hp hd
    exact ricci_pull hc hk' a ((hg.of_le h2).physical_metric hd hpf) (hg.ric hpf) ef

end Sound

/-! ## Conformal pullback of Weyl -/

lemma Arrow.weyl_scaled [CurvatureAPI] [ConformalAPI] {f g : V 4 → V 4}
    (a : Arrow f g x y) {u : V 4 → ℝ}
    (hg : Coord.IsMetricAt 2 G y)
    (hu : ContDiffAt ℝ 2 u x) (hn : u x ≠ 0) :
    Coord.weyl (fun z => u z ^ 2 • Coord.pullback f G z) x =
      u x ^ 2 • pull4 (Coord.weyl G y) (jacmat f x) := by
  obtain rfl := a.forward.symm
  have hp := hg.pullback (a.cd.of_le (by decide)) a.det
  have hh := Sound.scale_metric hp (hu.pow 2) (pow_ne_zero _ hn)
  rw [hh.conformal_weyl hp hu hn (Eventually.of_forall (fun _ => rfl)),
    hg.weyl_pullback (a.cd.of_le (by decide)) a.det]

lemma smul_eval4 {n : ℕ} (c : ℝ) (R : T4 n) (a b d e : V n) :
    eval4 (c • R) a b d e = c * eval4 R a b d e := by
  unfold eval4
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

lemma smul_pull4 {m n : ℕ} (c : ℝ) (R : T4 n) (J : Mat n m) :
    pull4 (c • R) J = c • pull4 R J := by
  funext i j k l
  exact smul_eval4 ..

lemma zero_pull4 {m n : ℕ} (J : Mat n m) : pull4 0 J = 0 := by
  simpa using smul_pull4 0 0 J

/-! ## Canvas to boost -/

/-- Exactness in the canvas (without boundary condition). -/
def Genuine : ℕ∞ω → Rep → V 4 → Prop := Sound (Canvas.factor 1) 1

lemma cd_factor (hp : 0 < radius x) : ContDiffAt ℝ k (Canvas.factor 1) x :=
  (contDiffAt_const.mul (cd_radius hp)).cos

variable [Request] [Design] [Moment]
variable {b : Boost} {n : Nav} {t p : V 4} {g g' : Rep}

namespace Boost.Bridge
variable (h : b.Bridge n t p)
include h

lemma boost_eq (g : Rep) :
    b.boost n g (b.cast t) = (b.stretch p)⁻¹ ^ 2 •
      pull (g p) (jacmat (b.world n) (b.cast t)) := by
  rw [boost, Coord.pullback, h.world_eq]

lemma restore_eq (G : Rep) :
    b.restore n G p = b.stretch p ^ 2 •
      pull (G (b.cast t)) (jacmat (b.chart n) p) := by
  rw [restore, Coord.pullback, h.chart_eq]

lemma restore_boost (g : Rep) : b.restore n (b.boost n g) p = g p := by
  rw [h.restore_eq, h.boost_eq, smul_pull, ← pull_mul, h.atlas.symm.jac, pull_one,
    inv_pow, smul_inv_smul₀ (pow_ne_zero _ h.stretch_pos.ne')]

lemma boost_restore (G : Rep) : b.boost n (b.restore n G) (b.cast t) = G (b.cast t) := by
  rw [h.boost_eq, h.restore_eq, smul_pull, ← pull_mul, h.atlas.jac, pull_one,
    inv_pow, inv_smul_smul₀ (pow_ne_zero _ h.stretch_pos.ne')]

lemma near_restore_boost (g : Rep) : b.restore n (b.boost n g) =ᶠ[𝓝 p] g :=
  h.near_point.mono (fun _ h => h.restore_boost g)

lemma near_boost_restore (G : Rep) :
    b.boost n (b.restore n G) =ᶠ[𝓝 (b.cast t)] G := by
  apply h.near_cast
  exact Eventually.of_forall (fun _ h => h.boost_restore G)

lemma boost_congr (e : g =ᶠ[𝓝 p] g') : b.boost n g =ᶠ[𝓝 (b.cast t)] b.boost n g' := by
  filter_upwards [h.atlas.tends.eventually e] with q hq
  unfold boost Coord.pullback
  rw [hq]

lemma restore_congr (e : G =ᶠ[𝓝 (b.cast t)] H) : b.restore n G =ᶠ[𝓝 p] b.restore n H := by
  filter_upwards [h.atlas.symm.tends.eventually e] with y hy
  unfold restore Coord.pullback
  rw [hy]

lemma boost_germ_iff :
    b.boost n g =ᶠ[𝓝 (b.cast t)] G ↔ g =ᶠ[𝓝 p] b.restore n G :=
  ⟨fun e => (h.near_restore_boost _).symm.trans (h.restore_congr e),
   fun e => (h.boost_congr e).trans (h.near_boost_restore _)⟩

lemma reciprocal_cd :
    ContDiffAt ℝ ∞ (fun q => (b.stretch (b.world n q))⁻¹) (b.cast t) := by
  have h1 : ContDiffAt ℝ ∞ (fun y => (b.stretch y)⁻¹) p :=
    (b.cd_stretch h.range.1).inv h.stretch_pos.ne'
  rw [← h.world_eq] at h1
  exact h1.comp _ h.atlas.cd

lemma exact [CurvatureAPI] (h2 : 2 ≤ k) (hk : k ≤ ∞)
    (hg : Genuine k g p) : b.Exact k (b.boost n g) t := by
  refine Sound.transport (s := fun q => (b.stretch (b.world n q))⁻¹ ^ 2)
    hg h2 hk h.atlas
    (h.near_point.mono (fun _ h => cd_factor h.range.1))
    (inv_ne_zero h.regular.kpos.ne') (mul_inv_cancel₀ h.regular.kpos.ne') ?_ ?_
  · apply h.near_cast
    refine Eventually.of_forall (fun s h => ⟨(h.reciprocal_cd.of_le hk).pow _, ?_⟩)
    rw [h.world_eq]; exact pow_pos (inv_pos.mpr h.stretch_pos) _
  · apply h.near_cast
    refine Eventually.of_forall (fun s h => ?_)
    rw [h.world_eq]
    refine ⟨_, div_pos h.stretch_pos (mul_pos h.regular.ang h.regular.mu), h.scale, ?_⟩
    rw [h.regular.kappa, ← mul_pow, ← mul_div_assoc, inv_mul_cancel₀ h.stretch_pos.ne',
      one_div, inv_pow]

lemma genuine [CurvatureAPI] (h2 : 2 ≤ k) (hk : k ≤ ∞)
    (hg : b.Exact k G t) : Genuine k (b.restore n G) p := by
  refine Sound.transport (s := fun y => b.stretch y ^ 2)
    hg h2 hk h.atlas.symm ?_ h.regular.kpos.ne' (one_mul _) ?_ ?_
  · apply h.near_cast
    exact Eventually.of_forall (fun _ h => h.cd_omega)
  · exact h.near_point.mono (fun _ h => ⟨(b.cd_stretch h.range.1).pow _,
      pow_pos h.stretch_pos _⟩)
  · filter_upwards [h.near_point] with y h
    have hp := div_pos h.stretch_pos (mul_pos h.regular.ang h.regular.mu)
    rw [h.chart_eq, h.scale]
    refine ⟨_, inv_pos.mpr hp, (mul_inv_cancel_right₀ hp.ne' _).symm, ?_⟩
    rw [← mul_pow, inv_div, mul_div_cancel₀ _ h.stretch_pos.ne', h.regular.kappa]

lemma weyl [CurvatureAPI] [ConformalAPI]
    (hg : Coord.IsMetricAt 2 g p) :
    Coord.weyl (b.boost n g) (b.cast t) = (b.stretch p)⁻¹ ^ 2 •
      pull4 (Coord.weyl g p) (jacmat (b.world n) (b.cast t)) := by
  have hn : (b.stretch (b.world n (b.cast t)))⁻¹ ≠ 0 := by
    rw [h.world_eq]; exact inv_ne_zero h.stretch_pos.ne'
  unfold boost
  rw [h.atlas.weyl_scaled hg (h.reciprocal_cd.of_le (by decide)) hn, h.world_eq]

lemma edge [CurvatureAPI] [ConformalAPI]
    (hg : ∀ᶠ y in 𝓝 p, Canvas.factor 1 y = 0 →
      Coord.IsMetricAt 2 g y ∧ Coord.weyl g y = 0) :
    b.Edge (b.boost n g) t := by
  apply h.near_cast
  filter_upwards [h.toLink.arrow.tends.eventually hg] with s hg h hΩ
  obtain ⟨hm, hw⟩ := hg (h.factor_zero.mpr hΩ)
  rw [h.weyl hm, hw, zero_pull4, smul_zero]

end Boost.Bridge

/-! ## Switching -/

namespace Plan.Switch

variable {L : Plan} (h : L.Switch t)
include h

lemma amplify_eq (G : Rep) :
    L.amplify G (L.ref.cast t) = zeta⁻¹ •
      pull (G (L.inc.cast (zoom t))) (jacmat L.switch (L.ref.cast t)) := by
  rw [amplify, Coord.pullback, h.cast]

lemma amplify_congr (e : G =ᶠ[𝓝 (L.inc.cast (zoom t))] H) :
    L.amplify G =ᶠ[𝓝 (L.ref.cast t)] L.amplify H := by
  filter_upwards [h.arrow.tends.eventually e] with q hq
  unfold amplify Coord.pullback
  rw [hq]

lemma amplify_boost (hb : L.inc.Bridge n (zoom t) p) (g : Rep) :
    L.amplify (L.inc.boost n g) (L.ref.cast t) = L.ref.boost n g (L.ref.cast t) := by
  have hw : L.ref.world n (L.ref.cast t) = p := by
    rw [← (h.near_world n).eq_of_nhds, Function.comp_apply, h.cast, hb.world_eq]
  have hd : DifferentiableAt ℝ (L.inc.world n) (L.switch (L.ref.cast t)) :=
    h.cast.symm ▸ hb.atlas.diff
  rw [h.amplify_eq, hb.boost_eq, smul_pull, ← pull_mul, smul_smul, Boost.boost,
    Coord.pullback, hw, ← (h.near_world n).jacmat_eq,
    jacmat_comp hd h.arrow.diff, h.cast, L.stretch_ref, mul_inv, mul_pow,
    inv_pow (√zeta), Real.sq_sqrt zeta_pos.le]

lemma near_amplify_boost (hb : L.inc.Bridge n (zoom t) p) (g : Rep) :
    L.amplify (L.inc.boost n g) =ᶠ[𝓝 (L.ref.cast t)] L.ref.boost n g := by
  apply h.near_cast
  filter_upwards [h.focus.arrow.tends.eventually hb.near_tag] with s hs h
  exact h.amplify_boost hs g

lemma amplify_to_ref (hb : L.inc.Bridge n (zoom t) p)
    (e : L.inc.boost n g =ᶠ[𝓝 (L.inc.cast (zoom t))] G) :
    L.ref.boost n g =ᶠ[𝓝 (L.ref.cast t)] L.amplify G :=
  (h.near_amplify_boost hb g).symm.trans (h.amplify_congr e)

lemma exact [CurvatureAPI] (h2 : 2 ≤ k) (hk : k ≤ ∞)
    (hg : L.inc.Exact k G (zoom t)) :
    L.ref.Exact k (L.amplify G) t := by
  refine Sound.transport (s := fun _ => zeta⁻¹)
    hg h2 hk h.arrow ?_ zeta_pos.ne' (one_mul _)
      (Eventually.of_forall (fun _ => ⟨contDiffAt_const, inv_pos.mpr zeta_pos⟩)) ?_
  · exact h.large.target.eventually.mono (fun _ h => Rig.cd_D _ h.pos)
  · filter_upwards [h.near_omega] with q hq
    exact ⟨zeta, zeta_pos, hq.trans (mul_comm ..), by rw [sq, inv_mul_cancel_left₀ zeta_pos.ne']⟩

lemma divided [CurvatureAPI]
    (hg : Coord.IsMetricAt 2 G (L.inc.cast (zoom t))) :
    L.ref.divided (L.amplify G) (L.ref.cast t) =
      pull4 (L.inc.divided G (L.inc.cast (zoom t))) (jacmat L.switch (L.ref.cast t)) := by
  have hm : Coord.IsMetricAt 2 G (L.switch (L.ref.cast t)) := h.cast.symm ▸ hg
  unfold Boost.divided
  change _ • Coord.weyl (zeta⁻¹ • Coord.pullback L.switch G) _ = _
  have he : L.inc.Ω (L.inc.cast (zoom t)) = zeta * L.ref.Ω (L.ref.cast t) :=
    h.cast ▸ h.near_omega.eq_of_nhds
  rw [Coord.weyl_smul (inv_ne_zero zeta_pos.ne'), Pi.smul_apply,
    hm.weyl_pullback (h.arrow.cd.of_le (by decide)) h.arrow.det,
    h.cast, smul_smul, smul_pull4, he, mul_inv_rev]

end Plan.Switch

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer
