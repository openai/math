module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.Erase.Coins
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealLinear

/-!
# Estimates along the squash

Track the full jet at a point in the fixed domain (opened
coordinates, state). Here we estimate the position quantities
and set up our coins.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.Erase

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

sb_fix_matrix

open scoped RealLinear Ultra.Auction

open Filter
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

-- Avoid costly delta during instance unification

attribute [local irreducible] Matrix.det

attribute [local irreducible] warp slope openUp

open Ultra Matrix
open scoped Real

open scoped Price Tips

abbrev Field := X × State

variable [Request] [Design]

section
variable [Moment]

def maxSq : ℝ := Real.log (r1 / m)

/-- Interpolation and squash controls. -/
structure Range (p : Program) : Prop where
  knob : p.knob ∈ Set.Icc 0 1
  scale : p.k ^ 2 ≤ maxSq
  either : p.knob = 0 ∨ p.k ^ 2 = maxSq

def baseGap (k v : ℝ) := r1 * squeeze k v

lemma gap_pos (k v) : 0 < baseGap k v := mul_pos r1_pos (squeeze_pos ..)

lemma base_lower {k} (hk : k ^ 2 ≤ maxSq) (v) : m ≤ baseGap k v := by
  rw [baseGap, ← div_le_iff₀' r1_pos]
  have h := Real.exp_log (div_pos r1_pos m_pos)
  nth_rw 1 [← inv_div, ← h]
  rw [squeeze, ← Real.exp_neg, Real.exp_le_exp, neg_le_neg_iff]
  exact (mul_le_of_le_one_right (sq_nonneg _) (hat_le_one v)).trans hk

lemma base_upper (k v) : baseGap k v ≤ r1 :=
  mul_le_of_le_one_right r1_pos.le (squeeze_le_one ..)

lemma u_gap {x y : X} {k} (h : Links k x y) :
    u x = baseGap k (front y) * front y := by
  rw [u_eq, h.retarded, baseGap, warp, mul_assoc]

lemma full_gap {x y : X} {k} (h : Links k x y)
    (hf : k ^ 2 = maxSq ∨ 0.0005 ≤ |front y|) :
    baseGap k (front y) ≤ 2000 * w x := by
  by_cases hy : 0.0005 ≤ |front y|
  · have a := abs_u_le_w x
    rw [u_gap h, abs_mul, abs_of_pos (gap_pos ..)] at a
    have b := (mul_le_mul_of_nonneg_left hy (gap_pos ..).le).trans a
    rlinear [b]
  have he : baseGap k (front y) = m := by
    rw [baseGap, squeeze, hat_one (by rlinear [hy]), mul_one, hf.resolve_right hy, maxSq,
      Real.exp_neg, Real.exp_log (div_pos r1_pos m_pos), inv_div,
      mul_div_cancel₀ _ r1_pos.ne']
  rlinear [he, m_pos, m_le_w x]

end

variable [Scene]

structure Test where
  p : Hy Program
  point : Hy Field
  range : Ev (Range p)
  state : Ev (‖point.2‖ ≤ 2)
  here : Ev (back p.k point.1 ∈ wide)
  linked : Ev (Links p.k (back p.k point.1) point.1)

namespace Test

variable (t : Test)

/-- The physical point. -/
def x : Hy (Field → X) := fun z => back t.p.k z.1

def bank : Bank where
  gap := baseGap t.p.k (front t.point.1)
  pos := .of_forall (gap_pos ..)
  low := .of_le (.of_forall m_pos.le) (t.range.mono fun h => base_lower h.scale _)
  high := .of_le (.of_forall (gap_pos ..).le) (.of_forall (base_upper ..))

abbrev spot : Spot Field := ⟨t.bank, t.point⟩

lemma gap_price :
    Ev (t.bank.cost cg = baseGap t.p.k (front t.point.1)) :=
  t.bank.cost_g

lemma box : Ev (|t.point.1 0| < 10 ∧ |front t.point.1| < 85) :=
  (t.linked.and t.here).mono fun h => by
    rlinear [h.1.close_time, h.2.1, h.1.close, h.2.2]

lemma bounded : Ev (‖t.point‖ ≤ 200) := by
  filter_upwards [t.box, t.state] with i h hs
  rw [Prod.norm_def, ← tx_sp t.point.1, norm_tx]
  have a := norm_le_rad (sp t.point.1)
  rw [Real.norm_eq_abs]
  unfold front χ at h
  rlinear [a, h, hs]

lemma unit : Paid t.spot 1 (fun z => z) :=
  Paid.id (by
    change ‖t.point‖ ≲[cheap] 1
    aprice [t.bounded])

lemma y : Paid t.spot 1 (fun z => z.1) := t.unit.fst
lemma v : Paid t.spot 1 (fun z => z.2) := t.unit.snd

lemma shadow : ∃ y : X, 0 < χ y ∧ Near (𝓝 y) t.point.1 := by
  obtain ⟨a, ha⟩ := exists_near_of_norm_le t.bounded
  refine ⟨a.1, ?_, ha.fst⟩
  have h : 10 ≤ χ a.1 :=
    (Near.const _).le (ha.fst.map_nhds continuous_χ.continuousAt)
      (t.box.mono fun h => by unfold front at h; rlinear [h])
  rlinear [h]

lemma front_fn {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    Paid t.spot 1 (fun z => f (front z.1)) := by
  obtain ⟨a, ha, h⟩ := t.shadow
  exact t.y.post (hf.comp_contDiffAt a (smooth_front ha)) h

lemma front_cost : Paid t.spot 1 (fun z => front z.1) :=
  t.front_fn contDiff_id

lemma tail_cost : Paid t.spot 1 (fun z => tail z.1) :=
  (t.y.idx 0).subSame t.front_cost

end Test

variable [Sparse]

lemma spaced_ev : Ev Spaced := by
  unfold Spaced; price []

lemma maxSq_cost : maxSq ≲[cheap] 1 := by
  unfold maxSq
  price []

namespace Test

variable (t : Test)

/-- The relations between the opened and physical points, as germs. -/
lemma near : Ev (∀ᶠ z in 𝓝 t.point, Links t.p.k (t.x z) z.1 ∧ t.x z ∈ wide) := by
  filter_upwards [spaced_ev, t.box, t.linked, t.here] with i hg h a hx
  have c : ContinuousAt t.x t.point :=
    (smooth_back _ a.there).continuousAt.comp (x := t.point)
      (f := fun z : Field => (t.p.k, z.1)) (continuousAt_const.prodMk continuousAt_fst)
  have f := continuous_fst (X := X) (Y := State)
  filter_upwards [c.eventually (wide_open.eventually_mem hx),
    ((continuous_apply (0 : I)).comp f).abs.continuousAt.eventually (ge_mem_nhds h.1),
    (continuous_front.comp f).abs.continuousAt.eventually (ge_mem_nhds h.2)]
    with z hz ht hf
  exact ⟨links_of_bounds hg _ ht hf, hz⟩

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma same {f g : Hy (Field → F)} {c}
    (hf : Paid t.spot c f)
    (he : Ev (∀ z : Field, Links t.p.k (t.x z) z.1 → t.x z ∈ wide → g z = f z)) :
    Paid t.spot c g :=
  hf.congr ((he.and t.near).mono fun h => h.2.mono fun z hz => h.1 z hz.1 hz.2)

lemma k_sq : Paid t.spot 1 (fun _ => t.p.k ^ 2) :=
  Paid.one_iff.mpr (AllJetAt.const (by
    aprice [t.range.mono fun h => h.scale, maxSq_cost]))

lemma exponential :
    Exact t.spot (cg / cL) (fun z => squeeze t.p.k (front z.1)) := by
  have e : Ev (t.bank.cost (cg / cL) = squeeze t.p.k (front t.point.1)) := by
    filter_upwards [t.bank.div cg cL, t.gap_price, t.bank.cost_L] with i a b c
    rw [a, b, c, baseGap, mul_div_cancel_left₀ _ r1_pos.ne']
  have d : Paid t.spot 1 (fun z => -(t.p.k ^ 2 * hat (front z.1))) :=
    (t.k_sq.mul (t.front_fn hat_smooth)).neg.up
  exact ⟨d.exp (bound_of_eq e), bound_of_eq (e.mono Eq.symm)⟩

lemma ret_cost : Paid t.spot (cg / cL) (fun z => ret (t.x z)) := by
  have h := t.exponential.paid.mul t.front_cost
  refine t.same (h.up) (.of_forall (fun z a _ => ?_))
  rw [a.retarded, warp]

lemma u_cost : Paid t.spot cg (fun z => u (t.x z)) :=
  t.same ((t.spot.ex_L.paid.mul t.ret_cost).up) (.of_forall (fun _ _ _ => u_eq _))

lemma front_quad :
    Exact t.spot 1 (fun z => 1 + t.p.k ^ 2 * ease (front z.1)) :=
  ⟨((Paid.std 1).add (t.k_sq.mul (t.front_fn ease_smooth))).up, by
    have d : Ev (1 ≤ 1 + t.p.k ^ 2 * ease (front t.point.1)) :=
      .of_forall (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (ease_nonneg _)))
    change t.bank.cost 1 ≲[cheap] 1 + t.p.k ^ 2 * ease (front t.point.1)
    aprice [d, t.bank.one]⟩

lemma gap : Exact t.spot cg (fun z => Δ t.p.k (t.x z)) := by
  have h := t.spot.ex_L.mul (t.exponential.mul t.front_quad)
  rw [mul_one, mul_div_cancel _ _] at h
  refine h.congr (t.near.mono fun h => h.mono fun z hz => ?_)
  change Δ _ _ = _
  rw [Δ, hz.1.first, slope]

lemma weight_cost : Exact t.spot (cg * cL) (fun z => weight t.p.k (t.x z)) :=
  t.gap.mul t.spot.ex_L

lemma size_cost : Exact t.spot cs (fun z => size t.p.k (t.x z)) :=
  Exact.sqrt (by rw [← sq, cs_sq]; exact t.weight_cost) (.of_forall (weight_pos ..))

end Test

omit [Request] [Design] [Scene] [Sparse] in
lemma tilt_eq (k u) :
    tilt k u = -(k ^ 2 * deriv hat u) +
      (k ^ 2 * deriv ease u) / (1 + k ^ 2 * ease u) := by
  have hs := (((hat_smooth.differentiable (by simp) u).hasDerivAt.const_mul (k ^ 2)).neg.exp)
  have he := ((ease_smooth.differentiable (by simp) u).hasDerivAt.const_mul (k ^ 2)).const_add 1
  have d : deriv (slope k) u =
      squeeze k u * (-(k ^ 2 * deriv hat u)) * (1 + k ^ 2 * ease u) +
        squeeze k u * (k ^ 2 * deriv ease u) := by
    unfold slope
    exact (hs.mul he).deriv
  have hp := squeeze_pos k u
  have hg := add_pos_of_pos_of_nonneg one_pos (mul_nonneg (sq_nonneg k) (ease_nonneg u))
  rw [tilt, d, slope]
  field_simp

namespace Test
variable (t : Test)

lemma tilt_cost : Paid t.spot 1 (fun z => tilt t.p.k (U t.p.k (t.x z))) :=
  have h := (t.k_sq.mul (t.front_fn (contDiff_infty_iff_deriv.mp hat_smooth).2)).neg.add
    ((t.k_sq.mul (t.front_fn (contDiff_infty_iff_deriv.mp ease_smooth).2)).div t.front_quad)
  t.same (h.up) (.of_forall (fun _ a _ => by rw [a.first, tilt_eq]))

lemma U_cost : Paid t.spot 1 (fun z => U t.p.k (t.x z)) :=
  t.same t.front_cost (.of_forall (fun _ a _ => a.first))

lemma adv_cost : Paid t.spot 1 (fun z => adv (t.x z)) :=
  t.same t.tail_cost (.of_forall (fun _ a _ => a.last))

lemma τ_cost : Paid t.spot 1 (fun z => τ (t.x z)) :=
  t.same (((t.ret_cost.add t.adv_cost).scale (1/2)).up)
    (.of_forall (fun _ _ _ => by rw [smul_eq_mul, ret, adv]; rlinear))

lemma ρ_cost : Paid t.spot 1 (fun z => ρ (t.x z)) :=
  t.same ((t.τ_cost.sub t.ret_cost).up) (.of_forall (fun _ _ _ => by rw [ret]; rlinear))

lemma time_cost : Paid t.spot cr (fun z => t.x z 0) :=
  t.same ((t.spot.ex_r.paid.add (t.spot.ex_L.paid.mul t.τ_cost)).up)
    (.of_forall (fun _ _ _ => (plus_offset _).symm))

lemma radius : Exact t.spot cr (fun z => χ (t.x z)) := by
  refine ⟨t.same ((t.spot.ex_r.paid.add (t.spot.ex_L.paid.mul t.ρ_cost)).up)
    (.of_forall (fun _ _ _ => (plus_offset _).symm)), ?_⟩
  have e : Ev (r0 ≤ 100 * χ (t.x t.point)) := by
    filter_upwards [t.here, spaced_ev] with i hx hg
    change t.x t.point ∈ wide at hx
    have h := plus_le.mpr (show -84 ≤ ρ (t.x t.point) by rlinear [wide_rad hx])
    rlinear (expand := [plus, Spaced]) [h, hg, r1_pos]
  aprice [e, t.bank.cost_r, t.bank.positive cr]

lemma axis_cost : Paid t.spot 1 (fun z => axis (t.x z)) := by
  obtain ⟨a, ha, h⟩ := t.shadow
  exact t.same (t.y.post (smooth_axis ha) h)
    (.of_forall (fun _ a _ => by rw [axis, a.dir]; rfl))

lemma n_cost : Paid t.spot 1 (fun z => n (t.x z)) := by
  obtain ⟨a, ha, h⟩ := t.shadow
  exact t.same (t.y.post (smooth_n ha) h) (.of_forall (fun _ a _ => a.dir))

lemma x_cost : Paid t.spot cr t.x :=
  t.same (((t.radius.paid.smul t.axis_cost).add (t.time_cost.smul (Paid.std clk))).up)
    (.of_forall (fun _ _ _ => by rw [polar_eq, sub_add_cancel]))

lemma x_zero : Near (𝓝 0) (t.x t.point) := t.x_cost.near_zero

lemma minus_cost : Paid t.spot 1 (fun z => minus (t.x z)) :=
  (Paid.std _).subSame t.axis_cost

lemma plus_cost : Paid t.spot 1 (fun z => plusVec (t.x z)) :=
  (Paid.std _).addSame t.axis_cost

lemma dU_cost : Paid t.spot cg⁻¹ (fun z => dU t.p.k (t.x z)) :=
  (t.gap.inv.paid.smul t.minus_cost).up

lemma dv_cost : Paid t.spot cL⁻¹ (fun z => dv (t.x z)) :=
  (t.spot.ex_L.inv.paid.smul t.plus_cost).up

lemma radial_cost {v : Hy (Field → X)} {c} (hv : Paid t.spot c v) :
    Paid t.spot c (fun z => radial (t.x z) (v z)) :=
  one_mul c ▸ t.axis_cost.dot hv

lemma tan_cost {v : Hy (Field → X)} {c} (hv : Paid t.spot c v) :
    Paid t.spot c (fun z => tan (t.x z) (v z)) :=
  (hv.subSame (mul_one c ▸ (hv.idx 0).smul (Paid.std clk))).subSame
    (mul_one c ▸ (t.radial_cost hv).smul t.axis_cost)

lemma row_factor :
    Paid t.spot cr⁻¹ (fun z => (100 + U t.p.k (t.x z)) * (χ (t.x z))⁻¹) :=
  (((Paid.std _).addSame t.U_cost).mul t.radius.inv.paid).up

lemma row (i : I) :
    Paid t.spot cg⁻¹ (fun z => Energy.row (forward t.p.k) (t.x z) i) := by
  cases i using Fin.cases with
  | zero =>
    exact t.same ((t.dU_cost.add t.dv_cost).up)
      (.of_forall (fun _ a _ => time_row _ a.here))
  | succ j =>
    exact t.same ((((t.n_cost.idx j).smul t.dU_cost).add
      (t.row_factor.smul (t.tan_cost (Paid.std (Energy.unit j.succ))))).up)
        (.of_forall (fun _ a _ => space_row _ a.here j))

end Test

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [Scene] [Sparse] in
lemma pd_pull [Moment] (hg : Spaced) {f : X → F} {k} {z : Field}
    (hx : back k z.1 ∈ wide) (hl : Links k (back k z.1) z.1)
    (hd : DifferentiableAt ℝ (fun y : Field => f (back k y.1)) z) (i) :
    grad f (back k z.1) i =
      fderiv ℝ (fun y : Field => f (back k y.1)) z
        ((fun j => Energy.row (forward k) (back k z.1) j i), 0) := by
  let g (y : Field) := f (back k y.1)
  let q x := (forward k x, z.2)
  have hz : q (back k z.1) = z := Prod.ext hl.go rfl
  have h : DifferentiableAt ℝ (forward k) (back k z.1) :=
    ((smooth_forward k hl.here).comp _ (f := fun x => (k, x))
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  have e : f =ᶠ[𝓝 (back k z.1)] g ∘ q :=
    (wide_open.eventually_mem hx).mono fun _ hw => congrArg f (links_wide hg k hw).come.symm
  rw [grad_congr e, grad, pd_comp (hz.symm ▸ hd) (h.prodMk (differentiableAt_const _)), hz,
    pd_prodMk h (differentiableAt_const _), pd_const]
  simp only [Energy.row, grad, pd_apply h]; rfl

namespace Test
variable (t : Test)

/-- Take a physical derivative for the price of one inverse gap. -/
lemma gradient (f : Hy (X → F)) {c} (hf : Paid t.spot c (fun z => f (t.x z))) :
    Paid t.spot (c * cg⁻¹) (fun z => grad f (t.x z)) := by
  refine Paid.pi fun i => ?_
  have w : Paid t.spot cg⁻¹ (fun z j => Energy.row (forward t.p.k) (t.x z) j i) :=
    Paid.pi fun j => (t.row j).idx i
  refine (hf.deri.ev (w.pair (Paid.zero (F := State)))).congr ?_
  filter_upwards [spaced_ev, t.near, (hf.jets 1).cd] with j hg hn h
  filter_upwards [hn, h.eventually (by decide)] with z hz hd
  exact pd_pull hg hz.2 hz.1 (hd.differentiableAt (by decide)) i

lemma axis_pd (i) : Paid t.spot cr⁻¹ (fun z => pd i axis (t.x z)) :=
  t.same ((t.radius.inv.paid.smul (t.tan_cost (Paid.std (Energy.unit i)))).up)
    (.of_forall (fun _ a _ => pd_axis a.here i))

lemma axis_jac : Paid t.spot cr⁻¹ (fun z => Energy.jac axis (t.x z)) :=
  Paid.mat fun i j => (t.axis_pd i).idx j

lemma ray_cost (i) : Paid t.spot 1 (fun z => ray i (t.x z)) :=
  ((t.minus_cost.scale (2 : ℝ)⁻¹).add (t.spot.ex_h.paid.smul (Paid.std (perturb i)))).up

lemma ray_pd (i) : Paid t.spot cr⁻¹ (fun z => grad (ray i) (t.x z)) := by
  refine Paid.pi fun j => t.same ((t.axis_pd j).neg.scale (2 : ℝ)⁻¹) ?_
  refine .of_forall (fun z a _ => ?_)
  change pd j ((2 : ℝ)⁻¹ • ((fun _ => clk) - axis) + fun _ => h • perturb i) (t.x z) = _
  rw [pd_add, pd_const, add_zero, pd_const_smul, pd_sub (differentiableAt_const _)
    (diff_axis a.here), pd_const, zero_sub]
  · exact ((differentiableAt_const _).sub (diff_axis a.here)).const_smul (2 : ℝ)⁻¹
  · exact differentiableAt_const _

lemma τ_fn {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    Paid t.spot 1 (fun z => f (τ (t.x z))) := by
  obtain ⟨a, ha⟩ := exists_near_of_norm_le (x := τ (t.x t.point)) (C := 4)
    (t.here.mono fun h => by rw [Real.norm_eq_abs]; exact h.1.le)
  exact t.τ_cost.post hf.contDiffAt ha

lemma ret_fn {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    Paid t.spot 1 (fun z => f (ret (t.x z))) := by
  obtain ⟨a, ha⟩ := exists_near_of_norm_le (x := ret (t.x t.point)) (C := 80)
    (t.here.mono fun h => by rw [Real.norm_eq_abs]; exact h.2.le)
  exact t.ret_cost.up.post hf.contDiffAt ha

lemma κ_cost : Paid t.spot 1 (fun z => κ (t.x z)) := t.τ_fn rise_smooth

lemma κ_grad : Paid t.spot cL⁻¹ (fun z => grad κ (t.x z)) := by
  have a := t.τ_fn (contDiff_infty_iff_deriv.mp rise_smooth).2
  refine t.same ((a.smul (t.spot.ex_L.inv.paid.smul (Paid.std clk))).up) ?_
  refine .of_forall (fun z _ _ => ?_)
  unfold κ
  rw [grad_comp_deriv (rise_smooth.differentiable (by simp) _)
    (smooth_τ.differentiable (by simp) _), grad_τ]

omit [Sparse] in
lemma knob : Paid t.spot 1 (fun _ => t.p.knob) :=
  Paid.one_iff.mpr (AllJetAt.const (by
    aprice [t.range.mono fun h => h.knob.1, t.range.mono fun h => h.knob.2]))

lemma factor : Paid t.spot 1 (fun z => t.p.factor (t.x z)) :=
  (Paid.std _).subSame (((Paid.std _).subSame t.knob).mul (t.ret_fn band_smooth)).up

/-- The incoming profile can be estimated on the opened chart. -/
def Active : Prop :=
  t.bank.cost cg ≲[cheap] w (t.x t.point)

omit [Sparse] in
lemma active (h : Ev (t.p.k ^ 2 = maxSq ∨ 0.0005 ≤ |front t.point.1|)) : t.Active := by
  have a : Ev (t.bank.cost cg ≤ 2000 * w (t.x t.point)) := by
    filter_upwards [t.gap_price, t.linked, h] with i e hl hf
    rw [e]
    exact full_gap hl hf
  unfold Active
  aprice [a, t.bank.positive cg]

def locked : Prop :=
  Ev (t.p.factor =ᶠ[𝓝 (t.x t.point)] (fun _ => t.p.knob))

def fullWidth : Prop :=
  Ev (t.bank.cost cg = t.bank.cost cL)

omit [Sparse] in
lemma locked_near (h : Ev (|front t.point.1| < 0.002)) : t.locked := by
  filter_upwards [t.linked, h] with i hl h
  have a : |ret (t.x t.point)| < 0.01 := by
    unfold x; rlinear [h, hl.close]
  filter_upwards [continuous_ret.abs.continuousAt.eventually (ge_mem_nhds a)] with y hy
  rw [Program.factor, band_one hy, mul_one, sub_sub_cancel]

omit [Sparse]

lemma lock_or_wide : t.locked ∨ t.fullWidth := by
  by_cases h : Ev (|front t.point.1| < 0.002)
  · exact .inl (t.locked_near h)
  right
  filter_upwards [t.gap_price, t.bank.cost_L, ev_not.mpr h] with i eg eL h
  rw [eg, eL, baseGap, squeeze, hat_zero (by rlinear [h]), mul_zero, neg_zero, Real.exp_zero,
    mul_one]

lemma active_or_flat :
    t.Active ∨ Ev (t.p.blend =ᶠ[𝓝 (t.x t.point)] t.p.flat) := by
  by_cases h : Ev (t.p.k ^ 2 = maxSq ∨ 0.0005 ≤ |front t.point.1|)
  · exact .inl (t.active h)
  have lock := t.locked_near ((ev_not.mpr h).mono fun hf => by rlinear [hf])
  right
  filter_upwards [ev_not.mpr h, lock, t.range] with i hf hl hr
  have a := hr.either.resolve_right (fun e => hf (.inl e))
  filter_upwards [hl] with y hy
  rw [Program.blend, hy, a, zero_smul, add_zero]

end Test

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.Erase
