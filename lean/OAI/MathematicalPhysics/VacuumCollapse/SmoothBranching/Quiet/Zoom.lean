module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Data.LaunchVacLambda

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchSliceMap
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManHessian

/-!
# Zooming quiet caps

Transport under homothety with **relabeling** of the spatial slice.
This gives `Quiet.Zoom`, and also permits a convenient marking for the
unit-mass boxes of ADk. The quiet time coordinate stays dimensionless:
this makes the bent static model scale exactly at the join.

Here `r > 0` is the factor by which we multiply measured lengths, hence
also the mass (not necessarily zooming "in"). In addition to the use with
AF samples we get the simpler scaling of quiet legs for the calibration
construction; cf. Ak.

* Refit of a cap and its data.
* Transport of the weak leg condition, including bottom match through
  the static shelf. Also of alignment if available.
* Shape transport using `WallMap` and the vertex Hessian.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Cartan Coord Filter Set
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

sb_fix_matrix

/-- Change of cap coordinates accompanying a homothety.
`street` takes **new spatial labels to old**; near the outer region it
intertwines the static models. -/
public structure Refit (r R : ℝ) where
  pos : 0 < r
  street : V 3 ≃ₜ V 3
  cd : ContDiff ℝ ∞ street
  cd_symm : ContDiff ℝ ∞ street.symm
  shelf {x} : r * R ≤ rad x → ∀ᶠ y in 𝓝 x, street y = r⁻¹ • y

namespace Refit
open SmoothBranching.Extensions

variable {r R : ℝ} (f : Refit r R)

/-! ## Coordinates -/

/-- The associated change of chart in spacetime. -/
@[expose] public def chart : V 4 ≃ₜ V 4 where
  toFun p := tx (p 0) (f.street (sp p))
  invFun p := tx (p 0) (f.street.symm (sp p))
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := (continuous_apply 0).tx (f.street.continuous.comp continuous_sp)
  continuous_invFun := (continuous_apply 0).tx (f.street.symm.continuous.comp continuous_sp)

public theorem cd_chart : ContDiff ℝ ∞ f.chart :=
  (contDiff_apply ℝ ℝ _).tx (f.cd.comp contDiff_id.sp)

public theorem cd_chart_symm : ContDiff ℝ ∞ f.chart.symm :=
  (contDiff_apply ℝ ℝ _).tx (f.cd_symm.comp contDiff_id.sp)

public theorem chart_tx (t x) : f.chart (tx t x) = tx t (f.street x) := by
  change tx _ _ = _
  rw [tx_zero, sp_tx]

public theorem time (p) : f.chart p 0 = p 0 := rfl

public theorem chart_sp (p) : sp (f.chart p) = f.street (sp p) := sp_tx ..

variable {p : V 4}

lemma det_ne (p) : (jacmat f.chart p).det ≠ 0 := by
  have e := jacmat_comp (f.cd_chart_symm.differentiable (by decide) _)
    (f.cd_chart.differentiable (by decide) p)
  simp only [Homeomorph.symm_comp_self, jacmat_id] at e
  intro h
  have k := congrArg Matrix.det e
  rw [Matrix.det_one, Matrix.det_mul, h, mul_zero] at k
  exact one_ne_zero k

public theorem jac_time (p v) : (jacmat f.chart p *ᵥ v) 0 = v 0 := by
  have e := (fderiv_apply (f.cd_chart.differentiable (by decide) p) 0).symm.trans
    (fderiv_apply (Φ := id) differentiableAt_id 0)
  rw [fderiv_id] at e
  rw [jacmat_mulVec]
  exact DFunLike.congr_fun e v

lemma jac_pos (p) : 0 < jacmat f.chart p 0 0 := by
  have h := f.jac_time p (Pi.single 0 1)
  rw [Matrix.mulVec_single_one, Pi.single_eq_same] at h
  exact one_pos.trans_eq h.symm

lemma sliced {g : V 4 → Mat 4 4} (h : Sliced (g (f.chart p))) :
    Sliced (pullback f.chart g p) :=
  h.pull_of_zero (f.det_ne _) fun v hv => (f.jac_time p v).trans hv

variable {x : V 3}

lemma rad_out (h : r * R ≤ rad x) : r * rad (f.street x) = rad x := by
  rw [(f.shelf h).self_of_nhds, rad_smul, abs_of_pos (inv_pos.mpr f.pos),
    mul_inv_cancel_left₀ f.pos.ne']

public theorem outer_iff : R ≤ rad (f.street x) ↔ r * R ≤ rad x := by
  rw [← mul_le_mul_iff_right₀ f.pos]
  constructor
  · intro h
    let y := r • f.street x
    have hy : r * R ≤ rad y := by rwa [rad_smul, abs_of_pos f.pos]
    have he : y = x := f.street.injective <| (f.shelf hy).self_of_nhds.trans
      (inv_smul_smul₀ f.pos.ne' _)
    exact he ▸ hy
  · exact fun h => h.trans_eq (f.rad_out h).symm

public theorem inner_iff {s : ℝ} (hs : R ≤ s) :
    rad (f.street x) ≤ s ↔ rad x ≤ r * s := by
  by_cases h : r * R ≤ rad x
  · rw [← mul_le_mul_iff_right₀ f.pos, f.rad_out h]
  · exact iff_of_true
      ((lt_of_not_ge (mt f.outer_iff.mp h)).le.trans hs)
      ((lt_of_not_ge h).le.trans ((mul_le_mul_iff_right₀ f.pos).mpr hs))

lemma disk (hR : 0 < R) :
    rad (f.street x) ≤ 10 * R ↔ rad x ≤ 10 * (r * R) := by
  rw [mul_left_comm, f.inner_iff (by linarith only [hR])]

public theorem chart_tail (h : r * R ≤ rad (sp p)) :
    f.chart =ᶠ[𝓝 p] Static.dil r⁻¹ := by
  filter_upwards [continuous_sp.continuousAt.eventually (f.shelf h)] with q hq
  exact congrArg (tx _) hq

/-! ## Cap transformation -/

/-- Use the unchanged conformal factor (up to composition); scale the
curvature field like a tensor with all indices down. -/
@[expose] public def cap (c : Cap) : Cap where
  g := r ^ 2 • pullback f.chart c.g
  Ω := c.Ω ∘ f.chart
  d p := r ^ 2 • pull4 (c.d (f.chart p)) (jacmat f.chart p)

def resize (c : Cap) (b : ℝ) : Cap :=
  ⟨b ^ 2 • c.g, c.Ω, b ^ 2 • c.d⟩

lemma resize_physical (c : Cap) (b : ℝ) :
    (resize c b).physical = b ^ 2 • c.physical :=
  funext fun x => smul_comm ((c.Ω x)⁻¹ ^ 2) (b ^ 2) (c.g x)

lemma zero_defect (g : V 4 → Mat 4 4) : defect 0 g = riemann g := by
  funext p a b i j
  simp [defect]

variable {k : ℕ∞ω} {c : Cap}

lemma vacuum_resize (h : c.Vacuum k p) (hr : 0 < r) :
    (resize c r).Vacuum k p where
  cd_g := h.cd_g.const_smul (r^2)
  cd_Ω := h.cd_Ω
  cd_d := h.cd_d.const_smul (r^2)
  sliced := h.sliced.mono fun _ hq => hq.smul (sq_pos_of_pos hr)
  dense := h.dense
  divided := h.divided.mono fun q hq hn => by
    rw [resize_physical, zero_defect, riemann_smul (pow_ne_zero _ hr.ne')]
    change r ^ 2 • c.d q = c.Ω q • (r ^ 2 • riemann c.physical q)
    rw [hq hn, zero_defect, smul_comm]
  ricci := h.ricci.mono fun q hq hn => by
    rw [resize_physical, ricci_smul (pow_ne_zero _ hr.ne')]
    exact hq hn

public theorem vacuum [CurvatureAPI] (hk : 2 ≤ k) (hi : k ≤ ∞)
    (h : c.Vacuum k (f.chart p)) :
    (f.cap c).Vacuum k p := by
  have he : f.cap c = resize (c.pull f.chart (fun _ => 1)) r := by
    simp [cap, resize, Cap.pull, Function.comp_def]
    rfl
  rw [he]
  refine vacuum_resize (h.pull hk (f.cd_chart.contDiffAt.of_le ?_) (f.det_ne _)
    contDiffAt_const one_ne_zero ?_) f.pos
  · exact (add_le_add_left hi _).trans (by decide)
  · simpa [Cap.pull] using f.sliced h.sliced.self_of_nhds

public theorem physical (c : Cap) :
    (f.cap c).physical = r ^ 2 • pullback f.chart c.physical := by
  funext q
  simp only [Cap.physical, cap, Function.comp_apply, pullback, smul_pull, Pi.smul_apply]
  exact smul_comm ..

/-- Including the cone on the nonphysical side. -/
public theorem cone (c : Cap) (p) :
    (Cone.ofSlice ((f.cap c).g p)).scale (r⁻¹ ^ 2) =
      (Cone.ofSlice (c.g (f.chart p))).pull (jacmat f.chart p) := by
  rw [← Cone.ofSlice_smul (sq_pos_of_pos (inv_pos.mpr f.pos))]
  simp only [cap, Pi.smul_apply, inv_pow]
  rw [inv_smul_smul₀ (pow_ne_zero _ f.pos.ne')]
  exact Cone.ofSlice_pull _ (fun v => by rw [f.jac_time])

/-! ## Wall geometry -/

variable {m : ℝ} {d : Data} {K : Set (V 4)}

section Shape
variable (hk : 2 ≤ k) (hi : k ≤ ∞)
include hk hi

lemma wall (l : Leg k m R d c K) (hc : IsCompact K) :
    WallMap k c (f.cap c) K f.chart := by
  have hn := ((by decide : (0 : ℕ∞ω) < 2).trans_le hk).ne'
  exact {
    order := hn
    compact := f.chart.isCompact_preimage.mpr hc
    nonneg _ := .rfl
    pos _ := .rfl
    reg hp := by
      filter_upwards [f.chart.continuous.continuousAt.eventually (l.vacuum hp)] with q h
      exact {
        faces := FacesForward.horizontal h.sliced.self_of_nhds (f.det_ne _) one_pos
          (fun v => by rw [one_mul, f.jac_time])
        cd := f.cd_chart.contDiffAt.of_le hi
        diff := h.cd_Ω.differentiableAt hn
        metric := ⟨_, sq_pos_of_pos f.pos, rfl⟩
        scale := ⟨fun _ => 1, one_pos, differentiableAt_const _, .of_forall fun _ => (one_mul _).symm⟩ } }

lemma vertex [CurvatureAPI] (l : Past k m R d c K (f.chart p)) :
    PastShape (f.cap c) (f.chart ⁻¹' K) p := by
  have w := f.wall hk hi l.toLeg l.compact
  have wa := w.wall l.vertex
  refine w.past l.toPastShape (fun _ => f.chart.injective.eq_iff) ?_ ?_ ?_
  · change fderiv ℝ (c.Ω ∘ _) p = _
    rw [fderiv_comp _ wa.diff (wa.cd.differentiableAt w.order), l.crit,
      ContinuousLinearMap.zero_comp]
  · -- Homothety only changes the proportionality factor in the Hessian condition.
    have h := (l.vacuum l.vertex).self_of_nhds
    have hg := (h.of_le ((by decide : (1 : ℕ∞ω) ≤ 2).trans hk)).toRegular.isMetricAt
    obtain ⟨b, hb, he⟩ := l.hess
    refine ⟨_, div_neg_of_neg_of_pos hb (sq_pos_of_pos f.pos), ?_⟩
    have E : hessian (f.cap c).g = hessian (pullback f.chart c.g) := by
      unfold cap hessian
      rw [christ_smul (pow_ne_zero 2 f.pos.ne')]
    rw [E, show (f.cap c).Ω = c.Ω ∘ f.chart from rfl,
      hg.hessian_pullback (wa.cd.of_le hk) (f.det_ne _) (h.cd_Ω.of_le hk),
      he, smul_pull]
    simp only [cap, Pi.smul_apply, smul_smul, div_mul_cancel₀ _ (pow_ne_zero 2 f.pos.ne')]
    rfl
  · -- Since time is unchanged, even off Scri we get the sign equivalence for
    -- the time component of the raised gradient.
    filter_upwards [w.reg l.vertex] with q hq
    obtain ⟨b, hb, he⟩ := hq.grad_comp w.order hq.diff
    change _ ↔ 0 ≤ gradUp _ (c.Ω ∘ f.chart) q 0
    rw [← f.jac_time q (gradUp _ (c.Ω ∘ f.chart) _), he, Pi.smul_apply, smul_eq_mul,
      mul_nonneg_iff_of_pos_left hb]

end Shape

/-! ## Edge transport -/

open Static
section
variable [Static.API]
include f

/-- If we had alignment with the edge at a point before the change,
we have alignment at the corresponding point. -/
public theorem edge_match (hx : r * R ≤ rad (sp p))
    (hz : Zone (r*m) (bend (r*m) (r*R) p))
    (he : ∀ᶠ q in 𝓝 (f.chart p), c.g q = (edge m R).g q ∧ c.Ω q = (edge m R).Ω q) :
    ∀ᶠ q in 𝓝 p, (f.cap c).g q = (edge (r*m) (r*R)).g q ∧
      (f.cap c).Ω q = (edge (r*m) (r*R)).Ω q := by
  have ha : Outer (r*m) (sp p) := (sp_bend ..) ▸ hz.outer
  have hz' := (API.bend_cd (r*R) ha).continuousAt.eventually hz.eventually
  filter_upwards [f.chart.continuous.continuousAt.eventually he, f.chart_tail hx, hz',
    pullback_congr (f.chart_tail hx) (edge m R).g] with q hc hq hz hg
  have ho := edge_Ω_dil (inv_pos.mpr f.pos) hz
  have hm := edge_pull_dil (inv_pos.mpr f.pos) hz
  rw [inv_mul_cancel_left₀ f.pos.ne', inv_mul_cancel_left₀ f.pos.ne'] at ho hm
  refine ⟨?_, hc.2.trans (hq.symm ▸ ho)⟩
  change r^2 • pullback f.chart c.g q = _
  rw [show pullback f.chart c.g q = pullback f.chart (edge m R).g q by
        simp only [pullback, hc.1],
      hg, hm, inv_pow, smul_inv_smul₀ (pow_ne_zero _ f.pos.ne')]

omit [Static.API] in
lemma radius (l : Leg k m R d c K) : 20000 * (r * m) < r * R := by
  rw [mul_left_comm]
  exact (mul_lt_mul_iff_right₀ f.pos).mpr l.radius

lemma edge_bottom (l : Leg k m R d c K) (hx : r * R ≤ rad x) (b : Cap)
    (he : ∀ᶠ q in 𝓝 (tx 0 (f.street x)),
      b.g q = (edge m R).g q ∧ b.Ω q = (edge m R).Ω q) :
    ∀ᶠ q in 𝓝 (tx 0 x),
      (f.cap b).g q = (edge (r*m) (r*R)).g q ∧
      (f.cap b).Ω q = (edge (r*m) (r*R)).Ω q := by
  have hout : Outer (r*m) x := ⟨mul_nonneg f.pos.le l.mass, (f.radius l).trans_le hx⟩
  apply f.edge_match (by rwa [sp_tx]) ((API.outerFacts hout).bend_zone
    (mul_pos f.pos l.radius_pos).le)
  rwa [f.chart_tx]

public theorem aligned (l : Leg k m R d c K) (hal : Aligned m R c) :
    Aligned (r*m) (r*R) (f.cap c) :=
  fun _ hx hk => f.edge_bottom l hx _ (hal (f.outer_iff.mpr hx) ((f.disk l.radius_pos).mpr hk))

end

/-! ## Data -/

/-- Data after relabeling and scaling. -/
@[expose] public def data (d : Data) : Data :=
  fun x => (r ^ 2 • (d.pullback f.street x).1, r • (d.pullback f.street x).2)

lemma data_congr {d d' : Data} (h : d (f.street x) = d' (f.street x)) :
    f.data d x = f.data d' x := by simp [data, Data.pullback, pullback, Data.h, Data.k, h]

-- Also in Reflect.DataScale as a more general utility; give the
-- short calculation here to keep the import boundary simple.

lemma slice_rescale [SecondAPI] (hr : 0 < r) (g : V 4 → Mat 4 4) (x : V 3) :
    sliceData (r ^ 2 • g) 0 x =
      (r ^ 2 • (sliceData g 0 x).1, r • (sliceData g 0 x).2) := by
  have normal (G : Mat 4 4) : sliceNormal (r^2 • G) = r⁻¹ • sliceNormal G := by
    have h : ((r^2)⁻¹ • G⁻¹).col 0 = (r^2)⁻¹ • G⁻¹.col 0 := rfl
    rw [sliceNormal, sliceNormal, Coord.inv_smul, Matrix.smul_apply, smul_eq_mul, h, smul_smul,
      smul_smul, ← mul_neg, Real.sqrt_mul (by positivity), Real.sqrt_inv, Real.sqrt_sq hr.le,
      mul_inv, inv_inv, sq, mul_inv, ← mul_assoc]
    congr 1
    field_simp
  refine Prod.ext rfl ?_
  ext i j
  simp only [sliceData, second, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    acc_tx, christ_smul (pow_ne_zero _ hr.ne'), Pi.smul_apply, normal,
    smul_bil, bil_smul_left]
  rw [sq, mul_assoc, inv_mul_cancel_left₀ hr.ne', mul_neg]

variable [SecondAPI]

lemma slice (v : c.Vacuum 1 (tx 0 (f.street x))) (hn : c.Ω (tx 0 (f.street x)) ≠ 0) :
    sliceData (f.cap c).physical 0 x = f.data (sliceData c.physical 0) x := by
  rw [f.physical, slice_rescale f.pos,
    sliceData_pullback' (v.toRegular.physical_isMetricAt hn) (v.toRegular.physical_sliced hn)
      (f.cd_chart.contDiffAt.of_le (by decide)) (.of_forall fun _ => f.chart_tx ..)
      (f.det_ne _) (f.jac_pos _)]
  rfl

omit [SecondAPI] in
lemma bottom_eventually : Tendsto (fun y => tx 0 (f.street y)) (𝓝 x) (𝓝 (tx 0 (f.street x))) :=
  (continuous_const.tx f.street.continuous).continuousAt

/-! ## Putting it together -/

variable [CurvatureAPI] [Static.API] [EdgeAPI] (hk : 2 ≤ k) (hi : k ≤ ∞)
include hk hi

lemma leg (l : Leg k m R d c K) (disk : ∀ {x}, tx 0 x ∈ K → rad x ≤ 10 * R) :
    Leg k (r*m) (r*R) (f.data d) (f.cap c) (f.chart ⁻¹' K) where
  vacuum hp := (f.chart.continuous.continuousAt.eventually (l.vacuum hp)).mono
    fun _ h => f.vacuum hk hi h
  mass := mul_nonneg f.pos.le l.mass
  radius := f.radius l
  inner hx hr := by
    rw [mem_preimage, f.chart_tx] at hx
    have hm := l.inner hx ((f.inner_iff le_rfl).mpr hr)
    filter_upwards [f.street.continuous.continuousAt.eventually hm,
      f.bottom_eventually.eventually (l.vacuum hx)] with y h v
    constructor
    · change c.Ω (f.chart _) = 1
      rw [f.chart_tx]; exact h.1
    · rw [f.slice (v.of_le ((by decide : (1 : ℕ∞ω) ≤ 2).trans hk)) (h.1.trans_ne one_ne_zero)]
      exact f.data_congr h.2
  outer {x} hx hr := by
    rw [mem_preimage, f.chart_tx] at hx
    have hz := f.outer_iff.mpr hr
    have hout : Outer m (f.street x) := ⟨l.mass, l.radius.trans_le hz⟩
    -- Compare both the given cap and the model edge after the change; use
    -- their joint regularity even through Scri to get uniform neighborhoods.
    have ve := EdgeAPI.vacuum_bottom l.radius hout (disk hx)
    have he := f.edge_bottom l hr (edge m R) (.of_forall fun _ => ⟨rfl, rfl⟩)
    filter_upwards [
      f.street.continuous.continuousAt.eventually (l.outer hx hz),
      f.bottom_eventually.eventually (l.vacuum hx), f.bottom_eventually.eventually ve,
      (continuous_const.tx continuous_id').continuousAt.eventually he.eventually_nhds]
      with y h v ve he
    have hh : (f.cap c).Ω (tx 0 y) = c.Ω (tx 0 (f.street y)) :=
      congrArg c.Ω (f.chart_tx ..)
    rw [hh, ← he.self_of_nhds.2]
    constructor
    · exact h.1.trans (congrArg _ (f.chart_tx ..).symm)
    · intro hn
      have e := Cap.physical_congr (he.mono fun _ => And.left) (he.mono fun _ => And.right)
      rw [← sliceData_congr e, f.slice (v.of_le ((by decide : (1 : ℕ∞ω) ≤ 2).trans hk)) hn,
        f.slice (ve.of_le (by decide)) (h.1.symm.trans_ne hn)]
      exact f.data_congr (h.2 hn)

public theorem past {v} (l : Past k m R d c K v) :
    Past k (r*m) (r*R) (f.data d) (f.cap c) (f.chart ⁻¹' K) (f.chart.symm v) where
  toLeg := f.leg hk hi l.toLeg (fun hx => l.bottom.mp hx)
  toPastShape := f.vertex hk hi (by rwa [Homeomorph.apply_symm_apply])
  bottom {x} := by
    rw [mem_preimage, f.chart_tx, l.bottom, f.disk l.toLeg.radius_pos]

public theorem future {α a h} (l : Future k m R d α a c K h) :
    Future k (r*m) (r*R) (f.data d) (α ∘ f.street) a (f.cap c) (f.chart ⁻¹' K)
      (h ∘ f.chart) where
  toLeg := f.leg hk hi l.toLeg (fun hx => (l.bottom.mp hx).1)
  toFutureShape := (f.wall hk hi l.toLeg l.compact).future l.toFutureShape
  bottom {x} := by
    rw [mem_preimage, f.chart_tx, l.bottom, f.disk l.toLeg.radius_pos]
    rfl
  band hlo hhi :=
    (f.street.continuous.continuousAt.eventually (l.band hlo hhi)).mono
      fun _ hy => (congrArg h (f.chart_tx ..)).trans hy
  off_band {x} := by
    rw [mem_preimage, Function.comp_apply, Function.comp_apply, f.chart_tx]
    exact l.off_band
  outer_α hr := l.outer_α (f.outer_iff.mpr hr)

end Refit

/-! ## Zoom as a special case -/

variable {r : ℝ} (R : ℝ)

def plain (hr : 0 < r) : Refit r R where
  pos := hr
  street := {
    toFun x := r⁻¹ • x
    invFun x := r • x
    left_inv := smul_inv_smul₀ hr.ne'
    right_inv := inv_smul_smul₀ hr.ne' }
  cd := contDiff_id.const_smul r⁻¹
  cd_symm := contDiff_id.const_smul r
  shelf _ := .of_forall fun _ => rfl

lemma plain_data (hr : 0 < r) (d : Data) :
    (plain R hr).data d = fun x => (d.h (r⁻¹ • x), r⁻¹ • d.k (r⁻¹ • x)) := by
  funext x
  have he : jacmat (plain R hr).street x = r⁻¹ • (1 : Mat 3 3) := by
    rw [← jacmat_id (z := x)]
    ext i j
    change jacmat (fun z => r⁻¹ • id z) x i j = _
    rw [jacmat_apply, pd_fun_const_smul, Matrix.smul_apply, jacmat_apply]; rfl
  simp only [Refit.data, Data.pullback, pullback, he, pull_smul, pull_one, smul_smul, inv_pow,
    mul_inv_cancel₀ (pow_ne_zero 2 hr.ne'), one_smul]
  rw [sq, mul_inv, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
  rfl

public theorem Refit.data_tail {R : ℝ} (f : Refit r R) (d : Data) {x} (hx : r*R ≤ rad x) :
    f.data d x = (d.h (r⁻¹ • x), r⁻¹ • d.k (r⁻¹ • x)) := by
  refine Eq.trans ?_ (congrFun (plain_data R f.pos d) x)
  have he : f.street =ᶠ[𝓝 x] (plain R f.pos).street := f.shelf hx
  rw [Refit.data, Refit.data, d.pullback_congr_right he]

public theorem makeZoom [SecondAPI] [CurvatureAPI] [Static.API] [EdgeAPI] : Zoom where
  past {k m R d c K v} leg hk hi {r} hr := by
    rw [← plain_data R hr]
    exact ⟨_, _, _, (plain R hr).past ((by decide : (2 : ℕ∞ω) ≤ 3).trans hk) hi leg⟩
  future {k m R d α a c K h} leg hk hi {r} hr := by
    rw [← plain_data R hr]
    exact ⟨_, _, _, (plain R hr).future ((by decide : (2 : ℕ∞ω) ≤ 3).trans hk) hi leg⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Quiet.makeZoom

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet
