module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Curvature
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Curvature.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Polaris.Frames
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen
import Mathlib.Tactic.ScopedNS
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.ODE.Gronwall

/-!
# Curvature in panels

PRS I.C and SB Rb. Formula for the linearized Ricci tensor in frames,
and propagation of vanishing for the residual. On an evolution solution
the contracted Bianchi system is triangular; here we use stereographic
coordinates.

* `Scene.formula`: apply the local calculation (`Chart.formula`) by
  covariance.
* `Triangle.step`: divergence in a null gauge; `Tube.vanish`:
  propagation of vanishing along an interval.
* `propagate`: apply this to residuals.
* `Flat`: in vacuum, use the formula to read all Ricci slots and
  deduce reduced evolution. This passes to vacuum subintervals,
  which lets us identify solutions on a collar by regular ODE
  uniqueness.
* `curvatureAPI`: completes the contract.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Curvature

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Sphere Set Filter Matrix
open scoped ContDiff Topology Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix
open scoped FastInstances.Normed Tempo

open SmoothBranching.Extensions

open Bichar Cyl Coord

variable {P : Panel} {G : Met} {r : Radial} {s y : ℝ} {g : SO}

def area (r : Radial) (s y : ℝ) := (Real.exp (-s) / r.R y)^2

/-- Information at y and nearby for a background solution. -/
structure Scene (P : Panel) (G : Met) (r : Radial) (y : ℝ) : Prop where
  freeze : ∀ᶠ t in 𝓝 y, r.FrozenAt t
  rad : RadialAt r 2 y
  regular : ∀ᶠ t in 𝓝 y, ∀ s g, P.RegularAt 3 (s, t) g
  reads : ∀ᶠ t in 𝓝 y, ∀ s g, P.read G (s, t) g = area r s t • baseMat (r.q t)
  metric : ∀ s g, IsMetricAt 2 G (P.atFrame (s, y) g)

theorem box {S : Box} {i : Bool} (hs : S.Valid) (ht : y < S.top i)
    (hc : y = S.p.c i → S.p.Small i 2) :
    Scene (S.panel i) (met S.g) (S.p.rad i) y where
  freeze := (gt_mem_nhds ht).mono (fun t h => hs.pair.frozen i t h)
  rad := radialAt hs.pair ht
    ((em (y = S.p.c i)).symm.imp (fun h => hs.q_ne h ht) hc)
  regular := (gt_mem_nhds ht).mono (fun _ h _ g => (hs.regular h g).of_le (by decide))
  reads := (gt_mem_nhds ht).mono (fun _ h _ g => (hs.view i h g).eqn)
  metric s g :=
    ⟨contDiffAt_met (hs.g_cd_regular (hs.regular_atFrame le_rfl ht g hc)),
      .of_forall (met_symm S.g), (hs.view i ht g).sliced.det_ne⟩

def factor (r : Radial) (y : ℝ) := (r.R y)⁻¹^2

theorem dfactor (h : r.FrozenAt y) :
    HasDerivAt (factor r) (factor r y * (2 * r.l y)) y := by
  unfold factor
  convert! (h.dR.inv h.R_pos.ne').pow 2 using 1
  norm_num
  field_simp [h.R_pos.ne']

theorem split_area (r : Radial) (s y) :
    (area r s y : ℂ) = Complex.exp (-2 * s) * (factor r y : ℂ) := by
  simp only [area, div_eq_mul_inv, mul_pow, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_exp, Complex.ofReal_neg, neg_mul, ← mul_neg, factor]
  rw [two_mul, Complex.exp_add, sq]

namespace Scene
variable (h : Scene P G r y)
include h

theorem pos (s) : 0 < area r s y :=
  pow_pos (div_pos (Real.exp_pos _) h.freeze.self_of_nhds.R_pos) _

theorem reg (s g) : P.RegularAt 3 (s, y) g := h.regular.self_of_nhds s g

theorem metricMap (s g) : IsMetricAt 2 G (P.map g (center4 (s, y))) := by
  rw [Panel.map_center4]
  exact h.metric s g

theorem chartMetric (s g) :
    IsMetricAt 2 (pullback (P.map g) G) (center4 (s, y)) :=
  (h.metricMap s g).pullback (h.reg s g).map (h.reg s g).det

theorem dl :
    HasDerivAt (fun t => (r.l t : ℂ)) (params r y).dl y :=
  (h.rad.l.differentiableAt (by decide)).hasDerivAt.ofReal_comp

theorem hasArea (s) :
    Has (pack4 s y 0) (fun z => (area r (z 0) (z 1) : ℂ))
      (area r s y) (scaleJet (params r y)) := by
  simp only [split_area, scaleJet, params_l]
  apply (Has.exp 2).product
  have v : ∀ᶠ t in 𝓝 y,
      HasDerivAt (fun a => (factor r a : ℂ)) (factor r t * (2 * (r.l t : ℂ))) t :=
    h.freeze.mono fun _ ht => by
      simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using (dfactor ht).ofReal_comp
  refine Has.axis 1
    (cplx ((h.rad.R.inv h.freeze.self_of_nhds.R_pos.ne').pow 2)) v ?_ (mul_one _).symm rfl
  change HasDerivAt _ _ y
  convert! v.self_of_nhds.mul (h.dl.const_mul 2) using 1
  ring

theorem hasQ (s) :
    Has (pack4 s y 0) (fun z => (r.q (z 1) : ℂ)) 1 (qJet (params r y)) := by
  refine Has.axis (v := fun t => -(r.k t : ℂ)) 1 (cplx h.rad.q)
    (h.freeze.mono fun _ ht => by simpa only [Complex.ofReal_neg] using ht.dq.ofReal_comp)
    ?_ (one_mul _).symm (one_mul _).symm
  rw [one_mul]
  exact (h.rad.k.differentiableAt (by decide)).hasDerivAt.ofReal_comp.neg

end Scene

theorem move {R : Mat 4 4 → ℝ → ℝ → SO → Prop}
    (H : Met) (h : Scene P G r y) (s : ℝ) (g : SO)
    (he : ∀ᶠ t in 𝓝 y, ∀ s g, R (P.read H (s, t) g) s t g) :
    ∀ᶠ z in 𝓝 (center4 (s, y)), ∃ M : Mat 4 4,
      pullback (P.map g) H z = pull M (SO.zoom (tail2 z)) ∧
      R M (z 0) (z 1) (g * SO.r (tail2 z)) := by
  have td : Tendsto (fun z => z 1) (𝓝 (center4 (s, y))) (𝓝 y) :=
    (continuous_apply 1).continuousAt
  filter_upwards [td.eventually h.regular, td.eventually he] with z hz hz'
  exact ⟨_, Panel.pullback_map ((hz _ _).smooth.differentiableAt (by decide)) H, hz' _ _⟩

theorem Scene.chart (h : Scene P G r y) (s g) :
    Chart s y (fun z => area r (z 0) (z 1)) (fun z => r.q (z 1)) (params r y)
      (pullback (P.map g) G) where
  pos := h.pos s
  ha := h.hasArea s
  hq := h.hasQ s
  reads := by
    filter_upwards [move (R := fun M s t _ => M = area r s t • baseMat (r.q t))
      G h s g h.reads] with _ ⟨_, e, rfl⟩
    exact e

theorem symmetry (H : Met) (h : Scene P G r y) (s g)
    (he : ∀ᶠ t in 𝓝 y, ∀ s g, (P.read H (s, t) g).IsSymm) :
    ∀ᶠ x in 𝓝 (P.map g (center4 (s, y))), (H x).IsSymm := by
  have hr : ∀ᶠ t in 𝓝 y, ∀ s g, (H (P.atFrame (s, t) g)).IsSymm := by
    filter_upwards [h.regular, he] with _ hr hs s' g'
    rw [← pull_pull_inv (H _) (hr s' g').det]
    exact (hs s' g').pull _
  rw [Panel.map_center4, ← (h.reg s g).nhds (by decide), eventually_map]
  have td : Tendsto (fun z => z 1) (𝓝 (center4 (s, y))) (𝓝 y) :=
    (continuous_apply 1).continuousAt
  exact (td.eventually hr).mono fun _ hx => hx _ _

theorem real_symm {M : CMat 4 4} (h : M.IsSymm) (b) :
    (realMat b M).IsSymm :=
  IsSymm.ext fun i j => by rw [realMat_apply, realMat_apply, h.apply i j]

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E × F} {v : E × F}

theorem d1 (h : HasDerivAt f v y) : HasDerivAt (fun t => (f t).1) v.1 y := h.fst
theorem d2 (h : HasDerivAt f v y) : HasDerivAt (fun t => (f t).2) v.2 y := h.snd
end

variable {m : ℕ}

theorem curve (h : Scene P G r y) {M : ℝ → State m}
    (hm : ContDiffAt ℝ 2 M y)
    (hd : ∀ᶠ t in 𝓝 y, (deriv M t).1 = du (r.l t) (M t)) :
    ∃ v w, Curve (fun t => (M t).1) y v w ∧
      pack (params r y) (M y).1 v w = (M y, (deriv M y).2) := by
  have d := (hm.differentiableAt (by decide)).hasDerivAt
  have d' : HasDerivAt (fun t => (M t).1) (du (r.l y) (M y)) y := by
    rw [← hd.self_of_nhds]
    exact d.fst
  refine ⟨_, _, ⟨hm.fst, fun t => du (r.l t) (M t), ?_, rfl,
    (d1 (d2 d)).prodMk ((d2 (d2 d)).sub (h.dl.smul (d2 d')))⟩, ?_⟩
  · filter_upwards [hd, hm.eventually (by decide)] with _ e cd
    rw [← e]
    exact (cd.differentiableAt (by decide)).hasDerivAt.fst
  · simp only [pack, params_l, du_apply, sub_add_cancel, Prod.mk.eta]
    rw [add_comm ((params r y).dl • _), sub_add_cancel]

/-- Linearized Ricci of an EF-gauge variation in physical Cartesian
coordinates, read back in panel frames. -/
theorem Scene.formula (h : Scene P G r y) {lam : ℂ} {a : A} {F : Profile m} {H : Met}
    (hm : ContDiffAt ℝ 2 F.state y)
    (hd : ∀ᶠ t in 𝓝 y, (deriv F.state t).1 = du (r.l t) (F.state t))
    (he : ∀ᶠ t in 𝓝 y, ∀ s g, P.read H (s, t) g =
      area r s t • realMat a (Complex.exp (-lam * s) • Polar.eval (r.q t) g (F.state t).1))
    (s g) (hc : ContDiffAt ℝ 2 H (P.atFrame (s, y) g)) :
    P.read (linRic G H) (s, y) g =
      realMat a (Complex.exp (-lam * s) • Source.eval g (curvature r lam F y)) := by
  have hs := symmetry H h s g (he.mono fun _ e s' g' => by
    rw [e, Polar.eval_apply]
    exact (real_symm ((Source.symm _ _).smul _) _).smul _)
  have reg := h.reg s g
  rw [← Panel.map_center4] at hc
  have cd := contDiffAt_pullback hc reg.map
  obtain ⟨_, _, hu, hu'⟩ := curve h hm hd
  rw [← Panel.pullback_center4, ← (h.metricMap s g).linRic_pullback hc hs reg.map reg.det,
    (h.chartMetric s g).linRic_eq cd, curvature, ← hu']
  · apply (h.chart s g).formula hu (h.chartMetric s g).contDiffAt cd
    filter_upwards [move (R := fun M s t g =>
      M = area r s t • realMat a (Complex.exp (-lam * s) •
        Polar.eval (r.q t) g (F.state t).1)) H h s g he] with _ ⟨_, e, rfl⟩
    exact e
  · exact (reg.map.continuousAt.eventually hs).mono fun _ sym => sym.pull _

/-! ## Propagation: local coordinate calculation

Write `H` for a symmetric divergence-free tensor. Suppose *only*
components involving at least one s are allowed to be nonzero (`Arrow`).
In null gauge we have

  ∂y H(s, y) = c · H(s, y)
  ∂y H(s, A) = c' · H(s, A)    if H(s, y) = 0
  ∂y H(s, s) = c' · H(s, s)    if all off-diagonal components are zero.

Here H(i, j) indicates components; we only need continuity of the
coefficients. To see this from div H = 0, in the equation indexed by j:

* The derivative term selects ∂y H(s, j) when column j has support
  in row s.
* Connection on the first index couples to H(s, j) only.
* The last term is −1/2 times the contraction of ∂j G and H, raising
  both indices. Except for coupling to H(s, y), this vanishes by
  the shape of H and the null gauge.
-/

structure Arrow (h : Mat 4 4) : Prop where
  symm : h.IsSymm
  zero : ∀ {i j}, i ≠ 0 → j ≠ 0 → h i j = 0

namespace Triangle
open scoped TensorRing.Gen

theorem decompose {h : Mat 4 4} (ha : Arrow h) :
    ∃ w : V 4, w 1 = h 0 1 ∧ ∀ b k, h b k =
      (if b = 0 then 1 else 0) * w k + (if k = 0 then 1 else 0) * w b := by
  refine ⟨fun i => if i = 0 then h 0 0 / 2 else h 0 i, ite_eq_right one_ne_zero, fun b k => ?_⟩
  by_cases hb : b = 0
  · by_cases hk : k = 0 <;> simp [hb, hk]
  · by_cases hk : k = 0
    · simpa [hb, hk] using ha.symm.apply 0 b
    · simp [hb, hk, ha.zero hb hk]

variable {H : Met} {x : V 4}

def last (G H : Met) (x : V 4) (j : Fin 4) :=
  ∑ a, ∑ b, ∑ k, (G x)⁻¹ a b * christ G x k a j * H x b k

theorem last_contract (hg : IsMetricAt 2 G x) (hs : (H x).IsSymm) (j) :
    last G H x j =
      2⁻¹ * ∑ a, ∑ b, ∑ k, ∑ d,
        (G x)⁻¹ a b * (G x)⁻¹ k d * pd j G x a d * H x b k := by
  have dg i a b : pd i G x b a = pd i G x a b :=
    (pd_symm hg.eventually_isSymm i).apply a b
  unfold last christ
  tensor_ring! [dg, hs.apply, hg.isSymm.inv.apply]

structure Null (G : Met) (x : V 4) : Prop extends IsMetricAt 2 G x where
  ne : (G x)⁻¹ 1 0 ≠ 0
  row : ∀ a, (G x)⁻¹ a 0 = (G x)⁻¹ 1 0 * (if a = 1 then 1 else 0)
  gauge : ∀ᶠ z in 𝓝 x, ∀ a : Fin 4, a ≠ 0 → G z 1 a = 0

theorem pd_zero (hd : DifferentiableAt ℝ G x)
    {a b} (h : ∀ᶠ z in 𝓝 x, G z a b = 0) (j) : pd j G x a b = 0 := by
  change (fun z => G z a b) =ᶠ[𝓝 x] fun _ => 0 at h
  rw [← pd_matrix_elem hd, h.pd_eq, pd_const]

theorem Null.last_eq (h : Null G x) (ha : Arrow (H x)) (j) :
    last G H x j = (G x)⁻¹ 1 0 ^ 2 * pd j G x 1 0 * H x 0 1 := by
  have dg d : pd j G x 1 d = pd j G x 1 0 * (if d = 0 then 1 else 0) := by
    by_cases hd : d = 0
    · simp [hd]
    · rw [ite_eq_right hd, mul_zero]
      exact pd_zero (h.contDiffAt.differentiableAt (by decide))
        (h.gauge.mono fun _ e => e d hd) j
  obtain ⟨w, hw, e⟩ := decompose ha
  calc
    _ = ∑ a, ∑ k, ∑ d, (G x)⁻¹ a 0 * (G x)⁻¹ k d * pd j G x a d * w k := by
      rw [last_contract h.toIsMetricAt ha.symm]
      simp only [e]
      tensor_ring! [h.isSymm.inv.apply, (pd_symm h.eventually_isSymm j).apply]
    _ = (G x)⁻¹ 1 0 * ∑ k, ∑ d, (G x)⁻¹ k d * pd j G x 1 d * w k := by
      conv_lhs => arg 2; ext a; rw [h.row a]
      tensor_ring
    _ = (G x)⁻¹ 1 0 * pd j G x 1 0 * ∑ k, (G x)⁻¹ k 0 * w k := by
      conv_lhs => arg 2; arg 2; ext; arg 2; ext d; rw [dg d]
      tensor_ring
    _ = _ := by
      conv_lhs => arg 2; arg 2; ext k; rw [h.row k]
      rw [← hw]
      tensor_ring

def coef (G : Met) (j : Fin 4) (x : V 4) :=
  ((∑ a, ∑ b, (G x)⁻¹ a b * christ G x 0 a b) +
    if j = 1 then (G x)⁻¹ 1 0 ^ 2 * pd j G x 1 0 else 0) / (G x)⁻¹ 1 0

theorem step (h : Null G x) (ha : Arrow (H x))
    (hd : DifferentiableAt ℝ H x) (hz : Coord.div G H x = 0)
    (j : Fin 4) (hy : j ≠ 1 → H x 0 1 = 0)
    (he : ∀ᶠ z in 𝓝 x, ∀ b, b ≠ 0 → H z b j = 0) :
    pd 1 H x 0 j = coef G j x * H x 0 j := by
  have row₀ b : H x b j = (if b = 0 then 1 else 0) * H x 0 j := by
    split
    · subst b; rw [one_mul]
    · rw [zero_mul]; exact he.self_of_nhds b ‹_›
  have row₁ a b : pd a H x b j = (if b = 0 then 1 else 0) * pd a H x 0 j := by
    split
    · subst b; rw [one_mul]
    · rw [zero_mul]
      exact pd_zero hd (he.mono fun _ e => e b ‹_›) a
  have e : Coord.div G H x j =
      (∑ a, (G x)⁻¹ a 0 * pd a H x 0 j) -
        (∑ a, ∑ b, (G x)⁻¹ a b * christ G x 0 a b) * H x 0 j -
        last G H x j := by
    unfold Coord.div nabla last
    conv_lhs =>
      arg 2; ext a; arg 2; ext b; rw [row₁ a b]; arg 2; arg 2; arg 2; ext l; rw [row₀ l]
    tensor_ring!
  have d : (∑ a, (G x)⁻¹ a 0 * pd a H x 0 j) = (G x)⁻¹ 1 0 * pd 1 H x 0 j := by
    conv_lhs => arg 2; ext a; rw [h.row a]
    tensor_ring
  rw [d, h.last_eq ha, hz, Pi.zero_apply] at e
  rw [coef, div_mul_eq_mul_div, eq_div_iff h.ne]
  split
  · subst j; linear_combination -e
  · rw [hy ‹_›] at e
    linear_combination -e

theorem continuousAt_coef (h : Null G x) (j) : ContinuousAt (coef G j) x := by
  have i := (h.contDiffAt.continuousAt.matrix_inv h.det_ne).matrix_elem
  have c := continuousAt_pi.mp (h.christ_contDiffAt (s := 1) le_rfl).continuousAt 0
  refine ContinuousAt.div (ContinuousAt.add ?_ ?_) (i 1 0) h.ne
  · exact tendsto_finsetSum _ (fun a _ => tendsto_finsetSum _ (fun b _ =>
      (i a b).mul (continuousAt_pi.mp (continuousAt_pi.mp c a) b)))
  · split
    · exact ((i _ _).pow 2).mul ((diff_pd h.contDiffAt _).continuousAt.matrix_elem _ _)
    · exact continuousAt_const

end Triangle

theorem unique_zero {J : Set ℝ} (ho : IsOpen J) (hj : IsPreconnected J)
    {f c : ℝ → ℝ} {u : ℝ} (hu : u ∈ J) (hf : f u = 0)
    (hc : ∀ t ∈ J, ContinuousAt c t)
    (hd : ∀ t ∈ J, HasDerivAt f (c t * f t) t) (hy : y ∈ J) : f y = 0 := by
  have cc : ContinuousOn c J := fun t ht => (hc t ht).continuousWithinAt
  have dg t (ht : t ∈ J) :
      HasDerivAt (fun v => Real.exp (-(∫ w in u..v, c w)) * f v) 0 t := by
    have h := intervalIntegral.integral_hasDerivAt_right
      (cc.mono (hj.ordConnected.uIcc_subset hu ht)).intervalIntegrable
      (cc.stronglyMeasurableAtFilter ho t ht) (hc t ht)
    convert! h.neg.exp.mul (hd t ht) using 1
    ring
  have e := ho.is_const_of_deriv_eq_zero hj
    (fun _ ht => (dg _ ht).differentiableAt.differentiableWithinAt)
    (fun _ ht => (dg _ ht).deriv) hy hu
  simpa [hf] using e

/-! ## Propagation on a panel -/

theorem Scene.null (h : Scene P G r y) (s g) :
    Triangle.Null (pullback (P.map g) G) (pack4 s y 0) := by
  have c := h.chart s g
  refine ⟨h.chartMetric s g, ?_, ?_, ?_⟩
  · rw [c.center, inv_scaled c.pos.ne', inv_baseMat, Matrix.smul_apply, smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero c.pos.ne') (neg_ne_zero.mpr one_ne_zero)
  · intro a
    rw [c.center, inv_scaled c.pos.ne', inv_baseMat, Matrix.smul_apply, smul_eq_mul]
    by_cases ha : a = 1
    · subst a; rw [ite_eq_left rfl, mul_one]; rfl
    · rw [ite_eq_right ha, mul_zero]
      apply mul_eq_zero_of_right
      induction a using ef_cases
      · rfl
      · contradiction
      · rfl
  · filter_upwards [c.reads] with _ e a ha
    rw [e, pull_zoom, Matrix.smul_apply, smul_eq_mul]
    apply mul_eq_zero_of_right
    apply mul_eq_zero_of_right
    induction a using ef_cases
    · contradiction
    · rfl
    · rfl

structure Tube (P : Panel) (G H : Met) (r : Radial) (J : Set ℝ) (c u : ℝ) : Prop where
  isOpen : IsOpen J
  connected : IsPreconnected J
  scene : ∀ {y}, y ∈ J → Scene P G r y
  regular : ∀ {y}, y ∈ J → ∀ s g, ContDiffAt ℝ 1 H (P.atFrame (s, y) g)
  conserved : ∀ {y}, y ∈ J → ∀ s g, Coord.div G H (P.atFrame (s, y) g) = 0
  off : ∀ {y}, y ∈ J → y ≠ c → ∀ s g, Arrow (P.read H (s, y) g)
  mem : u ∈ J
  zero : ∀ s g, H (P.atFrame (s, u) g) = 0

namespace Tube

variable {H : Met} {J : Set ℝ} {c u : ℝ} (h : Tube P G H r J c u)
include h

theorem cd (hy : y ∈ J) (s g) : ContDiffAt ℝ 1 H (P.map g (center4 (s, y))) := by
  rw [Panel.map_center4]; exact h.regular hy s g

theorem diff (hy : y ∈ J) (s g) :
    DifferentiableAt ℝ (pullback (P.map g) H) (center4 (s, y)) :=
  (contDiffAt_pullback (h.cd hy s g)
    (((h.scene hy).reg s g).map.of_le (by decide))).differentiableAt (by decide)

theorem div_chart (hy : y ∈ J) (s g) :
    Coord.div (pullback (P.map g) G) (pullback (P.map g) H) (center4 (s, y)) = 0 := by
  let := makeCurvatureAPI
  have reg := (h.scene hy).reg s g
  rw [((h.scene hy).metricMap s g |>.of_le (s := 1) (by decide)).div_pullback
      (reg.map.of_le (by decide)) reg.det (h.cd hy s g),
    Panel.map_center4, h.conserved hy, mulVec_zero]

theorem radial (hy : y ∈ J) (s g) :
    HasDerivAt (fun t => P.read H (s, t) g)
      (pd 1 (pullback (P.map g) H) (center4 (s, y))) y := by
  simp only [← Panel.pullback_center4]
  exact along_y (h.diff hy s g)

theorem arrow (hy : y ∈ J) (s g) : Arrow (P.read H (s, y) g) := by
  by_cases hn : y ≠ c
  · exact h.off hy hn s g
  push Not at hn
  have f : ∀ᶠ t in 𝓝[≠] y, Arrow (P.read H (s, t) g) := by
    subst c
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (h.isOpen.mem_nhds hy)]
      with _ ne ht
    exact h.off ht ne s g
  have d := (h.radial hy s g).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := {y}ᶜ))
  constructor
  · exact (isClosed_eq continuous_id.matrix_transpose continuous_id).mem_of_tendsto d
      (f.mono fun _ a => a.symm)
  · intro i j hi hj
    exact (isClosed_eq (entry i j).continuous continuous_const).mem_of_tendsto d
      (f.mono fun _ a => a.zero hi hj)

theorem step (j : Fin 4)
    (hy' : j ≠ 1 → ∀ {t}, t ∈ J → ∀ s g, P.read H (s, t) g 0 1 = 0)
    (hc : ∀ {t}, t ∈ J → ∀ s g b, b ≠ 0 → P.read H (s, t) g b j = 0)
    (hy : y ∈ J) (s g) : P.read H (s, y) g 0 j = 0 := by
  refine unique_zero (f := fun t => P.read H (s, t) g 0 j)
    (c := fun t => Triangle.coef (pullback (P.map g) G) j (center4 (s, t)))
    h.isOpen h.connected h.mem ?_ ?_ ?_ hy
  · rw [Panel.read, h.zero, zero_pull]; rfl
  · intro t ht
    have ct : ContinuousAt (fun v => center4 (s, v)) t :=
      (contDiff_center4 (k := 1)).continuous.continuousAt.comp
        (continuousAt_const.prodMk_nhds continuousAt_id)
    exact (Triangle.continuousAt_coef ((h.scene ht).null s g) j).comp
      (f := fun v => center4 (s, v)) ct
  · intro t ht
    have a := h.arrow ht s g
    rw [← Panel.pullback_center4] at a
    have e := Triangle.step (x := center4 (s, t))
      ((h.scene ht).null s g) a (h.diff ht s g) (h.div_chart ht s g)
      j (fun hj => by rw [Panel.pullback_center4]; exact hy' hj ht s g)
      (by
        filter_upwards [move (R := fun M _ _ _ => ∀ b, b ≠ 0 → M b j = 0) H (h.scene ht)
          s g ((eventually_mem_set.mpr (h.isOpen.mem_nhds ht)).mono fun _ h' => hc h')]
          with _ ⟨_, e, he⟩ b hb
        rw [e, pull_zoom, he b hb, mul_zero])
    rw [Panel.pullback_center4] at e
    rw [← e]
    exact (entry 0 j).hasFDerivAt.comp_hasDerivAt t (h.radial ht s g)

theorem vanish (hy : y ∈ J) (s g) : H (P.atFrame (s, y) g) = 0 := by
  have yslot {t} (ht : t ∈ J) := h.step 1 (by simp)
    (fun h' _ _ _ hb => (h.arrow h' _ _).zero hb one_ne_zero) ht
  have aslot {j} (hj : j ≠ 0) {t} (ht : t ∈ J) := h.step j (fun _ => yslot)
    (fun h' _ _ _ hb => (h.arrow h' _ _).zero hb hj) ht
  have col {t} (ht : t ∈ J) (v k b) (hb : b ≠ 0) : P.read H (v, t) k b 0 = 0 :=
    ((h.arrow ht v k).symm.apply 0 b).trans (aslot hb ht v k)
  have e : P.read H (s, y) g = 0 := by
    ext i j
    rcases eq_or_ne i 0 with rfl | hi <;> rcases eq_or_ne j 0 with rfl | hj
    · exact h.step 0 (fun _ => yslot) col hy s g
    · exact aslot hj hy s g
    · exact col hy s g _ hi
    · exact (h.arrow hy s g).zero hi hj
  unfold Panel.read at e
  rw [← pull_pull_inv (H _) ((h.scene hy).reg s g).det, e, zero_pull]

end Tube

/-! ## Application to residuals -/

variable {T : Met} {x : V 4}

def reverse (g t : Mat 4 4) := t - ((g⁻¹ * t).trace / 2) • g

theorem reverse_pull (g t : Mat 4 4) {M : Mat 4 4} (h : M.det ≠ 0) :
    pull (reverse g t) M = reverse (pull g M) (pull t M) := by
  have e : ((pull g M)⁻¹ * pull t M).trace = (g⁻¹ * t).trace := by
    rw [show pull t M = Mᵀ * t * M from rfl,
      ← Matrix.mul_assoc, trace_mul_cycle, ← Matrix.mul_assoc, push_inv_pull g h]
  rw [reverse, sub_pull, smul_pull, reverse, e]

theorem reverse_zero {g t : Mat 4 4} (h : g.det ≠ 0) :
    reverse g t = 0 ↔ t = 0 := by
  constructor
  · intro e
    have f := congrArg (fun m => (g⁻¹ * m).trace) e
    simp only [reverse, Matrix.mul_sub, Matrix.mul_smul, mat_inv_mul h,
      trace_sub, trace_smul, trace_one, Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul,
      Matrix.mul_zero, trace_zero] at f
    have z : (g⁻¹ * t).trace = 0 := by linear_combination -f
    rwa [reverse, z, zero_div, zero_smul, sub_zero] at e
  · rintro rfl; simp [reverse]

theorem reverse_smul (g t : Mat 4 4) {a : ℝ} (h : a ≠ 0) (hi : (a • g)⁻¹ = a⁻¹ • g⁻¹) :
    reverse (a • g) t = reverse g t := by
  rw [reverse, reverse, hi, Matrix.smul_mul, trace_smul, smul_eq_mul, mul_div_assoc,
    mul_comm a⁻¹, mul_smul, inv_smul_smul₀ h]

theorem cd_traceRev (hg : IsMetricAt 2 G x) (ht : ContDiffAt ℝ 1 T x) :
    ContDiffAt ℝ 1 (traceRev G T) x := by
  have h := (hg.of_le (s := 1) (by decide)).contDiffAt
  have i := (h.matrix_inv hg.det_ne).matrix_mul ht
  exact ht.sub (((traceLinearMap I ℝ ℝ).toContinuousLinearMap.contDiff.contDiffAt.comp x
    i).div_const 2 |>.smul h)

theorem trace_baseMat (q : ℝ) (t : Mat 4 4) :
    ((baseMat q)⁻¹ * t).trace =
      (-t 1 0) + (-t 0 1 + (-2*q) * t 1 1) + t 2 2 + t 3 3 := by
  rw [inv_baseMat]
  simp only [trace, diag_apply, mul_apply, Fin.sum_univ_four]
  change
    (0*_ + -1*_ + 0*_ + 0*_) + (-1*_ + (-2*q)*_ + 0*_ + 0*_) +
      (0*_ + 0*_ + 1*_ + 0*_) + (0*_ + 0*_ + 0*_ + 1*_) = _
  simp

theorem arrow_reverse (q : ℝ) {t : Mat 4 4} (u : ℝ) (hs : t.IsSymm)
    (hy : ∀ i, t 1 i = 0) (ha : ∀ i j : A, t i.succ.succ j.succ.succ = if i = j then u else 0) :
    Arrow (reverse (baseMat q) t) := by
  have h₂ : t 2 2 = u := (ha 0 0).trans (ite_eq_left rfl)
  have h₃ : t 3 3 = u := (ha 1 1).trans (ite_eq_left rfl)
  have tr : ((baseMat q)⁻¹ * t).trace / 2 = u := by
    rw [trace_baseMat, h₂, h₃, hs.apply 1 0, hy, hy]
    simp
  rw [reverse, tr]
  refine ⟨hs.sub ((lorentz_baseMat q).isSymm.smul _), ?_⟩
  intro i j hi hj
  rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_eq_zero]
  cases i using ef_cases <;> cases j using ef_cases <;> try contradiction
  · exact (hy _).trans (mul_zero _).symm
  · exact (hy _).trans (mul_zero _).symm
  · exact (hs.apply 1 _).trans ((hy _).trans (mul_zero _).symm)
  · rename_i i j
    rw [ha]
    change _ = u * (1 : Mat 2 2) i j
    simp [one_apply]

def SlotsZero (g : SO) (M : Mat 4 4) : Prop :=
  ∃ (m : ℕ) (t : Source m) (a : Fin 2) (c : ℂ),
    M = realMat a (c • Source.eval g t) ∧ t.1 = 0 ∧ t.2.2 = 0

theorem of_source {M} (h : SlotsZero g M) (q) :
    Arrow (reverse (baseMat q) M) := by
  obtain ⟨m, t, a, c, rfl, h₁, h₂⟩ := h
  refine arrow_reverse q (part a (c * (Data.eval g t.2.1).1))
    (real_symm ((t.symm g).smul _) _) ?_ ?_
  · intro i
    rw [realMat_apply, Matrix.smul_apply, Source.eval_apply, h₁, map_zero]
    suffices ∀ x y, join (0, x, y) 1 i = 0 by rw [this, smul_zero, map_zero]
    cases i using ef_cases <;> exact fun _ _ => rfl
  · intro i j
    have w : (0 : TF m) g = 0 := by simp
    rw [realMat_apply, Matrix.smul_apply, Source.eval_apply, h₂, w, join_aa]
    change part a (c * (0 + (Data.eval g t.2.1).1 * (1 : CMat 2 2) i j)) = _
    simp [one_apply, mul_ite, apply_ite (part a)]

theorem Scene.arrow (h : Scene P G r y) (he : SlotsZero g (P.read T (s, y) g)) :
    Arrow (P.read (traceRev G T) (s, y) g) := by
  change Arrow (pull (reverse _ _) _)
  rw [reverse_pull _ _ (h.reg s g).det]
  change Arrow (reverse (P.read G (s, y) g) (P.read T (s, y) g))
  have hp := (h.pos s).ne'
  rw [h.reads.self_of_nhds, reverse_smul _ _ hp (inv_scaled hp _)]
  exact of_source he _

theorem propagate {S : Box} (hs : S.Valid) {i : Bool} {J : Set ℝ}
    (ho : IsOpen J) (hj : IsPreconnected J) (ht : J ⊆ Iio (S.top i))
    (hc : S.p.c i ∈ J → S.p.Small i 2)
    (hr : ∀ x ∈ S.Domain i J, ContDiffAt ℝ 1 T x)
    (hd : ∀ x ∈ S.Domain i J, Conserved (met S.g) T x)
    (he : ∀ y ∈ J, y ≠ S.p.c i → ∀ s g, SlotsZero g ((S.panel i).read T (s, y) g))
    (hy : y ∈ J) (hz : ∀ s g, T ((S.panel i).atFrame (s, y) g) = 0) :
    ∀ x ∈ S.Domain i J, T x = 0 := by
  have bg {t} (h : t ∈ J) := box hs (ht h) (fun e => hc (e ▸ h))
  have tube : Tube (S.panel i) (met S.g) (traceRev (met S.g) T) (S.p.rad i) J (S.p.c i) y :=
    ⟨ho, hj, bg,
      fun h _ _ => cd_traceRev ((bg h).metric ..) (hr _ ⟨_, h, _, rfl⟩),
      fun h _ _ => hd _ ⟨_, h, _, rfl⟩,
      fun h ne s g => (bg h).arrow (he _ h ne s g), hy,
      fun s g => (reverse_zero ((bg hy).metric s g).det_ne).mpr (hz s g)⟩
  rintro _ ⟨⟨s, t⟩, h, g, rfl⟩
  exact (reverse_zero ((bg h).metric s g).det_ne).mp (tube.vanish h s g)

/-! ## Identification on a vacuum collar -/

namespace Flat
open Polaris

variable {p : Pair} {i : Bool} {lam : ℂ} {M : ℝ → State m}

structure Belt (p : Pair) (i : Bool) (y : ℝ) : Prop where
  pair : p.Valid
  mem : y ∈ belt
  lt : y < p.c i
  flat : ∀ᶠ t in 𝓝 y, (p.rad i).CoreAt t

namespace Belt

variable (h : Belt p i y)
include h

theorem eventually : ∀ᶠ t in 𝓝 y, Belt p i t := by
  filter_upwards [isOpen_Ioo.mem_nhds h.mem, gt_mem_nhds h.lt, h.flat.eventually_nhds]
    with _ ht hl he
  exact ⟨h.pair, ht, hl, he⟩

theorem core : (p.rad i).CoreAt y := h.flat.self_of_nhds

theorem q : (p.rad i).q y = qFlat y := by rw [h.core.q, qFlat]; ring

theorem qne : (p.rad i).q y ≠ 0 := (h.pair.q_neg i y h.lt).ne

theorem yne : y ≠ 0 := (h.mem.2.trans (by norm_num)).ne

theorem top : y < p.Y - p.c (!i) := h.lt.trans (h.pair.c_lt _)

theorem total_zero {F : Force m} (hf : F.state y = 0) (U : Profile m) :
    total (p.rad i) F U y = 0 := by
  rw [total, hf, stress_vacuum _ _ h.core.f, add_zero]

theorem scene : Scene garden (fun _ => eta 4) (p.rad i) y where
  freeze := (gt_mem_nhds h.top).mono fun _ ht => h.pair.frozen i _ ht
  rad := radialAt h.pair h.top (.inl h.qne)
  regular := h.eventually.mono fun _ ht s g =>
    (garden_regular s _ ht.yne g).of_le (by decide)
  reads := h.eventually.mono fun _ ht _ _ => by
    rw [garden_read _ _ ht.yne, ht.q, area, ht.core.R]
  metric _ _ := ⟨contDiffAt_const, .of_forall fun _ => (lorentz_eta 4).isSymm,
    (lorentz_eta 4).det_ne⟩

variable (hm : FlatPatch lam M)
include hm

theorem cd : ContDiffAt ℝ ∞ M y := hm.smooth.contDiffAt (isOpen_Ioo.mem_nhds h.mem)

theorem gradient : (deriv M y).1 = du ((p.rad i).l y) (M y) := by
  have e : (p.rad i).l y = lFlat y := by rw [h.core.l, lFlat, div_neg, neg_div]
  rw [e]
  exact (d1 (((h.cd hm).differentiableAt (by decide)).hasDerivAt)).unique
    (hm.gradient y h.mem)

theorem curvature_zero : curvature (p.rad i) lam (M, 0) y = 0 := by
  obtain ⟨H, -, hH⟩ := hm.patch
  apply Source.ext
  intro g
  have e (a : A) : realMat a (Source.eval g (curvature (p.rad i) lam (M, 0) y)) = 0 := by
    obtain ⟨eqn, ansatz⟩ := hH a
    obtain ⟨hc, -, hz⟩ := eqn _ (atFrame_mem_island h.mem.2 0 g)
    have d := h.scene.formula (lam := lam) (a := a) (F := (M, 0))
      ((h.cd hm).of_le (by decide))
      (h.eventually.mono fun _ ht => ht.gradient hm)
      (h.eventually.mono fun t ht _ _ => by
        rw [area, ht.core.R, ht.q]; exact ansatz t ht.mem _ _)
      0 g (hc.of_le (by decide))
    rw [Panel.read, linRic, hz, zero_pull, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      one_smul] at d
    exact d.symm
  rw [map_zero]
  exact Matrix.ext fun i j => Complex.ext (congrArg (entry i j) (e 0))
    (congrArg (entry i j) (e 1))

theorem reduced (n) :
    ReducedAt (p.rad i) lam n 0 (M, 0) y where
  reg := ⟨(h.cd hm).of_le (WithTop.coe_le_coe.mpr le_top),
    fun _ _ => contDiffAt_const, fun _ _ _ => rfl⟩
  evo _ := by
    apply FullAt.evolution _ (h.gradient hm)
    · intro z _
      simp [vlasov, particle_f_zero h.pair h.top (h.core.f z), gasSource_zero,
        show Function.uncurry (0 : ℝ → ℝ → Gas m) = 0 from rfl]
    · rw [FullAt, h.curvature_zero hm, h.total_zero rfl]

end Belt

theorem vacuum (hp : p.Valid) (hv : ¬p.Live)
    (hm : FlatPatch lam M) (n) (hy : y ∈ Ioo (-4) (p.c i)) :
    ReducedAt (p.rad i) lam n 0 (M, 0) y := by
  refine Belt.reduced ⟨hp, ⟨lt_trans (by norm_num) hy.1,
    hy.2.trans_eq (hp.vacuum hv i).1⟩, hy.2, ?_⟩ hm n
  exact (gt_mem_nhds (hy.2.trans (hp.c_lt _))).mono fun t => (hp.vacuum hv i).2.2 t

theorem zero_ivp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] {a : ℝ} (hy : a < y) {f : ℝ → E} {L : ℝ → E →L[ℂ] E}
    (hc : ContinuousOn L (Icc a y)) (ha : Tendsto f (𝓝[>] a) (𝓝 0))
    (hd : ∀ t ∈ Ioc a y, HasDerivAt f (L t (f t)) t) : f y = 0 := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have h : Tendsto (fun t => ‖f t‖ * Real.exp (K * (y-t))) (𝓝[>] a) (𝓝 0) := by
    simpa only [norm_zero, zero_mul, id_eq] using
      ha.norm.mul ((tendsto_const_nhds (x := K)).mul
        ((tendsto_const_nhds (x := y)).sub (tendsto_id.mono_left nhdsWithin_le_nhds))).rexp
  refine norm_le_zero_iff.mp (ge_of_tendsto h ?_)
  filter_upwards [Ioc_mem_nhdsGT hy] with b hb
  rw [← gronwallBound_ε0]
  have d t (ht : t ∈ Icc b y) := hd t ⟨hb.1.trans_le ht.1, ht.2⟩
  refine norm_le_gronwallBound_of_norm_deriv_right_le
    (fun t ht => (d t ht).continuousAt.continuousWithinAt)
    (fun t ht => (d t (Ico_subset_Icc_self ht)).hasDerivWithinAt) le_rfl ?_ y ⟨hb.2, le_rfl⟩
  intro t ht
  rw [add_zero]
  exact (L t).le_of_opNorm_le (hK _ ⟨hb.1.le.trans ht.1, ht.2.le⟩) _

open ContinuousLinearMap (prodL fst snd inl)

def projD : State m →L[ℂ] TF m := (snd _ _ _).comp (snd _ _ _)

def projUW : State m →L[ℂ] State m :=
  (fst _ _ _).prod (((fst _ _ _).comp (snd _ _ _)).prod 0)

/-- Regular evolution matrix, for zero total source term. -/
def flow (lam : ℂ) (p : Params) : State m →L[ℂ] State m :=
  (du p.l).prod (((evolveW lam p).comp (inl _ _ _)).prod
    ((-p.q)⁻¹ • ((-alpha lam p) • projD + (drive p).comp projUW)))

theorem cprod {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f : Params → E →L[ℂ] F} {g : Params → E →L[ℂ] G} {p : Params}
    (hf : ContinuousAt f p) (hg : ContinuousAt g p) :
    ContinuousAt (fun t => (f t).prod (g t)) p :=
  (prodL ℂ).continuous.continuousAt.comp (hf.prodMk_nhds hg)

theorem continuousAt_flow (lam : ℂ) {p : Params} (h : p.q ≠ 0) :
    ContinuousAt (flow (m := m) lam) p := by
  have q : ContinuousAt Params.q p := continuousAt_fst
  have k : ContinuousAt Params.k p := continuousAt_snd.fst
  have l : ContinuousAt Params.l p := continuousAt_snd.snd.fst
  have a : ContinuousAt (alpha lam) p :=
    ((continuousAt_const.add k).add continuousAt_const).sub (q.mul l)
  have w : ContinuousAt (evolveW (m := m) lam) p :=
    contDiff_evolveW.continuous.continuousAt.comp (continuousAt_const.prodMk_nhds continuousAt_id)
  unfold flow
  refine cprod (contDiff_du.continuous.continuousAt.comp l)
    (cprod (w.clm_comp continuousAt_const) ?_)
  exact (q.neg.inv₀ (neg_ne_zero.mpr h)).smul
    ((a.neg.smul continuousAt_const).add
      (contDiff_drive.continuous.continuousAt.clm_comp continuousAt_const))

variable {n : ℕ} {F : Force m} {U : Profile m}

theorem Belt.derivative (h : Belt p i y) (hn : 1 ≤ n) (hf : F.state y = 0)
    (hr : ReducedAt (p.rad i) lam n F U y) :
    HasDerivAt U.state (flow lam (params (p.rad i) y) (U.state y)) y := by
  have ev := hr.evo h.qne
  have w := ev.dw
  have d := ev.dd
  rw [h.total_zero hf] at w d
  suffices e : deriv U.state y = flow lam (params (p.rad i) y) (U.state y) by
    rw [← e]
    exact (hr.reg.differentiableAt hn).hasDerivAt
  refine Prod.ext ev.du (Prod.ext w ?_)
  exact (eq_inv_smul_iff₀ (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr h.qne))).mpr d

theorem collar (hp : p.Valid) (hn : 1 ≤ n)
    (hm : FlatPatch lam M) (hs : U.Starts (M (-4)))
    (hf : ∀ y ∈ Ioo (-4) (-3.9), F.state y = 0)
    (hr : ∀ y ∈ Ioo (-4) (-3.9), ReducedAt (p.rad i) lam n F U y)
    (hy : y ∈ Ioo (-4) (-3.9)) :
    U.IsAt y (M, 0) ∧ FullAt (p.rad i) lam F U y := by
  have belt {t} (ht : t ∈ Ico (-4) (-3.9)) : Belt p i t :=
    ⟨hp, ⟨lt_of_lt_of_le (by norm_num) ht.1, ht.2.trans (by norm_num)⟩,
      ht.2.trans (lt_trans (by norm_num) (hp.c_lower i)),
      (gt_mem_nhds ht.2).mono fun _ h => hp.core i _ (le_trans h.le (by norm_num))⟩
  have eqAt {t} (ht : t ∈ Ioo (-4) (-3.9)) : U.IsAt t (M, 0) := by
    have b := belt (Ioo_subset_Ico_self ht)
    constructor
    · refine sub_eq_zero.mp (zero_ivp (f := fun x => U.state x - M x)
        (L := fun x => flow lam (params (p.rad i) x)) ht.1 ?_ ?_ ?_)
      · intro x hx
        have h := belt ⟨hx.1, hx.2.trans_lt ht.2⟩
        exact ((continuousAt_flow lam (p := params (p.rad i) x)
          (Complex.ofReal_ne_zero.mpr h.qne)).comp
          (continuousAt_params hp h.top)).continuousWithinAt
      · have h := (belt ⟨le_rfl, hy.1.trans hy.2⟩).cd hm
        rw [← sub_self (M (-4))]
        exact Tendsto.sub hs (h.continuousAt.mono_left nhdsWithin_le_nhds)
      · intro x hx
        have k : x ∈ Ioo (-4) (-3.9) := ⟨hx.1, hx.2.trans_lt ht.2⟩
        have h := belt (Ioo_subset_Ico_self k)
        rw [map_sub]
        exact (h.derivative hn (hf x k) (hr x k)).sub
          (h.derivative hn rfl (h.reduced hm n))
    · intro z hz
      apply (hr t ht).reg.band z hz
      intro e
      have d := Radial.energy_mul ((p.rad i).q t) hz.ne'
      have k := mul_lt_mul_of_pos_right (le_abs_self _ |>.trans_lt e.2) hz
      rw [d, b.core.q] at k
      linarith only [k, ht.2, sq_nonneg (z-1.9), sq_nonneg (t+3.9)]
  refine ⟨eqAt hy, ?_⟩
  have b := belt (Ioo_subset_Ico_self hy)
  have e : ∀ᶠ t in 𝓝 y, U.IsAt t (M, 0) :=
    (eventually_mem_set.mpr (isOpen_Ioo.mem_nhds hy)).mono fun _ h => eqAt h
  rw [FullAt, b.total_zero (hf y hy), curvature_congr _ _ e, b.curvature_zero hm]

end Flat

public theorem curvatureAPI : Spec.CurvatureAPI where
  formula hs _ _ ht hy _ _ _ U _ hm hd he :=
    (box hs ht (fun e => (hy e).elim)).formula (F := U) hm hd he
  propagate hs _ _ ho hj ht hc _ hr hd he _ hy hz :=
    propagate hs ho hj ht hc hr hd he hy hz
  collar hp _ _ _ _ hn _ hm _ _ hs hf hr _ hy := Flat.collar hp hn hm hs hf hr hy
  vacuum hp hv _ _ _ hm _ n _ hy := Flat.vacuum hp hv hm n hy

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Spec.Curvature.curvatureAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Curvature
