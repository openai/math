module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer.Pilot.Glassmaking
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer.Harbor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Canvas.PastLaunchCanvasEmpty
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Seeley.ManSeeley
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer.PulseJump

/-!
# Boosted metric estimates; construction of the pilot

Incident boost: precision of the metric. A potentially large
longitudinal term uses exact Gauss for the modified metric `optic`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer.Pilot

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
section
open SmoothBranching.Extensions Ultra.Extensions Ultra.NearJet.Extensions
open scoped VacuumCollapse.Extensions.Matrix Ultra.Auction
open _root_.Set _root_.Filter Ultra Canvas
open scoped Topology _root_.ContDiff Real _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

/-! ## Quadratic form identities -/

def U (A : Rig) (v t : V 4) := A.dU (angle t) ⬝ᵥ v
def D (A : Rig) (v t : V 4) := A.dD (angle t) ⬝ᵥ v
def S (v t : V 4) := screen (angle t) v

section
variable {t : V 4} (ht : 0 < radius t) (v : V 4)
include ht

lemma transverse : angle t ⬝ᵥ S v t = 0 := by
  rw [S, screen, dotProduct_sub, dotProduct_smul, rad_eq_one.mp (rad_angle ht),
    smul_eq_mul, mul_one, sub_self]

lemma split : bil (eta 4) v v =
    -(v 0 * v 0) + (angle t ⬝ᵥ sp v)^2 + S v t ⬝ᵥ S v t := by
  have e : bil (eta 4) v v = -(v 0 * v 0) + sp v ⬝ᵥ sp v := by
    simpa only [tx_sp] using bil_eta_tx (v 0) (v 0) (sp v) (sp v)
  rw [e]
  simp only [S, screen, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct,
    rad_eq_one.mp (rad_angle ht), dotProduct_comm (sp v) (angle t), smul_eq_mul]
  ring

lemma first {L : Plan} (h : L.C ≠ 0) :
    bil (eta 4) v v = S v t ⬝ᵥ S v t + 2 * D L.first v t * U L.first v t := by
  rw [split ht, U, D, Rig.dU_dot, Rig.dD_dot]
  simp only [Plan.first]
  field_simp
  ring

lemma last (L : Plan) :
    bil (eta 4) v v = S v t ⬝ᵥ S v t + 2 * D L.last v t * U L.last v t -
      (U L.last v t)^2 := by
  rw [split ht, U, D, Rig.dU_dot, Rig.dD_dot]
  simp only [Plan.last, inv_one]
  ring
end

/-- Inverse amplification (small in incident boost). -/
def δ (b : Boost) (t : V 4) := b.α * b.μ / Real.sin (b.x t)
def spread (b : Boost) (t : V 4) := (Real.sinc (b.x t))⁻¹
def J (b : Boost) (n : Nav) (t : V 4) := fderiv ℝ n.shoot (b.ray t)

/-- Radial tangent. -/
def R (b : Boost) (n : Nav) (t : V 4) := J b n t (angle t)
def W (b : Boost) (n : Nav) (v t : V 4) :=
  ((b.N t)⁻¹ * spread b t) • J b n t (S v t)
/-- Regular part of normalized derivative (`column`). -/
def Z (b : Boost) (n : Nav) (v t : V 4) :=
  W b n v t + (δ b t * U b.rig v t) • axis

def ray0 (y : V 3) := tx (rad y) y
def screen0 (b : Boost) (v t : V 4) := spread b t • tx 0 (S v t)

lemma shine (b : Boost) (t) : 0 < Real.sin (b.x t) :=
  Real.sin_pos_of_pos_of_lt_pi (b.range_x t).1 (b.range_x t).2

lemma sinc_pos (b : Boost) (t) : 0 < Real.sinc (b.x t) := by
  rw [Real.sinc_of_ne_zero (b.range_x t).1.ne']
  exact div_pos (shine b t) (b.range_x t).1

lemma ray0_diff {y : V 3} (h : y ≠ 0) (w) :
    fderiv ℝ ray0 y w = tx (dir y ⬝ᵥ w) w := by
  change fderiv ℝ (fun z => tx (rad z) (id z)) y w = _
  rw [fderiv_tx ((contDiffAt_rad h).differentiableAt one_ne_zero)
      differentiableAt_id, fderiv_rad h, fderiv_id]
  rfl

lemma nominal [EmptyAPI] (b : Boost) (v : V 4) {t} (ht : 0 < radius t) :
    bil (emptyMetric (ray0 (b.ray t))) (screen0 b v t) (screen0 b v t) =
      S v t ⬝ᵥ S v t := by
  rw [screen0, bil_smul_left, bil_smul_right, EmptyAPI.bil_eq, tx_zero, sp_tx,
    ray0, sp_tx, b.dir_ray ht, b.rad_ray ht, transverse ht, spread]
  have := sinc_pos b t
  field_simp
  ring

lemma nominal_axis [EmptyAPI] (p : V 4) (θ) :
    bil (emptyMetric p) (out θ) axis = -1 := by
  simp [EmptyAPI.bil_eq, out, axis]

lemma delta_pos {b : Boost} (h : b.Regular) (t) : 0 < δ b t :=
  div_pos (mul_pos h.ang h.mu) (shine b t)

/-- Soft contribution to boosted metric on pair of equal vectors. -/
def soft (A : Mat 4 4) (z r : V 4) (d u : ℝ) :=
  bil A z z - 2*d*u*bil A r axis

lemma prism {A H : Mat 4 4} (s : A.IsSymm)
    (z r w : V 4) (d u a : ℝ) (p : 0 < a)
    (e : z = w + (a*u) • axis)
    (hrr : bil H r r = 0) (hrw : bil H r w = 0) :
    let j := z - (a⁻¹*d) • r
    bil A j j = soft A z r d u +
      bil (a⁻¹^2 • (A-H)) (d • r) (d • r - (2:ℝ) • (a • w)) := by
  dsimp only [soft]
  rw [bil_sub_left, bil_sub_right, bil_sub_right]
  simp only [smul_bil, bil_sub_right, bil_smul_left, bil_smul_right, sub_bil, hrr, hrw]
  rw [bil_comm s z r, show bil A r z = bil A r w + a*u*bil A r axis by
    rw [e, bil_add_right, bil_smul_right]]
  field_simp
  ring

variable [Request] [Design]
section
variable [Moment]
  {b : Boost} {n : Nav} {t p : V 4} (h : b.Bridge n t p)
  (scale : b.α^2*b.μ = m)
include h scale

lemma column (v : V 4) :
    (b.stretch p)⁻¹ • (jacmat (b.world n) (b.cast t) *ᵥ v) =
      Z b n v t - ((δ b t)⁻¹ * D b.rig v t) • R b n t := by
  have hp := h.regular.ang
  have hm := h.regular.mu
  have hs := shine b t
  have si (z) : (b.stretch p)⁻¹ * (-b.speed t * z) = -((δ b t)⁻¹*z) := by
    rw [Boost.stretch, h.radius_eq, Boost.speed, δ]
    field_simp
  have sa : (b.stretch p)⁻¹ * (b.x t * (b.α / b.N t)) =
      (b.N t)⁻¹ * spread b t := by
    rw [Boost.stretch, h.radius_eq, spread, Real.sinc_of_ne_zero (b.range_x t).1.ne', inv_div]
    field_simp
  have st (z) : (b.stretch p)⁻¹ • tx (m*z) (0 : V 3) = (δ b t*z) • axis := by
    rw [axis, ← tx_smul, ← tx_smul, smul_zero, smul_zero, Boost.stretch, h.radius_eq,
      δ, ← scale]
    congr 1
    field_simp
  rw [h.jac_world, jacmat_mulVec, map_add, map_smul, map_smul, smul_add, smul_add, st,
    smul_smul, si, smul_smul, sa, neg_smul]
  simp only [Z, R, W, U, D, J, S]
  abel

lemma boosted (g : Rep) (v : V 4) :
    bil (b.atTag (b.boost n g) t) v v =
      let j := Z b n v t - ((δ b t)⁻¹ * D b.rig v t) • R b n t
      bil (g p) j j := by
  dsimp only
  rw [Boost.atTag, h.boost_eq, smul_bil, bil_pull, ← column h scale, bil_smul_left, bil_smul_right]
  ring
end

/-! ## Incident: soft component through errors of positive M-power

Triangulate with explicit empty-model expression, allowing RP losses.
Use `PairAt` at rate=M^.001 against empty model.
-/

variable [Scene] [Sparse]

attribute [local price_def] r0 eps

lemma jet_radius (L : Plan) (y : Hy ℝ) : AllJetAt RP 1 L.inc.toRadius y := by
  obtain ⟨x, _, n⟩ := isCompact_Icc.exists_near
    (.of_forall (Ioo_subset_Icc_self (L.inc.range_toRadius y)))
  have val : ‖L.inc.toRadius y‖ ≲[RP] 1 := by price [bounded_of_near n]
  intro k
  induction k with
  | zero => exact JetAt.of_order_zero (.of_forall L.inc.cd_toRadius.contDiffAt) val
  | succ k ih =>
    have s := ih.comp_left (JetAt.of_near Real.contDiff_sin.contDiffAt n) (.const _)
    have d : JetAt RP k 1 (fun z => -(Real.sin (L.inc.toRadius z)^2 / r0)) y := by
      rw [show (fun _ : UIdx => fun z => -(Real.sin (L.inc.toRadius z)^2 / r0)) =
        (fun _ : UIdx => fun z => -(Real.sin (L.inc.toRadius z)^2 * r0⁻¹)) by simp [div_eq_mul_inv]]
      jprice [s, same_r0]
    exact JetAt.of_hasFDerivAt (d.map (ContinuousLinearMap.smulRightL ℝ ℝ ℝ
      (.id _ _))) val (.of_forall (.of_forall (fun z => (L.inc.deriv_toRadius z).hasFDerivAt)))

abbrev rate [Moment] := M ^ (0.001 : ℝ)

structure View (L : Plan) (t : Hy (V 4)) (z : V 4) extends IncidentTag t z where
  level : ℕ
  ok : L.Ok level

section
omit [Request] [Design] [Scene] [Sparse]
variable {t : V 4} (h : 0 < radius t) (A : Rig) (v : V 4) {k : ℕ∞ω}
include h
lemma cd_S : ContDiffAt ℝ k (S v) t :=
  Rig.cd_screen (cd_angle h) contDiffAt_const
lemma cd_U : ContDiffAt ℝ k (U A v) t :=
  (then_cd (cd_angle h) A.cd_dU.contDiffAt).dotProduct contDiffAt_const
lemma cd_D : ContDiffAt ℝ k (D A v) t :=
  (then_cd (cd_angle h) A.cd_dD.contDiffAt).dotProduct contDiffAt_const
end

lemma save {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] {f : Hy (E → F)} {x : Hy E}
    (p : AllJetAt RP rate f x) : AllJetAt P r0 f x :=
  fun k => ⟨(p k).cd, by price [(p k).bound, tiny_M, same_r0]⟩

namespace View
variable {L : Plan} {t : Hy (V 4)} {z : V 4} (h : View L t z)
  (v : V 4)
include h

lemma xjet : AllJetAt RP 1 L.inc.x t :=
  (AllJetAt.of_near (cd_depth h.pos₀) h.near).comp_left (jet_radius L _)

lemma limit : ∃ x ∈ Icc 0 (π/2), Near (𝓝 x) (L.inc.x t) :=
  isCompact_Icc.exists_near ((h.range_inc h.ok).mono (fun hx =>
    ⟨(L.inc.range_x t).1.le, hx.2⟩))

lemma stretch : AllJetAt RP 1 (fun y => Real.sin (L.inc.x y)) t := by
  obtain ⟨_, _, n⟩ := h.limit
  exact h.xjet.comp_left (.of_near Real.contDiff_sin.contDiffAt n)

lemma spreads : AllJetAt RP 1 (spread L.inc) t := by
  obtain ⟨x, hx, n⟩ := h.limit
  have p : Real.sinc x ≠ 0 := by
    rcases eq_or_lt_of_le hx.1 with e|p
    · rw [← e, Real.sinc_zero]; exact one_ne_zero
    rw [Real.sinc_of_ne_zero p.ne']
    exact (div_pos (Real.sin_pos_of_pos_of_lt_pi p
      (hx.2.trans_lt (by linarith [Real.pi_pos]))) p).ne'
  exact h.xjet.comp_left (.of_near (cd_sinc.contDiffAt.inv p) n)

lemma tiny : AllJetAt RP rate (δ L.inc) t := by
  have l := (h.range_inc h.ok).mono (fun hx => hx.1)
  have r : AllJetAt RP rate
      (fun y => (√eps*r0) * (L.inc.x y)⁻¹ * spread L.inc y) t := by
    jprice [h.xjet, l, h.spreads, same_r0, tiny_eps, tiny_M, same_M]
  refine r.congr (.of_forall (.of_forall fun y => ?_))
  change √eps*r0 / Real.sin (L.inc.x y) = _
  have p := (L.inc.range_x y).1
  dsimp only
  rw [spread, Real.sinc_of_ne_zero p.ne', inv_div, ← mul_div_assoc]
  rw [mul_assoc _ (_⁻¹), inv_mul_cancel₀ p.ne', mul_one]

lemma shortfall : AllJetAt RP rate (fun y => (L.inc.N y)⁻¹ - 1) t := by
  have a : AllJetAt RP 1 L.first.L t :=
    .of_near (L.first.cd_L h.pos₀) h.near
  have n : AllJetAt RP 1 (fun y => (L.inc.N y)⁻¹) t :=
    fun _ => jet_of_near ((h.jet_N_inc L).inv one_ne_zero)
  have r : AllJetAt RP rate
      (fun y => -(L.inc.N y)⁻¹ * (√eps * L.first.L y)) t := by
    jprice [a, n, tiny_eps, tiny_M, same_M]
  refine r.congr ?_
  have j := h.jet_N_inc (k := 0) L
  filter_upwards [j.cd, j.near.ev (eventually_ne_nhds one_ne_zero)] with _ cd p
  filter_upwards [cd.continuousAt.eventually_ne p] with y p
  rw [show √eps * L.first.L y = L.inc.N y - 1 from (add_sub_cancel_left _ _).symm,
    mul_sub, neg_mul, inv_mul_cancel₀ p]
  ring

section
omit [Sparse]

omit [Request] [Design] [Scene] in
lemma angle_cost : AllJetAt .base 1 angle t := .of_near (cd_angle h.pos₀) h.near
omit [Request] [Design] [Scene] in
lemma sideways : AllJetAt .base 1 (S v) t := .of_near (cd_S h.pos₀ v) h.near
lemma up : AllJetAt .base 1 (U L.inc.rig v) t := .of_near (cd_U h.pos₀ _ v) h.near
lemma down : AllJetAt .base 1 (D L.inc.rig v) t := .of_near (cd_D h.pos₀ _ v) h.near
end

lemma ray : AllJetAt RP 1 L.inc.ray t := by
  unfold Boost.ray
  jprice [h.xjet, h.angle_cost]

lemma canvas : AllJetAt RP 1 (fun y => ray0 (L.inc.ray y)) t := by
  have a : AllJetAt RP 1 (fun y => tx (L.inc.x y) (L.inc.ray y)) t := by
    jprice [h.xjet, h.ray]
  refine a.congr ?_
  filter_upwards [h.pos] with _ p
  filter_upwards [(continuous_radius.tendsto t).eventually (lt_mem_nhds p)] with y p
  rw [ray0, L.inc.rad_ray p]

lemma ray_near : ∃ q, Near (𝓝 q) (ray0 (L.inc.ray t)) := by
  obtain ⟨_, _, n⟩ := (isCompact_rad_le _).exists_near ((h.box_inc h.ok).mono fun h => h.2)
  exact ⟨_, n.map ((continuous_rad.tx continuous_id').tendsto _)⟩

lemma screen_jet : AllJetAt RP 1 (screen0 L.inc v) t := by
  unfold screen0
  jprice [h.spreads, h.sideways v]

omit [Sparse] in
lemma out_jet : AllJetAt RP 1 (fun y => out (angle y)) t := by
  unfold out
  jprice [h.angle_cost]

variable {n : Hy Nav} (hn : Tame n)
include hn

lemma sheet_error :
    AllJetAt RP rate (fun y => n.shoot (L.inc.ray y) - ray0 (L.inc.ray y)) t :=
  h.ray.comp_left ((hn.jets _ (h.box_inc h.ok)).mono_budget (Budget.base_le _))

lemma bead (k : ℕ) : PairAt RP k rate (fun y => n.shoot (L.inc.ray y))
    (fun y => ray0 (L.inc.ray y)) t t :=
  .of_right (h.canvas k) (by price [tiny_M]) (h.sheet_error hn k)

lemma skip (k : ℕ) : PairAt RP k m (L.inc.point n)
    (fun y => n.shoot (L.inc.ray y)) t t := by
  refine .of_right (h.bead hn k).left (by price [tiny_m]) ?_
  simp only [Boost.point, add_sub_cancel_left]
  jprice [jet_of_near (b := RP) (h.jet_u (k := k))]

lemma course (k : ℕ) : PairAt RP k rate (L.inc.point n)
    (fun y => ray0 (L.inc.ray y)) t t :=
  ((h.skip hn k).mono (by price [tiny_m, same_M, tiny_M])).trans (h.bead hn k)

lemma aim {e : Hy (V 4 → V 3)} (a : AllJetAt RP 1 e t) :
    AllJetAt RP rate (fun y => J L.inc n y (e y) - tx (angle y ⬝ᵥ e y) (e y)) t := by
  have f := h.ray.comp_left
    (((hn.jets _ (h.box_inc h.ok)).mono_budget (Budget.base_le _)).fderiv)
  refine ((f.clm_apply a).mono (by price [])).congr ?_
  filter_upwards [h.bridge_inc h.ok hn] with _ b

  filter_upwards [b.near_tag] with y b
  have p : L.inc.ray y ≠ 0 := rad_pos_iff.mp (by rw [L.inc.rad_ray b.pos]; exact (L.inc.range_x y).1)
  have c : DifferentiableAt ℝ ray0 (L.inc.ray y) :=
    ((contDiffAt_rad p).tx contDiffAt_id).differentiableAt one_ne_zero
  change _ = fderiv ℝ (fun z => n.shoot z - ray0 z) (L.inc.ray y) (e y)
  rw [fderiv_fun_sub (b.pair.cd.differentiableAt (by decide)) c,
    sub_apply, ray0_diff p, L.inc.dir_ray b.pos]
  rfl

lemma Rpair (k : ℕ) : PairAt RP k rate (R L.inc n) (fun y => out (angle y)) t t := by
  refine .of_right (h.out_jet k) (by price [tiny_M])
    ((h.aim hn (h.angle_cost.mono_budget (Budget.base_le _)) k).congr ?_)
  filter_upwards [h.bridge_inc h.ok hn] with _ b
  filter_upwards [b.near_tag] with y b
  rw [rad_eq_one.mp (rad_angle b.pos)]
  rfl

lemma Wpair (k : ℕ) : PairAt RP k rate (W L.inc n v) (screen0 L.inc v) t t := by
  have s : PairAt RP k rate (fun y => J L.inc n y (S v y))
      (fun y => tx 0 (S v y)) t t := by
    refine .of_right (by jprice [h.sideways v]) (by price [tiny_M])
      ((h.aim hn ((h.sideways v).mono_budget (Budget.base_le _)) k).congr ?_)
    filter_upwards [h.bridge_inc h.ok hn] with _ b
    filter_upwards [b.near_tag] with y b
    rw [transverse b.pos]
  have i := PairAt.of_right (.const (.const _)) (by price [tiny_M]) (h.shortfall k)
  simpa only [one_mul] using! (i.mul (.refl (h.spreads k))).smul s

lemma Zpair (k : ℕ) : PairAt RP k rate (Z L.inc n v) (screen0 L.inc v) t t := by
  have i : PairAt RP k rate (Z L.inc n v) (W L.inc n v) t t := by
    refine .of_right (h.Wpair v hn k).left (by price [tiny_M]) ?_
    simp only [Z, add_sub_cancel_left]
    jprice [h.tiny, h.up v]
  exact i.trans (h.Wpair v hn k)

lemma sharp : AllJetAt P 1 (R L.inc n) t := by
  have d := (save (fun k => (h.Rpair hn k).sub_jet)).mono (B := 1) (by price [tiny_r0])
  have o : AllJetAt P 1 (fun y => out (angle y)) t := by
    unfold out
    jprice [h.angle_cost]
  simpa only [sub_add_cancel] using (d.add o)

lemma insulated :
    AllJetAt P 1 (fun y => δ L.inc y • W L.inc n v y) t :=
  (save (by jprice [h.tiny, show AllJetAt RP 1 _ _ from
    (fun k => (h.Wpair v hn k).left)])).mono (by price [tiny_r0])

end View

variable {t : Hy (V 4)}

omit [Sparse] in
lemma pair_bil {k : ℕ} {g g' : Hy Rep} {u v u' v' : Hy (V 4 → V 4)}
    (a : PairAt RP k rate g g' t t)
    (b : PairAt RP k rate u u' t t)
    (c : PairAt RP k rate v v' t t) :
    PairAt RP k rate (fun y => bil (g y) (u y) (v y))
      (fun y => bil (g' y) (u' y) (v' y)) t t := by
  refine .mk_same (by jprice [a.left, b.left, c.left]) (by jprice [a.right, b.right, c.right]) ?_
  have d : JetAt RP k rate (fun y =>
      bil (g y - g' y) (u y) (v y) + bil (g' y) (u y - u' y) (v y) +
      bil (g' y) (u' y) (v y - v' y)) t := by
    jprice [a.sub_jet, a.right, b.left, b.sub_jet, b.right, c.left, c.sub_jet]
  refine d.congr (.of_forall (.of_forall fun _ => ?_))
  dsimp only
  rw [sub_bil, bil_sub_left, bil_sub_right]
  ring

lemma start_left {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : Hy (V 4 → E)} {z : V 4} {x : E} {k : ℕ}
    (p : PairAt RP k rate f g t t) (n : Near (𝓝 z) t)
    (h : Near (𝓝 x) (g t)) : Near (𝓝 x) (f t) := by
  simpa using (near_of_jet p.sub_jet (by price [tiny_M]) n).near.add h

namespace View

variable [EmptyAPI] {L : Plan} {z : V 4} (h : View L t z)
  {n : Hy Nav} {B : Hy Rep} (hn : Tame n) (hB : Ahead B)
include h hn hB

lemma Stone (k : ℕ) : PairAt RP k rate (fun y => B (L.inc.point n y))
    (fun y => emptyMetric (ray0 (L.inc.ray y))) t t := by
  obtain ⟨_, m₀⟩ := h.ray_near
  have p := h.course hn k
  have q := p.comp_left (PairAt.of_near (EmptyAPI.smooth.contDiffAt.of_le
    (by norm_cast; exact le_top)) (start_left p h.near m₀) m₀ p.val)
  have e := ((dust hB (h.shoe_inc h.ok hn)).mono_budget (Budget.base_le RP)).mono
    (B := rate) (by price [tiny_M])
  exact (PairAt.of_right q.left (by price [tiny_M]) (p.left.comp_left (e k) (.const _))).trans q

lemma face (v : V 4) :
    AllJetAt P r0 (fun y =>
      soft (B (L.inc.point n y)) (Z L.inc n v y) (R L.inc n y)
          (D L.inc.rig v y) (U L.inc.rig v y) - bil (eta 4) v v) t := by
  refine save (fun k => ?_)
  have m := h.Stone hn hB k
  have r := h.Rpair hn k
  have z := h.Zpair v hn k
  have c : JetAt RP k 1 (fun y => 2 * D L.inc.rig v y * U L.inc.rig v y) t := by
    jprice [h.up v, h.down v]
  have a : JetAt RP k 1 (fun _ => axis) t := .const (.const _)

  have p := (pair_bil m z z).sub ((PairAt.refl c).mul (pair_bil m r (.refl a)))
  refine p.sub_jet.congr ?_
  filter_upwards [h.pos] with _ a
  filter_upwards [(continuous_radius.tendsto t).eventually (lt_mem_nhds a)] with y a
  rw [nominal L.inc v a, nominal_axis, first a v (zero_lt_one.trans h.ok.C).ne',
    mul_neg_one, sub_neg_eq_add]
  rfl

end View

/-! ## Incident: error needed for the singular component

B(point) - optic B(sheet), after δ⁻² amplification, has cost P r₀.
Split through optic B(point). First use the annular gain for
the correction (Seeley-extension discrepancy is off-domain),
then a coarse estimate exploiting smallness and time translation.
-/

omit [Request] [Design] [Scene] [Sparse] in
lemma right_side {f g : Hy Rep} {b : Budget} {k : ℕ} {A : Hy ℝ}
    (h : JetAt b k A f t) (ht : Ev (0 ≤ depth t))
    (cd : Ev (ContDiffAt ℝ k g t))
    (e : Ev (∀ᶠ y in 𝓝 t, 0 ≤ depth y → g y = f y)) :
    JetAt b k A g t := by
  apply JetAt.of_bound h.bound
  filter_upwards [ht, h.cd, cd, e] with _ p a d e
  refine ⟨d, jnorm_le_iff.mpr fun j hj => ?_⟩
  rw [iter_eq_right hj p d a e]
  exact iteratedFDeriv_le_jnorm hj

namespace View

variable {L : Plan} {z : V 4} (h : View L t z)
  {n : Hy Nav} (hn : Tame n)
include h hn

omit hn in
lemma shallow (p : Ev (L.inc.x t ≤ 3.7*r0)) : 0 < depth z := by
  have a := h.ok.lt_radius (x := 0.1) (c := 3.7) (by norm_num) (by norm_num)
  refine lt_of_lt_of_le (by norm_num : (0:ℝ)<0.1) (h.near_depth.closed isClosed_Ici ?_)
  filter_upwards [p, a] with _ p a
  exact le_of_not_gt fun e => (p.trans_lt a).not_gt (h.ok.reg_inc.radius_anti e)

lemma reach (hz : 0 < depth z) :
    AllJetAt P 1 (fun y => r0⁻¹ • sp (L.inc.point n y)) t := by
  have short := h.course hn
  have j : AllJetAt P 1 (fun y => r0⁻¹ • L.inc.ray y) t :=
    fun k => jet_of_near (h.jet_ray_inc h.ok hz)

  have s : AllJetAt RP rate (fun y => r0⁻¹ • sp
      (L.inc.point n y - ray0 (L.inc.ray y))) t := by
    intro k
    jprice [(short k).sub_jet, same_r0]
  simpa only [sp_sub, ray0, sp_tx, smul_sub, sub_add_cancel] using
    ((save s).mono (B := 1) (by price [tiny_r0])).add j

variable [EmptyAPI] {B : Hy Rep} (hB : Ahead B)
include hB

lemma trim (p : Ev (L.inc.x t ≤ 3.7*r0)) :
    AllJetAt P m (fun y => patch (B-emptyMetric) (sp (L.inc.point n y))) t := by
  have l : Ev (rad (r0⁻¹ • sp (L.inc.point n t)) ∈ Icc 1.96 3.7) := by
    filter_upwards [p, h.bridge_inc h.ok hn, h.range_inc h.ok] with _ p b r
    rw [rad_smul, abs_of_pos (inv_pos.mpr r0_pos), ←radius, b.radius_eq,
      mul_comm, ← div_eq_mul_inv]
    exact ⟨(le_div_iff₀ r0_pos).mpr r.1, (div_le_iff₀ r0_pos).mpr p⟩
  refine ((h.reach hn (h.shallow p)).comp_left (toll hB l)).congr
    (.of_forall (.of_forall fun _ => ?_))
  dsimp only
  rw [smul_inv_smul₀ r0_pos.ne']

omit hB [EmptyAPI] in
lemma tangent :
    Ev (∀ᶠ y in 𝓝 t, 0 ≤ depth y →
      let p := L.inc.point n y
      B p - optic B p = patch (B-emptyMetric) (sp p)) := by

  filter_upwards [h.margin_inc h.ok hn, h.bridge_inc h.ok hn, h.range_inc h.ok] with _ e b r
  rw [abs_lt] at e
  have openSet : IsOpen {p : V 4 | p 0 ∈ Ioo (1.93*r0) (radius p + 0.02*r0)} :=
    (isOpen_lt continuous_const (continuous_apply _)).inter
      (isOpen_lt (continuous_apply _) (continuous_radius.add continuous_const))
  have active : L.inc.point n t 0 ∈ Ioo (1.93*r0) (radius (L.inc.point n t) + 0.02*r0) := by
    rw [b.radius_eq]
    constructor <;> linarith [e.1, e.2, r.1, r0_pos]
  filter_upwards [b.near_tag, b.toLink.arrow.tends.eventually
    (openSet.eventually_mem active)] with y b s a
  have pos : radius (L.inc.point n y) ≤ π/2 := by
    rw [b.radius_eq]
    exact b.regular.radius_le_half.mpr a
  dsimp only
  rw [optic, polish, glaze_true pos s, Pi.sub_apply]
  abel

variable (o : Lens (optic B))
include o

omit [EmptyAPI] in
lemma trimmed_jet {b : Budget} {A : Hy ℝ}
    (a : AllJetAt b A (fun y => patch (B-emptyMetric) (sp (L.inc.point n y))) t) :
    AllJetAt b A (fun y => B (L.inc.point n y) - optic B (L.inc.point n y)) t := by
  intro k
  refine right_side (a k) h.nonneg ?_ (h.tangent hn)

  filter_upwards [(h.course hn k).left.cd,
    able hB (h.shoe_inc h.ok hn) k, o.fine] with _ c d f
  exact (then_cd c d).sub (then_cd c
    (f.cd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)))

def cost [Moment] (L : Plan) (y : V 4) := Real.sin (L.inc.x y) / r0

omit hn hB o [EmptyAPI] in
lemma cost_jet : AllJetAt RP 1 (cost L) t := by
  unfold cost
  jprice [h.stretch, same_r0]

lemma clipped :
    AllJetAt P m (fun y => (cost L y)^2 •
      (B (L.inc.point n y) - optic B (L.inc.point n y))) t := by
  rcases ev_or.mp (.of_forall (le_or_gt (L.inc.x t) (3.7*r0))) with p|p
  · have c : AllJetAt P 1 (cost L) t :=
      fun _ => jet_of_near (h.jet_sin_inc h.ok (h.shallow p))
    jprice [c, h.trimmed_jet hn hB o (h.trim hn hB p)]
  · have j := h.trimmed_jet hn hB o (b := RP) (A := 0)
      (AllJetAt.zero.congr (by
        filter_upwards [p, h.bridge_inc h.ok hn] with _ p b
        have a : 3.6*r0 < radius (L.inc.point n t) := by rw [b.radius_eq]; linarith [r0_pos]
        filter_upwards [b.toLink.arrow.tends.eventually
          ((continuous_radius.tendsto _).eventually (lt_mem_nhds a))]
          with y l using patch_off l.le))
    intro k
    have s := ((h.cost_jet.mul h.cost_jet).smul j) k
    simp only [sq]
    exact ⟨s.cd, by price [s.bound]⟩

omit hB [EmptyAPI] in
lemma floating :
    AllJetAt RP (grain*m) (fun y => optic B (L.inc.point n y) -
      optic B (n.shoot (L.inc.ray y))) t := by
  intro k
  obtain ⟨_, c⟩ := h.ray_near
  have a := start_left (h.bead hn k) h.near c
  have b := start_left (h.course hn k) h.near c
  let f [UIdx] (p : V 4) := grain⁻¹ • (optic B p - emptyMetric p)
  have s := h.skip hn k
  have i := s.comp_left (PairAt.of_segment (f := f)
    (fun _ e => (((o.small _ (near_segment b a e)) _).const_smul (by
      exact Budget.Bound.refl _)).mono (by price [tiny_M])) s.val)
  refine (i.sub_jet.const_smul (Budget.Bound.refl grain)).congr
    (.of_forall (.of_forall fun y => ?_))
  have g : grain ≠ 0 := (Real.rpow_pos_of_pos M_pos _).ne'
  dsimp only [f]
  rw [smul_sub, smul_inv_smul₀ g, smul_inv_smul₀ g,
      emptyMetric_eq_of_sp (L.inc.sp_point n y)]
  abel

lemma charge :
    AllJetAt P m (fun y => (cost L y)^2 •
      (B (L.inc.point n y) - optic B (n.shoot (L.inc.ray y)))) t := by
  intro k
  have a := h.clipped hn hB o k
  simp only [sq] at a ⊢
  have b := ((h.cost_jet.mul h.cost_jet).smul (h.floating hn o)) k
  exact (a.add ⟨b.cd, by price [b.bound, tiny_M]⟩).congr (.of_forall
    (.of_forall fun y => by dsimp only; rw [← smul_add, sub_add_sub_cancel]))

lemma cleared :
    AllJetAt P r0 (fun y => (δ L.inc y)⁻¹^2 •
      (B (L.inc.point n y) - optic B (n.shoot (L.inc.ray y)))) t := by
  refine (((h.charge hn hB o).const_smul (Budget.Bound.refl (r0/m))).mono
    (by price [])).congr (.of_forall (.of_forall fun y => ?_))
  dsimp only
  rw [δ, inv_div, div_pow, ← h.ok.reg_inc.kappa, smul_smul, cost]
  congr 1
  change _ / (m*r0) = _
  field_simp [m_pos, r0_pos]

lemma stiff (v : V 4) :
    AllJetAt P r0 (fun y =>
      let r := D L.inc.rig v y • R L.inc n y
      bil ((δ L.inc y)⁻¹^2 • (B (L.inc.point n y) - optic B (n.shoot (L.inc.ray y))))
        r (r - (2:ℝ) • (δ L.inc y • W L.inc n v y))) t := by
  jprice [h.cleared hn hB o, h.down v, h.sharp hn, h.insulated v hn]

omit hn

lemma symm : Ev (∀ᶠ y in 𝓝 t,
    (B (L.inc.point (nav (optic B)) y)).IsSymm ∧
    (L.inc.atTag (L.inc.boost (nav (optic B)) B) y).IsSymm) := by
  filter_upwards [h.bridge_inc h.ok o.tame, hB.trust_inc h.ok o.tame h.toIncidentTag]
    with _ b c
  filter_upwards [b.near_tag, b.toLink.arrow.tends.eventually c.valid.near_sliced] with y b v
  rw [Boost.atTag, b.boost_eq]
  refine ⟨v.isSymm, ?_⟩

  exact (v.isSymm.pull _).smul _

lemma pane (v : V 4) :
    AllJetAt P r0 (fun y =>
      bil (L.inc.atTag (L.inc.boost (nav (optic B)) B) y - eta 4) v v) t := by
  refine ((h.face o.tame hB v).add (h.stiff o.tame hB o v)).congr ?_
  filter_upwards [h.bridge_inc h.ok o.tame, h.symm hB o, o.ready, h.range_inc h.ok]
    with i b s ready r
  have x : radius (L.inc.point (nav (optic B)) t) < 1.9 := by
    rw [b.radius_eq]
    exact r.2.trans_lt (by linarith [Real.pi_lt_d2])
  filter_upwards [b.near_tag, s, b.toLink.arrow.tends.eventually
    ((continuous_radius.tendsto _).eventually (gt_mem_nhds x))]
    with y b s x
  let n := nav (optic B)
  let H := optic B (n.shoot (L.inc.ray y))
  have orth (w : V 3) : bil H (R L.inc n y) (J L.inc n y w) = 0 := by
    rw [R, ← L.inc.dir_ray b.pos]
    apply ready.orthogonal_bow
    · exact rad_pos_iff.mp (by rw [L.inc.rad_ray b.pos]; exact (L.inc.range_x y).1)
    rw [abs_of_nonneg (rad_nonneg _), L.inc.rad_ray b.pos, ← b.radius_eq]
    exact x
  have c : L.inc.α^2*L.inc.μ=m := by
    change √eps ^ 2 * r0 = m
    rw [Real.sq_sqrt eps_pos.le, eps_mul]
  rw [sub_bil, boosted b c, prism (H := H) (u := U L.inc.rig v y) (w := W L.inc n v y) s.1]

  · rw [add_sub_right_comm]
  · exact delta_pos b.regular y
  · rfl
  · exact orth _
  · rw [W, bil_smul_right, orth, mul_zero]

end View

section
omit [Request] [Design] [Scene] [Sparse]
lemma polarize {A : Mat 4 4} (h : A.IsSymm) (i j : Fin 4) :
    let v : V 4 := Pi.single i (1:ℝ)
    let w : V 4 := Pi.single j (1:ℝ)
    A i j = 2⁻¹ * (bil A (v+w) (v+w) - bil A v v - bil A w w) := by
  intro v w
  have e : A i j = bil A v w := by simp [bil, v, w]
  rw [e, bil_add_left, bil_add_right, bil_add_right, bil_comm h w v]
  ring
end

lemma window [EmptyAPI] {L : Plan} {k : ℕ} (ho : L.Ok k)
    {B : Hy Rep} (hB : Ahead B) (o : Lens (optic B)) :
    L.IncEstimate (L.inc.boost (nav (optic B)) B) := by
  intro t z ht l
  let h : View L t z := ⟨ht, k, ho⟩
  refine JPrice.mat ?_
  intro i j
  let v : V 4 := Pi.single i (1:ℝ)
  let w : V 4 := Pi.single j (1:ℝ)
  have q := ((h.pane hB o (v+w) l).sub (h.pane hB o v l)).sub (h.pane hB o w l)
  refine ((q.const_smul (c := (2:ℝ)⁻¹) (.const _)).mono (by price [])).congr ?_
  filter_upwards [h.symm hB o] with _ s
  filter_upwards [s] with y e
  exact polarize (e.2.sub (isSymm_eta _)) i j

/-! ## Cabin: at layer scale every normalized world column has a limit -/

def circle (t : V 4) := (π/2) • angle t
def size := (Real.sinc (π/2))⁻¹
/-- Limiting normalized column at layer scale. -/
def pose (L : Plan) (v t : V 4) :=
  size • tx 0 (S v t) + U L.last v t • axis -
    D L.last v t • out (angle t)

section
omit [Request] [Design] [Scene] [Sparse]

lemma sinc_ne : Real.sinc (π/2) ≠ 0 := by
  rw [Real.sinc_of_ne_zero Real.pi_div_two_pos.ne', Real.sin_pi_div_two]
  positivity

variable {p : V 4} (hp : 0 < radius p)
include hp

lemma circle_rad : rad (circle p) = π/2 := by
  rw [circle, rad_smul, abs_of_pos Real.pi_div_two_pos, rad_angle hp, mul_one]

lemma circle_dir : dir (circle p) = angle p := by
  rw [circle, dir_smul Real.pi_div_two_pos]
  simp [dir, rad_angle hp]

lemma radius_rim : radius (Layer.rim p) = π/2 := by
  rw [Layer.rim, radius_tx]
  exact circle_rad hp

lemma pose_bil [EmptyAPI] (L : Plan) (v : V 4) :
    bil (emptyMetric (Layer.rim p)) (pose L v p) (pose L v p) = bil (eta 4) v v := by
  have e : pose L v p =
      tx (U L.last v p - D L.last v p)
        (size • S v p - D L.last v p • angle p) := by
    rw [pose, axis, out, ←tx_smul, ←tx_smul, ←tx_add, ←tx_smul, ←tx_sub]
    simp
  rw [last hp v L, e, EmptyAPI.bil_eq, Layer.rim, tx_zero, sp_tx, sp_tx, ←circle,
    circle_dir hp, circle_rad hp]
  simp only [dotProduct_sub, sub_dotProduct, smul_dotProduct, dotProduct_smul,
    dotProduct_comm (S v p) (angle p), transverse hp, rad_eq_one.mp (rad_angle hp),
    smul_eq_mul, size]
  have := sinc_ne
  field_simp
  ring

lemma radial : circle p ≠ 0 :=
  rad_pos_iff.mp (by rw [circle_rad hp]; exact Real.pi_div_two_pos)
end

def spar [Moment] (L : Plan) (n : Nav) (v t : V 4) :=
  Z L.ref n v t - ((δ L.ref t)⁻¹ * D L.ref.rig v t) • R L.ref n t

section
omit [Scene] [Sparse]
variable [Moment] {L : Plan}

lemma scale_ref : L.ref.α^2 * L.ref.μ = m := by
  change m^2*m⁻¹ = m
  field_simp [m_pos]

variable {n : Nav} {g : Rep} {y p : V 4} (h : L.ref.Bridge n y p)
include h

lemma spar_col (i : Fin 4) :
    (jacmat (L.ref.world n) (L.ref.cast y)).col i =
      (L.ref.stretch p) • spar L n (Pi.single i 1) y := by
  rw [spar, ← column h scale_ref, smul_inv_smul₀ h.stretch_pos.ne',
    Matrix.mulVec_single_one]

omit h [Request] [Design] [Moment] in
lemma eval_line (r : T4 4) (a b c d : V 4) (x : ℝ) :
    eval4 r (x • a) (x • b) (x • c) (x • d) = x^4 * eval4 r a b c d := by
  rw [eval4_linear1.map_smul, eval4_linear2.map_smul, eval4_linear3.map_smul,
    eval4_linear4.map_smul]
  simp only [smul_eq_mul]
  ring

lemma span [ConformalAPI] [CurvatureAPI] (hg : Coord.IsMetricAt 2 g p)
    (i j k l : Fin 4) :
    ((m^2)⁻¹ • Coord.weyl (L.ref.boost n g) (L.ref.cast y)) i j k l =
      (Real.sin (L.ref.x y))^2 * eval4 (Coord.weyl g p)
        (spar L n (Pi.single i 1) y) (spar L n (Pi.single j 1) y)
        (spar L n (Pi.single k 1) y) (spar L n (Pi.single l 1) y) := by
  rw [h.weyl hg, smul_smul]
  simp only [Pi.smul_apply, smul_eq_mul, pull4, spar_col h, eval_line]

  rw [Boost.stretch, h.radius_eq, show L.ref.α = m from rfl]
  have := m_pos
  field_simp [shine]

end

variable {z : V 4} (ht : ExteriorTag t z)
  (L : Plan) {k : ℕ} {n : Hy Nav} (hn : Tame n)
include ht

lemma d_limit : NearJet k (δ L.ref) (fun _ => 1) t z := by
  have s := (ht.jet_x_ref (k := k) L).post Real.contDiff_sin.contDiffAt
  simp only [Real.sin_pi_div_two] at s
  refine (s.inv one_ne_zero).congr (.of_forall (.of_forall fun y => ?_))
    (.of_forall fun _ => inv_one)
  change _ = m * m⁻¹ / _
  rw [mul_inv_cancel₀ m_pos.ne', one_div]

include hn

lemma spar_limit (v : V 4) : NearJet k (spar L n v) (pose L v) t z := by
  have c : NearJet k L.ref.ray circle t z := ht.jet_ray_ref L
  have j : NearJet k (J L.ref n) (fun y => fderiv ℝ ray0 (circle y)) t z :=
    c.andThen ((hn.jet_shoot (ht.box_ref L) c.near (radial ht.pos₀)).fderiv_right le_rfl)
  have r := j.clm_apply ht.jet_angle
  have w := (((ht.jet_N_ref L).inv one_ne_zero).mul
    (((ht.jet_x_ref L).post cd_sinc.contDiffAt).inv sinc_ne)).smul
      (j.clm_apply ((cd_S ht.pos₀ v).nearJet ht.near))
  have d := d_limit (k := k) ht L
  have u := w.add ((d.mul ((cd_U ht.pos₀ L.last v).nearJet ht.near)).smul
    (.fixed (c := axis) ht.near))

  have s := u.sub (((d.inv one_ne_zero).mul
    ((cd_D ht.pos₀ L.last v).nearJet ht.near)).smul r)
  refine s.congr (.of_forall .rfl) ?_
  filter_upwards [near_radius ht.pos₀] with y hp
  simp only [inv_one, one_mul, ray0_diff (radial hp), circle_dir hp,
    transverse hp, rad_eq_one.mp (rad_angle hp)]
  rfl

variable {B : Hy Rep} [EmptyAPI] (hB : Ahead B)
include hB

lemma quadrature (v : V 4) :
    NearJet k (fun y => bil (L.ref.atTag (L.ref.boost n B) y) v v)
      (fun _ => bil (eta 4) v v) t z := by
  have p := ht.jet_point (k := k) L hn
  have f := p.andThen (macro_jet hB (ht.shoe_ref L hn) p.near k)
  have cd (x : Mat 4 4 × V 4) :
      ContDiffAt ℝ k (fun p => bil p.1 p.2 p.2) x :=
    contDiffAt_snd.dotProduct (contDiffAt_fst.matrix_mulVec contDiffAt_snd)
  refine ((f.prodMk (spar_limit ht L hn v)).post (cd _)).congr ?_ ?_
  · filter_upwards [ht.bridge_ref L hn] with _ b
    filter_upwards [b.near_tag] with y b
    exact (boosted b scale_ref B v).symm
  · filter_upwards [near_radius ht.pos₀] with y h using pose_bil h L v

lemma cabin_metric :
    NearJet k (L.ref.atTag (L.ref.boost n B)) (fun _ => eta 4) t z := by
  refine NearJet.pi (Y := fun _ => V 4) ht.near (fun i => NearJet.pi ht.near fun j => ?_)
  have q := quadrature (k := k) ht L hn hB
  let v : V 4 := Pi.single i 1
  let w : V 4 := Pi.single j 1
  refine ((NearJet.fixed (c := (2:ℝ)⁻¹) ht.near).mul
    (((q (v+w)).sub (q v)).sub (q w))).congr ?_
      (.of_forall fun _ => (polarize (isSymm_eta 4) i j).symm)
  filter_upwards [ht.bridge_ref L hn, hB.trust_ref L hn ht] with _ b c
  filter_upwards [b.near_tag, b.toLink.arrow.tends.eventually c.valid.near_sliced]
    with y b r
  refine (polarize ?_ i j).symm
  rw [Boost.atTag, b.boost_eq]
  exact (r.isSymm.pull _).smul _

variable [Canvas.API] [Wall.FGAPI]

omit hn ht hB [Request] [Design] [Scene] [Sparse] in
lemma rim_edge {y} (hy : 0 < radius y) :
    Coord.weyl emptyMetric (Layer.rim y) = 0 := by
  have c : Trust ∞ emptyMetric (Layer.rim y) :=
    ⟨(radius_rim hy).le, .of_forall fun _ p => EmptyAPI.valid p⟩
  have e : Canvas.factor 1 (Layer.rim y) = 0 := by
    rw [Canvas.factor, one_mul, ← radius, radius_rim hy, Real.cos_pi_div_two]
  exact ((c.edge (by decide)).self_of_nhds e).2

lemma seam_weyl :
    NearJet k (fun y => Coord.weyl B (L.ref.point n y)) (fun _ => 0) t z := by
  have p := ht.jet_point (k := k) L hn
  have u : radius (Layer.rim z) < π := by rw [radius_rim ht.pos₀]; linarith [Real.pi_pos]
  have f := p.andThen (NearJet_weyl
    (macro_jet hB (ht.shoe_ref L hn) p.near _) (EmptyAPI.sliced u).det_ne)
  refine f.congr (.of_forall .rfl) ?_
  filter_upwards [near_radius ht.pos₀] with y h using rim_edge h

variable [CurvatureAPI] [ConformalAPI]

lemma cabin_weyl :
    NearJet k (L.ref.atTag fun q => (m^2)⁻¹ • Coord.weyl (L.ref.boost n B) q)
      (fun _ => 0) t z := by
  refine NearJet.pi ht.near (fun i => NearJet.pi ht.near fun j =>
    NearJet.pi ht.near fun a => NearJet.pi ht.near fun d => ?_)
  have cd (p : T4 4 × V 4 × V 4 × V 4 × V 4) :
      ContDiffAt ℝ k (fun x => eval4 x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) p :=
    contDiffAt_fst.eval4 contDiffAt_snd.fst contDiffAt_snd.snd.fst
      contDiffAt_snd.snd.snd.fst contDiffAt_snd.snd.snd.snd
  have c (i) := spar_limit (k := k) ht L hn (Pi.single i 1)
  have u := ((seam_weyl ht L hn hB).prodMk
    ((c i).prodMk ((c j).prodMk ((c a).prodMk (c d))))).post (cd _)

  refine (((ht.jet_x_ref L).post (Real.contDiff_sin.contDiffAt.pow 2)).mul u).congr ?_ ?_
  · filter_upwards [ht.bridge_ref L hn, hB.trust_ref L hn ht] with _ b s
    filter_upwards [b.near_tag, b.toLink.arrow.tends.eventually
        (Sound.eventually s.genuine)] with y b g
    exact (span b ((g.of_le (by decide)).metric) i j a d).symm
  · exact .of_forall fun _ => by simp [eval4]

end

open Canvas
variable [Request] [Design] [Scene]

open Ultra

public def route (B : Hy Rep) : Hy Nav := nav (optic B)
@[instance_reducible, expose] public def makeNavigation : Navigation := ⟨route⟩
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Layer.Pilot.makeNavigation

attribute [local instance] makeNavigation

public theorem makePilotAPI [Sparse] [Seeley.Theory] [EmptyAPI]
    [Canvas.API] [Wall.FGAPI] [CurvatureAPI] [ConformalAPI] :
    @PilotAPI _ _ _ makeNavigation where
  tame h := (lens h).tame
  related h h' t := (lens h).related (lens h') (bifocal h h' t)
  inc ho _ h := window ho h (lens h)
  layer _ _ h _ _ ht _ :=
    ⟨cabin_metric ht _ (lens h).tame h, cabin_weyl ht _ (lens h).tame h⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Layer.Pilot.makePilotAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer.Pilot
