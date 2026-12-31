module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Seam.SectionSection
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Seam.Foot
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDot
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthMacroBoxCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Box.OptInverseLaw

/-!
# Inputs for resection

* Local geometry at a point: momentum conversion and the generator.
* Low-cost chart geometry (tangential chart columns) and two-point tools.
* Perturbation tools: near a crossing with room, and on monotone rays.

Internal to API, Graph and Splice.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Seam

set_option autoImplicit false

open Filter Topology

open scoped Dominance EvRW Price

open Fourth Scale
open scoped Accelerate
set_option synthInstance.maxSize 512

/-! ## Single-point geometry -/

lemma len_unit {p : X 3} (h : 0 < len p) : len ((len p)⁻¹ • p) = 1 := by
  rw [len_smul, abs_of_pos (inv_pos.mpr h), inv_mul_cancel₀ h.ne']

/-- The geometry hypotheses at one event of an optical box; `g` is the
metric in cylinder coordinates there. -/
structure Point (B : Box) (x : X 4) (g : Mat 4) : Prop where
  good : B.Valid
  dom : x ∈ B.dom
  metric : ER.tensor B.g (B.y x) = g
  temp : Temporal g
  depth : B.depth x = 1
  D : B.D x = axis (X 4) 1
  time : B.gen x 0 = 1

namespace Point

variable {B : Box} {x : X 4} {g : Mat 4} (h : Point B x g)
include h

lemma box : B.metric x = g.pull (B.J x) := by rw [Box.metric, h.metric, h.depth, inv_one, one_smul]

lemma reg : (B.J x).det ≠ 0 := h.good.det_J x h.dom

lemma pos : 0 < B.L x 0 := h.good.L_U x h.dom

lemma g_ok : g.IsMetric := h.temp.isMetric

lemma box_ok : (B.metric x).IsMetric := h.box.symm ▸ h.g_ok.pull h.reg

lemma D_dot (v : X 4) : B.D x ⬝ᵥ v = v 1 := by rw [h.D]; simp [dotProduct, axis_apply]

/-- Index-raise dU. -/
lemma raise :
    (B.metric x).inv.mv (axis (X 4) 0) = -(B.L x 0) • B.D x := by
  funext i
  rw [Mat.mv_axis_apply, Box.frame_entry h.good h.dom, h.good.D_U x h.dom,
    h.good.E_U _ x h.dom, h.good.E_U _ x h.dom, Pi.smul_apply, smul_eq_mul]
  ring

lemma raised (q : X 4) :
    (B.metric x).inv.mv q 0 = -(B.L x 0) * q 1 := by
  rw [← Mat.bil_axis_left, h.box_ok.symm.inv.bil, Mat.bil_eq_dot, h.raise,
    dotProduct_comm, smul_dotProduct, h.D_dot]; rfl

lemma gen_null : g.bil (B.gen x) (B.gen x) = 0 := by
  rw [Box.gen, ← Mat.pull_bil, ← h.box, h.good.norm_fr 0 0 _ h.dom]
  rfl

lemma gen_fut : Future g dtCov (B.gen x) :=
  ⟨h.gen_null.le, by rw [dtCov_dot, h.time]; exact zero_le_one⟩

lemma gen_vel : Ray.vel g 0 (B.genP x) = B.gen x := by
  rw [Box.genP, h.metric]
  exact Ray.vel_tail h.temp (by rw [h.gen_null, neg_zero]) (by rw [h.time]; exact zero_le_one)

lemma gen_ne : B.genP x ≠ 0 := by
  intro he
  have := h.time
  rw [← h.gen_vel, he, Ray.vel, Ray.cov_zero_zero, Mat.mv_zero] at this
  exact zero_ne_one this

lemma gen_unit : len (B.genDir x) = 1 := len_unit (len_pos.mpr h.gen_ne)

lemma gen_speed : Ray.speed g 0 (B.genDir x) = X.tail (B.gen x) := by
  have hn := inv_pos.mpr (len_pos.mpr h.gen_ne)
  rw [Box.genDir, Ray.speed_dil_null g hn, Ray.speed, Ray.clock_eq h.temp, h.gen_vel,
    h.time, inv_one, one_smul]

lemma t_eq (p : X 3) :
    B.tangent x p = X.tail ((B.J x).tp.mv (Ray.cov g 0 p)) := by rw [Box.tangent, h.metric]

lemma t_smul (p : X 3) {a : ℝ} (ha : 0 ≤ a) :
    B.tangent x (a • p) = a • B.tangent x p := by
  rw [h.t_eq, h.t_eq, Ray.cov_dil_null g ha, Mat.mv_smul, X.tail_smul]

lemma t_zero : B.tangent x 0 = 0 := by simpa using h.t_smul 0 (a := 0) le_rfl

lemma tp_pair (k : X 4) :
    (B.J x).tp.mv k 1 = B.gen x ⬝ᵥ k := by
  rw [← h.D_dot ((B.J x).tp.mv k), Mat.dot_tp_mv, dotProduct_comm]; rfl

lemma tau (p : X 3) :
    B.tangent x p 0 = B.gen x ⬝ᵥ Ray.cov g 0 p := by
  rw [h.t_eq]; exact h.tp_pair _

lemma tau_sign (p : X 3) : B.tangent x p 0 ≤ 0 := by
  rw [h.tau, ← Ray.mv_vel h.temp, ← Mat.bil_eq_dot]
  exact h.temp.bil_nonpos h.gen_fut (Ray.future_vel h.temp le_rfl _)

lemma tau_gap (p : X 3) :
    B.tangent x p 0 = -(Ray.ham g 0 p - Ray.speed g 0 (B.genDir x) ⬝ᵥ p) := by
  rw [h.tau, h.gen_speed, X.dot_tail, h.time]
  simp only [Ray.cov, X.cons_zero, X.tail_cons]
  ring

lemma regTp : (B.J x).tp.det ≠ 0 := by rw [Mat.det_tp]; exact h.reg

/-- U-component in optical coordinates. -/
lemma dU (k : X 4) :
    (B.J x).inv.mv (g.inv.mv k) 0 = -(B.L x 0) * (B.gen x ⬝ᵥ k) := by
  rw [← h.tp_pair, ← h.raised, h.box, Mat.inv_pull_mv _ h.reg]

lemma normal (ξ : X 3) :
    B.normal x ξ =
      (B.metric x).inv.bil (X.cons 0 ξ) (X.cons 0 ξ) / (2 * B.L x 0 * ξ 0) := by
  simp only [Box.normal, h.D_dot]; rfl

lemma normal_iff (r : ℝ) {ξ : X 3} (hn : ξ 0 < 0) :
    B.normal x ξ = r ↔
    (B.metric x).inv.bil (X.cons r ξ) (X.cons r ξ) = 0 := by
  have hz : 2 * B.L x 0 * ξ 0 ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) h.pos.ne') hn.ne
  have split : X.cons r ξ = r • axis (X 4) 0 + X.cons 0 ξ := by
    ext i; cases i using Fin.cases <;> simp [axis_apply]
  have expand (s) :
      (B.metric x).inv.bil (X.cons r ξ) (X.cons s ξ) =
      r * (-(B.L x 0) * ξ 0) + (B.metric x).inv.bil (X.cons 0 ξ) (X.cons s ξ) := by
    rw [split, Mat.bil_add_left, Mat.bil_smul_left, Mat.bil_axis_left, h.raised]; rfl
  rw [h.normal, div_eq_iff hz, expand r, h.box_ok.symm.inv.bil _ (X.cons r ξ), expand 0]
  constructor <;> intro he <;> linear_combination he

lemma right {ξ : X 3} (hn : ξ 0 < 0) :
    B.tangent x (B.untangent x ξ) = ξ := by
  let k := (B.J x).inv.tp.mv (X.cons (B.normal x ξ) ξ)
  have pull : (B.J x).tp.mv k = X.cons (B.normal x ξ) ξ := by
    unfold k; rw [Mat.tp_inv, Mat.mv_inv_mv h.regTp]
  have null : g.inv.bil k k = -0 := by
    unfold k
    rw [← Mat.pull_bil, ← Mat.inv_pull, ← h.box, neg_zero]
    exact (h.normal_iff _ hn).mp rfl
  have hfut : Future g dtCov (g.inv.mv k) :=
    h.temp.future_of_neg h.gen_fut
      (by rw [h.g_ok.bil_inv_mv, null, neg_zero])
      (by rw [Mat.bil_eq_dot, Mat.mv_inv_mv h.g_ok.det, ← h.tp_pair, pull]; exact hn)
  change B.tangent x (X.tail k) = _
  rw [h.t_eq, Ray.cov_tail h.temp null (by simpa only [dtCov_dot] using hfut.2), pull, X.tail_cons]

lemma left {p : X 3} (hn : B.tangent x p 0 < 0) :
    B.untangent x (B.tangent x p) = p := by
  rw [h.t_eq] at hn ⊢
  let k := (B.J x).tp.mv (Ray.cov g 0 p)
  have normal : B.normal x (X.tail k) = k 0 := by
    apply (h.normal_iff _ hn).mpr
    unfold k
    rw [X.cons_tail, h.box, Mat.inv_pull_bil _ h.reg,
      Ray.inv_bil_cov h.temp (Ray.radicand_nonneg h.temp le_rfl _), neg_zero]
  change B.untangent x (X.tail k) = _
  rw [Box.untangent, normal, X.cons_tail]; unfold k; rw [Mat.tp_inv, Mat.inv_mv_mv h.regTp]
  rfl

lemma ut_smul {ξ : X 3} (hn : ξ 0 < 0) {a : ℝ} (ha : 0 < a) :
    B.untangent x (a • ξ) = a • B.untangent x ξ := by
  have e : B.tangent x (a • B.untangent x ξ) = a • ξ := by rw [h.t_smul _ ha.le, h.right hn]
  rw [← e]; exact h.left (by rw [e]; exact mul_neg_of_pos_of_neg ha hn)

end Point

/-! ## Section columns and flux -/

/-- Replace bad (normal-coordinate) column. -/
def cap (A : Mat 4) (v : X 4) : Mat 4 :=
  fun i j => A.toMatrix.updateCol 0 v i j

open Mat (col)

lemma mm_col (M A : Mat 4) (j : Fin 4) : col (M.mm A) j = M.mv (col A j) := rfl

lemma cap₀ (A : Mat 4) (v) : col (cap A v) 0 = v := rfl

lemma cap₁ (A : Mat 4) (v) (j : Fin 3) : col (cap A v) j.succ = col A j.succ := by
  ext; simp [col, cap]

lemma cap_det (A : Mat 4) (ha : A.det ≠ 0) (v) :
    (cap A v).det = A.det * A.inv.mv v 0 := by
  change (A.toMatrix.updateCol 0 v).det = _
  rw [← Matrix.cramer_apply, ← Matrix.det_smul_inv_mulVec_eq_cramer _ _ (isUnit_iff_ne_zero.mpr ha)]
  rfl

/-- The map that pulls back a cylinder covector to the section:
rows are the tangential chart columns. -/
def rows (A : Mat 4) : Mat 3 4 := fun i => col A i.succ

namespace Point

variable {B : Box} {x : X 4} {g : Mat 4} (h : Point B x g)
include h

lemma t_rows (p : X 3) : B.tangent x p = (rows (B.J x)).mv (Ray.cov g 0 p) := by
  rw [h.t_eq]; rfl

lemma vol : √|(B.metric x).det| = √|g.det| * |(B.J x).det| := by
  rw [h.box, Mat.det_pull, abs_mul]
  simp [Real.sqrt_mul, Real.sqrt_sq_eq_abs]

/-- The flux involves only tangential columns despite the apparent
dependence on the full Jacobian in `B.metric`. -/
lemma flux :
    B.flux x (-1) = √|g.det| * |(cap (B.J x) (g.inv.mv dtCov)).det| := by
  rw [Box.flux, cap_det _ h.reg, h.dU, dotProduct_comm, dtCov_dot, h.time, h.vol,
    mul_one, abs_mul, abs_neg, abs_of_pos h.pos]
  ring

end Point

/-! ## Chart estimates -/

section
variable {B : Box} (h : B.Valid) {x : X 4}
include h

lemma unit_time (hx : x ∈ B.dom)
    (ht : ∃ t, ∀ x ∈ B.dom, B.y x 0 = t + x 1) (hd : B.D x = axis (X 4) 1) :
    B.gen x 0 = 1 := by
  obtain ⟨t, ht⟩ := ht
  have e : (fun x => B.y x 0) =ᶠ[𝓝 x] (fun x => t + x 1) :=
    (eventually_mem_set.mpr (h.open_dom.mem_nhds hx)).mono ht
  rw [Box.gen, hd, Mat.mv_axis_apply, Box.J, jac_apply, ← pd_apply _ ((h.smooth_y _ hx).diff le_top)]
  exact (pd_congr _ e).trans <|
    pd_of _ (((Axes.coord (E := X 4) (1 : Fin 4)).hasFDerivAt).const_add t)

lemma pd_J (hx : x ∈ B.dom) (i j : Fin 4) :
    pd i (pd j B.y) x = col (pd j B.J x) i := by
  have s : CAt 2 B.y x := (h.smooth_y _ hx).lower le_top
  rw [pd_comm i j s]
  exact funext fun a => (pd_jac_apply s j a i).symm
end

variable {R K : Scale} {b : ℋ Slab} {B : ℋ Box}
variable {x x' : ℋ (X 4)}

lemma zone_convex (h : Short R b) : Ev (Convex ℝ b.zone) := by
  evt [h.interval] with hi
  exact (hi.convex.linear_preimage (Axes.coord (E := X 4) (0 : Fin 4)).toLinearMap).inter
    ((convex_closedBall b.x b.r).linear_preimage (X.tailL 3).toLinearMap)

lemma chart_lip {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : ℋ (Set (X 4))} {f : ℋ (X 4 → F)}
    (hc : Ev (Convex ℝ S)) (hx : Ev (x ∈ S)) (hx' : Ev (x' ∈ S))
    (h : ∀ z : ℋ (X 4), Ev (z ∈ S) →
      Ev (DifferentiableAt ℝ f z) ∧ ∀ i : Fin 4, R.g.Dom (pd i f z) 1) :
    R.g.Dom (f x - f x') ‖x - x'‖ := by
  have q := Gauge.dom_segment (x := x') (y := x) (fun z hz => h z
    (by evt [hc, hx, hx', hz] with c x x' hz; exact c.segment_subset x' x hz))
  simpa only [one_mul] using q

namespace Section
variable (h : Section R b B)
include h

lemma patch (hx : Ev (x ∈ b.zone)) : Ev (x ∈ B.patch) := by
  evt [h.cover, hx] with c hx; exact c hx

lemma covered (hx : Ev (x ∈ b.zone)) :
    Ev (B.inv x ∈ B.dom ∧ B.y (B.inv x) = x) := by
  evt [h.valid, h.patch hx] with v hx; exact v.land hx

/-- Tangential columns have low-cost first derivatives. -/
lemma col_pd (hx : Ev (x ∈ B.dom)) (j : Fin 3) (i : Fin 4) :
    R.g.Dom (pd i (pd j.succ B.y) x) 1 := by
  evrw [(h.valid.and hx).mono (fun a => pd_J a.1 a.2 i j.succ)]
  exact (Bd.zero_iff.mp (h.djac hx j)).tp.coord i

lemma col_lip (hx : Ev (x ∈ B.dom)) (hx' : Ev (x' ∈ B.dom)) (j : Fin 3) :
    R.g.Dom (col (B.J x) j.succ - col (B.J x') j.succ) ‖x - x'‖ := by
  apply chart_lip (f := pd j.succ B.y) h.convex hx hx'
  intro z hz
  refine ⟨?_, h.col_pd hz j⟩
  evt [h.valid, hz] with v hz
  exact ((v.smooth_y _ hz).pd _ le_top).diff le_rfl

lemma metric_lip (hx : Ev (x ∈ b.zone)) (hx' : Ev (x' ∈ b.zone)) :
    R.g.Dom (b.g x - b.g x') ‖x - x'‖ := by
  apply chart_lip (zone_convex h.toShort) hx hx'
  intro z hz
  refine ⟨(h.temporal_zone hz).mono (fun t => t.smooth.diff le_top), fun i => ?_⟩
  simpa [pd] using (h.metric_basic .refl hz).2.eval (.const (axis (X 4) i))

section
variable (hx : Optical b B x)
include hx

lemma point : Ev (Point B x (b.g (B.y x))) := by
  evt [h.valid, hx.dom, h.metric, h.zone hx.core, h.depth, h.generator, h.time,
    (h.adm .refl hx.core).temporal] with v d g z f gen t temp
  exact ⟨v, d, g _ z, temp, f _ d, gen _ d,
    unit_time v d t (gen _ d)⟩

lemma metric_adm : R.g.Adm (b.g (B.y x)) := h.adm .refl hx.core

lemma jac_bd : R.g.Dom (B.J x) 1 := Bd.zero_iff.mp (h.jac hx.dom)

lemma inv_bd : R.g.Dom (B.J x).inv 1 := Bd.zero_iff.mp (h.inv hx.dom)

lemma metric_bd : R.g.Dom (B.metric x) 1 := by
  evrw [(h.point hx).mono (fun a => a.box)]
  simpa using (h.metric_adm hx).bd.pull (h.jac_bd hx)

lemma metric_inv : R.g.Dom (B.metric x).inv 1 := by
  evrw [(h.point hx).mono (fun a => congrArg Mat.inv a.box |>.trans (Mat.inv_pull _ _))]
  simpa using (h.metric_adm hx).inv.pull (h.inv_bd hx).tp

lemma metric_det : R.Mag 0 (B.metric x).det :=
  ⟨(Bd.zero_iff.mpr (h.metric_bd hx)).det₀,
    (Bd.zero_iff.mpr (h.metric_inv hx)).det_lo ((h.point hx).mono fun a => a.box_ok.det)⟩

lemma lapse : R.Mag 0 (B.L x 0) := by
  have det : R.Lo 0 (B.metric x).inv.det := by
    simp only [Mat.det_inv]
    dominance only [h.metric_det hx]
  have axis_mag (i) : R.Mag 0 (axis (X 4) i) := by
    have hn : axis (X 4) i ≠ 0 := by intro e; simpa [axis_apply] using congrFun e i
    dominance! only [norm_pos_iff.mpr hn]
  have v := (Bd.zero_iff.mpr (h.metric_inv hx)).mag_mv det (axis_mag 0)
  evrw [(h.point hx).mono (fun a => a.raise), (h.point hx).mono (fun a => a.D)] at v
  dominance only [v, axis_mag 1]

lemma gen_eq : Ev (B.gen x = col (B.J x) 1) := by
  evt [h.point hx] with a
  rw [Box.gen, a.D]
  ext; exact Mat.mv_axis_apply ..

lemma genP_eq : Ev (B.genP x = X.tail ((b.g (B.y x)).mv (B.gen x))) :=
  (h.point hx).mono fun a => by rw [Box.genP, a.metric]

lemma rows_bd : R.g.Dom (rows (B.J x)) 1 :=
  Gauge.Dom.pi (fun i => (h.jac_bd hx).tp.coord i.succ)
end
end Section

/-! ## Two-point estimates -/

/-- Two objects are close at size d, and both are ≲ 1.
We use the `Twin` API for nonlinear combinations of pairs. -/
abbrev Link (R : Scale) (d : ℋ ℝ) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (x y : ℋ F) : Prop :=
  R.g.Twin 0 (fun _ : ℝ => x) (fun _ => y) 0 (fun _ => 1) d

variable {p p' ξ ξ' : ℋ (X 3)} {d : ℋ ℝ}

namespace Link
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {A A' : ℋ (Mat 4)} {q q' : ℋ ℝ}

lemma refl {x : ℋ F} (hx : R.g.Dom x 1) : Link R d x x :=
  .pair hx hx (by dominance only [Ev.all (sub_self x)])

lemma mv {n} {C C' : ℋ (Mat n 4)}
    (h : Link R d C C') (hx : Link R d x x') :
    Link R d (C.mv x) (C'.mv x') :=
  h.bilinear hx Mat.clmEquiv.toContinuousLinearMap

lemma det (h : Link R d A A') : Link R d A.det A'.det :=
  .pair (by simpa using h.left.val.det) (by simpa using h.right.val.det)
    (by simpa using h.left.val.det_sub h.right.val h.diff)

lemma abs (h : Link R d q q') : Link R d |q| |q'| :=
  .pair h.left.val.norm h.right.val.norm
    (h.diff.mono_left (Ev.all (abs_abs_sub_abs_le_abs_sub q q')))

lemma length (h : Link R d p p') : Link R d (len p) (len p') :=
  .pair h.left.val.len h.right.val.len
    (h.diff.len.mono_left (Ev.all ((abs_len_sub_len_le p p').trans (le_abs_self _))))

lemma cols (h : ∀ j, Link R d (col A j) (col A' j)) : Link R d A A' :=
  .pi fun i => .pi fun j => (h j).apply i

lemma cons (hq : Link R d q q') (hp : Link R d p p') :
    Link R d (X.cons q p) (X.cons q' p') :=
  (hq.prodMk hp).clm (X.consEquiv 3).toContinuousLinearEquiv.toContinuousLinearMap

lemma bil (ha : Link R d A A') (hx : Link R d x x') :
    Link R d (A.bil x x) (A'.bil x' x') := by
  simp only [Mat.bil_eq_dot]
  exact hx.bilinear (ha.mv hx) (dotCLM _)

end Link

/-- Close at size d. For bare differences, no size assumption. -/
abbrev Close (K : Scale) (d : ℋ ℝ) {F : Type} [NormedAddCommGroup F] (v w : ℋ F) :=
  K.g.Dom (v - w) d

namespace Close
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {u u' u'' : ℋ E} {v v' : ℋ F}

lemma self (K : Scale) (u u' : ℋ E) : Close K ‖u - u'‖ u u' := Gauge.Dom.self_norm

lemma rfl : Close K d u u := by unfold Close; simp only [sub_self]; dominance only

lemma symm (h : Close K d u u') : Close K d u' u := by
  simpa only [neg_sub] using h.neg

lemma tri (h : Close K d u u') (h' : Close K d u' u'') : Close K d u u'' := by
  simpa only [sub_add_sub_cancel] using h.add h'

lemma tiny (h : Close K d u u') (hd : ¬ K.Lo 0 d) : ¬ K.Lo 0 (u - u') := by
  dominance only [h, hd]

lemma lo (h : Close K d u u') (hd : ¬ K.Lo 0 d) (hu : K.Lo 0 u) : K.Lo 0 u' := by
  dominance only [h, hd, hu]

lemma mag (h : Close K d u u') (hd : ¬ K.Lo 0 d) (hu : K.Mag 0 u) : K.Mag 0 u' := by
  dominance only [h, hd, hu]

lemma pair (hu : Close K d u u') (hv : Close K d v v') :
    Close K d (u, v) (u', v') := hu.prodMk hv

lemma fst {q q' : ℋ (E × F)} (h : Close K d q q') : Close K d q.1 q'.1 :=
  Gauge.Dom.fst h

lemma snd {q q' : ℋ (E × F)} (h : Close K d q q') : Close K d q.2 q'.2 :=
  Gauge.Dom.snd h

lemma cons {n} {q q' : ℋ ℝ} {y y' : ℋ (X n)} (hq : Close K d q q') (hy : Close K d y y') :
    Close K d (X.cons q y) (X.cons q' y') := by
  simpa only [X.cons_sub] using Gauge.Dom.cons hq hy

lemma coord {n} {y y' : ℋ (X n)} (h : Close K d y y') (i) : Close K d (y i) (y' i) :=
  Gauge.Dom.coord h i

lemma tail {n} {y y' : ℋ (X (n + 1))} (h : Close K d y y') :
    Close K d (X.tail y) (X.tail y') := Gauge.Dom.tail h
end Close

/-! ## Room for perturbations -/

variable {s t t' : ℋ ℝ} {z : ℋ (Ray.Phase 3)}

lemma Input.ne (hz : Input K b z) : Ev (z.2 ≠ 0) := hz.mag.lo.ne_zero

lemma Landing.when (hl : Landing K b B s z x ξ) : Ev (B.y x 0 ∈ b.I) := hl.output.core.1

lemma Room.mem (hr : Room K b t) : Ev (t ∈ b.I) := by
  obtain ⟨_, _, r⟩ := hr
  exact r.mono fun a => a.2 ⟨sub_le_self _ a.1.le, le_add_of_nonneg_right a.1.le⟩

lemma Room.move (hr : Room K b t) (hd : ¬ K.Lo 0 (t' - t)) : Room K b t' := by
  obtain ⟨r, l, e⟩ := hr
  have q : Ev (|t' - t| ≤ r / 2) := by dominance only [hd, l, (Ev.and_iff.mp e).1]
  refine ⟨r / 2, by dominance only [l], ?_⟩
  evt [e, q] with a d
  refine ⟨half_pos a.1, ?_⟩
  rintro x ⟨hx, hx'⟩; apply a.2
  constructor <;> price only [hx, hx', d]

lemma Short.room_radius (h : Short R b) (hr : Room K b t) : K.Lo 0 b.r := by
  have ht := hr.mem
  obtain ⟨r, l, e⟩ := hr
  have hp : Ev (t + r ∈ b.I) := by
    evt [e] with a; exact a.2 ⟨by price only [a.1], le_rfl⟩
  have le : Ev (|r| ≤ b.r) := by
    have one : Ev (1 ≤ R.val) := by dominance only
    evt [h.small ht hp, one] with d o; price only [d, o]
  dominance only [l, le]

lemma Short.room_near (h : Short R b) (hr : Room K b t) {y y' : ℋ (X 3)}
    (hy : Near b y) (hd : ¬ K.Lo 0 (y' - y)) : Near b y' := by
  obtain ⟨a, ha, q⟩ := near_ball hy
  apply q; simp only [dist_eq_norm]
  dominance only [h.room_radius hr, h.pos, ha, hd]

lemma Short.room_core (h : Short R b) (hx : Core b x) (hr : Room K b (x 0))
    (hd : ¬ K.Lo 0 (x' - x)) : Core b x' ∧ Room K b (x' 0) := by
  have c := Close.self K x' x
  have e : ¬ K.Lo 0 ‖x' - x‖ := by dominance only [hd]
  have r := hr.move ((c.coord 0).tiny e)
  exact ⟨⟨r.mem, h.room_near hr hx.2 (c.tail.tiny e)⟩, r⟩

/-- Chart continuation on a ball. The domain is open and its intersection with
the ball agrees with that of a compact set (`B.inv '' C`). Use connectedness. -/
lemma chart_open {B : Box} {x : X 4} {r : ℝ} {C : Set (X 4)}
    (h : B.Valid) (hx : x ∈ B.dom) (hr : 0 ≤ r) (hc : IsCompact C) (hs : C ⊆ B.patch)
    (hm : Set.MapsTo B.y (Metric.closedBall x r ∩ B.dom) C) :
    Metric.closedBall x r ⊆ B.dom := by
  have closed := (hc.image_of_continuousOn (f := B.inv) (fun y hy =>
    (h.smooth_inv _ (hs hy)).continuousAt.continuousWithinAt)).isClosed
  have neg (y) (hn : y ∉ B.dom) : y ∈ (B.inv '' C)ᶜ := by
    rintro ⟨z, hz, rfl⟩; exact hn (h.land (hs hz)).1
  intro y hy; by_contra hn
  obtain ⟨z, hz, zd, zo⟩ := (convex_closedBall x r).isPreconnected _ _ h.open_dom closed.isOpen_compl
    (fun w _ => Classical.or_iff_not_imp_left.mpr (neg w))
    ⟨x, Metric.mem_closedBall_self hr, hx⟩ ⟨y, hy, neg _ hn⟩
  exact zo ⟨_, hm ⟨hz, zd⟩, h.inv_y zd⟩

/-! Span inequality. Along U(t) monotone, derivative ≳1 on any power-smaller
time interval about a landing. This implies a co-Lipschitz estimate, based
at the landing, on the entire interval. -/

open Set in
lemma part_mvt {f : ℝ → ℝ} {S : Set ℝ} {x y a : ℝ}
    (hi : S.OrdConnected) (hf : ∀ t ∈ S, DifferentiableAt ℝ f t) (hm : MonotoneOn f S)
    (hx : x ∈ S) (hy : y ∈ S) (ha : 0 < a) (ha' : a ≤ 1) :
    ∃ z ∈ S, |z - x| ≤ a*|y - x| ∧ |a * (y - x) * deriv f z| ≤ |f y - f x| := by
  let m := x + a*(y - x)
  have diff : m - x = a*(y - x) := add_sub_cancel_left _ _
  have mid : m ∈ uIcc x y := by unfold m; rw [mem_uIcc]; price only [ha, ha']
  have sub := hi.uIcc_subset hx hy
  obtain ⟨z, hz, e⟩ := domain_mvt (fun t ht => (hf t ht).hasFDerivAt.hasFDerivWithinAt)
    hi.convex hx (sub mid)
  rw [segment_eq_uIcc] at hz
  rw [fderiv_eq_smul_deriv, smul_eq_mul, diff] at e
  refine ⟨z, hi.uIcc_subset hx (sub mid) hz, (abs_sub_left_of_mem_uIcc hz).trans ?_, ?_⟩
  · rw [diff, abs_mul, abs_of_pos ha]
  rw [← e]
  exact abs_sub_left_of_mem_uIcc ((hm.mono sub).mapsTo_uIcc mid)

lemma base_span {f : ℋ (ℝ → ℝ)} {S : ℋ (Set ℝ)} {x y : ℋ ℝ}
    (hi : Ev S.OrdConnected)
    (hf : Ev ((∀ t ∈ S, DifferentiableAt ℝ f t) ∧ MonotoneOn f S))
    (hx : Ev (x ∈ S)) (hy : Ev (y ∈ S)) (hb : K.g.Dom (y - x) 1)
    (der : ∀ z : ℋ ℝ, Ev (z ∈ S) → ¬ K.Lo 0 (z - x) → K.Lo 0 (deriv f z)) :
    K.g.Dom (y - x) (f y - f x) := by
  by_contra bad
  -- Go only this fraction of the way, still large against
  -- |f y - f x| / |y - x| under the counterhypothesis.
  let a : ℋ ℝ := √(|f y - f x|/|y - x|) + K.val⁻¹
  have sm : ¬ K.Lo 0 a := by unfold a; dominance only [bad]
  have le : Ev (a ≤ 1) := by dominance only [sm]
  have pos : Ev (0 < a) := Ev.all (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (inv_pos.mpr K.pos))
  have m : Ev (∃ z ∈ S, |z - x| ≤ a*|y - x| ∧ |a * (y - x) * deriv f z| ≤ |f y - f x|) := by
    evt [hi, hf, hx, hy, pos, le] with hi hf hx hy hp hl; exact part_mvt hi hf.1 hf.2 hx hy hp hl
  obtain ⟨z, hz, est⟩ := Ev.exists_and.mp m
  obtain ⟨upper, lower⟩ := Ev.and_iff.mp est
  have d := der z hz (by dominance only [sm, hb, upper])
  unfold a at lower
  dominance only [d, lower, bad]

/-- A monotone function satisfying the span estimate from `t` reaches
nearby values if the domain has room at `t`. -/
lemma near_ivt {f : ℋ (ℝ → ℝ)} {u : ℋ ℝ} (hr : Room K b t)
    (hf : Ev ((∀ x ∈ b.I, DifferentiableAt ℝ f x) ∧ MonotoneOn f b.I))
    (co : ∀ x : ℋ ℝ, Ev (x ∈ b.I) → K.g.Dom (x - t) (f x - f t))
    (hu : ¬ K.Lo 0 (u - f t)) :
    ∃ t' : ℋ ℝ, Ev (t' ∈ b.I) ∧ Ev (f t' = u) ∧ ¬ K.Lo 0 (t' - t) := by
  have ht := hr.mem
  obtain ⟨r, l, e⟩ := hr
  have pair : Ev (t - r ∈ b.I ∧ t + r ∈ b.I) := by
    evt [e] with a
    have d : t - r ≤ t + r := by price only [a.1]
    exact ⟨a.2 ⟨le_rfl, d⟩, a.2 ⟨d, le_rfl⟩⟩
  have c := co _ (Ev.and_iff.mp pair).1
  have d := co _ (Ev.and_iff.mp pair).2
  evrw [Ev.all (show t - r - t = -r by ring)] at c
  simp only [add_sub_cancel_left] at d
  have p : Ev (|u - f t| < |f (t - r) - f t|) := by dominance only [hu, c, l]
  have q : Ev (|u - f t| < |f (t + r) - f t|) := by dominance only [hu, d, l]
  have ex : Ev (∃ x ∈ b.I, f x = u) := by
    evt [hf, e, ht, pair, p, q] with h a ht pair p q
    have left := h.2 pair.1 ht (sub_le_self _ a.1.le)
    have right := h.2 ht pair.2 (le_add_of_nonneg_right a.1.le)

    have mid : u ∈ Set.Icc (f (t - r)) (f (t + r)) := by
      constructor <;> price only [left, right, p, q]
    obtain ⟨x, hx, fx⟩ := intermediate_value_Icc (by price only [a.1])
      (fun z hz => (h.1 z (a.2 hz)).continuousAt.continuousWithinAt) mid
    exact ⟨x, a.2 hx, fx⟩
  obtain ⟨z, hz, ez⟩ := Ev.exists_and.mp ex
  have cz := co z hz; evrw [ez] at cz
  exact ⟨z, hz, ez, by dominance only [cz, hu]⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Seam
