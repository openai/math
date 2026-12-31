module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.FluxAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Steer.Tune.Tune
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Eye.Spherical
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.AngularOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Steer.Tune.TuneCalc

/-!
# Calibrating the steering readings

How to recover wind and gravity responses from solver traces
in EF panels. Also: encoding the polynomial designs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Steer.Tune

set_option autoImplicit false

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Matrix Sphere Spec Bichar Cyl
open scoped Topology ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

/-! ## Gravity -/

lemma displacement_eq (g h : Fabric) (i : Bool) (x : V 3) :
    Eye.displacement g h i x = -value h i x 0.1 / deriv (value g i x) 0.1 := by
  unfold value
  rw [deriv_div_const, ← neg_div, div_div_div_cancel_right₀ (by norm_num)]
  rfl

/-- Abstract EF radial calculation. Translate the radial coordinate;
`d` is the constant lag slope. -/
lemma ef_heat {b q f v : ℝ → ℝ} {c κ d w : ℝ} {i : Bool} {g h : Fabric} {x : V 3}
    (cb : ContDiffAt ℝ 2 b c) (cq : ContDiffAt ℝ 2 q c)
    (q0 : q c = 0) (q' : deriv q c = κ) (hb : b c ≠ 0) (hk : κ ≠ 0)
    (dv : HasDerivAt v w c) (df : DifferentiableAt ℝ f c)
    (eff : ∀ᶠ y in 𝓝 c, let r := y + (0.1 - c)
      value g i x r = b y * q y ∧
      area g i x r = b y * (1 + d * q y * 2) ∧
      value h i x r = b y * (v y + q y * (2 * f y)) ∧
      area h i x r = b y * (2 * f y + d * (v y + q y * (2 * f y)) * 2)) :
    heat g h i x = w - (deriv (deriv q) c / κ) * v c := by
  have t : c + (0.1 - c) = 0.1 := add_sub_cancel _ _
  have shift {p F : ℝ → ℝ} {y r : ℝ} (hp : HasDerivAt p r y)
      (e : (fun y => F (y + (0.1 - c))) =ᶠ[𝓝 y] p) : deriv F (y + (0.1 - c)) = r :=
    (deriv_comp_add_const ..).symm.trans (hp.congr_of_eventuallyEq e).deriv
  have e : (fun y => deriv (value g i x) (y + (0.1 - c))) =ᶠ[𝓝 c]
      fun y => deriv b y * q y + b y * deriv q y := by
    filter_upwards [cb.eventually (by decide), cq.eventually (by decide),
      eff.eventually_nhds] with y by' qy h
    exact shift (((by'.differentiableAt (by decide)).hasDerivAt).mul
      (qy.differentiableAt (by decide)).hasDerivAt) (h.mono fun _ h => h.1)
  have db := (cb.differentiableAt (by decide)).hasDerivAt
  have dq := (cq.differentiableAt (by decide)).hasDerivAt
  have ddb := (cb.derivWithin (m := 1) le_rfl).differentiableAt_one.hasDerivAt
  have ddq := (cq.derivWithin (m := 1) le_rfl).differentiableAt_one.hasDerivAt
  have g'' := shift ((ddb.mul dq).add (db.mul ddq)) e
  have a' := shift (db.mul (((dq.const_mul d).mul_const 2).const_add 1)) (F := area g i x)
    (eff.mono fun _ h => h.2.1)
  have v' := shift (db.mul (dv.add (dq.mul (df.hasDerivAt.const_mul 2)))) (F := value h i x)
    (eff.mono fun _ h => h.2.2.1)
  obtain ⟨_, e₁, e₂, e₃⟩ := eff.self_of_nhds
  have g' := e.self_of_nhds
  dsimp only at g'
  rw [heat, displacement_eq, ← t, g'', g', a', v', e₁, e₂, e₃]
  simp only [Pi.add_apply, Pi.mul_apply, q0, q', mul_zero, zero_mul, zero_add, add_zero, mul_one]
  field_simp
  ring

variable {S : Box} (H : S.High 20) (i : Bool) (g : SO)

def slice (S : Box) (i : Bool) (y : ℝ) : ℝ × ℝ := (-S.lag i y, y)

include H in
lemma board : ∀ᶠ y in 𝓝 (S.p.c i), y < S.top i ∧ ∀ (h : Fabric),
    let r := y + (0.1 - S.p.c i)
    let M := (S.panel i).read (met h) (slice S i y) g
    value h i g.ang r = M 0 0 / 2 ∧ area h i g.ang r = - M 0 1 + 0.01 * M 0 0 := by
  filter_upwards [gt_mem_nhds (H.c_lt_top i), (H.radius_near_c i).eventually_nhds,
    Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 0.03)] with y hy hr hc
  refine ⟨hy, ?_⟩
  intro h r M
  let t := slice S i y
  let L := Eye.G h i (Eye.pt r g.ang)
  have height : t.2 < S.top i := hy
  have frame := ((H.good height).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).frame_mulVec (t := t) g
  have pt : (S.portal i).panel.atFrame t g = Eye.pt r g.ang := by
    rw [Panel.atFrame, Portal.panel_point]
    have er : (S.portal i).radius t.2 = r := hr.self_of_nhds.trans (by dsimp [r]; ring)
    rw [er]
    simp [t, slice, Box.lag, Eye.pt]
  have pull : M = pull L ((S.portal i).panel.frame t g) := by
    change (S.panel i).read _ t _ = _
    rw [Panel.read, S.atFrame, H.frame height, pull_mul, pull_into, pt]
    simp [Eye.pt, L, Eye.G]
  have d : deriv (S.portal i).lag t.2 = 0.01 :=
    H.dlag_mark i (by rwa [Metric.mem_ball, Real.dist_eq] at hc)
  change S.radius i =ᶠ[𝓝 y] fun x => 0.1 + (x - S.p.c i) at hr
  have dr : deriv (S.portal i).radius t.2 = 1 :=
    hr.deriv_eq.trans (by simp)
  rw [H.σ, d, dr] at frame
  have v : (S.portal i).panel.frame t g *ᵥ Pi.single 0 1 = Eye.T := by
    simp [single_pack4_zero, frame, Eye.T]
  have w : (S.portal i).panel.frame t g *ᵥ Pi.single 1 1 =
      tx 0 g.ang + (0.01 : ℝ) • Eye.T := by
    simp [single_pack4_one, frame, Eye.T, ← tx_smul, ← tx_add]
  rw [← bil_single M, ← bil_single M, pull, bil_pull, bil_pull, v, w, Eye.bil_TT]
  refine ⟨rfl, ?_⟩
  rw [bil_add_right, bil_smul_right, Eye.bil_TT, Eye.bil_T, neg_add,
    add_assoc, neg_add_cancel, add_zero]
  rfl

variable {m : ℕ}

def SliceRead (S : Box) (i : Bool) (y : ℝ) (h : Fabric) (p : Polar m) : Prop :=
  ∀ g, (S.panel i).read (met h) (slice S i y) g =
    S.b i y • realMat 0 (Polar.eval (S.q i y) g p)

variable {i} {y : ℝ} {h : Fabric} {p : Polar m}

lemma SliceRead.ss (r : SliceRead S i y h p) :
    (S.panel i).read (met h) (slice S i y) g 0 0 =
      S.b i y * (2 * ((p.1.2.1 g).re + S.q i y * (2 * (p.1.1 g).re))) := by
  rw [r, Matrix.smul_apply, realMat_apply, part_zero, Polar.eval_apply, Source.eval_apply,
    join_ss, Polar.asSource_apply]
  congr 1
  simp [Data.eval_apply]
  ring

lemma SliceRead.sy (r : SliceRead S i y h p) :
    (S.panel i).read (met h) (slice S i y) g 0 1 =
      S.b i y * (-(2 * (p.1.1 g).re)) := by
  rw [r, Matrix.smul_apply, realMat_apply, part_zero, Polar.eval_apply, Source.eval_apply,
    join_sy, Polar.asSource_apply]
  simp [Data.eval_apply]

lemma SliceRead.sa (r : SliceRead S i y h p) (j : Fin 2) :
    (S.panel i).read (met h) (slice S i y) g 0 j.succ.succ =
      S.b i y * (p.1.2.2 g j).re := by
  rw [r, Matrix.smul_apply, realMat_apply, part_zero, Polar.eval_apply, Source.eval_apply,
    join_sa, Polar.asSource_apply]
  rfl

lemma a_slice : S.a i (slice S i y) = S.b i y := by simp [Box.a, Box.b, slice]

def ratio (S : Box) (i : Bool) : ℝ :=
  deriv (deriv (S.q i)) (S.p.c i) / S.p.κ i

include H in
lemma heat_read {p : ℝ → Polar m} {u : Spec.Data m}
    (d : HasDerivAt (fun y => (p y).1) u (S.p.c i))
    (r : ∀ᶠ y in 𝓝 (S.p.c i), SliceRead S i y h (p y)) :
    heat S.g h i g.ang = (u.2.1 g).re - ratio S i * ((p (S.p.c i)).1.2.1 g).re := by
  let c := S.p.c i
  have hc := H.c_lt_top i
  have reg : Radial.RegularAt 2 (fun _ : ℝ => S.p.rad i) 0 c :=
    H.pair.smooth.high _ _ _ ((H.of_le (m := 2) (by decide) le_rfl).small _) hc
  have cd {f : ℝ → ℝ} (h : ContDiffAt ℝ 2 (fun u : ℝ × ℝ => f u.2) (0, c)) :
      ContDiffAt ℝ 2 f c := h.comp (f := fun y => (0, y)) c (contDiffAt_const.prodMk contDiffAt_id)
  have cb : ContDiffAt ℝ 2 (S.b i) c :=
    (((H.lag_cd i hc).of_le (by decide)).exp.div (cd reg.R) (H.R_pos hc).ne').pow 2
  let L : Scalar m →L[ℝ] ℝ := Complex.reCLM.comp ((Angular.eval g).restrictScalars ℝ)
  have dv := L.hasFDerivAt.comp_hasDerivAt _ d.snd.fst
  have df := L.hasFDerivAt.comp_hasDerivAt _ d.fst
  refine ef_heat (q := S.q i) (f := fun y => ((p y).1.1 g).re)
    (v := fun y => ((p y).1.2.1 g).re) (d := 0.01) cb (cd reg.q) (H.pair.q_c _)
    (H.pair.frozen _ _ hc).dq.deriv (H.b_pos hc).ne' (H.pair.κ_pos i).ne'
    dv df.differentiableAt ?_
  filter_upwards [r, board H i g] with y ry h
  have base : (S.panel i).read (met S.g) (slice S i y) g =
      S.a i (slice S i y) • baseMat (S.q i y) :=
    (H.view (t := slice S i y) i h.1 g).eqn
  dsimp only
  rw [(h.2 _).1, (h.2 _).2, (h.2 _).1, (h.2 _).2, base, a_slice, ry.ss, ry.sy]
  rw [Matrix.smul_apply, Matrix.smul_apply,
    show baseMat (S.q i y) 0 0 = 2 * S.q i y from rfl,
    show baseMat (S.q i y) 0 1 = -1 from rfl, smul_eq_mul, smul_eq_mul]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-! ## Wind -/

def vPart (v : Scalar m) (g : SO) : ℝ := 2 * (v g).re

def zPart (w : Spec.Vec m) (g : SO) : V 2 := fun j => (w g j).re

lemma framed (κ : ℝ) (v : Scalar m) (z : Spec.Vec m) :
    Eye.framed κ (vPart v) (zPart z) g = zPart ((-κ⁻¹) • gr v - z) g := by
  have hd : HasFDerivAt (fun ξ => vPart v (g * SO.r ξ))
      ((2 : ℝ) • Complex.reCLM.comp (fderiv ℝ (v.read g) 0)) 0 :=
    (Complex.reCLM.hasFDerivAt.comp _ (v.d_read g 0).hasFDerivAt).const_mul 2
  funext j
  rw [Eye.framed, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    zPart, zPart, Angular.sub_apply, Angular.real_smul_apply,
    Pi.sub_apply, Pi.smul_apply, gr_apply]
  beta_reduce
  rw [Angular.D_apply, pd]
  rw [hd.fderiv, Complex.sub_re]
  congr 1
  simp
  ring

include H in
lemma wind_read (r : SliceRead S i (S.p.c i) h p) (cd : ∀ x ∈ X, ContDiffAt ℝ 3 h x) :
    Eye.read S.g h i g.ang =
      g.up *ᵥ zPart ((-(S.p.κ i)⁻¹) • gr p.1.2.1 - p.1.2.2) g := by
  rw [← g.up_down (Eye.tangent _ _ _ g.rad_ang),
    Eye.ef H i g h cd (vPart p.1.2.1) (zPart p.1.2.2), framed]
  · intro _
    rw [show Eye.cut S i = slice S i (S.p.c i) from rfl, a_slice, r.ss,
      show S.q i _ = 0 from H.pair.q_c i, zero_mul, add_zero]
    rfl
  · intro _ _
    rw [show Eye.cut S i = slice S i (S.p.c i) from rfl, a_slice, r.sa]
    rfl

/-! ## Joint sensor -/

public abbrev Dial (m : ℕ) := Scalar m × Spec.Vec m

open ContinuousLinearMap (fst snd)

public def caliper (S : Box) (m : ℕ) (i : Bool) : Spec.Data m →L[ℝ] Dial m :=
  let v := (fst ..).comp (snd ℝ (Scalar m) (Dial m))
  ((fst ..) - (ratio S i) • v).prod
    ((-(S.p.κ i)⁻¹) • ((gr.restrictScalars ℝ).comp v) - (snd ..).comp (snd ..))

lemma dial (u : Spec.Data m) :
    caliper S m i u = (u.1 - (ratio S i) • u.2.1, (-(S.p.κ i)⁻¹) • gr u.2.1 - u.2.2) := rfl

public lemma caliper_fair (v : Scalar m) (z) : caliper S m i (v, 0, z) = (v, -z) := by
  simp [dial]

def showAt (g : SO) (w : Dial m) : ℝ × V 3 :=
  ((w.1 g).re, g.up *ᵥ zPart w.2 g)

def frame (x : V 3) : SO := if hx : rad x = 1 then (SO.exists_ang hx).choose else 1

lemma frame_ang {x} (hx : rad x = 1) : (frame x).ang = x := by
  rw [frame, dite_eq_left hx]
  exact (SO.exists_ang hx).choose_spec

lemma z_add (v w : Spec.Vec m) : zPart (v + w) g = zPart v g + zPart w g := by
  funext
  simp [zPart]

lemma z_smul (c : ℝ) (w : Spec.Vec m) : zPart (c • w) g = c • zPart w g := by
  funext
  simp [zPart]

public def display : (Bool → Dial m) →ₗ[ℝ] Pattern where
  toFun w i x := showAt (frame x) (w i)
  map_add' v w := by funext i x; simp [showAt, z_add, mulVec_add]
  map_smul' c v := by funext i x; simp [showAt, z_smul, mulVec_smul]

include H in
public lemma decode {k : Fin 2 → Motion} {u : Bool → Drum.Strike m}
    (r : ∀ i, Gate.Read S 0 k i (u i)) (cd : ∀ x ∈ X, ContDiffAt ℝ 3 h x)
    (eq : ∀ x ∈ X, met h x = (k 0).g x) (i : Bool) (x) (hx : rad x = 1) :
    answer S.g h i x =
      display (fun i => caliper S m i (Drum.pitch (u i))) i x := by
  obtain ⟨p, e, d, s⟩ := r i
  have near : ∀ᶠ y in 𝓝 (S.p.c i), SliceRead S i y h (p y) := by
    filter_upwards [s] with y hy
    intro g
    rw [Panel.read, eq _ (S.atFrame_ne i _ g), ← Panel.read, ← a_slice, slice,
      hy, neg_zero, zero_mul, Complex.exp_zero, one_smul]
  change _ = showAt (frame x) (caliper S m i (Drum.pitch (u i)))
  conv_lhs => rw [← frame_ang hx]
  rw [answer, heat_read H _ d near, wind_read H _ near.self_of_nhds cd, e,
    dial, Drum.pitch_apply, showAt]
  simp

/-! ## Designs -/

public lemma display_iso (w : Bool → Dial 0) : ∃ v, display w = iso v := by
  refine ⟨fun i => ((w i).1 1).re, ?_⟩
  funext i x
  change showAt (frame x) (w i) = (_, 0)
  have z : zPart (w i).2 (frame x) = 0 := by
    rw [Subsingleton.elim (w i).2 0]
    funext
    rw [zPart, Angular.zero_apply]
    rfl
  rw [showAt, z, mulVec_zero, (w i).1.const_val _ 1]

open Sphere.Steer

lemma encode (m : Pole.Mark) : ∃ w : Dial 4,
    ∀ g, showAt g w = (Pole.heat m g.ang, Pole.wind m g.ang) := by
  have hp : APoly 4 (Sphere.Steer.framed (Pole.reading m)) := (Pole.good_reading m).1
  have hp2 := hp.map (.snd ..)
  let a (g : SO) : ℂ := Pole.heat m g.ang
  let b (g : SO) (j : Fin 2) : ℂ := (g.upᵀ *ᵥ (-Pole.wind m g.ang)) j
  have pa : APoly 4 a := (hp2.map (.fst ..)).map Complex.ofRealCLM.toLinearMap
  have pb : APoly 4 b := IsPoly.pi fun j =>
    ((hp2.map (.snd ..)).apply j).map Complex.ofRealCLM.toLinearMap
  have la : a ∈ scalarFiber.law := by intro g h e; unfold a; rw [e]
  have lb : b ∈ vecFiber.law := by
    intro g h e
    funext
    unfold b
    rw [← SO.up_mul_rel e, ← e, transpose_mul, ← mulVec_mulVec]
    simp [mulVec, dotProduct, rel]
  refine ⟨(Angular.pick scalarFiber 4 a, -(Angular.pick vecFiber 4 b)), fun g => ?_⟩
  have z : zPart (-(Angular.pick vecFiber 4 b)) g = g.upᵀ *ᵥ Pole.wind m g.ang := by
    funext
    rw [zPart, Angular.neg_apply, Angular.pick_apply pb lb]
    simp [b, mulVec_neg]
  rw [showAt, z, g.up_down (Pole.dot_wind ..), Angular.pick_apply pa la]
  rfl

public lemma display_design (m : Marks) : ∃ w : Bool → Dial 4,
    ∀ i x, rad x = 1 → display w i x = design m i x := by
  choose w hw using fun i => encode (m i)
  exact ⟨w, fun i x hx => (hw i (frame x)).trans (by rw [frame_ang hx]; rfl)⟩

open Sphere.Steer.Pole (lift wind)

lemma lift_goal (x : V 3) : lift (Pole.goal 0 0) x = sp x := by
  funext i
  fin_cases i <;>
    simp [lift, Pole.goal, Pole.rate, Pole.sel, Pole.sign, ← Pi.single_smul] <;> ring

public lemma aim : ∃ m : Marks,
    ∀ i x, rad x = 1 → -(design m i x).2 = Eye.aim x := by
  refine ⟨fun _ => Pole.goal 0 0, fun i x hx => ?_⟩
  change -wind _ x = _
  have h := (Pole.dot x x).symm.trans (rad_eq_one.mp hx)
  have e : sp x ⬝ᵥ sp x = 1 - x 0 * x 0 := eq_sub_of_add_eq' h
  have t : (Pi.single 0 1 : V 3) = tx 1 0 := by
    funext j
    refine Fin.cases (by simp) (fun i => ?_) j
    simp
  rw [wind, lift_goal, e, ← tx_neg, neg_neg, Eye.aim, t]
  rw [show -(x 0 • sp x) = 0 - (x 0 • sp x) from (zero_sub _).symm,
    tx_sub, tx_smul, tx_sp]

/-! ## Linearity -/

include H in
public lemma combine {k l : Fabric} {a b : ℝ}
    (ch : ∀ x ∈ X, ContDiffAt ℝ 3 h x) (ck : ∀ x ∈ X, ContDiffAt ℝ 3 k x)
    (eq : ∀ x ∈ X, met l x = a • met h x + b • met k x) {x} (hx : rad x = 1) :
    answer S.g l i x = a • answer S.g h i x + b • answer S.g k i x := by
  refine answer_mix (Eye.crown H i _ hx) ((Eye.g_cd H i).of_le (by decide))
    (Eye.cd3 i ch) (Eye.cd3 i ck) hx ?_
  funext u
  rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Eye.G, Eye.G, Eye.G]
  apply smul_right_injective _ (Real.exp_pos (-2 * u 0)).ne'
  beta_reduce
  rw [smul_add, smul_comm _ a, smul_comm _ b, ← pull_into, ← pull_into, ← pull_into,
    eq _ (into_ne i u), add_pull, smul_pull, smul_pull]

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Steer.Tune
