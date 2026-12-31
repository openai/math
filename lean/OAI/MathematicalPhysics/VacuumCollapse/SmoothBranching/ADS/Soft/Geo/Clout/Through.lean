module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Geo.Clout.Clout

/-!
# Metric-column estimates

Composition through the yard gauge, including the overlap (secular)
estimate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Geo.Clout

set_option autoImplicit false

@[expose] public section
noncomputable section

open Geo.Extensions SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set
open _root_.Filter hiding map₂
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open CEFE Action
open Recipe Reflection Years Ultra WGeo
set_option linter.unusedSectionVars false
open scoped Real
open scoped FastInstances.Euclidean ComplexConjugate
open ADS.Wave CEFE.Wave Wave.WStable Booth
attribute [local instance] stage

variable [GeoExterior] [ReflectionAPI] [CovarianceAPI] [PairingAPI] [Atlas] [Theory]
  [Quantitative] [ConformalAPI] [Adapter.RawAPI] [InitialAPI] [CurvatureAPI]
variable [SecMetric] [Request] [Design] [Scene] [Dial] [Rack] [Puffer] [Yard] [Lumen] [Sparse] [YardOK] [ViewOK] [YardGate] [References] [Pace] [RackOK]

/-- rates -/
abbrev powM [UIdx] (e : ℝ) := M ^ e
abbrev P [UIdx] (e : ℝ) (c : ℂ) := powM e * ‖c‖
abbrev Jump := tx hop (0 : V 3)
abbrev go (x : V 4) := x + Jump

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
abbrev Cap (n : ℕ) (A : Hy ℝ) (f : Hy (V 4 → E)) (x : Hy (V 4)) := JetAt cuff n A f x

variable {x : Hy (V 4)} {s : Hy ℝ} {i : [UIdx] → Cal} {c : Hy ℂ}

lemma smallJet {f : Hy (V 4 → E)} (a : Yard.Small f Yard.reach)
    (u : Ev (ContDiff ℝ ∞ f)) : J √M f x := by
  intro k
  obtain ⟨e, h⟩ := a.bound k
  apply JetAt.of_bound (cap_rate e)
  filter_upwards [h, u] with _ h u
  exact ⟨u.contDiffAt.of_le Skin.finite_order, h _⟩

lemma tape : Ev Tape := by
  obtain ⟨e, h⟩ := YardOK.small.bound 0
  have a : Ev (√M * d ^ (-e) ≤ 1) := by price []
  have b : Ev (∀ s, center s → Active s) := by
    refine ev_forall.mpr fun s => ev_imp.mpr fun k => ?_
    unfold center at k; unfold Active; price [k]

  have r : Ev (2*width + 10 < d ^ (-3:ℝ) ∧ |hop| < width ∧
      2*width + M ^ (-1.002:ℝ) ≤ margin) := by unfold margin; price []
  filter_upwards [run, ViewOK.focuses, YardOK.gauge, YardGate.tracks.collar, a, b, r, h]
    with _ t f g z a b r h
  refine ⟨t, f, g, z, b _, ?_, r.1, fun y => by simpa [jnorm_zero] using (h y).trans a, r.2.1⟩
  intro s x k l
  exact (by simpa using abs_add_le (x 0 - s) s : |x 0| ≤ |x 0 - s| + |s|).trans ((add_le_add l.1.le k).trans r.2.2)

lemma smallDelta {f : Hy (V 4 → E)} (a : Yard.Small f Yard.reach)
    (u : Ev (ContDiff ℝ ∞ f)) (w : Ev (|x 0| ≤ Yard.reach)) :
    J (powM 1.25) (fun y => f (go y) - f y) x := by
  intro k
  apply JetAt.of_bound (.refl _)
  filter_upwards [u, w, a.delta k] with _ u w h
  exact ⟨(((contDiffAt_id.add contDiffAt_const).then_geo u.contDiffAt).sub u.contDiffAt).of_le
    Skin.finite_order, h _ w⟩

variable {A B : Hy ℝ} {n : ℕ}

lemma walk {f : Hy (V 4 → E)} (a : Hy (V 4)) (h : Cap n A f (x+a)) :
    Cap n A (fun y => f (y+a)) x :=
  ((h.congr_point (.of_forall (add_comm ..))).comp_add_left a).congr
    (.of_forall (.of_forall fun y => by dsimp; rw [add_comm]))

lemma id_price : J 1 (fun y => y - x) x := by
  intro n
  simp only [sub_eq_add_neg]
  exact walk _ (f := id) (.id (by simp; price []))

lemma lcd : Ev (ContDiff ℝ ∞ (Yard.psi - id)) := YardOK.gauge.mono fun g =>
  g.smooth.sub contDiff_id

lemma smallψ : J √M (Yard.psi - id) x := smallJet YardOK.small lcd

def turn [UIdx] (y) := Yard.psi (go y) - Jump

lemma turn_cd : Ev (ContDiff ℝ ∞ turn) := tape.mono fun h =>
  (h.gauge.smooth.comp (contDiff_id.add contDiff_const)).sub contDiff_const

lemma turn_jac [UIdx] (y) : jacmat turn y = push (go y) := by
  ext i j
  change fderiv ℝ (fun y => Yard.psi (y + Jump) - Jump) y _ _ = _
  rw [fderiv_sub_const, fderiv_comp_add_right]
  rfl

lemma turn_delta (w : Ev (|x 0| ≤ Yard.reach)) :
    J (powM 1.25) (turn - Yard.psi) x := by
  apply (smallDelta YardOK.small lcd w).congr
  filter_upwards with i; filter_upwards with y
  simp only [turn, Pi.sub_apply, id_eq, go]
  abel

lemma jac_price {f g : Hy (V 4 → V 4)} (u : Ev (ContDiff ℝ ∞ f)) (v : Ev (ContDiff ℝ ∞ g))
    (h : J A (f - g) x) : J A (fun y => jacmat f y - jacmat g y) x := by
  let L : (V 4 →L[ℝ] V 4) →ₗ[ℝ] MM :=
    ⟨⟨fun F => .of fun i j => F (Pi.single j 1) i, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  apply (h.fderiv.map L.toContinuousLinearMap).congr
  filter_upwards [u, v] with _ u v; filter_upwards with y
  rw [fderiv_sub (u.differentiable (by decide) y) (v.differentiable (by decide) y)]
  rfl

lemma ψcd : Ev (ContDiff ℝ ∞ Yard.psi) := tape.mono fun h => h.gauge.smooth
lemma push_small : J √M (fun y => push y - 1) x := by
  simpa only [jacmat_id] using! jac_price ψcd (.of_forall contDiff_id) (smallψ (x := x))

lemma restore {f g : Hy (V 4 → E)} (h : Cap n A (f-g) x) (k : Cap n A g x) : Cap n A f x :=
  (h.add k).congr (.of_forall (.of_forall fun _ => (sub_add_cancel ..).symm))

lemma push_price : J 1 push x := fun _ =>
  restore (push_small.mono wash _) (.const (by price []))

lemma scd : Ev (ContDiff ℝ ∞ (Yard.scale - 1)) :=
  tape.mono fun h => h.gauge.smooth_scale.sub contDiff_const

lemma scale_small : J √M (Yard.scale - 1) x :=
  smallJet YardOK.small_scale scd
lemma scale_price : J 1 Yard.scale x := fun _ =>
  restore (scale_small.mono wash _) (.const (by price []))

def face [UIdx] (y) := Yard.scale y • push y

lemma face_price : J 1 face x :=
  (scale_price.smul push_price).mono (by price [])

lemma face_small : J √M (fun y => face y - 1) x :=
  ((((scale_small (x := x)).smul push_price).mono (by price [])).add push_small).congr
    (.of_forall (.of_forall fun _ => by simp [face, sub_smul]))

lemma face_step (w : Ev (|x 0| ≤ Yard.reach)) :
    J (powM 1.25) (fun y => face (go y) - face y) x := by
  have p := jac_price turn_cd ψcd (turn_delta w)
  simp only [turn_jac] at p
  have k := smallDelta YardOK.small_scale scd w
  simp only [Pi.sub_apply, Pi.one_apply, sub_sub_sub_cancel_right] at k
  have g : J 1 (fun y => push (go y)) x := fun _ => walk Jump (push_price _)
  have a := k.smul g
  have b := scale_price.smul p
  simp only [mul_one] at a
  simp only [one_mul] at b
  apply (a.add b).congr
  filter_upwards with i; filter_upwards with y
  simp only [face, push, sub_smul, smul_sub]
  abel

lemma act_eq [UIdx] (g y) : Yard.act g y = SmoothBranching.pull (g (Yard.psi y)) (face y) := by
  simp [Yard.act, face, push, SmoothBranching.pull, pow_two, smul_smul]

lemma cap_pull {f g : Hy Rep} (a : Cap n A f x) (b : Cap n 1 g x) :
    Cap n A (fun y => SmoothBranching.pull (f y) (g y)) x := by
  jprice [a, b]

lemma cap_pull_sub {f g h : Hy Rep} (a : Cap n A f x) (b : Cap n 1 g x)
    (c : Cap n 1 h x) (e : Cap n B (g-h) x) :
    Cap n (A*B) (fun y => SmoothBranching.pull (f y) (g y) - SmoothBranching.pull (f y) (h y)) x := by
  have k : Cap n (A*B) (fun y =>
      ((g-h) y)ᵀ * f y * g y + (h y)ᵀ * f y * (g-h) y) x := by
    jprice [a, b, c, e]
  apply k.congr
  filter_upwards with i; filter_upwards with y
  simp only [Pi.sub_apply, Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, SmoothBranching.pull]
  abel

lemma canopy {u v : Hy (V 4 → V 4)} {f g h : Hy Rep}
    (uc : Cap n 1 (fun y => u y - u x) x) (vc : Cap n 1 (fun y => v y - v x) x)
    (uv : Cap n B (u-v) x)
    (gc : Cap n 1 g x) (hc : Cap n 1 h x) (gh : Cap n B (g-h) x)
    (fe : ∀ y : Hy (V 4), Ev (y ∈ segment ℝ (u x) (v x)) → Cap (n+1) A f y) :
    Cap n (A*B) (fun y => SmoothBranching.pull (f (u y)) (g y) - SmoothBranching.pull (f (v y)) (h y)) x := by
  have fv : Cap n A (fun y => f (v y)) x :=
    ((fe _ (.of_forall (right_mem_segment ..))).of_le (.of_forall (Nat.le_succ _))).comp_centered vc (.const _)
  apply ((cap_pull (uv.comp_sub_centered uc vc fe (.const _)) gc).add
    (cap_pull_sub fv gc hc gh)).congr
  filter_upwards with i; filter_upwards with y
  rw [sub_pull]
  abel

lemma ψcenter : J 1 (fun y => Yard.psi y - Yard.psi x) x := by
  have h := (smallψ (x := x)).mono wash
  apply ((h.sub (.const h.val)).add id_price).congr
  filter_upwards with i; filter_upwards with y
  simp only [Pi.sub_apply, id_eq]; abel

def bed (y : V 4) := Metric.closedBall y 1 ∩ {q | 0 ≤ z q}

lemma in_bed [UIdx] (t : Tape) {y} (a : 0 ≤ z y) :
    y ∈ bed y ∧ Yard.psi y ∈ bed y ∧ turn y ∈ bed y := by
  have b : 0 ≤ z (go y) := by rwa [z, go, Jump, disc.z_shift]
  refine ⟨⟨Metric.mem_closedBall_self zero_le_one, a⟩, ⟨?_, psi_phys t.gauge a⟩, ⟨?_, ?_⟩⟩
  · rw [Metric.mem_closedBall, dist_eq_norm]; exact t.close y
  · rw [Metric.mem_closedBall, dist_eq_norm, turn, sub_sub, add_comm]
    exact t.close _
  · have e := disc.z_shift (turn y) hop
    change 0 ≤ disc.z (turn y)
    rw [← e, turn, sub_add_cancel]
    exact psi_phys t.gauge b

lemma bed_convex (x) : Convex ℝ (bed x) := by
  have e (y) : 0 ≤ z y ↔ rad (sp y) ≤ 1 := by
    change 0 ≤ defZ y ↔ _
    rw [defZ, sph.factor, rad, Real.sqrt_le_one, sub_nonneg, le_div_iff₀ (sph.one_add_dot_pos _)]
    constructor <;> intro h <;> linarith
  refine (convex_closedBall ..).inter ?_
  simp only [e]
  intro y hy w hw a b ha hb h
  change rad (a • sp y + b • sp w) ≤ 1
  apply (rad_add_le ..).trans
  rw [rad_smul, rad_smul, abs_of_nonneg ha, abs_of_nonneg hb]
  exact (add_le_add (mul_le_of_le_one_right ha hy) (mul_le_of_le_one_right hb hw)).trans_eq h

lemma same {f : Hy Rep} (a : Cap n A f (Yard.psi x)) :
    Cap n A (Yard.act f) x :=
  (cap_pull (a.comp_centered (ψcenter _) (.const _)) (face_price _)).congr
    (.of_forall (.of_forall (act_eq _)))

lemma decay {f : Hy Rep} (a : Ev (0 ≤ z x))
    (h : ∀ y : Hy (V 4), Ev (y ∈ bed x) → Cap (n+1) A f y) :
    Cap n (A*√M) (Yard.act f - f) x := by
  have p := canopy (x := x) (ψcenter n) (id_price n) (smallψ n) (face_price n)
    (.const (by price [])) (face_small n) (f := f) (A := A)

  refine (p (fun y z => h y ?_)).congr ?_
  · filter_upwards [a, z, tape] with i a z t
    obtain ⟨m, b, _⟩ := in_bed t a
    exact (bed_convex _).segment_subset b m z
  filter_upwards with i; filter_upwards with y
  rw [Pi.sub_apply, act_eq]
  simp [SmoothBranching.pull]

lemma nod {f : Hy Rep} (a : Ev (0 ≤ z x)) (w : Ev (|x 0| ≤ Yard.reach))
    (h : ∀ y : Hy (V 4), Ev (y ∈ bed x) → Cap (n+1) A f y)
    (step : Cap n B (fun y => f (go y) - f y) (turn x))
    (bal : A * powM 1.25 ≲[cuff] B) :
    Cap n B (fun y => Yard.act f (go y) - Yard.act f y) x := by
  have u : Cap n 1 (fun y => turn y - turn x) x := by
    apply (walk Jump (ψcenter n (x := go x))).congr
    filter_upwards with i; filter_upwards with y
    simp [turn, go]
  have g : Cap n 1 (fun y => face (go y)) x := walk Jump (face_price _)
  have m := canopy u (ψcenter n) (turn_delta w n) g (face_price _) (face_step w n) (f := f) (A := A)
  refine (((cap_pull (step.comp_centered u (.const _)) g).add
    ((m (fun y z => h y ?_)).mono bal))).congr ?_
  · filter_upwards [a, z, tape] with i a z t
    obtain ⟨_, b, c⟩ := in_bed t a
    exact (bed_convex _).segment_subset c b z
  filter_upwards with i; filter_upwards with y
  simp [act_eq, sub_pull, turn, go]

lemma cast_price {f : Hy Pert} {e : ℝ} (a : Cap n (powM e) f x) :
    Cap n (P e c) (castHue c f) x := by
  let L₀ : ℂ →ₗ[ℝ] CM 4 →ₗ[ℝ] MM := LinearMap.mk₂ ℝ
    (fun c m => (c • m).map Complex.re)
    (by intros; ext; simp [add_mul]) (by intros; ext; simp [mul_assoc])
    (by intros; ext; simp) (by intros; ext; simp [mul_left_comm]; ring)
  let L : ℂ →L[ℝ] CM 4 →L[ℝ] MM :=
    (LinearMap.toContinuousLinearMap.toLinearMap.comp L₀).toContinuousLinearMap
  exact ((JetAt.bilinear L (.const (.refl _)) a (.const _))).mono (by price [])

lemma cast_minus (c : ℂ) (f g : Pert) : castHue c (f-g) = castHue c f - castHue c g :=
  funext fun _ => by ext; simp [castHue, mul_sub]

lemma inputFree (i : [UIdx] → Cal) (a : Ev (0 ≤ z x)) :
    Cap 100 (powM (-0.011)) (canon i) x :=
  JetAt.of_bound (.refl _) (by
    filter_upwards [tape, a] with _ t a
    have k := t.focuses.free i x a
    exact ⟨k.1.of_le Skin.finite_order, k.2⟩)

lemma free_price (i : [UIdx] → Cal) (a : Ev (0 ≤ z x)) :
    Cap 100 (P (-0.011) c) (bare i c) x := cast_price (inputFree i a)

lemma diff_metric (k : Ev (Slot s i)) (a : Ev (Within s x)) :
    Cap 100 (P 0.469 c) (lab s i c - bare i c) x := by
  unfold lab bare
  simp only [← cast_minus]

  apply cast_price
  apply JetAt.of_bound (.refl _)
  filter_upwards [k, a, tape] with _ k a t
  have u := t.sharp k a
  exact ⟨(u.smooth.self_of_nhds.sub (t.focuses.free i _ a.2).1).of_le Skin.finite_order, u.diff⟩

lemma lab_price (k : Ev (Slot s i)) (a : Ev (Within s x)) :
    Cap 100 (P (-0.011) c) (lab s i c) x :=
  restore ((diff_metric k a).mono (by price [])) (free_price i a.right)

lemma Look.neighbor {y : Hy (V 4)} (l : Ev (Look s x)) (a : Ev (y ∈ bed x)) :
    Ev (Within s y) := by
  filter_upwards [l, a, tape] with _ l a t
  exact t.belt l (by rw [← dist_eq_norm]; exact a.1) a.2

lemma post_price (k : Ev (Slot s i)) (l : Ev (Look s x)) :
    Cap 100 (P (-0.011) c) (post s i c) x :=
  same (lab_price k (by filter_upwards [l, tape] with _ l t; exact t.lab_range l))

lemma post_diff (k : Ev (Slot s i)) (l : Ev (Look s x)) :
    Cap 99 (P 0.469 c) (post s i c - bare i c) x := by
  have a := diff_metric (c := c) k (x := x) (by
    filter_upwards [l, tape] with _ l t; exact t.within l)
  have b := decay (n := 99) l.right (fun y e => lab_price (c := c) k (Look.neighbor l e))
  apply ((b.mono (by price [])).add (a.of_le (.of_forall (show 99 ≤ (100:ℕ) by decide)))).congr
  filter_upwards with i; filter_upwards with y; exact (sub_add_sub_cancel ..).symm

lemma lab_step (k : Ev (Slot s i)) (a : Ev (Within s x)) (b : Ev (Within s (go x))) :
    Cap 99 (P 0.9 c) (fun y => lab s i c (go y) - lab s i c y) x := by
  have m : Cap 100 (powM 0.9) (fun y => loupe.J s i (go y) - loupe.J s i y) x := by
    apply JetAt.of_bound (.refl _)
    filter_upwards [k, a, b, tape] with _ k a b t
    exact ⟨(((contDiffAt_id.add contDiffAt_const).then_geo
      (t.sharp k b).smooth.self_of_nhds).sub
        (t.sharp k a).smooth.self_of_nhds).of_le Skin.finite_order, (t.sharp k a).step⟩
  apply ((cast_price m).of_le (by filter_upwards; intro; decide)).congr
  filter_upwards with j
  exact .of_forall fun y => congrFun (cast_minus c (fun y => loupe.J s i (go y)) (loupe.J s i)).symm y

lemma here_reach (k : Ev (Slot s i)) (l : Ev (Look s x)) :
    Ev (|x 0| ≤ Yard.reach) := by
  filter_upwards [k, l, tape] with _ k l t
  exact t.ok (margin4 (t.early k.1 l))

lemma post_step (k : Ev (Slot s i)) (a : Ev (Here s x)) :
    Cap 99 (P 0.9 c) (fun y => post s i c (go y) - post s i c y) x := by
  have l := a.mono Here.look
  apply nod a.right (here_reach k l) (fun y e => lab_price k (Look.neighbor l e))

  · apply lab_step k
    · apply Look.neighbor l
      filter_upwards [a, tape] with _ a t; exact (in_bed t a.2).2.2
    filter_upwards [a, tape] with _ a t
    simpa only [go, turn, sub_add_cancel] using t.lab_range (t.shift a)
  · price []

abbrev mix [UIdx] (s : ℝ) (i : Cal) := spool.rhs s (Tune.one i)

lemma rhs_rate (k : Ev (Slot s i)) :
    Ev (‖mix s i‖ ≤ powM 0.99) := by
  have a := k.mono fun h => h.1
  unfold center at a
  have t : Ev (|s| ≤ m⁻¹) := by price [a]
  filter_upwards [RackOK.fits, t] with _ r a
  rw [mix, Spool.rhs, Tune.norm_J]
  apply ((spool.B s).le_opNorm _).trans
  rw [Tune.norm_one, mul_one]
  exact (r.point a).norm_B

lemma card_price : Ev ((Fintype.card Cal : ℝ) ≤ powM (-0.001)) := by
  have t : Ev ((Fintype.card Cal : ℝ) ≤ 2 * ((⌊mid⌋₊ : ℝ) + 5) ^ 3) :=
    .of_forall (by intro; exact_mod_cast Cal.card_le)
  unfold mid chi at t
  price [t]

lemma ray_price (k : Ev (Slot s i)) (a : Ev (0 ≤ z x)) :
    Cap 100 (powM 0.978) (xray (mix s i)) x := by
  have z : (Fintype.card Cal : ℝ) * (powM 0.99 * powM (-0.011)) ≲[cuff] powM 0.978 := by
    price [card_price]
  apply JetAt.of_bound z
  filter_upwards [tape, rhs_rate k, a] with h t b v
  let L (j : Cal) : CM 4 →L[ℝ] CM 4 := ContinuousLinearMap.lsmul ℝ ℂ (mix s i j)
  have cd j := ((t.focuses.free j x v).1).of_le (Skin.finite_order (n := 100))
  have c (j) : ContDiffAt ℝ ((100:ℕ):ℕ∞ω) (mix s i j • canon j) x :=
    (L j).contDiff.comp_contDiffAt x (cd j)
  rw [xray_eq]
  constructor
  · rw [show (∑ j, mix s i j • canon j) = fun y => ∑ j, (mix s i j • canon j) y from
      funext fun y => Finset.sum_apply ..]
    exact ContDiffAt.sum (fun j _ => c j)
  apply (jnorm_sum (fun j _ => c j)).trans
  rw [← nsmul_eq_mul, ← Finset.card_univ]; refine Finset.sum_le_card_nsmul _ _ _ (fun j _ => ?_)
  have e : ‖L j‖ ≤ powM 0.99 :=
    ((L j).opNorm_le_bound (norm_nonneg (mix s i j)) (fun m => norm_smul_le (mix s i j) m)).trans
      ((PiLp.norm_apply_le ..).trans b)
  exact (jnorm_clm_comp (L j) (cd j)).trans
    (mul_le_mul e (t.focuses.free j x v).2 (jnorm_nonneg ..) ((norm_nonneg _).trans b))

def packet [UIdx] (s t i c) := (t-s : ℝ) • castHue c (xray (mix s i))

lemma cast_lin (c : ℂ) : IsLinearMap ℝ (castHue c) := by
  constructor
  · intros; ext; simp [castHue]
  · intros; ext; simp [castHue]; ring

lemma expand [UIdx] (s t i c) :
    packet s t i c = (t-s) • ∑ j, bare j (mix s i j * c) := by
  rw [packet, xray_eq]
  have e (j) : castHue c (mix s i j • canon j) = bare j (mix s i j * c) := by
    funext y
    unfold bare castHue
    rw [Pi.smul_apply, mul_comm, mul_smul]
  change (t-s) • (cast_lin c).mk' _ _ = _
  rw [map_sum]
  congr 1
  exact Finset.sum_congr rfl (fun j _ => e j)

variable {t : Hy ℝ}

lemma packet_price (k : Ev (Slot s i)) (a : Ev (Within s x)) (b : Ev (Within t x)) :
    Cap 100 (P 0.978 c) (packet s t i c) x := by
  have e : Ev (|t-s| ≤ d ^ (-3:ℝ) + d ^ (-3:ℝ)) := by
    filter_upwards [a, b] with _ a b
    exact (abs_sub_le _ (x 0) _).trans (add_le_add (by rw [abs_sub_comm]; exact b.1) a.1)
  have h : t-s ≲[cuff] 1 := by price [e, dy.same_poly_rpow (.const 3)]
  exact ((cast_price (c := c) (ray_price k a.right)).const_smul h).mono (by price [])

lemma pre_cohere (k : Ev (Slot s i)) (j : Ev (Slot t i))
    (a : Ev (Within s x)) (b : Ev (Within t x)) :
    Cap 100 (P 1.4 c) (lab s i c - lab t i c - packet s t i c) x := by
  have d := ray_price k a.right
  unfold lab packet
  simp only [← (cast_lin _).map_smul, ← cast_minus]
  apply cast_price
  apply JetAt.of_bound (.refl _)
  filter_upwards [d.cd, tape, k, j, a, b] with _ e h k j l r
  have u := h.sharp k l
  exact ⟨((u.smooth.self_of_nhds.sub (h.sharp j r).smooth.self_of_nhds).of_le Skin.finite_order).sub
    (contDiffAt_const.smul e), u.coherence _ (h.active j.1) r⟩

lemma post_cohere (k : Ev (Slot s i)) (j : Ev (Slot t i))
    (l : Ev (Look s x)) (r : Ev (Look t x)) :
    Cap 99 (P 1.4 c) (post s i c - post t i c - packet s t i c) x := by
  have e : Ev (Yard.psi x ∈ bed x) := by
    filter_upwards [l, tape] with _ l t
    exact (in_bed t l.2).2.1
  have u := same (pre_cohere k j (c := c) (Look.neighbor l e) (Look.neighbor r e))
  have v := decay (n := 99) l.right (fun y a =>
    packet_price k (c := c) (Look.neighbor l a) (Look.neighbor r a))
  apply ((u.of_le (by filter_upwards; intro; decide)).add (v.mono (by price []))).congr
  filter_upwards with index
  refine EventuallyEq.of_eq ?_
  change _ = act_lin.mk' _ (_ - _ - _) + _
  rw [map_sub, map_sub]
  exact (sub_add_sub_cancel ..).symm

lemma strip (a : Ev (0 ≤ z x)) : Ev (x ∈ disc.stripe) :=
  a.mono fun z => disc.physical_stripe (disc_dom _) z

lemma turn_gap (k : Ev (Slot s i)) (l : Ev (Look s x)) :
    J (m^2) (Yard.g - turned) x := by
  intro n
  apply JetAt.of_bound (.refl _)
  filter_upwards [YardGate.tracks.negligible n 2, k, l, tape, here_reach k l] with _ a k l t b
  exact ⟨(t.long.smooth.contDiffAt.sub (t.turned_cd k l)).of_le Skin.finite_order, a _ b l.2⟩

lemma turned_cost (k : Ev (Slot s i)) (l : Ev (Look s x)) :
    J √M (turned - disc.bg) x := by
  apply ((jlong x).sub ((turn_gap k l).mono (by price []))).congr
  filter_upwards with i
  exact .of_forall fun _ => (sub_sub_sub_cancel_left ..).symm

lemma det_bg (x) : (disc.bg x).det ≠ 0 :=
  (disc.near_bg (disc_dom x)).det (disc_dom _) (by
    rw [(disc.at_showP (disc_dom x)).bg]
    exact (show ESU.eta.IsSymm from Matrix.isSymm_diagonal _).pull _)

lemma board [∀ [UIdx], Nonempty Cal] : Ev Board := by
  have d : Ev (∀ (s : ℝ) (i : Cal) (x : V 4), Slot s i → Look s x → (turned x).det ≠ 0) := by
    refine ev_forall.mpr fun s => ev_forall'.mpr fun i => ev_forall.mpr fun x => ev_imp.mpr fun k => ev_imp.mpr fun l => ?_
    obtain ⟨y, n⟩ := limit (strip l.right)
    have b := (compare (turned_cost k l) n).2
    exact (b.map_nhds continuousAt_id.matrix_det).ev_ne (.const _) (det_bg _)
  filter_upwards [tape, d] with _ t d
  exact ⟨t, d _ _ _⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Geo.Clout
