module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board.Audio
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.CarouselAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Parade
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Sample
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.WiringAct
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching

open scoped Names

open_stabilization_methods

/-!
# Target and setting fields, for exterior packets

For good requests: spacetime bounds in terms of the exponential weight,
echo properties and a mild growth condition towards the past.

Also setting identities. On the chip all feedback settings (actual or
profile) reduce exactly to the bare settings of the shrinking chamber,
compatible with the cusp problem. Similarly the actuator there is zero.
-/

set_option autoImplicit false
public section
noncomputable section

open scoped Extensions.Matrix SmoothBranching.Ultra.Grow
open SmoothBranching
open Set Filter Topology SmoothBranching.Ultra Branching.Micro SmoothBranching.Micro
open scoped ContDiff Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

open Branching.Stab SmoothBranching.Stab Branching.Stab.Laser SmoothBranching.Stab.Laser Branching.Stab.Laser.Next SmoothBranching.Stab.Laser.Next Branching.Stab.Laser.Exterior SmoothBranching.Stab.Laser.Exterior
open Branching.Stab.Laser.GlobalK (Request)
open Stab.Port.Control.Base (show0)

/-! ## Fundamental spacetime cell and twisted propagation -/

namespace Stab.Laser.Exterior

private lemma cell {P : ℝ} (hP : 0 < P) (x : Hy Sp) :
    ∃ k : Hy ℤ, ∃ v : Hy (Λ 3),
      Ev (‖tx (k • P) (grid v) + x‖ ≤ max P (1 / 2)) := by
  suffices Ev (∃ (k : ℤ), ∃ v, ‖tx (k • P) (grid v) + x‖ ≤ max P (1 / 2)) by
    simpa only [ev_exists] using this
  apply Eventually.of_forall
  intro i
  obtain ⟨v, hv⟩ := Ha.cube_shift (sp x)
  obtain ⟨k, hk⟩ := (existsUnique_add_zsmul_mem_Ico hP (x 0) 0).exists
  refine ⟨k, v, ?_⟩
  rw [add_comm _ x, ← tx_sp (x + _), Pi.add_apply, tx_zero, sp_add, sp_tx, norm_tx,
    Real.norm_of_nonneg hk.1]
  exact max_le_max (by simpa using hk.2.le) (mem_closedBall_zero_iff.mp hv)

end Stab.Laser.Exterior

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {P : ℝ} {z : Hy ℂ}

/-- Uniform spacetime jet bounds for a periodic profile. -/
lemma Ha.Profile.allJet {f : Ground E} (hf : Ha.Profile ⊤ f)
    (hper : Function.Periodic f P) (hP : 0 < P) (β : Budget) (x : Hy Sp) :
    AllJetAt β 1 f.uncurry x := by
  obtain ⟨k, v, hx⟩ := cell hP x
  obtain ⟨y, hy⟩ := exists_near_of_norm_le hx
  refine (AllJetAt.comp_add_left _ (.of_near hf.cd.contDiffAt hy)).congr ?_
  refine .of_forall (.of_forall fun x' => ?_)
  change _ = f.uncurry (_ + x')
  symm
  rw [add_comm, Ground.uncurry, Pi.add_apply, tx_zero, sp_add, sp_tx, hper.zsmul,
    hf.per]
  rfl

section
variable {q : Hy (Cx (Ground E))}

lemma Ha.Profile.twist_jet {β : Budget} (hp : Ev (∀ w, Ha.Profile ⊤ (q w)))
    (ht : Ev (Cx.Twist P z q)) (hP : 0 < P) (hz : ‖z‖ ≐ 1)
    (hj : ∀ (w : Hy ℂ) (x : Hy Sp), ‖w‖ ≲ 1 → ‖x‖ ≲ 1 → AllJetAt β 1 (q w).uncurry x)
    {w : Hy ℂ} (hw : ‖w‖ ≲ 1) (x : Hy Sp) :
    AllJetAt β (fare P z (x 0)) (q w).uncurry x := by
  obtain ⟨k, v, hx⟩ := cell hP x
  let a : Hy Sp := tx (k • P) (grid v)
  let c : Hy ℝ := fare P z (x 0)
  -- Shift to the fundamental cell, changing complex probe to counteract
  -- the twist and charging the exponential weight.
  let u : Hy ℂ := c⁻¹ • (w / z ^ k)
  have hn : Ev (z ≠ 0) := (hz.2.nz (.of_forall one_ne_zero)).mono (fun e => norm_ne_zero_iff.mp e)
  have hm : ‖a + x‖ ≲ 1 :=
    (Bound.of_le (.of_forall (norm_nonneg _)) hx).trans (.const _)
  have hf : fare P z ((a + x) 0) ≐ 1 := by
    have ht : (a + x) 0 - 0 ≲ 1 := by
      simp only [sub_zero]
      exact Bound.trans (.of_abs_le (.of_forall (by
        intro
        exact (norm_le_pi_norm (a + x) 0).trans (le_abs_self _)))) hm
    simpa [fare] using fare_comparable P hz ht
  have he : Ev (‖u‖ = ‖w‖ / fare P z ((a + x) 0)) := hn.mono fun e => by
    dsimp only [u, a, c]
    rw [norm_smul, norm_div, Pi.add_apply, tx_zero, add_comm _ (x 0), zsmul_eq_mul,
      fare_step hP.ne' e, norm_inv, Real.norm_of_nonneg (fare_pos ..).le]
    ring
  have hu : ‖u‖ ≲ 1 := by ugrow [hw, hf, he]
  have hj := ((hj u _ hu hm).comp_add_left a).const_smul (c := c) .rfl
  simp only [mul_one] at hj
  refine hj.congr ?_
  filter_upwards [hn, ht, hp] with i e ht hp
  have heu : c • (u * z ^ k) = w := by
    rw [← smul_mul_assoc, smul_inv_smul₀ (fare_pos ..).ne',
      div_mul_cancel₀ _ (zpow_ne_zero _ e)]
  refine .of_forall (fun y => ?_)
  symm
  change c • (q u).uncurry (a + y) = _
  dsimp only [a]
  rw [add_comm _ y, Ground.uncurry, sp_add, sp_tx, (hp _).per,
    Pi.add_apply, tx_zero, ht.zsmul]
  change (c • q (u * z ^ k)).uncurry y = _
  rw [← map_smul, heu]

namespace Stab.Laser.GlobalK.Request
open SmoothBranching.Stab.Laser.GlobalK
/-- Jets at all times, weighted by the modulus of the twist. -/
lemma Spun.jet_fare (h : Spun P z q) (hP : 0 < P) (hz : ‖z‖ ≐ 1)
    {w : Hy ℂ} (hw : ‖w‖ ≲ 1) (x : Hy Sp) :
    AllJetAt pulse.sub (fare P z (x 0)) (q w).uncurry x :=
  Ha.Profile.twist_jet h.profile h.twist hP hz h.jet hw x
end Stab.Laser.GlobalK.Request
end

lemma Ha.Profile.twist_allJet {q : Cx (Ground E)} {z : ℂ}
    (hp : ∀ w, Ha.Profile ⊤ (q w)) (hP : 0 < P) (ht : Cx.Twist P z q)
    (hz : z ≠ 0) (β : Budget) (w : ℂ) (x : Hy Sp) :
    AllJetAt β (fare P z (x 0)) (q w).uncurry x := by
  have hu : ‖z‖ ≐ 1 := ⟨.const _, .of_big
    (Asymptotics.isBigO_const_const _ (norm_ne_zero_iff.mpr hz) _)⟩
  refine Ha.Profile.twist_jet (.of_forall hp) (.of_forall ht) hP hu ?_ (Bound.const ‖w‖) x
  intro v y hv hy
  obtain ⟨C, hy⟩ := bound_one_iff.mp hy
  obtain ⟨_, hy'⟩ := exists_near_of_norm_le (hy.mono fun h => (le_abs_self _).trans h)
  have j (w : ℂ) : AllJetAt β 1 (q w).uncurry y :=
    .of_near (hp w).cd.contDiffAt hy'
  have hr : v.re ≲ 1 := Bound.trans (.of_abs_le (.of_forall
    ((Complex.abs_re_le_norm _).trans (le_abs_self _)))) hv
  have hi : v.im ≲ 1 := Bound.trans (.of_abs_le (.of_forall
    ((Complex.abs_im_le_norm _).trans (le_abs_self _)))) hv
  have g := ((j 1).const_smul (β.of_bound hr)).add ((j Complex.I).const_smul (β.of_bound hi))
  simp only [mul_one] at g
  refine g.congr (.of_forall (.of_forall fun y => ?_))
  change _ = (v.re • q 1 + v.im • q Complex.I).uncurry y
  rw [← map_smul, ← map_smul, ← map_add, Complex.real_smul, Complex.real_smul,
    mul_one, Complex.re_add_im]

/-! ## Bounds in physical units -/

variable {θ : Turf}

namespace Stab.Laser.Exterior

section
variable {R : Type} [NormedAddCommGroup R] [NormedSpace ℝ R]

lemma signal_repeats {P : ℝ} {z : ℂ} {f : Cx (Ground R)} (g : Cx.Twist P z f) :
    Repeats z (tx P 0) Set.univ (fun i => (f (Duo.key i)).uncurry) := by
  intro x _
  let u (y : Sp) : Cx R := (f.at (y 0)).at (sp y)
  change Turns z (Duo.ofCx (u x)) (Duo.ofCx (u (x + tx P 0)))
  refine turns_ofCx.mpr (Cx.ext fun w => ?_)
  change f w _ _ = f (w * z) _ _
  rw [Pi.add_apply, tx_zero, g, sp_add, sp_tx, add_zero]

/-- Global twisted target pair at reciprocal frequency size up to subpower losses. -/
structure OnAir (P : ℝ) (z : Hy ℂ) (f : Hy (Duo (Sp → R))) : Prop where
  cd : Ev (∀ i, ContDiff ℝ ∞ (f i))
  echo : Ev (Repeats z (tx P 0) univ f)
  sub (i) (x : Hy Sp) : AllJetAt pulse.sub (pulse.a ^ 4 * fare P z (x 0)) (f i) x

namespace OnAir

variable {f : Hy (Duo (Sp → R))}

lemma base (h : OnAir P z f) (i) (x : Hy Sp) :
    AllJetAt .base (pulse.a ^ 3 * fare P z (x 0)) (f i) x := by
  have hp : Ev (fare P z (x 0) ≠ 0) := .of_forall (fare_pos ..).ne'
  intro k
  have hj := h.sub i x k
  have he : jnorm k (f i) x ≺[pulse.sub] pulse.a ^ 3 * fare P z (x 0) := by
    ugrow [hj.bound, pulse.a_sub, pulse.a_pos, hp]
  exact ⟨hj.cd, Budget.base.of_bound he.strict.bound⟩

variable {B : Board θ}
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {U : Set X}

lemma all_sub (h : OnAir B.P z f) (i) : B.All pulse.sub (pulse.a ^ 4) z U (fun _ => f i) :=
  fun p _ x => (h.sub i x).comp_centered (f := Prod.snd)
    (Ride.centered_id (x := (p, x))).snd

lemma all (h : OnAir B.P z f) (i) : B.All .base (pulse.a ^ 3) z U (fun _ => f i) :=
  fun p _ x => (h.base i x).comp_centered (f := Prod.snd)
    (Ride.centered_id (x := (p, x))).snd

end OnAir
end

end Stab.Laser.Exterior

namespace Stab.Laser.GlobalK.Request
open SmoothBranching.Stab.Laser.GlobalK

lemma Spun.onAir {R : Type} [NormedAddCommGroup R] [NormedSpace ℝ R] {q : Hy (Cx (Ground R))}
    (h : Spun P z q) (hP : 0 < P) (hz : ‖z‖ ≐ 1) :
    OnAir P z (fun i => pulse.a ^ 4 • (q (Duo.key i)).uncurry) where
  cd := h.profile.mono fun g _ => contDiff_const.smul (g _).cd
  echo := h.twist.mono fun g x hx => (signal_repeats g x hx).smul _
  sub i x := (h.jet_fare hP hz (Bound.const ‖Duo.key i‖) x).const_smul .rfl

variable [Keys] [Port.Control.Base] {e : Cal.Env} {r : Request e} {R : ℝ}

namespace Good

variable (g : r.Good R)
include g

lemma twist_bound : ‖r.twist‖ ≐ 1 := by
  by_cases hk : r.kind = .pin
  · have hl := (g.pin hk).mono fun hp => hp.2.2.1.1
    have hu := (g.pin hk).mono fun hp => hp.2.2.1.2
    refine ⟨(Bound.of_le (.of_forall (norm_nonneg _)) hu).trans (.const _), ?_⟩
    exact Bound.trans (.of_big (Asymptotics.isBigO_const_const _ (Real.exp_pos _).ne' _))
      (Bound.of_le (.of_forall (Real.exp_pos _).le) hl)
  · ugrow [g.unit hk]

lemma rhs_onAir [Process] (pos : 0 < (show0 e).P)
    (ok : TargetOK (show0 e) r.twist (finalForce r) r.act) :
    OnAir (show0 e).P r.twist (rhs r) :=
  ok.force.onAir pos g.twist_bound

lemma actuator_onAir (pos : 0 < (show0 e).P) :
    OnAir (show0 e).P r.twist (actuator r) :=
  g.ok.act.onAir pos g.twist_bound

lemma rate_lower [Cusp.Engine] {k} (l : (show0 e).Live k) :
    Ev (-2 * (show0 e).γ ≤ rate (show0 e).P r.twist) := by
  by_cases hk : r.kind = .pin
  · refine (g.pin hk).mono fun hp => (le_div_iff₀ l.pos).mpr ?_
    exact (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hp.2.2.1.1)).mpr hp.2.2.1.1
  refine (g.unit hk).mono fun hp => ?_
  rw [rate_of_unit _ hp, Take.γ]
  have ha : 0 < e.θ.α := Frame.common_pos _
  exact mul_nonpos_of_nonpos_of_nonneg (by norm_num)
    (mul_pos (pow_pos ha _) l.reg.bright.valid.κ_pos).le

end Good
end Stab.Laser.GlobalK.Request

/-! ## The mild growth towards the past -/

namespace Stab.Laser.Exterior.Board

lemma fare_mild (B : Board θ) (hr : B.τ.rates.Valid θ.a)
    (hz : Ev (-2 * B.τ.γ ≤ rate B.P z)) :
    B.capsule.Mild θ (fare B.P z) := by
  have ha : 0 < θ.α := Frame.common_pos _
  have ha' : θ.α ≤ 0.01 := (Frame.common_small hr.large).le
  have he : -(0.04 * θ.α * B.τ.rates.κ) ≤ -2 * B.τ.γ := by
    rw [Take.γ, ← mul_assoc, ← neg_mul]
    refine mul_le_mul_of_nonneg_right ?_ hr.κ_pos.le
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le ha' 8) ha.le, ha]
  intro s t ht
  refine Bound.of_le (.of_forall (fare_pos ..).le) ?_
  filter_upwards [ht, hz] with i ht hz
  rw [fare, fare, ← Real.exp_add, Real.exp_le_exp]
  change _ ≤ _ + 0.04 * θ.α * B.τ.rates.κ * (t - s)
  linarith only [mul_le_mul_of_nonneg_right (he.trans hz) (sub_nonneg.mpr ht)]

lemma one_mild (B : Board θ) (hr : B.τ.rates.Valid θ.a) : B.capsule.Mild θ 1 := by
  intro s t ht
  simp only [Pi.one_apply, one_mul]
  refine Bound.of_le (.of_forall zero_le_one) ?_
  have ha : 0 < θ.α := Frame.common_pos _
  exact ht.mono fun e => Real.one_le_exp
    (mul_nonneg (mul_nonneg (by positivity) hr.κ_pos.le) (sub_nonneg.mpr e))

end Stab.Laser.Exterior.Board

namespace Stab.Laser.GlobalK.Request.Good
open SmoothBranching.Stab.Laser.GlobalK

variable [Keys] [Album.Base] [Port.Control.Base] [Ray.Layout] [Plan] [Mount]
variable {e : Cal.Env} {r : Request e} {R : ℝ}

lemma mild (g : r.Good R) [Cusp.Engine] {k} (l : (board e).τ.Live k) :
    (board e).capsule.Mild e.θ (fare (board e).P r.twist) :=
  (board e).fare_mild l.reg.bright.valid (g.rate_lower l)

end Stab.Laser.GlobalK.Request.Good

/-! ## Setting identities around the red -/

namespace Ha.Scene
open SmoothBranching.Ha

/-- Uniform in all signals, without needing closedness of the full sender set. -/
lemma all_act_off {s : Scene} (h : s = s.setup.shrink)
    {x : Sp} (hc : sp x ∈ cube) (ho : x ∉ s.setup.senders) :
    ∀ᶠ y in 𝓝 x, ∀ m, (s.act m).uncurry y = 0 := by
  have he : x ∉ s.senders := by rwa [h, s.setup.shrink_senders]
  have he' : ∀ᶠ y in 𝓝 x, ∀ i : Fin s.setup.total, (s.actuator i).uncurry y = 0 :=
    eventually_all.mpr fun _ => notMem_tsupport_iff_eventuallyEq.mp fun hm =>
      he (s.footprint_actuator _ ⟨hm, hc⟩)
  refine he'.mono fun y hy m => ?_
  rw [act_eq_push, Ground.uncurry, push]
  refine Finset.sum_eq_zero fun i hi => ?_
  have heq : s.actuator i (y 0) (sp y) = 0 := hy ⟨i, Finset.mem_range.mp hi⟩
  rw [heq, smul_zero]

end Ha.Scene

lemma Stab.Take.base_shrink {τ : Take θ} (h : τ.scene = τ.setup.shrink) :
    τ.scene.envBase.uncurry = τ.tip.env := by
  rw [h]
  funext x
  change (τ.setup.localS.j1.uncurry x,
    (Ha.Paint.basic (-1)).dell.j1.uncurry x, (0 : EAlg.Reduced.LoadPair), (0 : ℝ)) = _
  rw [Ground.uncurry_j1, Ground.uncurry_j1]
  refine Prod.ext rfl (Prod.ext (Prod.ext ?_ (funext fun i => pd_const _)) rfl)
  change Pi.single 0 (2 * -1) = _
  rw [mul_neg_one]
  rfl

namespace Stab.Laser.Exterior.Board

structure BareAt (B : Board θ) (y : Sp) : Prop where
  envBase : B.τ.scene.envBase.uncurry y = B.τ.tip.env y
  act (m) : (B.τ.scene.act m).uncurry y = 0

variable {B : Board θ} {x y : Sp}

namespace BareAt

variable (h : B.BareAt y)
include h

lemma env (u) : (B.τ.scene.env u).uncurry y = B.τ.tip.env y :=
  (congrArg₂ (· + ·) h.envBase (h.act _)).trans (add_zero _)

lemma denv (u v) : (B.τ.scene.denv u v).uncurry y = 0 := h.act _

lemma profile (p r) : Exterior.env B.τ.scene p r y = B.τ.tip.env y :=
  (congrArg₂ (· + ·) h.envBase (h.act _)).trans (add_zero _)

lemma dprofile (p r dr) : Exterior.denv B.τ.scene p r dr y = 0 := h.act _

end BareAt

namespace Axle

variable (a : B.Axle)
include a

lemma chip_cube (hx : x ∈ B.chip) : sp x ∈ Ha.cube :=
  mem_closedBall_zero_iff.mpr ((a.chip_sp hx).trans (by norm_num))

lemma bare (e : B.τ.scene = B.τ.setup.shrink) (hx : x ∈ B.chip) :
    ∀ᶠ y in 𝓝 x, B.BareAt y :=
  (Ha.Scene.all_act_off e (a.chip_cube hx) (fun h =>
    disjoint_left.mp a.chip_off hx (.inr h))).mono fun y hy =>
      ⟨congrFun (Take.base_shrink e) y, hy⟩

lemma chart_chip {l : Lilt θ} (hl : B.Fitted l) (hx : x ∈ B.S.domain) :
    Frame.chart l.frame x ∈ B.chip := by
  rw [← a.Y_sector hl hx, a.Y_chip hl]
  exact a.X_box_chip (a.sector_box hx.2)

end Axle

end Stab.Laser.Exterior.Board

namespace Stab.Laser.GlobalK.Request.Good
open SmoothBranching.Stab.Laser.GlobalK

variable [Keys] [Port.Control.Base] {e : Cal.Env} {r : Request e} {R : ℝ}
variable (g : r.Good R)
include g

lemma actuator_off : Ev (∀ x : Sp, sp x ∈ Ha.cube → x ∉ (show0 e).setup.locus →
    ∀ i, actuator r i =ᶠ[𝓝 x] 0) :=
  g.ok.locus.mono fun h x hc ho i => by
    have hn : (r.act (Duo.key i)).uncurry =ᶠ[𝓝 x] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp fun hm => ho (h _ ⟨hm, hc⟩)
    exact hn.mono fun _ e => (congrArg (pulse.a ^ 4 • ·) e).trans (smul_zero _)

lemma actuator_chip [Album.Base] [Ray.Layout] [Plan] [Mount] (a : (board e).Axle) :
    Ev (∀ x ∈ (board e).chip, ∀ i, actuator r i =ᶠ[𝓝 x] 0) :=
  g.actuator_off.mono fun f x hx =>
    f x (a.chip_cube hx) (disjoint_left.mp a.chip_off hx)

end Stab.Laser.GlobalK.Request.Good

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching
