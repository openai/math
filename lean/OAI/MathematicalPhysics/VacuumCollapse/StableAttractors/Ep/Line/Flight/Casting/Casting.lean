module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FastComplex
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthCurtain
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.Flight.Bridge
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.Flight.Helm
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.Flight.LiftNet
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.Flight.Route
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorJacExtra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Drift.GeoTensorJacSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SixthChannelsTuned
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.BranchAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.BurstCPAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketBurstListenAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Local
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.LowCoeff
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelAction
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelRolling
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelTravel
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeCoordsAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutHostAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Drift.CalcSymTransition
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelEst

/-!
# Reconstruction and slot clipping — bounds and plots

Implementation for `Clip`; `Cast` for the operations.

Here: basic operations and estimates (in particular, `dock_est` for
the outputs of launch data), and plots.

* For echo comparison (covariance under epoch shift) see `CastEcho`.
* For wave accuracy see `CastWave`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.Flight.Casting

set_option autoImplicit false
open scoped Accelerate FastAdditive FastComplex

@[expose] public section
noncomputable section
open scoped Dominance Price Tactic.Generic

open Packet Fifth ER PS Set Filter
open scoped Matrix.Norms.Elementwise Topology

variable [Epoch]

/-! ## Linearity -/

section
open scoped VPrice
variable [Cur]

section
variable {E F A : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup A] [NormedSpace ℂ A]
  [Join A E F] [Join.OK A E F]

variable (b : Birth) (a : Z4 → A) (f g : X 4 → E)

theorem cpAdd : cpOpT b a (f + g) = cpOpT b a f + cpOpT b a g := by
  funext x
  simp only [Pi.add_apply, cpOpT, cpOp_add_right]

theorem cpSmul (c : ℝ) : cpOpT b a (c • f) = c • cpOpT b a f := by
  funext x
  simp only [Pi.smul_apply, cpOpT, ← Complex.coe_smul, cpOp_smul_right]

end

variable (b : Birth) (l : LF)

theorem alarm_add (u v : CLight) : alarm b l (u + v) = alarm b l u + alarm b l v := by
  funext y
  simp only [alarm, velo, cpAdd, Pi.add_apply]
  vprice! only

theorem alarm_smul (c : ℝ) (u : CLight) : alarm b l (c • u) = c • alarm b l u := by
  funext y
  simp only [alarm, velo, cpSmul, Pi.smul_apply]
  vprice! only

theorem alarm_sub (u v : CLight) : alarm b l (u - v) = alarm b l u - alarm b l v :=
  eq_sub_of_add_eq (by rw [← alarm_add, sub_add_cancel])

theorem blink_add (q q' : State) : blink b l (q + q') = blink b l q + blink b l q' := by
  have e : rise b l (q + q') = rise b l q + rise b l q' := by
    funext y; simp only [rise, tint, cpAdd, Pi.add_apply, smul_add]
  funext y
  simp only [blink, castBack, e, alarm_add, Parcel.seal, Pi.add_apply, smul_add, map_add]

theorem blink_smul (c : ℝ) (q : State) : blink b l (c • q) = c • blink b l q := by
  have e : rise b l (c • q) = c • rise b l q := by
    funext y; simp only [rise, tint, cpSmul, Pi.smul_apply]; rw [smul_comm]
  funext y
  simp only [blink, castBack, e, alarm_smul, Parcel.seal, Pi.smul_apply]
  rw [smul_comm, map_smul]

end

/-! ## Ramp and pre-launch cutoff -/

section
omit [Epoch]

private theorem trans_early (a : ℝ) {t : ℝ} (h : t < a) :
    (fun u => Real.smoothTransition (u-a)) =ᶠ[𝓝 t] fun _ => 0 := by
  filter_upwards [gt_mem_nhds h] with u hu
  exact Real.smoothTransition.zero_of_nonpos (by price)

private theorem trans_late (a : ℝ) {t : ℝ} (h : a + 1 < t) :
    (fun u => Real.smoothTransition (u-a)) =ᶠ[𝓝 t] fun _ => 1 := by
  filter_upwards [lt_mem_nhds h] with u hu
  exact Real.smoothTransition.one_of_one_le (by price)

private theorem trans_sym (a t : ℋ ℝ) :
    K.g.Sym ⊤ (fun u => Real.smoothTransition (u-a)) t (fun _ => 1) 1 := by
  have h : K.g.Drift ⊤ (fun u => u-a) t (fun _ => 1) 1 :=
    (Gauge.Drift.coord_self () (by dominance only)).sub (.const _)
  exact h.smoothTransition

end

section
variable [Cur] (b : Birth) {t : ℝ}

theorem ramp_eq : b.ramp = fun u => Real.smoothTransition (u - b.slot) := by
  funext u
  rw [Birth.ramp, slotRamp, sub_sub]
  rfl

theorem ramp_early (h : t < b.slot) : b.ramp =ᶠ[𝓝 t] fun _ => 0 := by
  rw [ramp_eq]; exact trans_early _ h

theorem ramp_late (h : b.slot + 1 < t) : b.ramp =ᶠ[𝓝 t] fun _ => 1 := by
  rw [ramp_eq]; exact trans_late _ h

theorem window_open {u : ℝ} (hu : t - 1 ≤ u) :
    windowFn b t =ᶠ[𝓝 u] fun s => 1 - b.ramp s := by
  filter_upwards [trans_late (t - 2.5) (t := u) (by price)] with s hs
  rw [windowFn, hs, one_mul]

theorem ramp_deriv (h : t ∉ window b) :
    deriv b.ramp t = 0 ∧ deriv (deriv b.ramp) t = 0 := by
  have : t < b.slot ∨ b.slot + 1 < t := by unfold window at h; price
  obtain ⟨c, he⟩ : ∃ c, b.ramp =ᶠ[𝓝 t] fun _ => c :=
    this.elim (fun h => ⟨_, ramp_early _ h⟩) (fun h => ⟨_, ramp_late _ h⟩)
  rw [he.deriv_eq, he.deriv.deriv_eq]
  simp

theorem blink_supp (l : LF) (q : State) (y : X 4) (h : blink b l q y ≠ 0) :
    y 0 ∈ window b := by
  by_contra he
  obtain ⟨h₁, h₂⟩ := ramp_deriv _ he
  simp [blink, castBack, Parcel.seal, alarm, h₁, h₂] at h

theorem sailWave_supp (l : LF) (q : State) (y : X 4) (h : sailWave b t l q y ≠ 0) :
    y 0 ∈ stage b t := by
  have h' : windowFn b t (y 0) ≠ 0 := by
    intro e
    simp [sailWave, castBack, Parcel.seal, e] at h
  constructor
  · by_contra h₁
    exact h' (by rw [windowFn, Real.smoothTransition.zero_of_nonpos (by price), zero_mul])
  · by_contra h₂
    have e := ramp_late b (t := y 0) (by price)
    exact h' (by rw [windowFn, e.self_of_nhds, sub_self, mul_zero])

end

omit [Epoch] in
abbrev Clocklet (g : ℋ (ℝ → ℝ)) :=
  ∀ t : ℋ ℝ, K.g.Sym ⊤ g t (fun _ => 1) 1

section
omit [Epoch]
variable {g : ℋ (ℝ → ℝ)}

theorem Clocklet.deriv (h : Clocklet g) : Clocklet (deriv g) := fun t =>
  ((h t).pd () le_top).mono (by dominance only)

theorem Clocklet.bd (h : Clocklet g) (t : ℋ ℝ) : K.Bd 0 (g t) :=
  Scale.Bd.zero_iff.mpr (h t).val

end

theorem ramp_sym (b : ℋ Birth) : Clocklet b.ramp := fun t => by
  simp only [ramp_eq]
  exact trans_sym _ _

theorem window_sym (b : ℋ Birth) (t : ℋ ℝ) : Clocklet (windowFn b t) := fun u =>
  ((trans_sym (t - 2.5) u).mul ((Gauge.Sym.const .refl).sub (ramp_sym b u))).mono
    (by dominance only)

/-! ## Geometry kit -/

/-- The usual hypotheses bundled for clipping. -/
class Equipment : Prop extends Crew, IsEar where
  chorale : IsChorale
  maps : MapBook uframe chart chartInv
  channels : TunedFIR

omit [Epoch] in
theorem equip : Usually Equipment := by
  generic e =>
    exact {
      toCrew := demand% crew
      toIsEar := demand% isEar
      chorale := demand% isChorale
      channels := demand% tunedFIR
      maps := ((demand% uncutBook) tuned (.all tuned_norm)).raw.maps }

/-! ## Tensor components and slow factors -/

omit [Epoch] in
theorem jac_cancel {A B : Mat 4} (e : B.mm A = Mat.one 4) (v : C) :
    jacPull A (jacPull B v) = v :=
  pair_ext (by rw [Re_jac, Re_jac, ← pullSym_mm, e, pullSym_one])
    (by rw [Im_jac, Im_jac, ← pullSym_mm, e, pullSym_one])

/-- Pointwise component change back to Eulerian; evaluated at aligned argument. -/
def pushJ [Cur] (x : X 4) := jacPull (jac chartInv (chart x))

/-- Pull Eulerian components to aligned ones. -/
def pullJ [Cur] (x : X 4) := jacPull (jac chart x)

abbrev Slow {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℋ (X 4 → E)) (x : ℋ (X 4)) :=
  K.g.Sym ⊤ f x (fun _ => K.val ^ z) 1

theorem jac_slow {g : ℋ (X 4 → X 4)} {x : ℋ (X 4)}
    (h : K.g.Drift ⊤ g x (fun _ => K.val ^ z) (K.val ^ (-z))) :
    Slow (jac g) x := by
  simpa only [Real.rpow_zero] using h.kjac_neg

/-- The charts are regular enough for a change of variables and actually invert. -/
structure Charts [Cur] : Prop where
  left : Function.LeftInverse chartInv chart
  right : Function.RightInverse chartInv chart
  fw (x : X 4) : CAt 5 chart x
  bw (x : X 4) : CAt 5 chartInv x

theorem charts [Equipment] : Ev Charts := by
  have h : Ev (∀ x, CAt 5 chart x) :=
    Ev.forall_iff.mpr fun x => (chart_drift_z x).uc 5 le_top
  have k : Ev (∀ x, CAt 5 chartInv x) :=
    Ev.forall_iff.mpr fun x => (chartInv_drift_z x).uc 5 le_top
  evt [h, k, Equipment.maps.left, Equipment.maps.right] with h k l r
  exact ⟨l, r, h, k⟩

section
variable [Cur] (x : X 4)

theorem Charts.jac_left (h : Charts) :
    (jac chartInv (chart x)).mm (jac chart x) = Mat.one 4 :=
  jac_left_inv ((h.bw _).diff (by decide)) ((h.fw _).diff (by decide)) (.of_forall h.left)

theorem Charts.pull_push (h : Charts) (v : C) : pullJ x (pushJ x v) = v :=
  jac_cancel (h.jac_left x) v

theorem Charts.push_pull (h : Charts) (v : C) : pushJ x (pullJ x v) = v :=
  jac_cancel (Mat.mm_eq_one_swap (h.jac_left x)) v

theorem recast_eq (b : Birth) (u : CLight) : recast b u x = pullJ (b.com x) (u (lab b x)) :=
  pullTenℂ_eq ..

end

theorem uncom_reg (b : Birth) (x : X 4) : CAt 2 b.uncom x :=
  (Wedge.uncom_reg _ _ _ _).lower le_top

set_option linter.unusedSectionVars false -- uniform equipment

set_option linter.overlappingInstances false -- redundant Ladder (Prop), local for 'price'

variable [Ladder] [Equipment]

theorem pull_slow (x : ℋ (X 4)) : Slow pullJ x :=
  jac_sym (jac_slow (chart_drift_z x))

theorem push_slow (x : ℋ (X 4)) : Slow pushJ x :=
  jac_sym ((jac_slow (chartInv_drift_z (chart x))).comp
    ((chart_drift_z x).fits fun _ => by dominance only))

section
variable {v : ℋ C} {w : ℋ ℝ}

theorem pull_dom (x : ℋ (X 4)) (hv : K.g.Dom v w) : K.g.Dom (pullJ x v) w := by
  simpa only [one_mul] using PO.dom_eval (pull_slow x).val hv

theorem push_dom (x : ℋ (X 4)) (hv : K.g.Dom v w) : K.g.Dom (pushJ x v) w := by
  simpa only [one_mul] using PO.dom_eval (push_slow x).val hv

theorem push_negl (x : ℋ (X 4)) (hv : K.Negl v) : K.Negl (pushJ x v) :=
  fun r => .of_dom (push_dom x (hv r).dom)

end

theorem mul_unit {v : ℋ C} {w c : ℋ ℝ} (hc : K.g.Dom c 1) (hv : K.g.Dom v w) :
    K.g.Dom (c • v) w := by simpa only [one_mul] using hc.smul hv

/-! ## Cast estimates -/

variable {b : ℋ Birth} {I : ℋ (Set ℝ)} {t : ℋ ℝ} {y : ℋ (X 4)}
    {l : ℋ LF} {q : ℋ State} {u : ℋ CLight} {A : ℋ ℝ} {w r : ℝ}

private theorem chart_roll {G : ℋ (X 4 → (C →L[ℂ] C))}
    (hu : Roll b.parcel u t fastT A) (hs : Sail b t) (hG : ∀ x : ℋ (X 4), Slow G x) :
    Roll b.parcel (fun y => G (b.com y) (u y)) t fastT A := by
  have : IsChorale := Equipment.chorale
  simpa only [one_mul] using hu.factor_com (M := G) hs.shape
    (hs.air.1.mono (by price only)) (fun _ _ => hG _)

theorem pull_roll (hs : Sail b t) (hu : Roll b.parcel (u ∘ lab b) t fastT A) :
    Roll b.parcel (recast b u) t fastT A :=
  (chart_roll hu hs pull_slow).congr hs.shape
    (.all fun _ _ => Eventually.of_forall fun y => (recast_eq y _ _).symm)

theorem cast_roll (hs : Sail b t) (hu : Roll b.parcel u t fastT A) :
    Roll b.parcel (castBack b u) t fastT A :=
  chart_roll (hu.seal hs.shape) hs push_slow

theorem recast_roll {i : ℋ BID} (hi : Born i)
    (hu : OnBoard (birth i) u r) :
    Rollable (birth i) (seg (birth i)) (recast (birth i) u) ∧
    Budget (birth i) (seg (birth i)) (Source.m rates) r (recast (birth i) u) := by
  have hs := sea_seg hi
  constructor
  · obtain ⟨a, h⟩ := hs.weight (Source.m rates)
    exact ⟨a+r, fun _ ht =>
      (pull_roll (hs.sail ht) (hu _ ht)).mono ((h ht).1.mul (K.pow_mag _).bd).dom⟩
  · intro y hy
    simpa only [X.cons_tail] using (pull_roll (hs.sail hy.time) (hu _ hy.time)).slice.val hy.box

omit [Ladder] [Equipment] in
theorem cast_eq [Cur] (b : Birth) (u : CLight) (y : X 4) :
    castBack b u y = pushJ (b.com y) (b.parcel.cut (X.tail y) • u y) := rfl

theorem cast_supp (hs : Shape b.parcel) :
    Ev (∀ u y, castBack b u y ≠ 0 → X.tail y ∈ b.parcel.cage) := by
  evt [hs.cut_off] with h
  intro u y hne
  by_contra e
  apply hne
  simp only [castBack, Parcel.seal, (h _ e).self_of_nhds, Pi.zero_apply, zero_smul, map_zero]

theorem cast_box (hs : Shape b.parcel) :
    Ev (∀ u y, castBack b u y ≠ 0 → X.tail y ∈ b.parcel.box) := by
  evt [cast_supp hs, hs.cage_box] with h k
  exact fun _ _ hne => interior_subset (k (h _ _ hne))

section
variable (hs : Sea b I)
include hs

theorem seal_roll (hu : Rollable b I u) : Rollable b I (b.parcel.seal u) := by
  obtain ⟨r, h⟩ := hu
  exact ⟨r, fun _ ht => (h ht).seal hs.shape⟩

theorem seal_diff (hu : Rollable b I u) : Absent b I (b.parcel.seal u - u) := by
  obtain ⟨r, h⟩ := hu
  intro y hy s
  have d := (h hy.time).slice.dust_seal hs.shape hy.box (s-r)
  simp only [Parcel.sealAt, X.cons_tail] at d
  exact Scale.Bd.of_dom (d.trans (by dominance only))

theorem cast_diff (hu : Rollable b I u) (hy : Here b I y) :
    K.Negl (castBack b u y - pushJ (b.com y) (u y)) := by
  have h := push_negl (b.com y) (seal_diff hs hu y hy)
  simp only [Pi.sub_apply, map_sub] at h
  exact h

theorem cast_budget (h : Budget b I w r u) : Budget b I w r (castBack b u) :=
  fun y hy => push_dom (b.com y)
    (((hs.shape.cut (X.tail y)).val.smul (h y hy)).trans (by dominance only))

/-! ## Roll and budget calculus for the alarm -/

omit hs in
theorem clock_roll (hs : Shape b.parcel) (hu : Roll b.parcel u t fastT A)
    {g : ℋ (ℝ → ℝ)} (h : Clocklet g) :
    Roll b.parcel (fun y => g (y 0) • u y) t fastT A :=
  (hu.smul hs ((h t).cost fun _ => by dominance only [fastT_mag])).mono (by dominance only)

theorem clock_rollable {g : ℋ (ℝ → ℝ)} (h : Clocklet g) (hu : Rollable b I u) :
    Rollable b I (fun y => g (y 0) • u y) := by
  obtain ⟨r, h'⟩ := hu
  exact ⟨r, fun _ ht => clock_roll hs.shape (h' ht) h⟩

/-- Lowering the depth weight by one for free. -/
theorem lighten (h : Budget b I w r u) : Budget b I (w-1) r u := by
  intro y hy
  have e : Ev (0 < b.d (y 0)) := Ev.all (b.d_positive _)
  exact (h y hy).trans (by dominance! only [e, (hs.air hy.time).1])

variable (hl : Bearing I l)
include hl

theorem alarm_roll (hu : Rollable b I u) : Rollable b I (alarm b l u) := by
  have hv : Rollable b I (velo b l u) :=
    hu.cp_one hs (fun _ ht => (hs.sail ht).vel_ok (hl ht))
  have ha : Rollable b I (cpOpT b (accel1 (glass l).wave 1) u) :=
    hu.cp_one hs (fun _ ht => (hs.sail ht).accel1_ok (hl ht))
  have two : Clocklet (fun _ => 2) := fun _ => .const (.const 2)
  exact (clock_rollable hs (ramp_sym b).deriv.deriv hu).add
    (clock_rollable hs (ramp_sym b).deriv ((clock_rollable hs two hv).sub ha hs)) hs

theorem alarm_budget (hu : Rollable b I u) (h : Budget b I (Source.m rates) r u) :
    Budget b I (Source.m rates - 1) (r + nine) (alarm b l u) := by
  have hx := (lighten hs h).mono (show r ≤ r+nine from by price only)
  intro y hy
  unfold alarm
  refine .add (mul_unit ((ramp_sym b).deriv.deriv _).val (hx _ hy))
    (mul_unit ((ramp_sym b).deriv _).val (.sub
      (mul_unit (.const 2) (hs.velo_budget hl hu h _ hy))
      (hs.accel1_budget hl hu h _ hy)))

theorem alarm_absent (hu : Rollable b I u) (ha : Absent b I u) :
    Absent b I (alarm b l u) := by
  rw [absent_iff_budget hs (Source.m rates - 1)]
  intro r
  exact (alarm_budget hs hl hu ((absent_iff_budget hs _).mp ha (r-nine))).mono (by price only)

theorem blink_budget (hq : Rollable b I q) (hg : Sized b I r q) :
    Budget b I (Source.m rates - 1) (r + 5*nine) (blink b l q) :=
  cast_budget hs
    ((alarm_budget hs hl (hs.roll_rise hl hq) (hs.rise_budget hl hq hg)).mono (by price only))

theorem sailWave_roll (hq : Rollable b I q) (hg : Sized b I r q)
    (ht : Ev (t ∈ I)) (t₀ : ℋ ℝ) :
    Roll b.parcel (sailWave b t₀ l q) t fastT (b.d t ^ Source.m rates * K.val ^ (r+10*p)) :=
  cast_roll (hs.sail ht) (clock_roll hs.shape
    ((hs.roll_rise hl hq).renew_budget hs ((hs.rise_budget hl hq hg).mono (by price only)) ht)
    (window_sym b t₀))

theorem blink_roll (hq : Rollable b I q) (hg : Sized b I r q) (ht : Ev (t ∈ I)) :
    Roll b.parcel (blink b l q) t fastT (b.d t ^ (Source.m rates-1) * K.val ^ (r+10*p)) := by
  have ru := hs.roll_rise hl hq
  have h := alarm_budget hs hl ru (hs.rise_budget hl hq hg)
  exact cast_roll (hs.sail ht) ((alarm_roll hs hl ru).renew_budget hs (h.mono (by price only)) ht)

end

/-! ## Estimates for launches -/

theorem roll_out (hs : Shape b.parcel) (hc : Ev (IsClosed I))
    (hu : Ev (∀ y, u y ≠ 0 → y 0 ∈ I))
    (ht : ¬ Ev (t ∈ I)) : Roll b.parcel u t fastT A := by
  refine Roll.zero.congr hs ?_
  rw [← Ev.not_iff] at ht
  evt [hc, hu, ht]
  intro y _
  have e : ∀ᶠ v in 𝓝 (X.cons t y), v 0 ∉ I :=
    ((continuous_apply _).continuousAt : ContinuousAt (fun v => v 0) (X.cons t y)).eventually
      (hc.isOpen_compl.mem_nhds ht)
  exact e.mono (fun v hv => Eq.symm (not_ne_iff.mp (fun h => hv (hu v h))))

variable {i : ℋ BID} {f : ℋ Script}

theorem run (hi : Born i) (ht : Start i t) (hl : Quiet i l) (hr : r ≤ 1e8)
    (hf : Packed (birth i).parcel f (K.val ^ r)) :
    Cruise (birth i) (stage (birth i) t) t l f (journey i t l f) ∧
      Roller (birth i) (stage (birth i) t) r (journey i t l f) :=
  (reach hi ht).solution (bearing_stage hi ht hl) hr hf

theorem damp_cost (ht : Ev (t ∈ window b)) (r : ℝ) :
    K.g.Dom (K.val ^ r) (b.damp (fun _ => K.val ^ r) t) := by
  have h : Ev (Real.exp (-1) ≤ Real.exp (b.slot - t)) := by
    evt [ht]
    exact Real.exp_le_exp.mpr (by price only [ht.2])
  have hd : K.g.Dom (Real.exp (-1)) (Real.exp (b.slot - t)) :=
    Gauge.Dom.of_le (by evt [h]; simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using h)
  unfold Birth.damp
  dominance only [hd, Real.exp_pos (-1)]

/-- Outputs of `journey` after reconstruction and clipping: estimates globally,
using evolution bounds on the stage and exact support otherwise. -/
theorem dock_est (hi : Born i) (ht : Start i t) (hl : Quiet i l) (hr : r ≤ 1e8)
    (hf : Packed (birth i).parcel f (K.val ^ r)) :
    (Ev (∀ y, swell i t l f y ≠ 0 →
      X.tail y ∈ (birth i).parcel.cage ∧ y 0 ∈ seg (birth i))) ∧
    (∀ u : ℋ ℝ, Roll (birth i).parcel (swell i t l f) u fastT
      ((birth i).d u ^ Source.m rates * K.val ^ (r + 10*p))) ∧
    Mail i (r + 10*p) (post i t l f) := by
  simp only [swell_eq, post_eq]
  have hs := (reach hi ht).toSea
  have hb := bearing_stage hi ht hl
  obtain ⟨hc, hq⟩ := run hi ht hl hr hf
  refine ⟨?_, ?_, ?_, ?_⟩
  · evt [cast_supp hs.shape, stage_seg hi ht] with h k
    exact fun _ hy => ⟨h _ _ hy, k (sailWave_supp _ _ _ _ hy)⟩
  · intro u
    by_cases he : Ev (u ∈ stage (birth i) t)
    · exact sailWave_roll hs hb hc.roll hq.sized he t
    · exact roll_out hs.shape (.all isClosed_Icc) (.all (sailWave_supp _ _ _)) he
  · evt [cast_supp hs.shape, (Crew.roster.timed hi).time] with h k
    intro y hy
    have hw := blink_supp _ _ _ _ hy
    exact ⟨h _ _ hy, by price only [hw.1, hw.2, k.1, k.2.1]⟩
  · intro u
    by_cases he : Ev (u ∈ window (birth i))
    · have he' : Ev (u ∈ stage (birth i) t) := by
        evt [window_stage hi ht, he] with h he; exact h he
      exact (blink_roll hs hb hc.roll hq.sized he').mono (.mul .refl (damp_cost he _))
    · exact roll_out hs.shape (.all isClosed_Icc) (.all (blink_supp _ _ _)) he

def zone [Cur] (b : Birth) (I : Set ℝ) : Set (X 4) :=
  {y | y 0 ∈ I ∧ X.tail y ∈ b.parcel.box}

theorem here_iff : Here b I y ↔ Ev (y ∈ zone b I) :=
  ⟨fun h => Ev.and_iff.mpr ⟨h.time, h.box⟩,
   fun h => ⟨(Ev.and_iff.mp h).1, (Ev.and_iff.mp h).2⟩⟩

/-- Both comoving outputs vanish off this zone. -/
theorem support (hs : Shape b.parcel) (hw : Ev (window b ⊆ stage b t)) :
    Ev (∀ y, y ∉ zone b (stage b t) → ∀ l q, sailWave b t l q y = 0 ∧ blink b l q y = 0) := by
  evt [cast_box hs, hw] with h w
  intro y hy l q
  constructor
  · by_contra hn
    exact hy ⟨sailWave_supp _ _ _ _ hn, h _ _ hn⟩
  · by_contra hn
    exact hy ⟨w (blink_supp _ _ _ _ hn), h _ _ hn⟩

/-! ## Estimates on arcs
Regularity of symbols gives plotted multipliers on modes.
Thus we can pass plots at values through the cp primitives
(no wave residual estimate needed).
-/

section
variable {l : ℋ (ℝ → LF)} (hs : Sea b I) (hl : Trade I l)

variable {A E F : Type}
  [NormedAddCommGroup A] [NormedSpace ℂ A]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [Join A E F] [Join.OK A E F]

abbrev OnArc (b : ℋ Birth) (I : ℋ (Set ℝ)) (f : ℋ (ℝ → X 4 → E)) :=
  ∀ y : ℋ (X 4), Here b I y → K.Plot .arc (fun s => f s y)

include hs hl

theorem cp_arc {f : ℋ (ℝ → X 4 → E)} (hf : OnArc b I f)
    {a : ℋ (Glass → ℝ → Z4 → A)} (ha : pScope.Regular w a) :
    OnArc b I (fun s => cpOpT b (a (glass (l s)) 1) (f s)) := by
  intro y hy
  refine cp_plot hs.shape ?_ (fun x hx => hf _ (.cons hy.time hx))
  intro k hk
  obtain ⟨P, e, hp, _⟩ := (hs.sail hy.time).tip hy.box hk
  change K.Plot .arc (fun s => a (glass (l s)) 1 (mode b (y 0) (X.tail y) k))
  have e' : ∀ [Cur], P.z = mode b (y 0) (X.tail y) k := congrFun e _
  simp only [← e']
  exact ha.plot (FlightFilm.axis_arc hp.axis (fun s h => hl.bearing s h hy.time) (by price only)
    (hl.plots _ hy.time))
    ⟨.const_bd (show K.Bd 0 (1 : ℋ ℝ) by dominance only), fun _ _ => ps_one⟩

variable {u : ℋ (ℝ → CLight)} {q : ℋ (ℝ → State)}

theorem rise_arc (hq : OnArc b I q) : OnArc b I (fun s => rise b (l s) (q s)) := by
  intro y hy
  obtain ⟨_, h⟩ := hs.weight power
  exact (Scale.Plot.const_bd (h hy.time).1).smul (cp_arc hs hl hq pScope.regular_lift y hy)

theorem alarm_arc (hu : OnArc b I u) : OnArc b I (fun s => alarm b (l s) (u s)) := by
  intro y hy
  have hd := (ramp_sym b).deriv
  exact ((Scale.Plot.const_bd (hd.deriv.bd (y 0))).smul (hu y hy)).add
    ((Scale.Plot.const_bd (hd.bd (y 0))).smul
      (((Scale.Plot.const_bd (show K.Bd 0 (2 : ℋ ℝ) by dominance only)).smul
        (cp_arc hs hl hu pScope.regular_vel y hy)).sub
        (cp_arc hs hl hu pScope.regular_accel1 y hy)))

omit hl in
theorem cast_arc (hu : OnArc b I u) : OnArc b I (fun s => castBack b (u s)) := by
  intro y hy
  have h := Scale.Bd.zero_iff.mpr ((push_slow (b.com y)).val.clm PO.appR)
  exact ((Scale.Plot.const_bd (Scale.Bd.zero_iff.mpr (hs.shape.cut (X.tail y)).val)).smul
    (hu y hy)).clm h.modt

theorem blink_plot (hq : OnArc b I q) : OnArc b I (fun s => blink b (l s) (q s)) :=
  cast_arc hs (alarm_arc hs hl (rise_arc hs hl hq))

theorem sailWave_plot (hq : OnArc b I q) (t : ℋ ℝ) :
    OnArc b I (fun s => sailWave b t (l s) (q s)) :=
  cast_arc hs fun y hy => (Scale.Plot.const_bd ((window_sym b t).bd (y 0))).smul
    (rise_arc hs hl hq y hy)

end

theorem swell_plot (hi : Born i) (ht : Start i t)
    {l : ℋ (ℝ → LF)} {f : ℋ (ℝ → Script)}
    (hl : ∀ s : ℋ ℝ, K.Bd 0 s → Quiet i (l s))
    (hf : ∀ s : ℋ ℝ, K.Bd 0 s → Initial i (f s)) (hlp : LFPlots i l)
    (hfp : ∀ y : ℋ (X 3), Ev (y ∈ (birth i).parcel.box) → K.Plot .arc (fun s => f s y))
    (y : ℋ (X 4)) :
    K.Plot .arc (fun s => swell i t (l s) (f s) y) := by
  simp only [swell_eq]
  have hr := reach hi ht
  by_cases hy : Here (birth i) (stage (birth i) t) y
  · have h : Trade (stage (birth i) t) l :=
      ⟨fun _ hs => bearing_stage hi ht (hl _ hs),
       fun u hu => hlp u (by evt [hu, stage_seg hi ht] with hu h; exact h hu)⟩
    exact sailWave_plot hr.toSea h (q := fun s => journey i t (l s) (f s))
      (hr.solve_plot h hf hfp) _ _ hy
  · rw [here_iff, ← Ev.not_iff] at hy
    refine Scale.Plot.zero.congr (fun s _ => ?_)
    evt [support hr.shape (window_stage hi ht), hy] with h hy
    exact (h y hy _ _).1.symm

/-! ## Mode matching -/

section
variable {E : Type} [NormedAddCommGroup E]

/-- Agreement in powers at moderate size. Package, as in `cp_cmp`,
to pass through operations. -/
def Twin (x y : ℋ E) := K.Modt x ∧ K.Negl (x - y)

theorem Twin.of_eq {x y : ℋ E} (hx : K.Modt x) (e : Ev (x = y)) : Twin x y :=
  ⟨hx, .congr .zero (by evt [e]; rw [e, sub_self])⟩

theorem Twin.smul [NormedSpace ℝ E] {x y : ℋ E} (h : Twin x y) {c d : ℋ ℝ}
    (hc : K.Modt c) (e : Ev (c = d)) : Twin (c • x) (d • y) :=
  ⟨by dominance only [hc, h.1], by
    have h' : K.Negl (c • (x-y)) := by dominance only [hc, h.2]
    exact h'.congr (by evt [e]; rw [smul_sub, e])⟩

variable {x x' y y' : ℋ E}

theorem Twin.right (h : Twin x x') {w : ℋ E} (e : Ev (w = x')) : Twin x w :=
  ⟨h.1, h.2.congr (by evt [e]; rw [e])⟩

theorem Twin.add (h : Twin x x') (k : Twin y y') : Twin (x+y) (x'+y') :=
  ⟨h.1.add k.1, (h.2.add k.2).congr (.all (add_sub_add_comm ..).symm)⟩

theorem Twin.sub (h : Twin x x') (k : Twin y y') : Twin (x-y) (x'-y') :=
  ⟨h.1.sub k.1, (h.2.sub k.2).congr (.all (sub_sub_sub_comm ..))⟩

end

section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
    {a : ℋ (Glass → ℝ → Z4 → A)} (ha : pScope.Regular w a)
include ha

theorem reg_twins {G G' : ℋ Glass} {P : Patch pScope} {v : ℋ (X 4)}
    (h : P.Fits G) (h' : (P.shift v).Fits G') (he : P.Agrees v G.film G'.film) :
    Twin (a G 1 P.z) (a G' 1 (P.shift v).z) :=
  ⟨(ha.sym h ps_one).bd.modt, ha.shift h h' ps_one he⟩

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.Flight.Casting
