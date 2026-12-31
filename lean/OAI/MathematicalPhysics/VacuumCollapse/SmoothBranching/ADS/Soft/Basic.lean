module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.CapsBasics
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.PastActionAPIConePane
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRootPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIKitSizeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Basics
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Wprice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonRMicroCapsCbar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsRoughAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Harness.APIHarness
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIKitCost

/-!
# Wave tools for soft amplitudes

Reality, symmetry, support and regularity "bookkeeping" on the fields of the
long reversal argument (ADS ysoft); and slicing, including an equivalence
of localization with a pointwise version. Also some rules to assist `price` or `wprice`
on the scales used here; open scopes

`ADS.Soft.Bay ADS.Years.TimePrice ADS.Action.KitPrice`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft

set_option autoImplicit false

public section
open scoped RM.Wprice Ultra.Auction

section
open Ultra RM Micro Years Action
open scoped FastInstances FastInstances.Normed

/-! ### Price rules -/

section
variable [Request] [Design] [Scene]

theorem huge_m : Huge 0 m⁻¹ := by
  intro x hx
  obtain ⟨a, ha⟩ := std_zero_iff.mp hx
  price [ha]

theorem huge_M : Huge 0 M⁻¹ := by
  intro x hx
  obtain ⟨a, ha⟩ := std_zero_iff.mp hx
  price [ha]

omit [Request] [Design] [Scene] in
private theorem cheap {H x : Hy ℝ} (hu : Huge 0 H)
    (hx : ∀ a : ℝ, 0 < a → Ev (|x| ≤ H ^ a)) :
    x ≲[Budget.subpow 0 H] 1 := by
  apply hu.bound_subpow_iff.mpr
  intro ε he hp
  obtain ⟨a, ha⟩ := std_zero_iff.mp he
  filter_upwards [hx a (by price [ha, hp]), ha] with u g h
  rwa [h, abs_one, mul_one]

omit [Request] [Design] [Scene] in
private theorem dear {H x : Hy ℝ} (hu : Huge 0 H)
    (hx : ∀ a : ℝ, Ev (H ^ a < x)) :
    1 ≺[Budget.poly 0 H] x := by
  apply hu.strict_poly_iff.mpr
  intro ε he
  obtain ⟨a, ha⟩ := std_zero_iff.mp he
  filter_upwards [hx a, ha] with u g h
  rw [h, abs_one, mul_one]
  exact g.trans_le (le_abs_self _)

namespace Bay
open Wave.WStable

attribute [scoped price_def] mid cost low wgt

@[scoped price_rule puff 0]
theorem puff_gap : 1 ≺[puff] M⁻¹ := huge_M.one_strict

@[scoped price_rule mist 0]
theorem mist_cheap : M⁻¹ ≐[mist] 1 := huge_M.same_poly

@[scoped price_rule faint 0]
theorem faint_gap : 1 ≺[faint] m⁻¹ := huge_m.one_strict

@[scoped price_rule coarse 0]
theorem coarse_cheap : m⁻¹ ≐[coarse] 1 := huge_m.same_poly

variable [Sparse]

@[scoped price_rule puff 0]
theorem puff_cheap : d ^ (-(S 599 : ℝ)) ≲[puff] 1 :=
  cheap huge_M fun _ ha => by price [ha]

@[scoped price_rule mist 0]
theorem mist_gap : 1 ≺[mist] d ^ (-(S 601 : ℝ)) :=
  dear huge_M fun _ => by price []

@[scoped price_rule faint 0]
theorem faint_cheap : d ^ (-(S 799 : ℝ)) ≲[faint] 1 :=
  cheap huge_m fun _ ha => by price [ha]

@[scoped price_rule coarse 0]
theorem coarse_gap : 1 ≺[coarse] d ^ (-(S 801 : ℝ)) :=
  dear huge_m fun _ => by price []

end Bay
end

/-! ### Reflection and parity -/

theorem arc_paneAt [Period] [PaneAPI] (t : ℝ) :
    arc t (mark (paneAt t)) ≤ 1 := by
  apply Classical.epsilon_spec (p := fun i => arc t (mark i) ≤ 1)
  obtain ⟨i, hi⟩ := mark_near t
  exact ⟨i, hi.trans (by linarith [paneStep_le])⟩

theorem oddPart_ap (x : Wave) :
    oddPart x = (2 : ℝ)⁻¹ • (x - reflectWave .inversion x) := by
  rw [oddPart, MatOp.smul_ap, MatOp.sub_ap, MatOp.one_ap,
      ← Complex.coe_smul, Complex.ofReal_inv, Complex.ofReal_ofNat]

private theorem oddPart_mbd {w} {c : ℝ} (hc : 1 ≤ c)
    (h : MBd w w (reflectWave .inversion) c) : MBd w w oddPart c := by
  apply ((MBd.one.sub h).smul _).mono
  rw [norm_inv, Complex.norm_ofNat]
  linarith

section
variable [JointAPI]

theorem reflectWave_involutive (r : Reflection) (x : Wave) :
    reflectWave r (reflectWave r x) = x := by
  rw [← (rowFin_reflectWave r).mul_ap, reflectWave_sq, MatOp.one_ap]

theorem reflectWave_comm (r s : Reflection) :
    reflectWave r ⊚ reflectWave s = reflectWave s ⊚ reflectWave r := by
  have h := congrArg MatOp.dag reflectWave_cross
  rw [MatOp.dag_mul, dag_reflectWave, dag_reflectWave, dag_oppositeOp,
      ← reflectWave_cross] at h
  cases r <;> cases s <;> first | rfl | exact h | exact h.symm

theorem mbd_reflectWave_one (r : Reflection) :
    MBd 1 1 (reflectWave r) 1 :=
  mbd_reflectWave _ zero_le_one fun _ _ _ _ _ => by simp

theorem mbd_reflectWave_temp [Period] (r : Reflection) (s : ℝ) :
    MBd (temp s) (temp s) (reflectWave r) 1 :=
  mbd_reflectWave _ zero_le_one fun _ _ hk _ _ => by
    rw [temp_apply, temp_apply, hk, one_mul]

theorem mbd_reflectWave_full [Period] (r : Reflection) (s : ℝ) :
    MBd (full s) (full s) (reflectWave r) (10 ^ |s|) := by
  have h {i j : RM.CIdx} (hk : i.1 = j.1) (hd : degreeOK (S3.deg i.2) (S3.deg j.2)) :
      lam i ≤ 10 * lam j := by
    have hs : slam i.2 ≤ slam j.2 + 4 := by
      rw [slam, slam, add_right_comm _ 1 4]
      gcongr
      exact_mod_cast hd.2.1
    refine (lam_le_add i).trans ?_
    rw [hk]
    linarith only [hs, slam_le_lam j, one_le_lam j, tlam_le_lam j]
  refine mbd_reflectWave _ (by positivity) fun q p hk _ hd => ?_
  rw [full_apply, full_apply]
  aprice [h hk (degreeOK_symm hd), h hk.symm hd, lam_pos q.1, lam_pos p.1]

theorem rowFin_oddPart : oddPart.RowFin :=
  (.smul (.sub .one (rowFin_reflectWave _)) _)

theorem colFin_oddPart : oddPart.ColFin :=
  (.smul (.sub .one (colFin_reflectWave _)) _)

theorem dag_oddPart : oddPart† = oddPart := by
  rw [oddPart, MatOp.dag_smul, MatOp.dag_sub, MatOp.dag_one, dag_reflectWave,
      map_inv₀, map_ofNat]

theorem oddPart_neg (x : Wave) : reflectWave .inversion (oddPart x) = - oddPart x := by
  rw [oddPart_ap, ← Complex.coe_smul, map_smul, map_sub, reflectWave_involutive,
      ← smul_neg, neg_sub]

omit [JointAPI] in
theorem oddPart_fixed {x : Wave} (h : reflectWave .inversion x = - x) : oddPart x = x := by
  rw [oddPart_ap, h, sub_neg_eq_add, ← two_smul ℝ x, inv_smul_smul₀ (by norm_num)]

theorem oddPart_sq : oddPart ⊚ oddPart = oddPart :=
  MatOp.run_inj (LinearMap.ext fun x => by
    rw [rowFin_oddPart.mul_ap, oddPart_fixed (oddPart_neg _)])

theorem cbarMat_oddPart : cbarMat oddPart = oddPart := by
  rw [oddPart, LinearMap.map_smulₛₗ, map_sub, cbarMat_one, cbarMat_reflectWave,
      map_inv₀, map_ofNat]

theorem mbd_oddPart : MBd 1 1 oddPart 1 :=
  oddPart_mbd le_rfl (mbd_reflectWave_one _)

theorem mbd_oddPart_temp [Period] (s : ℝ) :
    MBd (temp s) (temp s) oddPart 1 :=
  oddPart_mbd le_rfl (mbd_reflectWave_temp _ _)

theorem mbd_oddPart_full [Period] (s : ℝ) :
    MBd (full s) (full s) oddPart (10 ^ |s|) :=
  oddPart_mbd (Real.one_le_rpow (by norm_num) (abs_nonneg _)) (mbd_reflectWave_full _ _)
end

/-! ### Commuting with windows -/

theorem shutter_cbarMat [Period] [GalaxyAPI] [BaseAPI] {I : Type} [Swap I] [Fintype I]
    {f T} (h : Shutter f T) : cbarMat (T I) = T I := by
  classical
  have hi := MeasureTheory.memLp_one_iff_integrable.mp h.memLp
  ext q p
  rw [cbarMat_get, h.barMat_eq, h.eq_scalar, scalarOp_get hi, scalarOp_get hi]
  have inv : Function.Involutive (Swap.rev (I := I)) := Swap.involutive
  simp only [unit_apply, inv.injective.eq_iff]

theorem narrow_reflect [Period] [GalaxyAPI] [JointAPI] {f T} (h : NarrowShutter f T)
    (r : Reflection) (x : Wave) :
    reflectWave r (T _ x) = T _ (reflectWave r x) := by
  have hc : reflectWave r ⊚ T _ = T _ ⊚ reflectWave r := h.spatial _
  rw [← (rowFin_reflectWave _).mul_ap, hc, h.rowFin.mul_ap]

theorem narrow_odd [Period] [GalaxyAPI] [JointAPI] {f T} (h : NarrowShutter f T) (x : Wave) :
    oddPart (T _ x) = T _ (oddPart x) := by
  simp only [oddPart_ap, ← Complex.coe_smul (2 : ℝ)⁻¹]
  rw [map_smul, map_sub, narrow_reflect h]

theorem near_odd [Request] [Design] [Scene] [GalaxyAPI] [JointAPI]
    {x : Hy Wave} {i : HPane} (hx : Near x i) : Near (oddPart x) i := by
  intro j hj
  have e : Ev (oddPart (pane j x) = pane j (oddPart x)) :=
    .of_forall (narrow_odd (pane_narrow _) _)
  refine RBall.congr ?_ e
  wprice [hx j hj, mbd_oddPart]

/-! ### Musical and Score -/

namespace Musical

variable {a b : ℝ} {x y : Wave}
section
variable [Period]

theorem zero : Musical a 0 :=
  ⟨.zero, .zero, map_zero _, map_zero _⟩

theorem add (hx : Musical a x) (hy : Musical a y) : Musical a (x + y) :=
  ⟨hx.cone.add hy.cone, hx.tt.add hy.tt, by rw [map_add, hx.mirror, hy.mirror],
   by rw [map_add, hx.real, hy.real]⟩

theorem neg (hx : Musical a x) : Musical a (-x) :=
  ⟨hx.cone.neg, hx.tt.neg, by rw [map_neg, hx.mirror], by rw [map_neg, hx.real]⟩

theorem sub (hx : Musical a x) (hy : Musical a y) : Musical a (x - y) :=
  sub_eq_add_neg x y ▸ hx.add hy.neg

theorem rsmul (hx : Musical a x) (c : ℝ) : Musical a (c • x) := by
  rw [← Complex.coe_smul]
  exact ⟨hx.cone.smul _, hx.tt.smul _, by rw [map_smul, hx.mirror],
    by rw [LinearMap.map_smulₛₗ, Complex.conj_ofReal, hx.real]⟩

theorem sum {ι : Type*} {x : ι → Wave} {s : Finset ι} (h : ∀ i ∈ s, Musical a (x i)) :
    Musical a (∑ i ∈ s, x i) :=
  Finset.sum_induction x _ (fun _ _ => add) zero h

end

variable [JointAPI]

theorem mono [Period] (hx : Musical a x) (hab : a ≤ b) : Musical b x :=
  { hx with cone := hx.cone.mono hab }

variable [BaseAPI]

theorem reflect [Period] (hx : Musical a x) (r : Reflection) :
    Musical a (reflectWave r x) := by
  have hr := rowFin_reflectWave r
  refine ⟨hx.cone.reflect _, hx.tt.reflect _, ?_, ?_⟩
  · rw [← (rowFin_reflectWave _).mul_ap, reflectWave_comm, hr.mul_ap, hx.mirror]
  · rw [← cbarMat_ap_cbar (.of_rowFin hr), cbarMat_reflectWave, hx.real]

theorem odd [Period] (hx : Musical a x) : Musical a (oddPart x) := by
  rw [oddPart_ap]
  exact (hx.sub (hx.reflect _)).rsmul _

variable [GalaxyAPI]

theorem map_narrow [Period] (hx : Musical a x) {f T} (h : NarrowShutter f T) :
    Musical (a + 1e-7) (T _ x) :=
  ⟨hx.cone.map_narrow h, hx.tt.map_narrow h, by rw [narrow_reflect h, hx.mirror],
   by rw [← cbarMat_ap_cbar (.of_rowFin h.rowFin), shutter_cbarMat h.toShutter, hx.real]⟩

theorem pane [Period] (hx : Musical a x) (i) : Musical (a + 1e-7) (pane i x) :=
  hx.map_narrow (pane_narrow i)

theorem Wide [Request] [Design] [Moment] (hx : Musical a x) (i) :
    Musical (a + 1e-7) (Wide i x) :=
  hx.map_narrow (Wide_narrow i)
end Musical

namespace Score

variable [Request] [Design] [Scene] {a b : ℝ} {x y : Hy Wave}

section
variable [RoughAPI]

theorem zero : Score a 0 :=
  ⟨.of_forall Musical.zero, .zero, by
    wprice [show Ev (Ball (RM.full 8) (0 : Wave) 0) from .of_forall Ball.zero]⟩

theorem add (hx : Score a x) (hy : Score a y) : Score a (x + y) :=
  ⟨(hx.musical.and hy.musical).mono fun p => p.1.add p.2, hx.full.add hy.full,
    by wprice [hx.bound, hy.bound]⟩

theorem sub (hx : Score a x) (hy : Score a y) : Score a (x - y) :=
  ⟨(hx.musical.and hy.musical).mono fun p => p.1.sub p.2, hx.full.sub hy.full,
    by wprice [hx.bound, hy.bound]⟩

theorem rsmul (hx : Score a x) {c : Hy ℝ} (hc : c ≲[coarse] 1) : Score a (c • x) :=
  ⟨hx.musical.mono fun h => h.rsmul _, hx.full.rsmul _, by wprice [hx.bound, hc]⟩

theorem congr (hx : Score a x) (h : Ev (x = y)) : Score a y :=
  ⟨(hx.musical.and h).mono fun p => p.2 ▸ p.1, hx.full.congr h, hx.bound.congr h⟩

end

variable [JointAPI]

theorem mono (hx : Score a x) (hab : a ≤ b) : Score b x :=
  ⟨hx.musical.mono (fun h => h.mono hab), hx.full, hx.bound⟩

theorem odd [BaseAPI] (hx : Score a x) : Score a (oddPart x) := by
  have h (s : ℝ) : Ev (MBd (RM.full s) (RM.full s) oddPart (10 ^ |s|)) :=
    .of_forall (mbd_oddPart_full _)
  exact ⟨hx.musical.mono (fun g => g.odd), fun s => by wprice [h s, hx.full s],
    by wprice [h 8, hx.bound]⟩
end Score

/-! ### Kit operator on waves -/

section
variable [HPeriod] [JointAPI]

theorem shift_coneCut (a : ℝ) :
    Shift .base 1 0 .F .F (coneCut a) := by
  refine ⟨fun s => ?_⟩
  rw [add_zero]
  exact .of_mbd (.of_forall (mbd_coneCut_full _ _))

theorem shift_projectTT :
    Shift .base 1 0 .F .F projectTT := by
  refine ⟨fun s => ?_⟩
  rw [add_zero]
  exact .of_mbd (.of_forall (mbd_projectTT_full _))

theorem shift_reflectWave (r : Reflection) :
    Shift .base 1 0 .F .F (reflectWave r) := by
  refine ⟨fun s => ?_⟩
  rw [add_zero]
  change OMB _ (full s) (full s) _ _
  wprice [show Ev (MBd (full s) (full s) (reflectWave r) (10 ^ |s|))
    from .of_forall (mbd_reflectWave_full _ _)]
end

variable [Request] [Design] [Scene] {x y : Hy Wave}
variable [RoughAPI] [Kit] [KitBasic] [KitCost]

theorem pi_pair (hx : Full x) (hy : Full y) :
    Ev (pair (opPi x) y = pair x (opPi y)) := by
  filter_upwards [KitCost.pi.shift.ready.law hx hy, KitBasic.pi_dag] with _ he hd
  rwa [hd] at he

theorem pi_cbar [BaseAPI] (hx : Full x) :
    Ev (opPi (cbar x) = cbar (opPi x)) := by
  have g : Ev (MatOp.AppOK opPi x) := by
    filter_upwards [KitCost.pi.shift.omb_one.maps, hx 1] with _ hm hx
    exact .of_mmaps hm hx
  filter_upwards [g, KitBasic.pi_bar] with _ he hc
  rw [← cbarMat_ap_cbar he, hc]

variable [JointAPI]

theorem pi_tt (hx : Full x) (htx : Ev (IsTT x)) : Ev (IsTT (opPi x)) := by
  filter_upwards [htx, KitCost.pi.shift.ready.mul_ap shift_projectTT.ready hx, KitBasic.pi_tt]
    with _ ht he hc
  rw [IsTT, ← rowFin_projectTT.mul_ap, ← hc, he, ht.fixed]

theorem pi_reflect (r : Reflection) (hx : Full x) :
    Ev (opPi (reflectWave r x) = reflectWave r (opPi x)) := by
  filter_upwards [KitCost.pi.shift.ready.mul_ap (shift_reflectWave r).ready hx,
    KitBasic.pi_reflect r] with _ he hc
  rw [← he, hc, (rowFin_reflectWave _).mul_ap]

theorem pi_odd (hx : Full x) :
    Ev (opPi (oddPart x) = oddPart (opPi x)) := by
  filter_upwards [pi_reflect .inversion hx] with _ he
  rw [oddPart, MatOp.smul_ap, map_smul, MatOp.sub_ap, MatOp.one_ap, map_sub,
    MatOp.smul_ap, MatOp.sub_ap, MatOp.one_ap, he]

variable [Stage] [Harness.Path]

theorem pi_eq_path (hx : Full x) (hc : Ev (InCone 0.8 x)) :
    Ev (opPi x = opPath x + opB x) := by
  have cut := (shift_coneCut 0.8).ready
  filter_upwards [KitBasic.pi_cone, hc, KitCost.pi.shift.ready.mul_ap cut hx,
    Harness.Path.tension.shift.ready.mul_ap cut hx, KitCost.b.shift.ready.mul_ap cut hx]
    with _ he hc hπ hh hb
  have hr : senseTau.RowFin := by
    joint_norm
    exact rowFin_cjoint _
  rw [hc.fixed] at hπ hh hb
  rw [← hπ, he, opPath, MatOp.add_mul, MatOp.add_ap, MatOp.sub_mul,
      MatOp.sub_ap, MatOp.sub_ap, hh, hb, hr.mul_ap, hc.fixed]

theorem pi_cone (a b : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 0.8) (hab : a + 0.0001 ≤ b)
    (hb : 0.02 ≤ b) (hx : Full x) (hc : Ev (InCone a x)) :
    Ev (InCone b (opPi x)) := by
  filter_upwards [pi_eq_path hx (hc.mono fun h => h.mono ha'), hc, KitBasic.b_dag, KitBasic.b_cone,
    Harness.Path.tension.regular,
    Harness.Path.tension.shift.ready.mul_ap (shift_coneCut a).ready hx] with _ he hc hd hbc hexa hm
  rw [he, opPath, MatOp.sub_ap]
  refine .add (.sub ?_ ?_) ?_
  · exact (hc.mono (by linarith only [hab])).map_csp _
  · have hw := hexa.narrow.widen a b ha (ha'.trans (by norm_num)) hab
    rw [hc.fixed] at hm
    rw [InCone, ← hm, ← (rowFin_coneCut _).mul_ap, hw]
  · have hw := congrArg MatOp.dag hbc
    rw [MatOp.dag_mul, dag_coneCut, hd] at hw
    apply InCone.mono _ hb
    rw [InCone, ← (rowFin_coneCut _).mul_ap, hw]

theorem pi_musical [BaseAPI] (a b : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 0.8)
    (hab : a + 0.0001 ≤ b) (hb : 0.02 ≤ b) (hx : Full x) (hc : Ev (Musical a x)) :
    Ev (Musical b (opPi x)) := by
  filter_upwards [hc, pi_cone a b ha ha' hab hb hx (hc.mono fun h => h.cone),
    pi_tt hx (hc.mono fun h => h.tt), pi_reflect .wall hx, pi_cbar hx]
    with _ h hcone htt hwall hreal
  exact ⟨hcone, htt, by rw [← hwall, h.mirror], by rw [← hreal, h.real]⟩

end

open Ultra RM Micro Years Action
open MeasureTheory
open scoped FastInstances FastInstances.Normed

/-! ### Integrated amplitudes and localization -/

variable {I : Type}

/-- L¹ in time of spatial L². -/
@[expose]
noncomputable def calories [Period] (x : CField I) : ℝ :=
  ∫ t, wnorm 1 (atTime x t) ∂timeVol

theorem wnorm_rsmul {x : Arr I} {w} (hx : Fits w x) (r : ℝ) :
    wnorm w (r • x) = |r| * wnorm w x := by
  obtain rfl | hr := eq_or_ne r 0
  · rw [zero_smul, abs_zero, zero_mul, wnorm_zero]
  have h : Fits w (r • x) := by wprice [hx]
  have g : Ball w (r⁻¹ • (r • x)) (|r|⁻¹ * wnorm w (r • x)) := by wprice [h]
  rw [inv_smul_smul₀ hr] at g
  wprice [hx, hr, g]

section
variable [Period]

theorem calories_nonneg (x : CField I) : 0 ≤ calories x :=
  integral_nonneg fun _ => wnorm_nonneg _ _

theorem calories_zero : calories (0 : CField I) = 0 := by
  simp only [calories, map_zero, Pi.zero_apply, wnorm_zero, integral_zero]

variable [TimeAPI] {x y : CField I}

theorem shutter_slice {f T} (h : Shutter f T) (hx : Fits 1 x) (t : ℝ) :
    atTime (T I x) t = f t • atTime x t := by
  rw [h.eq_scalar, ← Complex.coe_smul]
  exact atTime_scalarOp_time (h.periodic.comp Complex.ofReal)
    (Complex.ofRealCLM.differentiable.comp (h.smooth.differentiable (by simp)))
    (sliceable_of_one hx) t

theorem slice_norm_le (hx : Fits (temp 1) x) (t : ℝ) :
    wnorm 1 (atTime x t) ≤ 4 * wnorm (temp 1) x :=
  (ball_atTime_one hx.self t).wnorm_le

theorem slice_sq_le (hx : Fits (temp 1) x) (t : ℝ) :
    wnorm 1 (atTime x t) ^ 2 ≤ 16 * wnorm 1 x * wnorm (temp 1) x := by
  have hw : (1 : Wt (RM.CIdx × I)) ≤ temp 1 := temp.one_le zero_le_one
  have fg := hx.wmono hw
  rcases (wnorm_nonneg 1 x).eq_or_lt with h | h
  · obtain rfl := (fg.self.mono h.ge).eq_zero
    simp only [wnorm_zero, map_zero, Pi.zero_apply]
    norm_num
  have hp : 1 ≤ wnorm (temp 1) x / wnorm 1 x :=
    (one_le_div h).mpr (hx.self.wmono hw).wnorm_le
  have ht := ball_atTime_scaled (w := 1) (u := x) (A := wnorm 1 x) hp
    (by rw [spread_one]; exact fg.self)
    (by rw [spread_one, one_mul, div_mul_cancel₀ _ h.ne']; exact hx.self)
    t
  apply (pow_le_pow_left₀ (wnorm_nonneg ..) ht.wnorm_le 2).trans
  rw [mul_pow, mul_pow, Real.sq_sqrt (zero_le_one.trans hp)]
  field_simp
  ring_nf
  exact le_rfl

theorem calories_integrable (hx : Fits (temp 1) x) :
    Integrable (fun t => wnorm 1 (atTime x t)) timeVol :=
  memLp_one_iff_integrable.mp (memLp_timeVol (continuous_wnorm_atTime_one hx))

theorem calories_eq (hx : Fits (temp 1) x) (s : ℝ) :
    calories x = ∫ t in s..s + Period.len, wnorm 1 (atTime x t) :=
  (time_integral ((atTime_per x).comp _) (calories_integrable hx) s).symm

theorem wnorm_sq_eq_interval [Countable I] (hx : Fits 1 x) (s : ℝ) :
    wnorm 1 x ^ 2 = ∫ t in s..s + Period.len, wnorm 1 (atTime x t) ^ 2 := by
  rw [wnorm_sq_eq_atTime_one hx]
  exact (time_integral
    ((atTime_per x).comp (fun u => wnorm 1 u ^ 2)) (tl2_atTime_one hx).integrable s).symm

theorem calories_add (hx : Fits (temp 1) x) (hy : Fits (temp 1) y) :
    calories (x + y) ≤ calories x + calories y := by
  have hf := calories_integrable hx
  have hg := calories_integrable hy
  unfold calories
  rw [← integral_add hf hg]
  refine integral_mono (calories_integrable (hx.add hy)) (hf.add hg) fun t => ?_
  rw [map_add, Pi.add_apply]
  wprice [fits_atTime_one hx t, fits_atTime_one hy t]

theorem calories_sum {α : Type*} {x : α → CField I} {s : Finset α}
    (hx : ∀ i ∈ s, Fits (temp 1) (x i)) :
    calories (∑ i ∈ s, x i) ≤ ∑ i ∈ s, calories (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, calories_zero]
  | @insert i s hi ih =>
    have hy : ∀ j ∈ s, Fits (temp 1) (x j) := fun j hj => hx _ (Finset.mem_insert_of_mem hj)
    have hx := hx i (Finset.mem_insert_self ..)
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (calories_add hx (.sum hy)).trans (add_le_add le_rfl (ih hy))

end

open intervalIntegral

private theorem continuous_sq {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun t => f t ^ 2) := hf.pow 2

theorem exists_intervalIntegral_le {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : Continuous f) :
    ∃ t ∈ Set.Icc a b, (∫ t in a..b, f t) ≤ (b - a) * f t := by
  obtain ⟨t, ht, hg⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hab) hf.continuousOn
  refine ⟨t, ht, ?_⟩
  simpa only [intervalIntegral.integral_const, smul_eq_mul] using
    integral_mono_on hab (hf.intervalIntegrable _ _ (μ := volume))
      (g := fun _ => f t) intervalIntegrable_const fun _ hx => hg hx

theorem sq_intervalIntegral_le {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ t in a..b, f t) ^ 2 ≤ (b - a) * ∫ t in a..b, f t ^ 2 := by
  rcases hab.eq_or_lt with rfl | hab
  · simp only [integral_same, sub_self]; norm_num
  set k := ∫ t in a..b, f t
  have h : (∫ t in a..b, (2 * k*(b - a)) * f t) ≤ ∫ t in a..b, k ^ 2 + (b - a)^2 * f t ^ 2 :=
    integral_mono_on hab.le ((hf.intervalIntegrable _ _).const_mul _)
      (intervalIntegrable_const.add (((continuous_sq hf).intervalIntegrable _ _).const_mul _))
      fun t _ => by linarith only [sq_nonneg (k - (b - a) * f t)]
  rw [integral_add intervalIntegrable_const
        (((continuous_sq hf).intervalIntegrable _ _).const_mul _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, smul_eq_mul] at h
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hab)
  linarith only [h]

/-- If τ ∈ [D, L−D] then |fold τ|≥D. -/
theorem abs_fold_ge [Period] {D τ : ℝ} (h : D ≤ τ) (h' : τ ≤ Period.len - D) :
    D ≤ |fold τ| := by
  obtain ⟨n, e⟩ := exists_fold τ
  rw [e, zsmul_eq_mul]
  rcases le_or_gt 0 n with hn | hn
  · exact le_trans (le_add_of_le_of_nonneg h
      (mul_nonneg (by exact_mod_cast hn) Period.len_pos.le)) (le_abs_self _)
  · have h₁ : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn
    refine le_trans ?_ (neg_le_abs _)
    linarith only [h', mul_le_mul_of_nonneg_right h₁ Period.len_pos.le]

section
variable [Period] [TimeAPI] [Countable I] {x : CField I}

theorem wnorm_sq_le_slice (hx : Fits (temp 1) x) :
    ∃ t : ℝ, wnorm 1 x ^ 2 ≤ Period.len * wnorm 1 (atTime x t) ^ 2 := by
  rw [wnorm_sq_eq_interval (hx.wmono (temp.one_le zero_le_one)) 0, zero_add]
  obtain ⟨t, _, ht⟩ := exists_intervalIntegral_le Period.len_pos.le
    (continuous_sq (continuous_wnorm_atTime_one hx))
  exact ⟨t, by simpa only [sub_zero] using ht⟩

theorem integral_slice_sq_le (hx : Fits (temp 1) x) {a b : ℝ}
    (h : a ≤ b) (h' : b ≤ a + Period.len) :
    (∫ t in a..b, wnorm 1 (atTime x t)) ^ 2 ≤ (b - a) * wnorm 1 x ^ 2 := by
  apply (sq_intervalIntegral_le h (continuous_wnorm_atTime_one hx)).trans
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr h)
  have hc := continuous_sq (continuous_wnorm_atTime_one hx)
  rw [wnorm_sq_eq_interval (hx.wmono (temp.one_le zero_le_one)) a,
      ← integral_add_adjacent_intervals (hc.intervalIntegrable _ b)
        (hc.intervalIntegrable _ (a + Period.len))]
  exact le_add_of_nonneg_right (integral_nonneg_of_forall h' fun _ => sq_nonneg _)

private theorem calories_crop (hx : Fits (temp 1) x) (s D : ℝ) (hd : 2 ≤ D)
    (hl : 2 * D ≤ Period.len) :
    ∃ t, D ≤ arc t s ∧ calories x ≤ D * wnorm 1 x + Period.len * wnorm 1 (atTime x t) := by
  have h : s - D ≤ s + D := by linarith only [hd]
  have h' : s + D ≤ s - D + Period.len := by linarith only [hl]
  have hc := continuous_wnorm_atTime_one hx
  rw [calories_eq hx (s - D),
      ← integral_add_adjacent_intervals (hc.intervalIntegrable _ (s + D))
        (hc.intervalIntegrable _ _)]
  obtain ⟨t, ⟨h₁,h₂⟩, ht⟩ := exists_intervalIntegral_le h' hc
  refine ⟨t, abs_fold_ge (by linarith only [h₁]) (by linarith only [h₂]), add_le_add ?_ ?_⟩
  · refine le_of_sq_le_sq ?_ (mul_nonneg (by linarith only [hd]) (wnorm_nonneg ..))
    rw [mul_pow]
    exact (integral_slice_sq_le hx h h').trans
      (mul_le_mul_of_nonneg_right (by linarith only [hd, sq_nonneg (D - 2)]) (sq_nonneg _))
  · exact ht.trans (mul_le_mul_of_nonneg_right (by linarith only [hd]) (wnorm_nonneg ..))
end

/-! ### Galactic localization via slices

On fields of even modest regularity, localization is interchangeable
with pointwise localization of the slices (always modulo L² quantities
smaller than all powers of m).
-/

namespace Bay
attribute [scoped price_rule arc] arc_nonneg
end Bay

open scoped Bay

variable [Request] [Design] [Scene]

theorem length_bounds :
    Ev (M ^ (-1.01 : ℝ) ≤ Period.len ∧ Period.len ≤ M ^ (-1.011 : ℝ)) := by
  simp only [Years.len_eq]
  exact Yperiod_bounds

variable {x : Hy (CField I)} {i : HPane} {t : Hy ℝ}

theorem galaxy_paneAt_iff [PaneAPI] :
    Galaxy i (paneAt t) ↔ arc t (mark i) ≲ d ^ (-0.5 : ℝ) := by
  have e : Ev (|arc (mark i) (mark (paneAt t)) - arc t (mark i)| ≤ 1) :=
    .of_forall (by
      intro
      rw [arc_comm, abs_sub_comm]
      exact (arc_sub_arc_le ..).trans (arc_paneAt _))
  unfold Galaxy
  price [e]

variable [TimeAPI]

theorem slice_moot (hx : OBall coarse (temp 1) x 1) (hm : Moot x) (t : Hy ℝ) :
    wnorm 1 (atTime x t) ≺[coarse] 1 :=
  let g : Ev (wnorm 1 (atTime x t) ^ 2 ≤ 16 * wnorm 1 x * wnorm (temp 1) x) :=
    hx.fits.mono fun h => slice_sq_le h _
  by wprice [hx, hm, g]

theorem moot_of_slice [Countable I] (hx : Ev (Fits (temp 1) x))
    (h : ∀ t : Hy ℝ, wnorm 1 (atTime x t) ≺[coarse] 1) : Moot x := by
  obtain ⟨t, ht⟩ := ev_exists.mp (hx.mono fun g => wnorm_sq_le_slice g)
  have hg : Ev (Fits 1 x) := hx.mono fun g => g.wmono (temp.one_le zero_le_one)
  wprice [hg, ht, h t, length_bounds]

theorem slice_bound (hx : OBall coarse (temp 1) x 1) (t : Hy ℝ) :
    wnorm 1 (atTime x t) ≲[coarse] 1 :=
  let g : Ev (wnorm 1 (atTime x t) ≤ 4 * wnorm (temp 1) x) :=
    hx.fits.mono fun h => slice_norm_le h _
  by wprice [hx, g]

variable [GalaxyAPI]

private theorem pane_slice_eq (hx : Ev (Fits (temp 1) x)) (i : HPane) (t : Hy ℝ) :
    Ev (wnorm 1 (atTime (pane i x) t) = |paneFn i t| * wnorm 1 (atTime x t)) := by
  filter_upwards [hx] with _ hx
  have e := shutter_slice (pane_narrow i).toShutter
    (hx.wmono (temp.one_le zero_le_one)) t
  rw [e, wnorm_rsmul (fits_atTime_one hx t)]

variable [PaneAPI] [Fintype I]

theorem slice_moot_pane [RoughAPI] (hx : OBall coarse (temp 1) x 1)
    (hm : Moot (pane (paneAt t) x)) : wnorm 1 (atTime x t) ≺[coarse] 1 := by
  obtain ⟨c, hp, hc⟩ := paneFn_lower
  have hb : Ev (c ≤ paneFn (paneAt t) t) := .of_forall (hc (arc_paneAt _))
  have hg : OBall coarse (temp 1) (pane (paneAt t) x) 1 := by
    have hw : OMB coarse (temp 1) (temp 1) (pane (paneAt t) (I := I)) 1 :=
      ((smooth_pane _ _).tt le_rfl).shift.omb (show 1 + 0 ≤ (1 : ℝ) by norm_num)
    wprice [hx, hw]
  wprice [hb, hp, pane_slice_eq hx.fits (paneAt t) t, slice_moot hg hm t]

variable [BrightSky]

theorem moot_pane_of_slice (hx : OBall coarse (temp 1) x 1)
    (h : ∀ t : Hy ℝ, Galaxy i (paneAt t) → wnorm 1 (atTime x t) ≺[coarse] 1) :
    Moot (pane i x) := by
  have hf : Ev (Fits (temp 1) (pane i x)) :=
    hx.fits.mono fun g => ((pane_narrow _).temp_maps _).ap g
  apply moot_of_slice hf
  intro t
  have e := pane_slice_eq hx.fits i t
  by_cases hi : Galaxy i (paneAt t)
  · have hb : Ev (|paneFn i t| ≤ 1) := .of_forall ((pane_narrow _).bound _)
    price [e, h t hi, hb]
  · rw [galaxy_paneAt_iff] at hi
    have hf : FarArc t (mark i) :=
      farArc_of_bound (show (0 : ℝ) < 0.5 by norm_num) (by price [hi])
    have hp := paneFn_tail 0 hf
    simp only [iteratedDeriv_zero] at hp
    price [e, hp, slice_bound hx t]

variable [RoughAPI]

theorem near_iff_slice (hx : OBall coarse (temp 1) x 1) :
    Near x i ↔ ∀ t : Hy ℝ, ¬ Galaxy i (paneAt t) → wnorm 1 (atTime x t) ≺[coarse] 1 :=
  ⟨fun hn _ hg => slice_moot_pane hx (hn _ hg),
   fun h _ hj => moot_pane_of_slice hx fun t ht => h t fun hi => hj (hi.trans ht.symm)⟩

theorem agree_iff_slice {y : Hy (CField I)} (hx : OBall coarse (temp 1) (x - y) 1) :
    Agree x y i ↔ ∀ t : Hy ℝ, Galaxy i (paneAt t) → wnorm 1 (atTime (x - y) t) ≺[coarse] 1 :=
  ⟨fun hn _ hg => slice_moot_pane hx (hn _ hg),
   fun h _ hj => moot_pane_of_slice hx fun t ht => h t (hj.trans ht)⟩

theorem agree_zero_iff_slice (hx : OBall coarse (temp 1) x 1) :
    Agree x 0 i ↔ ∀ t : Hy ℝ, Galaxy i (paneAt t) → wnorm 1 (atTime x t) ≺[coarse] 1 := by
  have g : OBall coarse (temp 1) (x - 0) 1 := by simpa only [sub_zero] using hx
  simp only [agree_iff_slice g, sub_zero]

/-- Integrated bound from localization, with arbitrary harmless
remainder (any scale non-moot). -/
theorem calories_le_near (hx : OBall coarse (temp 1) x 1) (hn : Near x i)
    {A : Hy ℝ} (ha : 1 ≲[coarse] A) :
    Ev (calories x ≤ d⁻¹ * wnorm 1 x + |A|) := by
  have hl : Ev (2 ≤ d⁻¹ ∧ 2 * d⁻¹ ≤ Period.len) := by price [length_bounds]
  obtain ⟨t, ht⟩ := ev_exists.mp ((hx.fits.and hl).mono fun g =>
    calories_crop g.1 (mark i) _ g.2.1 g.2.2)
  have hg : ¬ Galaxy i (paneAt t) := by
    rw [galaxy_paneAt_iff]
    price [ht.mono fun g => g.1]
  have he := (near_iff_slice hx).mp hn t hg
  have g : Ev (Period.len * wnorm 1 (atTime x t) ≤ |A|) := by price [he, ha, length_bounds]
  exact (ht.and g).mono fun h => h.1.2.trans (add_le_add le_rfl h.2)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft
