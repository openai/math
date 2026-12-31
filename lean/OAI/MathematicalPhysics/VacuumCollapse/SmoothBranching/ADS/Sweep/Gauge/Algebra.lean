module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Gauge.Lift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.MaxwellAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsMetricBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing

/-!
# Gauge: construction of the lift

* State encoding and error formulas: `makeStateAPI`.
* Boost adaptation: `makeAdapterAPI`.
* Smooth slot formulas on jets: `makeManufacturingAPI` and `makeLiftAPI`.
* Recovery from ADM data: `makeLiftSliceAPI`.
* `exact_lift_pos`: apply first on the physical region. Extension to
  the wall and marked boundary analysis in subsequent files.

For background/application in ADf see `Gauge.Lift`. Here we need no
solver ingredients; these are algebraic, jet calculus and CEFE arguments.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Gauge

set_option autoImplicit false

noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open Cartan CEFE _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

/-! ## Inverting spatial extraction

`TimeFrame` suffices since the diagonal property (`antiAt` = 0)
determines the mixed components of r in such a frame. -/

section State

public lemma tail_join {E : Type} (t : E) (b : Sp3 E) : tail (join t b) = b := by
  funext i
  fin_cases i <;> rfl

public lemma join_tail {E : Type} (a : Frm E) : join (a 0) (tail a) = a := by
  funext i
  fin_cases i <;> rfl

lemma spatial_raw (s : State) (a : TAlg) :
    (s.raw 1 a).spatial = spatialOf s := by
  -- Spatial part of pull₂ only depends on spatial columns
  exact Prod.ext rfl (Prod.ext (tail_join a _) rfl)

public lemma r_one (s : State) (a : TAlg) :
    (s.raw 1 a).r = pull₂ (s.cof a) (diagonal s.v) := one_smul ..

public lemma pull_raw {s : State} {a : TAlg} (h : TimeFrame (s.cof a)) :
    pull₂ (s.cof a)⁻¹ (s.raw 1 a).r = diagonal s.v := by
  rw [r_one, ← pull₂_mul, h.mul_inv, pull₂_one]

lemma anti_raw {s : State} {a : TAlg} (h : TimeFrame (s.cof a)) :
    antiAt (s.cof a) (s.raw 1 a).r = 0 := by
  rw [antiAt, pull_raw h]
  exact funext fun _ => sub_self _

lemma encode_raw {s : State} {a : TAlg} (h : TimeFrame (s.cof a)) (hψ : s.ψ = 0) :
    encode (s.raw 1 a) = s := by
  refine Prod.ext (Prod.ext rfl (tail_join a _)) ?_
  change join 0 (pull₂ (s.cof a)⁻¹ (s.raw 1 a).r).2 = s.spin
  rw [pull_raw h, ← hψ]
  exact join_tail s.spin

lemma diagonal_of_anti {r : Two LorAlg} (h : anti r = 0) : diagonal r.2 = r := by
  exact Prod.ext (funext fun i => (sub_eq_zero.mp (congrFun h i)).symm) rfl

section
variable [MaxwellAPI]
open CEFE.MaxwellAPI

lemma spatial_state {b : RawSp} {a : TAlg} (h : TimeFrame ((stateOf b).cof a)) :
    spatialOf (stateOf b) = b := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  let st : MaxA → State := fun v => ((b.I, b.A), join 0 v)
  suffices hex : ∃ v, (spatialOf (st v)).r = b.r from Classical.epsilon_spec hex
  let m := (stateOf b).cof a
  let r := completeR m 0 b.r
  let q := pull₂ m⁻¹ r
  let s := st q.2
  have hq : anti q = 0 := antiAt_complete h ..
  have hv : s.v = q.2 := tail_join 0 q.2
  refine ⟨q.2, ?_⟩
  rw [← spatial_raw _ a]
  change (s.raw 1 a).r.2 = b.r
  rw [r_one, hv, diagonal_of_anti hq]
  change (pull₂ m (pull₂ m⁻¹ r)).2 = _
  rw [← pull₂_mul, show m⁻¹ * m = 1 from h.inv_mul, pull₂_one]
  rfl

lemma raw_complete {s : State} {a : TAlg} (h : TimeFrame (s.cof a)) :
    (s.raw 1 a).r = completeR (s.cof a) 0 (spatialOf s).r := by
  rw [← spatial_raw _ a, ← anti_raw h]
  exact (complete_antiAt h _).symm

lemma state_complete {b : RawSp} {a : TAlg} (h : TimeFrame ((stateOf b).cof a)) :
    ((stateOf b).raw 1 a).r = completeR ((stateOf b).cof a) 0 b.r := by
  rw [raw_complete h, spatial_state h]

lemma recode_complete {u : Raw} (h : TimeFrame u.cof) :
    (recode u).r = completeR u.cof 0 u.r.2 := by
  rw [recode, ← stateOf_spatial_cof u]
  exact state_complete (by rwa [stateOf_spatial_cof])

lemma state_spatial {s : State} {a : TAlg} (h : TimeFrame (s.cof a)) (hψ : s.ψ = 0) :
    stateOf (spatialOf s) = s := by
  let y := stateOf (spatialOf s)
  have ht : TimeFrame (y.cof a) := h
  have he : y.raw 1 a = s.raw 1 a :=
    Prod.ext rfl (Prod.ext rfl ((state_complete ht).trans (raw_complete h).symm))
  exact (encode_raw ht rfl).symm.trans
    ((congrArg encode he).trans (encode_raw h hψ))

end

/-! ### Regularity -/

section
variable {k : ℕ∞ω} {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {x : E}

@[elab_without_expected_type]
public lemma cdSeq {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F} {g : F → G} (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ k g (f x)) :
    ContDiffAt ℝ k (fun y => g (f y)) x := hg.comp x hf

public lemma cdJoin {t : E → F} {v : E → Sp3 F}
    (ht : ContDiffAt ℝ k t x) (hv : ContDiffAt ℝ k v x) :
    ContDiffAt ℝ k (fun y => join (t y) (v y)) x := by
  apply contDiffAt_pi.mpr
  intro i
  have h := contDiffAt_pi.mp hv
  fin_cases i
  · exact ht
  · exact h 0
  · exact h 1
  · exact h 2

public lemma cdTail {f : E → Frm F} (hf : ContDiffAt ℝ k f x) :
    ContDiffAt ℝ k (fun y => tail (f y)) x :=
  contDiffAt_pi.mpr fun i => contDiffAt_pi.mp hf i.succ

public lemma cdDiagonal {v : E → MaxA} (hv : ContDiffAt ℝ k v x) :
    ContDiffAt ℝ k (fun y => diagonal (v y)) x := by
  refine ContDiffAt.prodMk ?_ hv
  refine contDiffAt_pi.mpr fun i => ?_
  have h := contDiffAt_pi.mp hv i
  exact h.snd.neg.prodMk h.fst

variable [MaxwellAPI]

lemma cdComplete {m : E → Mat 4 4} {v w : E → MaxA}
    (hm : ContDiffAt ℝ k m x) (ht : TimeFrame (m x))
    (hv : ContDiffAt ℝ k v x) (hw : ContDiffAt ℝ k w x) :
    ContDiffAt ℝ k (fun y => completeR (m y) (v y) (w y)) x :=
  cdSeq (hm.prodMk (hv.prodMk hw)) (MaxwellAPI.cd_completeR k _ ht)

end

lemma cdSpatial (k : ℕ∞ω) : ContDiff ℝ k spatialOf := by
  rw [contDiff_iff_contDiffAt]
  intro s
  have h : ContDiffAt ℝ k id s := contDiffAt_id
  have hA : ContDiffAt ℝ k (fun w => w.A 0) s :=
    cdJoin contDiffAt_const h.fst.snd
  have hr : ContDiffAt ℝ k (fun w => ((0, w.A 0, 0) : Raw)) s :=
    contDiffAt_const.prodMk (hA.prodMk contDiffAt_const)
  have hm : ContDiffAt ℝ k (fun w => w.cof 0) s := cd_rawcof hr
  have hp := slotCd_pull₂ hm (cdDiagonal (cdTail h.snd))
  exact h.fst.fst.prodMk (h.fst.snd.prodMk ((contDiffAt_const (c := (1:ℝ))).smul hp).snd)

variable [MaxwellAPI]
open CEFE.MaxwellAPI

lemma state_formula {b : RawSp} {a : TAlg} (h : TimeFrame ((stateOf b).cof a)) :
    stateOf b =
      let m := (stateOf b).cof a
      ((b.I, b.A), join 0 (pull₂ m⁻¹ (completeR m 0 b.r)).2) := by
  dsimp only
  rw [← state_complete h, pull_raw h]
  exact Prod.ext rfl (join_tail (stateOf b).spin).symm

lemma cdState (k : ℕ∞ω) {b : RawSp} {a : TAlg} (h : TimeFrame ((stateOf b).cof a)) :
    ContDiffAt ℝ k stateOf b := by
  have hb : ContDiffAt ℝ k id b := contDiffAt_id
  have hm : ContDiffAt ℝ k (fun z => (stateOf z).cof a) b :=
    cdSeq (hb.prodMk (contDiffAt_const (c := a))) (cd_cof_stateOf k).contDiffAt
  have hr := cdComplete hm h (contDiffAt_const (c := 0)) hb.snd.snd
  have hv := (slotCd_pull₂ (hm.matrix_inv h.det) hr).snd
  have hs := (hb.fst.prodMk hb.snd.fst).prodMk (cdJoin (contDiffAt_const (c := 0)) hv)
  apply hs.congr_of_eventuallyEq
  filter_upwards [eventually_cof_stateOf h] with z hz
  exact state_formula hz

/-! ### Re-encoding error -/

def correction (z : Raw × Tri HP) : Raw :=
  let m := z.1.cof
  (0, 0, completeR m 0 z.1.r.2 - completeR m (readAt m z.2) z.1.r.2)

lemma cdCorrection (k : ℕ∞ω) {z : Raw × Tri HP} (h : TimeFrame z.1.cof) :
    ContDiffAt ℝ k correction z := by
  have hz : ContDiffAt ℝ k (fun x => x) z := contDiffAt_id
  have hm : ContDiffAt ℝ k (fun x => x.1.cof) z := cd_rawcof hz.fst
  have hr : ContDiffAt ℝ k (fun x => x.1.r.2) z := (cd_rawr hz.fst).snd
  have ha : ContDiffAt ℝ k (fun x => readAt x.1.cof x.2) z :=
    cdSeq (hm.prodMk hz.snd) (cd_readAt k _ h.det)
  have hd := (cdComplete hm h (contDiffAt_const (c := 0)) hr).sub (cdComplete hm h ha hr)
  exact contDiffAt_const.prodMk (contDiffAt_const.prodMk hd)

lemma correction_zero (u : Raw) : correction (u, 0) = 0 := by
  dsimp only [correction]
  rw [(linear_readAt _).map_zero, sub_self]
  rfl

lemma correction_eq {u : Raw} (h : TimeFrame u.cof) :
    recode u - u = correction (u, hWedge (legs u.A) u.r) := by
  change ((recode u).I - u.I, (recode u).A - u.A, (recode u).r - u.r) =
    correction (u, hWedge (colegs u.cof) u.r)
  dsimp only [correction]
  rw [recode_I, recode_A, sub_self, sub_self, readAt_hWedge h.det,
    complete_antiAt h, recode_complete h]

lemma recode_eq {u : Raw} (h : TimeFrame u.cof) (hH : hWedge (legs u.A) u.r = 0) :
    recode u = u := by
  rw [← sub_eq_zero, correction_eq h, hH, correction_zero]

public theorem makeStateAPI : StateAPI where
  raw_spatial := spatial_raw
  spatialOf_stateOf := spatial_state
  stateOf_spatialOf := state_spatial
  stateOf_eq_encode {u} h hH :=
    calc stateOf u.spatial
      _ = encode (recode u) :=
        (encode_raw (by rwa [stateOf_spatial_cof]) (stateOf_ψ u.spatial)).symm
      _ = encode u := congrArg encode (recode_eq h hH)
  recode_eq_self := recode_eq
  cd_stateOf := cdState
  cd_spatialOf := cdSpatial
  recode_error := ⟨correction, fun u h =>
    ⟨fun k _ => cdCorrection k h, correction_zero u, correction_eq h⟩⟩

end State

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Sweep.Gauge.makeStateAPI

/-! ## Last gauge adaptation

We can arrange, smoothly and without topology hypotheses, that at any
scale zero with unit tractor norm the tractor has no time component and
no last slot. We do not globally rotate the remaining spatial normal;
it may wind.
-/

section Adapter
open _root_.Matrix

/-! ### The boost -/

def lor (v : V 3) := Real.sqrt (1 + v ⬝ᵥ v)
def shiftBy (v : V 3) (x : V 4) := x 0 + (v ⬝ᵥ sp x) / (1 + lor v)

lemma boost_mulVec (v : V 3) (x : V 4) :
    wallBoost v *ᵥ x =
      tx (lor v * x 0 + v ⬝ᵥ sp x) (sp x + shiftBy v x • v) := by
  let F : V 4 →ₗ[ℝ] V 4 := {
    toFun := fun y => tx (lor v * y 0 + v ⬝ᵥ sp y) (sp y + shiftBy v y • v)
    map_add' := by
      intro y z
      rw [← tx_add]
      simp only [shiftBy, sp_add, dotProduct_add, Pi.add_apply, mul_add, add_div]
      rw [add_add_add_comm (y 0), add_smul, add_add_add_comm (sp y),
        add_add_add_comm (lor v * y 0)]
    map_smul' := by
      intro c y
      simp only [shiftBy, sp_smul, dotProduct_smul, Pi.smul_apply, smul_eq_mul,
        RingHom.id_apply]
      rw [← tx_smul, smul_add, mul_div_assoc, ← mul_add c, mul_smul,
        mul_left_comm _ c, mul_add]
  }
  exact LinearMap.toMatrix'_mulVec F _

lemma lor_arg (v : V 3) : 0 < 1 + v ⬝ᵥ v :=
  add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)

lemma lor_pos (v : V 3) : 0 < lor v := Real.sqrt_pos.2 (lor_arg v)

lemma lor_sq (v : V 3) : lor v ^ 2 = 1 + v ⬝ᵥ v := Real.sq_sqrt (lor_arg v).le

lemma shiftBy_eq (v : V 3) (x : V 4) :
    v ⬝ᵥ sp x = (shiftBy v x - x 0) * (1 + lor v) := by
  rw [shiftBy, add_sub_cancel_left, div_mul_cancel₀ _ (add_pos one_pos (lor_pos v)).ne']

lemma pull_boost (v : V 3) : pull (eta 4) (wallBoost v) = eta 4 := by
  have hv : v ⬝ᵥ v = lor v ^ 2 - 1 := (eq_sub_iff_add_eq.mpr (by rw [lor_sq, add_comm]))
  apply bil_ext
  intro x y
  rw [bil_pull, boost_mulVec, boost_mulVec, bil_eta, bil_eta]
  simp only [tx_zero, sp_tx, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    smul_eq_mul]
  rw [dotProduct_comm (sp x) v, hv, shiftBy_eq v x, shiftBy_eq v y]
  ring

lemma boost_zero : wallBoost 0 = 1 := by
  apply ext_of_mulVec_single
  intro i
  rw [boost_mulVec, one_mulVec]
  simp [lor]

lemma future_boost (v : V 3) (b : V 4) : FutureGauge (parabolic 1 (wallBoost v) b) := by
  apply futureGauge_of_time (isGauge_parabolic _ one_ne_zero (pull_boost v)) timelike_axis
  rw [gaugeM, parabolic_factor, parabolic_quotientMap, one_smul]
  constructor
  · rw [boost_mulVec, tx_zero, Pi.single_eq_same, sp_single_zero, dotProduct_zero, add_zero,
      mul_one]
    exact lor_pos _
  · rw [mdot_eq_bil, ← bil_pull, pull_boost, ← mdot_eq_bil]
    exact timelike_axis.2

lemma cdBoost (k : ℕ∞ω) (x : V 3) : ContDiffAt ℝ k wallBoost x := by
  have hv : ContDiffAt ℝ k id x := contDiffAt_id
  have ht : ContDiffAt ℝ k lor x := (contDiffAt_const.add (hv.dotProduct hv)).sqrt (lor_arg x).ne'
  have hd (w : V 4) : ContDiffAt ℝ k (fun v =>
      tx (lor v * w 0 + v ⬝ᵥ sp w) (sp w + shiftBy v w • v)) x := by
    have hp : ContDiffAt ℝ k (fun v => v ⬝ᵥ sp w) x := hv.dotProduct contDiffAt_const
    have hs : ContDiffAt ℝ k (fun v => shiftBy v w) x :=
      contDiffAt_const.add (hp.div (contDiffAt_const.add ht) (add_pos one_pos (lor_pos x)).ne')
    exact ((ht.mul contDiffAt_const).add hp).tx (contDiffAt_const.add (hs.smul hv))
  exact contDiffAt_matrix.mpr fun i j => contDiffAt_pi.mp (hd _) i

/-! ### Smooth cutoff -/

public lemma cdMdot {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    {k : ℕ∞ω} {u v : E → V 4} (hu : ContDiffAt ℝ k u x) (hv : ContDiffAt ℝ k v x) :
    ContDiffAt ℝ k (fun y => mdot (u y) (v y)) x := by
  simp only [mdot_eq_bil]
  exact contDiffAt_const.bil hu hv

public lemma cdNormalCut (I : Tcr) : ContDiffAt ℝ ∞ normalCut I :=
  have hn : ContDiffAt ℝ ∞ Tcr.n I := contDiffAt_id.snd.fst
  have hd : ContDiffAt ℝ ∞ (fun u => 4 * mdot u.n u.n - 2) I :=
    (contDiffAt_const.mul (cdMdot hn hn)).sub contDiffAt_const
  cdSeq hd Real.smoothTransition.contDiff.contDiffAt

public lemma normalCut_zero {I : Tcr} (h : mdot I.n I.n ≤ 1/2) : normalCut I = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith only [h])

public lemma normalCut_one {I : Tcr} (h : 3/4 ≤ mdot I.n I.n) : normalCut I = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith only [h])

public lemma dot_of_Ω {I : Tcr} (h : I.Ω = 0) : I.dot I = mdot I.n I.n := by
  simp only [Tcr.dot, h, zero_mul, mul_zero, zero_add, add_zero]

def ν (I : Tcr) := mdot I.n I.n

def β (I : Tcr) := sp I.n ⬝ᵥ sp I.n

def χ (I : Tcr) := normalCut I * Real.smoothTransition (2 - 4 * I.Ω^2)

def velocity (I : Tcr) : V 3 :=
  (-(χ I * I.n 0) / Real.sqrt (ν I * β I)) • sp I.n

lemma adapter_eq (I : Tcr) :
    adapter I = parabolic 1 (wallBoost (velocity I)) ((χ I * I.s / ν I) • I.n) := rfl

lemma adapter_fixed_aux {I : Tcr} (ht : χ I * I.n 0 = 0) (hs : χ I * I.s = 0) :
    adapter I = 1 := by
  rw [adapter_eq, velocity, ht, hs, neg_zero, zero_div, zero_div, zero_smul, zero_smul,
    boost_zero]
  exact boostGauge_one

lemma adapter_off {I : Tcr} (h : χ I = 0) : adapter I = 1 :=
  adapter_fixed_aux (by rw [h, zero_mul]) (by rw [h, zero_mul])

lemma β_eq (I : Tcr) : β I = ν I + (I.n 0)^2 := by
  rw [β, ν, mdot_eq_bil, bil_eta]
  ring

lemma β_pos {I : Tcr} (h : 0 < ν I) : 0 < β I := by
  rw [β_eq]
  exact add_pos_of_pos_of_nonneg h (sq_nonneg _)

lemma cdAdapter : ContDiff ℝ ∞ adapter := by
  rw [contDiff_iff_contDiffAt]
  intro I
  have hn : ContDiffAt ℝ ∞ Tcr.n I := contDiffAt_id.snd.fst
  have hd : ContDiffAt ℝ ∞ ν I := cdMdot hn hn
  rcases le_or_gt (ν I) 0 with he | he
  · have he' : ν I < 1/2 := he.trans_lt (by norm_num)
    apply (contDiffAt_const (c := 1)).congr_of_eventuallyEq
    filter_upwards [hd.continuousAt.eventually (gt_mem_nhds he')] with J hJ
    exact adapter_off (by rw [χ, normalCut_zero (le_of_lt hJ), zero_mul])
  · have hb : ContDiffAt ℝ ∞ β I := hn.sp.dotProduct hn.sp
    have hp := mul_pos he (β_pos he)
    have ho : ContDiffAt ℝ ∞ (fun u => 2 - 4 * u.Ω^2) I :=
      contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_id.fst.pow _))
    have hc : ContDiffAt ℝ ∞ χ I :=
      (cdNormalCut I).mul (cdSeq ho Real.smoothTransition.contDiff.contDiffAt)
    have hv : ContDiffAt ℝ ∞ velocity I :=
      ((hc.mul (contDiffAt_pi.mp hn 0)).neg.div ((hd.mul hb).sqrt hp.ne')
        (Real.sqrt_pos.2 hp).ne').smul hn.sp
    exact cd_parabolic contDiffAt_const one_ne_zero (cdSeq hv (cdBoost ∞ _))
      (((hc.mul contDiffAt_id.snd.snd).div hd he.ne').smul hn)

/-! ### Action on the normal -/

lemma act_zero_scale {I : Tcr} (h : I.Ω = 0) (Q : Mat 4 4) (b : V 4) :
    gaugeI (parabolic 1 Q b) I = (0, Q *ᵥ I.n, I.s - bil (eta 4) b I.n) := by
  simp only [gaugeI, Tcr.ofVec, Tcr.vec, parabolic_mulVec, tx_zero, h, middle_tx, zero_smul,
    add_zero, inv_one, mul_zero, sub_zero, one_mul]
  rfl

lemma lor_velocity {I : Tcr} (h : 0 < ν I) (hc : χ I = 1) :
    lor (velocity I) = β I / Real.sqrt (ν I * β I) := by
  have hb := β_pos h
  have hp := mul_pos h hb
  apply (sq_eq_sq₀ (lor_pos _).le (div_pos hb (Real.sqrt_pos.2 hp)).le).mp
  rw [lor_sq, velocity, hc, one_mul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, ← mul_assoc, ← sq, div_pow, div_pow, neg_sq, Real.sq_sqrt hp.le]
  change 1 + _ * β I = _
  rw [div_mul_eq_mul_div, one_add_div hp.ne', ← add_mul, ← β_eq, ← sq]

lemma adapter_wall_aux {I : Tcr} (h : I.Ω = 0) (hn : 3/4 ≤ I.dot I) :
    (gaugeI (adapter I) I).s = 0 ∧ (gaugeI (adapter I) I).n 0 = 0 := by
  rw [dot_of_Ω h] at hn
  have hc : χ I = 1 := by
    rw [χ, normalCut_one hn, h, one_mul]
    exact Real.smoothTransition.one_of_one_le (by norm_num)
  have hp : 0 < ν I := lt_of_lt_of_le (by norm_num) hn
  rw [adapter_eq, act_zero_scale h]
  dsimp only [Tcr.s, Tcr.n]
  constructor
  · rw [hc, one_mul, bil_smul_left, ← mdot_eq_bil]
    change I.s - (I.s / ν I) * ν I = 0
    rw [div_mul_cancel₀ _ hp.ne', sub_self]
  · change (wallBoost (velocity I) *ᵥ I.n) 0 = 0
    rw [boost_mulVec, tx_zero, lor_velocity hp hc, velocity, hc, one_mul,
      smul_dotProduct, smul_eq_mul, β]
    ring

lemma future_aux (I : Tcr) : FutureGauge (adapter I) := future_boost ..

public theorem makeAdapterAPI : AdapterAPI where
  cd_adapter := cdAdapter
  future_adapter := future_aux
  adapter_fixed h :=
    adapter_fixed_aux (by rw [h.time, mul_zero]) (by rw [h.s, mul_zero])
  adapter_one h := adapter_off (by
    rw [χ, h, Real.smoothTransition.zero_of_nonpos (by norm_num), mul_zero])
  adapter_wall := adapter_wall_aux
  adapted_adapter {I} h hn := by
    have hg := (future_aux I).gauge
    have ho : (gaugeI (adapter I) I).Ω = 0 := by rw [gaugeI_Ω _ hg, h, mul_zero]
    obtain ⟨hs, ht⟩ := adapter_wall_aux h (by rw [hn]; norm_num)
    refine ⟨ho, hs, ht, ?_⟩
    have hd := (gaugeI_dot I hg I).trans hn
    rw [dot_of_Ω ho, mdot, ht, mul_zero, neg_zero, zero_add] at hd
    exact hd

end Adapter

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Sweep.Gauge.makeAdapterAPI

/-! ## The manufacturing map on jets

First recover Schouten and Hessian from second jets; then use Cartan's
build-slot formulas. No holonomy/symmetry of jets needed for the key
coframe result. -/

namespace Factory
open Coord

def ric (j : JetOne (T3 4)) : Mat 4 4 :=
  Matrix.of fun b l => ∑ i,
    (j.2 i i l b - j.2 l i i b +
      ∑ a, (j.1 i i a * j.1 a l b - j.1 i l a * j.1 a i b))

def sch (b : JetTwo (Mat 4 4)) : Mat 4 4 :=
  let r := ric (jetMap christAlg b)
  (1 / 2 : ℝ) • (r - (metricTrace b.1.1 r / 6) • b.1.1)

lemma sch_jet {g : V 4 → Mat 4 4} {x} (hg : ContDiffAt ℝ 2 g x) (hd : (g x).det ≠ 0) :
    sch (jetTwo g x) = Coord.schouten g x := by
  have hc : ContDiffAt ℝ 1 christAlg (jetOne g x) := contDiffAt_christAlg hd
  have hj : ContDiffAt ℝ 1 (jetOne g) x := cd_jetOne hg
  unfold sch jetTwo
  rw [jetMap_apply (hc.differentiableAt one_ne_zero) (hj.differentiableAt one_ne_zero)]
  rfl

def hess (Γ : T3 4) (u : JetTwo ℝ) : Mat 4 4 :=
  Matrix.of fun i j => (u.2 i).2 j - ∑ a, Γ a i j * u.1.2 a

lemma hess_jet (g : V 4 → Mat 4 4) {u : V 4 → ℝ} {x} (hu : ContDiffAt ℝ 2 u x) :
    hess (christAlg (jetOne g x)) (jetTwo u x) = Coord.hessian g u x := by
  have hd := (cd_jetOne (k := 1) hu).differentiableAt one_ne_zero
  ext i j
  have he : pd i (pd j u) x = (pd i (jetOne u) x).2 j := by
    rw [← pd_snd hd]
    exact pd_apply hd.snd j
  rw [Coord.hessian, Matrix.of_apply, he]
  rfl

def pSlot (b : Manufacturing) : Mat 4 4 :=
  adjustP b.1.1.1 (sch b.1) b.2.1.1.1 b.2.2.1

def aSlot (b : Manufacturing) : Fiber :=
  let m := jetMap sliceCoframe b.1.1
  buildSlot b.1.1.1 m.1 (pSlot b) (christAlg b.1.1) m.2

def iSlot (b : Manufacturing) : V 6 :=
  buildISlot b.1.1.1 (sliceCoframe b.1.1.1) (pSlot b) b.2.1.1.1
    ((b.1.1.1)⁻¹ *ᵥ b.2.1.1.2) (hess (christAlg b.1.1) b.2.1)

def packed (b : Manufacturing) : Raw :=
  pack (aSlot b) (iSlot b) b.2.2.2

section
variable {c : Cap} (s : V 4 → Mat 4 4) {x : V 4}
  (hg : ContDiffAt ℝ 2 c.g x) (ho : ContDiffAt ℝ 2 c.Ω x) (hs : Sliced (c.g x))

lemma fst_jetTwo {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : V 4 → E) : (jetTwo f x).1 = jetOne f x := rfl

include hg ho hs

lemma packed_jet :
    make c (sliceCoframe ∘ c.g) s x = packed (jetTwo c.g x, jetTwo c.Ω x, s x, c.d x) := by
  have hm : ContDiffAt ℝ 1 sliceCoframe (c.g x) := hs.contDiffAt_sliceCoframe
  dsimp only [packed, aSlot, iSlot, pSlot]
  simp only [fst_jetTwo, hess_jet _ ho, sch_jet hg hs.det_ne,
    jetMap_apply (hm.differentiableAt one_ne_zero) (hg.differentiableAt (by decide))]
  rfl

end

lemma cofSlot {b : Manufacturing} (h : Sliced b.1.1.1) :
    coframe (aSlot b) = sliceCoframe b.1.1.1 := by
  have hd : (jetMap sliceCoframe b.1.1).1.det ≠ 0 := h.det_sliceCoframe_pos.ne'
  simp only [aSlot, coframe, buildSlot_e _ _ _ _ _ hd]
  ext i j
  simp [frameMid, jetMap]

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}

lemma coord3 {f : E → T3 4} (h : ContDiffAt ℝ ∞ f x) (i j k : Fin 4) :
    ContDiffAt ℝ ∞ (fun y => f y i j k) x :=
  contDiffAt_pi.mp (contDiffAt_pi.mp (contDiffAt_pi.mp h i) j) k

lemma cdHess {f : E → T3 4} {u : E → JetTwo ℝ}
    (hf : ContDiffAt ℝ ∞ f x) (hu : ContDiffAt ℝ ∞ u x) :
    ContDiffAt ℝ ∞ (fun y => hess (f y) (u y)) x :=
  contDiffAt_matrix.mpr fun i j =>
    (contDiffAt_pi.mp (contDiffAt_pi.mp hu.snd i).snd j).sub (.sum fun a _ =>
      (coord3 hf a i j).mul (contDiffAt_pi.mp hu.fst.snd a))

lemma cdRic {f : E → JetOne (T3 4)} (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (fun y => ric (f y)) x := by
  have c := coord3 hf.fst
  have d (i) := coord3 (contDiffAt_pi.mp hf.snd i)
  refine contDiffAt_matrix.mpr fun b l => ?_
  dsimp only [ric, Matrix.of_apply]
  exact .sum fun i _ =>
    ((d i i l b).sub (d l i i b)).add (.sum fun a _ =>
      ((c i i a).mul (c a l b)).sub ((c i l a).mul (c a i b)))

end

lemma cdSch {b : JetTwo (Mat 4 4)} (h : b.1.1.det ≠ 0) : ContDiffAt ℝ ∞ sch b := by
  have hg : ContDiffAt ℝ ∞ (fun z => z.1.1) b := contDiffAt_id.fst.fst
  have hc : ContDiffAt ℝ ∞ (jetMap christAlg) b := cd_jetMap (contDiffAt_christAlg h)
  have hr := cdRic hc
  exact (hr.sub (((cd_metricTrace hg h hr).div_const _).smul hg)).const_smul _

lemma cdPacked {b : Manufacturing} (h : Sliced b.1.1.1) : ContDiffAt ℝ ∞ packed b := by
  have hz : ContDiffAt ℝ ∞ (fun z => z) b := contDiffAt_id
  have hg := hz.fst.fst.fst
  have hd := h.det_ne
  have hu := hz.snd.fst
  have ho := hu.fst.fst
  have hp : ContDiffAt ℝ ∞ pSlot b :=
    cd_adjustP hg hd (cdSeq hz.fst (cdSch hd)) ho hz.snd.snd.fst
  have hc := cdSeq hz.fst.fst (contDiffAt_christAlg hd)
  have hmj := cdSeq hz.fst.fst (cd_jetMap h.contDiffAt_sliceCoframe)
  have hm : ContDiffAt ℝ ∞ (fun z => sliceCoframe z.1.1.1) b := hmj.fst
  have hn := h.det_sliceCoframe_pos.ne'
  have ha : ContDiffAt ℝ ∞ aSlot b := cd_buildSlot hg hd hm hn hp hc hmj.snd
  have hi : ContDiffAt ℝ ∞ iSlot b := cd_buildISlot hg hd hm hp ho
    ((hg.matrix_inv hd).matrix_mulVec hu.fst.snd) (cdHess hc hu)
  exact cd_pack ha (by rw [cofSlot h]; exact hn) hi hz.snd.snd.snd

end Factory

/-! ## Constant flat slots -/

section Flat
open Coord _root_.Matrix

local notation "e₀" => (fun _ : V 4 => eta 4)
local notation "id₀" => (fun _ : V 4 => (1 : Mat 4 4))

def linΩ (b : ℝ) (w p : V 4) := b + bil (eta 4) p w

lemma sch_zero (p : V 4) : Coord.schouten e₀ p = 0 := by
  simp [Coord.schouten, scalar_const, ricci_const]

lemma pd_lin (b : ℝ) (w : V 4) (i : Fin 4) :
    pd i (linΩ b w) = fun _ => (eta 4 *ᵥ w) i := by
  funext p
  unfold linΩ bil
  rw [pd_const_add]
  change pd i (fun q => id q ⬝ᵥ eta 4 *ᵥ w) p = _
  rw [pd_dotProduct differentiableAt_id (differentiableAt_const _), pd_id,
    pd_const, dotProduct_zero, add_zero, single_dotProduct, one_mul]

lemma grad_lin (b : ℝ) (w p : V 4) : gradUp e₀ (linΩ b w) p = w := by
  simp only [Coord.gradUp, pd_lin]
  rw [inv_eta, mulVec_mulVec, eta_mul_eta, one_mulVec]

lemma hess_lin (b : ℝ) (w p : V 4) : Coord.hessian e₀ (linΩ b w) p = 0 := by
  ext i j
  simp [Coord.hessian, pd_lin, christ_const, pd_const]

lemma rmid (i : Fin 4) : frameMid 1 i = ofMiddle (Pi.single i 1) := by
  rw [frameMid, ← mulVec_single_one, one_mulVec]

lemma rmid_single (i : Fin 4) : frameMid 1 i = Pi.single i.succ.succ 1 := by
  rw [rmid]
  funext j
  cases j using Fin.cases with
  | zero => simp [ofMiddle]
  | succ j =>
    cases j using Fin.cases with
    | zero => fin_cases i <;> rfl
    | succ _ => simp [ofMiddle, Pi.single_apply]

lemma assemble_std (u : ℝ) (w : V 4) :
    u • Y₀ + evalOne (frameMid 1) w = tx u (tx 0 w) := by
  have hv : evalOne (frameMid 1) w = ofMiddle w := by
    funext i
    simp only [evalOne, rmid, ofMiddle, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    cases i using Fin.cases with
    | zero => simp
    | succ i =>
      simp only [tx_succ]
      cases i using Fin.cases with
      | zero => simp
      | succ _ => simp [Pi.single_apply]
  rw [hv]
  funext i
  cases i using Fin.cases <;> simp [Y₀, ofMiddle]

lemma canonI_flat (b : ℝ) (w p : V 4) :
    canonI e₀ id₀ (linΩ b w) p = tx (linΩ b w p) (tx 0 w) := by
  simp [canonI, buildI, buildISlot, sch_zero, grad_lin, hess_lin, metricTrace, assemble_std]

lemma canon_flat (p : V 4) (i : Fin 4) :
    canon e₀ id₀ p i =
      byBasis X (frameMid 1) Y₀ (frameMid 1 i) (fun j => (-(eta 4 i j)) • Y₀) 0 := by
  have hf (j) : frameMid 0 j = 0 := by
    change tx 0 (tx 0 (0 : V 4)) = _
    simp
  have hz : (0 : Mat 4 4) i = 0 := rfl
  simp [canon, build, sch_zero, christ_const, pd_const, buildSlot, hf, hz, evalOne]

lemma lor_zero : LorAlg.ofMat 0 = 0 := map_zero LorAlg.ofMatCL

lemma canon_alg (p : V 4) (i : Fin 4) :
    TAlg.ofMat (canon e₀ id₀ p i) = (0, Pi.single i 1, 0, 0) := by
  let A := canon e₀ id₀ p i
  have hb := basis_frameMid (m := 1) (by simp)
  have hz : A.col 0 = 0 := by
    rw [← mulVec_single_one]
    unfold A
    change canon e₀ id₀ p i *ᵥ Y₀ = _
    rw [canon_flat, hb.byBasis_y]
  have he : middle (A.col 1) = Pi.single i 1 := by
    rw [← mulVec_single_one]
    change middle (canon e₀ id₀ p i *ᵥ X) = _
    rw [canon_flat, hb.byBasis_ξ, rmid, middle_ofMiddle]
  have hd (j : Fin 4) : middle (A.col j.succ.succ) = 0 := by
    unfold A
    rw [← mulVec_single_one, ← rmid_single, canon_flat, hb.byBasis_frame,
      middle_smul, middle_Y₀, smul_zero]
  have hγ : (Matrix.of fun j k : Fin 4 => A j.succ.succ k.succ.succ) = 0 :=
    funext fun j => funext fun k => congrFun (hd k) j
  have h₀ : A 0 0 = 0 := congrFun hz 0
  change TAlg.ofMat A = _
  rw [TAlg.ofMat, h₀, he, hz, hγ, lor_zero]
  rfl

lemma raise_zero (m : Mat 4 4) : raiseD m 0 = 0 := by
  have h (i j) : pairMat 0 i j = 0 := rfl
  simp only [raiseD, h, zero_pull, mul_zero, lor_zero]
  exact Prod.ext rfl (funext fun i => by fin_cases i <;> rfl)

open Factory

public theorem makeManufacturingAPI : ManufacturingAPI where
  make_slots := by
    refine ⟨packed, fun b h => ⟨cdPacked h, ?_⟩, fun c s x => packed_jet s⟩
    rw [packed, pack_cof, cofSlot h]
  flatMakeVac b w p := by
    change makeVac ⟨e₀, linΩ b w, 0⟩ p = _
    rw [makeVac, make_zero]
    change pack (canon e₀ _ p) (canonI e₀ (fun _ => sliceCoframe (eta 4)) (linΩ b w) p) 0 = _
    simp only [sliceCoframe_eta (m := 3), canonI_flat]
    refine Prod.ext ?_ (Prod.ext (funext fun i => canon_alg p i) ?_)
    · exact Tcr.ofVec_vec (linΩ b w p, w, 0)
    · exact raise_zero _

end Flat

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Sweep.Gauge.makeManufacturingAPI

/-! ## Peeling

Read off r by two probes: projection against normal, via `peel`;
and the curvature itself divided by Ω. Where the latter division degenerates,
the former probe takes over smoothly. -/

section Probe

def den (I : Tcr) := I.Ω ^ 2 + normalCut I + (I.dot I - 1)^2

lemma den_pos (I : Tcr) : 0 < den I := by
  have h₀ : 0 ≤ normalCut I := Real.smoothTransition.nonneg _
  unfold den
  by_cases ho : I.Ω = 0
  · by_cases he : I.dot I - 1 = 0
    · have he' := sub_eq_zero.mp he
      rw [dot_of_Ω ho] at he'
      rw [normalCut_one (by rw [he']; norm_num)]
      positivity
    · exact add_pos_of_nonneg_of_pos (add_nonneg (sq_nonneg _) h₀) (sq_pos_of_ne_zero he)
  · exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ho) h₀)
      (sq_nonneg _)

public lemma probe_eq {b : Raw} {dA : Two TAlg} {s : Mat 4 4} {r : Two LorAlg}
    (h : b.cof.det ≠ 0)
    (hf : curv b.A dA = map₂ (insertJ b.I) r)
    (hw : hWedge (colegs b.cof) r = hTarget b.I.Ω (current b.cof s))
    (hn : b.I.dot b.I = 1 ∨ r = 0) :
    probe b dA s = r := by
  have hγ : map₂ TAlg.γ (curv b.A dA) = b.I.Ω • r := by rw [hf]; rfl
  have hp : curvN b.A dA = map₂ (fun a => a.act b.I.n) r := by
    rw [curvN, hf]
    exact Prod.ext (funext fun _ => neg_neg _) (funext fun _ => neg_neg _)
  have he : normalCut b.I • peel b.cof b.I.n (curvN b.A dA)
      (hTarget b.I.Ω (current b.cof s)) = normalCut b.I • r := by
    by_cases hν : mdot b.I.n b.I.n = 0
    · rw [normalCut_zero (by rw [hν]; norm_num), zero_smul, zero_smul]
    · rw [← hw, hp, peel_hWedge h hν]
  dsimp only [probe]
  rw [he, hγ, ← mul_smul, ← sq, ← add_smul]
  rcases hn with hn | rfl
  · change (den b.I)⁻¹ • _ = _
    have hd : b.I.Ω ^ 2 + normalCut b.I = den b.I := by simp [den, hn]
    rw [hd, inv_smul_smul₀ (den_pos _).ne']
  · rw [smul_zero, smul_zero]

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] {x : S} {k : ℕ∞ω}

public lemma cdDotT {I J : S → Tcr} (hi : ContDiffAt ℝ k I x) (hj : ContDiffAt ℝ k J x) :
    ContDiffAt ℝ k (fun y => (I y).dot (J y)) x :=
  ((hi.fst.mul hj.snd.snd).add (cdMdot hi.snd.fst hj.snd.fst)).add (hi.snd.snd.mul hj.fst)

lemma cdDen {I : S → Tcr} (hi : ContDiffAt ℝ ∞ I x) : ContDiffAt ℝ ∞ (den ∘ I) x :=
  ((hi.fst.pow 2).add (cdSeq hi (cdNormalCut _))).add
    (((cdDotT hi hi).sub contDiffAt_const).pow 2)

public lemma cdBr {a b : S → TAlg} (ha : ContDiffAt ℝ k a x) (hb : ContDiffAt ℝ k b x) :
    ContDiffAt ℝ k (fun y => (a y).br (b y)) x := by
  have eq (a b : TAlg) : a.br b = TAlg.ofMat (a.mat * b.mat - b.mat * a.mat) := by
    rw [← TAlg.mat_br, TAlg.ofMat_mat]
  simp only [eq]
  have h₁ := TAlg.cd_mat ha
  have h₂ := TAlg.cd_mat hb
  exact TAlg.cd_ofMat ((h₁.matrix_mul h₂).sub (h₂.matrix_mul h₁))

public lemma cdCurv {A : S → Frm TAlg} {d : S → Two TAlg}
    (ha : ContDiffAt ℝ k A x) (hd : ContDiffAt ℝ k d x) :
    ContDiffAt ℝ k (fun y => curv (A y) (d y)) x :=
  hd.add (slotCd_two fun i j => cdBr (contDiffAt_pi.mp ha i) (contDiffAt_pi.mp ha j))

public lemma cdMap₂ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : E → F} {u : S → Two E}
    (hu : ContDiffAt ℝ k u x) (hφ : ∀ a, ContDiffAt ℝ k φ a) :
    ContDiffAt ℝ k (fun y => map₂ φ (u y)) x :=
  (contDiffAt_pi.mpr fun i => cdSeq (contDiffAt_pi.mp hu.fst i) (hφ _)).prodMk
    (contDiffAt_pi.mpr fun i => cdSeq (contDiffAt_pi.mp hu.snd i) (hφ _))

public lemma cdTarget {o : S → ℝ} {u : S → Current}
    (ho : ContDiffAt ℝ k o x) (hu : ContDiffAt ℝ k u x) :
    ContDiffAt ℝ k (fun y => hTarget (o y) (u y)) x :=
  contDiffAt_pi.mpr fun i => contDiffAt_const.prodMk (ho.smul (contDiffAt_pi.mp hu i))

variable [BridgeAPI]

lemma cdPeelCut {I : S → Tcr} {m : S → Mat 4 4} {v : S → Two (V 4)} {h : S → Tri HP}
    (hi : ContDiffAt ℝ ∞ I x) (hm : ContDiffAt ℝ ∞ m x) (hd : (m x).det ≠ 0)
    (hv : ContDiffAt ℝ ∞ v x) (hh : ContDiffAt ℝ ∞ h x) :
    ContDiffAt ℝ ∞ (fun y => normalCut (I y) • peel (m y) (I y).n (v y) (h y)) x := by
  have hn : ContDiffAt ℝ ∞ (fun y => (I y).n) x := hi.snd.fst
  by_cases he : mdot (I x).n (I x).n = 0
  · have he' : mdot (I x).n (I x).n < 1/2 := by rw [he]; norm_num
    apply (contDiffAt_const (c := 0)).congr_of_eventuallyEq
    filter_upwards [(cdMdot hn hn).continuousAt.eventually (gt_mem_nhds he')] with y hy
    rw [normalCut_zero (le_of_lt hy), zero_smul]
  · exact (cdSeq hi (cdNormalCut _)).smul (cd_peel hm hd hn he hv hh)

lemma cdProbe {b : S → Raw} {d : S → Two TAlg} {s : S → Mat 4 4}
    (hb : ContDiffAt ℝ ∞ b x) (hm : (b x).cof.det ≠ 0) (hd : ContDiffAt ℝ ∞ d x)
    (hs : ContDiffAt ℝ ∞ s x) :
    ContDiffAt ℝ ∞ (fun y => probe (b y) (d y) (s y)) x := by
  have hi := cd_rawI hb
  have ho := cd_rawIΩ hb
  have hf := cdCurv (cd_rawAvec hb) hd
  have hg := cdMap₂ (φ := TAlg.γ) hf (fun _ => contDiffAt_id.snd.snd.snd)
  have hp : ContDiffAt ℝ ∞ (fun y => curvN (b y).A (d y)) x :=
    cdMap₂ (φ := fun a : TAlg => -a.p) hf (fun _ => contDiffAt_id.snd.snd.fst.neg)
  have hc := cd_rawcof hb
  have hq := cdPeelCut hi hc hm hp (cdTarget ho (cd_current hc hm hs))
  exact ((cdDen hi).inv (den_pos _).ne').smul ((ho.smul hg).add hq)

end Probe

/-! ## Lift and its final gauge

Through two derivatives we have the whole bare field except r, and all
the gauge changes. To finish the lift we need one more derivative (for
the peeling and the connection gauge action). -/

section Geometry
variable (N : Bool) {g : V 4 → Mat 4 4} {Ω : V 4 → ℝ} {s : V 4 → Mat 4 4} {p : V 4}

public lemma cof_bare (Ω s) (h : Sliced (g p)) :
    (bare g Ω s p).cof = sliceCoframe (g p) :=
  make_cof (c := ⟨g, Ω, 0⟩) (m := fun z => sliceCoframe (g z)) (x := p)
    h.det_sliceCoframe_pos.ne' s

public lemma scale_bare (g Ω s p) :
    (bare g Ω s p).I.Ω = Ω p := make_Ω ..

public lemma cd_bare [BridgeAPI] {k : ℕ∞ω} (h : LiftAt (k+2) g Ω s p) :
    ContDiffAt ℝ k (bare g Ω s) p :=
  cd_make (Framed.slice h.cd_g h.sliced) h.cd_Ω contDiffAt_const (h.cd_s.of_le le_self_add)

variable [AdapterAPI] [InitialAPI]

public lemma futureTurn (b : Raw) : FutureGauge (turn N b) := by
  cases N
  · exact future_adapter _
  · exact (future_adapter _).mul (future_fixGauge _)

public lemma factorTurn (b : Raw) : factor (turn N b) = 1 := by
  cases N
  · exact factor_adapter _
  · simp only [turn, ↓reduceIte]
    rw [(future_adapter _).gauge.factor_mul (future_fixGauge _).gauge, factor_adapter,
      factor_fixGauge, one_mul]

public lemma cdTurn {b : Raw} (h : TimeFrame b.cof) : ContDiffAt ℝ ∞ (turn N) b := by
  have hi := cd_rawI (show ContDiffAt ℝ ∞ (fun x => x) b from contDiffAt_id)
  cases N
  · exact cdSeq hi cd_adapter.contDiffAt
  · have hs : ContDiffAt ℝ ∞ Raw.spatial b := rawSpCL.contDiff.contDiffAt
    have hq := cdSeq hs (cd_fixGauge h.spacelike)
    exact (cdSeq (cd_gaugeI hq hi) cd_adapter.contDiffAt).matrix_mul hq

variable [BridgeAPI]

public lemma cdLast {k : ℕ∞ω} (hk : k ≤ ∞) (h : LiftAt (k+2) g Ω s p) :
    ContDiffAt ℝ k (turn N ∘ bare g Ω s) p := by
  have hs := h.sliced.self_of_nhds
  have ht : TimeFrame (bare g Ω s p).cof := by
    rw [cof_bare Ω s hs]
    exact timeFrame_sliceCoframe hs
  exact cdSeq (cd_bare h) ((cdTurn N ht).of_le hk)

public lemma cof_lift (h : LiftAt 3 g Ω s p) :
    (lift N g Ω s p).cof =
      gaugeM (turn N (bare g Ω s p)) * sliceCoframe (g p) := by
  rw [← cof_bare Ω s h.sliced.self_of_nhds]
  exact gaugeRaw_cof _ ((cdLast N (k := 1) (by decide) h).differentiableAt one_ne_zero)
    (.of_forall fun _ => (futureTurn N _).gauge)

lemma lifted_aux (h : LiftAt 3 g Ω s p) : Lifted g Ω (lift N g Ω s) p := by
  have hs := h.sliced.self_of_nhds
  have ht : TimeFrame (lift N g Ω s p).cof := by
    rw [cof_lift N h]
    exact (timeFrame_sliceCoframe hs).gauge (futureTurn N _)
  have hg : pull (eta 4) (lift N g Ω s p).cof = g p := by
    rw [cof_lift N h, pull_mul, gaugeM_pull (futureTurn N _).gauge,
      factorTurn, one_pow, one_smul, hs.sliceCoframe_pull]
  refine ⟨hg, ?_, ht, fun hneg => ?_⟩
  · change (gaugeI (turn N (bare g Ω s p)) (bare g Ω s p).I).Ω = _
    rw [gaugeI_Ω _ (futureTurn N _).gauge, factorTurn, one_mul, scale_bare]
  · have he : (tx 1 0 : V 4) = Pi.single 0 1 := by
      funext i; fin_cases i <;> rfl
    rwa [ht.thread_iff, hg, he, bil_single]

lemma cof_lift_one_aux (h : LiftAt 3 g Ω s p) (h₁ : Ω p = 1) :
    (lift false g Ω s p).cof = sliceCoframe (g p) := by
  have he : turn false (bare g Ω s p) = 1 :=
    adapter_one ((scale_bare g Ω s p).trans h₁)
  rw [cof_lift false h, he, gaugeM_one, one_mul]

end Geometry

/-! ### Third jet factorization -/

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {φ : E → F} {f : V 4 → E} {x : V 4}

public lemma cdJetMapTwo (hφ : ContDiff ℝ ∞ φ) (w : JetTwo E) :
    ContDiffAt ℝ ∞ (jetMap (jetMap φ)) w :=
  cd_jetMap (cd_jetMap hφ.contDiffAt)

public lemma jetMapTwo_apply (hφ : ContDiff ℝ ∞ φ) (hf : ContDiffAt ℝ 2 f x) :
    jetMap (jetMap φ) (jetTwo f x) = jetTwo (φ ∘ f) x := by
  have hd : ContDiffAt ℝ ∞ (jetMap φ) (jetOne f x) := cd_jetMap hφ.contDiffAt
  unfold jetTwo
  rw [jetMap_apply (hd.differentiableAt (by decide))
    ((cd_jetOne (k := 1) hf).differentiableAt one_ne_zero)]
  apply jetOne_congr
  filter_upwards [hf.eventually (by decide)] with y hy
  exact jetMap_apply (hφ.contDiffAt.differentiableAt (by decide)) (hy.differentiableAt (by decide))

end

namespace Factory
variable {g : V 4 → Mat 4 4} {Ω : V 4 → ℝ} {s : V 4 → Mat 4 4} {p : V 4}

def inputs (w : JetTwo Triple) : Manufacturing :=
  (jetMap (jetMap Prod.fst) w, jetMap (jetMap (fun x => x.2.1)) w, w.1.1.2.2, 0)

def bareSlot (w : JetTwo Triple) := packed (inputs w)

lemma cdBareSlot {w : JetTwo Triple} (hs : Sliced w.1.1.1) :
    ContDiffAt ℝ ∞ bareSlot w := by
  have hi : ContDiffAt ℝ ∞ inputs w :=
    (cdJetMapTwo contDiff_fst w).prodMk ((cdJetMapTwo contDiff_snd.fst w).prodMk
      (contDiffAt_id.fst.fst.snd.snd.prodMk contDiffAt_const))
  exact cdSeq hi (cdPacked hs)

lemma frameBareSlot {w : JetTwo Triple} (hs : Sliced w.1.1.1) :
    TimeFrame (bareSlot w).cof := by
  have hx : Sliced (inputs w).1.1.1 := hs
  rw [bareSlot, packed, pack_cof, cofSlot hx]
  exact timeFrame_sliceCoframe hx

lemma tripleCd {k : ℕ∞ω} (h : LiftAt k g Ω s p) : ContDiffAt ℝ k (triple g Ω s) p :=
  h.cd_g.prodMk (h.cd_Ω.prodMk h.cd_s)

lemma bareSlot_actual (h : LiftAt 2 g Ω s p) :
    bareSlot (jetTwo (triple g Ω s) p) = bare g Ω s p := by
  rw [bareSlot, inputs, jetMapTwo_apply contDiff_fst (tripleCd h),
    jetMapTwo_apply contDiff_snd.fst (tripleCd h)]
  exact (packed_jet (c := ⟨g, Ω, 0⟩) s h.cd_g h.cd_Ω h.sliced.self_of_nhds).symm

lemma prolong_actual (h : LiftAt 3 g Ω s p) :
    jetMap bareSlot (jetThree (triple g Ω s) p) = jetOne (bare g Ω s) p := by
  have hf := cd_jetTwo (k := 1) (tripleCd h)
  have hs : Sliced (jetTwo (triple g Ω s) p).1.1.1 := h.sliced.self_of_nhds
  rw [jetThree, jetMap_apply ((cdBareSlot hs).differentiableAt (by decide))
    (hf.differentiableAt one_ne_zero)]
  apply jetOne_congr
  filter_upwards [h.eventually (by decide)] with z hz
  exact bareSlot_actual (hz.of_le (by decide))

variable (N : Bool)

def peeled (b : JetOne Raw) (s : Mat 4 4) : Raw :=
  (b.1.I, b.1.A, probe b.1 (d₁ (jetMap Raw.A b).2) s)

def finish (x : JetOne Raw × Mat 4 4) : Raw :=
  let j := jetMap (turn N) x.1
  gaugeRawAt j.1 j.2 (peeled x.1 x.2)

def liftSlot (w : JetThree Triple) : Raw :=
  finish N (jetMap bareSlot w, w.1.1.1.2.2)

lemma cdA (b : Raw) : ContDiffAt ℝ ∞ Raw.A b := cd_rawAvec contDiffAt_id

lemma cdd₁ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → Frm (Frm F)} {x : E}
    {k : ℕ∞ω} (hf : ContDiffAt ℝ k f x) : ContDiffAt ℝ k (fun y => d₁ (f y)) x :=
  have a (i j) := contDiffAt_pi.mp (contDiffAt_pi.mp hf i) j
  slotCd_two fun i j => (a i j).sub (a j i)

variable [AdapterAPI] [InitialAPI] [BridgeAPI]

lemma cdFinish {x : JetOne Raw × Mat 4 4} (h : TimeFrame x.1.1.cof) :
    ContDiffAt ℝ ∞ (finish N) x := by
  have hx : ContDiffAt ℝ ∞ (fun y => y) x := contDiffAt_id
  have hb := hx.fst.fst
  have hd := cdd₁ (cdSeq hx.fst (cd_jetMap (cdA _))).snd
  have hp : ContDiffAt ℝ ∞ (fun y => peeled y.1 y.2) x :=
    (cd_rawI hb).prodMk ((cd_rawAvec hb).prodMk (cdProbe hb h.det hd hx.snd))
  have hj := cdSeq hx.fst (cd_jetMap (cdTurn N h))
  exact cd_gaugeRawAt hj.fst (futureTurn N _).gauge hj.snd hp

lemma cdLiftSlot {w : JetThree Triple} (hs : Sliced w.1.1.1.1) :
    ContDiffAt ℝ ∞ (liftSlot N) w := by
  have hb : ContDiffAt ℝ ∞ (jetMap bareSlot) w := cd_jetMap (cdBareSlot hs)
  have hw : ContDiffAt ℝ ∞ (fun y => y) w := contDiffAt_id
  exact cdSeq (hb.prodMk hw.fst.fst.fst.snd.snd) (cdFinish N (frameBareSlot hs))

lemma liftSlot_actual (h : LiftAt 3 g Ω s p) :
    liftSlot N (jetThree (triple g Ω s) p) = lift N g Ω s p := by
  have hb := (cd_bare (k := 1) h).differentiableAt one_ne_zero
  have hs := h.sliced.self_of_nhds
  have ht : TimeFrame (bare g Ω s p).cof := by
    rw [cof_bare Ω s hs]
    exact timeFrame_sliceCoframe hs
  have hg := (cdTurn N ht).differentiableAt (by decide)
  rw [liftSlot, prolong_actual h]
  change finish N (jetOne (bare g Ω s) p, s p) = _
  dsimp only [finish, peeled]
  rw [jetMap_apply hg hb, jetMap_apply ((cdA _).differentiableAt (by decide)) hb]
  rfl

end Factory

/-! ### Half-space model -/

section Model
open scoped VRing

def flatScale (c : ℝ) (v : V 3) (q : V 4) := c + v ⬝ᵥ sp q

def levelA : Frm TAlg := fun i => (0, Pi.single i 1, 0, 0)

local notation "e₀" => (fun _ : V 4 => eta 4)

lemma lockedF (I : Tcr) :
    curv levelA (d₁ 0) = map₂ (insertJ I) 0 := by vring

lemma lockedH (e : Frm (V 4)) (a : ℝ) : hWedge e 0 = hTarget a 0 := by vring

variable [ManufacturingAPI] (c : ℝ) (v : V 3) (p : V 4)

lemma bare_level :
    bare e₀ (flatScale c v) 0 p = ((flatScale c v p, tx 0 v, 0), levelA, 0) := by
  have he : flatScale c v = fun q => c + bil (eta 4) q (tx 0 v) := by
    funext q
    rw [flatScale, bil_eta, tx_zero, sp_tx, mul_zero, neg_zero, zero_add, dotProduct_comm]
  rw [he]
  exact flatMakeVac _ _ _

lemma bareLift_level :
    bareLift e₀ (flatScale c v) 0 p = ((flatScale c v p, tx 0 v, 0), levelA, 0) := by
  let u := bare e₀ (flatScale c v) 0
  have ha : (fun q => (u q).A) = fun _ => levelA :=
    funext fun q => congrArg Raw.A (bare_level c v q)
  have hp : probe (u p) (d₁ (parts (fun q => (u q).A) p)) 0 = 0 := by
    refine probe_eq ?_ ?_ ?_ (.inr rfl)
    · unfold u
      have hs : Sliced (e₀ p) := sliced_eta 4
      rw [cof_bare (g := e₀) (p := p) _ _ hs, sliceCoframe_eta 3, Matrix.det_one]
      exact one_ne_zero
    · rw [ha, show (u p).A = levelA from congrFun ha p,
        show parts (fun _ => levelA) p = 0 from funext fun _ => pd_const _]
      exact lockedF _
    · rw [current_zero]
      exact lockedH _ _
  change ((u p).I, (u p).A,
      probe (u p) (d₁ (parts (fun q => (u q).A) p)) ((0 : V 4 → Mat 4 4) p)) = _
  rw [Pi.zero_apply, hp, show u p = _ from bare_level c v p]
  rfl

lemma lift_level [TransformAPI] :
    lift false e₀ (flatScale c v) 0 p = ((flatScale c v p, tx 0 v, 0), levelA, 0) := by
  have he : turn false ∘ bare e₀ (flatScale c v) 0 = fun _ => 1 := by
    funext q
    rw [Function.comp_apply, bare_level]
    exact adapter_fixed_aux (mul_zero _) (mul_zero _)
  rw [lift, he, gaugeRaw_one, bareLift_level]

end Model

public theorem makeLiftAPI [AdapterAPI] [ManufacturingAPI]
    [InitialAPI] [BridgeAPI] [TransformAPI] : LiftAPI where
  lift_slots N := ⟨Factory.liftSlot N, fun _ => Factory.cdLiftSlot N,
    fun {_ _ _ _} h => (Factory.liftSlot_actual N h).symm⟩
  lifted N := lifted_aux N
  cof_lift_one := cof_lift_one_aux
  flatLift c v p := lift_level c v p

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Sweep.Gauge.makeLiftAPI

/-! ## Slice normalizations -/

section
variable {g : V 4 → Mat 4 4} {Ω : V 4 → ℝ} {s : V 4 → Mat 4 4} {p : V 4}

public lemma cof_bareLift (Ω s) (h : Sliced (g p)) :
    (bareLift g Ω s p).cof = sliceCoframe (g p) :=
  cof_bare Ω s h

public lemma scale_bareLift (g Ω s p) : (bareLift g Ω s p).I.Ω = Ω p := scale_bare g Ω s p

def addProbe (z : Raw × Two TAlg × Mat 4 4) : Raw :=
  (z.1.I, z.1.A, probe z.1 z.2.1 z.2.2)

variable [BridgeAPI]

lemma cdAddProbe (z : Raw × Two TAlg × Mat 4 4) (h : z.1.cof.det ≠ 0) :
    ContDiffAt ℝ ∞ addProbe z :=
  have hz : ContDiffAt ℝ ∞ (fun x => x) z := contDiffAt_id
  (cd_rawI hz.fst).prodMk
    ((cd_rawAvec hz.fst).prodMk (cdProbe hz.fst h hz.snd.fst hz.snd.snd))

lemma cdProbe' {k : ℕ∞ω} (hk : k ≤ ∞) {u : V 4 → Raw} {d : V 4 → Two TAlg}
    (hu : ContDiffAt ℝ k u p) (hd : (u p).cof.det ≠ 0) (hc : ContDiffAt ℝ k d p)
    (hs : ContDiffAt ℝ k s p) :
    ContDiffAt ℝ k (fun y => (((u y).I, (u y).A, probe (u y) (d y) (s y)) : Raw)) p :=
  cdSeq (hu.prodMk (hc.prodMk hs)) ((cdAddProbe (u p, d p, s p) hd).of_le hk)

public lemma cdBareLift {k : ℕ∞ω} (hk : k ≤ ∞) (h : LiftAt (k+3) g Ω s p) :
    ContDiffAt ℝ k (bareLift g Ω s) p := by
  have hs := h.sliced.self_of_nhds
  have hd : (bare g Ω s p).cof.det ≠ 0 := by
    rw [cof_bare Ω s hs]
    exact hs.det_sliceCoframe_pos.ne'
  have hb := cd_bare (k := k+1) (h.of_le (by rw [add_assoc]; exact le_rfl))
  have hc := Factory.cdd₁ (cd_parts (cd_rawAvec hb))
  exact cdProbe' hk (hb.of_le le_self_add) hd hc (h.cd_s.of_le le_self_add)

end

public lemma physical_mat {W : Wall (flat 4)} {p} (h : 0 < W.Ω p) :
    W.g.mat p = (W.Ω p)⁻¹ ^ 2 • W.h.mat p := by
  simp only [Lor.mat, Wall.g, Cone.scale, ite_eq_left h, inv_pow]

public lemma n_bare (g Ω s p) :
    (bare g Ω s p).I.n = sliceCoframe (g p) *ᵥ Coord.gradUp g Ω p := by
  have hm (m : Mat 4 4) (x : V 4) : middle (evalOne (frameMid m) x) = m *ᵥ x := by
    funext i
    simp [evalOne, middle_sum, middle_smul, frameMid, Matrix.mulVec, dotProduct,
      Finset.sum_apply, mul_comm]
  unfold bare
  rw [make, buildI]
  change middle (buildISlot (g p) (sliceCoframe (g p)) _ (Ω p) (Coord.gradUp g Ω p) _) = _
  simp [buildISlot, middle_add, middle_smul, middle_Y₀, middle_X, hm]

namespace Trim

structure Fit (W : Wall (flat 4)) (p : V 4) (v : V 4 → Raw) : Prop where
  cd : ContDiffAt ℝ 2 v p
  frame : TimeFrame (v p).cof
  metric : (v p).metric = W.h.mat p
  scale : (v p).I.Ω = W.Ω p

variable {W : Wall (flat 4)} {s : V 4 → Mat 4 4} {p : V 4} {t : ℝ} {x : V 3}
    {v : V 4 → Raw}

lemma Fit.phys (h : Fit W p v) (hp : 0 < W.Ω p) :
    (cap v).physical p = W.g.mat p := by
  change ((v p).I.Ω)⁻¹ ^ 2 • (v p).metric = _
  rw [h.scale, h.metric, physical_mat hp]

lemma Fit.cut (h : Fit W (tx t x) v) (hp : 0 < W.Ω (tx t x))
    (he : ∀ᶠ z in 𝓝 x, ∃ Y, Exact v 1 (tx t z) Y) :
    PhysicalCut v 1 t x :=
  ⟨h.cd, h.frame, by rw [h.scale]; exact hp.ne', he⟩

lemma txEv {P : V 4 → Prop} (h : ∀ᶠ q in 𝓝 (tx t x), P q) :
    ∀ᶠ z in 𝓝 x, P (tx t z) :=
  (continuousAt_const.tx continuousAt_id).eventually h

lemma data_fit [SecondAPI]
    (h : ∀ᶠ q in 𝓝 (tx t x), Fit W q v)
    (hp : ∀ᶠ q in 𝓝 (tx t x), 0 < W.Ω q) :
    Coord.sliceData (cap v).physical t =ᶠ[𝓝 x] Coord.sliceData W.g.mat t := by
  have e : (cap v).physical =ᶠ[𝓝 (tx t x)] W.g.mat := (h.and hp).mono fun _ hx => hx.1.phys hx.2
  filter_upwards [txEv e.eventuallyEq_nhds] with z hz
  exact Coord.sliceData_congr hz

def first (W : Wall (flat 4)) (s : V 4 → Mat 4 4) := bareLift W.h.mat W.Ω s

lemma fit_first [BridgeAPI] (h : LiftAt 6 W.h.mat W.Ω s p) :
    Fit W p (first W s) := by
  have hs := h.sliced.self_of_nhds
  have hc : (first W s p).cof = sliceCoframe (W.h.mat p) := cof_bareLift W.Ω s hs
  refine ⟨cdBareLift (by decide) (h.of_le (by decide)), ?_, ?_, scale_bareLift ..⟩
  · rw [hc]
    exact timeFrame_sliceCoframe hs
  · rw [Raw.metric, hc]
    exact hs.sliceCoframe_pull

lemma first_lam [InitialAPI] (h : LiftAt 6 W.h.mat W.Ω s p) (i : Fin 4) :
    ((first W s p).A i).lam = 0 :=
  make_lam (c := ⟨W.h.mat, W.Ω, 0⟩)
    (Framed.slice (h.cd_g.of_le (by decide)) h.sliced) s i

lemma n_one (ho : W.Ω =ᶠ[𝓝 p] (fun _ => 1)) :
    (first W s p).I.n = 0 := by
  change (bare W.h.mat W.Ω s p).I.n = _
  rw [n_bare, Coord.gradUp]
  have he : (fun j => pd j W.Ω p) = 0 := funext fun j => ho.pd_eq.trans (pd_const _)
  rw [he, Matrix.mulVec_zero, Matrix.mulVec_zero]

lemma first_canon [InitialAPI] (h : LiftAt 6 W.h.mat W.Ω s p) :
    CanonicalSp (first W s p).spatial :=
  have hs := h.sliced.self_of_nhds
  canonical_of_cof hs (cof_bareLift W.Ω s hs) (fun _ => first_lam h _)

lemma false_eq [AdapterAPI] [TransformAPI] (ho : W.Ω =ᶠ[𝓝 p] (fun _ => 1)) :
    wallLift false W s p = first W s p := by
  have hG : turn false ∘ bare W.h.mat W.Ω s =ᶠ[𝓝 p] (fun _ => 1) :=
    ho.mono fun _ hx => adapter_one ((scale_bare ..).trans hx)
  rw [wallLift, lift, gaugeRaw_congr _ rfl hG, gaugeRaw_one]
  rfl

lemma trim_one [AdapterAPI] [BridgeAPI] [TransformAPI] [InitialAPI] [SecondAPI]
    (h : LiftAt 6 W.h.mat W.Ω s (tx t x))
    (ho : W.Ω =ᶠ[𝓝 (tx t x)] (fun _ => 1))
    (he : ∀ᶠ z in 𝓝 x, ∃ Y, Exact (wallLift false W s) 1 (tx t z) Y) :
    (wallLift false W s (tx t x)).spatial = adm 1 (Coord.sliceData W.g.mat t) x ∧
    (wallLift false W s (tx t x)).cof = sliceCoframe (W.h.mat (tx t x)) := by
  rw [false_eq ho]
  refine ⟨?_, cof_bareLift W.Ω s h.sliced.self_of_nhds⟩
  have hp : ∀ᶠ z in 𝓝 (tx t x), 0 < W.Ω z := ho.mono fun _ hz => hz.symm ▸ one_pos
  have hh := h.eventually (by decide)
  have e : wallLift false W s =ᶠ[𝓝 (tx t x)] first W s :=
    ho.eventuallyEq_nhds.mono fun _ hz => false_eq hz
  have hcut : PhysicalCut (first W s) 1 t x := by
    refine (fit_first h).cut hp.self_of_nhds ?_
    filter_upwards [he, txEv e.eventuallyEq_nhds] with z hz eqz
    obtain ⟨_,hy⟩ := hz
    exact ⟨_, hy.congr eqz.symm⟩
  have hd := data_fit (hh.mono fun _ hz => fit_first hz) hp
  refine (hcut.eq_adm_of ?_ ?_).trans (adm_congr hd 1)
  · exact (txEv hh).mono fun _ hz => first_canon hz
  · filter_upwards [txEv ho.eventuallyEq_nhds, txEv hh] with z eqz hz
    exact ⟨(fit_first hz).scale.trans eqz.self_of_nhds, n_one eqz⟩

/-! For the normalized lift, split off the last adapter gauge.
The normalized intermediate cut is recovered by eq_norm_of;
then we re-apply the last adapter. -/

def prelim (W : Wall (flat 4)) (s : V 4 → Mat 4 4) (p : V 4) :=
  fixGauge (first W s p).spatial

def second (W : Wall (flat 4)) (s : V 4 → Mat 4 4) :=
  gaugeRaw (first W s) (prelim W s)

def last (u : V 4 → Raw) (p : V 4) := adapter (u p).I

public lemma exact_of_gauge [TransformAPI] {κ : ℝ} {H : V 4 → Mat 6 6}
    (hv : ContDiffAt ℝ 1 v p) (hh : ContDiffAt ℝ 2 H p)
    (hg : ∀ᶠ q in 𝓝 p, IsGauge (H q))
    {Y} (he : Exact (gaugeRaw v H) κ p Y) :
    Exact v κ p (gaugeCurrent (H p)⁻¹ Y) := by
  have hz := hg.self_of_nhds
  have hc := (cd_gaugeRaw hv hh hz).differentiableAt one_ne_zero
  apply (he.gauge hc (hh.matrix_inv hz.det_ne) (hg.mono fun _ hq => hq.inv)).congr
  filter_upwards [hh.eventually (by decide), hg.eventually_nhds] with q hq hq'
  exact (gaugeRaw_inv (hq.differentiableAt (by decide)) hq').symm

variable [InitialAPI]

lemma prelim_good (W s) : ∀ᶠ q in 𝓝 p, IsGauge (prelim W s q) :=
  .of_forall fun _ => (future_fixGauge _).gauge

variable [BridgeAPI]

lemma cdPrelim (h : LiftAt 6 W.h.mat W.Ω s p) :
    ContDiffAt ℝ 3 (prelim W s) p := by
  have hc : ContDiffAt ℝ 3 (first W s) p := cdBareLift (by decide) h
  have hs : ContDiffAt ℝ 3 (fun q => (first W s q).spatial) p :=
    cdSeq hc rawSpCL.contDiff.contDiffAt
  exact cdSeq hs (cd_fixGauge (fit_first h).frame.spacelike)

lemma fit_second (h : LiftAt 6 W.h.mat W.Ω s p) :
    Fit W p (second W s) := by
  have hf := fit_first h
  have hd := cdPrelim h
  have hg := prelim_good (p := p) W s
  have hz := hg.self_of_nhds
  have ha := hd.differentiableAt (by decide)
  have ho : factor (prelim W s p) = 1 := factor_fixGauge _
  unfold second
  refine ⟨cd_gaugeRaw hf.cd hd hz, ?_, ?_, ?_⟩
  · rw [gaugeRaw_cof _ ha hg]
    exact hf.frame.gauge (future_fixGauge _)
  · rw [gaugeRaw_metric _ ha hg, ho, one_pow, one_smul, hf.metric]
  · rw [gaugeRaw_I, gaugeI_Ω _ hz, ho, one_mul, hf.scale]

lemma second_norm (h : LiftAt 6 W.h.mat W.Ω s (tx t x)) :
    Normalized (second W s (tx t x)).spatial := by
  change Normalized (cutSp (gaugeRaw (first W s) (prelim W s)) t x)
  rw [cut_gaugeRaw _ ((cdPrelim h).differentiableAt (by decide))]
  exact normalized_fixGauge ((cd_cutSp (fit_first h).cd).differentiableAt (by decide))
    (first_canon h)

variable [AdapterAPI]

lemma cdRest (h : LiftAt 6 W.h.mat W.Ω s p) :
    ContDiffAt ℝ 2 (last (second W s)) p :=
  cdSeq (cd_rawI (fit_second h).cd)
    ((cd_adapter.of_le (by decide : (2 : ℕ∞ω) ≤ ∞)).contDiffAt)

variable [TransformAPI]

lemma true_eq (h : LiftAt 6 W.h.mat W.Ω s p) :
    wallLift true W s p = gaugeRaw (second W s) (last (second W s)) p := by
  exact (gaugeRaw_comp (first W s) ((cdPrelim h).differentiableAt (by decide))
    ((cdRest h).differentiableAt (by decide)) (prelim_good W s)
    (.of_forall fun _ => (future_adapter _).gauge)).symm

lemma true_exact (h : LiftAt 6 W.h.mat W.Ω s p) {Y}
    (he : Exact (wallLift true W s) 1 p Y) : ∃ Z, Exact (second W s) 1 p Z := by
  refine ⟨_, exact_of_gauge ((fit_second h).cd.of_le (by decide)) (cdRest h)
    (.of_forall fun _ => (future_adapter _).gauge) (he.congr ?_)⟩
  filter_upwards [h.eventually (by decide)] with q hq
  exact (true_eq hq).symm

variable [SecondAPI]

lemma trim (h : LiftAt 6 W.h.mat W.Ω s (tx t x)) (ho : 0 < W.Ω (tx t x))
    (he : ∀ᶠ z in 𝓝 x, ∃ Y, Exact (wallLift true W s) 1 (tx t z) Y) :
    (wallLift true W s (tx t x)).spatial = spLift (W.Ω ∘ tx t) (Coord.sliceData W.g.mat t) x := by
  have hp := h.cd_Ω.continuousAt.eventually (lt_mem_nhds ho)
  have hh := h.eventually (by decide)
  have hcut : PhysicalCut (second W s) 1 t x := (fit_second h).cut ho <| by
    filter_upwards [txEv hh, he] with z hz hez
    obtain ⟨_,hy⟩ := hez
    exact true_exact hz hy
  have hd := data_fit (hh.mono fun _ hq => fit_second hq) hp
  have hu : (fun z => (second W s (tx t z)).I.Ω) =ᶠ[𝓝 x] W.Ω ∘ tx t :=
    (txEv hh).mono fun _ hz => (fit_second hz).scale
  have hn : ∀ᶠ z in 𝓝 x, Normalized (second W s (tx t z)).spatial :=
    (txEv hh).mono fun _ hz => second_norm hz
  have hc : cutSp (second W s) t =ᶠ[𝓝 x] normADM 1 (W.Ω ∘ tx t) (Coord.sliceData W.g.mat t) := by
    filter_upwards [hcut.eventually, hn.eventually_nhds, hu.eventuallyEq_nhds,
      hd.eventuallyEq_nhds] with z hz ha hb hc
    exact (hz.eq_norm_of ha).trans (normADM_congr hb hc _)
  rw [true_eq h]
  exact (cut_gaugeRaw _ ((cdRest h).differentiableAt (by decide))).trans
    (gaugeSp_congr hc.self_of_nhds (hc.fun_comp fun a => adapter a.I))

end Trim

public theorem makeLiftSliceAPI [BridgeAPI] [AdapterAPI] [InitialAPI] [SecondAPI]
    [TransformAPI] : LiftSliceAPI where
  cut_wallLift := Trim.trim
  cut_wallLift_one := Trim.trim_one

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Sweep.Gauge.makeLiftSliceAPI

/-! ## Exactness in the physical interior

Here we check that the formula using `probe` gives an exact lift
wherever the scale does not vanish and we have the physical Einstein equation.
Extension to the wall will then only need continuity.
-/

section

lemma probe_exact {u : V 4 → Raw} {p : V 4} {s : Mat 4 4}
    (h : Exact u 1 p (current (u p).cof s))
    (b : Raw) (hi : b.I = (u p).I) (ha : b.A = (u p).A) :
    probe b (d₁ (parts (fun q => (u q).A) p)) s = (u p).r := by
  have hm : b.cof = (u p).cof := by rw [Raw.cof, ha]; rfl
  refine probe_eq (by rw [hm]; exact h.det) ?_ ?_ (.inl (by rw [hi]; exact h.normEq))
  · have hf : (unsplitAt u p (current (u p).cof s)).F = 0 := by rw [h.eqn]; rfl
    rw [hi, ha]
    exact sub_eq_zero.mp hf
  · have hh : (unsplitAt u p (current (u p).cof s)).H = 0 := by rw [h.eqn]; rfl
    rw [hi, hm]
    exact sub_eq_zero.mp hh

def plainMake (c : Cap) := make c (fun z => sliceCoframe (c.g z))

variable {c : Cap} {s : V 4 → Mat 4 4} {p : V 4}

lemma pack_slots (a : Fiber) (i : V 6) (d d' : T4 4) :
    (pack a i d).I = (pack a i d').I ∧ (pack a i d).A = (pack a i d').A :=
  -- Keep explicit middle representatives; direct rfl can send
  -- defeq through all of `pack` trying to unify even the d slots.
  ⟨Eq.refl (Tcr.ofVec i), Eq.refl (fun j => TAlg.ofMat (a j))⟩

lemma bare_plain (c : Cap) (s : V 4 → Mat 4 4) (p : V 4) :
    (bare c.g c.Ω s p).I = (plainMake c s p).I ∧ (bare c.g c.Ω s p).A = (plainMake c s p).A := by
  have he : matterP ⟨c.g, c.Ω, 0⟩ s = matterP c s := rfl
  simp only [bare, plainMake, make, he]
  exact pack_slots ..

lemma reconstitute
    (h : Exact (plainMake c s) 1 p (current (plainMake c s p).cof (s p))) :
    bareLift c.g c.Ω s p = plainMake c s p := by
  obtain ⟨hi, ha⟩ := bare_plain c s p
  refine Prod.ext hi (Prod.ext ha ?_)
  change probe (bare c.g c.Ω s p) (d₁ (parts (fun q => (bare c.g c.Ω s q).A) p)) (s p) =
    (plainMake c s p).r
  have he : (fun q => (bare c.g c.Ω s q).A) = (fun q => (plainMake c s q).A) :=
    funext fun q => (bare_plain c s q).2
  rw [he]
  exact probe_exact h _ hi ha

variable [BridgeAPI]

lemma exact_plain (h : LiftAt 4 c.g c.Ω s p) (hd : ContDiffAt ℝ 2 c.d p)
    (he : ∀ᶠ q in 𝓝 p, PhysEq c 1 q (s q)) :
    Exact (plainMake c s) 1 p (current (plainMake c s p).cof (s p)) := by
  unfold plainMake
  have hc : ((fun z => sliceCoframe (c.g z)) p).det ≠ 0 := h.sliced.self_of_nhds.det_sliceCoframe_pos.ne'
  rw [make_cof (m := fun z => sliceCoframe (c.g z)) (x := p) hc]
  exact (make_exact (Framed.slice h.cd_g h.sliced) h.cd_Ω hd (h.cd_s.of_le (by decide))
    (subset_closure (mem_interior_iff_mem_nhds.mpr he))).2

lemma exact_bare (h : LiftAt 4 c.g c.Ω s p) (hd : ContDiffAt ℝ 2 c.d p)
    (he : ∀ᶠ q in 𝓝 p, PhysEq c 1 q (s q)) :
    Exact (bareLift c.g c.Ω s) 1 p (current (bareLift c.g c.Ω s p).cof (s p)) := by
  have e : bareLift c.g c.Ω s =ᶠ[𝓝 p] plainMake c s := by
    filter_upwards [h.eventually (by decide), hd.eventually (by decide), he.eventually_nhds]
      with z hz hdz hez
    exact reconstitute (exact_plain hz hdz hez)
  rw [e.self_of_nhds]
  exact (exact_plain h hd he).congr e

variable [AdapterAPI] [TransformAPI] [InitialAPI]

lemma exact_lift_cap (N : Bool) (h : LiftAt 4 c.g c.Ω s p) (hd : ContDiffAt ℝ 2 c.d p)
    (he : ∀ᶠ q in 𝓝 p, PhysEq c 1 q (s q)) :
    Exact (lift N c.g c.Ω s) 1 p (current (lift N c.g c.Ω s p).cof (s p)) := by
  let u := bareLift c.g c.Ω s
  let G := turn N ∘ bare c.g c.Ω s
  have hG : ContDiffAt ℝ 2 G p := cdLast N (by decide) h
  have hg : ∀ᶠ q in 𝓝 p, IsGauge (G q) := .of_forall fun _ => (futureTurn N _).gauge
  have hb : DifferentiableAt ℝ u p := (cdBareLift (k := 1) (by decide) h).differentiableAt one_ne_zero
  have hx : Exact u 1 p (current (u p).cof (s p)) := exact_bare h hd he
  have hy := current_gauge hx.det hg.self_of_nhds (s p)
  rw [show factor (G p) = 1 from factorTurn N _, inv_one, one_pow, one_smul] at hy
  change Exact (gaugeRaw u G) 1 p (current (gaugeRaw u G p).cof (s p))
  rw [gaugeRaw_cof u (hG.differentiableAt (by decide)) hg, hy]
  exact hx.gauge hb hG hg

end

lemma cdDefect {g : V 4 → Mat 4 4} {p} (h : Coord.IsMetricAt 4 g p) :
    ContDiffAt ℝ 2 (defect 1 g) p := by
  have hr := h.riemann_contDiffAt (s := 2) (by decide)
  have a := h.contDiffAt.of_le (by decide : (2 : ℕ∞ω) ≤ 4)
  have b (i j) := a.matrix_elem i j
  refine contDiffAt_pi.mpr fun l => contDiffAt_pi.mpr fun k =>
    contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => ?_
  have c := contDiffAt_pi.mp (contDiffAt_pi.mp hr l) k
  exact (contDiffAt_pi.mp (contDiffAt_pi.mp c i) j).add
    (contDiffAt_const.mul (((b l i).mul (b k j)).sub ((b l j).mul (b k i))))

public lemma physical_metric {W : Wall (flat 4)} {s k p}
    (h : LiftAt k W.h.mat W.Ω s p) (hp : 0 < W.Ω p) :
    Coord.IsMetricAt k W.g.mat p := by
  have ho := h.cd_Ω.continuousAt.eventually (lt_mem_nhds hp)
  have hc : ContDiffAt ℝ k W.g.mat p :=
    (((h.cd_Ω.inv hp.ne').pow 2).smul h.cd_g).congr_of_eventuallyEq
      (ho.mono fun _ hq => physical_mat hq)
  have hs : ∀ᶠ q in 𝓝 p, Sliced (W.g.mat q) := by
    filter_upwards [ho, h.sliced] with q hq hs
    rw [physical_mat hq]
    exact hs.smul (pow_pos (inv_pos.mpr hq) 2)
  exact ⟨hc, hs.mono fun _ hq => hq.isSymm, hs.self_of_nhds.det_ne⟩

public lemma exact_lift_pos [BridgeAPI] [AdapterAPI] [TransformAPI] [InitialAPI]
    (N : Bool) {W : Wall (flat 4)} {s p} (h : LiftAt 4 W.h.mat W.Ω s p) (hp : 0 < W.Ω p)
    (he : ∀ᶠ q in 𝓝 p, Coord.einstein W.g.mat q =
      (3 : ℝ) • W.g.mat q + W.Ω q ^ 2 • s q) :
    Exact (wallLift N W s) 1 p (current (wallLift N W s p).cof (s p)) := by
  let c : Cap := ⟨W.h.mat, W.Ω, fun q => W.Ω q • defect 1 W.g.mat q⟩
  have hd : ContDiffAt ℝ 2 c.d p :=
    (h.cd_Ω.of_le (by decide)).smul (cdDefect (physical_metric h hp))
  have ho := h.cd_Ω.continuousAt.eventually (lt_mem_nhds hp)
  have e : c.physical =ᶠ[𝓝 p] W.g.mat := ho.mono fun _ hq => (physical_mat hq).symm
  refine exact_lift_cap (c := c) N h hd ?_
  filter_upwards [ho, e.eventuallyEq_nhds, he] with q hq eq hE
  have hpos : 0 < c.Ω q := hq
  refine ⟨hpos.ne', ?_, ?_⟩
  · unfold defect
    rw [Coord.riemann_congr eq, eq.self_of_nhds]
    rfl
  · rw [Coord.einstein_congr eq, eq.self_of_nhds, mul_one]
    exact hE

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Gauge
