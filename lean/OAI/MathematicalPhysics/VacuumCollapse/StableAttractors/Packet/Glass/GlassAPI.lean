module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Glass
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import Mathlib.Analysis.Calculus.Deriv.Prod -- internal
import Mathlib.Analysis.SpecialFunctions.Log.Deriv -- internal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.CalcArrayCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEquivariance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpaceSlice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthScreen -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.PolyRel.WaveEinsteinPolyTools -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSymbolAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinTransportAPI

-- internal

/-!
# Principal branch coordinates and transport on the three blocks

* Pointwise geometric identities, homogeneity and smoothness.
* Hamilton transport of point functions factors through first jets,
  smoothly, linearly in the positive-order variables.
* Transport-law identities: flux factor cancels D-log-flux term;
  block triangularity and explicit diagonal actions in these coordinates.

Two headlines:

* `Reg.turn_mul`, `Reg.block_c`, `Reg.block_y`, `Reg.block_x` (and matrix blocks at EOF)
  for the transport calculation
* `topB_ofPoint`, `turn_ofJet` for smoothness, homogeneity and finite-jet dependence
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Glass

set_option autoImplicit false
open Filter Set
open scoped Topology
open scoped Accelerate FastAdditive

public section
noncomputable section

open VacuumCollapse.Extensions StableAttractors.Extensions
open scoped ER.PolyRel.Tactic

open ER PS
open scoped Matrix.Norms.Elementwise

variable {G : Glass} {z : Z4}

/-! ## Null covector -/

lemma good_view : good (G.view z) ↔ G.Good z := /-impl-/ by
  constructor <;> rintro ⟨a, b, c, d, e⟩ <;> exact ⟨a, b, c, d, e⟩

lemma Good.freq_ne (h : G.Good z) : z.2 ≠ 0 := /-impl-/ by
  intro he
  simpa [n, he] using h.cone

lemma Good.radicand (h : G.Good z) : 0 < Ray.radicand (tensor G.g z.1) 0 z.2 := /-impl-/
  (Ray.radicand_zero_pos h.metric).mpr h.freq_ne

lemma bil_eq (g : Ten ℝ) (x y : X 4) : Raw.bil g x y = Mat.bil (unpack g) x y := rfl

lemma vel_eq (G : Glass) (z : Z4) :
    Ray.vel (tensor G.g z.1) 0 z.2 = Raw.mv (G.inv z.1) (G.cov z) := /-impl-/ by
  change Mat.mv (tensor G.g z.1).inv _ = Mat.mv (unpack (invTen (G.g z.1))) _
  rw [invTen_unpack]
  rfl

lemma Good.quad (h : G.Good z) : Raw.quad (G.inv z.1) (G.cov z) = 0 := /-impl-/ by
  rw [Raw.quad, bil_eq, inv, invTen_unpack]
  exact (Ray.inv_bil_cov h.metric h.radicand.le).trans (neg_zero)

lemma Good.speed_pos (h : G.Good z) : 0 < G.speed z := /-impl-/ by
  rw [speed, ← vel_eq]
  exact Ray.vel_pos h.metric h.radicand

lemma Good.pair (h : G.Good z) : Raw.PairNull (G.inv z.1) (G.cov z) (G.partner z) := /-impl-/
  timePartner_pair h.quad h.speed_pos.ne'

-- begin internal

private lemma Good.detRoot (h : G.Good z) : 0 < Real.sqrt |(tensor G.g z.1).det| :=
  Real.sqrt_pos.2 (abs_pos.2 h.metric.lorentz.det)

-- end internal

lemma Good.flux_pos (h : G.Good z) : 0 < G.flux z := /-impl-/
  Real.sqrt_pos.2 (mul_pos h.detRoot h.speed_pos)

/-! ## Screen -/

-- begin internal

private lemma Good.invTime (h : G.Good z) :
    (G.j z.1).inv 0 = dtCov := (Mat.inv_time_row h.det).mpr h.time

-- end internal

lemma Good.euler_metric (h : G.Good z) :
    Temporal ((tensor G.g z.1).pull (G.j z.1).inv) := /-impl-/
  h.metric.pull_time (by rw [Mat.det_inv]; exact inv_ne_zero h.det) h.invTime

-- begin internal

private lemma pull_screen {g : Ten ℝ} {A : Mat 4} {ξ : X 4} {m : Mat 4} {p : X 3} (θ : ℝ)
    (hm : m = Mat.pull (unpack g) A) (hp : p = X.tail (A.tp.mv ξ))
    (ht : Temporal m) (hn : p 0 ≠ 0) :
    Raw.Screen g ξ (fun i => A.mv (rotated m p θ i)) := by
  let e := ![Cyl.screenY m p, Cyl.screenZ m p]
  have he : Raw.Screen g ξ (fun i => A.mv (e i)) := by
    constructor
    · intro i
      rw [← Mat.dot_tp_mv, dotProduct_comm]
      have h : A.tp.mv ξ = X.cons ((A.tp.mv ξ) 0) p := by rw [hp, X.cons_tail]
      rw [h]
      fin_cases i
      · exact Cyl.screenY_dot m hn _
      · exact Cyl.screenZ_dot m hn _
    · intro i j
      rw [bil_eq, ← Mat.pull_bil, ← hm]
      fin_cases i <;> fin_cases j
      · exact Cyl.screenY_unit ht p
      · exact Cyl.screen_orth ht p
      · rw [ht.lorentz.symm.bil]; exact Cyl.screen_orth ht p
      · exact Cyl.screenZ_unit ht p
  have hr : (fun i => A.mv (rotated m p θ i)) = rotScreen (fun i => A.mv (e i)) θ := by
    funext i
    fin_cases i <;>
      simp [rotated, rotScreen, e, Mat.mv_add]
  rw [hr]
  exact rot_screen he θ

-- end internal

lemma Good.screen (h : G.Good z) : Raw.Screen (G.g z.1) (G.cov z) (G.axes z) := /-impl-/
  pull_screen (G.θ z.1) rfl rfl h.euler_metric h.euler.ne

lemma Good.axes_time (h : G.Good z) (i : Fin 2) : G.axes z i 0 = 0 := /-impl-/ by
  rw [← dtCov_dot (G.axes z i), axes]
  dsimp only
  rw [← Mat.dot_tp_mv, Mat.tp_mv_dtCov, h.invTime, dotProduct_comm, dtCov_dot]
  fin_cases i <;> simp [rotated, Cyl.screenY_time, Cyl.screenZ_time]

lemma Good.screen_partner (h : G.Good z) :
    Raw.Screen (G.g z.1) (G.partner z) (G.axes z) := /-impl-/
  screen_timePartner h.screen h.axes_time _

/-! ## Inverse splitting -/

lemma columns_mulVec {ι κ : Type*} [DecidableEq κ] [Fintype κ]
    {f : (κ → ℝ) → ι → ℝ} (hf : IsLinearMap ℝ f) (v : κ → ℝ) :
    (columns f).mulVec v = f v := /-impl-/
  LinearMap.toMatrix'_mulVec (hf.mk' _) v

lemma split_mulVec (G : Glass) (z : Z4) (u : Ten ℝ) :
    (G.split z).mulVec u = G.components z u := /-impl-/ by
  apply columns_mulVec
  apply PolyRel.lin_pi
  rintro (i | i | i) <;> simp only [components, BIndex.build, Sum.elim_inl, Sum.elim_inr] <;>
    polylinear

lemma merge_mulVec (G : Glass) (z : Z4) (u : BIndex → ℝ) :
    (G.merge z).mulVec u = G.lift z u := /-impl-/ by
  apply columns_mulVec
  unfold lift Function.comp
  polylinear

lemma Good.isInv (h : G.Good z) : Raw.IsInv (G.g z.1) (G.inv z.1) := /-impl-/
  invTen_isInv_temporal h.metric

lemma components_c (G : Glass) (z : Z4) (u : Ten ℝ) :
    G.components z u ∘ BIndex.c = (n z)⁻¹ • Raw.symC (G.inv z.1) (G.cov z) u := rfl

lemma components_y (G : Glass) (z : Z4) (u : Ten ℝ) :
    G.components z u ∘ BIndex.y = Raw.readTT (G.axes z) u := rfl

lemma components_x (G : Glass) (z : Z4) (u : Ten ℝ) :
    G.components z u ∘ BIndex.x = n z • Raw.readX (G.inv z.1) (G.cov z) (G.partner z) u := rfl

lemma Good.merge_split (h : G.Good z) : G.merge z * G.split z = 1 := /-impl-/ by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec, split_mulVec, merge_mulVec,
    lift, components_c, components_y, components_x,
    (Raw.liftC_linear ..).map_smul, (Raw.symJ_linear ..).map_smul,
    smul_inv_smul₀ h.cone.ne', inv_smul_smul₀ h.cone.ne',
    Raw.lift_read h.isInv h.pair h.screen h.screen_partner, Raw.projTT]
  abel

lemma Good.split_merge (h : G.Good z) : G.split z * G.merge z = 1 := /-impl-/ by
  have hc : Fintype.card BIndex = Fintype.card IdS := by decide
  exact (Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq hc)).mpr h.merge_split

lemma Good.topB_topLift (h : G.Good z) : G.topB z * G.topLift z = 1 := /-impl-/ by
  rw [topB, topLift, Matrix.smul_mul, Matrix.mul_smul,
    smul_inv_smul₀ h.flux_pos.ne', h.split_merge]

lemma Good.topLift_topB (h : G.Good z) : G.topLift z * G.topB z = 1 := /-impl-/ by
  rw [topB, topLift, Matrix.smul_mul, Matrix.mul_smul,
    inv_smul_smul₀ h.flux_pos.ne', h.merge_split]

/-! ## Dilations -/

section
variable (G : Glass) (z : Z4) {t : ℝ}

lemma ham_dil (ht : 0 < t) : G.ham (z.1, t • z.2) = t * G.ham z := /-impl-/
  Ray.ham_dil_null _ ht.le z.2

lemma cov_dil (ht : 0 < t) : G.cov (z.1, t • z.2) = t • G.cov z := /-impl-/
  Ray.cov_dil_null _ ht.le z.2

lemma eu_dil (ht : 0 < t) : G.eu (z.1, t • z.2) = t • G.eu z := /-impl-/ by
  unfold eu
  rw [cov_dil _ _ ht, Mat.mv_smul]
  rfl

lemma n_dil (t : ℝ) : n (z.1, t • z.2) = t * n z := /-impl-/ by
  rw [n, n, mul_neg]
  rfl

lemma mv_smul (u : Ten ℝ) (t : ℝ) (ξ : X 4) : Raw.mv u (t • ξ) = t • Raw.mv u ξ := /-impl-/
  Mat.mv_smul (unpack u) t ξ

lemma speed_dil (ht : 0 < t) : G.speed (z.1, t • z.2) = t * G.speed z := /-impl-/ by
  rw [speed, G.cov_dil z ht, mv_smul]
  rfl

lemma flux_dil (ht : 0 < t) : G.flux (z.1, t • z.2) = Real.sqrt t * G.flux z := /-impl-/ by
  rw [flux, G.speed_dil z ht, mul_left_comm, Real.sqrt_mul ht.le]
  rfl

lemma axes_dil (ht : 0 < t) : G.axes (z.1, t • z.2) = G.axes z := /-impl-/ by
  unfold axes rotated
  dsimp only
  rw [G.eu_dil z ht, Cyl.screenY_smul _ ht.ne', Cyl.screenZ_smul _ ht.ne']

lemma bil_smul₂ (u : Ten ℝ) (t : ℝ) (x y : X 4) :
    Raw.bil u (t • x) (t • y) = t * (t * Raw.bil u x y) := /-impl-/ by
  rw [bil_eq, bil_eq, Mat.bil_smul_left, Mat.bil_smul_right]
  rfl

-- begin internal

private lemma raw_partner_dil (u : Ten ℝ) (ξ ζ : X 4) (ht : 0 < t) :
    Raw.partner u (t • ξ) (t⁻¹ • ζ) = t⁻¹ • Raw.partner u ξ ζ := by
  simp only [Raw.partner, Raw.quad, bil_smul₂, smul_sub, smul_smul]
  congr 2
  field_simp

-- end internal

lemma partner_dil (ht : 0 < t) : G.partner (z.1, t • z.2) = t⁻¹ • G.partner z := /-impl-/ by
  change Raw.partner _ _ ((G.speed _)⁻¹ • _) = _
  rw [G.cov_dil z ht, G.speed_dil z ht, mul_inv, ← smul_smul, raw_partner_dil _ _ _ ht]
  rfl

-- begin internal

private lemma readX_dil (u : Ten ℝ) (ξ η : X 4) (v : Ten ℝ) (ht : 0 < t) :
    Raw.readX u (t • ξ) (t⁻¹ • η) v = t⁻¹ • Raw.readX u ξ η v := by
  unfold Raw.readX
  dsimp only
  rw [mv_smul, mv_smul, bil_smul₂, ← mv_smul u _ (_ - _), smul_sub, smul_smul, smul_smul]
  congr 3
  field_simp

-- end internal

lemma symC_dil (u : Ten ℝ) (t : ℝ) (ξ : X 4) (v : Ten ℝ) :
    Raw.symC u (t • ξ) v = t • Raw.symC u ξ v := /-impl-/ by
  have h : IsLinearMap ℝ (fun a => Raw.symC u a v) := by polylinear
  exact h.map_smul t ξ

lemma components_dil (ht : 0 < t) : G.components (z.1, t • z.2) = G.components z := /-impl-/ by
  funext u
  rw [components, components, G.cov_dil z ht, n_dil, G.partner_dil z ht, G.axes_dil z ht,
    symC_dil, readX_dil _ _ _ _ ht, smul_smul, smul_smul]
  rw [mul_inv_rev, mul_assoc, inv_mul_cancel₀ ht.ne', mul_one, mul_comm t,
    mul_assoc, mul_inv_cancel₀ ht.ne', mul_one]

lemma split_dil (ht : 0 < t) : G.split (z.1, t • z.2) = G.split z := /-impl-/ by
  rw [split, split, G.components_dil z ht]

end

lemma Good.dil (h : G.Good z) {t : ℝ} (ht : 0 < t) : G.Good (z.1, t • z.2) := /-impl-/ by
  refine ⟨h.metric, h.det, h.time, ?_, ?_⟩
  · rw [n_dil]
    exact mul_pos ht h.cone
  · rw [G.eu_dil z ht]
    exact mul_neg_of_pos_of_neg ht h.euler

lemma Good.merge_dil (h : G.Good z) {t : ℝ} (ht : 0 < t) :
    G.merge (z.1, t • z.2) = G.merge z := /-impl-/ by
  rw [← Matrix.one_mul (G.merge _), ← h.merge_split, Matrix.mul_assoc,
    ← G.split_dil z ht, (h.dil ht).split_merge, Matrix.mul_one]

/-! ## Smooth point formulas -/

section

variable {s : View}

lemma mat_reg (s : View) : CAt ⊤ (fun v : View => (unpack v.1.1 : Mat 4)) s := /-impl-/ by
  polysmooth

lemma inv_reg (hs : good s) : CAt ⊤ (fun v : View => invTen v.1.1) s := /-impl-/ by
  unfold invTen
  have h := (mat_reg s).matInv hs.metric.lorentz.det
  polysmooth

lemma n_reg (s : View) : CAt ⊤ (fun v : View => -v.2 0) s := /-impl-/ by polysmooth

-- begin internal

private lemma j_reg (s : View) : CAt ⊤ (fun v : View => v.1.2.1) s :=
  contDiffAt_fst.snd.fst

private lemma jac_reg (hs : good s) : CAt ⊤ (fun v : View => v.1.2.1.inv) s :=
  (j_reg s).matInv hs.det

private lemma null_reg (s : View) :
    CAt ⊤ (fun v : View => ((unpack v.1.1 : Mat 4), (0 : ℝ), v.2)) s :=
  (mat_reg s).prodMk (contDiffAt_const.prodMk contDiffAt_snd)

-- end internal

lemma ham_ofPoint : OfPoint 1 ham := /-impl-/ by
  refine ⟨rfl, fun {s} hs => ?_, fun {G z} _ _ ht => ?_⟩
  · exact (Ray.ham_reg hs.metric hs.radicand).comp s (null_reg s)
  · rw [Real.rpow_one, G.ham_dil z ht, smul_eq_mul]

lemma cov_ofPoint : OfPoint 1 cov := /-impl-/ by
  refine ⟨rfl, fun {s} hs => ?_, fun {G z} _ _ ht => ?_⟩
  · exact (Ray.cov_reg hs.metric hs.radicand).comp s (null_reg s)
  · rw [Real.rpow_one, G.cov_dil z ht]

lemma eu_ofPoint : OfPoint 1 eu := /-impl-/ by
  refine ⟨rfl, fun {s} hs => ?_, fun {G z} _ _ ht => ?_⟩
  · exact ((jac_reg hs).tp.mv (cov_ofPoint.reg hs)).xtail
  · rw [Real.rpow_one, G.eu_dil z ht]

lemma speed_ofPoint : OfPoint 1 speed := /-impl-/ by
  refine ⟨rfl, fun {s} hs => ?_, fun {G z} _ _ ht => ?_⟩
  · change CAt ⊤ (fun v : View => Raw.mv (invTen v.1.1) (pointFn cov v) 0) s
    have hc := cov_ofPoint.reg hs
    have hi := inv_reg hs
    polysmooth
  · rw [Real.rpow_one, G.speed_dil z ht, smul_eq_mul]

lemma flux_ofPoint : OfPoint (1/2) flux := /-impl-/ by
  refine ⟨rfl, fun {s} hs => ?_, fun {G z} _ _ ht => ?_⟩
  · have hd := hs.metric.lorentz.det
    have h := ((mat_reg s).det.norm ℝ hd).sqrt (abs_ne_zero.mpr hd)
    exact (h.mul (speed_ofPoint.reg hs)).sqrt (mul_pos hs.detRoot hs.speed_pos).ne'
  · rw [← Real.sqrt_eq_rpow, G.flux_dil z ht, smul_eq_mul]

lemma good_near {s : View} (hs : good s) :
    ∀ᶠ v in 𝓝 s, v.1.2.1 0 = dtCov → good v := /-impl-/ by
  have he := (contDiffAt_pi.mp (eu_ofPoint.reg hs) 0).continuousAt
  filter_upwards [(mat_reg s).continuousAt.eventually hs.metric.eventually,
      (j_reg s).det.continuousAt.eventually_ne hs.det,
      (n_reg s).continuousAt.eventually (lt_mem_nhds hs.cone),
      he.eventually (gt_mem_nhds hs.euler)]
    with v hm hd hn he' ht
  exact ⟨hm (unpack_swap _), hd, ht, hn, he'⟩

lemma axes_ofPoint : OfPoint 0 axes := /-impl-/ by
  refine ⟨rfl, fun {s} hs => ?_, fun {G z} _ _ ht => ?_⟩
  · have hθ : CAt ⊤ (fun v : View => v.1.2.2) s := contDiffAt_fst.snd.snd
    have ha := jac_reg hs
    have hneu := ((mat_reg s).pull ha).prodMk (eu_ofPoint.reg hs)
    have hy := (Cyl.screenY_cAt hs.euler_metric hs.euler.ne).comp s hneu
    have hz := (Cyl.screenZ_cAt hs.euler_metric hs.euler.ne).comp s hneu
    apply contDiffAt_pi.mpr
    intro i
    fin_cases i
    · exact ha.mv ((hθ.cos.smul hy).add (hθ.sin.smul hz))
    · exact ha.mv ((hθ.sin.neg.smul hy).add (hθ.cos.smul hz))
  · rw [Real.rpow_zero, one_smul, G.axes_dil z ht]

lemma partner_reg (hs : good s) : CAt ⊤ (pointFn partner) s := /-impl-/ by
  change CAt ⊤ (fun v : View => Raw.partner (invTen v.1.1) (pointFn cov v)
    ((pointFn speed v)⁻¹ • dtCov)) s
  have hi := inv_reg hs
  have hc := cov_ofPoint.reg hs
  have hd := (speed_ofPoint.reg hs).inv hs.speed_pos.ne'
  polysmooth

lemma columns_reg {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {x : E} {k : ℕ∞} {f : E → (κ → ℝ) → ι → ℝ}
    (h : ∀ u, CAt k (fun y => f y u) x) :
    CAt k (fun y => columns (f y)) x := /-impl-/
  contDiffAt_matrix.mpr fun i _ => contDiffAt_pi.mp (h _) i

-- begin internal

private lemma build_reg {c x : View → Four ℝ} {y : View → Two ℝ}
    (hc : CAt ⊤ c s) (hy : CAt ⊤ y s) (hx : CAt ⊤ x s) :
    CAt ⊤ (fun v => BIndex.build (c v) (y v) (x v)) s := by
  apply contDiffAt_pi.mpr
  rintro (i | i | i)
  · exact contDiffAt_pi.mp hc i
  · exact contDiffAt_pi.mp hy i
  · exact contDiffAt_pi.mp hx i

private lemma split_merge_reg (hs : good s) :
    CAt ⊤ (pointFn split) s ∧ CAt ⊤ (pointFn merge) s := by
  have hg : CAt ⊤ (fun v : View => (blank v.1).g 0) s := contDiffAt_fst.fst
  have hi : CAt ⊤ (fun v : View => (blank v.1).inv 0) s := inv_reg hs
  have hc := cov_ofPoint.reg hs
  have ha := axes_ofPoint.reg hs
  have hp := partner_reg hs
  have hn := (n_reg s).inv hs.cone.ne'
  unfold pointFn at hc ha hp ⊢
  constructor
  · refine columns_reg fun u => ?_
    dsimp only [components, n]
    apply build_reg <;> polysmooth
  · refine columns_reg fun u => ?_
    dsimp only [lift, n]
    polysmooth

-- end internal

lemma split_ofPoint : OfPoint 0 split := /-impl-/ by
  refine ⟨rfl, fun hs => (split_merge_reg hs).1, ?_⟩
  intro G z _ t ht
  rw [Real.rpow_zero, one_smul, G.split_dil z ht]

lemma merge_ofPoint : OfPoint 0 merge := /-impl-/ by
  refine ⟨rfl, fun hs => (split_merge_reg hs).2, ?_⟩
  intro G z h t ht
  rw [Real.rpow_zero, one_smul, h.merge_dil ht]

/-- Principal coordinates: smooth point formula, degree one-half. -/
lemma topB_ofPoint : OfPoint (1/2) topB := /-impl-/ by
  refine ⟨rfl, fun {s} hs => ?_, fun {G z} _ _ ht => ?_⟩
  · exact (flux_ofPoint.reg hs).smul (split_ofPoint.reg hs)
  · rw [topB, topB, G.flux_dil z ht, G.split_dil z ht, ← Real.sqrt_eq_rpow, mul_smul]

lemma topLift_ofPoint : OfPoint (-(1/2)) topLift := /-impl-/ by
  refine ⟨rfl, fun {s} hs => ?_, fun {G z} h _ ht => ?_⟩
  · exact ((flux_ofPoint.reg hs).inv hs.flux_pos.ne').smul (merge_ofPoint.reg hs)
  · rw [topLift, topLift, G.flux_dil z ht, h.merge_dil ht,
      Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow, mul_inv, mul_smul]

end

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

-- begin internal

private lemma view_reg (h : CAt 1 G.optic z.1) : CAt 1 G.view z :=
  (h.comp z contDiffAt_fst).prodMk contDiffAt_snd

-- end internal

lemma Reg.dil (h : G.Reg z) {t : ℝ} (ht : 0 < t) : G.Reg (z.1, t • z.2) := /-impl-/
  ⟨h.toGood.dil ht, h.reg, h.row⟩

lemma Reg.eventually (h : G.Reg z) : ∀ᶠ y in 𝓝 z, G.Reg y := /-impl-/ by
  have hg := good_near (good_view.mpr h.toGood)
  filter_upwards [(view_reg h.reg).continuousAt.eventually hg,
    continuousAt_fst.eventually (h.reg.ev (by simp)),
    continuousAt_fst.eventually (eventually_eventually_nhds.mpr h.row)]
    with y hg hr ht
  exact ⟨good_view.mp (hg ht.self_of_nhds), hr, ht⟩

lemma OfPoint.cAt_one {w : ℝ} {f : Glass → Z4 → E}
    (hf : OfPoint w f) (h : G.Reg z) : CAt 1 (f G) z := /-impl-/ by
  have he : f G = pointFn f ∘ G.view := funext fun _ => hf.raw
  rw [he]
  exact ((hf.reg (good_view.mpr h.toGood)).lower le_top).comp z (view_reg h.reg)

/-! ## Slice Hamilton equations -/

/-- Open conditions (e.g. no time-row condition). -/
structure Clear (G : Glass) (z : Z4) : Prop where
  reg : CAt 1 G.optic z.1
  metric : Temporal (tensor G.g z.1)
  freq : z.2 ≠ 0

lemma Reg.clear (h : G.Reg z) : G.Clear z := /-impl-/
  ⟨h.reg, h.metric, h.freq_ne⟩

namespace Clear

variable (h : G.Clear z)
include h

lemma g_reg : CAt 1 G.g z.1 := /-impl-/ h.reg.fst

lemma temporal : TemporalAt 1 (tensor G.g) z.1 := /-impl-/
  TemporalAt.of_symm h.g_reg.tensor h.metric (.of_forall (tensor_symm _))

lemma eventually : ∀ᶠ y in 𝓝 z, G.Clear y := /-impl-/ by
  filter_upwards [continuousAt_fst.eventually (h.reg.ev (by simp)),
    continuousAt_fst.eventually h.temporal.eventually_temporal,
    continuousAt_snd.eventually_ne h.freq]
    with y hy hg hz
  exact ⟨hy, hg, hz⟩

lemma rad : 0 < Ray.radicand (tensor G.g z.1) 0 z.2 := /-impl-/
  (Ray.radicand_zero_pos h.metric).mpr h.freq

lemma ham_diff : DifferentiableAt ℝ G.ham z := /-impl-/ by
  have hr : CAt 1 (fun y : Z4 => (tensor G.g y.1, (0 : ℝ), y.2)) z :=
    (h.temporal.smooth.comp z contDiffAt_fst).prodMk (contDiffAt_const.prodMk contDiffAt_snd)
  exact ((Ray.ham_reg h.metric h.rad).diff le_top).comp z (hr.diff le_rfl)

lemma pd_freq (i : Fin 3) :
    pd (.inr i) G.ham z =
      (G.speed z)⁻¹ * Raw.mv (G.inv z.1) (G.cov z) i.succ := /-impl-/ by
  rw [pd_inr i (x := z.2) (y := z.1) h.ham_diff]
  change fderiv ℝ (Ray.ham (tensor G.g z.1) 0) z.2 (Pi.single i 1) = _
  rw [Ray.speed_is_gradient h.metric h.rad, dotProduct_single_one,
      Ray.speed, Ray.clock_eq h.metric, vel_eq]
  rfl

lemma pd_force (i : Fin 4) :
    pd (.inl i) G.ham z =
      -((G.speed z)⁻¹ * Raw.freqDrift (G.inv z.1) (grad4 G.g z.1) (G.cov z) i) := /-impl-/ by
  rw [pd_inl i (x := z.1) (y := z.2) h.ham_diff]
  have hi := h.temporal.smooth.diff le_rfl
  have hc := pd_chain (x := z.1) (f := fun y => (tensor G.g y, (0 : ℝ), z.2)) i
    ((Ray.ham_reg h.metric h.rad).diff le_top)
    (hi.prodMk (differentiableAt_const ((0 : ℝ), z.2)))
  rw [pd_prod i hi (differentiableAt_const _), pd_const, pd_tensor] at hc
  refine hc.trans ((Ray.fderiv_ham h.metric h.rad (tensor_symm _ _) 0 0).trans ?_)
  rw [dotProduct_zero, Ray.delta, Ray.clock_eq h.metric, vel_eq,
      Raw.freqDrift, bil_eq, tensor, grad4, speed, half, map_div₀, map_one, map_ofNat]
  ring

lemma path_pd (i : Fin 3) : (G.path z).1 i.succ = pd (.inr i) G.ham z := /-impl-/
  pd_spacePhase (.inr i) h.ham_diff

lemma path_snd_pd (i : Fin 3) : (G.path z).2 i = -pd (.inl i.succ) G.ham z := /-impl-/
  congrArg Neg.neg (pd_spacePhase (.inl i) h.ham_diff)

/-- Ray velocity in terms of the raw frequency drift. -/
lemma path_eq :
    G.path z = ((G.speed z)⁻¹ • Raw.mv (G.inv z.1) (G.cov z),
      (G.speed z)⁻¹ • X.tail (Raw.freqDrift (G.inv z.1) (grad4 G.g z.1) (G.cov z))) := /-impl-/ by
  apply Prod.ext
  · funext i
    induction i using Fin.cases with
    | zero =>
      have hp := Ray.vel_pos h.metric h.rad
      rw [vel_eq] at hp
      exact (inv_mul_cancel₀ hp.ne').symm
    | succ i => rw [h.path_pd, h.pd_freq]; rfl
  · funext i
    rw [h.path_snd_pd, h.pd_force, neg_neg]
    rfl

lemma D_ham : G.D G.ham z = pd (.inl 0) G.ham z := /-impl-/ by
  rw [D, fderiv_eq_sum, Fintype.sum_sum_type]
  change (∑ i, (G.path z).1 i * pd (.inl i) G.ham z) +
    (∑ i, (G.path z).2 i * pd (.inr i) G.ham z) = _
  rw [Fin.sum_univ_succ, show (G.path z).1 0 = 1 from rfl,
    one_mul, add_assoc, ← Finset.sum_add_distrib]
  simp [h.path_pd, h.path_snd_pd, mul_comm]

end Clear

lemma Reg.path_fst (h : G.Reg z) :
    (G.path z).1 = (G.speed z)⁻¹ • Raw.mv (G.inv z.1) (G.cov z) := /-impl-/ by
  rw [h.clear.path_eq]

/-- Spacetime momentum along ray. -/
lemma Reg.D_cov (h : G.Reg z) :
    G.D G.cov z =
      (G.speed z)⁻¹ • Raw.freqDrift (G.inv z.1) (grad4 G.g z.1) (G.cov z) := /-impl-/ by
  have hp := hasDerivAt_affine z (G.path z) 0
  have he : G.D G.cov z = X.cons (-G.D G.ham z) (G.path z).2 :=
    (((cov_ofPoint.cAt_one h).diff le_rfl).along_line (G.path z)).unique
      ((h.clear.ham_diff.along_line (G.path z)).neg.xcons hp.snd_val)
  rw [he, h.clear.D_ham, h.clear.pd_force, neg_neg, h.clear.path_eq]
  funext i; exact Fin.cases rfl (fun _ => rfl) i

lemma path_dil (G : Glass) (z : Z4) {t : ℝ} (ht : 0 < t) :
    G.path (z.1, t • z.2) = ((G.path z).1, t • (G.path z).2) := /-impl-/ by
  unfold path
  have hr := Ray.rhs_dil (tensor G.g) ht (z.1 0) (X.tail z.1, z.2)
  simp only [Ray.dil] at hr
  dsimp only
  rw [hr]

/-! ## Local realization of jets -/

lemma grad_optic_fst (h : CAt 1 G.optic z.1) (i : Fin 4) :
    (grad4 G.optic z.1 i).1 = grad4 G.g z.1 i := /-impl-/
  (pd_clm i (.fst ..) (h.diff le_rfl)).symm

-- begin internal

private lemma localJet_optic (s : FilmJet) :
    (localJet s).optic = fun x => s.1.1 + ∑ i, x i • s.2.1 i := rfl

-- end internal

lemma localJet_view (s : FilmJet) : (localJet s).view (0, s.1.2) = s.1 := /-impl-/ by
  simp [view, localJet_optic]

lemma localJet_reg (s : FilmJet) : CAt 1 (localJet s).optic 0 := /-impl-/ by
  rw [localJet_optic]
  unfold CAt
  fun_prop

lemma localJet_jet (s : FilmJet) : (localJet s).jet (0, s.1.2) = s := /-impl-/ by
  rw [jet, localJet_view]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  funext i
  have hd := ((localJet_reg s).diff le_rfl).along_line (Pi.single i 1)
  apply hd.unique
  apply (hasDerivAt_affine s.1.1 (s.2.1 i) 0).congr_of_eventuallyEq
  exact .of_forall fun t => by simp [localJet_optic, Pi.single_apply]

lemma point_jet {w : ℝ} {f : Glass → Z4 → E} (hf : OfPoint w f) (s : FilmJet) :
    jetFn f s = pointFn f s.1 := /-impl-/ by
  rw [jetFn, hf.raw, localJet_view]

lemma clear_near {s : View} (hs : good s) :
    ∀ᶠ v in 𝓝 s, ∀ (G : Glass) (z : Z4), G.view z = v → CAt 1 G.optic z.1 → G.Clear z := /-impl-/ by
  filter_upwards [(mat_reg s).continuousAt.eventually hs.metric.eventually,
    continuousAt_snd.eventually_ne hs.freq_ne]
    with v hm hn G z he hr
  subst v
  exact ⟨hr, hm (unpack_swap _), hn⟩

/-- To prove the jet formula, give a model m and check on Clear jets
with point data near good view. "Clear" has no time-row constraint,
so this identifies m with the canonical jet formula even as germs,
by testing on the sample glasses `localJet`. -/
lemma OfJet.of_model {w : ℝ} {f : Glass → Z4 → E} (m : FilmJet → E)
    (he : ∀ s : View, good s → ∀ᶠ v in 𝓝 s, ∀ (G : Glass) (z : Z4),
      G.view z = v → G.Clear z → f G z = m (G.jet z))
    (hr : ∀ s : FilmJet, good s.1 → CAt ⊤ m s)
    (hl : ∀ s : View, good s → IsLinearMap ℝ (fun d => m (s, d)))
    (hd : ∀ (G : Glass) (z : Z4), G.Reg z → ∀ {t : ℝ}, 0 < t →
      f G (z.1, t • z.2) = (t ^ w) • f G z) :
    OfJet w f := /-impl-/ by
  have hj {s : FilmJet} (hs : good s.1) : jetFn f =ᶠ[𝓝 s] m := by
    filter_upwards [continuousAt_fst.eventually (he _ hs),
      continuousAt_fst.eventually (clear_near hs)] with v hv hc
    rw [jetFn, hv _ _ (localJet_view v) (hc _ _ (localJet_view v) (localJet_reg v)), localJet_jet]
  have hj' {s : FilmJet} (hs : good s.1) := (hj hs).self_of_nhds
  constructor
  · intro G z h
    rw [hj' (show good (G.jet z).1 from good_view.mpr h.toGood)]
    exact (he _ (good_view.mpr h.toGood)).self_of_nhds G z rfl h.clear
  · intro s hs; exact (hr s hs).congr_of_eventuallyEq (hj hs)
  · intro s hs
    have he' : (fun d => jetFn f (s, d)) = fun d => m (s, d) := funext fun d => hj' hs
    rw [he']; exact hl s hs
  · exact fun {G z} => hd G z

/-! ## Velocity, frequency force -/

/-- Base velocity from the point data. -/
@[expose] def baseVel (G : Glass) (z : Z4) : X 4 :=
  (G.speed z)⁻¹ • Raw.mv (G.inv z.1) (G.cov z)

lemma baseVel_ofPoint : OfPoint 0 baseVel := /-impl-/ by
  refine ⟨rfl, fun {s} hs => ?_, fun {G z} _ _ ht => ?_⟩
  · have hc := cov_ofPoint.reg hs
    have hi := inv_reg hs
    change CAt ⊤ (fun v : View =>
      (pointFn speed v)⁻¹ • Raw.mv (invTen v.1.1) (pointFn cov v)) s
    apply ((speed_ofPoint.reg hs).inv hs.speed_pos.ne').smul
    change CAt ⊤ _ s
    polysmooth
  · rw [Real.rpow_zero, one_smul, baseVel, baseVel, G.speed_dil z ht, G.cov_dil z ht,
      mv_smul, smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ ht.ne', mul_one]

lemma Clear.path_fst (h : G.Clear z) : (G.path z).1 = pointFn baseVel (G.view z) := /-impl-/ by
  rw [h.path_eq]
  rfl

-- begin internal

private def force (s : FilmJet) : X 3 :=
  (pointFn speed s.1)⁻¹ • (fun j => Raw.freqDrift (invTen s.1.1.1)
    (fun i => (s.2.1 i).1) (pointFn cov s.1) j.succ)

private lemma Clear.force_eq (h : G.Clear z) : (G.path z).2 = force (G.jet z) := by
  rw [h.path_eq, force, jet]
  simp only [grad_optic_fst h.reg]
  rfl

-- Atoms for smoothness calculations on View × (first-order data).

private lemma drift_data (s : View × E) (hs : good s.1) :
    CAt ⊤ (fun v => invTen v.1.1.1) s ∧
    CAt ⊤ (fun v => pointFn cov v.1) s ∧
    CAt ⊤ (fun v => pointFn speed v.1) s ∧
    CAt ⊤ (fun v => (pointFn speed v.1)⁻¹) s :=
  have h := (speed_ofPoint.reg hs).comp s contDiffAt_fst
  ⟨(inv_reg hs).comp s contDiffAt_fst, (cov_ofPoint.reg hs).comp s contDiffAt_fst, h,
    h.inv hs.speed_pos.ne'⟩

private lemma force_reg (s : FilmJet) (hs : good s.1) : CAt ⊤ force s := by
  obtain ⟨hi, hc, hv, hv'⟩ := drift_data s hs
  unfold force
  polysmooth

private lemma force_linear (s : View) : IsLinearMap ℝ (fun d => force (s, d)) := by
  dsimp only [force]
  polylinear

-- end internal

lemma path_snd_ofJet : OfJet 1 (fun G z => (G.path z).2) := /-impl-/ by
  refine OfJet.of_model force ?_ force_reg (fun s _ => force_linear s) ?_
  · exact fun _ _ => .of_forall fun _ _ _ _ h => h.force_eq
  · intro G z h t ht
    rw [G.path_dil z ht, Real.rpow_one]

/-! ## Differentiating point functions -/

variable {w : ℝ} {f : Glass → Z4 → E}

lemma OfPoint.fderiv_eq (hf : OfPoint w f) (h : G.Clear z)
    (hd : DifferentiableAt ℝ (pointFn f) (G.view z)) (d : Z4) :
    fderiv ℝ (f G) z d =
      fderiv ℝ (pointFn f) (G.view z) (fderiv ℝ G.optic z.1 d.1, d.2) := /-impl-/ by
  have hg := h.reg.diff le_rfl
  have hv := (hg.hasFDerivAt.comp z hasFDerivAt_fst).prodMk hasFDerivAt_snd
  have he : f G = pointFn f ∘ G.view := funext fun _ => hf.raw
  rw [he, (hd.hasFDerivAt.comp z hv).fderiv]
  rfl

lemma OfPoint.fderiv_dil (hf : OfPoint w f) (h : G.Reg z) {t : ℝ} (ht : 0 < t) (d : Z4) :
    fderiv ℝ (f G) (z.1, t • z.2) (d.1, t • d.2) = (t ^ w) • fderiv ℝ (f G) z d := /-impl-/
  fderiv_rescale_snd ht.ne' (h.eventually.mono fun _ hy => hf.dil hy.toGood ht) d

/-- Transport of point-based quantities: chain through the optic and
the velocity; frequency-force term linear in the first-order data. -/
lemma OfPoint.D_ofJet (hf : OfPoint w f) : OfJet w (fun G => G.D (f G)) := /-impl-/ by
  refine OfJet.of_model
    (fun s => fderiv ℝ (pointFn f) s.1
      ((∑ i, pointFn baseVel s.1 i • s.2.1 i), force s)) ?_ ?_ ?_ ?_
  · intro s hs
    filter_upwards [((hf.reg hs).lower (l := 1) le_top).ev (by simp)]
      with v hv G z hv' h
    subst v
    rw [D, hf.fderiv_eq h (hv.diff le_rfl), h.path_fst, h.force_eq,
      fderiv_eq_sum G.optic]
    rfl
  · intro s hs
    refine (((hf.reg hs).fderiv_c le_top).comp s contDiffAt_fst).clm_apply
      ((ContDiffAt.sum ?_).prodMk (force_reg s hs))
    intro i _
    exact ((contDiffAt_pi.mp (baseVel_ofPoint.reg hs) i).comp s contDiffAt_fst).smul
      (contDiffAt_pi.mp contDiffAt_snd.fst i)
  · intro s hs
    dsimp only
    constructor
    · intro a b
      simp only [Prod.fst_add, Pi.add_apply, smul_add, Finset.sum_add_distrib]
      rw [(force_linear s).map_add, ← map_add]
      rfl
    · intro t a
      rw [(force_linear s).map_smul, ← map_smul]
      simp only [Prod.smul_fst, Pi.smul_apply, smul_comm _ t, ← Finset.smul_sum]
      rfl
  · intro G z h t ht
    rw [D, G.path_dil z ht, hf.fderiv_dil h ht, D]

-- begin internal

private lemma vel_i (i : Fin 3) : OfPoint 0 (fun G z => G.baseVel z i.succ) := by
  refine ⟨rfl, fun hs => contDiffAt_pi.mp (baseVel_ofPoint.reg hs) i.succ, ?_⟩
  intro G z h t ht
  exact congrFun (baseVel_ofPoint.dil h ht) i.succ

private lemma Clear.div_eq (h : G.Clear z) :
    G.div z = ∑ i : Fin 3, pd (.inl i.succ) (fun y => G.baseVel y i.succ) z := by
  apply Finset.sum_congr rfl
  intro i _
  apply pd_congr
  exact h.eventually.mono fun _ hy => hy.pd_freq i

private lemma vel_dil (h : G.Reg z) (i : Fin 3) {t : ℝ} (ht : 0 < t) :
    pd (.inl i.succ) (fun y => G.baseVel y i.succ) (z.1, t • z.2) =
      pd (.inl i.succ) (fun y => G.baseVel y i.succ) z := by
  simpa only [smul_zero, Real.rpow_zero, one_smul] using!
    (vel_i i).fderiv_dil h ht (axis (X 4) i.succ, 0)

-- end internal

/-- Divergence factors similarly: take spatial derivatives of the base velocity. -/
lemma div_ofJet : OfJet 0 div := /-impl-/ by
  let V (i : Fin 3) := pointFn (fun G z => G.baseVel z i.succ)
  refine OfJet.of_model (fun s => ∑ i, fderiv ℝ (V i) s.1 (s.2.1 i.succ, 0)) ?_ ?_ ?_ ?_
  · intro s hs
    have hv : ∀ᶠ v in 𝓝 s, ∀ i, CAt 1 (V i) v :=
      eventually_all.mpr fun i => (((vel_i i).reg hs).lower le_top).ev (by simp)
    filter_upwards [hv] with v hv G z hv' h
    subst v
    rw [h.div_eq]
    exact Finset.sum_congr rfl (fun i _ => (vel_i i).fderiv_eq h ((hv i).diff le_rfl)
      (axis (X 4) i.succ, 0))
  · intro s hs
    refine ContDiffAt.sum fun i _ => ?_
    exact ((((vel_i i).reg hs).fderiv_c le_top).comp s contDiffAt_fst).clm_apply
      ((contDiffAt_pi.mp contDiffAt_snd.fst i.succ).prodMk contDiffAt_const)
  · intro s hs
    constructor
    · intro a b
      simp only [← Finset.sum_add_distrib, ← map_add, Prod.mk_add_mk, add_zero]
      rfl
    · intro t a
      simp only [Finset.smul_sum, ← map_smul, Prod.smul_mk, smul_zero]
      rfl
  · intro G z h t ht
    rw [(h.dil ht).clear.div_eq, h.clear.div_eq, Real.rpow_zero, one_smul]
    exact Finset.sum_congr rfl fun i _ => vel_dil h i ht

/-! ## Combining jet quantities -/

lemma OfJet.pair {g : Glass → Z4 → F} (hf : OfJet w f) (hg : OfJet w g) :
    OfJet w (fun G z => (f G z, g G z)) := /-impl-/ by
  exact {
    eq h := Prod.ext (hf.eq h) (hg.eq h)
    reg hs := (hf.reg hs).prodMk (hg.reg hs)
    linear hs := (((hf.linear hs).mk' _).prod ((hg.linear hs).mk' _)).isLinear
    dil h _ ht := Prod.ext (hf.dil h ht) (hg.dil h ht)
  }

/-- Combine via a smooth formula indexed by the view, linear in the jet. -/
lemma OfJet.post {g : Glass → Z4 → F} (hf : OfJet w f) (p : View × E → F)
    (he : ∀ G z, g G z = p (G.view z, f G z))
    (hr : ∀ s, good s.1 → CAt ⊤ p s)
    (hl : ∀ v, good v → IsLinearMap ℝ (fun x => p (v, x)))
    (hd : ∀ (G : Glass) (z : Z4), G.Reg z → ∀ {t : ℝ}, 0 < t →
      g G (z.1, t • z.2) = g G z) :
    OfJet 0 g := /-impl-/ by
  have hj : jetFn g = fun s => p (s.1, jetFn f s) := by
    funext s; rw [jetFn, he, localJet_view]; rfl
  constructor
  · intro G z h
    rw [hj, he, hf.eq h]; rfl
  · intro s hs
    rw [hj]
    exact (hr _ hs).comp s (contDiffAt_fst.prodMk (hf.reg hs))
  · intro v hv
    rw [hj]
    exact (((hl v hv).mk' _).comp ((hf.linear hv).mk' _)).isLinear
  · intro G z h t ht
    rw [hd G z h ht, Real.rpow_zero, one_smul]

lemma OfJet.dil₀ (hf : OfJet 0 f) (h : G.Reg z) {t : ℝ} (ht : 0 < t) :
    f G (z.1, t • z.2) = f G z := /-impl-/ by
  rw [hf.dil h ht, Real.rpow_zero, one_smul]

lemma OfJet.map_linear [FiniteDimensional ℝ E] (hf : OfJet 0 f)
    (L : E → F) (hl : IsLinearMap ℝ L) :
    OfJet 0 (fun G z => L (f G z)) := /-impl-/ by
  refine hf.post (fun s => L s.2) (fun _ _ => rfl) ?_ (fun _ _ => hl) ?_
  · intro s _
    exact (hl.mk' _).toContinuousLinearMap.contDiff.contDiffAt.comp s contDiffAt_snd
  · intro G z h t ht
    rw [hf.dil₀ h ht]

/-! ## Jet formulas through the generator -/

lemma gain_ofJet : OfJet 0 gain := /-impl-/ by
  refine OfJet.of_model (fun s => -(Raw.z s.2.2 ⬝ᵥ pointFn baseVel s.1)) ?_ ?_ ?_ ?_
  · exact fun _ _ => .of_forall fun _ _ _ _ h => by rw [gain, h.path_fst]; rfl
  · intro s hs
    have hv : CAt ⊤ (fun y : FilmJet => pointFn baseVel y.1) s :=
      (baseVel_ofPoint.reg hs).comp s contDiffAt_fst
    polysmooth
  · intro s _
    dsimp only
    polylinear
  · intro G z _ t ht
    rw [Real.rpow_zero, one_smul, gain, G.path_dil z ht]; rfl

-- begin internal

private abbrev Input := Four (Ten ℝ) × Aux ℝ

private def input (G : Glass) (z : Z4) : Input := (grad4 G.g z.1, G.fr.a z.1)

private lemma input_ofJet : OfJet 0 input := by
  refine OfJet.of_model (fun s => (fun i => (s.2.1 i).1, s.2.2)) ?_ ?_ ?_ ?_
  · exact fun _ _ => .of_forall fun _ _ _ _ h =>
      Prod.ext (funext fun i => (grad_optic_fst h.reg i).symm) rfl
  · intro s _
    exact (contDiffAt_pi.mpr fun i => (contDiffAt_pi.mp contDiffAt_snd.fst i).fst).prodMk
      contDiffAt_snd.snd
  · intro s _
    constructor <;> intros <;> rfl
  · intro G z _ t _
    rw [Real.rpow_zero, one_smul]; rfl

-- end internal

lemma spin_ofJet : OfJet 0 spin := /-impl-/ by
  refine (input_ofJet.pair axes_ofPoint.D_ofJet).post (fun s =>
    Raw.spin s.1.1.1 (invTen s.1.1.1) s.2.1.1 (pointFn cov s.1)
      (pointFn axes s.1) (pointFn speed s.1 • s.2.2) / pointFn speed s.1)
    (fun _ _ => rfl) ?_ ?_ ?_
  · intro s hs
    have ha : CAt ⊤ (fun v => pointFn axes v.1) s := (axes_ofPoint.reg hs).comp s contDiffAt_fst
    obtain ⟨hi, hc, hv, hv'⟩ := drift_data s hs
    simp only [div_eq_mul_inv]
    polysmooth
  · intro v _
    simp only [div_eq_mul_inv]
    polylinear
  · intro G z h t ht
    rw [spin, spin, G.cov_dil z ht, G.axes_dil z ht, G.speed_dil z ht,
      axes_ofPoint.D_ofJet.dil₀ h ht, mul_smul, spin_smul, mul_div_mul_left _ _ ht.ne']

-- begin internal

private lemma linear_matrix {ι κ : Type} {A : E → Matrix ι κ ℝ}
    (h : ∀ i j, IsLinearMap ℝ (fun x => A x i j)) : IsLinearMap ℝ A :=
  PolyRel.lin_pi (fun i => PolyRel.lin_pi (h i))

private lemma drift_columns_freq (g u : Ten ℝ) (p : Four (Ten ℝ)) (a : Aux ℝ) :
    IsLinearMap ℝ (fun ξ => columns (Raw.eDrift g u p a ξ)) := by
  refine linear_matrix fun i j => ?_
  simp only [columns, Matrix.of_apply]
  polylinear

-- end internal

lemma drift_ofJet : OfJet 0 drift := /-impl-/ by
  refine input_ofJet.post (fun s => (pointFn speed s.1)⁻¹ • columns
    (Raw.eDrift s.1.1.1 (invTen s.1.1.1) s.2.1 s.2.2 (pointFn cov s.1)))
    (fun _ _ => rfl) ?_ ?_ ?_
  · intro s hs
    obtain ⟨hi, hc, hv, hv'⟩ := drift_data s hs
    refine hv'.smul (columns_reg fun u => ?_)
    polysmooth
  · intro v _
    refine linear_matrix fun i j => ?_
    simp only [Matrix.smul_apply, columns, Matrix.of_apply]
    polylinear
  · intro G z h t ht
    rw [drift, drift, G.speed_dil z ht, G.cov_dil z ht, (drift_columns_freq ..).map_smul,
      smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ ht.ne', mul_one]

/-- Formula through first jets for the full matrix. Combined with the block
identities below this also gives such formulas for all diagonal blocks (on Reg). -/
lemma turn_ofJet : OfJet 0 turn := /-impl-/ by
  refine ((gain_ofJet.pair drift_ofJet).pair split_ofPoint.D_ofJet).post
    (fun s => s.2.1.1 • 1 + (pointFn split s.1 * s.2.1.2 + s.2.2) * pointFn merge s.1)
    (fun _ _ => rfl) ?_ ?_ ?_
  · intro s hs
    have hS : CAt ⊤ (fun v => pointFn split v.1) s := (split_ofPoint.reg hs).comp s contDiffAt_fst
    have hM : CAt ⊤ (fun v => pointFn merge v.1) s := (merge_ofPoint.reg hs).comp s contDiffAt_fst
    exact (contDiffAt_snd.fst.fst.smul contDiffAt_const).add
      (((hS.matrix_mul_vc contDiffAt_snd.fst.snd).add contDiffAt_snd.snd).matrix_mul_vc hM)
  · intro v _
    refine linear_matrix fun i j => ?_
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply]
    polylinear
  · intro G z h t ht
    rw [turn, turn, gain_ofJet.dil₀ h ht, drift_ofJet.dil₀ h ht, split_ofPoint.D_ofJet.dil₀ h ht,
      h.merge_dil ht, G.split_dil z ht]

lemma turnLeft_ofJet : OfJet 0 turnLeft := /-impl-/ by
  refine (turn_ofJet.pair div_ofJet).map_linear (fun s => s.1 - (s.2 / 2) • 1) ?_
  refine linear_matrix fun i j => ?_
  simp only [div_eq_mul_inv, Matrix.sub_apply, Matrix.smul_apply]
  polylinear

end

/-! ## Transport and flux term -/

open scoped _root_.Matrix

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {t : ℝ} {q : ℝ → Z4}

-- begin internal
-- We compute along curves with prescribed tangent at zero.

private lemma exists_line (a b : E) :
    ∃ v : ℝ → E, v 0 = a ∧ HasDerivAt v b 0 :=
  ⟨_, by simp, hasDerivAt_affine a b 0⟩

-- end internal

lemma Good.cov_ne (h : G.Good z) : G.cov z ≠ 0 := /-impl-/ by
  intro he
  apply h.freq_ne
  simpa only [cov, Ray.cov, X.tail_cons] using! congrArg X.tail he

lemma OfPoint.hasDeriv {w : ℝ} {f : Glass → Z4 → E} (hf : OfPoint w f)
    (h : G.Reg (q t)) (hq : HasDerivAt q (G.path (q t)) t) :
    HasDerivAt (fun s => f G (q s)) (G.D (f G) (q t)) t := /-impl-/
  ((hf.cAt_one h).diff le_rfl).along_path hq rfl

-- begin internal

private lemma Good.logFlux (h : G.Good z) :
    Real.log (fluxFactor (G.g z.1) (G.cov z)) = 2 * Real.log (G.flux z) := by
  have he : G.flux z = Real.sqrt (fluxFactor (G.g z.1) (G.cov z)) := by
    change _ = Real.sqrt (_ * |G.speed z|)
    rw [abs_of_pos h.speed_pos]; rfl
  rw [he, Real.log_sqrt (fluxFactor_pos h.metric h.cov_ne h.quad).le]
  ring

-- Two ways to compute a log-flux derivative along a curve tangent to the Hamilton flow.

private lemma Reg.gainRate (h : G.Reg z) :
    G.fr.gainRate G.g z.1 (G.cov z) = G.gain z - G.D G.flux z / G.flux z := by
  obtain ⟨q, rfl, hq⟩ := exists_line z (G.path z)
  let p (s : ℝ) := ((q s).1, G.cov (q s))
  let F (x : X 4 × X 4) := Real.log (fluxFactor (G.g x.1) x.2)
  let v := (G.speed (q 0))⁻¹ •
    (Raw.mv (G.inv (q 0).1) (G.cov (q 0)),
      Raw.freqDrift (G.inv (q 0).1) (grad4 G.g (q 0).1) (G.cov (q 0)))
  have hp : HasDerivAt p v 0 := by
    have hp := hq.fst_val.prodMk (cov_ofPoint.hasDeriv h hq)
    rw [h.path_fst, h.D_cov] at hp
    exact hp
  have hfg : CAt 1 (fun x : X 4 × X 4 => (G.g x.1, x.2)) (p 0) :=
    (h.clear.g_reg.comp (p 0) contDiffAt_fst).prodMk contDiffAt_snd
  have hf : DifferentiableAt ℝ F (p 0) :=
    (((fluxFactor_smooth h.metric h.cov_ne h.quad).diff le_top).comp
      (g := Function.uncurry fluxFactor) (p 0) (hfg.diff le_rfl)).log
        (fluxFactor_pos h.metric h.cov_ne h.quad).ne'
  have he : F ∘ p =ᶠ[𝓝 0] fun s => 2 * Real.log (G.flux (q s)) :=
    (hq.continuousAt.eventually h.eventually).mono fun _ hs => hs.toGood.logFlux
  have ha := hf.hasFDerivAt.comp_hasDerivAt 0 hp
  have hb := (((flux_ofPoint.hasDeriv h hq).log h.flux_pos.ne').const_mul 2).congr_of_eventuallyEq
    he
  have heq := ha.unique hb
  change -(Raw.z (G.fr.a _) ⬝ᵥ v.1) - fderiv ℝ F (p 0) v / 2 = _
  rw [heq, gain, show v.1 = (G.path (q 0)).1 from h.path_fst.symm]
  ring

-- end internal

lemma drift_mul (G : Glass) (z : Z4) (u : Ten ℝ) :
    G.drift z *ᵥ u = (G.speed z)⁻¹ • Raw.eDrift (G.g z.1) (G.inv z.1)
      (grad4 G.g z.1) (G.fr.a z.1) (G.cov z) u := /-impl-/ by
  rw [drift, Matrix.smul_mulVec, columns_mulVec]
  polylinear

lemma Reg.gen (h : G.Reg z) :
    Wave.gen (G.fr.eWave G.g) z.1 (G.cov z) =
      G.drift z + (G.gain z - G.D G.flux z / G.flux z) • 1 := /-impl-/ by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, drift_mul, ← h.gainRate]
  exact G.fr.gen_eWave h.clear.g_reg h.metric h.cov_ne h.quad _

lemma Good.turn_split (h : G.Good z) :
    G.turn z * G.split z =
      G.gain z • G.split z + (G.split z * G.drift z + G.D G.split z) := /-impl-/ by
  rw [turn, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_assoc, h.merge_split, Matrix.mul_one]

lemma Reg.D_topB (h : G.Reg z) :
    G.D G.topB z = G.flux z • G.D G.split z + G.D G.flux z • G.split z := /-impl-/ by
  unfold D topB
  rw [fderiv_fun_smul ((flux_ofPoint.cAt_one h).diff le_rfl)
    ((split_ofPoint.cAt_one h).diff le_rfl)]
  rfl

/-- Generator after the coordinate change: the D-log-flux terms have canceled. -/
lemma Reg.turn_mul (h : G.Reg z) :
    G.turn z * G.topB z =
      G.D G.topB z + G.topB z * Wave.gen (G.fr.eWave G.g) z.1 (G.cov z) := /-impl-/ by
  rw [h.D_topB, topB, h.gen, Matrix.mul_smul, h.turn_split, Matrix.smul_mul,
      Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one]
  simp only [smul_add, smul_smul]
  rw [mul_sub, mul_div_cancel₀ _ h.flux_pos.ne', sub_smul]
  abel

/-! ## Derivatives along the ray -/

-- begin internal

private lemma deriv_proj {ι κ : Type} (f : ι → κ)
    {v : ℝ → κ → ℝ} {v' : κ → ℝ} (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s => v s ∘ f) (v' ∘ f) t :=
  hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mp hv (f i)

-- end internal

section
variable (h : G.Reg (q t)) (hq : HasDerivAt q (G.path (q t)) t)
include h hq

-- begin internal

private lemma ham_at : HamAt univ t (fun s => G.g (q s).1) (fun s => G.cov (q s))
    (grad4 G.g (q t).1) (G.speed (q t))⁻¹ := by
  refine ⟨h.metric.lorentz.det, h.cov_ne, h.quad, ?_, ?_⟩
  · have hd := (h.clear.g_reg.diff le_rfl).along_path hq.fst_val rfl
    rw [h.path_fst, map_smul, fderiv_eq_sum] at hd
    exact hd.hasDerivWithinAt
  · rw [zero_smul, add_zero]
    have hd := cov_ofPoint.hasDeriv h hq
    rw [h.D_cov] at hd
    exact hd.hasDerivWithinAt

omit h in
private lemma deriv_n : HasDerivAt (fun s => n (q s)) (G.D n (q t)) t := by
  have hr : DifferentiableAt ℝ n (q t) := by unfold n; fun_prop
  exact hr.along_path hq rfl

-- end internal

/-- `split` picks up the same generator from the transport with the flux scalar omitted. -/
lemma Reg.transport {a : ℝ → Ten ℝ}
    (da : HasDerivAt a (G.drift (q t) *ᵥ a t + G.gain (q t) • a t) t) :
    HasDerivAt (fun s => G.split (q s) *ᵥ a s)
      (G.turn (q t) *ᵥ (G.split (q t) *ᵥ a t)) t := /-impl-/ by
  rw [Matrix.mulVec_mulVec, h.turn_split, Matrix.add_mulVec, Matrix.add_mulVec]
  have hd := (split_ofPoint.hasDeriv h hq).mulVec da
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_smul] at hd
  rw [Matrix.smul_mulVec, add_comm, add_comm (_ *ᵥ a t) (_ *ᵥ a t), add_assoc]
  exact hd

end

/-! ## Constraint and physical blocks -/

lemma Good.scaled_c (h : G.Good z) (a : Ten ℝ) :
    Raw.symC (G.inv z.1) (G.cov z) a =
      n z • ((G.split z *ᵥ a) ∘ BIndex.c) := /-impl-/ by
  rw [split_mulVec, components_c, smul_inv_smul₀ h.cone.ne']

lemma cDrift_linear (g u : Ten ℝ) (a : Aux ℝ) (w ξ : X 4) :
    IsLinearMap ℝ (Raw.cDrift g u a w ξ) := /-impl-/ by polylinear

lemma xDrift_linear (u : Ten ℝ) (a : Aux ℝ) (w ξ : X 4) :
    IsLinearMap ℝ (Raw.xDrift u a w ξ) := /-impl-/ by polylinear

lemma turnC_mul (G : Glass) (z : Z4) (c : X 4) :
    G.turnC z *ᵥ c = (G.gain z - G.nRate z) • c +
      (G.speed z)⁻¹ • Raw.cDrift (G.g z.1) (G.inv z.1)
        (G.fr.a z.1) (G.fr.C G.g z.1) (G.cov z) c := /-impl-/ by
  rw [turnC, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, columns_mulVec (cDrift_linear ..)]

lemma turnX_mul (G : Glass) (z : Z4) (x : X 4) :
    G.turnX z *ᵥ x = (G.gain z + G.nRate z) • x +
      (G.speed z)⁻¹ • Raw.xDrift (G.inv z.1)
        (G.fr.a z.1) (G.fr.C G.g z.1) (G.cov z) x := /-impl-/ by
  rw [turnX, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, columns_mulVec (xDrift_linear ..)]

-- begin internal
-- A transported amplitude with arbitrary initial coordinates (first order is enough).

private lemma exists_tangent (h : G.Reg z) (b : BIndex → ℝ) :
    ∃ a : ℝ → Ten ℝ,
      G.split z *ᵥ a 0 = b ∧ HasDerivAt a (G.drift z *ᵥ a 0 + G.gain z • a 0) 0 := by
  obtain ⟨a, ha, hd⟩ := exists_line (G.merge z *ᵥ b)
    (G.drift z *ᵥ (G.merge z *ᵥ b) + G.gain z • (G.merge z *ᵥ b))
  refine ⟨a, ?_⟩
  rw [ha, Matrix.mulVec_mulVec, h.split_merge, Matrix.one_mulVec]
  exact ⟨rfl, hd⟩

private lemma block_c_alg {u x y : X 4} {r d k m : ℝ} (hr : r ≠ 0)
    (he : r • u + d • x = k • r • y + m • r • x) :
    u = (m - d / r) • x + k • y := by
  apply smul_right_injective _ hr
  dsimp only
  rw [smul_add, smul_smul, mul_sub, mul_div_cancel₀ _ hr, sub_smul,
      mul_comm r m, mul_smul, smul_comm r k, eq_sub_of_add_eq he]
  abel

-- end internal

/-- Constraint evolves autonomously. -/
lemma Reg.block_c (h : G.Reg z) (b : BIndex → ℝ) :
    (G.turn z *ᵥ b) ∘ BIndex.c = G.turnC z *ᵥ (b ∘ BIndex.c) := /-impl-/ by
  obtain ⟨q, rfl, hq⟩ := exists_line z (G.path z)
  obtain ⟨a, ha, da⟩ := exists_tangent h b
  -- Derivative of n times c (i.e., the unscaled constraint read), in two ways.
  have ht := (deriv_n hq).smul (deriv_proj BIndex.c (h.transport hq da))
  rw [ha] at ht
  rw [drift_mul] at da
  have ht' := (ham_at h hq).symC_deriv da.hasDerivWithinAt
  rw [hasDerivWithinAt_univ, add_zero, ← inv, h.scaled_c, ha, (cDrift_linear ..).map_smul] at ht'
  have heq := ht.unique (ht'.congr_of_eventuallyEq
    ((hq.continuousAt.eventually h.eventually).mono fun _ hs => (hs.scaled_c _).symm))
  rw [turnC_mul, nRate]
  exact block_c_alg h.cone.ne' heq

lemma Good.spin_eq (h : G.Good z) :
    G.spin z = Raw.spin (G.g z.1) (G.inv z.1) (grad4 G.g z.1)
      ((G.speed z)⁻¹ • G.cov z) (G.axes z) (G.D G.axes z) := /-impl-/ by
  have he := spin_smul (G.g z.1) (G.inv z.1) (grad4 G.g z.1) (G.speed z)⁻¹ (G.cov z)
    (G.axes z) (G.speed z • G.D G.axes z)
  rw [inv_smul_smul₀ h.speed_pos.ne'] at he
  rw [he, spin, div_eq_inv_mul]

lemma turnY_mul (G : Glass) (z : Z4) (y : Two ℝ) :
    G.turnY z *ᵥ y = Raw.ttDrift (G.spin z) y + G.gain z • y := /-impl-/ by
  rw [turnY, pol, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    columns_mulVec, add_comm]
  polylinear

lemma read_y (G : Glass) (z : Z4) (a : Ten ℝ) :
    Raw.readTT (G.axes z) a = (G.split z *ᵥ a) ∘ BIndex.y := /-impl-/ by
  rw [split_mulVec, components_y]

/-- Physical transport modulo constraint coordinate. -/
lemma Reg.block_y (h : G.Reg z) {b : BIndex → ℝ} (hb : b ∘ BIndex.c = 0) :
    (G.turn z *ᵥ b) ∘ BIndex.y = G.turnY z *ᵥ (b ∘ BIndex.y) := /-impl-/ by
  obtain ⟨q, rfl, hq⟩ := exists_line z (G.path z)
  obtain ⟨a, ha, da⟩ := exists_tangent h b
  have ht := deriv_proj BIndex.y (h.transport hq da)
  rw [ha] at ht
  have hc : Raw.symC (G.inv (q 0).1) (G.cov (q 0)) (a 0) = 0 := by
    rw [h.scaled_c, ha, hb, smul_zero]
  rw [drift_mul] at da
  have ht' := (ham_at h hq).readTT_deriv da.hasDerivWithinAt hc
    (axes_ofPoint.hasDeriv h hq).hasDerivWithinAt
    (by
      rw [nhdsWithin_univ]
      exact (hq.continuousAt.eventually h.eventually).mono fun _ hs => hs.screen)
    (mem_univ _)
  rw [hasDerivWithinAt_univ] at ht'
  simp only [read_y, ha] at ht'
  rw [turnY_mul, h.spin_eq]
  exact ht.unique ht'

/-! ## Pure gauge block -/

-- begin internal

private lemma build_c (x : X 4) : BIndex.build 0 0 x ∘ BIndex.c = 0 := rfl
private lemma build_y (x : X 4) : BIndex.build 0 0 x ∘ BIndex.y = 0 := rfl
private lemma build_x (x : X 4) : BIndex.build 0 0 x ∘ BIndex.x = x := rfl

-- end internal

lemma Good.split_symJ (h : G.Good z) (x : X 4) :
    G.split z *ᵥ Raw.symJ (G.g z.1) (G.cov z) x = BIndex.build 0 0 (n z • x) := /-impl-/ by
  have hm : G.merge z *ᵥ BIndex.build 0 0 (n z • x) = Raw.symJ (G.g z.1) (G.cov z) x := by
    rw [merge_mulVec, lift, build_c, build_y, build_x, (Raw.liftC_linear ..).map_zero,
      (Raw.liftTT_linear ..).map_zero, (Raw.symJ_linear ..).map_smul,
      smul_zero, zero_add, zero_add, inv_smul_smul₀ h.cone.ne']
  rw [← hm, Matrix.mulVec_mulVec, h.split_merge, Matrix.one_mulVec]

-- begin internal

private def xdot (G : Glass) (z : Z4) (v : X 4) : X 4 :=
  (G.speed z)⁻¹ • Raw.xDrift (G.inv z.1) (G.fr.a z.1)
    (G.fr.C G.g z.1) (G.cov z) v + G.gain z • v

private lemma Good.turnX_eq (h : G.Good z) (v : X 4) :
    G.turnX z *ᵥ (n z • v) = n z • xdot G z v + G.D n z • v := by
  rw [Matrix.mulVec_smul, turnX_mul, smul_add, smul_smul, mul_add, nRate,
    mul_div_cancel₀ _ h.cone.ne', add_smul, mul_smul, xdot, smul_add]
  abel

-- A pure gauge amplitude passes through transport in two ways.

private lemma Reg.transport_x (h : G.Reg (q t)) (hq : HasDerivAt q (G.path (q t)) t)
    {v : ℝ → X 4} (dv : HasDerivAt v (xdot G (q t) (v t)) t) :
    (G.turn (q t) *ᵥ BIndex.build 0 0 (n (q t) • v t)) ∘ BIndex.x =
      G.turnX (q t) *ᵥ (n (q t) • v t) := by
  have ha := (ham_at h hq).symJ_deriv (a := G.fr.a (q t).1) (μ := G.gain (q t))
    dv.hasDerivWithinAt
  rw [hasDerivWithinAt_univ, add_zero, ← inv, ← drift_mul] at ha
  have ht := deriv_proj BIndex.x (h.transport hq ha)
  rw [h.split_symJ] at ht
  rw [h.turnX_eq]
  apply ht.unique
  apply ((deriv_n hq).smul dv).congr_of_eventuallyEq
  filter_upwards [hq.continuousAt.eventually h.eventually] with s hs
  rw [hs.split_symJ, build_x]
  rfl

-- end internal

/-- The diagonal gauge block. -/
lemma Reg.block_x (h : G.Reg z) (x : X 4) :
    (G.turn z *ᵥ BIndex.build 0 0 x) ∘ BIndex.x = G.turnX z *ᵥ x := /-impl-/ by
  obtain ⟨q, rfl, hq⟩ := exists_line z (G.path z)
  obtain ⟨v, hv, dv⟩ := exists_line ((n (q 0))⁻¹ • x)
    (xdot G (q 0) ((n (q 0))⁻¹ • x))
  rw [← hv] at dv
  have ht := h.transport_x hq dv
  rwa [hv, smul_inv_smul₀ h.cone.ne'] at ht

/-! ## Matrix blocks -/

-- begin internal

private lemma col_yc (j : Fin 2) :
    (Pi.single (BIndex.y j) 1 : BIndex → ℝ) ∘ BIndex.c = 0 := by
  funext i; simp [BIndex.c, BIndex.y]

private lemma col_xc (j : Fin 4) :
    (Pi.single (BIndex.x j) 1 : BIndex → ℝ) ∘ BIndex.c = 0 := by
  funext i; simp [BIndex.c, BIndex.x]

private lemma by_columns {p q : Type} [Fintype q] [DecidableEq q]
    {M : Matrix p q ℝ} {u : p → BIndex} {v : q → BIndex}
    (h : ∀ j, (G.turn z *ᵥ Pi.single (v j) 1) ∘ u = M *ᵥ Pi.single j 1) :
    (G.turn z).submatrix u v = M := by
  simp only [Matrix.mulVec_single_one] at h
  ext i j
  exact congrFun (h j) i

-- end internal

lemma Reg.turn_cc (h : G.Reg z) :
    (G.turn z).submatrix BIndex.c BIndex.c = G.turnC z := /-impl-/ by
  refine by_columns fun j => ?_
  rw [h.block_c]
  congr 1
  funext k; simp [Pi.single_apply, BIndex.c]

lemma Reg.turn_cy (h : G.Reg z) :
    (G.turn z).submatrix BIndex.c BIndex.y = 0 := /-impl-/ by
  refine by_columns fun j => ?_
  rw [h.block_c, col_yc, Matrix.mulVec_zero, Matrix.zero_mulVec]

lemma Reg.turn_cx (h : G.Reg z) :
    (G.turn z).submatrix BIndex.c BIndex.x = 0 := /-impl-/ by
  refine by_columns fun j => ?_
  rw [h.block_c, col_xc, Matrix.mulVec_zero, Matrix.zero_mulVec]

lemma Reg.turn_yy (h : G.Reg z) :
    (G.turn z).submatrix BIndex.y BIndex.y = G.turnY z := /-impl-/ by
  refine by_columns fun j => ?_
  rw [h.block_y (col_yc j)]
  congr 1
  funext k; simp [Pi.single_apply, BIndex.y]

lemma Reg.turn_yx (h : G.Reg z) :
    (G.turn z).submatrix BIndex.y BIndex.x = 0 := /-impl-/ by
  refine by_columns fun j => ?_
  have he : (Pi.single (BIndex.x j) 1 : BIndex → ℝ) ∘ BIndex.y = 0 := by
    funext k; simp [BIndex.y, BIndex.x]
  rw [h.block_y (col_xc j), he, Matrix.mulVec_zero, Matrix.zero_mulVec]

lemma Reg.turn_xx (h : G.Reg z) :
    (G.turn z).submatrix BIndex.x BIndex.x = G.turnX z := /-impl-/ by
  refine by_columns fun j => ?_
  have he : BIndex.build 0 0 (Pi.single j (1 : ℝ)) = Pi.single (BIndex.x j) 1 := by
    funext k
    rcases k with i | i | i <;> simp [BIndex.build, BIndex.x, Pi.single_apply]
  rw [← he, h.block_x]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Glass
