module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanBridgeDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan.GeometryAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CoreAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing

/-!
# The CEFE/tractor dictionary

Elementary part of the bridge: signature and cones, linear identifications,
pack/unpack and regularity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix VRing

open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise

open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open _root_.Matrix
open Cartan

/-! ## Time orientation -/

lemma mdot_eq_bil (v w : V 4) : mdot v w = bil (eta 4) v w := by
  rw [bil_eta, mdot, dot, sum3_eq]
  rfl

lemma join_eq_tx (r : ℝ) (v : V 3) : join r v = tx r v :=
  funext fun i => by fin_cases i <;> rfl

lemma timelike_iff_time {v : V 4} : timelike v ↔ (Cone.minkowski 4).time v := by
  rw [timelike, mdot_eq_bil, Cone.minkowski_time, and_comm]

lemma timelike_iff_temporal {p : V 4} : timelike p ↔ (Cone.minkowski 4).temporal p := by
  rw [timelike_iff_time, Cone.minkowski_time,
    (Cone.good_minkowski 4).temporal_iff_bil (Cone.minkowski_time_single_zero 4),
    Cone.minkowski_g, inv_eta, dotProduct_single, mul_one]

lemma isOpen_timelike : IsOpen {v | timelike v} := by
  simp_rw [timelike_iff_time]
  exact (Cone.good_minkowski 4).isOpen_time

lemma timelike_axis : timelike (Pi.single 0 1) :=
  timelike_iff_time.mpr (Cone.minkowski_time_single_zero 4)

lemma timelike.smul {v : V 4} (hv : timelike v) {r : ℝ} (hr : 0 < r) : timelike (r • v) := by
  rw [timelike_iff_time] at *
  exact (Cone.good_minkowski 4).time_smul hr hv

section
variable {m g : Mat 4 4}

lemma timeFrame_iff_temporal (hd : m.det ≠ 0) :
    TimeFrame m ↔ ((Cone.minkowski 4).pull m).temporal (Pi.single 0 1) := by
  have e : mᵀ *ᵥ m⁻¹ 0 = Pi.single 0 1 := by
    rw [mulVec_transpose]
    change (m⁻¹ * m) 0 = _
    rw [nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd)]
    funext i
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  rw [← e, Cone.pull_temporal _ hd, ← timelike_iff_temporal]
  exact ⟨TimeFrame.dt, fun h => ⟨hd,h⟩⟩

namespace TimeFrame
variable (hm : TimeFrame m)
include hm

lemma temporal : ((Cone.minkowski 4).pull m).temporal (Pi.single 0 1) :=
  (timeFrame_iff_temporal hm.det).mp hm

lemma sliced : Sliced (pull (eta 4) m) :=
  ((Cone.good_minkowski 4).pull hm.det).sliced hm.temporal

lemma cone : Cone.ofSlice (pull (eta 4) m) = (Cone.minkowski 4).pull m :=
  ((Cone.good_minkowski 4).pull hm.det).slice_eq hm.temporal

lemma time_iff (v : V 4) : (Cone.ofSlice (pull (eta 4) m)).time v ↔ timelike (m *ᵥ v) := by
  rw [hm.cone, Cone.pull_time, timelike_iff_time]

lemma causal_iff (v : V 4) :
    (Cone.ofSlice (pull (eta 4) m)).causal v ↔ (Cone.minkowski 4).causal (m *ᵥ v) := by
  rw [hm.cone, Cone.pull_causal _ hm.det]

lemma temporal_iff (p : V 4) :
    (Cone.ofSlice (pull (eta 4) m)).temporal (mᵀ *ᵥ p) ↔ timelike p := by
  rw [hm.cone, Cone.pull_temporal _ hm.det, timelike_iff_temporal]

lemma timelike_normal : timelike (m *ᵥ sliceNormal (pull (eta 4) m)) :=
  (hm.time_iff _).mp hm.sliced.sliceNormal_time

lemma thread_iff (v : V 3) :
    Thread m v ↔ bil (pull (eta 4) m) (tx 1 v) (tx 1 v) < 0 := by
  refine Iff.trans ?_ (and_iff_left (show (0:ℝ) < 1 from zero_lt_one))
  change Thread m v ↔ (Cone.ofSlice (pull (eta 4) m)).time (tx 1 v)
  rw [hm.time_iff, ← join_eq_tx]
  exact ⟨Thread.time, fun h => ⟨hm,h⟩⟩

lemma thread : Thread m (-(sliceShift (pull (eta 4) m))) := by
  rw [hm.thread_iff, ← hm.sliced.sliceFlow_eq_tx]
  exact hm.sliced.sliceFlow_time.1

lemma eventually : ∀ᶠ m' in 𝓝 m, TimeFrame m' := by
  have h : Tendsto (fun n : Mat 4 4 => n⁻¹ 0) (𝓝 m) (𝓝 (m⁻¹ 0)) :=
    tendsto_pi_nhds.mpr fun i => (tendsto_id.matrix_inv hm.det).matrix_elem 0 i
  filter_upwards [continuousAt_id.matrix_det.eventually_ne hm.det,
    h (isOpen_timelike.mem_nhds hm.dt)]
  exact fun _ => TimeFrame.mk

end TimeFrame

lemma isOpen_timeFrame : IsOpen {m | TimeFrame m} :=
  isOpen_iff_mem_nhds.mpr fun _ => TimeFrame.eventually

lemma timeFrame_of_time (hg : Sliced g) (he : pull (eta 4) m = g)
    {v : V 4} (hv : (Cone.ofSlice g).time v) (ht : timelike (m *ᵥ v)) :
    TimeFrame m := by
  have hc : ((Cone.minkowski 4).pull m).Good :=
    (Cone.good_minkowski 4).pull_of_lorentz (show Lorentz (pull (eta 4) m) from he ▸ hg.toLorentz)
  have hd := (Cone.pull_good_iff.mp hc).2
  rw [timeFrame_iff_temporal hd, hc.eq_of_time hg.good he (timelike_iff_time.mp ht) hv]
  exact hg.temporal

lemma timeFrame_sliceCoframe (hg : Sliced g) : TimeFrame (sliceCoframe g) := by
  apply timeFrame_of_time hg hg.sliceCoframe_pull hg.sliceNormal_time
  rw [hg.sliceCoframe_normal]
  exact timelike_axis

lemma timeFrame_one : TimeFrame 1 := by
  rw [← sliceCoframe_eta 3]
  exact timeFrame_sliceCoframe (sliced_eta 4)

end

def gaugeM (h : Mat 6 6) : Mat 4 4 :=
  factor h • quotientMap h

/-- The coframe action preserves time orientation. No sign required on `factor`. -/
structure FutureGauge (h : Mat 6 6) : Prop where
  gauge : IsGauge h
  future : ∀ v, timelike v → timelike (gaugeM h *ᵥ v)

section
variable {h g : Mat 6 6}

lemma gaugeM_one : gaugeM 1 = 1 := by simp [gaugeM, factor_one, quotientMap_one]

lemma gaugeM_mul (hh : IsGauge h) (hg : IsGauge g) :
    gaugeM (h * g) = gaugeM h * gaugeM g := by
  simp only [gaugeM, hh.factor_mul hg, hh.quotientMap_mul hg,
    smul_mul_assoc, mul_smul_comm, mul_smul]
  exact smul_comm ..

lemma gaugeM_det (hh : IsGauge h) : (gaugeM h).det ≠ 0 := by
  rw [gaugeM, det_smul]
  exact mul_ne_zero (pow_ne_zero _ hh.factor_ne) hh.det_quotientMap

lemma gaugeM_inv (hh : IsGauge h) : gaugeM h⁻¹ = (gaugeM h)⁻¹ :=
  (inv_eq_left_inv (by rw [← gaugeM_mul hh.inv hh,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hh.det_ne), gaugeM_one])).symm

lemma gaugeM_pull (hh : IsGauge h) :
    pull (eta 4) (gaugeM h) = factor h ^ 2 • eta 4 := by
  rw [gaugeM, pull_smul, hh.quotientMap_pull]

lemma futureGauge_one : FutureGauge 1 :=
  ⟨isGauge_one, by simp [gaugeM_one]⟩

lemma futureGauge_of_time (hh : IsGauge h) {v : V 4}
    (hv : timelike v) (ht : timelike (gaugeM h *ᵥ v)) :
    FutureGauge h := by
  have eq := ((Cone.good_minkowski 4).pull (gaugeM_det hh)).eq_of_time
    ((Cone.good_minkowski 4).scale (sq_pos_of_ne_zero hh.factor_ne))
    (gaugeM_pull hh) (timelike_iff_time.mp ht) (timelike_iff_time.mp hv)
  refine ⟨hh, fun w hw => timelike_iff_time.mpr ?_⟩
  rw [← Cone.pull_time, eq]
  exact timelike_iff_time.mp hw

lemma FutureGauge.mul (hh : FutureGauge h) (hg : FutureGauge g) : FutureGauge (h * g) := by
  refine ⟨hh.gauge.mul hg.gauge, fun v hv => ?_⟩
  rw [gaugeM_mul hh.gauge hg.gauge, ← mulVec_mulVec]
  exact hh.future _ (hg.future _ hv)

lemma FutureGauge.inv (hh : FutureGauge h) : FutureGauge h⁻¹ := by
  refine futureGauge_of_time hh.gauge.inv (hh.future _ timelike_axis) ?_
  rw [gaugeM_inv hh.gauge, inv_mulVec_mulVec₀ (gaugeM_det hh.gauge)]
  exact timelike_axis

lemma TimeFrame.gauge {m : Mat 4 4} (hm : TimeFrame m) (hh : FutureGauge h) :
    TimeFrame (gaugeM h * m) := by
  have hp := sq_pos_of_ne_zero hh.gauge.factor_ne
  refine timeFrame_of_time (hm.sliced.smul hp) ?_ (v := sliceNormal (pull (eta 4) m)) ?_ ?_
  · rw [pull_mul, gaugeM_pull hh.gauge, smul_pull]
  · rw [Cone.ofSlice_smul hp]
    exact hm.sliced.sliceNormal_time
  · rw [← mulVec_mulVec]
    exact hh.future _ hm.timelike_normal

end

/-! ## Linear identifications -/

namespace Tcr
variable (i j : Tcr) (v : V 6)

lemma ofVec_vec : ofVec i.vec = i := by vring
lemma vec_ofVec : (ofVec v).vec = v := tx_middle _

lemma vec_injective : Function.Injective vec :=
  Function.LeftInverse.injective ofVec_vec

lemma vec_add : (i + j).vec = i.vec + j.vec := by vring
lemma vec_smul (r : ℝ) : (r • i).vec = r • i.vec := by vring

def vecCL : Tcr →L[ℝ] V 6 :=
  LinearMap.toContinuousLinearMap (⟨⟨vec,vec_add⟩,fun r i => vec_smul i r⟩ : Tcr →ₗ[ℝ] V 6)

def ofVecCL : V 6 →L[ℝ] Tcr :=
  LinearMap.toContinuousLinearMap {
    toFun := ofVec
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }

lemma pair_vec : pair i.vec j.vec = i.dot j := by
  rw [pair_slots, ← mdot_eq_bil]
  vring

end Tcr

/-! Coordinate expansions (e.g. before vring) -/

namespace SlotExpand

lemma mulVec4 (m : Mat 4 4) (v : V 4) :
    m *ᵥ v = fun i => sum4 fun j => m i j * v j :=
  funext fun i => (sum4_eq fun j => m i j * v j).symm

def sum6 (f : V 6) := f 0 + f 1 + f 2 + f 3 + f 4 + f 5

lemma mulVec6 (m : Mat 6 6) (v : V 6) :
    m *ᵥ v = fun i => sum6 fun j => m i j * v j :=
  funext fun i => Fin.sum_univ_six fun j => m i j * v j

lemma mm4 (m n : Mat 4 4) : m * n =
    Matrix.of fun i j => sum4 fun k => m i k * n k j := by
  ext i j
  exact congrFun (mulVec4 m (n.col j)) i

lemma mm6 (m n : Mat 6 6) : m * n =
    Matrix.of fun i j => sum6 fun k => m i k * n k j := by
  ext i j
  exact congrFun (mulVec6 m (n.col j)) i

end SlotExpand

open SlotExpand

namespace LorAlg
variable (a b : LorAlg)

lemma ofMat_mat : ofMat a.mat = a := by vring

lemma mat_injective : Function.Injective mat :=
  Function.LeftInverse.injective ofMat_mat

lemma mat_add : (a + b).mat = a.mat + b.mat := by vring
lemma mat_smul (r : ℝ) : (r • a).mat = r • a.mat := by vring

def matCL : LorAlg →L[ℝ] Mat 4 4 :=
  LinearMap.toContinuousLinearMap
    (⟨⟨mat,mat_add⟩,fun r a => mat_smul a r⟩ : LorAlg →ₗ[ℝ] Mat 4 4)

lemma mat_zero : mat 0 = 0 := matCL.map_zero
lemma mat_neg : (-a).mat = -a.mat := map_neg matCL a
lemma mat_sub : (a - b).mat = a.mat - b.mat := map_sub matCL a b

def ofMatCL : Mat 4 4 →L[ℝ] LorAlg :=
  LinearMap.toContinuousLinearMap {
    toFun := ofMat
    map_add' := fun _ _ => by vring
    map_smul' := fun r m => by change ofMat (r • m) = r • ofMat m; vring
  }

lemma mat_br : (a.br b).mat = a.mat * b.mat - b.mat * a.mat := by
  simp only [mm4]
  vring

end LorAlg

namespace TAlg
variable (a b : TAlg)

lemma ofMat_mat : ofMat a.mat = a := by vring

lemma mat_injective : Function.Injective mat :=
  Function.LeftInverse.injective ofMat_mat

lemma mat_add : (a + b).mat = a.mat + b.mat := by vring
lemma mat_smul (r : ℝ) : (r • a).mat = r • a.mat := by vring

def matCL : TAlg →L[ℝ] Mat 6 6 :=
  LinearMap.toContinuousLinearMap
    (⟨⟨mat,mat_add⟩,fun r a => mat_smul a r⟩ : TAlg →ₗ[ℝ] Mat 6 6)

lemma mat_zero : mat 0 = 0 := matCL.map_zero
lemma mat_neg : (-a).mat = -a.mat := map_neg matCL a
lemma mat_sub : (a - b).mat = a.mat - b.mat := map_sub matCL a b

def ofMatCL : Mat 6 6 →L[ℝ] TAlg :=
  LinearMap.toContinuousLinearMap {
    toFun := ofMat
    map_add' := fun _ _ => by vring
    map_smul' := fun r m => by change ofMat (r • m) = r • ofMat m; vring
  }

lemma mat_br : (a.br b).mat = a.mat * b.mat - b.mat * a.mat := by
  simp only [mm6]
  vring

lemma skew_mat : Cartan.skew a.mat := by
  simp only [Cartan.skew, mm6]
  vring

lemma mat_ofMat {m : Mat 6 6} (hm : Cartan.skew m) : (ofMat m).mat = m := by
  have h : (ofMat ((2:ℝ)⁻¹ • (m - Cartan.adj m))).mat = (2:ℝ)⁻¹ • (m - Cartan.adj m) := by
    simp only [Cartan.adj, mm6]
    vring
  rwa [hm.adj_eq, sub_neg_eq_add, ← two_smul ℝ m, inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)] at h

lemma mulVec_vec (i : Tcr) : a.mat *ᵥ i.vec = (a.act i).vec := by
  simp only [mulVec6]
  vring

lemma mulVec_X : a.mat *ᵥ X = tx 0 (tx (-a.lam) a.e) := by
  simp only [mulVec6]
  vring

lemma mulVec_Y₀ : a.mat *ᵥ Y₀ = tx a.lam (tx 0 a.p) := by
  simp only [mulVec6]
  vring

lemma mulVec_ofMiddle (u : V 4) :
    a.mat *ᵥ ofMiddle u =
    tx (-mdot a.e u) (tx (-mdot a.p u) (a.γ.act u)) := by
  simp only [mulVec6]
  vring

lemma middle_mulVec_X : middle (a.mat *ᵥ X) = a.e := by rw [mulVec_X, middle_tx]

lemma middle_mulVec_Y₀ : middle (a.mat *ᵥ Y₀) = a.p := by rw [mulVec_Y₀, middle_tx]

lemma middle_mulVec_ofMiddle (u : V 4) : middle (a.mat *ᵥ ofMiddle u) = a.γ.act u := by
  rw [mulVec_ofMiddle, middle_tx]

lemma mulVec_top (v : V 6) : (a.mat *ᵥ v) 0 = a.lam * v 0 - mdot a.e (middle v) := by
  conv_lhs => rw [← Tcr.vec_ofVec v, mulVec_vec]
  rfl

lemma mulVec_bottom (v : V 6) : (a.mat *ᵥ v) 1 = -mdot a.p (middle v) - a.lam * v 1 := by
  conv_lhs => rw [← Tcr.vec_ofVec v, mulVec_vec]
  rfl

lemma middle_mulVec (v : V 6) :
    middle (a.mat *ᵥ v) = v 0 • a.p + a.γ.act (middle v) + v 1 • a.e := by
  conv_lhs => rw [← Tcr.vec_ofVec v, mulVec_vec, Tcr.vec, middle_tx]
  rfl

end TAlg

/-- η-skew matrices. -/
def LorSkew (m : Mat 4 4) : Prop :=
  (eta 4 * m)ᵀ = -(eta 4 * m)

lemma lorSkew_iff {m : Mat 4 4} : LorSkew m ↔ mᵀ * eta 4 = -(eta 4 * m) := by
  rw [LorSkew, transpose_mul, (isSymm_eta _).eq]

namespace LorAlg
variable (a : LorAlg)

lemma lorSkew_mat : LorSkew a.mat := by
  simp only [LorSkew, mm4]
  vring

lemma mat_ofMat {m : Mat 4 4} (hm : LorSkew m) : (ofMat m).mat = m := by
  have h : (ofMat ((2:ℝ)⁻¹ • (m - eta 4 * (mᵀ * eta 4)))).mat =
      (2:ℝ)⁻¹ • (m - eta 4 * (mᵀ * eta 4)) := by
    simp only [mm4]
    vring
  rwa [lorSkew_iff.mp hm, Matrix.mul_neg, ← mul_assoc, eta_mul_eta, one_mul, sub_neg_eq_add,
    ← two_smul ℝ m, inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)] at h

lemma mat_mulVec (v : V 4) : a.mat *ᵥ v = a.act v := by
  simp only [mulVec4]
  vring

end LorAlg

/-! ## Packing -/

lemma Raw.skew_conn (x : Raw) (i : Fin 4) : Cartan.skew (x.conn i) :=
  (x.A i).skew_mat

lemma Raw.coframe_conn (x : Raw) : coframe x.conn = x.cof := by
  ext i j
  exact congrFun (x.A j).middle_mulVec_X i

lemma Raw.metric_conn (x : Raw) : Cartan.metric x.conn = x.metric := by
  rw [metric_eq x.skew_conn, x.coframe_conn]
  rfl

lemma Raw.good_conn {x : Raw} (hd : x.cof.det ≠ 0) : Good x.conn :=
  good_iff.mpr ⟨x.skew_conn, by rwa [x.coframe_conn]⟩

lemma Raw.det_metric {x : Raw} (hd : x.cof.det ≠ 0) : x.metric.det ≠ 0 := by
  rw [← x.metric_conn]
  exact (Raw.good_conn hd).det

lemma Raw.d_mdot (x : Raw) (l k i j : Fin 4) :
    x.d l k i j = mdot (x.A l).e ((x.r.get i j).act (x.A k).e) := by
  rw [Raw.d, pull_apply, mdot_eq_bil, ← LorAlg.mat_mulVec, bil_mulVec_right]
  rfl

/-- Pairwise skew (no pair interchange condition). -/
structure PairSkew (d : T4 4) : Prop where
  left (l k i j : Fin 4) : d l k i j = -d k l i j
  right (l k i j : Fin 4) : d l k i j = -d l k j i

def lowerR (m : Mat 4 4) (r : Two LorAlg) : T4 4 :=
  fun l k i j => pull (eta 4 * (r.get i j).mat) m l k

def pairMat (d : T4 4) (i j : Fin 4) : Mat 4 4 :=
  Matrix.of fun l k => d l k i j

def raiseD (m : Mat 4 4) (d : T4 4) : Two LorAlg :=
  two fun i j => LorAlg.ofMat (eta 4 * pull (pairMat d i j) m⁻¹)

private lemma skew_pull {w : Mat 4 4} (hw : wᵀ = -w) (m : Mat 4 4) :
    (pull w m)ᵀ = -pull w m := by
  simp only [pull, transpose_mul, hw, transpose_transpose, Matrix.neg_mul, Matrix.mul_neg,
    Matrix.mul_assoc]

lemma pairSkew_lowerR (m : Mat 4 4) (r : Two LorAlg) : PairSkew (lowerR m r) := by
  constructor
  · exact fun l k i j => congrFun (congrFun (skew_pull (r.get i j).lorSkew_mat m) k) l
  · intro l k i j
    unfold lowerR
    rw [r.get_flip, LorAlg.mat_neg, Matrix.mul_neg, neg_pull]
    rfl

lemma Raw.pairSkew_d (x : Raw) : PairSkew x.d := pairSkew_lowerR _ _

lemma PairSkew.raiseD_get {d : T4 4} (hd : PairSkew d) (m : Mat 4 4) (i j : Fin 4) :
    (raiseD m d).get i j = LorAlg.ofMat (eta 4 * pull (pairMat d i j) m⁻¹) := by
  apply get_two
  intro a b
  have he : pairMat d a b = -pairMat d b a := by
    ext l k
    exact hd.right ..
  rw [he, neg_pull, Matrix.mul_neg]
  exact map_neg LorAlg.ofMatCL _

lemma PairSkew.lowerR_raiseD {d : T4 4} (hd : PairSkew d) {m : Mat 4 4} (hm : m.det ≠ 0) :
    lowerR m (raiseD m d) = d := by
  funext l k i j
  rw [lowerR, hd.raiseD_get, LorAlg.mat_ofMat, ← Matrix.mul_assoc, eta_mul_eta,
    one_mul, pull_inv_pull _ hm]
  · rfl
  · rw [LorSkew, ← Matrix.mul_assoc, eta_mul_eta, one_mul]
    apply skew_pull
    ext a b
    exact hd.left ..

lemma raiseD_lowerR {m : Mat 4 4} (hm : m.det ≠ 0) (r : Two LorAlg) :
    raiseD m (lowerR m r) = r := by
  refine Two.ext fun i j => ?_
  rw [(pairSkew_lowerR m r).raiseD_get]
  change LorAlg.ofMat (eta 4 * pull (pull _ m) m⁻¹) = _
  rw [pull_pull_inv _ hm, ← Matrix.mul_assoc, eta_mul_eta, one_mul, LorAlg.ofMat_mat]

lemma pack_I_vec (a : Fiber) (i : V 6) (d : T4 4) : (pack a i d).I.vec = i := Tcr.vec_ofVec _

lemma pack_r (a : Fiber) (i : V 6) (d : T4 4) : (pack a i d).r = raiseD (coframe a) d := rfl

lemma pack_conn {a : Fiber} (ha : ∀ j, Cartan.skew (a j)) (i : V 6) (d : T4 4) :
    (pack a i d).conn = a :=
  funext fun j => TAlg.mat_ofMat (ha j)

-- Cof does not need skewness: reads the middle coframe directly from column.

lemma pack_cof (a : Fiber) (i : V 6) (d : T4 4) : (pack a i d).cof = coframe a := by
  ext s j
  change middle ((a j).col 1) s = middle (a j *ᵥ X) s
  rw [X, mulVec_single_one]

lemma pack_d {a : Fiber} (ha : (coframe a).det ≠ 0) (i : V 6) {d : T4 4}
    (hd : PairSkew d) : (pack a i d).d = d := by
  change lowerR (pack a i d).cof _ = _
  rw [pack_cof, pack_r, hd.lowerR_raiseD ha]

lemma pack_raw {x : Raw} (hd : x.cof.det ≠ 0) :
    pack x.conn x.I.vec x.d = x := by
  refine Prod.ext (Tcr.ofVec_vec _) (Prod.ext (funext fun _ => TAlg.ofMat_mat _) ?_)
  change raiseD (coframe x.conn) (lowerR x.cof x.r) = x.r
  rw [x.coframe_conn, raiseD_lowerR hd]

lemma Raw.ext_trac {x y : Raw} (hd : x.cof.det ≠ 0)
    (hi : x.I.vec = y.I.vec) (ha : x.conn = y.conn) (hr : x.d = y.d) :
    x = y := by
  have hdy : y.cof.det ≠ 0 := by rwa [← y.coframe_conn, ← ha, x.coframe_conn]
  rw [← pack_raw hd, hi, ha, hr, pack_raw hdy]

/-! ## The source current -/

lemma legsMat_col (u : Frm (V 4)) (i : Fin 4) : (legsMat u).col i = u i := rfl
lemma legsMat_cols (m : Mat 4 4) : legsMat m.col = m := rfl

lemma legsMat_injective : Function.Injective legsMat :=
  Function.LeftInverse.injective (g := fun m => m.col) fun _ => rfl

lemma legsMat_push (P : Mat 4 4) (u : Frm (V 4)) :
    legsMat (push P u) = legsMat u * Pᵀ := legsMat_pull Pᵀ u

lemma legsMat_pull₃ (P : Mat 4 4) (Y : Current) :
    legsMat (pull₃ P Y) = legsMat Y * P.adjugateᵀ := legsMat_push _ _

lemma det_pull_eta {m : Mat 4 4} (hm : m.det ≠ 0) :
    (pull (eta 4) m).det ≠ 0 := ((lorentz_eta 4).pull hm).det_ne

/-- Recover covariant stress. -/
def stress (m : Mat 4 4) (Y : Current) : Mat 4 4 :=
  m.det⁻¹ • (mᵀ * eta 4 * legsMat Y * pull (eta 4) m)

/-- Four-dimensional trace reversal. -/
def reverseTr (g s : Mat 4 4) : Mat 4 4 := s - (metricTrace g s / 2) • g

section
variable (m s t : Mat 4 4)
local notation "g" => pull (eta 4) m

lemma legsMat_current : legsMat (current m s) = m.det • (m * g⁻¹ * s * g⁻¹) := rfl

lemma current_add : current m (s+t) = current m s + current m t := by
  simp only [current, Matrix.mul_add, Matrix.add_mul]
  funext i
  exact smul_add m.det ((m * g⁻¹ * s * g⁻¹).col i) ((m * g⁻¹ * t * g⁻¹).col i)

lemma current_zero : current m 0 = 0 := by
  funext i j
  simp [current]

lemma current_smul (r : ℝ) : current m (r • s) = r • current m s := by
  simp only [current, Matrix.mul_smul, Matrix.smul_mul]
  funext i
  exact smul_comm m.det r ((m * g⁻¹ * s * g⁻¹).col i)

lemma asymSource_mat (e : Frm (V 4)) (Y : Current) :
    (asymSource e Y).mat = (legsMat e * (legsMat Y)ᵀ - legsMat Y * (legsMat e)ᵀ) * eta 4 := by
  simp only [mm4]
  vring

lemma asymSource_current (hs : s.IsSymm) : asymSource m.col (current m s) = 0 := by
  apply LorAlg.mat_injective
  rw [asymSource_mat, legsMat_cols, legsMat_current, transpose_smul]
  simp only [transpose_mul, ((isSymm_eta 4).pull m).inv.eq, hs.eq,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  rw [sub_self, Matrix.zero_mul, LorAlg.mat_zero]

variable {m}

lemma legs_lower_current (hm : m.det ≠ 0) :
    (mᵀ * eta 4) * legsMat (current m s) = m.det • (s * g⁻¹) := by
  rw [legsMat_current, Matrix.mul_smul]
  simp only [← Matrix.mul_assoc]
  rw [← pull, mat_mul_inv (det_pull_eta hm), one_mul]

lemma stress_current (hm : m.det ≠ 0) : stress m (current m s) = s := by
  rw [stress, legs_lower_current _ hm, Matrix.smul_mul, inv_smul_smul₀ hm,
    Matrix.mul_assoc, mat_inv_mul (det_pull_eta hm), mul_one]

lemma current_injective (hm : m.det ≠ 0) : Function.Injective (current m) :=
  Function.LeftInverse.injective fun _ => stress_current _ hm

lemma legs_lower_cancel (hm : m.det ≠ 0) (s t : Mat 4 4)
    (h : mᵀ * eta 4 * s = mᵀ * eta 4 * t) : s = t := by
  have hd : (mᵀ * eta 4).det ≠ 0 := by
    rw [det_mul, det_transpose]
    exact mul_ne_zero hm (lorentz_eta 4).det_ne
  rw [← one_mul s, ← one_mul t, ← mat_inv_mul hd, Matrix.mul_assoc, Matrix.mul_assoc _ _ t, h]

lemma current_stress (hm : m.det ≠ 0) (Y : Current) : current m (stress m Y) = Y := by
  apply legsMat_injective
  apply legs_lower_cancel hm
  rw [legs_lower_current _ hm, stress, Matrix.smul_mul, smul_inv_smul₀ hm,
    Matrix.mul_assoc, mat_mul_inv (det_pull_eta hm), mul_one]

lemma traceSource_eq (e : Frm (V 4)) (Y : Current) :
    traceSource e Y = ((legsMat e)ᵀ * eta 4 * legsMat Y).trace := by
  rw [traceSource, sum4_eq, trace, Matrix.mul_assoc]
  apply Finset.sum_congr rfl
  intro i _
  rw [mdot_eq_bil]
  rfl

lemma metricTrace_eq {a : Mat 4 4} (ha : a.IsSymm) :
    metricTrace a s = (s * a⁻¹).trace :=
  Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    (mul_comm _ _).trans (congrArg (s i j * ·) (ha.inv.apply j i))

lemma traceSource_current (hm : m.det ≠ 0) :
    traceSource m.col (current m s) = m.det * metricTrace g s := by
  rw [traceSource_eq, legsMat_cols, legs_lower_current _ hm, trace_smul,
    metricTrace_eq _ ((isSymm_eta _).pull m), smul_eq_mul]

lemma mdot_current (hm : m.det ≠ 0) (v : V 4) (i : Fin 4) :
    mdot (m *ᵥ v) (current m s i) = m.det * bil s v (g⁻¹.col i) := by
  rw [mdot_eq_bil, bil_mulVec_left, bil]
  change v ⬝ᵥ ((mᵀ * eta 4) * legsMat (current m s)).col i = _
  rw [legs_lower_current _ hm]
  change v ⬝ᵥ (m.det • (s *ᵥ g⁻¹.col i)) = _
  rw [dotProduct_smul]
  rfl

lemma current_pull (m : Mat 4 4) {P : Mat 4 4} (hp : P.det ≠ 0) :
    current (m * P) (pull s P) = pull₃ P (current m s) := by
  apply legsMat_injective
  have ha : P.adjugate = P.det • P⁻¹ := by
    rw [← mul_one P.adjugate, ← mat_mul_inv hp, ← Matrix.mul_assoc, adjugate_mul,
      Matrix.smul_mul, one_mul]
  rw [legsMat_current, legsMat_pull₃, legsMat_current, det_mul, pull_mul]
  rw [inv_pull, ha, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, mul_smul,
    show pull s P = Pᵀ * s * P from rfl]
  have c₁ (b : Mat 4 4) : P * (P⁻¹ * b) = b := by rw [← Matrix.mul_assoc, mat_mul_inv hp, one_mul]
  have c₂ (b : Mat 4 4) : P⁻¹ᵀ * (Pᵀ * b) = b := by
    rw [← Matrix.mul_assoc, ← transpose_mul, mat_mul_inv hp, transpose_one, one_mul]
  simp only [Matrix.mul_assoc, c₁, c₂]

end

section
variable {g : Mat 4 4} (hg : g.IsSymm)

lemma reverseTr_add (g s t : Mat 4 4) :
    reverseTr g (s+t) = reverseTr g s + reverseTr g t := by
  have he : metricTrace g (s+t) = metricTrace g s + metricTrace g t := by
    simp only [metricTrace, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  unfold reverseTr
  rw [he, add_div, add_smul]
  abel

lemma reverseTr_smul (g s : Mat 4 4) (r : ℝ) :
    reverseTr g (r • s) = r • reverseTr g s := by
  unfold reverseTr
  rw [metricTrace_smul_right, mul_div_assoc, mul_smul, smul_sub]

lemma reverseTr_zero (g : Mat 4 4) : reverseTr g 0 = 0 := by simp [reverseTr, metricTrace]

include hg

lemma metricTrace_reverseTr (hd : g.det ≠ 0) (s : Mat 4 4) :
    metricTrace g (reverseTr g s) = -(metricTrace g s) := by
  rw [reverseTr, metricTrace_eq _ hg, Matrix.sub_mul, trace_sub, Matrix.smul_mul,
    trace_smul, ← metricTrace_eq _ hg, ← metricTrace_eq _ hg, metricTrace_self hg hd,
    smul_eq_mul]
  ring

lemma reverseTr_invol (hd : g.det ≠ 0) (s : Mat 4 4) :
    reverseTr g (reverseTr g s) = s := by
  rw [reverseTr, metricTrace_reverseTr hg hd, reverseTr, neg_div, neg_smul]
  abel

lemma reverseTr_symm {s : Mat 4 4} (hs : s.IsSymm) : (reverseTr g s).IsSymm :=
  hs.sub (hg.smul _)

lemma metricTrace_pull {P : Mat 4 4} (hp : P.det ≠ 0) (s : Mat 4 4) :
    metricTrace (pull g P) (pull s P) = metricTrace g s := by
  rw [metricTrace_eq _ (hg.pull P), metricTrace_eq _ hg, inv_pull, pull]
  have c₁ (b : Mat 4 4) : P * (P⁻¹ * b) = b := by rw [← Matrix.mul_assoc, mat_mul_inv hp, one_mul]
  simp only [Matrix.mul_assoc, c₁]
  rw [trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, ← transpose_mul, mat_mul_inv hp,
    transpose_one, mul_one]

lemma reverseTr_pull {P : Mat 4 4} (hp : P.det ≠ 0) (s : Mat 4 4) :
    reverseTr (pull g P) (pull s P) = pull (reverseTr g s) P := by
  rw [reverseTr, reverseTr, metricTrace_pull hg hp, sub_pull, smul_pull]

lemma reverseTr_contract (hd : g.det ≠ 0) (p v : V 4) :
    reverseTr g (vecMulVec p v + vecMulVec v p) *ᵥ (g⁻¹ *ᵥ p) =
    bil g⁻¹ p p • v := by
  have vv (x y z : V 4) : vecMulVec x y *ᵥ z = (y ⬝ᵥ z) • x := by
    rw [vecMulVec_mulVec]
    exact funext fun i => mul_comm (x i) _
  have tr (x y : V 4) : (vecMulVec x y * g⁻¹).trace = bil g⁻¹ x y := by
    rw [vecMulVec_mul, trace_vecMulVec, ← mulVec_transpose, hg.inv.eq]
    rfl
  rw [reverseTr, metricTrace_eq _ hg, Matrix.add_mul, trace_add, tr, tr, bil_comm hg.inv p v,
    add_self_div_two, sub_mulVec, add_mulVec, smul_mulVec, vv, vv, mulVec_mulVec, mat_mul_inv hd,
    one_mulVec, ← bil, add_sub_cancel_left]
  rfl

end

lemma legsMat_mulVec (Y : Current) (p : V 4) :
    legsMat Y *ᵥ p = sum4 (fun i => p i • Y i) := by
  funext i
  simp [mulVec, dotProduct, sum4_eq, Finset.sum_apply, legsMat, mul_comm]

lemma current_contract {m : Mat 4 4} (hm : m.det ≠ 0) (p v : V 4) :
    let g := pull (eta 4) m
    sum4 (fun i => p i • current m (reverseTr g (vecMulVec p v + vecMulVec v p)) i) =
      (m.det * bil g⁻¹ p p) • ((m * g⁻¹) *ᵥ v) := by
  dsimp only
  rw [← legsMat_mulVec, legsMat_current, smul_mulVec,
    ← mulVec_mulVec, ← mulVec_mulVec,
    reverseTr_contract ((isSymm_eta _).pull m) (det_pull_eta hm), mulVec_smul, mul_smul]

/-! ## Regularity -/

section

variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] {x : S} {k : ℕ∞ω}

-- Slot conveniences.

lemma cd_rawI {u : S → Raw} (h : ContDiffAt ℝ k u x) :
    ContDiffAt ℝ k (fun z => (u z).I) x := h.fst

lemma cd_rawIΩ {u : S → Raw} (h : ContDiffAt ℝ k u x) :
    ContDiffAt ℝ k (fun z => (u z).I.Ω) x := h.fst.fst

lemma cd_rawAvec {u : S → Raw} (h : ContDiffAt ℝ k u x) :
    ContDiffAt ℝ k (fun z => (u z).A) x := h.snd.fst

lemma cd_rawA {u : S → Raw} (h : ContDiffAt ℝ k u x) (i : Fin 4) :
    ContDiffAt ℝ k (fun z => (u z).A i) x := contDiffAt_pi.mp h.snd.fst i

lemma cd_rawr {u : S → Raw} (h : ContDiffAt ℝ k u x) :
    ContDiffAt ℝ k (fun z => (u z).r) x := h.snd.snd

lemma Tcr.cd_vec {u : S → Tcr} (h : ContDiffAt ℝ k u x) :
    ContDiffAt ℝ k (fun z => Tcr.vec (u z)) x :=
  Tcr.vecCL.contDiff.contDiffAt.comp x h

lemma Tcr.cd_ofVec {u : S → V 6} (h : ContDiffAt ℝ k u x) :
    ContDiffAt ℝ k (fun z => Tcr.ofVec (u z)) x :=
  Tcr.ofVecCL.contDiff.contDiffAt.comp x h

lemma TAlg.cd_mat {u : S → TAlg} (h : ContDiffAt ℝ k u x) :
    ContDiffAt ℝ k (fun z => TAlg.mat (u z)) x :=
  TAlg.matCL.contDiff.contDiffAt.comp x h

lemma TAlg.cd_ofMat {u : S → Mat 6 6} (h : ContDiffAt ℝ k u x) :
    ContDiffAt ℝ k (fun z => TAlg.ofMat (u z)) x :=
  TAlg.ofMatCL.contDiff.contDiffAt.comp x h

lemma LorAlg.cd_mat {u : S → LorAlg} (h : ContDiffAt ℝ k u x) :
    ContDiffAt ℝ k (fun z => LorAlg.mat (u z)) x :=
  LorAlg.matCL.contDiff.contDiffAt.comp x h

lemma LorAlg.cd_ofMat {u : S → Mat 4 4} (h : ContDiffAt ℝ k u x) :
    ContDiffAt ℝ k (fun z => LorAlg.ofMat (u z)) x :=
  LorAlg.ofMatCL.contDiff.contDiffAt.comp x h

lemma cd_rawconn {u : S → Raw} (h : ContDiffAt ℝ k u x) :
    ContDiffAt ℝ k (fun z => (u z).conn) x :=
  contDiffAt_pi.mpr fun i => TAlg.cd_mat (cd_rawA h i)

lemma cd_rawcof {u : S → Raw} (h : ContDiffAt ℝ k u x) :
    ContDiffAt ℝ k (fun z => (u z).cof) x := by
  simp_rw [← Raw.coframe_conn]
  exact cd_coframe (cd_rawconn h)

lemma cd_rawmetric {u : S → Raw} (h : ContDiffAt ℝ k u x) :
    ContDiffAt ℝ k (fun z => (u z).metric) x :=
  contDiffAt_const.pull (cd_rawcof h)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma slotCd_get {r : S → Two E} (hr : ContDiffAt ℝ k r x) (i j : Fin 4) :
    ContDiffAt ℝ k (fun z => (r z).get i j) x := by
  have h := contDiffAt_pi.mp hr.fst
  have s := contDiffAt_pi.mp hr.snd
  fin_cases i <;> fin_cases j <;>
    first | exact contDiffAt_const | exact h _ | exact s _ | exact (h _).neg | exact (s _).neg

lemma slotCd_two {r : S → Fin 4 → Fin 4 → E}
    (hr : ∀ i j, ContDiffAt ℝ k (fun z => r z i j) x) :
    ContDiffAt ℝ k (fun z => two (r z)) x :=
  (contDiffAt_pi.mpr fun _ => hr _ _).prodMk
    (contDiffAt_pi.mpr fun i => by fin_cases i <;> exact hr _ _)

variable {m s : S → Mat 4 4}

lemma cd_lowerR {r : S → Two LorAlg} (hm : ContDiffAt ℝ k m x) (hr : ContDiffAt ℝ k r x) :
    ContDiffAt ℝ k (fun z => lowerR (m z) (r z)) x := by
  simp only [contDiffAt_pi]
  exact fun l n i j =>
    ((contDiffAt_const.matrix_mul (LorAlg.cd_mat (slotCd_get hr i j))).pull hm).matrix_elem l n

lemma cd_rawd {u : S → Raw} (h : ContDiffAt ℝ k u x) :
    ContDiffAt ℝ k (fun z => (u z).d) x :=
  cd_lowerR (cd_rawcof h) (cd_rawr h)

lemma cd_raiseD {d : S → T4 4} (hm : ContDiffAt ℝ k m x) (hne : (m x).det ≠ 0)
    (hd : ContDiffAt ℝ k d x) :
    ContDiffAt ℝ k (fun z => raiseD (m z) (d z)) x := by
  simp only [contDiffAt_pi] at hd
  have p (i j) : ContDiffAt ℝ k (fun z => pairMat (d z) i j) x :=
    contDiffAt_matrix.mpr fun l n => hd l n i j
  exact slotCd_two fun i j =>
    LorAlg.cd_ofMat (contDiffAt_const.matrix_mul ((p i j).pull (hm.matrix_inv hne)))

lemma cd_pack {a : S → Fiber} {i : S → V 6} {d : S → T4 4}
    (ha : ContDiffAt ℝ k a x) (hne : (coframe (a x)).det ≠ 0)
    (hi : ContDiffAt ℝ k i x) (hd : ContDiffAt ℝ k d x) :
    ContDiffAt ℝ k (fun z => pack (a z) (i z) (d z)) x :=
  (Tcr.cd_ofVec hi).prodMk ((contDiffAt_pi.mpr fun j =>
    TAlg.cd_ofMat (contDiffAt_pi.mp ha j)).prodMk (cd_raiseD (cd_coframe ha) hne hd))

lemma cd_current (hm : ContDiffAt ℝ k m x) (hne : (m x).det ≠ 0) (hs : ContDiffAt ℝ k s x) :
    ContDiffAt ℝ k (fun z => current (m z) (s z)) x := by
  have gi := (contDiffAt_const.pull hm).matrix_inv (det_pull_eta hne)
  exact contDiffAt_pi.mpr fun i =>
    hm.matrix_det.smul ((((hm.matrix_mul gi).matrix_mul hs).matrix_mul gi).matrix_col i)

lemma cd_stress {Y : S → Current} (hm : ContDiffAt ℝ k m x) (hne : (m x).det ≠ 0)
    (hy : ContDiffAt ℝ k Y x) :
    ContDiffAt ℝ k (fun z => stress (m z) (Y z)) x := by
  have y : ContDiffAt ℝ k (fun z => legsMat (Y z)) x := by
    simp only [contDiffAt_pi] at hy
    exact contDiffAt_matrix.mpr fun i j => hy j i
  exact (hm.matrix_det.inv hne).smul
    (((hm.matrix_transpose.matrix_mul contDiffAt_const).matrix_mul y).matrix_mul
      (contDiffAt_const.pull hm))

lemma cd_reverseTr (hm : ContDiffAt ℝ k m x) (hne : (m x).det ≠ 0)
    (hs : ContDiffAt ℝ k s x) :
    ContDiffAt ℝ k (fun z => reverseTr (m z) (s z)) x :=
  hs.sub (((cd_metricTrace hm hne hs).div_const _).smul hm)

end

/-! ## Dictionary for the E and F equations -/

def rawConn (u : V 4 → Raw) : Conn := fun x => (u x).conn

def rawTr (u : V 4 → Raw) : V 4 → V 6 := fun x => (u x).I.vec

lemma rawConn_metric (u : V 4 → Raw) : toMetric (rawConn u) = (cap u).g :=
  funext fun x => (u x).metric_conn

lemma rawTr_omega (u : V 4 → Raw) : omegaOf (rawTr u) = (cap u).Ω := rfl

section

variable {u : V 4 → Raw} {x : V 4} {k : ℕ∞ω}

lemma cd_rawTr (hu : ContDiffAt ℝ k u x) : ContDiffAt ℝ k (rawTr u) x :=
  Tcr.cd_vec (cd_rawI hu)

lemma regular_rawConn (hu : ContDiffAt ℝ k u x) (hd : (u x).cof.det ≠ 0) :
    Regular (rawConn u) k x :=
  ⟨cd_rawconn hu, ((cd_rawcof hu).continuousAt.matrix_det.eventually_ne hd).mono
    fun _ => Raw.good_conn⟩

variable (hu : DifferentiableAt ℝ u x)
include hu

lemma E_vec (Y : Current) (i : Fin 4) :
    ((unsplitAt u x Y).E i).vec = D (rawConn u) (rawTr u) x i := by
  have hi : DifferentiableAt ℝ (fun z => (u z).I) x := hu.fst
  have he : pd i (rawTr u) x = (pd i (fun z => (u z).I) x).vec := pd_clm_comp Tcr.vecCL hi
  change (_ + ((u x).A i).act (u x).I).vec =
    pd i (rawTr u) x + ((u x).A i).mat *ᵥ (u x).I.vec
  rw [Tcr.vec_add, he, TAlg.mulVec_vec]
  rfl

lemma E_eq_zero_iff (Y : Current) :
    (unsplitAt u x Y).E = 0 ↔ D (rawConn u) (rawTr u) x = 0 := by
  have zero : Tcr.vec 0 = 0 := Tcr.vecCL.map_zero
  simp only [funext_iff, ← E_vec hu Y, Pi.zero_apply, ← zero, Tcr.vec_injective.eq_iff]

lemma pd_rawConn (i j : Fin 4) :
    pd i (rawConn u) x j = (pd i (fun z => (u z).A) x j).mat := by
  let L : Frm TAlg →L[ℝ] Fiber := ContinuousLinearMap.pi fun j =>
    TAlg.matCL.comp (ContinuousLinearMap.proj j)
  exact congrFun (pd_clm_comp L (show DifferentiableAt ℝ (fun z => (u z).A) x from hu.snd.fst)) j

lemma F_mat (Y : Current) (i j : Fin 4) :
    ((unsplitAt u x Y).F.get i j).mat =
      F (rawConn u) x i j - (insertJ (u x).I ((u x).r.get i j)).mat := by
  let v (a b : Fin 4) :=
    pd a (fun z => (u z).A) x b - pd b (fun z => (u z).A) x a +
    ((u x).A a).br ((u x).A b) - insertJ (u x).I ((u x).r.get a b)
  have hv : (unsplitAt u x Y).F = two v := by
    refine Prod.ext (funext ?_) (funext ?_) <;> intro k <;> fin_cases k <;> rfl
  have vs (a b) : v a b = -v b a := by
    have comm (s t : TAlg) : s.br t = -(t.br s) := by
      apply TAlg.mat_injective
      rw [TAlg.mat_neg, TAlg.mat_br, TAlg.mat_br, neg_sub]
    have neg (s : Tcr) (m : LorAlg) : insertJ s (-m) = -(insertJ s m) := by vring
    dsimp only [v]
    rw [comm, Two.get_flip, neg]
    abel
  rw [hv, get_two vs, F, pd_rawConn hu, pd_rawConn hu]
  dsimp only [v, rawConn, Raw.conn]
  rw [TAlg.mat_sub, TAlg.mat_add, TAlg.mat_sub, TAlg.mat_br, ← add_sub_assoc]

lemma F_eq_zero_iff (Y : Current) :
    (unsplitAt u x Y).F = 0 ↔
      ∀ i j, F (rawConn u) x i j = (insertJ (u x).I ((u x).r.get i j)).mat := by
  have z (i j : Fin 4) : (0 : Two TAlg).get i j = 0 := by
    fin_cases i <;> fin_cases j <;> first | rfl | exact neg_zero
  constructor
  · intro h i j
    rw [← sub_eq_zero, ← F_mat hu Y, h, z, TAlg.mat_zero]
  · intro h
    refine Two.ext fun i j => TAlg.mat_injective ?_
    rw [F_mat hu, h, sub_self, z, TAlg.mat_zero]

end

lemma unsplitAt_congr {u v : V 4 → Raw} {x : V 4} (he : u =ᶠ[𝓝 x] v) (Y : Current) :
    unsplitAt u x Y = unsplitAt v x Y := by
  have p {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Raw → E) :
      parts (fun z => f (u z)) x = parts (fun z => f (v z)) x :=
    funext fun _ => (he.fun_comp f).pd_eq
  unfold unsplitAt
  rw [p Raw.I, p Raw.A, p Raw.r, he.eq_of_nhds]

lemma Exact.congr {u v : V 4 → Raw} {x : V 4} {κ : ℝ} {Y : Current}
    (h : Exact u κ x Y) (he : v =ᶠ[𝓝 x] u) : Exact v κ x Y :=
  ⟨by rw [he.eq_of_nhds]; exact h.det,
    by rw [he.eq_of_nhds]; exact h.normEq, (unsplitAt_congr he _).trans h.eqn⟩

lemma insertJ_mulVec_X (i : Tcr) (m : LorAlg) : (insertJ i m).mat *ᵥ X = 0 := by
  simp only [TAlg.mulVec_X]
  vring

lemma insertJ_mulVec_i (i : Tcr) (m : LorAlg) : (insertJ i m).mat *ᵥ i.vec = 0 := by
  simp only [TAlg.mulVec_vec]
  vring

lemma pair_insertJ {v w : V 6} (hv : v 0 = 0) (hw : w 0 = 0)
    (i : Tcr) (m : LorAlg) :
    pair v ((insertJ i m).mat *ᵥ w) =
      i.Ω * mdot (middle v) (m.act (middle w)) := by
  simp only [pair_slots, TAlg.mulVec_top, TAlg.middle_mulVec, hv, hw, ← mdot_eq_bil,
    zero_mul, zero_smul]
  vring

section
variable {u : V 4 → Raw} {x : V 4} {Y : Current}
    (hu : DifferentiableAt ℝ u x) (hf : (unsplitAt u x Y).F = 0)
include hu hf

lemma K_of_F : K (rawConn u) x = 0 := by
  funext i j
  rw [K, (F_eq_zero_iff hu Y).mp hf, insertJ_mulVec_X]
  rfl

lemma FI_of_F (i j : Fin 4) : F (rawConn u) x i j *ᵥ rawTr u x = 0 := by
  rw [(F_eq_zero_iff hu Y).mp hf, rawTr, insertJ_mulVec_i]

lemma wCurv_of_F : wCurv (rawConn u) x = (u x).I.Ω • (u x).d := by
  have he (k) : e (rawConn u x) k 0 = 0 := ((u x).skew_conn k).mulVec_X_zero
  have hm (k) : middle (e (rawConn u x) k) = ((u x).A k).e :=
    TAlg.middle_mulVec_X _
  funext l k i j
  rw [wCurv, (F_eq_zero_iff hu Y).mp hf, pair_insertJ (he l) (he k), hm, hm, ← Raw.d_mdot]
  rfl

end

namespace Exact

variable {u : V 4 → Raw} {x : V 4} {κ : ℝ} {Y : Current} (h : Exact u κ x Y)
include h

lemma parallel (hu : DifferentiableAt ℝ u x) : D (rawConn u) (rawTr u) x = 0 :=
  (E_eq_zero_iff hu Y).mp (by rw [h.eqn]; rfl)

lemma pair_self : pair (rawTr u x) (rawTr u x) = κ :=
  (Tcr.pair_vec _ _).trans h.normEq

lemma slice {t : ℝ} {y : V 3} (he : tx t y = x) (hu : DifferentiableAt ℝ u x) :
    SliceCons (fun z => (u (tx t z)).spatial) y (Y 0) := by
  subst x
  exact sliceCons_of_unsplit hu h.eqn

end Exact

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE
