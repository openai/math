module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanBridgeCurv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen

/-!
# CEFE geometry: spin, conservation, physical density

From torsion we recover the spin coefficients. Conservation as used in the
CEFE propagation system is then the appropriate geometric divergence.
Completes the provider for `BridgeAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise

open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open _root_.Matrix
open Cartan

namespace Spin
open scoped VRing

/-! ## Moving frame identities -/

def gradLeg (m : V 4 → Mat 4 4) (w : Frm LorAlg) (x : V 4) (i : Fin 4) : Mat 4 4 :=
  pd i m x + (w i).mat * m x

structure Adapted (m : V 4 → Mat 4 4) (w : Frm LorAlg) (x : V 4) : Prop where
  diff : DifferentiableAt ℝ m x
  det : (m x).det ≠ 0
  symm (i j : Fin 4) : (gradLeg m w x i).col j = (gradLeg m w x j).col i

def gFrame (m : V 4 → Mat 4 4) (z : V 4) := pull (eta 4) (m z)
def coef (m : V 4 → Mat 4 4) (w : Frm LorAlg) (x : V 4) (i : Fin 4) : Mat 4 4 :=
  (m x)⁻¹ * gradLeg m w x i

variable {m : V 4 → Mat 4 4} {w : Frm LorAlg} {x : V 4}

lemma col_mul' (a b : Mat 4 4) (i : Fin 4) : (a * b).col i = a *ᵥ b.col i := rfl
lemma col_add' (a b : Mat 4 4) (i : Fin 4) : (a+b).col i = a.col i + b.col i := rfl

namespace Adapted
open scoped TensorRing.Gen

local notation "g" => gFrame m
local notation "G" => coef m w x

variable (h : Adapted m w x)
include h

lemma tors (i j k : Fin 4) : G i k j = G j k i := by
  change (_ *ᵥ (gradLeg _ _ _ i).col j) k = (_ *ᵥ (gradLeg _ _ _ j).col i) k
  rw [h.symm]

lemma pd_m (i : Fin 4) : pd i m x = m x * G i - (w i).mat * m x := by
  rw [coef, ← Matrix.mul_assoc, mat_mul_inv h.det, one_mul, gradLeg, add_sub_cancel_right]

lemma gd : (g x).det ≠ 0 := det_pull_eta h.det

lemma dg : DifferentiableAt ℝ g x :=
  (h.diff.matrix_transpose.matrix_mul (differentiableAt_const _)).matrix_mul h.diff

lemma pd_g (i : Fin 4) : pd i g x = (G i)ᵀ * g x + g x * G i := by
  unfold gFrame pull
  rw [pd_matrix_mul (h.diff.matrix_transpose.matrix_mul (differentiableAt_const _)) h.diff,
    pd_matrix_mul h.diff.matrix_transpose (differentiableAt_const _),
    pd_matrix_transpose h.diff, pd_const, mul_zero, add_zero, h.pd_m]
  simp only [transpose_sub, transpose_mul, Matrix.sub_mul, Matrix.mul_sub]
  rw [Matrix.mul_assoc _ (w i).matᵀ, lorSkew_iff.mp (w i).lorSkew_mat]
  simp only [Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg]
  abel

lemma pd_inv (i : Fin 4) :
    pd i (fun z => (g z)⁻¹) x = -((g x)⁻¹ * (G i)ᵀ + G i * (g x)⁻¹) := by
  rw [pd_matrix_inv h.dg h.gd, h.pd_g, Matrix.mul_add, Matrix.add_mul,
    ← Matrix.mul_assoc _ _ (G i), mat_inv_mul h.gd, one_mul,
    Matrix.mul_assoc, Matrix.mul_assoc, mat_mul_inv h.gd, mul_one]

lemma pd_det_eq (i : Fin 4) :
    pd i (fun z => (m z).det) x = (m x).det * (G i).trace := by
  have tr : (w i).mat.trace = 0 := by
    rw [trace, Fin.sum_univ_four]
    change (0:ℝ) + 0 + 0 + 0 = 0; simp
  rw [pd_det h.diff h.det, h.pd_m, Matrix.mul_sub, ← Matrix.mul_assoc, mat_inv_mul h.det,
    one_mul, trace_sub, trace_mul_comm, Matrix.mul_assoc, mat_mul_inv h.det, mul_one, tr, sub_zero]

omit h in
lemma sym : (g x).IsSymm := (isSymm_eta 4).pull _

lemma christ (i j k : Fin 4) : Coord.christ g x k i j = G i k j := by
  calc
    _ = ((g x)⁻¹ * (g x * G i)) k j := by
      simp only [Coord.christ, h.pd_g, Matrix.add_apply, mul_apply, transpose_apply]
      tensor_ring! [h.tors, (sym (m := m) (x := x)).apply]
    _ = _ := by rw [← Matrix.mul_assoc, mat_inv_mul h.gd, one_mul]

def raiseM (m s : V 4 → Mat 4 4) (z : V 4) : Mat 4 4 :=
  (gFrame m z)⁻¹ * (s z)ᵀ * (gFrame m z)⁻¹

def flux (m s : V 4 → Mat 4 4) (z : V 4) : Mat 4 4 :=
  (m z).det • (m z * raiseM m s z)

def nab (m s : V 4 → Mat 4 4) (x : V 4) (i : Fin 4) : Mat 4 4 :=
  Matrix.of (Coord.nabla (gFrame m) s x i)

lemma nab_eq (s : V 4 → Mat 4 4) (i : Fin 4) :
    nab m s x i = pd i s x - ((G i)ᵀ * s x + s x * G i) := by
  ext
  simp only [nab, Coord.nabla, h.christ, of_apply, Matrix.sub_apply, Matrix.add_apply,
    mul_apply, transpose_apply]
  tensor_ring!

variable {s : V 4 → Mat 4 4} (hs : DifferentiableAt ℝ s x)
include hs

lemma diff_raise : DifferentiableAt ℝ (raiseM m s) x :=
  ((h.dg.matrix_inv h.gd).matrix_mul hs.matrix_transpose).matrix_mul (h.dg.matrix_inv h.gd)

lemma diff_flux : DifferentiableAt ℝ (flux m s) x :=
  h.diff.matrix_det.smul (h.diff.matrix_mul (h.diff_raise hs))

lemma pd_raise (i : Fin 4) :
    pd i (raiseM m s) x =
      (g x)⁻¹ * (nab m s x i)ᵀ * (g x)⁻¹ - G i * raiseM m s x - raiseM m s x * (G i)ᵀ := by
  have di := h.dg.matrix_inv h.gd
  rw [h.nab_eq]
  unfold raiseM
  rw [pd_matrix_mul (di.matrix_mul hs.matrix_transpose) di, pd_matrix_mul di hs.matrix_transpose,
    h.pd_inv, pd_matrix_transpose hs, transpose_sub, transpose_add, transpose_mul, transpose_mul,
    transpose_transpose]
  simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_assoc]
  abel

lemma pd_flux (i : Fin 4) :
    pd i (flux m s) x + (w i).mat * flux m s x =
      (G i).trace • flux m s x - flux m s x * (G i)ᵀ +
      (m x).det • (m x * (g x)⁻¹ * (nab m s x i)ᵀ * (g x)⁻¹) := by
  unfold flux
  rw [pd_fun_smul h.diff.matrix_det (h.diff.matrix_mul (h.diff_raise hs)),
    pd_matrix_mul h.diff (h.diff_raise hs), h.pd_m, h.pd_det_eq, h.pd_raise hs]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  module

lemma div_flux :
    ∑ i, (pd i (flux m s) x + (w i).mat * flux m s x).col i =
      (m x).det • (m x *ᵥ (g x)⁻¹ *ᵥ Coord.div g s x) := by
  ext
  simp only [h.pd_flux hs, Coord.div, nab, Finset.sum_apply, col_apply, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, mul_apply, transpose_apply, of_apply, Pi.smul_apply,
    smul_eq_mul, trace, diag_apply, mulVec, dotProduct]
  tensor_ring! [h.tors, (sym (m := m) (x := x)).inv.apply]

end Adapted

def cols : Mat 4 4 →L[ℝ] Frm (V 4) :=
  LinearMap.toContinuousLinearMap ⟨⟨Matrix.col, fun _ _ => rfl⟩, fun _ _ => rfl⟩

lemma pd_col (hm : DifferentiableAt ℝ m x) (i j : Fin 4) :
    pd i (fun z => (m z).col j) x = (pd i m x).col j := by
  exact pd_clm_comp ((ContinuousLinearMap.proj j).comp cols) hm

namespace Adapted

lemma conservation (h : Adapted m w x)
    {s : V 4 → Mat 4 4} (hs : DifferentiableAt ℝ s x) (hy : ∀ᶠ z in 𝓝 x, (s z).IsSymm) :
    let Y := fun z => current (m z) (s z)
    d₃ (parts Y x) + (sum4 fun i => (w i).act (Y x i)) =
      (m x).det • (m x *ᵥ (gFrame m x)⁻¹ *ᵥ Coord.div (gFrame m) s x) := by
  intro Y
  have he : Y =ᶠ[𝓝 x] (fun z => cols (flux m s z)) := by
    filter_upwards [hy] with z hz
    refine legsMat_injective ?_
    change legsMat (current _ _) = legsMat (flux m s z).col
    rw [legsMat_current, legsMat_cols, flux, raiseM, hz.eq,
      Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
    rfl
  rw [← h.div_flux hs, d₃, sum4_eq, sum4_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [col_add', col_mul', LorAlg.mat_mulVec, parts, he.pd_eq, he.eq_of_nhds]
  exact congrArg (fun y => y i + _) (pd_clm_comp cols (h.diff_flux hs))

end Adapted

/-! ## Corrected spin -/

def L (a : Raw) : V 4 := fun i => (a.A i).lam
def boost (a : Raw) := a.cof *ᵥ a.metric⁻¹ *ᵥ L a
def spin (a : Raw) (i : Fin 4) := (a.A i).γ - skew (a.A i).e (boost a)

lemma mdot_leg (a : Raw) (i j : Fin 4) :
    mdot (a.A i).e (a.A j).e = a.metric i j := by
  rw [Raw.metric, pull_apply, mdot_eq_bil]; rfl

lemma mdot_boost {a : Raw} (hd : a.cof.det ≠ 0) (i : Fin 4) :
    mdot (boost a) (a.A i).e = (a.A i).lam := by
  have h : a.cofᵀ *ᵥ eta 4 *ᵥ boost a = L a := by
    rw [boost, mulVec_mulVec, mulVec_mulVec]
    exact mulVec_inv_mulVec₀ (Raw.det_metric hd) _
  rw [mdot_eq_bil, bil_comm (isSymm_eta 4)]
  exact congrFun h i

private lemma skew_act (u v w : V 4) :
    (skew u v).act w = mdot v w • u - mdot u w • v := by vring

lemma spin_act (a : Raw) (i : Fin 4) (v : V 4) :
    (spin a i).act v = (a.A i).γ.act v -
      (mdot (boost a) v • (a.A i).e - mdot (a.A i).e v • boost a) := by
  have sub (m n : LorAlg) : (m - n).act v = m.act v - n.act v := by vring
  rw [spin, sub, skew_act]

lemma spin_leg {a : Raw} (hd : a.cof.det ≠ 0) (i j : Fin 4) :
    (spin a i).act (a.A j).e = (a.A i).γ.act (a.A j).e - L a j • (a.A i).e +
      a.metric i j • boost a := by
  rw [spin_act, mdot_leg, mdot_boost hd, L]
  abel

def mat (u : V 4 → Raw) (z : V 4) := (u z).cof

def legMap : Frm TAlg →L[ℝ] Mat 4 4 :=
  LinearMap.toContinuousLinearMap
    ⟨⟨fun a => legsMat (fun j => (a j).e), fun _ _ => rfl⟩, fun _ _ => rfl⟩

variable {u : V 4 → Raw}

lemma diff_mat (hu : DifferentiableAt ℝ u x) : DifferentiableAt ℝ (mat u) x :=
  legMap.differentiableAt.comp x
    (show DifferentiableAt ℝ (fun z => (u z).A) x from hu.snd.fst)

lemma pd_mat (hu : DifferentiableAt ℝ u x) (i j : Fin 4) :
    (pd i (mat u) x).col j = (pd i (fun z => (u z).A) x j).e :=
  congrArg (fun M => M.col j) (pd_clm_comp legMap
    (show DifferentiableAt ℝ (fun z => (u z).A) x from hu.snd.fst))

lemma mat_col (u : V 4 → Raw) (x : V 4) (j : Fin 4) :
    (mat u x).col j = ((u x).A j).e := rfl

lemma residual_F (hu : DifferentiableAt ℝ u x) (Y : Current) (i j : Fin 4) :
    (unsplitAt u x Y).F.get i j =
      pd i (fun z => (u z).A) x j - pd j (fun z => (u z).A) x i + ((u x).A i).br ((u x).A j) -
      insertJ (u x).I ((u x).r.get i j) := by
  apply TAlg.mat_injective
  rw [F_mat hu, F, pd_rawConn hu, pd_rawConn hu, TAlg.mat_sub, TAlg.mat_add, TAlg.mat_sub,
    TAlg.mat_br, ← add_sub_assoc]
  rfl

lemma gradLeg_alt (hu : DifferentiableAt ℝ u x) (hd : (u x).cof.det ≠ 0)
    (i j : Fin 4) :
    (gradLeg (mat u) (spin (u x)) x i).col j - (gradLeg (mat u) (spin (u x)) x j).col i =
      ((unsplitAt u x 0).F.get i j).e := by
  have hg : (u x).metric i j = (u x).metric j i :=
    ((isSymm_eta _).pull (u x).cof).apply j i
  have aux (a b c d : TAlg) (I : Tcr) (r : LorAlg) :
      (a - b + c.br d - insertJ I r).e =
        a.e - b.e + (c.γ.act d.e - d.γ.act c.e + c.lam • d.e - d.lam • c.e) - 0 := rfl
  simp only [gradLeg, col_add', pd_mat hu, col_mul', mat_col, LorAlg.mat_mulVec, spin_leg hd, hg,
    L, residual_F hu, aux]
  abel

lemma adapted (hu : DifferentiableAt ℝ u x) (hd : (u x).cof.det ≠ 0)
    (hf : ∀ i j, ((unsplitAt u x 0).F.get i j).e = 0) :
    Adapted (mat u) (spin (u x)) x :=
  ⟨diff_mat hu, hd, fun i j => sub_eq_zero.mp ((gradLeg_alt hu hd i j).trans (hf i j))⟩

lemma spin_torsion {u : V 4 → Raw} {x : V 4}
    (hu : DifferentiableAt ℝ u x) (hd : (u x).cof.det ≠ 0)
    (hf : ∀ i j, ((unsplitAt u x 0).F.get i j).e = 0)
    (i j : Fin 4) :
  let γ := ((u x).A i).γ
  let L := fun a => ((u x).A a).lam
  let e := fun z a => ((u z).A a).e
  let m := (u x).cof
  let g := (cap u).g
  pd i (fun z => e z j) x + γ.act (e x j) =
    m *ᵥ (fun k => Coord.christ g x k i j) + L j • e x i -
      g x i j • (m *ᵥ (g x)⁻¹ *ᵥ L) := by
  intro γ l e m g
  have h := adapted hu hd hf
  have hg : (fun k => Coord.christ g x k i j) = (coef (mat u) (spin (u x)) x i).col j :=
    funext <| h.christ i j
  rw [hg]
  change pd i (fun z => (mat u z).col j) x + ((u x).A i).γ.act ((u x).A j).e =
    mat u x *ᵥ _ + L (u x) j • ((u x).A i).e - (u x).metric i j • boost (u x)
  rw [pd_col h.diff, h.pd_m]
  have col_sub (a b : Mat 4 4) : (a - b).col j = a.col j - b.col j := rfl
  rw [col_sub, col_mul', col_mul', mat_col, LorAlg.mat_mulVec, spin_leg hd]
  abel

lemma spin_current (a : Raw) (hd : a.cof.det ≠ 0) (Y : Current) :
    (sum4 fun i => (a.A i).γ.act (Y i) - (a.A i).lam • Y i) =
      (sum4 fun i => (spin a i).act (Y i)) + (asymSource a.cof.col Y).act (boost a) -
        traceSource a.cof.col Y • boost a := by
  let actV : LorAlg →ₗ[ℝ] V 4 :=
    ⟨⟨fun m => m.mat *ᵥ boost a, by
      intro m n
      rw [LorAlg.mat_add, add_mulVec]⟩, by
      intro r m
      change (r • m).mat *ᵥ _ = r • (m.mat *ᵥ _)
      rw [LorAlg.mat_smul, smul_mulVec]⟩
  have act (m) : actV m = m.act (boost a) := LorAlg.mat_mulVec ..
  rw [← act (asymSource ..)]
  simp only [asymSource, traceSource, sum4_eq, map_sum, Finset.sum_smul,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have comm v : mdot v (boost a) = mdot (boost a) v := by
    rw [mdot_eq_bil, mdot_eq_bil, bil_comm (isSymm_eta 4)]
  rw [act, skew_act, spin_act, show a.cof.col i = (a.A i).e from rfl, comm, comm, mdot_boost hd]
  abel

lemma consError_current {u : V 4 → Raw} {s : V 4 → Mat 4 4} {x : V 4} {c : ℝ}
    (hu : DifferentiableAt ℝ u x) (hd : (u x).cof.det ≠ 0)
    (hs : DifferentiableAt ℝ s x) (hy : ∀ᶠ z in 𝓝 x, (s z).IsSymm)
    (ht : (u x).cof.det * metricTrace (u x).metric (s x) = (u x).I.Ω * c)
    (he : ∀ i, ((unsplitAt u x 0).E i).Ω = 0)
    (hf : ∀ i j, ((unsplitAt u x 0).F.get i j).e = 0) :
  let Y := fun z => current (u z).cof (s z)
  consError (u x).I (u x).A (Y x) c (d₃ (parts Y x)) =
    (u x).cof *ᵥ (u x).metric⁻¹ *ᵥ
      ((u x).cof.det • Coord.div (cap u).g s x + c • parts (cap u).Ω x) := by
  intro Y
  have tr : traceSource (u x).cof.col (Y x) = _ := (traceSource_current _ hd).trans ht
  have asym : asymSource (u x).cof.col (Y x) = 0 := asymSource_current _ _ hy.self_of_nhds
  have con : d₃ (parts Y x) + (sum4 fun i => (spin (u x) i).act (Y x i)) =
      (u x).cof.det • ((u x).cof *ᵥ (u x).metric⁻¹ *ᵥ Coord.div (cap u).g s x) :=
    (adapted hu hd hf).conservation hs hy
  rw [consError, spin_current _ hd, tr, asym, ← LorAlg.mat_mulVec, LorAlg.mat_zero, zero_mulVec,
    add_zero, ← add_sub_assoc, con, boost, ← normal_from_scale hu hd he]
  unfold L
  simp only [mulVec_add, mulVec_smul]
  module

end Spin

namespace Density

variable {A : Conn} {I : V 4 → V 6} {x : V 4}
    (ha : Regular A 1 x) (hi : ContDiffAt ℝ 1 I x)
    (hp : ∀ᶠ z in 𝓝 x, D A I z = 0)
include ha hi hp

lemma zero_of_omega (ho : omegaOf I =ᶠ[𝓝 x] fun _ => 0) :
    I x = 0 := by
  have he (j : Fin 4) : ∀ᶠ z in 𝓝 x, pair (I z) (e (A z) j) = 0 := by
    filter_upwards [ho.eventuallyEq_nhds, hp, hi.eventually (by decide),
      ha.eventually_good] with z oz pz iz az
    rw [Cartan.pair_comm, ← (topEq_iff az (iz.differentiableAt (by decide))).mp
      (WeakScale.of_parallel pz).top, oz.pd_eq, pd_const]
  have hm := ha.good.basis.eq_smul
    (show pair X (I x) = 0 by rw [pair_X_left]; exact ho.eq_of_nhds)
    (fun j => by rw [Cartan.pair_comm]; exact (he j).self_of_nhds)
  have hz : pair (Y (A x)) (I x) • toMetric A x = 0 := by
    ext i j
    have h := pair_D_of_const i (ha.good.sk i) (hi.differentiableAt (by decide))
      (ha.diff_frame j) (he j)
    rw [hp.self_of_nhds, Pi.zero_apply, pair_zero_right, neg_zero, hm, pair_smul_left,
      ← diffE, ha.X_diffE, mul_neg, neg_eq_zero] at h
    exact h
  rw [hm, (smul_eq_zero.mp hz).resolve_right (fun h =>
    ha.met.det_ne (by rw [h, det_zero])), zero_smul]

lemma near_zero (hz : I x = 0) : I =ᶠ[𝓝 x] fun _ => 0 := by
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp
    (hp.and ((ha.cd.eventually (by decide)).and (hi.eventually (by decide))))
  filter_upwards [Metric.ball_mem_nhds x hr] with z hz'
  let v := z - x
  let y (t : ℝ) := x + t • v
  have dy (t) : HasDerivAt y v t := by
    have dv : HasDerivAt (fun r : ℝ => r • v) v t :=
      (ContinuousLinearMap.toSpanSingleton ℝ v).hasFDerivAt
    exact dv.const_add x
  have inb t (ht : t ∈ Icc (0:ℝ) 1) : y t ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_eq_norm_sub, show y t - x = t • v by simp [y],
      norm_smul_of_nonneg ht.1]
    refine lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht.2) ?_
    rwa [Metric.mem_ball, dist_eq_norm_sub] at hz'
  let u t := I (y t)
  let f t p := -(evalOne (A (y t)) v *ᵥ p)
  have u0 : u 0 = 0 := by simp [u, y, hz]
  suffices EqOn u 0 (Icc (0:ℝ) 1) by
    simpa [u, y, v] using this (right_mem_Icc.mpr zero_le_one)
  refine ode_zero f isPreconnected_Icc (left_mem_Icc.mpr zero_le_one) u0 ?_ ?_ ?_ ?_
  · intros; simp only [f, mulVec_add, neg_add]
  · intros; simp only [f, mulVec_smul, smul_neg]
  · intro p t ht
    exact ((cd_evalOne ((hb (inb t ht)).2.1) contDiffAt_const).continuousAt.comp
      (dy t).continuousAt |>.matrix_mulVec continuousAt_const).neg.continuousWithinAt
  · intro t ht
    obtain ⟨pd0, _, ci⟩ := hb (inb t ht)
    have de i : pd i I (y t) = -(A (y t) i *ᵥ I (y t)) :=
      eq_neg_of_add_eq_zero_left (congrFun pd0 i)
    have vel : fderiv ℝ I (y t) v = f t (u t) := by
      simp only [fderiv_apply_eq_sum_pd, de, smul_neg, Finset.sum_neg_distrib,
        f, u, evalOne_mulVec]
      rfl
    rw [← vel]
    exact ((ci.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t
      (dy t)).hasDerivWithinAt

lemma closed_iff : x ∈ closure {z | omegaOf I z ≠ 0} ↔ I x ≠ 0 := by
  rw [mem_closure_iff_frequently]
  refine not_congr ?_
  constructor
  · intro hh
    exact zero_of_omega ha hi hp (hh.mono fun _ => not_not.mp)
  · intro hz
    filter_upwards [near_zero ha hi hp hz] with z ez
    simp [omegaOf, ez]

end Density

theorem bridge [CurvatureAPI] [CoreAPI] : BridgeAPI where
  resH_iff := Manufacture.resH_test
  cd_peel := Manufacture.cd_peel
  make_congr := Manufacture.make_congr
  make_conn := Manufacture.make_conn
  cd_make := Manufacture.cd_make
  make_exact := Manufacture.make_exact
  recover := Manufacture.recover
  physEq_zero_iff := Manufacture.physEq_zero_iff
  vac_of_exact := Manufacture.vac_exact
  consError_current := Spin.consError_current
  spin_torsion := Spin.spin_torsion
  dense_iff {u x} hu hd he := by
    have hp : ∀ᶠ z in 𝓝 x, D (rawConn u) (rawTr u) z = 0 := by
      filter_upwards [hu.eventually (by decide), he] with z cz ez
      exact (E_eq_zero_iff (cz.differentiableAt (by decide)) 0).mp ez
    have h := Density.closed_iff (regular_rawConn hu hd) (cd_rawTr hu) hp
    have hz : Tcr.vec 0 = 0 := Tcr.vecCL.map_zero
    rw [rawTr_omega, rawTr, ← hz, Tcr.vec_injective.ne_iff] at h
    exact h
  cd_unsplitAt := Manufacture.cd_unsplitAt

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CEFE.bridge

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE
