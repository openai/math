module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.WaveOutput
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.PrimitivesAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F.Energy
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.PrimitivesProof
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.IsTurn.TurnWave
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F.Spectrum
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFEPolynomial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing

/-!
# Frozen-frame diagonalization

For fixed background coframe and spatial frequency:

* block structure of the principal symbol (`gen`);
* exact diagonalization, with two waves and two quiet rates;
* persistence of exact waves even as one varies the coframe in
  the quasilinear slots -- but *not* the coframe in the gauges;
* Fence data (for the later energy argument);
* scaling, smoothness, rotation covariance.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix SmoothBranching.PolyFamily

open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

open SmoothBranching.CEFE SmoothBranching.CEFE.Wave SmoothBranching.Micro SmoothBranching.Stat.Rf
local notation "ii" => Complex.I

/-! ## Generator algebra at unit frequency

This and the Fence construction are analogous to
`Stat.Rf.F.Spectrum`, with a simpler field list.

* Leg-to-leg block: scalar −2. Leg-to-spin: zero.
* Spin block: encoded by a real generation law affine in the desired
  damping root. On the reference frame, the subspace not detected by
  the TT readings is damped at rate 1.
* Right wave map on the reference frame.
* On a perturbed (possibly tilted) frame, using its new roots and waves
  but old gauge feedbacks: these trial waves solve modulo Leg plus
  longitudinal Spin; the longitudinal block is still damped at rate 1.
-/

section
open scoped SmoothBranching.VRing

open SmoothBranching.CEFE.Wave.FeedbackAPI
open SmoothBranching.Stat.Rf.F (size normal phi)

section
variable [FeedbackAPI] [LiftAPI]
  {m : Mat 4 4} {ξ : V 3} (hm : Adapt m) (hξ : ξ ≠ 0)
include hm hξ

lemma topU₀_song (σ v) :
    topU₀ m ξ *ᵥ song m σ ξ v =
    ii • enc (pwSpin m σ ξ v, wedgeK (join 0 ξ) (pwLeg m σ ξ v)) := by
  simp only [topU₀, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, topSpin_song hm hξ,
    topLeg_song hm hξ, symD_enc, Matrix.mulVec_smul, inLeft_enc, inRight_enc,
    ← smul_add, ← map_add]
  simp

omit [LiftAPI] in
lemma derivSpin_song (σ v) :
    symD _ ξ *ᵥ (topSpin m ξ *ᵥ song m σ ξ v) =
    -enc (wedgeK (join 0 ξ) (pwSpin m σ ξ v)) := by
  rw [topSpin_song hm hξ, Matrix.mulVec_smul, symD_enc, smul_smul, Complex.I_mul_I,
    neg_one_smul]

omit [LiftAPI] in
lemma topU₁_song (σ v) :
    topU₁ m ξ *ᵥ song m σ ξ v =
    -(inRight Leg (Two LorAlg) *ᵥ enc (wedgeK (join 0 ξ) (pwSpin m σ ξ v))) := by
  rw [topU₁, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    derivSpin_song hm hξ, Matrix.mulVec_neg]

omit [FeedbackAPI] in
lemma tors_wave_sp (σ v) :
    tors m (pwSpin m σ ξ v, wedgeK (join 0 ξ) (pwLeg m σ ξ v)) =
    -(phi m σ ξ • tail (pwLeg m σ ξ v), 0) := by
  have h := tors_wave hm.toTimeFrame hξ σ v
  rw [F.root_join, wedgeK_mixed, tors] at h
  dsimp only at h
  rw [add_right_comm] at h
  exact eq_neg_of_add_eq_zero_left h

end

section

variable (m M : Mat 4 4) (ξ : V 3)

def tSlot : MatC State Out₁ := mtx (tors M) * topU₀ m ξ

def hSlot : MatC State Out₀ := mtx (hout M) * (symD _ ξ * topSpin m ξ)

/-- Generator with updated frame M but unperturbed gauge m. -/
def gen : MatC State State :=
  topV₁ m ξ * tSlot m M ξ + topV₀ m ξ * hSlot m M ξ

lemma topV₁_enc (x) : topV₁ m ξ *ᵥ enc (x, 0) = -(eucl ξ • enc (x, 0)) := by
  simp only [topV₁, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, mSnd_enc,
    map_zero, Matrix.mulVec_zero, mFst_enc, zero_sub, Matrix.mulVec_neg, inLeft_enc, smul_neg]

lemma topV₀_enc (x) : topV₀ m ξ *ᵥ enc (x, 0) = -enc (0, x) := by
  simp only [topV₀, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, mSnd_enc, map_zero,
    Matrix.mulVec_zero, mFst_enc, zero_sub, Matrix.mulVec_neg, inRight_enc]

lemma gen_song [FeedbackAPI] [LiftAPI] [MaxwellAPI]
    (hm : Adapt m) (hξ : ξ ≠ 0) (σ v) :
    gen m m ξ *ᵥ song m σ ξ v = (ii * phi m σ ξ) • song m σ ξ v := by
  simp only [gen, tSlot, hSlot, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
    topU₀_song hm hξ, derivSpin_song hm hξ, Matrix.mulVec_smul, Matrix.mulVec_neg,
    mtx_enc (lin_tors _), mtx_enc (lin_hout _), tors_wave_sp hm hξ,
    hout_wave_sp hm.toTimeFrame hξ, map_neg, neg_neg, topV₁_enc, topV₀_enc]
  rw [song, smul_add, smul_comm (ii * _) ii, mul_smul, mul_smul, smul_smul ii ii,
    Complex.I_mul_I, neg_one_smul]
  simp only [Complex.coe_smul, ← map_smul enc (_ : ℝ), Prod.smul_mk, smul_zero,
    smul_comm (eucl ξ) (phi m σ ξ)]

end

/-! ### Damp the leg -/

section

variable {m M : Mat 4 4} {ξ : V 3} (hu : eucl ξ = 1)
  {v : CV State} (hv : ∀ c, (probe c v).2 = 0)
include hu hv

private lemma probe_tSlot (c) :
    let x := (probe (c*ii) v).1
    let b := probe (c*ii) (timeLeg m ξ *ᵥ (mFst LegSp SpinSp *ᵥ v))
    probe c (tSlot m M ξ *ᵥ v) = (-long3 ξ b, cross3 ξ x) := by
  have hs : mSnd LegSp SpinSp *ᵥ v = 0 :=
    probe_ext fun _ => by rw [probe_mSnd, hv, map_zero]
  have aux (y) : tors M (0, y) = y := by
    rw [tors, add_eq_left]; vring
  simp only [tSlot, topU₀, topSpin, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hs,
    Matrix.mulVec_zero, zero_add, probe_mtx (lin_tors M), probe_inRight, aux, probe_symD]
  simp only [topLeg, hu, inv_one, one_smul, ← Matrix.mulVec_mulVec, Matrix.add_mulVec,
    map_add, probe_temporal, probe_spatial, probe_mFst, join_parts, wedgeK_join, tail_join,
    zero_smul, zero_sub]
  rfl

end

lemma ne_of_eucl_one {ξ : V 3} (hu : eucl ξ = 1) : ξ ≠ 0 := by
  rintro rfl
  simp [eucl] at hu

section

variable [FeedbackAPI] {m M : Mat 4 4} {ξ : V 3} (hm : Adapt m) (hu : eucl ξ = 1)
  {v : CV State} (hv : ∀ c, (probe c v).2 = 0)
include hm hu hv

private lemma leg_damp (c) :
    let b := tSlot m M ξ *ᵥ v
    probe c (twist m ξ *ᵥ (mSnd LegSp LegSp *ᵥ b) - mFst LegSp LegSp *ᵥ b) =
    -((2:ℝ) • (probe c v).1) := by
  have e (s) (x : LegSp) :
      -cross3 (legVec m ξ s) (cross3 ξ x) +
        long3 ξ (contract3 (legVec m ξ s) x) = s • x := by
    have idt (u : V 3) :
        -cross3 u (cross3 ξ x) + long3 ξ (contract3 u x) = dot u ξ • x := by vring
    rw [idt, legVec_dot hm (ne_of_eucl_one hu)]
  have lin : IsLinearMap ℝ (long3 ξ : V 4 → LegSp) := by poly_fam
  unfold legVec at e
  simp only [map_sub, twist, legVec, probe_damp (response_twist.lin _ _ _), probe_mSnd,
    probe_mFst, probe_tSlot hu hv]
  rw [sub_neg_eq_add]
  simp only [timeLeg, legVec, probe_damp (response_contract.lin _ _ _), probe_mFst]
  rw [lin.map_add, lin.map_sub, add_add_add_comm, sub_add_sub_comm, e, e, e, zero_smul,
    zero_smul, zero_add, sub_zero]
  simp only [mul_assoc c, Complex.I_mul_I, mul_neg_one, probe_neg,
    Prod.fst_neg, smul_neg, hu, mul_one]

lemma gen_leg : gen m M ξ *ᵥ v = -((2:ℝ) • v) := by
  have hs : mSnd LegSp SpinSp *ᵥ v = 0 :=
    probe_ext fun _ => by rw [probe_mSnd, hv, map_zero]
  have h : hSlot m M ξ *ᵥ v = 0 := by
    simp only [hSlot, topSpin, ← Matrix.mulVec_mulVec, hs, Matrix.mulVec_zero]
  refine probe_ext fun c => ?_
  simp only [gen, topV₁, hu, one_smul, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, h,
    Matrix.mulVec_zero, add_zero, probe_inLeft, Matrix.sub_mulVec,
    leg_damp hm hu hv, map_neg, map_smul]
  exact Prod.ext rfl (by simp [hv])

end

/-! ### Real generation law for Spin -/

section

variable (m M : Mat 4 4) (ξ : V 3)

def kt (w : LorAlg × SpinSp) : Out₀ :=
  hout M (wedgeK (join 0 ξ) (join w.1 w.2))

lemma lin_kt : IsLinearMap ℝ (kt M ξ) := by poly_fam

lemma kt_first (b x) :
    (kt M ξ (b, x)).1 = EA M (kin M (join 0 ξ) (join b x)) := by
  simp only [kt, hout, hread, kin]

lemma kt_charge (b x) : (kt M ξ (b, x)).2 = KA M ξ x := by
  have h := charge_kin M (join 0 ξ) (join b x)
  rw [tail_join, tail_join] at h
  exact h

local notation "T" => Tfb m (size m true ξ) (normal m true ξ)
local notation "A" => Afb m (size m true ξ) (normal m true ξ)

def reGen (s : ℝ) (x : SpinSp) : SpinSp :=
  A s (KA M ξ x) - (kt M ξ (T s x, x)).1

lemma lin_reGen (s) : IsLinearMap ℝ (reGen m M ξ s) := by
  poly_fam [size, normal]

variable [FeedbackAPI] (hu : eucl ξ = 1)
include hu

lemma probe_hSlot (c v) :
    let x := (probe (c*ii) v).2
    let y := (probe (c*ii*ii) v).2
    probe c (hSlot m M ξ *ᵥ v) =
      kt M ξ (T 0 x + (T 1 y - T 0 y), x) := by
  simp only [hSlot, ← Matrix.mulVec_mulVec, probe_mtx (lin_hout _), probe_symD,
    topSpin, Matrix.add_mulVec, map_add, probe_temporal, probe_spatial, timeSpin,
    probe_damp (linear_Tfb _ _ _), probe_mSnd, hu, join_parts, kt]

lemma gen_spin (c v) :
    let x := (probe (c*ii) v).2
    let y := (probe (c*ii*ii) v).2
    (probe c (gen m M ξ *ᵥ v)).2 =
      reGen m M ξ 0 x + (reGen m M ξ 1 y - reGen m M ξ 0 y) := by
  simp only [gen, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, map_add, topV₁, topV₀,
    hu, one_smul, probe_inLeft, probe_inRight, Prod.snd_add, zero_add]
  simp only [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, map_sub, probe_mFst,
    addition, hu, probe_damp (linear_Afb _ _ _), probe_mSnd, probe_hSlot _ _ _ hu, kt_charge]
  have add (x y : SpinSp) :
      (T 0 x + (T 1 y - T 0 y), x) = (T 0 x, x) + ((T 1 y, y) - (T 0 y, y)) :=
    Prod.ext rfl (by simp)
  rw [add, (lin_kt ..).map_add, (lin_kt ..).map_sub, Prod.fst_add, Prod.fst_sub,
    add_sub_add_comm, sub_sub_sub_comm]
  rfl

end

/-! ### Real generation identities -/

section
variable [FeedbackAPI] {m M : Mat 4 4} {ξ : V 3}

/-- At the reference frame, this is just spatial generation in CEFE.
In particular the quiet part has pure damping. -/
lemma reGen_quiet (hm : Adapt m) (hξ : ξ ≠ 0) {x} (hx : ∀ σ, readTT m σ ξ x = 0) (s) :
    reGen m m ξ s x = s • x := by
  have mt := hm.toTimeFrame
  have hp (σ) : Wave.proj m (size m σ ξ) (normal m σ ξ) x = 0 := by
    have lin : IsLinearMap ℝ (fun v => tail (pwSpin m σ ξ v)) := by poly_fam [size, normal]
    change tail (pwSpin m σ ξ (readTT m σ ξ x)) = 0
    rw [hx]
    exact lin.map_zero
  have hq := hp (!true)
  rw [F.size_other hm hξ, F.normal_other hm hξ] at hq
  have h := spatialGen_eq hm (F.size_ne (σ := true) mt hξ)
    (F.normal_unit (σ := true) mt hξ) s x
  rw [hq, hp, smul_zero, smul_zero, zero_add, zero_add, sub_zero, sub_zero,
    spatialGen, F.freq_eq mt hξ, F.tail_root] at h
  rw [reGen, kt_first]
  exact h

variable [MaxwellAPI] (hM : TimeFrame M)
include hM

/-- Trial wave or longitudinal mode with a priori wrong temporal component. -/
lemma reGen_of_kt {x b z} (h : kt M ξ (b, x) = (z, 0)) (s) :
    reGen m M ξ s x =
      -z + long3 ξ (Tfb m (size m true ξ) (normal m true ξ) s x - b) := by
  have tm (d) : kt M ξ (d, 0) = (-long3 ξ d, 0) := by
    rw [kt, show wedgeK (join 0 ξ) (join d 0) = (-long3 ξ d, 0) by vring,
      hout_mixed hM]
  have delta (c) : (c, x) = (b, x) + (c-b, 0) := Prod.ext (by simp) (add_zero x).symm
  rw [reGen, ← kt_charge M ξ b, h]
  dsimp only
  rw [(linear_Afb ..).map_zero, delta, (lin_kt ..).map_add, h, tm]
  simp [add_comm]

lemma reGen_long (hm : Adapt m) (hξ : ξ ≠ 0) (b s) :
    reGen m M ξ s (long3 ξ b) = s • long3 ξ b := by
  have k : kt M ξ (0, long3 ξ b) = (0, 0) := by
    rw [kt, show wedgeK (join 0 ξ) (join 0 (long3 ξ b)) = 0 by vring, (lin_hout _).map_zero]
    rfl
  have t := Tfb_long hm (F.size_ne (σ := true) hm.toTimeFrame hξ)
    (F.normal_unit (σ := true) hm.toTimeFrame hξ) s b
  rw [F.freq_eq hm.toTimeFrame hξ, F.tail_root] at t
  rw [reGen_of_kt hM k, neg_zero, zero_add, sub_zero, t]
  exact funext fun _ => smul_comm ..

lemma reGen_wave [LiftAPI] (hξ : ξ ≠ 0) (σ v s) :
    let x := tail (pwSpin M σ ξ v)
    ∃ d, reGen m M ξ s x = phi M σ ξ • x + long3 ξ d := by
  intro x
  have k : kt M ξ (pwSpin M σ ξ v 0, x) = (-(phi M σ ξ • x), 0) := by
    simp [kt, x, join_tail, hout_wave_sp hM hξ]
  rw [reGen_of_kt hM k, neg_neg]
  exact ⟨_, rfl⟩

end

/-! ### Spin identities for the complex generator -/

section
variable [FeedbackAPI] {m M : Mat 4 4} {ξ : V 3} (hu : eucl ξ = 1)
include hu

lemma gen_damped {v : CV State}
    (h : ∀ c s, reGen m M ξ s (probe c v).2 = s • (probe c v).2) (c) :
    (probe c (gen m M ξ *ᵥ v + v)).2 = 0 := by
  simp only [map_add, Prod.snd_add, gen_spin _ _ _ hu, h, zero_smul, one_smul,
    sub_zero, zero_add]
  rw [mul_assoc, Complex.I_mul_I, mul_neg_one,
    probe_neg, Prod.snd_neg, neg_add_cancel]

lemma gen_quiet (hm : Adapt m) {v : CV State}
    (hv : ∀ σ, listen m σ ξ *ᵥ v = 0) (c) :
    (probe c (gen m m ξ *ᵥ v + v)).2 = 0 := by
  refine gen_damped hu (fun d s => reGen_quiet hm (ne_of_eucl_one hu) (fun σ => ?_) s) c
  have h := probe_listen m σ ξ (-(d*ii)) v
  rw [hv, map_zero, neg_mul, mul_assoc, Complex.I_mul_I, mul_neg_one, neg_neg] at h
  exact neg_eq_zero.mp h.symm

variable [MaxwellAPI] (hM : TimeFrame M)
include hM

lemma gen_long (hm : Adapt m) {v : CV State}
    (hv : ∀ c, ∃ b, (probe c v).2 = long3 ξ b) (c) :
    (probe c (gen m M ξ *ᵥ v + v)).2 = 0 := by
  refine gen_damped hu (fun d s => ?_) c
  obtain ⟨_, hd⟩ := hv d
  rw [hd, reGen_long hM hm (ne_of_eucl_one hu)]

lemma gen_trial [LiftAPI] (σ v c) :
    ∃ b, (probe c (gen m M ξ *ᵥ song M σ ξ v -
      (ii * phi M σ ξ) • song M σ ξ v)).2 = long3 ξ b := by
  let x := tail (pwSpin M σ ξ v)
  let p := phi M σ ξ
  obtain ⟨u, hu'⟩ := reGen_wave (m := m) hM (ne_of_eucl_one hu) σ v 0
  obtain ⟨w, hw⟩ := reGen_wave (m := m) hM (ne_of_eucl_one hu) σ v 1
  have h (a b : ℝ) : ∃ d,
      reGen m M ξ 0 (a • x) +
          (reGen m M ξ 1 (b • x) - reGen m M ξ 0 (b • x)) -
          p • (a • x) =
        long3 ξ d := by
    refine ⟨a • u + b • (w - u), ?_⟩
    have lin : IsLinearMap ℝ (long3 ξ : LorAlg → SpinSp) := by poly_fam
    simp only [(lin_reGen ..).map_smul, x, p, hu', hw, lin.map_add, lin.map_smul,
      lin.map_sub, smul_add, smul_sub, smul_comm (phi M σ ξ) a]
    abel
  have hx (d) : (probe d (song M σ ξ v)).2 = (d*ii).re • x := by
    rw [← probe_mSnd, mSnd_song, probe_csmul, probe_enc]
  simp only [map_sub, Prod.snd_sub, mul_comm ii (phi M σ ξ : ℂ), mul_smul,
    Complex.coe_smul, map_smul _ (phi M σ ξ), probe_csmul, Prod.smul_snd,
    gen_spin _ _ _ hu, hx]
  exact h ..

end

end

/-! ## Diagonalization and wave frames

We build the fence configuration at unit frequency in auxiliary frames.
The matrix-polynomial steps mirror `Stat.Rf.F.Spectrum`: totality
and right eigen-properties in reference splitting suffice for full
projection laws; trial waves in a changed frame can be projected off
the two damping rates using a polynomial. Here the trial waves are
particularly simple (no auxiliaries) and the polynomial identities
follow from the generator algebra above.
-/

section

open Classical
open SmoothBranching.Stat.Rf.F (phi normal)

namespace Polaris

section
variable (m M : Mat 4 4) (ξ : V 3)

/-- Eigenvalue on branch σ for frame M. -/
def z (σ : Bool) : ℂ := ii * phi M σ ξ

def bump (c : ℝ) : MatC State State := gen m M ξ + c • (1 : MatC State State)

/-- Polynomial annihilating damping eigenvalues (on unit frequencies). -/
def wipe := bump m M ξ 2 * bump m M ξ 1

def denom (σ : Bool) : ℂ := (z M ξ σ + 1) * (z M ξ σ + 2)

/-- Dressed wave map at changed frame. -/
def dress (σ) := (denom M ξ σ)⁻¹ • (wipe m M ξ * sing M σ ξ)

/-- Perturbed right wave matrix (not asserted to project). -/
def right (σ) := dress m M ξ σ * listen m σ ξ

/-- Reference wave projector. -/
def pw (σ) := sing m σ ξ * listen m σ ξ

def quiet : MatC State State := 1 - ∑ σ, pw m ξ σ

def fast := -(bump m m ξ 1 * quiet m ξ)

def damp (d : Bool) := if d then fast m ξ else quiet m ξ - fast m ξ

def config : F.Fence.Config I where
  proj := Sum.elim (pw m ξ) (damp m ξ)
  T := quiet m ξ + ∑ σ, right m M ξ σ
  G := gen m M ξ
  phase σ := phi M σ ξ

lemma denom_ne (σ) : denom M ξ σ ≠ 0 := by
  apply mul_ne_zero <;> intro e <;> have := congrArg Complex.re e <;> simp [z] at this

lemma gen_bump (c) : gen m M ξ * bump m M ξ c = bump m M ξ c * gen m M ξ := by
  rw [bump, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, Matrix.one_mul]

lemma gen_wipe : gen m M ξ * wipe m M ξ = wipe m M ξ * gen m M ξ := by
  rw [wipe, ← Matrix.mul_assoc, gen_bump, Matrix.mul_assoc, gen_bump, Matrix.mul_assoc]

lemma total : ∑ i, (config m M ξ).proj i = 1 := by
  simp only [Fintype.sum_sum_type, config, Sum.elim_inl, Sum.elim_inr]
  conv => lhs; rhs; rw [Fintype.sum_bool]
  change _ + (fast m ξ + (quiet m ξ - fast m ξ)) = _
  rw [add_sub_cancel, quiet, add_sub_cancel]

lemma sing_val (σ v) : sing m σ ξ *ᵥ enc v = song m σ ξ v :=
  cols_enc (lin_song ..) _

end

variable [FeedbackAPI]
variable {m M : Mat 4 4} {ξ : V 3} (hm : Adapt m)
include hm

section
variable (hξ : ξ ≠ 0)
include hξ

/-- The matching reference wave band preserves listening; the opposite
band cannot be heard. -/
lemma listen_pw (σ τ) :
    listen m σ ξ * pw m ξ τ = if σ = τ then listen m σ ξ else 0 := by
  rw [pw, ← Matrix.mul_assoc]
  split
  · subst τ
    refine enc_ext fun v => ?_
    have hv : listen m σ ξ *ᵥ enc v = (-ii) • enc (readTT m σ ξ v.2) := by
      rw [listen, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, mSnd_enc, mtx_enc (lin_readTT ..)]
    rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec, sing_val,
      listen_song hm hξ, readTT, FeedbackAPI.tt_left _ _ (F.normal_unit hm.toTimeFrame hξ)]
  · rename_i ne
    have hj : τ = !σ := by cases τ <;> cases σ <;> simp_all
    have h : listen m σ ξ * sing m τ ξ = 0 := by
      refine enc_ext fun v => ?_
      rw [← Matrix.mulVec_mulVec, sing_val, hj, listen_song_other hm hξ, Matrix.zero_mulVec]
    rw [h, Matrix.zero_mul]

lemma listen_quiet (σ) : listen m σ ξ * quiet m ξ = 0 := by
  simp only [quiet, Matrix.mul_sub, Matrix.mul_sum, listen_pw hm hξ]
  rw [Finset.sum_eq_single σ, ite_eq_left rfl, Matrix.mul_one, sub_self]
  · intro τ _ ne
    rw [ite_eq_right ne.symm]
  · simp

lemma quiet_pw (σ) : quiet m ξ * pw m ξ σ = 0 := by
  have h (τ) : pw m ξ τ * pw m ξ σ = if τ = σ then pw m ξ τ else 0 := by
    rw [pw, Matrix.mul_assoc, listen_pw hm hξ]
    split
    · rfl
    · exact Matrix.mul_zero _
  simp only [quiet, Matrix.sub_mul, Matrix.sum_mul, h]
  rw [Finset.sum_eq_single σ, ite_eq_left rfl, Matrix.one_mul, sub_self]
  · intro τ _ ne
    rw [ite_eq_right ne]
  · simp

lemma T_pw (σ) :
    (config m M ξ).T * pw m ξ σ = right m M ξ σ := by
  simp only [config, Matrix.add_mul, quiet_pw hm hξ, Matrix.sum_mul, right,
    Matrix.mul_assoc, listen_pw hm hξ, zero_add]
  rw [Finset.sum_eq_single σ, ite_eq_left rfl]
  · intro τ _ ne
    rw [ite_eq_right ne, Matrix.mul_zero]
  · simp

end

variable (hu : eucl ξ = 1)
include hu

lemma wipe_of (v : CV State)
    (hv : ∀ c, (probe c (gen m M ξ *ᵥ v + v)).2 = 0) :
    wipe m M ξ *ᵥ v = 0 := by
  rw [wipe, ← Matrix.mulVec_mulVec]
  simp only [bump, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, one_smul]
  rw [gen_leg hm hu hv, neg_add_cancel]

lemma wipe_quiet : wipe m m ξ * quiet m ξ = 0 := by
  refine enc_ext fun v => ?_
  rw [← Matrix.mulVec_mulVec, Matrix.zero_mulVec]
  refine wipe_of hm hu _ (gen_quiet hu hm (fun σ => ?_))
  rw [Matrix.mulVec_mulVec, listen_quiet hm (ne_of_eucl_one hu), Matrix.zero_mulVec]

lemma gen_fast : gen m m ξ * fast m ξ = -((2:ℂ) • fast m ξ) := by
  have e : bump m m ξ 2 * fast m ξ = 0 := by
    rw [fast, Matrix.mul_neg, ← Matrix.mul_assoc, ← wipe, wipe_quiet hm hu, neg_zero]
  rw [bump, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, two_smul ℝ] at e
  rw [two_smul ℂ]
  exact eq_neg_of_add_eq_zero_left e

lemma gen_damp (d) :
    gen m m ξ * damp m ξ d = (-(F.Fence.rate d : ℂ)) • damp m ξ d := by
  cases d
  · simp only [damp, F.Fence.rate, Bool.false_eq_true, ↓reduceIte, Matrix.mul_sub,
      gen_fast hm hu, two_smul ℂ, Complex.ofReal_one, neg_one_smul]
    rw [fast, bump, Matrix.add_mul, one_smul, Matrix.one_mul]
    abel
  · simpa [damp, F.Fence.rate] using gen_fast hm hu

variable [LiftAPI] [MaxwellAPI]

lemma gen_sing (σ) :
    gen m m ξ * sing m σ ξ = z m ξ σ • sing m σ ξ := by
  refine enc_ext fun v => ?_
  rw [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, sing_val]
  exact gen_song _ _ hm (ne_of_eucl_one hu) ..

lemma dress_eq (σ) : dress m m ξ σ = sing m σ ξ := by
  have h (c) :
      bump m m ξ c * sing m σ ξ = (z m ξ σ + c) • sing m σ ξ := by
    rw [bump, Matrix.add_mul, gen_sing hm hu, Matrix.smul_mul, Matrix.one_mul,
      add_smul, Complex.coe_smul]
  rw [dress, wipe, Matrix.mul_assoc, h, Matrix.mul_smul, h,
    Complex.ofReal_one, Complex.ofReal_ofNat, ← mul_smul (z m ξ σ + 1)]
  exact inv_smul_smul₀ (denom_ne m ξ σ) _

lemma right_eq (σ) : right m m ξ σ = pw m ξ σ := by
  rw [right, dress_eq hm hu]
  rfl

lemma diag (i) :
    let f := config m m ξ
    f.G * f.proj i = f.eig i • f.proj i := by
  rcases i with σ|d
  · change gen m m ξ * pw m ξ σ = z m ξ σ • pw m ξ σ
    rw [pw, ← Matrix.mul_assoc, gen_sing hm hu, Matrix.smul_mul]
  · exact gen_damp hm hu _

lemma base : (config m m ξ).Base := by
  have inj : Function.Injective (config m m ξ).phase := by
    intro σ τ e
    by_contra ne
    have h : τ = !σ := by cases τ <;> cases σ <;> simp_all
    subst τ
    exact F.gap_ne hm.toTimeFrame (ne_of_eucl_one hu) e
  refine ⟨(config ..).splits_of_diag (total ..) inj (diag hm hu),
    ?_, inj, diag hm hu⟩
  simp only [config, quiet, right_eq hm hu, sub_add_cancel]

variable (hM : TimeFrame M)
include hM

lemma wipe_trial (σ) :
    wipe m M ξ * (gen m M ξ * sing M σ ξ) =
    z M ξ σ • (wipe m M ξ * sing M σ ξ) := by
  rw [← Matrix.mul_smul, ← sub_eq_zero, ← Matrix.mul_sub]
  refine enc_ext fun v => ?_
  rw [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.smul_mulVec, sing_val, Matrix.zero_mulVec]
  exact wipe_of hm hu _ (gen_long hu hM hm (gen_trial hu hM σ v))

lemma gen_dress (σ) :
    gen m M ξ * dress m M ξ σ = z M ξ σ • dress m M ξ σ := by
  rw [dress, Matrix.mul_smul, ← Matrix.mul_assoc, gen_wipe,
    Matrix.mul_assoc, wipe_trial hm hu hM, smul_comm]

lemma gen_right (σ) :
    gen m M ξ * right m M ξ σ = z M ξ σ • right m M ξ σ := by
  rw [right, ← Matrix.mul_assoc, gen_dress hm hu hM, Matrix.smul_mul]

lemma works : (config m M ξ).Works := by
  have b := base hm hu
  refine ⟨⟨b.total, b.idem, b.orth⟩, fun σ => ?_⟩
  change gen m M ξ * ((config m M ξ).T * pw m ξ σ) =
    z M ξ σ • ((config m M ξ).T * pw m ξ σ)
  rw [T_pw hm (ne_of_eucl_one hu), gen_right hm hu hM]

end Polaris

end

/-! ## Regularity and covariance of the fence data

Although the energy factors themselves need not be equivariant, the
propagation symbols (`right`, `damp`) do. Here we also verify degree one
for the raw generator, so that the unit-frequency construction applies
after normalizing.
-/

section

open Classical
open SmoothBranching.Stat.Rf.F (phi cd_mul)
open PrimitivesAPI

section
variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [Axis E]

lemma symD_scale (ξ : V 3) (s : ℝ) : symD E (s • ξ) = s • symD E ξ := by
  have h (a : Frm E) :
      wedgeK (join 0 (s • ξ)) a = s • wedgeK (join 0 ξ) a := by
    have l : IsLinearMap ℝ (fun η => wedgeK (join 0 η) a) := by poly_fam
    exact l.map_smul s ξ
  rw [symD, funext h, mtx_smul, smul_comm]; rfl

lemma cd_symD : ContDiff ℝ ∞ (symD E) := by
  rw [contDiff_iff_contDiffAt]
  intro ξ
  exact (cd_mtx (fun a => by
    have l : IsLinearMap ℝ (fun η => wedgeK (join 0 η) a) := by poly_fam
    exact (l.mk' _).toContinuousLinearMap.contDiff.contDiffAt)).const_smul ii

end

/-! ### Scaling -/

open Polaris in
lemma Polaris.pw_scale [FeedbackAPI] (m : Mat 4 4) (ξ : V 3) {s : ℝ} (hs : 0 < s) (σ) :
    pw m (s • ξ) σ = pw m ξ σ := by
  have h : readTT m σ (s • ξ) = fun x => s⁻¹ • readTT m σ ξ x := by
    simp only [readTT, F.size_scale _ _ _ hs.le, F.normal_scale _ _ _ hs]
    exact funext (FeedbackAPI.left_scale _ hs.ne' _ _)
  have hsng : sing m σ (s • ξ) = s • sing m σ ξ :=
    Matrix.ext fun i j => congrFun (song_scale m σ ξ hs (unitV j)) i
  rw [pw, hsng, listen, h, mtx_smul, Matrix.smul_mul, Matrix.smul_mul,
    smul_comm (-ii), Matrix.mul_smul, smul_inv_smul₀ hs.ne']
  rfl

lemma gen_scale [PrimitivesAPI] {m M : Mat 4 4} {ξ : V 3}
    (hm : Adapt m) (hξ : ξ ≠ 0) {s : ℝ} (hs : 0 < s) :
    gen m M (s • ξ) = s • gen m M ξ := by
  have leg : topLeg m (s • ξ) = s⁻¹ • topLeg m ξ := by
    simp only [topLeg, eucl_smul, abs_of_pos hs, well_timeLeg.scale hm hξ hs, mul_inv, mul_smul]
  have spin : topSpin m (s • ξ) = topSpin m ξ := by
    simp only [topSpin, well_timeSpin.scale hm hξ hs]
  have tors : tSlot m M (s • ξ) = tSlot m M ξ := by
    simp only [tSlot, topU₀, spin, symD_scale, leg]
    rw [Matrix.mul_smul, Matrix.smul_mul, inv_smul_smul₀ hs.ne']
  simp only [gen, tors, topV₁, topV₀, hSlot, spin, symD_scale, eucl_smul, abs_of_pos hs,
    well_twist.scale hm hξ hs, well_addition.scale hm hξ hs, mul_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_add]

/-! ### Smoothness -/

namespace Polaris

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

structure Params (m M : X → Mat 4 4) (ξ : X → V 3) (x : X) : Prop where
  adapted : Adapt (m x)
  frame : TimeFrame (M x)
  nonzero : ξ x ≠ 0
  raw : ContDiffAt ℝ ∞ m x
  new : ContDiffAt ℝ ∞ M x
  freq : ContDiffAt ℝ ∞ ξ x

namespace Params

variable {m M : X → Mat 4 4} {ξ : X → V 3} {x : X}
  (h : Params m M ξ x)
include h

lemma ref : Params m m ξ x :=
  ⟨h.adapted, h.adapted.toTimeFrame, h.nonzero, h.raw, h.raw, h.freq⟩

lemma cd_phi (σ) : ContDiffAt ℝ ∞ (fun y => phi (M y) σ (ξ y)) x :=
  F.cd_phi σ h.new h.freq h.frame h.nonzero

lemma cd_denom (σ) : ContDiffAt ℝ ∞ (fun y => denom (M y) (ξ y) σ) x := by
  have cz : ContDiffAt ℝ ∞ (fun y => z (M y) (ξ y) σ) x :=
    contDiffAt_const.mul ((h.cd_phi σ).continuousLinearMap_comp Complex.ofRealCLM)
  exact (cz.add contDiffAt_const).mul (cz.add contDiffAt_const)

lemma cd_sing (σ) : ContDiffAt ℝ ∞ (fun y => sing (M y) σ (ξ y)) x :=
  cd_cols fun v => by
    have u := (cd_song h.frame h.nonzero σ v).comp x (h.new.prodMk h.freq)
    exact u

variable [FeedbackAPI]

lemma cd_listen (σ) : ContDiffAt ℝ ∞ (fun y => listen (m y) σ (ξ y)) x := by
  have u := (Reduction.cd_listen h.adapted.toTimeFrame h.nonzero σ).comp x (h.raw.prodMk h.freq)
  exact u

lemma cd_pw (σ) : ContDiffAt ℝ ∞ (fun y => pw (m y) (ξ y) σ) x :=
  cd_mul (h.ref.cd_sing σ) (h.cd_listen σ)

lemma cd_quiet : ContDiffAt ℝ ∞ (fun y => quiet (m y) (ξ y)) x :=
  contDiffAt_const.sub (ContDiffAt.sum fun i _ => h.cd_pw i)

variable [PrimitivesAPI]

lemma cd_gen : ContDiffAt ℝ ∞ (fun y => gen (m y) (M y) (ξ y)) x := by
  have e := (cd_eucl h.nonzero).comp x h.freq
  have f := h.raw.prodMk h.freq
  have l := (well_timeLeg.cd h.adapted h.nonzero).comp x f
  have s := (well_timeSpin.cd h.adapted h.nonzero).comp x f
  have t := (well_twist.cd h.adapted h.nonzero).comp x f
  have a := (well_addition.cd h.adapted h.nonzero).comp x f
  have cl : ContDiffAt ℝ ∞ (fun y => topLeg (m y) (ξ y)) x :=
    (e.inv (eucl_pos h.nonzero).ne').smul
      (cd_mul ((cd_mul contDiffAt_const l).add contDiffAt_const) contDiffAt_const)
  have cs : ContDiffAt ℝ ∞ (fun y => topSpin (m y) (ξ y)) x :=
    cd_mul ((cd_mul contDiffAt_const s).add contDiffAt_const) contDiffAt_const
  have u : ContDiffAt ℝ ∞ (fun y => topU₀ (m y) (ξ y)) x :=
    (cd_mul contDiffAt_const cs).add
      (cd_mul contDiffAt_const (cd_mul ((cd_symD _).comp_contDiffAt _ h.freq) cl))
  have cv₁ : ContDiffAt ℝ ∞ (fun y => topV₁ (m y) (ξ y)) x :=
    e.smul (cd_mul contDiffAt_const ((cd_mul t contDiffAt_const).sub contDiffAt_const))
  have cv₀ : ContDiffAt ℝ ∞ (fun y => topV₀ (m y) (ξ y)) x :=
    cd_mul contDiffAt_const ((cd_mul a contDiffAt_const).sub contDiffAt_const)
  exact (cd_mul cv₁ (cd_mul (cd_mtx fun _ => cd_tors h.new contDiffAt_const) u)).add
    (cd_mul cv₀ (cd_mul (cd_mtx fun _ => cd_hout h.frame h.new contDiffAt_const)
      (cd_mul ((cd_symD _).comp_contDiffAt _ h.freq) cs)))

lemma cd_bump (c) : ContDiffAt ℝ ∞ (fun y => bump (m y) (M y) (ξ y) c) x :=
  h.cd_gen.add contDiffAt_const

lemma cd_damp (d) : ContDiffAt ℝ ∞ (fun y => damp (m y) (ξ y) d) x := by
  have cf := (cd_mul (h.ref.cd_bump 1) h.cd_quiet).neg
  cases d
  · exact h.cd_quiet.sub cf
  · exact cf

lemma cd_right (σ) : ContDiffAt ℝ ∞ (fun y => right (m y) (M y) (ξ y) σ) x :=
  cd_mul (((h.cd_denom σ).inv (denom_ne _ _ _)).smul
    (cd_mul (cd_mul (h.cd_bump _) (h.cd_bump _)) (h.cd_sing σ))) (h.cd_listen σ)

lemma smooth : F.Fence.Config.Smooth (fun y => config (m y) (M y) (ξ y)) x where
  proj := by
    rintro (σ|d)
    · exact h.cd_pw _
    · exact h.cd_damp _
  T := h.cd_quiet.add (ContDiffAt.sum fun _ _ => h.cd_right _)
  G := h.cd_gen
  phase := h.cd_phi

end Params
end Polaris

/-! ### Covariance -/

section

variable {E G H : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Axis E] [Turns E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [Axis G] [Turns G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [Axis H] [Turns H]

/-- Intertwining a rotation. -/
def Along (R : Mat 3 3) (A B : MatC E G) : Prop :=
  mtx (rotate R) * A = B * mtx (rotate R)

namespace Along
variable {R : Mat 3 3}

lemma mul {A B : MatC G H} {C D : MatC E G} (h : Along R A B) (k : Along R C D) :
    Along R (A * C) (B * D) := by
  unfold Along at *
  rw [← Matrix.mul_assoc, h, Matrix.mul_assoc, k, Matrix.mul_assoc]

variable {A B C D : MatC E G}

lemma add (h : Along R A B) (k : Along R C D) : Along R (A+C) (B+D) := by
  unfold Along at *
  rw [Matrix.mul_add, h, k, Matrix.add_mul]

lemma sub (h : Along R A B) (k : Along R C D) : Along R (A-C) (B-D) := by
  unfold Along at *
  rw [Matrix.mul_sub, h, k, Matrix.sub_mul]

lemma neg (h : Along R A B) : Along R (-A) (-B) := by
  unfold Along at *
  rw [Matrix.mul_neg, h, Matrix.neg_mul]

lemma smul (h : Along R A B) (s : ℝ) : Along R (s • A) (s • B) := by
  unfold Along at *
  rw [Matrix.mul_smul, h, Matrix.smul_mul]

lemma csmul (h : Along R A B) (s : ℂ) : Along R (s • A) (s • B) := by
  unfold Along at *
  rw [Matrix.mul_smul, h, Matrix.smul_mul]

lemma one : Along R (1 : MatC E E) 1 := by rw [Along, Matrix.mul_one, Matrix.one_mul]

lemma of_real {f g : E → G} (l : IsLinearMap ℝ g)
    (h : ∀ v, rotate R (f v) = g (rotate R v)) :
    Along R (mtx f) (mtx g) := by
  rw [Along, mtx_mul (rotate _).isLinear, mtx_mul l, funext h]

lemma inL : Along R (inLeft E G) (inLeft E G) :=
  of_real (by poly_fam) fun _ => by simp only [rotate_prod, map_zero]

lemma inR : Along R (inRight E G) (inRight E G) :=
  of_real (by poly_fam) fun _ => by simp only [rotate_prod, map_zero]

lemma fst : Along R (mFst E G) (mFst E G) :=
  of_real (by poly_fam) fun _ => rfl

lemma snd : Along R (mSnd E G) (mSnd E G) :=
  of_real (by poly_fam) fun _ => rfl

lemma time : Along R (temporal E) (temporal E) :=
  of_real (by poly_fam) fun _ => by rw [rotate_join, map_zero]

lemma space : Along R (spatial E) (spatial E) :=
  of_real (by poly_fam) fun _ => by rw [rotate_join, map_zero]

lemma sym (h : IsTurn R) (ξ) : Along R (symD E ξ) (symD E (rotate R ξ)) :=
  (of_real (by poly_fam) fun _ => by rw [h.rotate_wedgeK, rotate_join, map_zero]).csmul _

end Along
end

namespace Polaris
variable {R : Mat 3 3} {m M : Mat 4 4} {ξ : V 3} (h : IsTurn R)
include h

lemma along_sing (hM : TimeFrame M) (σ) :
    Along R (sing M σ ξ) (sing (rotate R M) σ (rotate R ξ)) := by
  refine enc_ext fun v => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, mtx_enc (rotate _).isLinear,
    sing_val, sing_val, song_turn h hM]

lemma along_listen [FeedbackAPI] (hm : TimeFrame m) (σ) :
    Along R (listen m σ ξ) (listen (rotate R m) σ (rotate R ξ)) :=
  ((Along.of_real (lin_readTT ..) fun _ => by
      simp only [readTT, h.rotate_left, h.size_rotate hm, h.rotate_normal hm]).mul
    Along.snd).csmul _

variable [PrimitivesAPI] (hm : Adapt m) (hξ : ξ ≠ 0)
include hm hξ

lemma along_gen :
    Along R (gen m M ξ) (gen (rotate R m) (rotate R M) (rotate R ξ)) := by
  have l : Along R (topLeg m ξ) (topLeg (rotate R m) (rotate R ξ)) := by
    rw [topLeg, topLeg, h.eucl_rotate]
    exact (((Along.time.mul (well_timeLeg.turn hm hξ h)).add Along.space).mul Along.fst).smul _
  have s : Along R (topSpin m ξ) (topSpin (rotate R m) (rotate R ξ)) :=
    ((Along.time.mul (well_timeSpin.turn hm hξ h)).add Along.space).mul Along.snd
  have u : Along R (topU₀ m ξ) (topU₀ (rotate R m) (rotate R ξ)) :=
    (Along.inL.mul s).add (Along.inR.mul ((Along.sym h ξ).mul l))
  have v₁ : Along R (topV₁ m ξ) (topV₁ (rotate R m) (rotate R ξ)) := by
    rw [topV₁, topV₁, h.eucl_rotate]
    exact (Along.inL.mul
      ((Along.mul (well_twist.turn hm hξ h) Along.snd).sub Along.fst)).smul _
  have v₀ : Along R (topV₀ m ξ) (topV₀ (rotate R m) (rotate R ξ)) :=
    Along.inR.mul ((Along.mul (well_addition.turn hm hξ h) Along.snd).sub Along.fst)
  exact (v₁.mul ((Along.of_real (lin_tors _) (h.rotate_tors M)).mul u)).add
    (v₀.mul ((Along.of_real (lin_hout _) (h.rotate_hout M)).mul ((Along.sym h ξ).mul s)))

lemma along_bump (c) :
    Along R (bump m M ξ c) (bump (rotate R m) (rotate R M) (rotate R ξ) c) :=
  (along_gen h hm hξ).add (Along.one.smul _)

variable [FeedbackAPI]

lemma along_damp (d) :
    Along R (damp m ξ d) (damp (rotate R m) (rotate R ξ) d) := by
  have w σ : Along R (pw m ξ σ) (pw (rotate R m) (rotate R ξ) σ) :=
    (along_sing h hm.toTimeFrame σ).mul (along_listen h hm.toTimeFrame σ)
  have q : Along R (quiet m ξ) (quiet (rotate R m) (rotate R ξ)) := by
    rw [quiet, quiet, Fintype.sum_bool, Fintype.sum_bool]
    exact Along.one.sub ((w _).add (w _))
  have f : Along R (fast m ξ) (fast (rotate R m) (rotate R ξ)) :=
    ((along_bump h hm hξ _).mul q).neg
  cases d
  · exact q.sub f
  · exact f

lemma along_right (hM : TimeFrame M) (σ) :
    Along R (right m M ξ σ) (right (rotate R m) (rotate R M) (rotate R ξ) σ) := by
  refine Along.mul ?_ (along_listen h hm.toTimeFrame σ)
  simp only [dress, denom, z, h.phi_rotate hM]
  exact (((along_bump h hm hξ _).mul (along_bump h hm hξ _)).mul (along_sing h hM σ)).csmul _

end Polaris

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction
