module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeSpeed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEBanach
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The sliced Hamiltonian and null ray flow

We characterize the null covector with prescribed nonzero spatial part,
compute Hamiltonian and velocity variation (in particular the twist),
establish ray wellposedness and continuation, and give basic API on raw
and projectivized rays. Also the evolution of the full spacetime covector,
the ray law on optical differentials (and a version with eikonal defect),
and conformal invariance.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar

set_option autoImplicit false

open SmoothBranching.Extensions

open _root_.Set _root_.Filter
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

/-! ## Hamiltonian and lifted wave covectors -/

section

variable {G : Mat 4 4} {p : V 3} {k : V 4} {n : ℕ∞ω}

@[simp] lemma sp_wav (G : Mat 4 4) (p : V 3) : sp (wav G p) = p := sp_tx ..
@[simp] lemma sp_tang (G : Mat 4 4) (p : V 3) : sp (tang G p) = vel G p := sp_tx ..
@[simp] lemma tang_time (G : Mat 4 4) (p : V 3) : tang G p 0 = 1 := rfl
lemma wav_time (G : Mat 4 4) (p : V 3) : wav G p 0 = -ham G p := rfl

lemma wav_eq (G : Mat 4 4) (p : V 3) :
    wav G p = minCov G (Pi.single 0 1) (tx 0 p) :=
  (minCov_tx_zero G p).symm

lemma wav_spec (h : Sliced G) (hp : p ≠ 0) : Wav G (wav G p) := by
  have hd := h.speedData_tx 0 hp
  rw [wav_eq]
  exact ⟨hd.minCov_null, hd.minCov_neg_zero⟩

lemma cd_ham (h : Sliced G) (hp : p ≠ 0) :
    ContDiffAt ℝ n (fun d : Mat 4 4 × V 3 => ham d.1 d.2) (G, p) :=
  contDiffAt_fst.minSpeed contDiffAt_const (contDiffAt_const.tx contDiffAt_snd)
    (h.speedData_tx 0 hp)

lemma cd_vel (h : Sliced G) (hp : p ≠ 0) :
    ContDiffAt ℝ n (fun d : Mat 4 4 × V 3 => vel d.1 d.2) (G, p) :=
  (contDiffAt_fst.minVel contDiffAt_const (contDiffAt_const.tx contDiffAt_snd)
    (h.speedData_tx 0 hp)).sp

lemma aff_neg (h : Sliced G) (hp : p ≠ 0) : aff G p < 0 := (wav_spec h hp).neg

lemma dot_tx {d : ℕ} (a : V (d + 1)) (s : ℝ) (x : V d) :
    a ⬝ᵥ tx s x = a 0 * s + sp a ⬝ᵥ x := by
  simp only [dotProduct, Fin.sum_univ_succ, tx_zero, tx_succ, sp_apply]

lemma dot_tx_zero {d : ℕ} (a : V (d + 1)) (x : V d) :
    a ⬝ᵥ tx 0 x = sp a ⬝ᵥ x := by rw [dot_tx, mul_zero, zero_add]

lemma tang_eq (h : Sliced G) (hp : p ≠ 0) :
    tang G p = minVel G (Pi.single 0 1) (tx 0 p) := by
  have hd := (h.speedData_tx 0 hp).minVel_zero
  exact (congrArg (fun t => tx t (vel G p)) hd.symm).trans (tx_sp _)

lemma raise_wav (h : Sliced G) (hp : p ≠ 0) :
    G⁻¹ *ᵥ wav G p = aff G p • tang G p := by
  rw [aff, wav_eq, tang_eq h hp]
  exact (h.speedData_tx 0 hp).minCov_raise_zero

lemma tang_null (h : Sliced G) (hp : p ≠ 0) : bil G (tang G p) (tang G p) = 0 := by
  rw [tang_eq h hp]
  exact (h.speedData_tx 0 hp).minVel_null

lemma tang_causal (h : Sliced G) (hp : p ≠ 0) : (Cone.ofSlice G).causal (tang G p) := by
  rw [tang_eq h hp]
  exact (h.speedData_tx 0 hp).minVel_slice_causal

lemma wav_tang (h : Sliced G) (hp : p ≠ 0) :
    wav G p ⬝ᵥ tang G p = 0 := by
  rw [wav_eq, tang_eq h hp]
  exact (h.speedData_tx 0 hp).minCov_dot

lemma dot_vel (h : Sliced G) (hp : p ≠ 0) : p ⬝ᵥ vel G p = ham G p := by
  have H := wav_tang h hp
  rw [tang, dot_tx, sp_wav, wav_time, mul_one] at H
  exact neg_add_eq_zero.mp H |>.symm

lemma Wav.ne (hk : Wav G k) : k ≠ 0 := by
  rintro rfl
  simpa using hk.neg

lemma Wav.sp_ne (hk : Wav G k) (h : Sliced G) : sp k ≠ 0 :=
  h.sp_ne_zero_of_null hk.null hk.ne

lemma Wav.mono (hk : Wav G k) (h : Sliced G) : (Cone.ofSlice G).mono k :=
  h.mono_iff.mpr ⟨hk.null.le, hk.neg.le⟩

lemma Wav.eq (hk : Wav G k) (h : Sliced G) : k = wav G (sp k) := by
  rw [wav_eq, h.minCov_sp_of_null hk.null hk.neg.le]

section smul
variable {r : ℝ}

lemma Wav.smul (hk : Wav G k) (hr : 0 < r) : Wav G (r • k) := by
  refine ⟨?_, ?_⟩
  · rw [bil_smul_smul, hk.null, mul_zero]
  · rw [Matrix.mulVec_smul]
    exact mul_neg_of_pos_of_neg hr hk.neg

variable (G p)

@[simp] lemma ham_zero : ham G 0 = 0 := by rw [ham, tx_zero_zero, minSpeed_zero]

@[simp] lemma wav_zero : wav G 0 = 0 := by simp [wav]

lemma tx_zero_smul (r : ℝ) : tx 0 (r • p) = r • tx 0 p := by rw [← tx_smul, mul_zero]

lemma ham_smul (hr : 0 ≤ r) :
    ham G (r • p) = r * ham G p := by
  rw [ham, tx_zero_smul, minSpeed_smul_covector _ _ _ hr, ham]

lemma wav_smul (hr : 0 ≤ r) :
    wav G (r • p) = r • wav G p := by
  rw [wav_eq, tx_zero_smul, minCov_smul_covector _ _ _ hr, wav_eq]

lemma aff_smul (hr : 0 ≤ r) :
    aff G (r • p) = r * aff G p := by
  rw [aff, wav_smul G p hr, Matrix.mulVec_smul]
  rfl

lemma vel_smul (hr : 0 < r) :
    vel G (r • p) = vel G p := by
  rw [vel, tx_zero_smul, minVel_smul_covector _ _ _ hr, vel]

lemma tang_smul (hr : 0 < r) :
    tang G (r • p) = tang G p := by rw [tang, vel_smul G p hr, tang]

end smul

/-- Spatial momentum by negative lowering, e.g. for a future null vector. -/
def mom (G : Mat 4 4) (v : V 4) : V 3 := sp (-(G *ᵥ v))

lemma lower_tang (h : Sliced G) (hp : p ≠ 0) :
    wav G p = aff G p • (G *ᵥ tang G p) := by
  rw [← Matrix.mulVec_smul, ← raise_wav h hp, mulVec_inv_mulVec₀ h.det_ne]

lemma mom_tang (h : Sliced G) (hp : p ≠ 0) :
    (-aff G p) • mom G (tang G p) = p := by
  rw [mom, sp_neg, neg_smul_neg, ← sp_smul, ← lower_tang h hp, sp_wav]

lemma dir_mom_tang (h : Sliced G) (hp : p ≠ 0) :
    dir (mom G (tang G p)) = dir p := by
  rw [← dir_smul (neg_pos.mpr (aff_neg h hp)), mom_tang h hp]

section
variable (h : Sliced G) {v : V 4} (hv : bil G v v = 0) (ht : 0 < v 0)
include h hv ht

lemma wav_neg_lower : Wav G (-(G *ᵥ v)) := by
  refine ⟨?_, ?_⟩
  · rw [bil_neg_left, bil_neg_right, neg_neg, h.bil_lower, hv]
  · rw [Matrix.mulVec_neg, inv_mulVec_mulVec₀ h.det_ne]
    exact neg_neg_of_pos ht

lemma wav_mom : wav G (mom G v) = -(G *ᵥ v) :=
  ((wav_neg_lower h hv ht).eq h).symm

lemma mom_ne : mom G v ≠ 0 :=
  (wav_neg_lower h hv ht).sp_ne h

lemma aff_mom : aff G (mom G v) = -(v 0) := by
  rw [aff, wav_mom h hv ht, Matrix.mulVec_neg, inv_mulVec_mulVec₀ h.det_ne]
  rfl

lemma tang_mom : v 0 • tang G (mom G v) = v := by
  rw [← neg_inj, ← neg_smul, ← aff_mom h hv ht, ← raise_wav h (mom_ne h hv ht),
    wav_mom h hv ht, Matrix.mulVec_neg, inv_mulVec_mulVec₀ h.det_ne]
end

lemma vel_dir (G : Mat 4 4) (p : V 3) : vel G (dir p) = vel G p := by
  by_cases hp : p = 0
  · simp [hp]
  exact vel_smul G p (inv_pos.mpr (rad_pos_iff.mpr hp))

lemma vel_eq_iff {q : V 3} (h : Sliced G) (hp : p ≠ 0) (hq : q ≠ 0) :
    vel G p = vel G q ↔ dir p = dir q := by
  constructor
  · intro he
    rw [← dir_mom_tang h hp, ← dir_mom_tang h hq, tang, tang, he]
  · intro he
    rw [← vel_dir G p, he, vel_dir]

lemma cd_wav (h : Sliced G) (hp : p ≠ 0) :
    ContDiffAt ℝ n (fun d : Mat 4 4 × V 3 => wav d.1 d.2) (G, p) :=
  (cd_ham h hp).neg.tx contDiffAt_snd

lemma cd_tang (h : Sliced G) (hp : p ≠ 0) :
    ContDiffAt ℝ n (fun d : Mat 4 4 × V 3 => tang d.1 d.2) (G, p) :=
  contDiffAt_const.tx (cd_vel h hp)

variable {g : Met} {s : ℝ} {e : Phase}

lemma force_dot (g : Met) (z : V 4) (p x : V 3) :
    force g z p ⬝ᵥ x = -fderiv ℝ (fun y => ham (g y) p) z (tx 0 x) := by
  rw [force, neg_dotProduct, ← dot_tx_zero, grad_dot]

lemma force_smul (g : Met) (z : V 4) (p : V 3) {r : ℝ} (hr : 0 ≤ r) :
    force g z (r • p) = r • force g z p := by
  have he : (fun y => ham (g y) (r • p)) = fun y => r • ham (g y) p :=
    funext fun _ => ham_smul _ _ hr
  rw [force, force, he, grad_const_smul, sp_smul, smul_neg]

lemma force_congr {z : V 4} {g' : Met} (he : g =ᶠ[𝓝 z] g') (p : V 3) :
    force g z p = force g' z p := by
  have he' : (fun y => ham (g y) p) =ᶠ[𝓝 z] fun y => ham (g' y) p :=
    he.mono fun _ hy => congrArg (ham · p) hy
  rw [force, force, grad_congr he']

lemma field_congr {g' : Met} (he : g =ᶠ[𝓝 (tx s e.1)] g') :
    field g (s, e) = field g' (s, e) :=
  Prod.ext (congrArg (vel · e.2) he.self_of_nhds) (force_congr he e.2)

lemma cov_tangent (he : (s, e) ∈ domain g) :
    cov g s e ⬝ᵥ tx 1 (field g (s, e)).1 = 0 :=
  wav_tang he.1.sliced he.2

lemma cd_aff (h : Sliced G) (hp : p ≠ 0) :
    ContDiffAt ℝ n (fun d : Mat 4 4 × V 3 => aff d.1 d.2) (G, p) :=
  contDiffAt_pi.mp
    ((contDiffAt_fst.matrix_inv h.det_ne).matrix_mulVec (cd_wav h hp)) 0

/-! ## Hamiltonian variation -/

lemma wav_dot (h : Sliced G) (hp : p ≠ 0) (v : V 4) :
    wav G p ⬝ᵥ v = aff G p * bil G (tang G p) v := by
  rw [← h.bil_raise_left, raise_wav h hp, bil_smul_left]

/-- First variation of Hamiltonian at fixed momentum. -/
def hamVar (G : Mat 4 4) (p : V 3) (h : Mat 4 4) : ℝ :=
  -(aff G p / 2) * bil h (tang G p) (tang G p)

section

variable {a : ℝ → Mat 4 4} {q : ℝ → V 3} {a' : Mat 4 4} {q' : V 3} {t : ℝ}

lemma dot_deriv_vel (ha : HasDerivAt a a' t) (hs : ∀ᶠ r in 𝓝 t, Sliced (a r))
    (hq : ∀ᶠ r in 𝓝 t, q r ≠ 0)
    {v : V 3} (hv : HasDerivAt (fun r => vel (a r) (q r)) v t) :
    q t ⬝ᵥ v = hamVar (a t) (q t) a' := by
  let u r := tang (a r) (q r)
  have hu : HasDerivAt u (tx 0 v) t := (hasDerivAt_const t 1).tx hv
  have he : (fun r => bil (a r) (u r) (u r)) =ᶠ[𝓝 t] fun _ => 0 :=
    (hs.and hq).mono fun _ hr => tang_null hr.1 hr.2
  have hd := (ha.bil hu hu).unique ((hasDerivAt_const ..).congr_of_eventuallyEq he)
  have hs' := hs.self_of_nhds
  rw [bil_comm hs'.isSymm (tx 0 v)] at hd
  have hw := wav_dot hs' hq.self_of_nhds (tx 0 v)
  rw [dot_tx_zero, sp_wav] at hw
  rw [hw, hamVar]
  unfold u at hd
  linear_combination (aff (a t) (q t) / 2) * hd

lemma deriv_ham (ha : HasDerivAt a a' t) (hq : HasDerivAt q q' t)
    (hs : ∀ᶠ r in 𝓝 t, Sliced (a r)) (hne : q t ≠ 0) :
    HasDerivAt (fun r => ham (a r) (q r))
      (hamVar (a t) (q t) a' + q' ⬝ᵥ vel (a t) (q t)) t := by
  have hv := ((cd_vel (n := 1) hs.self_of_nhds hne).differentiableAt (by simp))
    |>.hasFDerivAt.comp_hasDerivAt t (ha.prodMk hq)
  have he := hq.continuousAt.eventually (eventually_ne_nhds hne)
  rw [← dot_deriv_vel ha hs he hv, add_comm]
  refine (hq.dotProduct hv).congr_of_eventuallyEq ?_
  exact (hs.and he).mono fun _ hr => (dot_vel hr.1 hr.2).symm

end

@[simp] lemma hamVar_zero (G : Mat 4 4) (p : V 3) : hamVar G p 0 = 0 := by simp [hamVar, bil]

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma exists_curve (x v : E) : ∃ c : ℝ → E, x = c 0 ∧ HasDerivAt c v 0 := by
  refine ⟨fun r => x + r • v, by simp, ?_⟩
  simpa only [one_smul] using ((hasDerivAt_id' (𝕜 := ℝ) 0).smul_const v).const_add x

lemma fderiv_ham_apply {a : E → Mat 4 4} {q : E → V 3} {x : E}
    (ha : DifferentiableAt ℝ a x) (hq : DifferentiableAt ℝ q x)
    (hs : ∀ᶠ y in 𝓝 x, Sliced (a y)) (hne : q x ≠ 0) (v : E) :
    fderiv ℝ (fun y => ham (a y) (q y)) x v =
      hamVar (a x) (q x) (fderiv ℝ a x v) + fderiv ℝ q x v ⬝ᵥ vel (a x) (q x) := by
  obtain ⟨c, rfl, hc⟩ := exists_curve x v
  have hd := deriv_ham (ha.hasFDerivAt.comp_hasDerivAt 0 hc)
    (hq.hasFDerivAt.comp_hasDerivAt 0 hc) (hc.continuousAt.eventually hs) hne
  have hf := ((cd_ham (n := 1) hs.self_of_nhds hne).differentiableAt (by simp)).comp
    (c 0) (ha.prodMk hq)
  exact (hf.hasFDerivAt.comp_hasDerivAt 0 hc).unique hd

end

/-- Velocity is the momentum derivative of the sliced Hamiltonian. -/
lemma fderiv_ham (h : Sliced G) (hp : p ≠ 0) (u : V 3) :
    fderiv ℝ (ham G) p u = u ⬝ᵥ vel G p := by
  simpa using fderiv_ham_apply (differentiableAt_const G)
    differentiableAt_id (Eventually.of_forall fun _ => h) hp u

lemma Regular.fderiv_ham {z : V 4} (h : Regular g z) (hp : p ≠ 0) (v : V 4) :
    fderiv ℝ (fun y => ham (g y) p) z v = hamVar (g z) p (fderiv ℝ g z v) := by
  simpa using fderiv_ham_apply (h.cd.differentiableAt (by decide))
    (differentiableAt_const p) h.sliced_near hp v

lemma Regular.force {z : V 4} (h : Regular g z) (hp : p ≠ 0) (u : V 3) :
    force g z p ⬝ᵥ u = -hamVar (g z) p (fderiv ℝ g z (tx 0 u)) := by
  rw [force_dot, h.fderiv_ham hp]

/-! ## Vertical twist -/

lemma vert_image (h : Sliced G) (hp : p ≠ 0) (u : V 3) :
    p ⬝ᵥ fderiv ℝ (vel G) p u = 0 := by
  obtain ⟨q, rfl, hq⟩ := exists_curve p u
  have hd : DifferentiableAt ℝ (vel G) (q 0) :=
    ((cd_vel (n := 1) h hp).comp (q 0)
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  exact (dot_deriv_vel (hasDerivAt_const 0 G) (Eventually.of_forall fun _ => h)
    (hq.continuousAt.eventually (eventually_ne_nhds hp))
    (hd.hasFDerivAt.comp_hasDerivAt 0 hq)).trans (hamVar_zero ..)

lemma vert_factor (h : Sliced G) (hp : p ≠ 0) (u : V 3) :
    ∃ c : ℝ, ∀ w : V 3, u ⬝ᵥ w =
      c * (p ⬝ᵥ w) +
      aff G p * bil G (tx 0 (fderiv ℝ (vel G) p u)) (tx 0 w) := by
  obtain ⟨q, rfl, hq⟩ := exists_curve p u
  have hd : DifferentiableAt ℝ (vel G) (q 0) :=
    ((cd_vel (n := 1) h hp).comp (q 0)
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  let v := fderiv ℝ (vel G) (q 0) u
  have ht : HasDerivAt (fun r => tang G (q r)) (tx 0 v) 0 :=
    (hasDerivAt_const 0 1).tx (hd.hasFDerivAt.comp_hasDerivAt 0 hq)
  obtain ⟨a, ha⟩ : ∃ a : ℝ, HasDerivAt (fun r => aff G (q r)) a 0 := by
    have ha := ((cd_aff (n := 1) h hp).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_const 0 G).prodMk hq)
    exact ⟨_, ha⟩
  refine ⟨a / aff G (q 0), fun w => ?_⟩

  have he (r) (hr : q r ≠ 0) :
      q r ⬝ᵥ w = aff G (q r) * (tang G (q r) ⬝ᵥ (G *ᵥ tx 0 w)) := by
    have H := wav_dot h hr (tx 0 w)
    rw [dot_tx_zero, sp_wav] at H
    exact H
  have hL := hq.dotProduct (hasDerivAt_const 0 w)
  have hb := ht.dotProduct (hasDerivAt_const 0 (G *ᵥ tx 0 w))
  rw [dotProduct_zero, add_zero] at hL hb
  rw [he 0 hp, ← mul_assoc, div_mul_cancel₀ _ (aff_neg h hp).ne]
  refine hL.unique ((ha.mul hb).congr_of_eventuallyEq ?_)
  exact (hq.continuousAt.eventually (eventually_ne_nhds hp)).mono he

lemma vert_twist (h : Sliced G) (hp : p ≠ 0) {u : V 3}
    (hu : ∀ c : ℝ, u ≠ c • p) :
    u ⬝ᵥ fderiv ℝ (vel G) p u < 0 := by
  obtain ⟨c, he⟩ := vert_factor h hp u
  rw [he, vert_image h hp, mul_zero, zero_add]
  apply mul_neg_of_neg_of_pos (aff_neg h hp)
  have hker : SpacelikeKer G (Pi.single 0 1) :=
    h.spacelikeKer_iff.mpr (by rw [bil_single]; exact h.inv_neg)
  apply hker (by simp)
  intro hz
  apply hu c
  funext i
  simpa [hz, bil] using he (Pi.single i 1)

lemma vert_symm (h : Sliced G) (hp : p ≠ 0) (u w : V 3) :
    u ⬝ᵥ fderiv ℝ (vel G) p w = w ⬝ᵥ fderiv ℝ (vel G) p u := by
  obtain ⟨_, hu⟩ := vert_factor h hp u
  obtain ⟨_, hw⟩ := vert_factor h hp w
  rw [hu, hw, vert_image h hp, vert_image h hp, mul_zero, mul_zero, bil_comm h.isSymm]

lemma vert_kills (h : Sliced G) (hp : p ≠ 0) : fderiv ℝ (vel G) p p = 0 := by
  funext i
  have H := vert_symm h hp (Pi.single i 1) p
  rw [vert_image h hp] at H
  simpa using H

end

/-!
## Basic properties of the null ray flow

We check regularity of the Hamiltonian system, hence wellposedness. Use
`Lives g s e t` when the null ray started in phase `e` at time `s` lives until
time `t`; the phase reached is `ray g s e t`. Use `Through` to restrict to
a working region.
-/

section

variable {g : Met} {z : V 4} {p : V 3} {s t u : ℝ} {e : Phase}
variable {ι : Type*} {l : Filter ι} {n : ℕ∞ω}

section param

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
variable {G : A → Met} {Gi : ι → A → Met} {a : A}

lemma tends_force_param
    (hg : TendsCAt (n + 1) l (fun i y => Gi i y.1 y.2) (fun y => G y.1 y.2) (a, z))
    (hs : Sliced (G a z)) (hp : p ≠ 0) :
    TendsCAt n l (fun i y => force (Gi i y.1.1) y.2 y.1.2)
      (fun y => force (G y.1.1) y.2 y.1.2) ((a, p), z) := by
  have hid := tendsCAt_id (n := n + 1) (l := l) (x := ((a, p), z))
  have h₁ := (hid.fst.fst.prodMk hid.snd).andThen hg
  have h₂ := (h₁.prodMk hid.fst.snd).post (cd_ham hs hp)
  let L := fun f : V 4 →L[ℝ] ℝ => -(fun j : Fin 3 => f (Pi.single j.succ 1))
  have hc : ContDiff ℝ n L := by
    refine (contDiff_pi.mpr fun j => ?_).neg
    exact contDiff_id.clm_apply contDiff_const
  exact (h₂.fderiv2 le_rfl).post hc.contDiffAt

lemma tends_field_param
    (hg : TendsCAt (n + 1) l (fun i y => Gi i y.1 y.2) (fun y => G y.1 y.2)
      (a, tx s e.1))
    (hs : Sliced (G a (tx s e.1))) (hp : e.2 ≠ 0) :
    TendsCAt n l (fun i y => field (Gi i y.1) y.2)
      (fun y => field (G y.1) y.2) (a, s, e) := by
  have hid := tendsCAt_id (n := n) (l := l) (x := (a, s, e))
  have hz := (hid.snd.fst.prodMk hid.snd.snd.fst).post (txCLE 3).contDiff.contDiffAt
  have hm := (hid.fst.prodMk hz).andThen (hg.of_le (by simp))
  have hv := (hm.prodMk hid.snd.snd.snd).post (cd_vel hs hp)
  exact hv.prodMk (((hid.fst.prodMk hid.snd.snd.snd).prodMk hz).andThen
    (tends_force_param hg hs hp))

end param

lemma tends_field {gi : ι → Met}
    (hg : TendsCAt (n + 1) l gi g (tx s e.1))
    (hs : Sliced (g (tx s e.1))) (hp : e.2 ≠ 0) :
    TendsCAt n l (fun i => field (gi i)) (field g) (s, e) := by
  have hp' := tends_field_param (a := (0 : ℝ)) (e := e) (s := s)
    (Gi := fun i _ => gi i) (G := fun _ => g)
    (tendsCAt_id.snd.andThen hg) hs hp
  exact ((tendsCAt_fixed (c := (0 : ℝ))).prodMk tendsCAt_id).andThen hp'

lemma cd_field (hg : ContDiffAt ℝ (n + 1) g (tx s e.1))
    (hs : Sliced (g (tx s e.1))) (hp : e.2 ≠ 0) :
    ContDiffAt ℝ n (field g) (s, e) :=
  (tends_field (l := pure ()) hg.tendsCAt hs hp).contDiffAt

lemma cd1_field {q : ℝ × Phase} (hq : q ∈ domain g) :
    ContDiffAt ℝ 1 (field g) q :=
  cd_field hq.1.cd hq.1.sliced hq.2

theorem good (g : Met) : (rays g).Good :=
  ode_good_of_contDiffOn (isOpen_domain g)
    fun _ h => (cd1_field h).contDiffWithinAt

@[simp] lemma ray_self (g : Met) (s : ℝ) (e : Phase) :
    ray g s e s = e := (rays g).flow_self s e

lemma lives_refl (he : (s, e) ∈ domain g) : Lives g s e s :=
  (good g).lives_refl he

namespace Lives

variable (h : Lives g s e t)
include h

lemma start : (s, e) ∈ domain g := (good g).start h

lemma finish : (t, ray g s e t) ∈ domain g := (good g).finish h

lemma deriv : HasDerivAt (ray g s e) (field g (t, ray g s e t)) t :=
  (good g).hasDerivAt h

lemma base_deriv : HasDerivAt (fun r => tx r (ray g s e r).1)
    (tang (g (tx t (ray g s e t).1)) (ray g s e t).2) t :=
  (hasDerivAt_id' _).tx h.deriv.fst

lemma eventually : ∀ᶠ q in 𝓝 (s, e, t), Lives g q.1 q.2.1 q.2.2 :=
  (good g).isOpen_flowSet.mem_nhds h

lemma rev : Lives g t (ray g s e t) s := h.symm

lemma trans (hu : Lives g t (ray g s e t) u) : Lives g s e u :=
  (good g).lives_trans h hu

lemma sub (hu : u ∈ uIcc s t) : Lives g s e u :=
  (good g).uIcc_life h hu

lemma changeStart (hu : Lives g s e u) : Lives g t (ray g s e t) u :=
  ((good g).lives_flow h).mpr hu

lemma comp (hu : Lives g s e u) :
    ray g t (ray g s e t) u = ray g s e u :=
  (good g).flow_flow h hu

lemma back : ray g t (ray g s e t) s = e :=
  (good g).flow_back h

end Lives

lemma follows {c : ℝ → Phase} (hc : (rays g).Sol c (uIcc s t)) (he : c s = e) :
    Lives g s e t ∧ ray g s e t = c t := by
  subst e
  exact ⟨⟨_, hc, rfl⟩,
    (good g).eq_of_sol isPreconnected_uIcc hc left_mem_uIcc right_mem_uIcc⟩

variable {U W : Set (V 4)}

lemma through_univ : Through g univ s e t ↔ Lives g s e t :=
  ⟨Through.lives, fun h => ⟨h, fun _ _ => mem_univ _⟩⟩

lemma through_refl (he : (s, e) ∈ domain g) (h : tx s e.1 ∈ U) :
    Through g U s e s := by
  refine ⟨lives_refl he, ?_⟩
  simpa using h

namespace Through

variable (h : Through g U s e t)
include h

lemma start : tx s e.1 ∈ U := by simpa using h.mem s left_mem_uIcc

lemma finish : tx t (ray g s e t).1 ∈ U :=
  h.mem t right_mem_uIcc

lemma mono (hW : U ⊆ W) : Through g W s e t :=
  ⟨h.lives, fun u hu => hW (h.mem u hu)⟩

lemma sub (hu : u ∈ uIcc s t) : Through g U s e u :=
  ⟨h.lives.sub hu, fun _ hv => h.mem _ (uIcc_subset_uIcc_left hu hv)⟩

lemma rev : Through g U t (ray g s e t) s := by
  refine ⟨h.lives.rev, fun u hu => ?_⟩
  rw [uIcc_comm] at hu
  rw [h.lives.comp (h.lives.sub hu)]
  exact h.mem u hu

lemma trans (hu : Through g U t (ray g s e t) u) : Through g U s e u := by
  have hl := h.lives.trans hu.lives
  refine ⟨hl, fun v hv => ?_⟩
  rcases uIcc_subset_uIcc_union_uIcc (b := t) hv with hv' | hv'
  · exact h.mem v hv'
  · rw [← h.lives.comp (hl.sub hv)]
    exact hu.mem v hv'

lemma changeStart (hu : Through g U s e u) : Through g U t (ray g s e t) u :=
  h.rev.trans (by rw [h.lives.back]; exact hu)

lemma eventually_of_mem
    (hm : ∀ u ∈ uIcc s t, W ∈ 𝓝 (tx u (ray g s e u).1)) :
    ∀ᶠ q in 𝓝 (s, e, t), Through g W q.1 q.2.1 q.2.2 := by
  have hc : Continuous (fun y : ℝ × Phase => tx y.1 y.2.1) :=
    (txCLE 3).continuous.comp (continuous_fst.prodMk continuous_snd.fst)
  have hseg := (good g).eventually_segment h.lives
    (fun u hu => hc.continuousAt.preimage_mem_nhds (hm u hu))
  filter_upwards [h.lives.eventually, hseg] with q hl hm
  exact ⟨hl, hm⟩

lemma eventually (ho : IsOpen U) :
    ∀ᶠ q in 𝓝 (s, e, t), Through g U q.1 q.2.1 q.2.2 :=
  h.eventually_of_mem fun u hu => ho.mem_nhds (h.mem u hu)

end Through

lemma followsThrough {c : ℝ → Phase} (hc : (rays g).Sol c (uIcc s t)) (he : c s = e)
    (hm : ∀ u ∈ uIcc s t, tx u (c u).1 ∈ U) :
    Through g U s e t ∧ ray g s e t = c t := by
  obtain ⟨hl, h⟩ := follows hc he
  refine ⟨⟨hl, fun u hu => ?_⟩, h⟩
  rw [(follows ((good g).mono hc (uIcc_subset_uIcc_left hu)) he).2]
  exact hm u hu

lemma Regular.congr (h : Regular g z) {g' : Met} (he : g' =ᶠ[𝓝 z] g) : Regular g' z :=
  ⟨h.cd.congr_of_eventuallyEq he, (he.and h.sliced_near).mono fun _ ⟨hy, hy'⟩ => hy ▸ hy'⟩

lemma Through.congr (h : Through g U s e t) {g' : Met}
    (he : ∀ z ∈ U, g' =ᶠ[𝓝 z] g) :
    Through g' U s e t ∧ ray g' s e t = ray g s e t := by
  refine followsThrough ?_ (ray_self ..) h.mem
  intro u hu
  have hl := h.lives.sub hu
  have he' := he _ (h.mem u hu)
  refine ⟨⟨hl.finish.1.congr he', hl.finish.2⟩, ?_⟩
  rw [field_congr he']
  exact hl.deriv.hasDerivWithinAt

@[simp] lemma rescale_fst (r : ℝ) (e : Phase) : (rescale r e).1 = e.1 := rfl
@[simp] lemma rescale_snd (r : ℝ) (e : Phase) : (rescale r e).2 = r • e.2 := rfl

@[simp] lemma rescale_one (e : Phase) : rescale 1 e = e :=
  Prod.ext rfl (one_smul ..)

lemma rescale_mul (r r' : ℝ) (e : Phase) :
    rescale (r * r') e = rescale r (rescale r' e) :=
  Prod.ext rfl (mul_smul ..)

variable {r : ℝ}

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : ℝ → E × F} {v : E × F}

-- Preserve the HasDerivAt spelling for chaining.

lemma deriv_fst (h : HasDerivAt f v t) : HasDerivAt (fun r => (f r).1) v.1 t := h.fst
lemma deriv_snd (h : HasDerivAt f v t) : HasDerivAt (fun r => (f r).2) v.2 t := h.snd
end

lemma field_rescale (hr : 0 < r) :
    field g (s, rescale r e) = rescale r (field g (s, e)) :=
  Prod.ext (vel_smul _ _ hr) (force_smul _ _ _ hr.le)

private lemma through_rescale_aux (h : Through g U s e t) (hr : 0 < r) :
    Through g U s (rescale r e) t ∧ ray g s (rescale r e) t = rescale r (ray g s e t) := by
  refine followsThrough (c := fun u => rescale r (ray g s e u)) ?_
    (congrArg _ (ray_self ..)) h.mem
  intro u hu
  have hl := h.lives.sub hu
  refine ⟨⟨hl.finish.1, smul_ne_zero hr.ne' hl.finish.2⟩, ?_⟩
  rw [field_rescale hr]
  apply HasDerivAt.hasDerivWithinAt
  exact (deriv_fst hl.deriv).prodMk ((deriv_snd hl.deriv).const_smul r)

lemma through_rescale (hr : 0 < r) :
    Through g U s (rescale r e) t ↔ Through g U s e t := by
  refine ⟨fun h => ?_, fun h => (through_rescale_aux h hr).1⟩
  have H := (through_rescale_aux h (inv_pos.mpr hr)).1
  rwa [← rescale_mul, inv_mul_cancel₀ hr.ne', rescale_one] at H

lemma lives_rescale (hr : 0 < r) :
    Lives g s (rescale r e) t ↔ Lives g s e t := by
  rw [← through_univ, through_rescale hr, through_univ]

lemma ray_rescale (hr : 0 < r) :
    ray g s (rescale r e) t = rescale r (ray g s e t) := by
  by_cases h : Lives g s e t
  · exact (through_rescale_aux (through_univ.mpr h) hr).2
  unfold ray Evolution.flow
  rw [dite_eq_right h, dite_eq_right ((lives_rescale hr).not.mpr h)]

variable {K : Set (V 4)}

/-- Uniform short segments over a compact base, with arbitrary
nonzero initial spatial momentum. -/
lemma short_compact (hK : IsCompact K) (hr : ∀ z ∈ K, Regular g z)
    (ho : IsOpen U) (hU : K ⊆ U) :
    ∀ᶠ d in 𝓝 (0 : ℝ), ∀ s e, tx s e.1 ∈ K → e.2 ≠ 0 → Through g U s e (s + d) := by
  let Q := Metric.sphere (0 : V 3) 1
  have he : ∀ᶠ d in 𝓝 (0 : ℝ), ∀ a ∈ K ×ˢ Q,
      Through g U (a.1 0) (sp a.1, a.2) (a.1 0 + d) := by
    refine (hK.prod (isCompact_sphere ..)).eventually_all ?_
    rintro ⟨z, p⟩ ⟨hz, hp⟩
    have hp0 : p ≠ 0 := by rintro rfl; simp at hp
    have h : Through g U (z 0) (sp z, p) (z 0 + 0) := by
      rw [add_zero]
      apply through_refl
      · exact ⟨by simpa using hr z hz, hp0⟩
      · simpa using hU hz
    have hc : Continuous (fun y : ℝ × V 4 × V 3 =>
        (y.2.1 0, (sp y.2.1, y.2.2), y.2.1 0 + y.1)) := by
      have h₁ := (txCLE 3).symm.continuous.comp
        (continuous_snd (X := ℝ) (Y := V 4 × V 3)).fst
      exact h₁.fst.prodMk ((h₁.snd.prodMk continuous_snd.snd).prodMk
        (h₁.fst.add continuous_fst))
    rw [← nhds_prod_eq]
    exact (hc.tendsto (0, z, p)).eventually (h.eventually ho)
  filter_upwards [he] with d hd s e he hp
  have hn := norm_pos_iff.mpr hp
  have hq : ‖e.2‖⁻¹ • e.2 ∈ Q := by
    unfold Q
    rw [Metric.mem_sphere, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr hn).le, inv_mul_cancel₀ hn.ne']
  have H := hd (tx s e.1, _) ⟨he, hq⟩
  apply (through_rescale (inv_pos.mpr hn)).mp
  simpa [rescale] using H

lemma continue_compact (hK : IsCompact K) (hr : ∀ z ∈ K, Regular g z)
    (ho : IsOpen U) (hU : K ⊆ U)
    (hf : ∃ᶠ u in 𝓝 t, Through g U s e u ∧ tx u (ray g s e u).1 ∈ K) :
    Through g U s e t := by
  have ht : Tendsto (fun u => t - u) (𝓝 t) (𝓝 0) :=
    (sub_self t) ▸ (tendsto_const_nhds.sub tendsto_id)
  obtain ⟨u, ⟨hu, hm⟩, h⟩ := (hf.and_eventually
    (ht.eventually (short_compact hK hr ho hU))).exists
  apply hu.trans
  simpa using h _ _ hm hu.lives.finish.2

/-- Continuation criterion on a whole interval: it suffices to trap all
through endpoints over a compact subset. -/
lemma trap_compact (hK : IsCompact K) (hr : ∀ z ∈ K, Regular g z)
    (ho : IsOpen U) (hU : K ⊆ U)
    {I : Set ℝ} (hI : IsPreconnected I) (hs : s ∈ I) (ht : t ∈ I)
    (he : (s, e) ∈ domain g) (hm : tx s e.1 ∈ U)
    (h : ∀ u ∈ I, Through g U s e u → tx u (ray g s e u).1 ∈ K) :
    Through g U s e t := by
  refine Evolution.induction_clopen hI hs (Through g U s e) (through_refl he hm) ?_ ?_ _ ht
  · intro u hu hl
    exact (tendsto_const_nhds.prodMk_nhds
      (tendsto_const_nhds.prodMk_nhds continuousWithinAt_id)).eventually
        (hl.eventually ho)
  · intro u hu hf
    apply continue_compact hK hr ho hU
    rw [frequently_nhdsWithin_iff] at hf
    exact hf.mono fun v hv => ⟨hv.1, h v hv.2 hv.1⟩

lemma isCompact_through_locus (hK : IsCompact K) (hr : ∀ z ∈ K, Regular g z) :
    IsCompact {t | Through g K s e t} := by
  apply (hK.image (continuous_apply 0)).of_isClosed_subset _ (fun t ht => ⟨_, ht.finish, rfl⟩)
  refine isClosed_of_closure_subset fun t hf => ?_
  rw [mem_closure_iff_frequently] at hf
  have ht := continue_compact hK hr isOpen_univ (subset_univ _)
    (hf.mono fun _ h => ⟨through_univ.mpr h.lives, h.finish⟩)
  refine ⟨ht.lives, fun u hu => ?_⟩
  by_cases hut : u = t
  · subst u
    exact hK.isClosed.mem_of_frequently_of_tendsto (hf.mono fun _ h => h.finish)
      ht.lives.base_deriv.continuousAt
  have he : ∀ᶠ v in 𝓝 t, u ∈ uIcc s v := by
    rcases mem_uIcc.mp hu with ⟨h, h'⟩ | ⟨h', h⟩
    · exact (eventually_ge_nhds (h'.lt_of_ne hut)).mono fun _ hv =>
        mem_uIcc.mpr (.inl ⟨h, hv⟩)
    · exact (eventually_le_nhds (h'.lt_of_ne (Ne.symm hut))).mono fun _ hv =>
        mem_uIcc.mpr (.inr ⟨hv, h⟩)
  obtain ⟨v, hv, huv⟩ := (hf.and_eventually he).exists
  exact hv.mem _ huv

lemma Through.extend (h : Through g U s e t) (he : tx t (ray g s e t).1 ∈ interior U) :
    ∀ᶠ u in 𝓝 t, Through g U s e u := by
  have h₀ := (through_refl h.lives.finish he).eventually isOpen_interior
  filter_upwards [(tendsto_const_nhds.prodMk_nhds
    (tendsto_const_nhds.prodMk_nhds tendsto_id)).eventually h₀] with u hu
  exact h.trans (hu.mono interior_subset)

lemma exit_compact (hK : IsCompact K) (hr : ∀ z ∈ K, Regular g z)
    (hs : tx s e.1 ∈ K) (hp : e.2 ≠ 0) :
    ∃ t ≥ s, Through g K s e t ∧ tx t (ray g s e t).1 ∉ interior K := by
  have h₀ : Through g K s e s := through_refl ⟨hr _ hs, hp⟩ hs
  obtain ⟨t, ht, he⟩ := (isCompact_through_locus hK hr).exists_isMaxOn
    ⟨s, h₀⟩ continuousOn_id
  refine ⟨t, he h₀, ht, fun hm => ?_⟩
  obtain ⟨u, hu, hu'⟩ := (frequently_gt_nhds t |>.and_eventually (ht.extend hm)).exists
  exact hu.not_ge (he hu')

lemma exit_compact_past (hK : IsCompact K) (hr : ∀ z ∈ K, Regular g z)
    (hs : tx s e.1 ∈ K) (hp : e.2 ≠ 0) :
    ∃ t ≤ s, Through g K s e t ∧ tx t (ray g s e t).1 ∉ interior K := by
  have h₀ : Through g K s e s := through_refl ⟨hr _ hs, hp⟩ hs
  obtain ⟨t, ht, he⟩ := (isCompact_through_locus hK hr).exists_isMinOn
    ⟨s, h₀⟩ continuousOn_id
  refine ⟨t, he h₀, ht, fun hm => ?_⟩
  obtain ⟨u, hu, hu'⟩ := (frequently_lt_nhds t |>.and_eventually (ht.extend hm)).exists
  exact hu.not_ge (he hu')

lemma isOpen_throughSet (g : Met) (ho : IsOpen U) : IsOpen (throughSet g U) :=
  isOpen_iff_mem_nhds.mpr fun _ h => Through.eventually h ho

/-! ## Time translation -/

section

variable {E : Sort*}

lemma tx_shift (s a : ℝ) (x : V 3) : tx s x + tx a 0 = tx (s + a) x := by
  rw [← tx_add, add_zero]

lemma shift_tx (a : ℝ) (f : V 4 → E) (s : ℝ) (x : V 3) :
    shift a f (tx s x) = f (tx (s + a) x) := by rw [shift, tx_shift]

@[simp] lemma shift_zero (f : V 4 → E) : shift 0 f = f := by
  funext z
  simp [shift]

lemma shift_shift (a b : ℝ) (f : V 4 → E) :
    shift a (shift b f) = shift (a + b) f := by
  funext z
  simp only [shift, add_assoc, tx_shift]

lemma Regular.translate {b : V 4} (h : Regular g (z + b)) :
    Regular (fun y => g (y + b)) z :=
  ⟨h.cd.comp z (contDiffAt_id.add contDiffAt_const),
    (continuousAt_id.add continuousAt_const).eventually h.sliced_near⟩

lemma regular_shift (a : ℝ) :
    Regular (shift a g) z ↔ Regular g (z + tx a 0) := by
  refine ⟨fun h => ?_, Regular.translate⟩
  have ht : Regular (shift (-a) (shift a g)) (z + tx a 0) :=
    Regular.translate (by rw [add_assoc, tx_shift]; simpa)
  rwa [shift_shift, neg_add_cancel, shift_zero] at ht

lemma domain_shift (a : ℝ) :
    (s, e) ∈ domain (shift a g) ↔ (s + a, e) ∈ domain g := by
  simp [domain, regular_shift, tx_shift]

lemma force_translate (g : Met) (b z : V 4) (p : V 3) :
    force (fun y => g (y + b)) z p = force g (z + b) p := by
  unfold force grad pd
  rw [fderiv_comp_add_right (f := fun y => ham (g y) p)]

lemma field_shift (a : ℝ) (g : Met) (s : ℝ) (e : Phase) :
    field (shift a g) (s, e) = field g (s + a, e) := by
  simp only [field, shift_tx]
  unfold shift
  rw [force_translate, tx_shift]

lemma cov_shift (a : ℝ) (g : Met) (s : ℝ) (e : Phase) :
    cov (shift a g) s e = cov g (s + a) e := by rw [cov, cov, shift_tx]

lemma mem_shift (a : ℝ) :
    u + a ∈ uIcc (s + a) (t + a) ↔ u ∈ uIcc s t := by simp [mem_uIcc]

private lemma shift_aux (a : ℝ) (h : Lives g (s + a) e (t + a)) :
    Lives (shift a g) s e t ∧ ray (shift a g) s e t = ray g (s + a) e (t + a) := by
  refine follows (c := fun u => ray g (s + a) e (u + a)) ?_ (ray_self ..)
  intro u hu
  have hl := h.sub ((mem_shift a).mpr hu)
  refine ⟨(domain_shift a).mpr hl.finish, ?_⟩
  rw [field_shift]
  exact (hl.deriv.comp_add_const u a).hasDerivWithinAt

lemma lives_shift (a : ℝ) : Lives (shift a g) s e t ↔ Lives g (s + a) e (t + a) := by
  refine ⟨fun h => ?_, fun h => (shift_aux a h).1⟩
  have h' : Lives (shift a g) (s + a + -a) e (t + a + -a) := by simpa
  simpa [shift_shift] using (shift_aux (-a) h').1

lemma ray_shift (a : ℝ) (g : Met) (s : ℝ) (e : Phase) (t : ℝ) :
    ray (shift a g) s e t = ray g (s + a) e (t + a) := by
  by_cases h : Lives g (s + a) e (t + a)
  · exact (shift_aux a h).2
  unfold ray Evolution.flow
  rw [dite_eq_right h, dite_eq_right ((lives_shift a).not.mpr h)]

lemma through_shift (a : ℝ) (hU : ∀ z, z ∈ U ↔ z + tx a 0 ∈ W) :
    Through (shift a g) U s e t ↔ Through g W (s + a) e (t + a) := by
  constructor
  · intro h
    refine ⟨(lives_shift a).mp h.lives, fun u hu => ?_⟩
    obtain ⟨v, rfl⟩ : ∃ v, u = v + a := ⟨u - a, (sub_add_cancel ..).symm⟩
    have H := (hU _).mp (h.mem v ((mem_shift a).mp hu))
    rwa [tx_shift, ray_shift] at H
  · intro h
    refine ⟨(lives_shift a).mpr h.lives, fun u hu => ?_⟩
    rw [hU, tx_shift, ray_shift]
    exact h.mem _ ((mem_shift a).mpr hu)

end

/-! ## Basic projective API -/

@[simp] lemma normed_fst (e : Phase) : (normed e).1 = e.1 := rfl

lemma normed_snd (e : Phase) : (normed e).2 = dir e.2 := rfl

lemma normed_eq (h : rad e.2 = 1) : normed e = e :=
  Prod.ext rfl (dir_eq h)

lemma normed_of_zero (h : e.2 = 0) : normed e = e :=
  Prod.ext rfl (by rw [normed_snd, h, dir_zero])

@[simp] lemma rescale_normed (e : Phase) : rescale (rad e.2) (normed e) = e :=
  Prod.ext rfl (rad_smul_dir _)

lemma rad_normed (h : e.2 ≠ 0) : rad (normed e).2 = 1 :=
  rad_dir h

lemma normed_rescale (hr : 0 < r) (e : Phase) :
    normed (rescale r e) = normed e :=
  Prod.ext rfl (dir_smul hr _)

@[simp] lemma normed_normed (e : Phase) : normed (normed e) = normed e :=
  Prod.ext rfl (dir_dir _)

lemma exists_rescale (e : Phase) : ∃ r > 0, normed e = rescale r e := by
  by_cases h : e.2 = 0
  · exact ⟨1, one_pos, by rw [normed_of_zero h, rescale_one]⟩
  exact ⟨_, inv_pos.mpr (rad_pos_iff.mpr h), rfl⟩

lemma cd_normed (he : e.2 ≠ 0) : ContDiffAt ℝ n normed e :=
  contDiffAt_fst.prodMk ((contDiffAt_dir he).comp _ contDiffAt_snd)

@[simp] lemma lives_normed : Lives g s (normed e) t ↔ Lives g s e t := by
  obtain ⟨_, hr, he⟩ := exists_rescale e
  rw [he, lives_rescale hr]

@[simp] lemma through_normed : Through g U s (normed e) t ↔ Through g U s e t := by
  obtain ⟨_, hr, he⟩ := exists_rescale e
  rw [he, through_rescale hr]

lemma pRay_fst (g : Met) (s : ℝ) (e : Phase) (t : ℝ) :
    (pRay g s e t).1 = (ray g s e t).1 := rfl

lemma pRay_rescale (hr : 0 < r) :
    pRay g s (rescale r e) t = pRay g s e t := by
  rw [pRay, ray_rescale hr, normed_rescale hr, pRay]

@[simp] lemma pRay_normed (g : Met) (s : ℝ) (e : Phase) (t : ℝ) :
    pRay g s (normed e) t = pRay g s e t := by
  obtain ⟨_, hr, he⟩ := exists_rescale e
  rw [he, pRay_rescale hr]

@[simp] lemma pRay_self (g : Met) (s : ℝ) (e : Phase) : pRay g s e s = normed e := by
  rw [pRay, ray_self]

lemma pRay_shift (a : ℝ) (g : Met) (s : ℝ) (e : Phase) (t : ℝ) :
    pRay (shift a g) s e t = pRay g (s + a) e (t + a) := by rw [pRay, ray_shift, pRay]

lemma mult_rescale (hr : 0 < r) :
    mult g s (rescale r e) t = mult g s e t := by
  rw [mult, ray_rescale hr, rescale_snd, rescale_snd, rad_smul, rad_smul,
    abs_of_pos hr, mul_div_mul_left _ _ hr.ne', mult]

@[simp] lemma mult_normed (g : Met) (s : ℝ) (e : Phase) (t : ℝ) :
    mult g s (normed e) t = mult g s e t := by
  obtain ⟨_, hr, he⟩ := exists_rescale e
  rw [he, mult_rescale hr]

lemma mult_self (g : Met) (s : ℝ) (he : e.2 ≠ 0) : mult g s e s = 1 := by
  rw [mult, ray_self, div_self (rad_pos_iff.mpr he).ne']

lemma mult_shift (a : ℝ) (g : Met) (s : ℝ) (e : Phase) (t : ℝ) :
    mult (shift a g) s e t = mult g (s + a) e (t + a) := by rw [mult, ray_shift, mult]

namespace Lives

variable (h : Lives g s e t)
include h

lemma rad_pos : 0 < rad (ray g s e t).2 := rad_pos_iff.mpr h.finish.2

lemma rad_pRay : rad (pRay g s e t).2 = 1 := rad_normed h.finish.2

lemma p_finish : (t, pRay g s e t) ∈ domain g :=
  ⟨h.finish.1, rad_pos_iff.mp (by rw [h.rad_pRay]; exact one_pos)⟩

lemma p_iff : Lives g t (pRay g s e t) u ↔ Lives g s e u :=
  lives_normed.trans ⟨h.trans, h.changeStart⟩

lemma p_rev : Lives g t (pRay g s e t) s := lives_normed.mpr h.rev

lemma p_comp (hu : Lives g s e u) :
    pRay g t (pRay g s e t) u = pRay g s e u := by
  rw [show pRay g s e t = normed (ray g s e t) from rfl, pRay_normed, pRay, h.comp hu, pRay]

lemma p_back : pRay g t (pRay g s e t) s = normed e := by
  rw [h.p_comp (lives_refl h.start), pRay_self]

lemma mult_pos : 0 < mult g s e t :=
  div_pos (rad_pos_iff.mpr h.start.2) h.rad_pos

lemma mult_comp (hu : Lives g s e u) :
    mult g s e t * mult g t (ray g s e t) u = mult g s e u := by
  rw [mult, mult, h.comp hu, div_mul_div_cancel₀ h.rad_pos.ne', mult]

lemma mult_p_comp (hu : Lives g s e u) :
    mult g s e t * mult g t (pRay g s e t) u = mult g s e u := by
  rw [pRay, mult_normed, h.mult_comp hu]

lemma mult_rev :
    mult g t (ray g s e t) s = (mult g s e t)⁻¹ := by
  rw [mult, h.back, mult, inv_div]

lemma mult_p_rev :
    mult g t (pRay g s e t) s = (mult g s e t)⁻¹ := by
  rw [pRay, mult_normed, h.mult_rev]

end Lives

lemma Through.p_iff (h : Through g U s e t) :
    Through g U t (pRay g s e t) u ↔ Through g U s e u :=
  through_normed.trans ⟨h.trans, h.changeStart⟩

lemma Through.p_rev (h : Through g U s e t) :
    Through g U t (pRay g s e t) s :=
  through_normed.mpr h.rev

end

/-! ## Full covector evolution -/

variable {g : Met} {z : V 4} {p : V 3} {s t : ℝ} {e : Phase}

/-- Spacetime force, giving the rate of change of wave covector. -/
def pushCov (g : Met) (z : V 4) (p : V 3) : V 4 :=
  -grad (fun y => ham (g y) p) z

lemma sp_pushCov (g : Met) (z : V 4) (p : V 3) :
    sp (pushCov g z p) = force g z p :=
  sp_neg _

lemma pushCov_dot (h : Regular g z) (hp : p ≠ 0) (v : V 4) :
    pushCov g z p ⬝ᵥ v = -hamVar (g z) p (fderiv ℝ g z v) := by
  rw [pushCov, neg_dotProduct, grad_dot, h.fderiv_ham hp]

lemma Lives.deriv_cov (h : Lives g s e t) :
    HasDerivAt (fun r => cov g r (ray g s e r))
      (pushCov g (tx t (ray g s e t).1) (ray g s e t).2) t := by
  let y r := tx r (ray g s e r).1
  let q r := (ray g s e r).2
  let v := vel (g (y t)) (q t)
  let k := pushCov g (y t) (q t)
  have hr : Regular g (y t) := h.finish.1
  have hp : q t ≠ 0 := h.finish.2
  have hy : HasDerivAt y (tx 1 v) t := h.base_deriv
  have hq : HasDerivAt q (sp k) t := by unfold k; rw [sp_pushCov]; exact h.deriv.snd
  have h₁ := deriv_ham ((hr.cd.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t hy)
    hq (hy.continuousAt.eventually hr.sliced_near) hp
  have hh : HasDerivAt (fun r => ham (g (y r)) (q r))
      (hamVar (g (y t)) (q t) (fderiv ℝ g (y t) (tx 1 v)) + sp k ⬝ᵥ v) t := h₁
  have hd := hh.neg.tx hq
  have he := pushCov_dot hr hp (tx 1 v)
  change k ⬝ᵥ _ = _ at he
  rw [← neg_eq_iff_eq_neg.mpr he, dot_tx, mul_one, neg_add, neg_neg, add_neg_cancel_right,
    tx_sp] at hd
  exact hd

lemma pushCov_dual (h : Regular g z) (hp : p ≠ 0) (v : V 4) :
    2 * aff (g z) p * (pushCov g z p ⬝ᵥ v) =
      -bil (fderiv ℝ (fun y => (g y)⁻¹) z v) (wav (g z) p) (wav (g z) p) := by
  have hd : fderiv ℝ (fun y => (g y)⁻¹) z v = -pull (fderiv ℝ g z v) (g z)⁻¹ := by
    rw [pull, h.sliced.isSymm.inv.eq]
    exact (DFunLike.congr_fun (fderiv_comp z (differentiableAt_matrix_inv h.sliced.det_ne)
      (h.cd.differentiableAt (by decide))) v).trans (fderiv_matrix_inv h.sliced.det_ne _)
  rw [hd, neg_bil, neg_neg, bil_pull, raise_wav h.sliced hp, bil_smul_smul,
    pushCov_dot h hp, hamVar]
  ring

lemma pushCov_apply (h : Regular g z) (hp : p ≠ 0) (i : Fin 4) :
    pushCov g z p i =
      -bil (pd i (fun y => (g y)⁻¹) z) (wav (g z) p) (wav (g z) p) /
        (2 * aff (g z) p) := by
  rw [eq_div_iff (mul_ne_zero (by norm_num) (aff_neg h.sliced hp).ne), mul_comm, pd]
  simpa using pushCov_dual h hp (Pi.single i 1)

private lemma deriv_square {A : V 4 → Mat 4 4} (h : DifferentiableAt ℝ A z) (k v : V 4) :
    fderiv ℝ (fun y => bil (A y) k k) z v = bil (fderiv ℝ A z v) k k := by
  let L : Mat 4 4 →L[ℝ] ℝ := (dotProductB k).comp (mulVecB.flip k)
  exact DFunLike.congr_fun (L.hasFDerivAt.comp z h.hasFDerivAt).fderiv v

lemma pushCov_grad (h : Regular g z) (hp : p ≠ 0) :
    (2 * aff (g z) p) • pushCov g z p =
      -grad (fun y => bil (g y)⁻¹ (wav (g z) p) (wav (g z) p)) z := by
  have hd := (h.cd.differentiableAt (by decide)).matrix_inv h.sliced.det_ne
  funext i
  rw [Pi.smul_apply, smul_eq_mul, Pi.neg_apply, grad, pd, deriv_square hd]
  simpa using pushCov_dual h hp (Pi.single i 1)

/-! ## Optical phases -/

variable {φ : V 4 → ℝ}

/-- Eikonal residual in Hamilton–Jacobi form. -/
def defect (g : Met) (φ : V 4 → ℝ) (z : V 4) : ℝ :=
  grad φ z 0 + ham (g z) (sp (grad φ z))

lemma optical_iff (h : Sliced (g z)) :
    Optical g φ z ↔ defect g φ z = 0 ∧ sp (grad φ z) ≠ 0 := by
  constructor
  · intro ho
    have hw : Wav (g z) (grad φ z) := ⟨ho.1, ho.2⟩
    exact ⟨eq_neg_iff_add_eq_zero.mp (congrFun (hw.eq h) 0), hw.sp_ne h⟩
  · rintro ⟨he, hp⟩
    have hw := wav_spec h hp
    have he' : grad φ z = wav (g z) (sp (grad φ z)) := by
      nth_rw 1 [← tx_sp (grad φ z)]
      rw [wav, eq_neg_iff_add_eq_zero.mpr he]
    rw [← he'] at hw
    exact ⟨hw.null, hw.neg⟩

lemma grad_symm (h : ContDiffAt ℝ 2 φ z) (v w : V 4) :
    fderiv ℝ (grad φ) z v ⬝ᵥ w = fderiv ℝ (grad φ) z w ⬝ᵥ v := by
  have hg : DifferentiableAt ℝ (grad φ) z :=
    (h.grad (k := 1) le_rfl).differentiableAt (by simp)
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) z :=
    (h.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)
  have he (a b : V 4) : fderiv ℝ (grad φ) z a ⬝ᵥ b =
      fderiv ℝ (fderiv ℝ φ) z a b := by
    let L : (V 4 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ b
    have hl := (dotProductB.flip b).hasFDerivAt.comp z hg.hasFDerivAt
    have hr := L.hasFDerivAt.comp z hd.hasFDerivAt
    exact DFunLike.congr_fun (hl.unique (hr.congr_of_eventuallyEq
      (Eventually.of_forall fun y => grad_dot φ y b))) a
  rw [he, he]
  exact h.isSymmSndFDerivAt (by simp) v w

lemma grad_defect (h : Regular g z) (hφ : ContDiffAt ℝ 2 φ z)
    (hp : sp (grad φ z) ≠ 0) :
    fderiv ℝ (grad φ) z (tang (g z) (sp (grad φ z))) =
      pushCov g z (sp (grad φ z)) + grad (defect g φ) z := by
  have hm : DifferentiableAt ℝ (grad φ) z :=
    (hφ.grad (k := 1) le_rfl).differentiableAt (by simp)
  have hg := h.cd.differentiableAt (by decide)
  have hd : DifferentiableAt ℝ (defect g φ) z := by
    have h₁ := ((cd_ham (n := 1) h.sliced hp).differentiableAt (by simp)).comp z (hg.prodMk hm.sp)
    exact (differentiableAt_pi.mp hm 0).add h₁
  have he (v : V 4) :
      fderiv ℝ (grad φ) z (tang (g z) (sp (grad φ z))) ⬝ᵥ v =
      (pushCov g z (sp (grad φ z)) + grad (defect g φ) z) ⬝ᵥ v := by
    obtain ⟨c, rfl, hc⟩ := exists_curve z v
    have hw := hm.hasFDerivAt.comp_hasDerivAt 0 hc
    have hh := deriv_ham (hg.hasFDerivAt.comp_hasDerivAt 0 hc) hw.sp
      (hc.continuousAt.eventually h.sliced_near) hp
    have he := (hd.hasFDerivAt.comp_hasDerivAt 0 hc).unique ((hasDerivAt_pi.mp hw 0).add hh)
    rw [grad_symm hφ, tang, dot_tx, mul_one, add_dotProduct,
      grad_dot, pushCov_dot h hp, he]
    simp only [Function.comp_apply]
    exact (show ∀ a b c : ℝ, a + b = -c + (a + (c + b)) from fun _ _ _ => by abel) _ _ _
  funext i
  simpa using he (Pi.single i 1)

lemma force_defect (h : Regular g z) (hφ : ContDiffAt ℝ 2 φ z)
    (hp : sp (grad φ z) ≠ 0) :
    fderiv ℝ (fun y => sp (grad φ y)) z (tang (g z) (sp (grad φ z))) =
      force g z (sp (grad φ z)) + sp (grad (defect g φ) z) := by
  have hm : DifferentiableAt ℝ (grad φ) z :=
    (hφ.grad (k := 1) le_rfl).differentiableAt (by simp)
  have he (v : V 4) : fderiv ℝ (fun y => sp (grad φ y)) z v =
      sp (fderiv ℝ (grad φ) z v) :=
    DFunLike.congr_fun
      (((txCLE 3).symm.hasFDerivAt.comp z hm.hasFDerivAt).snd.fderiv) v
  rw [he, grad_defect h hφ hp, sp_add, sp_pushCov]

lemma optical_force (h : Regular g z) (hφ : ContDiffAt ℝ 2 φ z)
    (ho : ∀ᶠ y in 𝓝 z, Optical g φ y) :
    fderiv ℝ (fun y => sp (grad φ y)) z (tang (g z) (sp (grad φ z))) =
      force g z (sp (grad φ z)) := by
  have he : defect g φ =ᶠ[𝓝 z] fun _ => 0 :=
    (h.sliced_near.and ho).mono fun _ hy => ((optical_iff hy.1).mp hy.2).1
  rw [force_defect h hφ ((optical_iff h.sliced).mp ho.self_of_nhds).2,
    grad_congr he, grad_const, sp_zero, add_zero]

/-! ## Conformal factor -/

variable {G : Mat 4 4} {r : ℝ}

lemma Wav.scale {k : V 4} (h : Wav G k) (hr : 0 < r) : Wav (r • G) k := by
  refine ⟨?_, ?_⟩
  · rw [mat_inv_real_smul, bil, Matrix.smul_mulVec, dotProduct_smul, ← bil, h.null, smul_zero]
  · rw [mat_inv_real_smul, Matrix.smul_mulVec]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hr) h.neg

lemma ham_scale (hr : 0 < r) :
    ham (r • G) p = ham G p := smul_minSpeed hr ..

lemma wav_scale (hr : 0 < r) :
    wav (r • G) p = wav G p := by rw [wav, ham_scale hr, wav]

lemma aff_scale (hr : 0 < r) :
    aff (r • G) p = r⁻¹ * aff G p := by
  rw [aff, wav_scale hr, mat_inv_real_smul, Matrix.smul_mulVec]
  rfl

lemma vel_scale (hr : 0 < r) :
    vel (r • G) p = vel G p := by rw [vel, smul_minVel hr, vel]

lemma tang_scale (hr : 0 < r) :
    tang (r • G) p = tang G p := by rw [tang, vel_scale hr, tang]

variable {g' : Met} {U : Set (V 4)}

lemma field_conformal
    (hc : ∀ᶠ z in 𝓝 (tx s e.1), ∃ r : ℝ, 0 < r ∧ g' z = r • g z) :
    field g' (s, e) = field g (s, e) := by
  have hh : (fun z => ham (g' z) e.2) =ᶠ[𝓝 (tx s e.1)] fun z => ham (g z) e.2 := by
    filter_upwards [hc] with z ⟨_, hr, heq⟩
    rw [heq, ham_scale hr]
  obtain ⟨_, hr, heq⟩ := hc.self_of_nhds
  simp only [field, force]
  rw [grad_congr hh, heq, vel_scale hr]

lemma Through.conformal (h : Through g U s e t) (ho : IsOpen U)
    (hr : ∀ z ∈ U, Regular g' z)
    (hc : ∀ z ∈ U, ∃ r : ℝ, 0 < r ∧ g' z = r • g z) :
    Through g' U s e t ∧ ray g' s e t = ray g s e t := by
  refine followsThrough ?_ (ray_self ..) h.mem
  intro u hu
  have hl := h.lives.sub hu
  refine ⟨⟨hr _ (h.mem u hu), hl.finish.2⟩, ?_⟩
  have hc' := (ho.eventually_mem (h.mem u hu)).mono hc
  rw [field_conformal hc']
  exact hl.deriv.hasDerivWithinAt

lemma through_conformal (ho : IsOpen U)
    (hr : ∀ z ∈ U, Regular g z) (hr' : ∀ z ∈ U, Regular g' z)
    (hc : ∀ z ∈ U, ∃ r : ℝ, 0 < r ∧ g' z = r • g z) :
    Through g' U s e t ↔ Through g U s e t := by
  refine ⟨fun h => (h.conformal ho hr ?_).1, fun h => (h.conformal ho hr' hc).1⟩
  intro z hz
  obtain ⟨_, hp, he⟩ := hc z hz
  exact ⟨_, inv_pos.mpr hp, by rw [he, inv_smul_smul₀ hp.ne']⟩

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar
