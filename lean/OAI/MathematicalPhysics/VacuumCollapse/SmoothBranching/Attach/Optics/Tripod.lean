module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Eikonal.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet.API
import Mathlib.Analysis.Complex.ExponentialBounds
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Optics.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Geometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX

/-!
# A double-null tripod

Here we specify the properties we want in the as-yet local collar chart:
optical coordinates and transport of angular coordinates. We check
that these give exactly the DN gauge after change of variables;
and lay out the tripod already provided to us on the static shelf.
We construct the incoming optical function and angular coordinates
on Scri as well.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Optics

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter Host Far Static
open _root_.Matrix Bichar
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

/-- Raised conormal, past pointing for increasing optical functions. -/
def up (g : Met) (u : V 4 → ℝ) (p : V 4) : V 4 :=
  (g p)⁻¹ *ᵥ grad u p

def A : V 4 → V 3 := dir ∘ sp

def U (F : V 4 → V 4) : V 4 → ℝ := (-y) ∘ F
def T (F : V 4 → V 4) : V 4 → ℝ := t ∘ F

/-- Pair of optical coordinates with transported angles. -/
structure Pair (g : Met) (u t : V 4 → ℝ) (θ : V 4 → V 3) (p : V 4) : Prop where
  optU : Optical g u p
  optT : Optical g t p
  pair : bil (g p)⁻¹ (grad t p) (grad u p) < 0
  transT : fderiv ℝ θ p (up g t p) = 0
  transU : u p = 0 → fderiv ℝ θ p (up g u p) = 0

structure Base (F : V 4 → V 4) (p : V 4) : Prop where
  sp_ne : sp (F p) ≠ 0
  diff : DifferentiableAt ℝ F p
  det : (jacmat F p).det ≠ 0

structure Tripod (g : Met) (F : V 4 → V 4) (p : V 4) : Prop
    extends Base F p, Pair g (U F) (T F) (A ∘ F) p

variable {g : Met} {F : V 4 → V 4} {p : V 4}

section Local

variable {u u' t t' : V 4 → ℝ} {θ θ' : V 4 → V 3}

lemma up_congr (g : Met) (h : u =ᶠ[𝓝 p] u') : up g u p = up g u' p := by
  rw [up, grad_congr h]; rfl

lemma optical_congr (hu : Optical g u p) (h : u' =ᶠ[𝓝 p] u) :
    Optical g u' p := by rw [Optical, grad_congr h]; exact hu

lemma Pair.congr (h : Pair g u t θ p)
    (hu : u' =ᶠ[𝓝 p] u) (ht : t' =ᶠ[𝓝 p] t) (ha : θ' =ᶠ[𝓝 p] θ) :
    Pair g u' t' θ' p where
  optU := optical_congr h.optU hu
  optT := optical_congr h.optT ht
  pair := by rw [grad_congr hu, grad_congr ht]; exact h.pair
  transT := by rw [ha.fderiv_eq, up_congr _ ht]; exact h.transT
  transU := by rw [hu.eq_of_nhds, ha.fderiv_eq, up_congr _ hu]; exact h.transU

lemma Tripod.congr (h : Tripod g F p) {F' : V 4 → V 4} (he : F' =ᶠ[𝓝 p] F) :
    Tripod g F' p where
  sp_ne := he.eq_of_nhds.symm ▸ h.sp_ne
  diff := h.diff.congr_of_eventuallyEq he
  det := by rw [he.jacmat_eq]; exact h.det
  toPair := h.toPair.congr (he.fun_comp _) (he.fun_comp _) (he.fun_comp _)

lemma optical_wav (h : Optical g u p) : Wav (g p) (grad u p) := ⟨h.1, h.2⟩

lemma optical_up (h : Optical g u p) : fderiv ℝ u p (up g u p) = 0 := by
  rw [← grad_dot]; exact h.1

/-- Orientation test using a future causal vector. -/
lemma wav_of_causal {m : Mat 4 4} (hs : Sliced m) {k v : V 4}
    (hn : bil m⁻¹ k k = 0) (hv : (Cone.ofSlice m).causal v)
    (h : 0 < k ⬝ᵥ v) : Wav m k := by
  have hneg : bil m v (-(m⁻¹ *ᵥ k)) < 0 := by
    rw [hs.toLorentz.bil_comm, bil_neg_left, hs.toLorentz.bil_raise_left]
    exact neg_neg_of_pos h
  have hca := hs.good.causal_of_bil_neg hv
    (by rw [Cone.ofSlice_g, bil_neg_neg, hs.toLorentz.bil_raise, hn]) hneg
  exact ⟨hn, neg_pos.mp (hs.causal_pos hca (fun e => hneg.ne (by rw [e, bil_zero_right])))⟩

lemma wav_of_pair {m : Mat 4 4} (hs : Sliced m) {k l : V 4} (hl : Wav m l)
    (hn : bil m⁻¹ k k = 0) (h : bil m⁻¹ k l < 0) : Wav m k :=
  wav_of_causal hs hn (hs.good.mono_iff.mp (hl.mono hs))
    (by rw [dotProduct_neg]; exact neg_pos.mpr h)

end Local

section FarCoords

variable {k : ℕ∞ω} {X : V 4}

lemma ext_dot {n : ℕ} {x y : V n} (h : ∀ z, x ⬝ᵥ z = y ⬝ᵥ z) : x = y := by
  funext i; simpa using h (Pi.single i 1)

lemma cd_A (hx : sp X ≠ 0) : ContDiffAt ℝ k A X :=
  (contDiffAt_dir hx).comp X contDiff_sp.contDiffAt

lemma dA (hx : sp X ≠ 0) : DifferentiableAt ℝ A X :=
  (cd_A hx).differentiableAt one_ne_zero

lemma cd_U (hx : sp (F p) ≠ 0) (h : ContDiffAt ℝ k F p) :
    ContDiffAt ℝ k (U F) p := (contDiffAt_y hx).neg.comp p h

lemma cd_T (hx : sp (F p) ≠ 0) (h : ContDiffAt ℝ k F p) :
    ContDiffAt ℝ k (T F) p := (contDiffAt_t hx).comp p h

lemma Base.grad_T (h : Base F p) :
    grad (T F) p = (jacmat F p)ᵀ *ᵥ dt (F p) :=
  ext_dot fun _ => by rw [grad_dot, transpose_mulVec_dot, jacmat_mulVec,
    T, fderiv_comp p (differentiableAt_t h.sp_ne) h.diff,
    ContinuousLinearMap.comp_apply, fderiv_t]

lemma Base.grad_U (h : Base F p) :
    grad (U F) p = (jacmat F p)ᵀ *ᵥ -dy (F p) :=
  ext_dot fun _ => by rw [grad_dot, transpose_mulVec_dot, jacmat_mulVec,
    U, fderiv_comp p (differentiableAt_y h.sp_ne).neg h.diff, fderiv_neg,
    ContinuousLinearMap.comp_apply, _root_.neg_apply, fderiv_y, neg_dotProduct]

lemma dA_zero (hx : sp X ≠ 0) (v : V 4) :
    fderiv ℝ A X v = 0 ↔ sp v = (-(dt X ⬝ᵥ v)) • sp X := by
  have he := (((differentiableAt_dir hx).hasFDerivAt).comp
    X (spCLM 3).hasFDerivAt).fderiv
  change fderiv ℝ A X = _ at he
  rw [he, ContinuousLinearMap.comp_apply, spCLM_apply, fderiv_dir hx,
    smul_eq_zero_iff_right (inv_ne_zero (rad_eq_zero.not.mpr hx)), sub_eq_zero,
    dir, smul_dotProduct, smul_eq_mul, smul_smul, dt_dot hx]
  ring_nf

lemma dA_single (hx : sp X ≠ 0) :
    fderiv ℝ A X (Pi.single 0 1) = 0 := by
  rw [dA_zero hx, sp_single_zero, dotProduct_single_one, dt_zero hx, neg_zero, zero_smul]

lemma dA_radial (hx : sp X ≠ 0) :
    fderiv ℝ A X (-X) = 0 := by
  rw [map_neg, neg_eq_zero, dA_zero hx, dt_dot hx, ← rad_sq, neg_div, neg_neg,
    div_self (pow_ne_zero _ (rad_eq_zero.not.mpr hx)), one_smul]

end FarCoords

/-- Conformal identification by the Jacobian. -/
structure Bridge (g : Met) (F : V 4 → V 4) (p : V 4)
    (r : ℝ) (m : Mat 4 4) : Prop extends Base F p where
  sliced : Sliced (g p)
  pos : 0 < r
  eq : g p = r • pull m (jacmat F p)

namespace Bridge

variable {r : ℝ} {m : Mat 4 4} (h : Bridge g F p r m)
include h

lemma lorentz : Lorentz m := by
  have hl := h.sliced.toLorentz
  rw [h.eq, lorentz_smul_iff h.pos, lorentz_pull_iff] at hl
  exact hl.1

lemma nullT :
    bil (g p)⁻¹ (grad (T F) p) (grad (T F) p) = 0 ↔
      bil m⁻¹ (dt (F p)) (dt (F p)) = 0 := by
  rw [h.grad_T, h.eq, mat_inv_real_smul, smul_bil, bil_inv_pull _ h.det,
    mul_eq_zero_iff_left (inv_ne_zero h.pos.ne')]

lemma nullU :
    bil (g p)⁻¹ (grad (U F) p) (grad (U F) p) = 0 ↔
      bil m⁻¹ (dy (F p)) (dy (F p)) = 0 := by
  rw [h.grad_U, h.eq, mat_inv_real_smul, smul_bil, bil_inv_pull _ h.det, bil_neg_neg,
    mul_eq_zero_iff_left (inv_ne_zero h.pos.ne')]

lemma pair :
    bil (g p)⁻¹ (grad (T F) p) (grad (U F) p) < 0 ↔
      0 < bil m⁻¹ (dt (F p)) (dy (F p)) := by
  rw [h.grad_T, h.grad_U, h.eq, mat_inv_real_smul, smul_bil, bil_inv_pull _ h.det,
    bil_neg_right, inv_mul_lt_iff₀ h.pos, mul_zero, neg_lt_zero]

lemma trans {f : V 4 → ℝ} {k : V 4}
    (he : grad f p = (jacmat F p)ᵀ *ᵥ k) :
    fderiv ℝ (A ∘ F) p (up g f p) = 0 ↔ fderiv ℝ A (F p) (m⁻¹ *ᵥ k) = 0 := by
  rw [fderiv_comp p (dA h.sp_ne) h.diff, ContinuousLinearMap.comp_apply,
    ← jacmat_mulVec F, up, he, h.eq, mat_inv_real_smul, smul_mulVec, mulVec_smul,
    raise_pull _ h.det, map_smul, smul_eq_zero_iff_right (inv_ne_zero h.pos.ne')]

lemma radial_iff (hd : DN m (F p)) :
    fderiv ℝ (A ∘ F) p (up g (U F) p) = 0 ↔ N m (F p) = -F p := by
  have hh : fderiv ℝ A (F p) (N m (F p)) = 0 ↔ N m (F p) = -F p := by
    refine ⟨fun ha => ?_, fun he => he.symm ▸ dA_radial h.sp_ne⟩
    rw [dA_zero h.sp_ne, hd.dt_N, neg_one_smul] at ha
    rw [← tx_sp (N _ _), hd.N_zero, ha, tx_neg, tx_sp]
  rw [h.trans h.grad_U, mulVec_neg, map_neg, neg_eq_zero, ← hh, N, map_smul,
    smul_eq_zero_iff_right (inv_ne_zero hd.pos.ne')]

/-- The tripod conditions give the double-null gauge; in particular
transport pins down the null direction along the `Y` coordinate. -/
lemma dn (ht : Tripod g F p) : DN m (F p) := by
  have hn := h.nullT.mp ht.optT.1
  have hp := h.pair.mp ht.pair
  refine ⟨h.lorentz, h.sp_ne, hn, h.nullU.mp ht.optU.1, hp, ?_⟩
  let v := m⁻¹ *ᵥ dt (F p)
  have ht0 : dt (F p) ⬝ᵥ v = 0 := hn
  have ha := (dA_zero h.sp_ne v).mp ((h.trans h.grad_T).mp ht.transT)
  rw [ht0, neg_zero, zero_smul] at ha
  have he : v = v 0 • Pi.single 0 1 := by
    rw [← tx_single_zero, ← tx_smul, smul_zero, mul_one]
    rw [← ha, tx_sp]
  have hv0 : v 0 ≠ 0 := fun hz => hp.ne' (by
    rw [h.lorentz.inv.bil_comm]
    change dy (F p) ⬝ᵥ v = _
    rw [he, hz, zero_smul, dotProduct_zero])
  have hv : bil m v v = 0 := (h.lorentz.bil_raise ..).trans hn
  rwa [he, bil_smul_smul, bil_single, mul_eq_zero_iff_left (pow_ne_zero _ hv0)] at hv

/-- For the converse in the static part, check orientation
against the vertical vector in host coordinates. -/
lemma tripod (hd : DN m (F p)) (hr : N m (F p) = -F p)
    (he : jacmat F p *ᵥ Pi.single 0 1 = -Pi.single 0 1) :
    Tripod g F p := by
  have hc : (Cone.ofSlice (g p)).causal (Pi.single 0 1) := by
    rw [h.sliced.causal_iff]
    constructor
    · rw [h.eq, smul_bil, bil_pull, he, bil_neg_neg, bil_single, hd.null_Y, mul_zero]
    · simp
  have hu := wav_of_causal h.sliced (h.nullU.mpr hd.null_y) hc (by
    rw [h.grad_U, transpose_mulVec_dot, he, neg_dotProduct, dotProduct_neg,
      dotProduct_single_one, neg_neg, dy_zero h.sp_ne]
    exact Real.exp_pos _)
  have hp := h.pair.mpr hd.pos
  have ht := wav_of_pair h.sliced hu (h.nullT.mpr hd.null_t) hp
  refine ⟨h.toBase, ⟨hu.null, hu.neg⟩, ⟨ht.null, ht.neg⟩, hp, ?_,
    fun _ => (h.radial_iff hd).mpr hr⟩
  apply (h.trans h.grad_T).mpr
  have ha := dA_single h.sp_ne
  rwa [hd.single_eq, map_smul, smul_eq_zero_iff_right hd.lapse_pos.ne'] at ha

lemma temporal (ht : Tripod g F p) (h0 : 0 < F p 0) :
    (Cone.ofSlice (g p)).temporal (grad (fun q => -F q 0) p) := by
  intro v hv hv0
  have hd := h.dn ht
  have hc : (cone m (F p)).causal (jacmat F p *ᵥ v) := by
    rw [hd.causal_iff]
    constructor
    · have hl := (h.sliced.causal_iff.mp hv).1
      rw [h.eq, smul_bil, bil_pull] at hl
      exact le_of_not_gt fun hp => hl.not_gt (mul_pos h.pos hp)
    · rw [sub_eq_add_neg, add_dotProduct, ← transpose_mulVec_dot,
        ← transpose_mulVec_dot _ (-dy _), ← h.grad_U, ← h.grad_T]
      exact add_nonneg ((optical_wav ht.optT).mono h.sliced v hv)
        ((optical_wav ht.optU).mono h.sliced v hv)
  have hp := hd.temporal_neg_Y h0 _ hc
    (mulVec_ne_zero (mulVec_injective_iff_det_ne.mpr h.det) hv0)
  rw [neg_dotProduct, single_one_dotProduct, jacmat_mulVec] at hp
  have he := ((hasFDerivAt_apply 0 _).comp p h.diff.hasFDerivAt).neg.fderiv
  change fderiv ℝ (fun q => -F q 0) p = _ at he
  rw [grad_dot, he]
  exact hp

end Bridge

section Assemble

/-- Build local far coordinates from optical functions and angle. -/
def assemble (u t : V 4 → ℝ) (θ : V 4 → V 3) (q : V 4) : V 4 :=
  tx (Real.exp (-t q) * -u q) (Real.exp (-t q) • θ q)

variable {u t : V 4 → ℝ} {θ : V 4 → V 3}

lemma assemble_cd {k : ℕ∞ω} (hu : ContDiffAt ℝ k u p)
    (ht : ContDiffAt ℝ k t p) (ha : ContDiffAt ℝ k θ p) :
    ContDiffAt ℝ k (assemble u t θ) p :=
  (ht.neg.exp.mul hu.neg).tx (ht.neg.exp.smul ha)

lemma assemble_coords (u t : V 4 → ℝ) (ha : rad (θ p) = 1) :
    sp (assemble u t θ p) ≠ 0 ∧ U (assemble u t θ) p = u p ∧
      T (assemble u t θ) p = t p ∧ A (assemble u t θ p) = θ p := by
  have hr : rad (sp (assemble u t θ p)) = Real.exp (-t p) := by
    rw [assemble, sp_tx, rad_smul, ha, mul_one, abs_of_pos (Real.exp_pos _)]
  have ht : Far.t (assemble u t θ p) = t p := by
    rw [Far.t, hr, Real.log_exp, neg_neg]
  refine ⟨rad_eq_zero.not.mp (hr.symm ▸ Real.exp_ne_zero _), ?_, ht, ?_⟩
  · change -(Real.exp _ * _) = _
    rw [ht, assemble, tx_zero, Real.exp_neg, mul_inv_cancel_left₀ (Real.exp_ne_zero _), neg_neg]
  · rw [A, Function.comp_apply, assemble, sp_tx, dir_smul (Real.exp_pos _), dir_eq ha]

lemma assemble_eq (hx : sp (F p) ≠ 0)
    (hu : u p = U F p) (ht : t p = T F p) (ha : θ p = A (F p)) :
    assemble u t θ p = F p := by
  change u p = -(Real.exp (Far.t (F p)) * F p 0) at hu
  change t p = Far.t _ at ht
  rw [assemble, hu, neg_neg, ht, ← mul_assoc, ← Real.exp_add,
    neg_add_cancel, Real.exp_zero, one_mul, ha, exp_neg_t hx]
  simp [A]

lemma assemble_tripod (ha : ∀ᶠ q in 𝓝 p, rad (θ q) = 1)
    (hd : DifferentiableAt ℝ (assemble u t θ) p) (hp : Pair g u t θ p)
    (hd' : (jacmat (assemble u t θ) p).det ≠ 0) :
    Tripod g (assemble u t θ) p where
  sp_ne := (assemble_coords u t ha.self_of_nhds).1
  diff := hd
  det := hd'
  toPair := hp.congr (ha.mono fun _ h => (assemble_coords _ _ h).2.1)
    (ha.mono fun _ h => (assemble_coords _ _ h).2.2.1)
    (ha.mono fun _ h => (assemble_coords _ _ h).2.2.2)

private lemma ker_coord {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hd : DifferentiableAt ℝ F p) {v} (hv : fderiv ℝ F p v = 0) {G f : V 4 → E}
    (h : DifferentiableAt ℝ G (F p)) (he : G ∘ F =ᶠ[𝓝 p] f) :
    fderiv ℝ f p v = 0 := by
  rw [← he.fderiv_eq, fderiv_comp p h hd, ContinuousLinearMap.comp_apply, hv, map_zero]

lemma assemble_det (ha : ∀ᶠ q in 𝓝 p, rad (θ q) = 1)
    (hd : DifferentiableAt ℝ (assemble u t θ) p)
    (h : ∀ v, fderiv ℝ u p v = 0 → fderiv ℝ t p v = 0 → fderiv ℝ θ p v = 0 → v = 0) :
    (jacmat (assemble u t θ) p).det ≠ 0 := by
  rw [← mulVec_injective_iff_det_ne, mulVec_injective_iff]
  intro v hv
  rw [jacmat_mulVec] at hv
  have hx := (assemble_coords u t ha.self_of_nhds).1
  refine h v (ker_coord hd hv (differentiableAt_y hx).neg
      (ha.mono fun _ e => (assemble_coords _ _ e).2.1))
    (ker_coord hd hv (differentiableAt_t hx) (ha.mono fun _ e => (assemble_coords _ _ e).2.2.1))
    (ker_coord hd hv (dA hx) (ha.mono fun _ e => (assemble_coords _ _ e).2.2.2))

end Assemble

/-! ## The static part of the host -/

open Quiet

/-- Host hypotheses with our regularity budget (`k` is needed at output). -/
structure Ready (v : Kite) (k : ℕ) : Prop extends v.Ok (k + 30) where
  hk : 6 ≤ k
  scri_null {p : V 4} : p ∈ v.K → ∀ᶠ q in 𝓝 p, v.c.Ω q = 0 →
    bil (v.c.g q)⁻¹ (grad v.c.Ω q) (grad v.c.Ω q) = 0

/-- Compact Scri face. -/
def S (v : Kite) : Set (V 4) := {p | p ∈ v.K ∧ v.c.Ω p = 0}

/-- Prescribed coordinates on the wedge. -/
abbrev static (v : Kite) := bend v.m v.R

/-- Upper end label prescribed in the band. -/
def endT (v : Kite) (p : V 4) := v.a / 2 - v.h p

namespace Ready

variable {v : Kite} {k : ℕ} {x : V 3} (h : Ready v k)
include h

lemma R : 0 < v.R := one_pos.trans h.large

lemma K (hp : p ∈ v.K) : 0 ≤ p 0 ∧ 0 ≤ v.c.Ω p ∧ 0 ≤ v.h p :=
  (h.future.local_iff hp).self_of_nhds.mp hp

lemma vac (hp : p ∈ v.K) : v.c.Vacuum (k + 30 : ℕ) p :=
  (h.future.vacuum hp).self_of_nhds

lemma compact : IsCompact (S v) :=
  h.future.compact.of_isClosed_subset
    (ContinuousOn.preimage_isClosed_of_isClosed
      (fun _ hp => (h.vac hp).cd_Ω.continuousAt.continuousWithinAt)
      h.future.compact.isClosed (isClosed_singleton (x := 0))) (fun _ hp => hp.1)

lemma outer (hr : v.R ≤ rad x) : Outer v.m x :=
  ⟨h.future.mass, h.future.radius.trans_le hr⟩

lemma bottom (hp : p 0 = 0) (hr : v.R ≤ rad (sp p)) :
    p ∈ v.K ↔ rad (sp p) ≤ 10 * v.R := by
  have hα := h.future.nonneg.trans (h.future.outer_α hr).le
  conv_lhs => rw [← tx_sp p, hp, h.future.bottom]
  exact and_iff_left hα

lemma off (hp : p 0 = 0) (hr : v.R ≤ rad (sp p)) (hk : p ∈ v.K) :
    v.a < v.h p := by
  rw [← tx_sp p, hp] at hk ⊢
  exact h.future.off_band hk (h.future.outer_α hr)

lemma scri_outer (hp : p ∈ S v) (h0 : p 0 = 0) : v.R ≤ rad (sp p) := by
  rw [← tx_sp p, h0] at hp
  exact le_of_not_gt fun hr =>
    zero_ne_one (hp.2.symm.trans (h.future.inner hp.1 hr.le).self_of_nhds.1)

section Edge
variable [EdgeAPI]

lemma seam_r (hp : p ∈ S v) (h0 : p 0 = 0) : rad (sp p) = 10 * v.R := by
  have hr := h.scri_outer hp h0
  rw [← tx_sp p, h0] at hp
  apply (EdgeAPI.zero_bottom h.future.radius (h.outer hr)).mp
  rw [← (h.future.outer hp.1 hr).self_of_nhds.1, hp.2]

lemma seam_T (hp : p ∈ S v) (h0 : p 0 = 0) : T (static v) p < -2 := by
  change -Real.log (rad (sp (static v p))) < _
  rw [static, sp_bend, h.seam_r hp h0, neg_lt_neg_iff,
    ← Real.exp_lt_exp, Real.exp_log (mul_pos (by norm_num) h.R),
    show (2:ℝ) = 1+1 from by norm_num, Real.exp_add]
  exact lt_trans (mul_self_lt_mul_self (Real.exp_pos _).le Real.exp_one_lt_d9)
    (by linarith only [h.large])

lemma shelf_sign (hp : p ∈ wedge v.m v.R) :
    ∀ᶠ q in 𝓝 p, Sign (static v q 0) (v.c.Ω q) := by
  filter_upwards [h.shelf.edge hp] with q he
  rw [he.2]
  have a := EdgeAPI.Ω_pos_iff v.m h.R q
  have b := EdgeAPI.Ω_zero_iff v.m h.R q
  refine Sign.symm ⟨a, ?_⟩
  rw [static, ← not_le, ← not_le, le_iff_eq_or_lt, le_iff_eq_or_lt, a, eq_comm, b, eq_comm]

lemma nonneg (hp : p ∈ v.W) : 0 ≤ v.c.Ω p := by
  rcases hp with (hp|hp)|hp
  · exact (h.K hp).2.1
  · rw [(h.chamber hp).self_of_nhds.2]
    exact zero_le_one
  · exact (h.shelf_sign hp).self_of_nhds.nonneg.mp (sub_nonneg.mpr hp.2.2.2)

end Edge

variable [Static.API]

lemma seam_wedge (hp : p ∈ S v) (h0 : p 0 = 0) : p ∈ wedge v.m v.R := by
  have hr := h.scri_outer hp h0
  have hb := (h.outer hr).outerFacts
  exact ⟨hr, h0.le, (sub_nonpos.mpr (hb.B_le_F _)).trans h0.ge,
    h0.le.trans ((hb.B_nonneg _).mpr ((h.bottom h0 hr).mp hp.1))⟩

lemma wedge_bottom (hp : p ∈ wedge v.m v.R) (h0 : p 0 = 0) : p ∈ v.K :=
  (h.bottom h0 hp.1).mpr (((h.outer hp.1).outerFacts.B_nonneg _).mp (h0.ge.trans hp.2.2.2))

lemma zone (hp : p ∈ wedge v.m v.R) : Zone v.m (static v p) := by
  have hr := h.outer hp.1
  rw [static, Zone, sp_bend]
  exact ⟨hr, (by norm_num : (-1:ℝ)/4 < 0).trans_le (sub_nonneg.mpr hp.2.2.2), by
    rw [bend_zero]
    linarith only [hp.2.2.1, hr.outerFacts.F_upper]⟩

lemma far_r (hp : p ∈ wedge v.m v.R) (hy : static v p 0 ≤ 1) :
    2 * v.R < rad (sp p) := by
  have hr := h.outer hp.1
  by_contra! he
  rw [static, bend_zero, B_eq_F hr.rad_pos he] at hy
  linarith only [hy, hp.2.1, hr.outerFacts.F_lower]

lemma low (hp : p ∈ wedge v.m v.R) (hy : static v p 0 ≤ 1) :
    T (static v) p < -(v.a / 2) := by
  change -Real.log (rad (sp (static v p))) < _
  rw [static, sp_bend, neg_lt_neg_iff]
  exact lt_trans (show v.a / 2 < Real.log 2 by linarith only [h.width.2, Real.log_two_gt_d9])
    (Real.log_lt_log (by norm_num) (by linarith only [h.far_r hp hy, h.large]))

lemma cd_static (hp : p ∈ wedge v.m v.R) {j : ℕ} : ContDiffAt ℝ j (static v) p :=
  (Static.API.bend_cd _ (h.outer hp.1)).of_le (WithTop.coe_le_coe.mpr le_top)

omit h [Static.API] in
private lemma static_vertical (hd : DifferentiableAt ℝ (static v) p) :
    jacmat (static v) p *ᵥ Pi.single 0 1 = -Pi.single 0 1 := by
  rw [jacmat_mulVec]
  rw [← tx_sp p] at hd
  have he := hasDerivAt_tx_left hd
  rw [tx_sp] at he
  apply he.unique
  simp only [static, bend, sp_tx, tx_zero]
  rw [← tx_single_zero, ← tx_neg, neg_zero]
  exact ((hasDerivAt_id' _).const_sub _).tx (hasDerivAt_const ..)

/-- Already on the shelf we have the exact tripod, and even
full angular transport along both families of generators. -/
lemma tripod_static [EdgeAPI] (hp : p ∈ wedge v.m v.R) :
    ∀ᶠ q in 𝓝 p, Tripod v.c.g (static v) q ∧
      fderiv ℝ (A ∘ static v) q (up v.c.g (U (static v)) q) = 0 := by
  have hc := h.cd_static hp (j := 0)
  have hv := (h.shelf.vacuum hp).self_of_nhds
  filter_upwards [h.shelf.edge hp, hv.sliced,
    hc.continuousAt.eventually (h.zone hp).eventually] with q he hs hz
  have hr : Outer v.m (sp q) := by
    simpa only [static, sp_bend] using hz.outer
  have hd : DifferentiableAt ℝ (static v) q :=
    (Static.API.bend_cd _ hr).differentiableAt (by simp)
  have hb : Bridge v.c.g (static v) q
      ((edgeWeight v.R (y (static v q)))^2) (Static.h v.m (static v q)) :=
    ⟨⟨hz.sp_ne, hd, Static.API.bend_det _ hr⟩, hs,
      pow_pos (EdgeAPI.edgeWeight_pos h.R _) _, he.1⟩
  have hf := hz.zoneFacts
  exact ⟨hb.tripod hf.dn hf.N (static_vertical hd), (hb.radial_iff hf.dn).mpr hf.N⟩

lemma edge_eq (hp : p ∈ wedge v.m v.R) (hy : static v p 0 ≤ 1 / 10) :
    ∀ᶠ q in 𝓝 p, v.c.Ω q = v.R * y (static v q) ∧
      v.c.g q = v.R ^ 2 • Coord.pullback (static v) (Static.h v.m) q := by
  have hx := (h.zone hp).sp_ne
  have h0 : v.R * y (static v p) < 1 / 4 := by
    rw [y, ← mul_assoc]
    have hb : v.R * Real.exp (t (static v p)) ≤ 1 := by
      rw [← le_div_iff₀ (Real.exp_pos _), one_div, ← Real.exp_neg,
        exp_neg_t hx, static, sp_bend]
      exact hp.1
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left hy (mul_nonneg h.R.le (Real.exp_pos _).le))
      ((mul_le_mul_of_nonneg_right hb (by norm_num)).trans_lt (by norm_num))
  have hc := (contDiffAt_y hx).comp p (h.cd_static hp (j := 0))
  filter_upwards [h.shelf.edge hp,
    (hc.continuousAt.const_mul v.R).eventually (gt_mem_nhds h0)] with q he hq
  change v.R * y (static v q) < _ at hq
  have hw : edgeWeight v.R (y (static v q)) = v.R := by
    simp only [edgeWeight, Real.smoothTransition.zero_of_nonpos
      (show 4 * (v.R * y (static v q)) - 1 ≤ 0 by linarith only [hq]),
      zero_mul, add_zero, div_one]
  rw [← hw]
  exact ⟨he.2, he.1⟩

lemma seam_zero [EdgeAPI] (hp : p ∈ S v) (h0 : p 0 = 0) :
    static v p 0 = 0 :=
  (h.shelf_sign (h.seam_wedge hp h0)).self_of_nhds.zero.mpr hp.2

omit [Static.API] in
private lemma pos_side (hp : p ∈ wedge v.m v.R)
    (hk : p 0 = 0 → p ∈ v.K) :
    ∀ᶠ q in 𝓝 p, 0 ≤ q 0 → 0 ≤ v.c.Ω q → q ∈ v.K := by
  rcases hp.2.1.lt_or_eq with h0|h0
  · filter_upwards [(continuous_apply _).continuousAt.eventually (gt_mem_nhds h0)]
      with q hq a
    exact False.elim (hq.not_ge a)
  have hk' := hk h0
  filter_upwards [h.future.local_iff hk', h.future.outside hk' (h.off h0 hp.1 hk')]
    with q he hh a b
  exact he.mpr ⟨a, b, h.width.1.le.trans hh.le⟩

/-- Wedge part of the strip: Scri is the only boundary. -/
lemma wedge_iff [EdgeAPI] (hp : p ∈ wedge v.m v.R) (hy : static v p 0 ≤ 1) :
    ∀ᶠ q in 𝓝 p, q ∈ v.W ↔ 0 ≤ static v q 0 := by
  have hr : v.R < rad (sp p) := by linarith only [h.far_r hp hy, h.R]
  have hb := (h.outer hr.le).outerFacts
  have hf : ContinuousAt (fun q : V 4 => Static.F v.m (sp q)) p :=
    hb.F_smooth.cd.continuousAt.comp continuous_sp.continuousAt
  have hc : ContinuousAt (fun q => static v q 0) p :=
    (continuous_apply _).continuousAt.comp (h.cd_static hp (j := 0)).continuousAt
  filter_upwards [h.shelf_sign hp, h.pos_side hp (h.wedge_bottom hp),
    (continuous_rad.comp continuous_sp).continuousAt.eventually (lt_mem_nhds hr),
    hc.eventually_lt hf (by linarith only [hy, hb.F_lower])]
      with q hs hk hrq hbq
  refine ⟨fun hw => hs.nonneg.mpr (h.nonneg hw), fun hq => ?_⟩
  rcases le_total 0 (q 0) with a|a
  · exact Or.inl (Or.inl (hk a (hs.nonneg.mp hq)))
  · rw [static, bend_zero] at hbq
    exact Or.inr ⟨hrq.le, a, by linarith only [hbq], sub_nonneg.mp hq⟩

lemma wedge_tail (X : V 4) (hx : 10 * v.R ≤ rad (sp X)) (hy : X 0 ∈ Icc 0 1) :
    static v X ∈ wedge v.m v.R := by
  have hr : v.R ≤ rad (sp X) := by linarith only [hx, h.R]
  have hb := (h.outer hr).outerFacts
  have h0 : B v.m v.R (sp X) ≤ 0 :=
    le_of_not_gt fun hh => hx.not_gt ((hb.B_pos _).mp hh)
  rw [wedge, mem_ofPred, static, sp_bend, bend_zero]
  exact ⟨hr, sub_nonpos.mpr (h0.trans hy.1),
    sub_le_sub_left (hy.2.trans ((by norm_num : (1:ℝ) ≤ 19/10).trans hb.F_lower.le)) _,
    sub_le_self _ hy.1⟩

end Ready

/-! ## Incoming optical function on the Scri face

Continue `-y` from the slice. It stays proportional to `-Ω`; reach
all of Scri by continuation along its generators. At the same time we
track the spatial foot; this will supply global angular labels.
-/

open Eikonal

section Helpers

variable {u t : V 4 → ℝ}

lemma grad_neg (u : V 4 → ℝ) (p) : grad (-u) p = -grad u p := by
  funext i; exact pd_neg

lemma cd_up {n : ℕ∞ω} (hg : ContDiffAt ℝ n g p) (hs : Sliced (g p))
    (hu : ContDiffAt ℝ (n + 1) u p) :
    ContDiffAt ℝ n (up g u) p :=
  (hg.matrix_inv hs.det_ne).matrix_mulVec (hu.grad le_rfl)

lemma direction_up (g : Met) (u) (p) :
    direction g u p = (up g u p 0)⁻¹ • up g u p := rfl

lemma up_neg (ho : Optical g u p) : up g u p 0 < 0 := ho.2

lemma direction_zero (ho : Optical g u p) : direction g u p 0 = 1 :=
  inv_mul_cancel₀ (up_neg ho).ne

lemma positive_direction (ho : Optical g u p) :
    0 < fderiv ℝ t p (direction g u p) ↔
      bil (g p)⁻¹ (grad t p) (grad u p) < 0 := by
  rw [direction_up, map_smul, smul_eq_mul, ← grad_dot,
    ← div_eq_inv_mul, lt_div_iff_of_neg (up_neg ho), zero_mul]
  rfl

lemma direction_congr (h : u =ᶠ[𝓝 p] t) : direction g u p = direction g t p := by
  rw [direction_up, direction_up, up_congr g h]

lemma direction_mul {μ : V 4 → ℝ} (hu : DifferentiableAt ℝ u p)
    (hm : DifferentiableAt ℝ μ p) (h0 : u p = 0) (hn : μ p ≠ 0) :
    direction g (μ * u) p = direction g u p := by
  have he : grad (μ * u) p = μ p • grad u p := by
    funext i
    change pd i _ p = μ p * pd i u p
    rw [pd_mul hm hu, h0, mul_zero, zero_add]
  simp only [direction, he, mulVec_smul, Pi.smul_apply, smul_eq_mul]
  rw [smul_smul, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel₀ hn, mul_one]

lemma optical_outflow {c : Cartan.Cap} (hs : Sliced (c.g p))
    (ho : Outflow c u p) (he : grad t p = -grad u p) :
    Optical c.g t p := by
  rw [Optical, he, bil_neg_neg, mulVec_neg, Pi.neg_apply, neg_lt_zero,
    ← hs.toLorentz.bil_raise]
  exact ⟨ho.2, ho.1⟩

end Helpers

lemma cast_order {a b : ℕ} (h : a ≤ b) : (a : ℕ∞ω) ≤ b := by exact_mod_cast h

lemma cast_ne (k : ℕ) : (k : ℕ∞ω) ≠ ∞ := by simp

lemma plus_ne {k : ℕ} (j : ℕ) (hj : j ≠ 0) : ((k+j : ℕ) : ℕ∞ω) ≠ 0 := by
  exact_mod_cast (by omega : k+j ≠ 0)

variable {v : Kite} {k : ℕ}

def Ldir (v : Kite) := direction v.c.g (-v.c.Ω)

lemma grad_endT (v : Kite) (p) : grad (endT v) p = -grad v.h p := by
  funext i
  unfold endT; simp [grad, pd, fderiv_const_sub]

namespace Ready
variable (h : Ready v k)
include h

lemma slice (hp : p ∈ v.K) : Sliced (v.c.g p) := (h.vac hp).sliced.self_of_nhds

lemma optical (hp : p ∈ S v) : Optical v.c.g (-v.c.Ω) p :=
  optical_outflow (h.slice hp.1) (h.future.scri hp.1 hp.2) (grad_neg ..)

lemma dir_zero (hp : p ∈ S v) : Ldir v p 0 = 1 := direction_zero (h.optical hp)

lemma continuous_up (hp : p ∈ v.K) : ContinuousAt (up v.c.g (-v.c.Ω)) p :=
  (cd_up ((h.vac hp).cd_g.of_le (cast_order (Nat.zero_le _))) (h.slice hp)
    ((h.vac hp).cd_Ω.neg.of_le (by
      exact_mod_cast (by omega : 0+1 ≤ k+30)))).continuousAt

lemma continuous_dir (hp : p ∈ S v) : ContinuousAt (Ldir v) p :=
  (((continuous_apply _).continuousAt.comp (h.continuous_up hp.1)).inv₀
    (up_neg (h.optical hp)).ne).smul (h.continuous_up hp.1)

lemma optical_near (hp : p ∈ S v) :
    ∀ᶠ q in 𝓝 p, (-v.c.Ω) q = 0 → Optical v.c.g (-v.c.Ω) q := by
  have hn := ((continuous_apply _).continuousAt.comp (h.continuous_up hp.1)).eventually
    (gt_mem_nhds (up_neg (h.optical hp)))
  filter_upwards [h.scri_null hp.1, hn] with q hq hnq h0
  exact ⟨by rw [grad_neg, bil_neg_neg]; exact hq (neg_eq_zero.mp h0), hnq⟩

lemma band (hp : p ∈ v.K) (hb : v.h p ≤ v.a) :
    ∀ᶠ q in 𝓝 p, ContDiffAt ℝ (k + 30 : ℕ) (endT v) q ∧ Optical v.c.g (endT v) q := by
  filter_upwards [h.future.optical hp hb, (h.vac hp).sliced] with q hq hs
  exact ⟨contDiffAt_const.sub hq.1, optical_outflow hs hq.2 (grad_endT ..)⟩

lemma band_pos (hp : p ∈ S v) (hb : v.h p ≤ v.a) :
    0 < fderiv ℝ (endT v) p (Ldir v p) := by
  rw [Ldir, positive_direction (h.optical hp), grad_neg, grad_endT, bil_neg_neg,
    ← (h.slice hp.1).toLorentz.bil_raise, (h.slice hp.1).toLorentz.bil_comm]
  exact (h.future.transverse hp.1 hb hp.2).2

omit h in
private lemma smaller {f : ℝ → ℝ} {x d : ℝ} (h : HasDerivAt f d x) (hd : 0 < d) :
    ∀ᶠ t in 𝓝 x, t ≤ x → f t ≤ f x := by
  filter_upwards [eventually_nhdsWithin_iff.mp
    ((hasDerivAt_iff_tendsto_slope.mp h).eventually (lt_mem_nhds hd))]
    with t ht htx
  rcases htx.lt_or_eq with hl|rfl
  · have hs := ht hl.ne
    rw [slope_def_field, lt_div_iff_of_neg (sub_neg.mpr hl), zero_mul] at hs
    exact (sub_neg.mp hs).le
  · exact le_rfl

lemma stay (hp : p ∈ S v) (c : ℝ → V 4) (hc : c (p 0) = p)
    (hd : HasDerivAt c (Ldir v p) (p 0)) :
    ∀ᶠ t in 𝓝 (p 0), t ∈ uIcc 0 (p 0) → c t 0 = t → (-v.c.Ω) (c t) = 0 → c t ∈ S v := by
  have hcc := hd.continuousAt.tendsto
  rw [hc] at hcc
  have hh : ∀ᶠ t in 𝓝 (p 0), t ≤ p 0 → 0 ≤ v.h (c t) := by
    rcases le_or_gt (v.h p) v.a with hb|hb
    · have ht : HasDerivAt (endT v ∘ c) (fderiv ℝ (endT v) p (Ldir v p)) (p 0) :=
        HasFDerivAt.comp_hasDerivAt _ (by
          rw [hc]
          exact ((h.band hp.1 hb).self_of_nhds.1.differentiableAt
            (plus_ne 30 (by decide))).hasFDerivAt) hd
      filter_upwards [smaller ht (h.band_pos hp hb)] with t hlt ht0
      have hl := hlt ht0
      rw [Function.comp_apply, Function.comp_apply, hc, endT, endT] at hl
      exact (h.K hp.1).2.2.trans (by linarith only [hl])
    · exact (hcc.eventually (h.future.outside hp.1 hb)).mono fun _ hx _ =>
        h.width.1.le.trans hx.le
  rw [uIcc_of_le (h.K hp.1).1]
  filter_upwards [hh, hcc.eventually (h.future.local_iff hp.1)]
    with t ht he ht0 ht' hz
  have hz' := neg_eq_zero.mp (show -v.c.Ω (c t) = 0 from hz)
  exact ⟨he.mpr ⟨ht'.symm ▸ ht0.1, hz'.ge, ht ht0.2⟩, hz'⟩

variable [Static.API] [EdgeAPI]

lemma seam_sol (hp : p ∈ S v) (h0 : p 0 = 0) :
    Solution v.c.g (U (static v)) p where
  regular := ⟨(h.vac hp.1).cd_g.of_le (by exact_mod_cast (by omega : 2 ≤ k+30)),
    (h.vac hp.1).sliced⟩
  cd := cd_U (h.zone (h.seam_wedge hp h0)).sp_ne (h.cd_static (j := 2) (h.seam_wedge hp h0))
  optical_near := (h.tripod_static (h.seam_wedge hp h0)).mono fun _ e => e.1.optU

lemma seam_U (hp : p ∈ S v) (h0 : p 0 = 0) :
    ∀ᶠ q in 𝓝 p, U (static v) q = v.R⁻¹ * (-v.c.Ω) q := by
  filter_upwards [h.edge_eq (h.seam_wedge hp h0) (by rw [h.seam_zero hp h0]; norm_num)]
    with q hq
  rw [Pi.neg_apply, hq.1, mul_neg, inv_mul_cancel_left₀ h.R.ne']
  rfl

def initial (v : Kite) := U (static v) ∘ tx 0

omit [EdgeAPI] in
lemma initial_cd {z} (hp : tx 0 z ∈ S v) {j : ℕ} : ContDiffAt ℝ j (initial v) z :=
  (cd_U (h.zone (h.seam_wedge hp rfl)).sp_ne
    (h.cd_static (h.seam_wedge hp rfl))).comp z
      (contDiffAt_const.tx contDiffAt_id)

lemma initial_grad {z} (hp : tx 0 z ∈ S v) : grad (initial v) z ≠ 0 := by
  have hs := h.seam_sol hp rfl
  have he : grad (initial v) z = sp (grad (U (static v)) (tx 0 z)) :=
    funext (pd_tx_right (hs.cd.differentiableAt (by decide)))
  rw [he]
  exact (optical_wav hs.optical_near.self_of_nhds).sp_ne (h.slice hp.1)

omit [EdgeAPI] in
lemma initial_r {z} (hp : tx 0 z ∈ S v) :
    ∀ᶠ x in 𝓝 z, initial v x = 0 → rad x = 10 * v.R := by
  have hw := h.seam_wedge hp rfl
  have hr := h.outer hw.1
  rw [sp_tx] at hr
  filter_upwards [hr.eventually] with x hx h0
  change -y (bend v.m v.R (tx 0 x)) = 0 at h0
  rw [neg_eq_zero, y_eq_zero, bend_zero, sp_tx, tx_zero, sub_zero] at h0
  have hb := hx.outerFacts
  exact le_antisymm ((hb.B_nonneg _).mp h0.ge)
    (le_of_not_gt fun hl => ((hb.B_pos _).mpr hl).ne' h0)

end Ready

open Ready (initial)

/-- Extension of static incoming label. -/
structure Incoming (v : Kite) (k : ℕ) (u μ : V 4 → ℝ) : Prop extends Ready v k where
  sol {p : V 4} : p ∈ S v → Solution v.c.g u p
  cd {p : V 4} : p ∈ S v → ContDiffAt ℝ (k + 29 : ℕ) u p
  cd_μ {p : V 4} : p ∈ S v → ContDiffAt ℝ (k + 28 : ℕ) μ p
  pos {p : V 4} : p ∈ S v → 0 < μ p
  prop {p : V 4} : p ∈ S v → u =ᶠ[𝓝 p] μ * (-v.c.Ω)
  trace {z} : tx 0 z ∈ S v → u ∘ tx 0 =ᶠ[𝓝 z] initial v

lemma Ready.incoming [Static.API] [EdgeAPI] [Eikonal.API] (h : Ready v k) :
    ∃ u μ, Incoming v k u μ := by
  obtain ⟨u, μ, hu, htr⟩ := Eikonal.API.surface (k := (k + 28 : ℕ))
    (F := -v.c.Ω) (A := initial v)
    (by exact_mod_cast (by omega : 1 ≤ k + 28))
    (WithTop.coe_le_coe.mpr le_top) h.compact
    (fun _ hp => neg_eq_zero.mpr hp.2)
    (fun _ hp => (h.vac hp.1).cd_g) (fun _ hp => (h.vac hp.1).sliced)
    (fun _ hp => (h.vac hp.1).cd_Ω.neg)
    (fun _ => h.optical_near) (fun _ hp _ => h.stay hp)
    (fun _ hp => ⟨h.initial_cd hp, h.initial_grad hp,
      ((continuous_const.tx continuous_id).continuousAt.eventually (h.seam_U hp rfl)).mono
        fun _ he => ⟨_, inv_pos.mpr h.R, he⟩⟩)
  exact ⟨u, μ, h, fun hp => (hu _ hp).1, fun hp => (hu _ hp).2.1,
    fun hp => (hu _ hp).2.2.1, fun hp => (hu _ hp).2.2.2.1,
    fun hp => (hu _ hp).2.2.2.2, fun hp => htr _ hp⟩

namespace Incoming

variable {u μ : V 4 → ℝ} (h : Incoming v k u μ)
include h

lemma opt (hp : p ∈ S v) : Optical v.c.g u p :=
  (h.sol hp).optical_near.self_of_nhds

lemma positive (hp : p ∈ S v) : ∀ᶠ q in 𝓝 p, 0 < μ q :=
  (h.cd_μ hp).continuousAt.eventually (lt_mem_nhds (h.pos hp))

lemma zero (hp : p ∈ S v) : u p = 0 := by
  rw [(h.prop hp).eq_of_nhds, Pi.mul_apply, Pi.neg_apply, hp.2, neg_zero, mul_zero]

lemma dir (hp : p ∈ S v) : direction v.c.g u p = Ldir v p :=
  (direction_congr (h.prop hp)).trans
    (direction_mul ((h.vac hp.1).cd_Ω.neg.differentiableAt (plus_ne 30 (by decide)))
      ((h.cd_μ hp).differentiableAt (plus_ne 28 (by decide))) (neg_eq_zero.mpr hp.2)
      (h.pos hp).ne')

lemma pair_pos (hp : p ∈ S v) {t} :
    bil (v.c.g p)⁻¹ (grad t p) (grad u p) < 0 ↔ 0 < fderiv ℝ t p (Ldir v p) := by
  rw [← positive_direction (h.opt hp), h.dir hp]

variable [Eikonal.API]

lemma seam_u [Static.API] [EdgeAPI] (hp : p ∈ S v) (h0 : p 0 = 0) :
    u =ᶠ[𝓝 p] U (static v) := by
  rw [← tx_sp p, h0] at hp ⊢
  exact Eikonal.API.unique (h.sol hp) (h.seam_sol hp rfl) (h.trace hp)

lemma seam_μ [Static.API] [EdgeAPI] (hp : p ∈ S v) (h0 : p 0 = 0) :
    ∀ᶠ q in 𝓝 p, μ q = v.R⁻¹ := by
  have he : ∀ᶠ q in 𝓝 p, μ q * -v.c.Ω q = v.R⁻¹ * -v.c.Ω q :=
    (h.prop hp).symm.trans ((h.seam_u hp h0).trans (h.seam_U hp h0))
  filter_upwards [(h.vac hp.1).dense, (h.cd_μ hp).eventually (cast_ne _),
    he.eventually_nhds] with q hq hc heq
  apply tendsto_nhds_unique_of_frequently_eq hc.continuousAt tendsto_const_nhds
  exact ((mem_closure_iff_frequently.mp hq).and_eventually heq).mono
    fun _ e => mul_right_cancel₀ (neg_ne_zero.mpr e.1) e.2

lemma reach (hp : p ∈ S v) :
    ∃ γ, Reach v.c.g u 0 p γ ∧ ∀ t ∈ uIcc 0 (p 0), γ t ∈ S v := by
  refine (Eikonal.API.reach (a := 0) h.compact hp (fun _ => h.sol) ?_).imp
    (fun _ e => ⟨e.1, fun t ht => (e.2 t ht).1⟩)
  intro q hq _ _ _ c hc hd
  rw [h.dir hq] at hd
  have hcc := hd.continuousAt.tendsto
  rw [hc] at hcc
  filter_upwards [h.stay hq c hc hd, hcc.eventually (h.prop hq),
    hcc.eventually (h.positive hq)] with t ht he hpos h1 h2 h3
  apply ht h1 h2
  rwa [h.zero hq, he, Pi.mul_apply, mul_eq_zero_iff_left hpos.ne'] at h3

end Incoming

/-- The spatial back projection supplies angles, first defined (as
angles) only on the extended Scri `u=0`. We use a linear rescaling of
the spatial foot also off Scri, so its kernel is just the null direction. -/
def B₀ (v : Kite) (u : V 4 → ℝ) := back v.c.g u 0

def angle (v : Kite) (u : V 4 → ℝ) (q : V 4) : V 3 :=
  (10 * v.R)⁻¹ • B₀ v u q

namespace Incoming

variable [Eikonal.API] {u μ : V 4 → ℝ} (h : Incoming v k u μ)
include h

lemma foot_info [Static.API] (hp : p ∈ S v) :
    tx 0 (B₀ v u p) ∈ S v ∧
    Foot v.c.g 0 (initial v) (B₀ v u) p ∧
    (initial v ∘ B₀ v u =ᶠ[𝓝 p] u) ∧
    ContDiffAt ℝ (k + 29 : ℕ) (B₀ v u) p := by
  obtain ⟨γ, hr, hs⟩ := h.reach hp
  have hz : tx 0 (sp (γ 0)) ∈ S v := by
    have e := tx_sp (γ 0)
    rw [hr.time _ left_mem_uIcc] at e
    exact e.symm ▸ hs _ left_mem_uIcc
  obtain ⟨he, hf, hu, ht⟩ := Eikonal.API.back_info hr (h.trace hz)
  rw [← he] at hz ht
  exact ⟨hz, hf, hu, Eikonal.API.cd
    (by exact_mod_cast (by omega : 1 ≤ k + 29))
    (WithTop.coe_le_coe.mpr le_top) hf (h.initial_cd (j := k + 30) hz)
    (fun t hw => (ht t hw).symm ▸ (h.vac (hs t hw).1).cd_g)⟩

lemma B_near (hp : p ∈ S v) :
    ∀ᶠ q in 𝓝 p, fderiv ℝ (B₀ v u) q (direction v.c.g u q) = 0 ∧
      (q 0 = 0 → B₀ v u q = sp q) := by
  obtain ⟨γ, hr, _⟩ := h.reach hp
  filter_upwards [Eikonal.API.reach_eventually hr (fun _ _ => univ_mem) univ_mem]
    with q hq
  obtain ⟨_, hr', _⟩ := hq
  obtain ⟨_, hf, he, _⟩ := Eikonal.API.back_info hr' .rfl
  exact ⟨by rw [← direction_congr he]; exact hf.transport, hf.trace⟩

variable [Static.API]

lemma cd_B (hp : p ∈ S v) :
    ContDiffAt ℝ (k + 29 : ℕ) (B₀ v u) p := (h.foot_info hp).2.2.2

lemma cd_angle (hp : p ∈ S v) :
    ContDiffAt ℝ (k + 29 : ℕ) (angle v u) p := (h.cd_B hp).const_smul (10 * v.R)⁻¹

lemma B_rad (hp : p ∈ S v) :
    ∀ᶠ q in 𝓝 p, u q = 0 → rad (B₀ v u q) = 10 * v.R := by
  obtain ⟨hz, _, he, hc⟩ := h.foot_info hp
  filter_upwards [he, hc.continuousAt.eventually (h.initial_r hz)] with q heq hq h0
  exact hq (heq.trans h0)

omit [Static.API] [Eikonal.API] in
lemma angle_ker_iff (w : V 4) :
    fderiv ℝ (angle v u) p w = 0 ↔ fderiv ℝ (B₀ v u) p w = 0 := by
  change fderiv ℝ ((10 * v.R)⁻¹ • B₀ v u) p w = 0 ↔ _
  rw [fderiv_const_smul_field]
  exact smul_eq_zero_iff_right (inv_ne_zero (mul_ne_zero (by norm_num) h.R.ne'))

lemma angle_rad (hp : p ∈ S v) :
    ∀ᶠ q in 𝓝 p, u q = 0 → rad (angle v u q) = 1 := by
  filter_upwards [h.B_rad hp] with q hq h0
  have hr : 0 < 10 * v.R := mul_pos (by norm_num) h.R
  rw [angle, rad_smul, abs_of_pos (inv_pos.mpr hr), hq h0, inv_mul_cancel₀ hr.ne']

omit [Static.API] in
lemma angle_transport (hp : p ∈ S v) :
    ∀ᶠ q in 𝓝 p, fderiv ℝ (angle v u) q (up v.c.g u q) = 0 := by
  filter_upwards [h.B_near hp, (h.sol hp).optical_near] with q hq ho
  rw [h.angle_ker_iff]
  have he := hq.1
  rwa [direction_up, map_smul,
    smul_eq_zero_iff_right (inv_ne_zero (up_neg ho).ne)] at he

private lemma B_ker (hp : p ∈ S v) {w : V 4}
    (h0 : w 0 = 0) (hw : fderiv ℝ (B₀ v u) p w = 0) : w = 0 := by
  have hf := (h.foot_info hp).2.1
  let f := position v.c.g 0 (initial v) (p 0)
  let z := B₀ v u p
  obtain ⟨x, hx⟩ : ∃ x, fderiv ℝ f z x = sp w := hf.inv.surjective _
  have e : tx 0 (sp w) = w := by rw [← h0, tx_sp]
  by_cases hd : DifferentiableAt ℝ f z
  · let c (t : ℝ) := z + t • x
    have hc : HasDerivAt c x 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const x).const_add z
    have hcz : c 0 = z := by simp [c]
    let d (t : ℝ) := tx (p 0) (f (c t))
    have hd' : HasDerivAt d w 0 := by
      have hfd : HasDerivAt (f ∘ c) (sp w) 0 := by
        rw [← hx]
        exact HasFDerivAt.comp_hasDerivAt _ (by rw [hcz]; exact hd.hasFDerivAt) hc
      have he : HasDerivAt d (tx 0 (sp w)) 0 := (hasDerivAt_const ..).tx hfd
      rwa [e] at he
    have hdz : d 0 = p := by unfold d; rw [hcz, show f z = sp p from hf.eq, tx_sp]
    have ht := hc.continuousAt.tendsto
    rw [hcz] at ht
    have he : B₀ v u ∘ d =ᶠ[𝓝 0] c :=
      (tendsto_const_nhds.prodMk_nhds ht).eventually hf.left
    have hbd : HasDerivAt (B₀ v u ∘ d) (fderiv ℝ (B₀ v u) p w) 0 :=
      HasFDerivAt.comp_hasDerivAt _ (by
        rw [hdz]
        exact (hf.cd.differentiableAt one_ne_zero).hasFDerivAt) hd'
    rw [hw] at hbd
    have hzx := (hc.congr_of_eventuallyEq he).unique hbd
    rw [← e, ← hx, hzx, map_zero]
    simp
  · rw [← e, ← hx, fderiv_zero_of_not_differentiableAt hd]
    simp

lemma angle_ker (hp : p ∈ S v) {w : V 4}
    (hw : fderiv ℝ (angle v u) p w = 0) : w = w 0 • Ldir v p := by
  apply sub_eq_zero.mp (h.B_ker hp _ _)
  · rw [Pi.sub_apply, Pi.smul_apply, h.dir_zero hp, smul_eq_mul, mul_one, sub_self]
  · rw [map_sub, map_smul, (h.angle_ker_iff _).mp hw, ← h.dir hp,
      (h.B_near hp).self_of_nhds.1, smul_zero, sub_self]

variable [EdgeAPI]

private lemma dir_B_seam {z} (hp : tx 0 z ∈ S v) :
    SmoothBranching.dir ∘ (B₀ v u) =ᶠ[𝓝 (tx 0 z)] A ∘ static v := by
  have hw := h.seam_wedge hp rfl
  apply Eikonal.API.unique_transport (h.sol hp)
  · have hn : B₀ v u (tx 0 z) ≠ 0 := by
      rw [ne_eq, ← rad_eq_zero.not, (h.B_rad hp).self_of_nhds (h.zero hp)]
      exact mul_ne_zero (by norm_num) h.R.ne'
    have hc := h.cd_B hp
    filter_upwards [h.B_near hp, hc.eventually (cast_ne _),
      hc.continuousAt.eventually_ne hn] with q hq hc' hn'
    have hd := hc'.differentiableAt (plus_ne 29 (by decide))
    refine ⟨(differentiableAt_dir hn').comp q hd, ?_⟩
    rw [fderiv_comp q (differentiableAt_dir hn') hd, ContinuousLinearMap.comp_apply,
      hq.1, map_zero]
  · filter_upwards [h.tripod_static hw, (h.seam_u hp rfl).eventuallyEq_nhds]
      with q hq he
    refine ⟨(dA hq.1.sp_ne).comp q hq.1.diff, ?_⟩
    rw [direction_congr he, direction_up, map_smul, hq.2, smul_zero]
  · filter_upwards [(continuous_const.tx continuous_id).continuousAt.eventually (h.B_near hp)]
      with x hx
    change SmoothBranching.dir (B₀ v u (tx 0 x)) = SmoothBranching.dir (sp (bend v.m v.R (tx 0 x)))
    rw [id_eq] at hx
    rw [hx.2 rfl, sp_bend]

lemma angle_seam (hp : p ∈ S v) (h0 : p 0 = 0) :
    ∀ᶠ q in 𝓝 p, u q = 0 → angle v u q = A (static v q) := by
  have he : SmoothBranching.dir ∘ B₀ v u =ᶠ[𝓝 p] A ∘ static v := by
    rw [← tx_sp p, h0] at hp ⊢
    exact h.dir_B_seam hp
  filter_upwards [h.B_rad hp, he] with q hr heq hq
  rw [angle, ← hr hq]
  exact heq

end Incoming

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Optics
