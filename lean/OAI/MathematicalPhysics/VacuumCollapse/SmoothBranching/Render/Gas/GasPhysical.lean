module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.Brightness
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced

/-!
# Gas tensor and chart conventions

As in V.C1.1, physical brightness `B` at a point of spacetime has degree −4 in
spatial momentum. Our convention (`Render.Brightness`) uses past-raising null
covectors. `tensor G B` is the physical covariant stress tensor for metric `G`
(normalized so the Einstein equation is Ricci = tensor). We integrate momentum
over a weighted annulus, taking out the universal weighted length in the logarithmic
radial variable. `density` is the corresponding contravariant tensor density.

`Transfer G A σ H r` indicates the situation of a chart with Jacobian `A`
pulling `G` back to `r • H`; thus `r > 0` is a **metric** conformal factor. We
assume both metrics sliced. `σ = 1` or `-1` according as time orientation is
preserved or reversed. `cross` is then the spatial momentum map from chart
to ambient coordinates.

Finally `promote k` and `demote k` mediate passing between fields on unit momentum
(encoded as `Profile k`) and physical homogeneous fields of degree `-2*k`, in the
particular case of Cartesian coordinates on the cylinder. `promote 2` corresponds
to `phys` (brightness), `promote 1` is for its signed root.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas

set_option autoImplicit false
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Matrix
open scoped Topology ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

open Bichar MeasureTheory

def Homo (k : ℤ) (B : V 3 → ℝ) : Prop :=
  ∀ ⦃c : ℝ⦄ ⦃p : V 3⦄, 0 < c → p ≠ 0 → B (c • p) = c ^ k * B p

def tensorKernel (G : Mat 4 4) (p : V 3) : Mat 4 4 :=
  (chi (rad p)^2 / (mass * √(-G.det) * (-aff G p))) •
    vecMulVec (wav G p) (wav G p)

def tensor (G : Mat 4 4) (B : V 3 → ℝ) : Mat 4 4 :=
  ∫ p, B p • tensorKernel G p

def densityKernel (G : Mat 4 4) (p : V 3) : Mat 4 4 :=
  (chi (rad p)^2 / mass) • bare G p

def density (G : Mat 4 4) (B : V 3 → ℝ) : Mat 4 4 :=
  ∫ p, B p • densityKernel G p

structure Transfer (G A : Mat 4 4) (σ : ℝ) (H : Mat 4 4) (r : ℝ) : Prop where
  ambient : Sliced G
  chart : Sliced H
  pos : 0 < r
  eqn : pull G A = r • H
  sign : σ * σ = 1
  causal_iff : ∀ v, (Cone.ofSlice G).causal (σ • (A *ᵥ v)) ↔ (Cone.ofSlice H).causal v

def cross (H A : Mat 4 4) (σ : ℝ) (p : V 3) : V 3 :=
  sp (σ • (A⁻¹ᵀ *ᵥ wav H p))

def promote (k : ℕ) (U : V 4 → V 3 → ℝ) (x : V 4) (p : V 3) : ℝ :=
  U x (dir p) / (rad x ^ k * rad p ^ (2*k))

def demote (k : ℕ) (B : V 4 → V 3 → ℝ) (x : V 4) (p : V 3) : ℝ :=
  chi (rad p) ^ k * (rad x ^ k * B x (dir p))

/-! ## Basic tensor identities -/

theorem tensorKernel_support {G : Mat 4 4} {p : V 3} (h : tensorKernel G p ≠ 0) :
    rad p ∈ Ioo (3/4) (5/4) :=
  chi_support fun he => h (by rw [tensorKernel, he, sq, mul_zero, zero_div, zero_smul])

theorem densityKernel_support {G : Mat 4 4} {p : V 3} (h : densityKernel G p ≠ 0) :
    rad p ∈ Ioo (3/4) (5/4) :=
  chi_support fun he => h (by rw [densityKernel, he, sq, mul_zero, zero_div, zero_smul])

@[simp] theorem tensorKernel_zero (G : Mat 4 4) : tensorKernel G 0 = 0 := by simp [tensorKernel]

@[simp] theorem densityKernel_zero (G : Mat 4 4) : densityKernel G 0 = 0 := by
  simp [densityKernel]

theorem tensor_congr (G : Mat 4 4) {B C : V 3 → ℝ} (h : ∀ p, p ≠ 0 → B p = C p) :
    tensor G B = tensor G C := by
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  beta_reduce
  by_cases hp : p = 0
  · rw [hp, tensorKernel_zero, smul_zero, smul_zero]
  · rw [h p hp]

theorem density_congr (G : Mat 4 4) {B C : V 3 → ℝ} (h : ∀ p, p ≠ 0 → B p = C p) :
    density G B = density G C := by
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  beta_reduce
  by_cases hp : p = 0
  · rw [hp, densityKernel_zero, smul_zero, smul_zero]
  · rw [h p hp]

theorem density_phys {U : V 4 → V 3 → ℝ} {x : V 4} (h : Profile 2 (U x))
    (G : Mat 4 4) :
    density G (phys U x) = (rad x ^ 2)⁻¹ • stress G (U x) := by
  rw [density, stress, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  beta_reduce
  rw [densityKernel, phys, kernel, smul_smul, smul_smul, smul_smul]
  congr 1
  calc
    _ = (rad x ^ 2)⁻¹ * (U x p * (mass * rad p ^ 4)⁻¹) := by
      rw [h p]; ring
    _ = _ := by
      rw [div_eq_mul_inv, _root_.mul_assoc _ (U x p), ← _root_.mul_assoc (U x p),
        _root_.mul_comm (U x p) (mask _), h.mask_mul (by decide)]

/-! ## Chart transfer -/

namespace Transfer

variable {G A H : Mat 4 4} {σ r : ℝ} (h : Transfer G A σ H r)
include h

theorem det : A.det ≠ 0 :=
  (lorentz_pull_iff.mp (by rw [h.eqn, lorentz_smul_iff h.pos]; exact h.chart.toLorentz)).2

theorem sign_ne : σ ≠ 0 := by rintro rfl; simpa using h.sign

theorem sign_sq : σ ^ 2 = 1 := (sq _).trans h.sign

theorem symm : Transfer H A⁻¹ σ G r⁻¹ where
  ambient := h.chart
  chart := h.ambient
  pos := inv_pos.mpr h.pos
  eqn := by
    have he : H = r⁻¹ • pull G A := by rw [h.eqn, inv_smul_smul₀ h.pos.ne']
    rw [he, smul_pull, pull_pull_inv _ h.det]
  sign := h.sign
  causal_iff v := by
    rw [← h.causal_iff, mulVec_smul, smul_smul, h.sign, one_smul, mulVec_inv_mulVec₀ h.det]

theorem trans {L B : Mat 4 4} {τ s : ℝ} (h' : Transfer H B τ L s) :
    Transfer G (A * B) (σ*τ) L (r*s) where
  ambient := h.ambient
  chart := h'.chart
  pos := mul_pos h.pos h'.pos
  eqn := by rw [pull_mul, h.eqn, smul_pull, h'.eqn, smul_smul]
  sign := by rw [mul_mul_mul_comm, h.sign, h'.sign, one_mul]
  causal_iff v := by rw [← h'.causal_iff, ← h.causal_iff, mulVec_smul, smul_smul, mulVec_mulVec]

omit h

theorem of_causal
    (hg : Sliced G) (hh : Sliced H) (hr : 0 < r)
    (he : pull G A = r • H) (hs : σ*σ = 1)
    {v : V 4} (hv : (Cone.ofSlice H).causal v) (hn : v ≠ 0)
    (hp : 0 ≤ σ * (A *ᵥ v) 0) :
    Transfer G A σ H r := by
  let B := σ • A
  have e : pull G B = r • H := by rw [show B = σ • A from rfl, pull_smul, sq, hs, one_smul, he]
  have hd : B.det ≠ 0 :=
    (lorentz_pull_iff.mp (by rw [e, lorentz_smul_iff hr]; exact hh.toLorentz)).2
  have hx : (Cone.ofSlice G).causal (B *ᵥ v) := by
    rw [hg.causal_iff, ← bil_pull, e, smul_bil, show B = σ • A from rfl, smul_mulVec]
    exact ⟨mul_nonpos_of_nonneg_of_nonpos hr.le hv.1, hp⟩
  have hc := (hg.good.pull hd).eq_of_causal (hh.good.scale hr) e
    ((Cone.pull_causal _ hd).mpr hx) ((Cone.scale_causal _ hr).mpr hv) hn
  refine ⟨hg, hh, hr, he, hs, fun w => ?_⟩
  rw [← smul_mulVec, ← Cone.pull_causal _ hd, hc, Cone.scale_causal _ hr]

end Transfer

/-! ## Profile conversion -/

theorem Homo.dir {k : ℤ} {B : V 3 → ℝ} (h : Homo k B) {p : V 3} (hp : p ≠ 0) :
    B p = rad p ^ k * B (dir p) := by
  rw [← h (rad_pos_iff.mpr hp) (dir_eq_zero.not.mpr hp), rad_smul_dir]

variable {k : ℕ} {B U : V 4 → V 3 → ℝ} {x : V 4}

theorem promote_two : promote 2 = phys := rfl

theorem promote_homo (k : ℕ) (U : V 4 → V 3 → ℝ) (x : V 4) :
    Homo (-(2*(k:ℤ))) (promote k U x) := by
  intro c p hc _
  rw [promote, promote, dir_smul hc, rad_smul, abs_of_pos hc, mul_pow,
    show (2 * (k:ℤ)) = ((2*k : ℕ) : ℤ) by simp,
    _root_.zpow_neg, _root_.zpow_natCast]
  simp only [div_eq_mul_inv, mul_inv]
  ring

theorem promote_sq (U : V 4 → V 3 → ℝ) :
    phys (U^2) = promote 1 U ^ 2 := by
  funext x p
  simp only [phys, Pi.pow_apply, promote, pow_one, mul_one, div_pow, mul_pow, ← pow_mul]

theorem demote_profile (k : ℕ) (B : V 4 → V 3 → ℝ) (x : V 4) :
    Profile k (demote k B x) :=
  Profile.mk (k := k) (fun p => rad x ^ k * B x p)

theorem promote_demote (hx : x ≠ 0) (h : Homo (-(2*(k:ℤ))) (B x))
    {p : V 3} (hp : p ≠ 0) :
    promote k (demote k B) x p = B x p := by
  rw [promote, demote, rad_dir hp, chi_one, one_pow, one_mul, dir_dir, h.dir hp,
    show (2 * (k:ℤ)) = ((2*k : ℕ) : ℤ) by simp, _root_.zpow_neg, _root_.zpow_natCast,
    mul_div_mul_left _ _ (pow_ne_zero _ (rad_eq_zero.not.mpr hx)), div_eq_inv_mul]

theorem demote_promote (hx : x ≠ 0) (hk : k ≠ 0) (h : Profile k (U x)) :
    demote k (promote k U) x = U x := by
  refine Profile.ext (demote_profile _ _ _) h hk fun p hp => ?_
  rw [demote, dir_eq hp, promote, dir_eq hp, hp, chi_one, one_pow, one_mul, one_pow, mul_one,
    mul_div_cancel₀ _ (pow_ne_zero _ (rad_eq_zero.not.mpr hx))]

variable {n : ℕ∞ω} {p : V 3}

theorem contDiffAt_promote (hx : x ≠ 0) (hp : p ≠ 0)
    (h : ContDiffAt ℝ n (Function.uncurry U) (x, dir p)) :
    ContDiffAt ℝ n (Function.uncurry (promote k U)) (x,p) := by
  have ha := h.comp (x,p) (f := fun z => (z.1,dir z.2))
    (contDiffAt_fst.prodMk ((contDiffAt_dir hp).comp (f := Prod.snd) (x,p) contDiffAt_snd))
  have hb := (((contDiffAt_rad (k := n) hx).comp (f := Prod.fst) (x,p) contDiffAt_fst).pow k).mul
    (((contDiffAt_rad hp).comp (f := Prod.snd) (x,p) contDiffAt_snd).pow (2*k))
  exact ha.div hb (mul_ne_zero (pow_ne_zero _ (rad_eq_zero.not.mpr hx))
    (pow_ne_zero _ (rad_eq_zero.not.mpr hp)))

theorem contDiffAt_masked {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E} {p : E → V 3} {f : E → ℝ}
    (hn : n ≤ ∞) (hk : k ≠ 0) (hp : ContDiffAt ℝ n p u)
    (hf : p u ≠ 0 → ContDiffAt ℝ n f u) :
    ContDiffAt ℝ n (fun z => chi (rad (p z)) ^ k * f z) u := by
  by_cases h : p u = 0
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    have ht := (continuous_rad.continuousAt.comp hp.continuousAt).eventually
      (gt_mem_nhds (show rad (p u) < 3/4 by rw [h]; norm_num))
    filter_upwards [ht] with z hz
    have he : chi (rad (p z)) = 0 :=
      not_ne_iff.mp fun h => (chi_support h).1.asymm hz
    rw [he, zero_pow hk, zero_mul]
  · exact (((contDiff_chi_rad.of_le hn).contDiffAt.comp u hp).pow k).mul (hf h)

theorem contDiffAt_demote (hx : x ≠ 0) (hn : n ≤ ∞) (hk : k ≠ 0)
    (h : p ≠ 0 → ContDiffAt ℝ n (Function.uncurry B) (x, dir p)) :
    ContDiffAt ℝ n (Function.uncurry (demote k B)) (x,p) := by
  unfold Function.uncurry demote
  refine contDiffAt_masked hn hk contDiffAt_snd fun hp => ?_
  exact (((contDiffAt_rad hx).comp (f := Prod.fst) (x,p) contDiffAt_fst).pow k).mul
    ((h hp).comp (x,p) (f := fun z => (z.1,dir z.2))
      (contDiffAt_fst.prodMk ((contDiffAt_dir hp).comp (f := Prod.snd) (x,p) contDiffAt_snd)))

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas
