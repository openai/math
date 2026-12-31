module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Stable
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.SpatialProfile
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SpinForm
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Weyl profile by circular means

At angle frame `q ≠ 0` and `0 < x < 2`, put

* `d = 1 − x/2`, `P = x d`, `r² = P`, `K q = √2 • horiz q`;
* `z = r E`, for unit complex `E`;
* `path = d • q + z • K q`, tracing a circle of directions.

The input `f` is a smooth scalar on directions. The profile component
`H k`, indexed from the middle (`-2 ≤ k ≤ 2`), is

```
  mean of μₖ := conj(z)^(-k) * f(path).
```

The mean extends smoothly in `(q,x)` including the endpoint `x=0`. Indeed,
premultiply by `r²` to obtain the regular integrand

```
  E^2 * conj(z)^(2-k) * f(path)
```

since `k ≤ 2`. Let `r` be independent of `x` for now. This mean is even
in `r` and vanishes at zero; descend to the variable `r²` and divide.
We give estimates, boundary data, seam transformation and differential
identities, then state the results on `critical` in cylindrical variables.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Profile

set_option autoImplicit false

noncomputable section
open SmoothBranching SmoothBranching.Ultra.Extensions
open AP SmoothBranching.Ultra Filter Set SmoothBranching.SquareRoot
open Complex (I)
open scoped ContDiff Topology ComplexConjugate SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

section

/-- The free datum, a smooth complex scalar on directions. -/
public structure Datum (f : Q → ℂ) : Prop where
  cd (q : Q) : q ≠ 0 → ContDiffAt ℝ ∞ f q
  spin : SpinZero f

variable {f : Q → ℂ} {q : Q} {k : ℤ} {x r : ℝ}

def K : Q →L[ℝ] Q := √2 • fderiv ℝ horiz 0

theorem K_horiz (q : Q) : K q = √2 • horiz q :=
  congrArg (√2 • ·) (fderiv_horiz 0 q)

theorem K_smul (c : ℂ) (q : Q) : K (c • q) = conj c • K q := by
  rw [K_horiz, K_horiz, horiz_smul, smul_comm]

theorem K_K (q : Q) : K (K q) = (-1 / 2 : ℂ) • q := by
  rw [K_horiz q, map_smul, K_horiz, horiz_horiz, smul_smul, Real.mul_self_sqrt zero_le_two,
    smul_smul, ← Complex.coe_smul]
  norm_num

theorem K_ne (hq : q ≠ 0) : K q ≠ 0 := fun h =>
  smul_ne_zero (by norm_num : (-1 / 2 : ℂ) ≠ 0) hq (by rw [← K_K, h, map_zero])

/-- For the future profile: conjugate datum at the antipode. -/
public def flip (f : Q → ℂ) (q : Q) := conj (f (K q))

public theorem Datum.flip (hf : Datum f) : Datum (flip f) := by
  constructor
  · exact fun q hq => Complex.conjCLE.contDiff.contDiffAt.comp _
      ((hf.cd _ (K_ne hq)).comp _ K.contDiff.contDiffAt)
  intro c q hc hq
  unfold Profile.flip
  rw [K_smul, hf.spin _ _ (by simpa) (K_ne hq)]

public theorem stable_flip {g : Hy (Bool → Q → ℂ)} {d α : Hy ℝ} {n : ℕ}
    (hg : Stable d n α {0}ᶜ g) :
    Stable d n α {0}ᶜ (fun i => flip (g i)) :=
  (hg.precomp K (fun _ _ => K.contDiff.contDiffAt) (fun _ h => K_ne h)).map
    Complex.conjCLE.toContinuousLinearMap

/-! ## Phases -/

def τ : ℝ := 2 * Real.pi
def E (θ : ℝ) := Complex.exp (θ * τ * I)

theorem τ_ne : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by unfold τ; positivity)
theorem E_ne (θ : ℝ) : E θ ≠ 0 := Complex.exp_ne_zero _
theorem conj_E (θ : ℝ) : conj (E θ) = (E θ)⁻¹ := by
  simp [E, ← Complex.exp_conj, Complex.exp_neg]
theorem E_unit (θ : ℝ) : E θ * conj (E θ) = 1 := by rw [conj_E, mul_inv_cancel₀ (E_ne _)]

theorem E_one (θ : ℝ) : E (θ + 1) = E θ := by
  simp [E, τ, add_mul, Complex.exp_add]

theorem E_half (θ : ℝ) : E (θ + 1 / 2) = -E θ := by
  unfold E τ
  push_cast
  rw [add_mul, add_mul, Complex.exp_add, one_div, inv_mul_cancel_left₀ (two_ne_zero' ℂ),
    Complex.exp_pi_mul_I, mul_neg_one]

theorem E_cd : ContDiff ℝ ∞ E :=
  ((Complex.ofRealCLM.contDiff.mul contDiff_const).mul contDiff_const).cexp

theorem E_diff (θ : ℝ) : HasDerivAt E (E θ * (τ * I)) θ := by
  unfold E
  simpa using! (((Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const τ).mul_const I).cexp

theorem moment (hk : k ≠ 0) : (∫ θ in (0 : ℝ)..1, E θ ^ k) = 0 := by
  have h (θ : ℝ) : E θ ^ k = Complex.exp (k * (τ * I) * θ) := by
    rw [E, ← Complex.exp_int_mul, mul_assoc, mul_comm (θ : ℂ), ← mul_assoc]
  simp_rw [h]
  rw [integral_exp_mul_complex (mul_ne_zero (Int.cast_ne_zero.mpr hk)
    (mul_ne_zero τ_ne Complex.I_ne_zero))]
  simp [τ, Complex.exp_int_mul_two_pi_mul_I]

/-! ## Circle geometry -/

def d (x : ℝ) := 1 - x / 2
def P (x : ℝ) := x * d x
def z (r θ : ℝ) := (r : ℂ) * E θ
def path (q : Q) (x : ℝ) (w : ℂ) :=
  (d x : ℂ) • q + w • K q

theorem P_cd : ContDiff ℝ ∞ P :=
  contDiff_id.mul (contDiff_const.sub (contDiff_id.div_const 2))

theorem d_pos (hx : x < 2) : 0 < d x := sub_pos.mpr ((div_lt_one zero_lt_two).mpr hx)

theorem P_pos (hx : x ∈ Ioo (0 : ℝ) 2) : 0 < P x := mul_pos hx.1 (d_pos hx.2)

theorem z_ne (hr : r ≠ 0) (θ : ℝ) : z r θ ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr hr) (E_ne θ)

theorem norm_z (r θ : ℝ) : z r θ * conj (z r θ) = (r : ℂ) ^ 2 := by
  rw [z, map_mul, Complex.conj_ofReal, mul_mul_mul_comm, E_unit, mul_one, pow_two]

theorem path_ne (hq : q ≠ 0) (hx : x < 2) (w : ℂ) : path q x w ≠ 0 := by
  intro h
  have he : (d x : ℂ) • path q x w - w • K (path q x w) =
      ((d x : ℂ) ^ 2 + w * conj w / 2) • q := by
    rw [path, map_add, K_smul, K_smul, K_K, Complex.conj_ofReal]
    module
  rw [h, map_zero, smul_zero, smul_zero, sub_zero, Complex.mul_conj'] at he
  refine smul_ne_zero ?_ hq he.symm
  exact_mod_cast (add_pos_of_pos_of_nonneg (sq_pos_of_pos (d_pos hx))
    (by positivity : 0 ≤ ‖w‖ ^ 2 / 2)).ne'

-- variables `(q,x)` and `(((q,x),r),θ)`

abbrev Y := Q × ℝ
abbrev Space := (Y × ℝ) × ℝ

def offset (s : Space) := z s.1.2 s.2
def loc (s : Space) := path s.1.1.1 s.1.1.2 (offset s)

theorem offset_cd : ContDiff ℝ ∞ offset :=
  (Complex.ofRealCLM.contDiff.comp contDiff_fst.snd).mul (E_cd.comp contDiff_snd)

theorem loc_cd : ContDiff ℝ ∞ loc :=
  ((Complex.ofRealCLM.contDiff.comp
    (contDiff_const.sub (contDiff_fst.fst.snd.div_const 2))).smul contDiff_fst.fst.fst).add
      (offset_cd.smul (K.contDiff.comp contDiff_fst.fst.fst))

/-! ## Regularized lift -/

def weight (k : ℤ) (s : Space) :=
  E s.2 ^ 2 * conj (offset s) ^ (2 - k).toNat

theorem weight_cd (k : ℤ) : ContDiff ℝ ∞ (weight k) :=
  ((E_cd.comp contDiff_snd).pow 2).mul
    ((Complex.conjCLE.contDiff.comp offset_cd).pow _)

-- Mask the datum at zero so the construction only depends on its restriction.

def mask (f : Q → ℂ) (q : Q) := if q = 0 then 0 else f q

-- The regularized mean at `p=((q,x),r)`; dummy `r`.

def N (f : Q → ℂ) (k : ℤ) (p : Y × ℝ) :=
  ∫ θ in (0 : ℝ)..1, weight k (p, θ) * mask f (loc (p, θ))

def H (f : Q → ℂ) (k : ℤ) (y : Y) : ℂ :=
  divide (descend (N f k)) (y, P y.2)

theorem H_congr {g : Q → ℂ} (he : ∀ q, q ≠ 0 → f q = g q) :
    H f = H g := by
  have h : mask f = mask g := by funext q; unfold mask; split; rfl; exact he q ‹_›
  unfold H N
  rw [h]

-- Regularity, including in additional parameters (vary the datum
-- and evaluation point smoothly together).

section
variable [Seeley.Theory] {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {u : X → Y} {b : X → Q → ℂ} {a : X}
    (hu : ContDiffAt ℝ ∞ u a)
    (hb : ∀ v, v ≠ 0 → ContDiffAt ℝ ∞ (Function.uncurry b) (a, v))
include hu hb

theorem descend_N (hq : (u a).1 ≠ 0) (hx : (u a).2 < 2) (k : ℤ) (t : ℝ) :
    ContDiffAt ℝ ∞ (descend (fun p => N (b p.1) k (u p.1, p.2))) (a, t) := by
  let V (s : (X × ℝ) × ℝ) := ((u s.1.1, s.1.2), s.2)
  refine descend_cd (fun r => interval_cd
    (f := fun s => weight k (V s) * mask (b s.1.1) (loc (V s))) ?_) t
  intro θ _
  have hV : ContDiffAt ℝ ∞ V ((a, r), θ) :=
    ((hu.comp _ contDiffAt_fst.fst).prodMk contDiffAt_fst.snd).prodMk contDiffAt_snd
  have hc (w) (hw : w ≠ 0) : ContDiffAt ℝ ∞ (fun p => mask (b p.1) p.2) (a, w) :=
    (hb w hw).congr_of_eventuallyEq ((continuousAt_snd.eventually_ne hw).mono fun _ h => ite_eq_right h)
  exact ((weight_cd k).contDiffAt.comp _ hV).mul
    ((hc _ (path_ne hq hx _)).comp (f := fun s => (s.1.1, loc (V s))) ((a, r), θ)
      (contDiffAt_fst.fst.prodMk (loc_cd.contDiffAt.comp _ hV)))

theorem H_joint (hq : (u a).1 ≠ 0) (hx : (u a).2 < 2) (k : ℤ) :
    ContDiffAt ℝ ∞ (fun s => H (b s) k (u s)) a :=
  (divide_cd (by decide : ∞ ≠ ω) (descend_N hu hb hq hx k) _).comp
    (f := fun s => (s, P (u s).2)) a
    (contDiffAt_id.prodMk (P_cd.contDiffAt.comp _ hu.snd))

end

-- Estimates. Here use the fixed domain, up to the boundary.

theorem stable_H [Seeley.Theory] {g : Hy (Bool → Q → ℂ)} {δ α : Hy ℝ} {n : ℕ}
    (hg : Stable δ (2 * (n + 1)) α {0}ᶜ g) (k : ℤ) :
    Stable δ n α ({0}ᶜ ×ˢ Ico 0 2) (fun i => H (g i) k) := by
  replace hg : Stable δ (2 * (n + 1)) α {0}ᶜ (fun i => mask (g i)) :=
    hg.congr (.of_forall fun _ _ h => (eventually_ne_nhds h).mono fun _ h => ite_eq_right h)
  have hN : Stable δ (2 * (n + 1)) α (({0}ᶜ ×ˢ Iio 2) ×ˢ univ) (fun i => N (g i) k) :=
    ((hg.precomp loc (fun _ _ => loc_cd.contDiffAt)
      (fun _ h => path_ne h.1.1.1 h.1.1.2 _)).mul_smooth _ (fun _ _ =>
        (weight_cd k).contDiffAt)).intervalIntegral
  exact ((hN.descend (isClosed_singleton.isOpen_compl.prod isOpen_Iio)).divide
    (fun _ hr _ ht => mul_nonneg ht.1 hr)).precomp
      (t := ({0}ᶜ : Set Q) ×ˢ Ico (0 : ℝ) 2)
      (fun y => (y, P y.2))
      (fun _ _ => contDiffAt_id.prodMk (P_cd.contDiffAt.comp _ contDiffAt_snd))
      (fun _ h => ⟨⟨h.1, h.2.2⟩, mul_nonneg h.2.1 (d_pos h.2.2).le⟩)

/-! ## The mean formula -/

theorem N_zero (y : Y) : N f k (y, 0) = 0 := by
  have e : (∫ θ in (0 : ℝ)..1, E θ ^ 2) = 0 := moment (by decide : (2 : ℤ) ≠ 0)
  simp only [N, weight, loc, offset, z, Complex.ofReal_zero, zero_mul,
    intervalIntegral.integral_mul_const, e]

theorem N_even (y : Y) (r : ℝ) : N f k (y, -r) = N f k (y, r) := by
  let F (θ : ℝ) := weight k ((y, r), θ) * mask f (loc ((y, r), θ))
  have h : Function.Periodic F 1 := by intro θ; simp only [F, weight, loc, offset, z, E_one]
  have e : N f k (y, r) = ∫ θ in (0 : ℝ)..1, F (θ + 1 / 2) := by
    rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm (1 : ℝ)]
    simpa only [zero_add] using! h.intervalIntegral_add_eq 0 (1 / 2)
  rw [e]
  simp only [N, F, weight, loc, offset, z, Complex.ofReal_neg, E_half, neg_sq, mul_neg, neg_mul]

def μ (f : Q → ℂ) (k : ℤ) (q : Q) (x r θ : ℝ) :=
  conj (z r θ) ^ (-k) * f (path q x (z r θ))

theorem pow_cd {a : ℂ} (h : a ≠ 0 ∨ 0 ≤ k) :
    ContDiffAt ℝ ∞ (· ^ k) a := by
  rcases h with h | h
  · exact (analyticAt_id.zpow h).contDiffAt
  · exact (analyticAt_id.zpow_nonneg h).contDiffAt

theorem μ_cd (hf : Datum f) (hq : q ≠ 0) (hx : x < 2) (hr : r ≠ 0 ∨ k ≤ 0) (θ : ℝ) :
    ContDiffAt ℝ ∞ (fun s : Space => μ f k s.1.1.1 s.1.1.2 s.1.2 s.2) (((q, x), r), θ) :=
  ((pow_cd (hr.imp (fun h => by simpa [offset] using z_ne h θ) neg_nonneg.mpr)).comp
    (f := fun s => conj (offset s)) (((q, x), r), θ)
    (Complex.conjCLE.contDiff.comp offset_cd).contDiffAt).mul
      ((hf.cd _ (path_ne hq hx _)).comp (f := loc) (((q, x), r), θ) loc_cd.contDiffAt)

def b (x : ℝ) := √(P x)
theorem b_sq (hx : x ∈ Ioo (0 : ℝ) 2) : b x ^ 2 = P x := Real.sq_sqrt (P_pos hx).le
theorem b_ne (hx : x ∈ Ioo (0 : ℝ) 2) : b x ≠ 0 := Real.sqrt_ne_zero'.mpr (P_pos hx)

def m (f : Q → ℂ) (k : ℤ) (q : Q) (x θ : ℝ) := μ f k q x (b x) θ

theorem m_cd (hf : Datum f) (hq : q ≠ 0) (hx : x ∈ Ioo (0 : ℝ) 2) (k : ℤ) (θ : ℝ) :
    ContDiffAt ℝ ∞ (fun s : Y × ℝ => m f k s.1.1 s.1.2 s.2) ((q, x), θ) :=
  (μ_cd hf hq hx.2 (Or.inl (b_ne hx)) θ).comp
    (f := fun s => ((s.1, b s.1.2), s.2)) ((q, x), θ)
    ((contDiffAt_fst.prodMk ((P_cd.contDiffAt.comp ((q, x), θ) contDiffAt_fst.snd).sqrt
      (P_pos hx).ne')).prodMk contDiffAt_snd)

theorem pre_weight (hk : k ≤ 2) (hr : r ≠ 0) (θ : ℝ) :
    E θ ^ 2 * conj (z r θ) ^ (2 - k).toNat = (r : ℂ) ^ 2 * conj (z r θ) ^ (-k) := by
  rw [← zpow_natCast (conj _), Int.toNat_of_nonneg (sub_nonneg.mpr hk), sub_eq_add_neg,
    zpow_add₀ (by simpa using z_ne hr θ), ← mul_assoc, zpow_ofNat, ← mul_pow]
  rw [z, map_mul, Complex.conj_ofReal, mul_left_comm, E_unit, mul_one]

theorem Datum.joint (hf : Datum f) (y : Y) (v : Q) (hv : v ≠ 0) :
    ContDiffAt ℝ ∞ (Function.uncurry fun _ => f) (y, v) :=
  (hf.cd v hv).comp _ contDiffAt_snd

variable [Seeley.Theory] (hf : Datum f) (hq : q ≠ 0)
include hf hq

theorem H_cd (k : ℤ) (hx : x < 2) : ContDiffAt ℝ ∞ (H f k) (q, x) :=
  H_joint contDiffAt_id (hf.joint (q, x)) hq hx k

-- Recover the direct (unregularized) mean.

theorem H_eq' (hx : x < 2) (hk : k ≤ 2) (hr : r ≠ 0) (hs : r ^ 2 = P x) :
    H f k (q, x) = ∫ θ in (0 : ℝ)..1, μ f k q x r θ := by
  have e (t : ℝ) : descend (N f k) ((q, x), t ^ 2) = N f k ((q, x), t) := descend_sq (N_even _) _
  have hz : descend (N f k) ((q, x), 0) = 0 := by simpa [N_zero] using e 0
  have hc : ∀ t, ContDiffAt ℝ ∞ (descend (N f k)) ((q, x), t) :=
    descend_N contDiffAt_id (hf.joint (q, x)) hq hx k
  apply mul_left_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hr))
  have h := smul_divide (fun t => (hc t).of_le (by simp)) (r ^ 2)
  rw [e, hz, sub_zero, Complex.real_smul, Complex.ofReal_pow, hs] at h
  rw [H, h, ← intervalIntegral.integral_const_mul]
  simp only [N, weight, loc, offset, pre_weight hk hr, mul_assoc, μ, mask,
    (path_ne hq hx _), ite_false]

theorem H_eq (hx : x ∈ Ioo (0 : ℝ) 2) (hk : k ≤ 2) :
    H f k (q, x) = ∫ θ in (0 : ℝ)..1, m f k q x θ :=
  H_eq' hf hq hx.2 hk (b_ne hx) (b_sq hx)

/-! ## At the boundary -/

theorem H_cont (k : ℤ) (hx : x < 2) : ContinuousAt (fun t => H f k (q, t)) x :=
  (H_cd hf hq k hx).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)

omit hf hq [Seeley.Theory] in
theorem by_density {a b : ℝ → ℂ} (hx : x ∈ Ico (0 : ℝ) 2)
    (ha : ContinuousAt a x) (hb : ContinuousAt b x)
    (h : ∀ t ∈ Ioo (0 : ℝ) 2, a t = b t) :
    a x = b x :=
  tendsto_nhds_unique_of_frequently_eq ha hb
    ((mem_closure_iff_frequently.mp
      (by rw [closure_Ioo zero_lt_two.ne]; exact ⟨hx.1, hx.2.le⟩)).mono h)

theorem H_initial (hk : k ≤ 0) : H f k (q, 0) = 0 ^ (-k) * f q := by
  have hx : (0 : ℝ) < 2 := zero_lt_two
  have e : H f k (q, 0) = ∫ θ in (0 : ℝ)..1, m f k q 0 θ := by
    refine by_density ⟨le_rfl, hx⟩ (H_cont hf hq k hx)
      ?_ (fun t ht => H_eq hf hq ht (hk.trans zero_le_two))
    exact (interval_cd (fun θ _ => μ_cd hf hq hx (Or.inr hk) θ)).continuousAt.comp
      (f := fun t => ((q, t), b t))
      ((continuousAt_const.prodMk continuousAt_id).prodMk
        P_cd.continuous.continuousAt.sqrt)
  simpa [m, b, P, μ, path, z, d] using e

theorem H_homog (hk : k ≤ 2) (hx : x ∈ Ico (0 : ℝ) 2) {a : ℝ} (ha : a ≠ 0) :
    H f k (a • q, x) = H f k (q, x) := by
  have ha' := smul_ne_zero ha hq
  refine by_density hx (H_cont hf ha' k hx.2) (H_cont hf hq k hx.2) ?_
  intro t ht
  have e (w : ℂ) : f (path (a • q) t w) = f (path q t w) := by
    rw [← hf.spin _ _ (Complex.ofReal_ne_zero.mpr ha) (path_ne hq ht.2 w),
      Complex.coe_smul, path, path, map_smul, smul_add, smul_comm a, smul_comm a]
  rw [H_eq hf ha' ht hk, H_eq hf hq ht hk]
  simp_rw [m, μ, e]

omit hf in
theorem H_const (c : ℂ) (hk : k ≤ 2) (hx : x ∈ Ico (0 : ℝ) 2) :
    H (fun _ => c) k (q, x) = if k = 0 then c else 0 := by
  have h : Datum (fun _ => c) := ⟨fun _ _ => contDiffAt_const, fun _ _ _ _ => rfl⟩
  refine by_density hx (H_cont h hq k hx.2) continuousAt_const ?_
  intro t ht
  rw [H_eq h hq ht hk]
  split
  · subst k; simp [m, μ]
  next hk0 =>
    simp only [m, μ, z, map_mul, conj_E, mul_zpow, inv_zpow, ← zpow_neg, neg_neg,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
      moment hk0, mul_zero, zero_mul]

/-! ## At the seam

At `x=1`, the circle is antipodally invariant: change `z` to `-z`.
-/

omit hf hq [Seeley.Theory] in
theorem path_flip {w : ℂ} (hw : conj w * w = 1 / 2) :
    K (path q 1 (-w)) = conj w • path q 1 w := by
  rw [path, path, map_add, K_smul, K_smul, K_K, map_neg, Complex.conj_ofReal, smul_add,
    smul_smul _ w, hw, show (d 1 : ℂ) = 1 / 2 by norm_num [d],
    smul_smul, neg_mul, smul_smul]
  rw [add_comm]
  norm_num

theorem H_flip (hk : k ≤ 2) (hk' : -k ≤ 2) :
    H (flip f) k (q, 1) = (-2 : ℂ) ^ k * conj (H f (-k) (q, 1)) := by
  have hx : 1 ∈ Ioo (0 : ℝ) 2 := by norm_num
  rw [H_eq' hf.flip hq hx.2 hk (neg_ne_zero.mpr (b_ne hx)) ((neg_sq _).trans (b_sq hx)),
    H_eq hf hq hx hk', intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one, ← integral_conj,
    ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc ?_
  intro θ _
  have hz : conj (z (b 1) θ) * z (b 1) θ = 1 / 2 := by
    rw [mul_comm, norm_z, ← Complex.ofReal_pow, b_sq hx]
    norm_num [P, d]
  have he : (conj (-z (b 1) θ))⁻¹ = -2 * z (b 1) θ := by
    apply inv_eq_of_mul_eq_one_right
    rw [map_neg, neg_mul, mul_left_comm, hz]
    norm_num
  dsimp only
  rw [μ, flip, m, μ, show z (-b 1) θ = -z (b 1) θ by simp [z], path_flip hz,
    hf.spin _ _ (by simpa using z_ne (b_ne hx) θ) (path_ne hq hx.2 _),
    map_mul, map_zpow₀, starRingEnd_self_apply, neg_neg, zpow_neg,
    ← inv_zpow, he, mul_zpow, mul_assoc]

end

/-!
## Differential identities for the profiles

In the mean formula, take `r=√P`, `E=exp(iτθ)` with `τ=2π`, `z=rE`.
Average `μₖ` over `θ`. To get PDE, differentiate the integrand in motions of
`(q,x,θ)` that preserve the direction of `path`. These include

```
  δq = c z • K q,     δx = -2 P Re(c),     δθ = -(1−x)/τ Im(c),
```

which give `δz=−(1−x)c z`. Thus `δμₖ = k(1−x)conj(c) μₖ`.
Now compare coefficients on `c` and `conj(c)` and integrate.
-/

variable {f : Q → ℂ} {q : Q} {k : ℤ} {x : ℝ}

-- In the PDE proof `w` denotes `z` evaluated at the positive root.

def w (x θ : ℝ) := z (b x) θ
def Z (x : ℝ) := 1 - x
def A (x : ℝ) := Z x / τ

theorem norm_w (hx : x ∈ Ioo (0 : ℝ) 2) (θ : ℝ) :
    w x θ * conj (w x θ) = P x := by
  rw [w, norm_z, ← Complex.ofReal_pow, b_sq hx]

def motion (c : ℂ) (q : Q) (x θ : ℝ) : Y × ℝ :=
  (((c * w x θ) • K q, -2 * P x * c.re), -A x * c.im)

variable (hf : Datum f) (hq : q ≠ 0) (hx : x ∈ Ioo (0 : ℝ) 2)

include hf hq hx in
/-- Motion formula for `μₖ`. -/
theorem along (k : ℤ) (θ : ℝ) (c : ℂ) :
    fderiv ℝ (fun s : Y × ℝ => m f k s.1.1 s.1.2 s.2)
      ((q, x), θ) (motion c q x θ) = conj c * (k * Z x) * m f k q x θ := by
  -- Differentiate along curves realizing the motion vector at `t = 0`.
  have curve {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] (a v : T) :
      ∃ p : ℝ → T, p 0 = a ∧ HasDerivAt p v 0 := by
    refine ⟨fun t => a + t • v, by simp, ?_⟩
    simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add a)
  obtain ⟨x, rfl, vx⟩ := curve x (-2 * P x * c.re)
  obtain ⟨θ, rfl, vθ⟩ := curve θ (-A (x 0) * c.im)
  obtain ⟨q, rfl, vq⟩ := curve q ((c * w (x 0) (θ 0)) • K q)
  have hd := (m_cd hf hq hx k (θ 0)).differentiableAt (by decide)
  have h := hd.hasFDerivAt.comp_hasDerivAt 0 (f := fun t => ((q t, x t), θ t))
    ((vq.prodMk vx).prodMk vθ)
  apply h.unique
  -- Now prove a chain of derivative identities.
  have vd : HasDerivAt (fun t => d (x t)) (P (x 0) * c.re) 0 :=
    ((vx.div_const 2).const_sub 1).congr_deriv (by ring)
  have vw : HasDerivAt (fun t => w (x t) (θ t)) (- (Z (x 0) : ℂ) * c * w (x 0) (θ 0)) 0 := by
    have hp : HasDerivAt (fun t => P (x t)) (-2 * P (x 0) * Z (x 0) * c.re) 0 :=
      (vx.mul vd).congr_deriv (by unfold Z d; ring)
    have hb : HasDerivAt (fun t => b (x t)) (-Z (x 0) * c.re * b (x 0)) 0 := by
      refine (hp.sqrt (P_pos hx).ne').congr_deriv
        ((div_eq_iff (mul_ne_zero two_ne_zero (b_ne hx))).mpr ?_)
      rw [← b_sq hx]; ring
    refine (hb.ofReal_comp.mul ((E_diff _).scomp 0 vθ)).congr_deriv ?_
    rw [Complex.real_smul, w, z, Function.comp_apply]
    push_cast
    have he : (Z (x 0) : ℂ) = τ * (A (x 0) : ℂ) := by
      rw [A, Complex.ofReal_div, mul_div_cancel₀ _ τ_ne]
    rw [he]
    conv_rhs => rw [← Complex.re_add_im c]
    ring
  have vpath : HasDerivAt (fun t => path (q t) (x t) (w (x t) (θ t)))
      (((x 0 : ℂ) / 2 * c) • path (q 0) (x 0) (w (x 0) (θ 0))) 0 := by
    refine ((vd.ofReal_comp.smul vq).add
      (vw.smul (K.hasFDerivAt.comp_hasDerivAt 0 vq))).congr_deriv ?_
    rw [K_smul, K_K, smul_smul (w _ _), map_mul, mul_comm (conj c), ← mul_assoc (w _ _),
      norm_w hx, path, Function.comp_apply]
    unfold P d Z
    push_cast
    rw [Complex.re_eq_add_conj]
    module
  -- Since path velocity is vertical, only the weight contributes.
  have hw : conj (w (x 0) (θ 0)) ≠ 0 := by simpa [w] using z_ne (b_ne hx) (θ 0)
  have hp := path_ne hq hx.2 (w (x 0) (θ 0))
  have hd := (hf.cd _ hp).differentiableAt (by decide)
  refine (((hasDerivAt_zpow (-k) _ (Or.inl hw)).comp 0 vw.star).mul
    (hd.hasFDerivAt.comp_hasDerivAt 0 vpath)).congr_deriv ?_
  rw [(spin_zero_iff.mpr hf.spin).fderiv_vertical hp hd]
  rw [Int.cast_zero, zero_mul, zero_mul, mul_zero, add_zero, Function.comp_apply,
    Int.cast_neg, Complex.star_def, map_mul, map_mul, map_neg, Complex.conj_ofReal, m, μ]
  conv_rhs =>
    rw [← w, ← sub_add_cancel (-k) 1, zpow_add_one₀ hw]
  ring

theorem split_last {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
    {g : T × ℝ → ℂ} {t : T} (hd : DifferentiableAt ℝ g (t, x)) (v : T) (a : ℝ) :
    fderiv ℝ g (t, x) (v, a) =
      fderiv ℝ (fun y => g (y, x)) t v + a * deriv (fun s => g (t, s)) x := by
  rw [show (v, a) = (v, (0 : ℝ)) + a • ((0 : T), (1 : ℝ)) by simp, map_add, map_smul,
    Complex.real_smul, deriv, fderiv_slice1 hd, fderiv_slice2 hd]
  rfl

-- In the horizontal part of the motion, the complex coefficient
-- `w` in `δq` will simply shift the index (using `w * conj w = P`).

abbrev slice (f : Q → ℂ) (k : ℤ) (x θ : ℝ) (q : Q) := m f k q x θ

include hx in
theorem lower (k : ℤ) (θ : ℝ) :
    slice f k x θ = fun q => conj (w x θ) * slice f (k + 1) x θ q := by
  funext q
  unfold slice m μ
  rw [← mul_assoc, ← w, mul_comm (conj _) (_ ^ _),
    ← zpow_add_one₀ (by simpa [w] using z_ne (b_ne hx) θ), neg_add, neg_add_cancel_right]

include hx in
theorem horizontal (k : ℤ) (θ : ℝ) (c : ℂ) :
    fderiv ℝ (slice f k x θ) q ((c * w x θ) • K q) =
      c * P x * eth (slice f (k + 1) x θ) q + conj c * ethBar (slice f (k - 1) x θ) q := by
  rw [K_horiz, ← Complex.coe_smul, smul_comm, smul_smul, fderiv_horiz_eth, map_mul]
  congr 1
  · rw [lower hx k, eth_const_mul, ← mul_assoc, mul_assoc c, norm_w hx]
  · rw [lower hx (k - 1), sub_add_cancel, ethBar_const_mul, mul_assoc]

theorem compare {U V X T W : ℂ}
    (h : ∀ c : ℂ, c * U + conj c * V - 2 * c.re * X - c.im * T = conj c * W) :
    X = U + I / 2 * T ∧ X + W + I / 2 * T = V := by
  have a := h 1
  have b := h I
  simp at a b
  constructor
  · linear_combination -a / 2 + I / 2 * b - (U - V + W) / 2 * Complex.I_mul_I
  · linear_combination -a / 2 - I / 2 * b + (U - V + W) / 2 * Complex.I_mul_I

include hf hq hx in
-- Pointwise identities of the integrands, ready to take means.
theorem relations (k : ℤ) (θ : ℝ) :
    let X := P x * deriv (fun t => m f k q t θ) x
    let T := A x * deriv (m f k q x) θ
    X = P x * eth (slice f (k + 1) x θ) q + I / 2 * T ∧
    X + k * Z x * m f k q x θ + I / 2 * T = ethBar (slice f (k - 1) x θ) q := by
  refine compare (fun c => ?_)
  have hd := (m_cd hf hq hx k θ).differentiableAt (by decide)
  have hs : DifferentiableAt ℝ (fun y : Y => m f k y.1 y.2 θ) (q, x) :=
    hd.comp (f := fun y => (y, θ)) (q, x) (differentiableAt_id.prodMk (differentiableAt_const θ))
  have h := along hf hq hx k θ c
  rw [motion, split_last hd, split_last hs, horizontal hx] at h
  push_cast at h
  linear_combination h

/-! ## Taking means -/

open MeasureTheory

def Mean (f : ℝ → ℂ) (a : ℂ) : Prop :=
  ContinuousOn f (Icc 0 1) ∧ a = ∫ θ in (0 : ℝ)..1, f θ

section

variable {u v : ℝ → ℂ} {a b : ℂ}

theorem Mean.add (hu : Mean u a) (hv : Mean v b) :
    Mean (fun θ => u θ + v θ) (a + b) :=
  ⟨hu.1.add hv.1, by rw [hu.2, hv.2, intervalIntegral.integral_add
    (hu.1.intervalIntegrable_of_Icc zero_le_one)
    (hv.1.intervalIntegrable_of_Icc zero_le_one)]⟩

theorem Mean.scale (hu : Mean u a) (c : ℂ) :
    Mean (fun θ => c * u θ) (c * a) :=
  ⟨continuousOn_const.mul hu.1, by rw [hu.2, intervalIntegral.integral_const_mul]⟩

theorem Mean.eq (hu : Mean u a) (hv : Mean v b) (h : ∀ θ, u θ = v θ) : a = b := by
  rw [hu.2, hv.2, funext h]

end

def dx (f : Q → ℂ) (k : ℤ) (q : Q) (x : ℝ) :=
  deriv (fun t => H f k (q, t)) x

def ang (f : Q → ℂ) (k : ℤ) (x : ℝ) (q : Q) :=
  H f k (q, x)

section
include hf hq hx

theorem fiber_cd (k : ℤ) : ContDiff ℝ ∞ (m f k q x) :=
  contDiff_iff_contDiffAt.mpr fun θ => (m_cd hf hq hx k θ).comp
    (f := fun t => ((q, x), t)) θ (contDiffAt_const.prodMk contDiffAt_id)

theorem mean_angle (k : ℤ) :
    Mean (fun θ => I / 2 * (A x * deriv (m f k q x) θ)) 0 := by
  have hc := fiber_cd hf hq hx k
  have hd := hc.continuous_deriv (by simp)
  have h : Mean (deriv (m f k q x)) 0 := by
    refine ⟨hd.continuousOn, ?_⟩
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun θ _ => (hc.differentiable (by decide) θ).hasDerivAt) (hd.intervalIntegrable _ _)]
    simp only [m, μ, z, show E 1 = E 0 by simpa using E_one 0, sub_self]
  simpa only [mul_zero] using (h.scale (A x)).scale (I / 2)

variable [Seeley.Theory]

theorem mean_radius (hk : k ≤ 2) :
    Mean (fun θ => deriv (fun t => m f k q t θ) x) (dx f k q x) := by
  have e : (fun t => H f k (q, t)) =ᶠ[𝓝 x] (fun t => ∫ θ in (0 : ℝ)..1, m f k q t θ) :=
    Eventually.mono (isOpen_Ioo.mem_nhds hx) fun _ ht => H_eq hf hq ht hk
  rw [dx, e.deriv_eq]
  exact interval_diff (x := x) (f := fun z => m f k q z.1 z.2)
    (fun θ _ => (m_cd hf hq hx k θ).comp
      (f := fun z => ((q, z.1), z.2)) (x, θ)
      ((contDiffAt_const.prodMk contDiffAt_fst).prodMk contDiffAt_snd)) 1

theorem mean_angular (hk : k ≤ 2) :
    Mean (fun θ => eth (slice f k x θ) q) (eth (ang f k x) q) ∧
    Mean (fun θ => ethBar (slice f k x θ) q) (ethBar (ang f k x) q) := by
  have e : ang f k x =ᶠ[𝓝 q] (fun z => ∫ θ in (0 : ℝ)..1, m f k z x θ) :=
    (eventually_ne_nhds hq).mono fun _ hz => H_eq hf hz hx hk
  have h (v : Q) : Mean (fun θ => fderiv ℝ (slice f k x θ) q v)
      (fderiv ℝ (ang f k x) q v) := by
    rw [e.fderiv_eq]
    exact interval_diff (x := q) (f := fun z => m f k z.1 x z.2)
      (fun θ _ => (m_cd hf hq hx k θ).comp
        (f := fun z => ((z.1, x), z.2)) (q, θ)
        ((contDiffAt_fst.prodMk contDiffAt_const).prodMk contDiffAt_snd)) v
  simp only [eth, ethBar, div_eq_inv_mul, sub_eq_add_neg, ← neg_mul]
  constructor <;> exact ((h _).add ((h _).scale _)).scale _

end

/-! ## Equations to the boundary

The equations have the form `radial` and `null`. We prove them
in the interior by taking means of `relations`, using periodicity
to drop the phase-derivative terms. They hold also at `x=0` by continuity.
-/

section
variable [Seeley.Theory]

include hf hq

theorem cont_dx (k : ℤ) (hx : x < 2) : ContinuousAt (dx f k q) x := by
  have h := (H_cd hf hq k hx).comp (f := fun t => (q, t)) x
    (contDiffAt_const.prodMk contDiffAt_id)
  exact (h.fderiv_right (m := ∞) le_rfl).continuousAt.clm_apply continuousAt_const

theorem ang_cd (k : ℤ) (hx : x < 2) :
    ContDiffAt ℝ ∞ (Function.uncurry (ang f k)) (x, q) :=
  (H_cd hf hq k hx).comp (f := fun p => (p.2, p.1)) (x, q)
    (contDiffAt_snd.prodMk contDiffAt_fst)

theorem radial (hk : k + 1 ≤ 2) (hx : x ∈ Ico (0 : ℝ) 2) :
    dx f k q x = eth (ang f (k + 1) x) q := by
  refine by_density hx (cont_dx hf hq k hx.2)
    (contDiffAt_fun_eth (m := ∞) (v := fun _ => q) (ang_cd hf hq (k + 1) hx.2)
      contDiffAt_const le_rfl).continuousAt ?_
  intro t ht
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (P_pos ht).ne')
  conv_rhs => rw [← add_zero (_ * _)]
  exact ((mean_radius hf hq ht (show k ≤ 2 by omega)).scale _).eq
    (((mean_angular hf hq ht hk).1.scale _).add (mean_angle hf hq ht k))
    (fun θ => (relations hf hq ht k θ).1)

theorem null (hk : k ≤ 2) (hx : x ∈ Ico (0 : ℝ) 2) :
    P x * dx f k q x + k * Z x * H f k (q, x) = ethBar (ang f (k - 1) x) q := by
  have hp := Complex.continuous_ofReal.comp P_cd.continuous
  have hz := Complex.continuous_ofReal.comp
    (show Continuous Z from continuous_const.sub continuous_id)
  refine by_density hx
    ((hp.continuousAt.mul (cont_dx hf hq k hx.2)).add
      ((continuousAt_const.mul hz.continuousAt).mul (H_cont hf hq k hx.2)))
    (contDiffAt_fun_ethBar (m := ∞) (v := fun _ => q) (ang_cd hf hq (k - 1) hx.2)
      contDiffAt_const le_rfl).continuousAt ?_
  intro t ht
  have hm : Mean (m f k q t) (H f k (q, t)) :=
    ⟨(fiber_cd hf hq ht k).continuous.continuousOn, H_eq hf hq ht hk⟩
  refine (add_zero _).symm.trans ?_
  exact ((((mean_radius hf hq ht hk).scale _).add (hm.scale _)).add (mean_angle hf hq ht k)).eq
    (mean_angular hf hq ht (show k - 1 ≤ 2 by omega)).2 (fun θ => (relations hf hq ht k θ).2)

theorem H_center : H f 0 (q, 0) = f q := by simpa using H_initial hf hq (le_refl 0)

theorem H_zero (hk : k < 0) : H f k (q, 0) = 0 := by
  rw [H_initial hf hq hk.le, zero_zpow _ (neg_ne_zero.mpr hk.ne), zero_mul]

theorem H_one : H f 1 (q, 0) = ethBar f q := by
  have he : ang f 0 0 =ᶠ[𝓝 q] f := by
    exact (eventually_ne_nhds hq).mono fun _ hz => H_center hf hz
  simpa [P, Z, ethBar_congr he] using
    (null hf hq (k := 1) (by decide) (x := 0) (by simp))

end

/-! ## Cylindrical packaging -/

def index (j : Fin 5) : ℤ := j.val - 2

theorem upper (j : Fin 5) : index j ≤ 2 := by unfold index; omega
theorem step (j : Fin 4) : index j.succ = index j.castSucc + 1 := by
  simp only [index, Fin.val_succ, Fin.val_castSucc]
  omega

theorem work_x {p : Pt} (hp : p.Work) : p.x ∈ Ico (0 : ℝ) 2 :=
  ⟨hp.1.1, hp.1.2.trans_lt (by norm_num)⟩

def πx : Pt →L[ℝ] Q × ℝ :=
  (ContinuousLinearMap.snd ..).prod
    ((ContinuousLinearMap.snd ..).comp (ContinuousLinearMap.fst ..))

/-- The degree-one Weyl profile.
See `good` for regularity and flat PDE, `boundary` for its realization
of the datum, `flip_critical` for past/future compatibility, `jet` for
bounds and `critical_joint` for smooth dependence on datum parameters. -/
public def critical (f : Q → ℂ) (p : Pt) (j : Fin 5) : ℂ :=
  H f (index j) (πx p)

variable [Seeley.Theory]

include hf in
theorem grad {p : Pt} (hp : p.Work) (j : Fin 5) :
    Crit.grad (critical f) p j = quad 0
      (eth (ang f (index j) p.x) p.q)
      (ethBar (ang f (index j) p.x) p.q)
      (dx f (index j) p.q p.x) := by
  have hd := (H_cd hf hp.2 (index j) (work_x hp).2).differentiableAt (by decide)
  have hc : HasFDerivAt (fun y => critical f y j) _ p :=
    hd.hasFDerivAt.comp (f := πx) p πx.hasFDerivAt
  unfold Crit.grad D eth ethBar ang dx deriv
  rw [fderiv_slice1 hd, fderiv_slice2 hd, hc.fderiv]
  simp only [ContinuousLinearMap.comp_apply, Complex.ofReal_one, one_mul]
  rw [show πx dv = 0 from rfl, map_zero]
  rfl

section
include hf

public theorem good : Crit.Good (critical f) where
  cd p hp := contDiffAt_pi.mpr fun j =>
    (H_cd hf hp.2 (index j) (work_x hp).2).comp (f := πx) p πx.contDiff.contDiffAt
  homog p hp _ ha := funext fun j =>
    H_homog hf hp.2 (upper j) (work_x hp) ha.ne'
  stationary p hp j := by rw [grad hf hp, quad_0]
  radial p hp j := by
    rw [grad hf hp, grad hf hp, quad_3, quad_1, step]
    exact radial hf hp.2 (by rw [← step]; exact upper _) (work_x hp)
  null p hp j := by
    have he : (j.val : ℂ) - 1 = index j.succ := by
      simp only [index, Fin.val_succ]
      push_cast
      ring
    rw [grad hf hp, grad hf hp, quad_3, quad_2, he,
      ← sub_eq_iff_eq_add.mpr (step j)]
    simpa [P, d, Z] using! null hf hp.2 (upper j.succ) (work_x hp)

public theorem boundary (p : Pt) (hp : p.q ≠ 0) (hx : p.x = 0) :
    critical f p 0 = 0 ∧ critical f p 1 = 0 ∧
    critical f p 2 = f p.q ∧ critical f p 3 = ethBar f p.q := by
  unfold critical
  rw [show πx p = (p.q, p.x) from rfl, hx]
  exact ⟨H_zero hf hp (by decide), H_zero hf hp (by decide), H_center hf hp, H_one hf hp⟩

public theorem flip_critical : Crit.Flip (critical f) (critical (flip f)) := by
  intro p hp hx j
  have e : index j.rev = -index j := by
    rw [index, index, Fin.val_rev]
    omega
  unfold critical
  rw [show πx p = (p.q, p.x) from rfl, hx, H_flip hf hp (upper j)
    (by rw [← e]; exact upper _), e]
  rw [index, zpow_sub₀ (neg_ne_zero.mpr (two_ne_zero' ℂ)), zpow_natCast]
  norm_num

end

/-- The profile estimate: control from datum bounds,
with derivative loss. -/
public theorem jet {g : Hy (Bool → Q → ℂ)} {d α : Hy ℝ} {n : ℕ}
    (hg : Stable d (2 * (n + 1)) α {0}ᶜ g)
    {p : Hy Pt} (hp : Ev p.Work) (hr : Ev p.Regular) :
    Twin d n α (fun i => critical (g i)) p := by
  obtain ⟨x₀, hx, hxn⟩ := isCompact_Icc.exists_near (hp.mono fun h => h.1)
  obtain ⟨q₀, hqn⟩ := exists_near_of_norm_le (hr.mono fun h => h.2)
  have hq : q₀ ≠ 0 := norm_pos_iff.mp
    (lt_of_lt_of_le (by norm_num) (hqn.norm.closed isClosed_Icc hr).1)
  have hn : Near (𝓝 (q₀, x₀)) (πx p) := hqn.prodMk hxn
  apply Twin.pi
  intro j
  exact ((stable_H hg (index j)).jet (x₀ := (q₀, x₀))
    ⟨hq, hx.1, hx.2.trans_lt (by norm_num)⟩ hn
    (hp.mono fun h => ⟨h.2, work_x h⟩)).comp_right (r := πx)
      (AuxJet.centered (.of_clm (L := πx)
        (Budget.bound_base.mpr (.const _)) (Budget.bound_base.mpr (AuxJet.near_fin hn))))

/-! ## Dependence on the angular datum -/

public theorem critical_joint {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {h : P → Q → ℂ}
    (hc : ∀ p q, q ≠ 0 → ContDiffAt ℝ ∞ (Function.uncurry h) (p, q))
    (p : P) {y : Pt} (hx : y.x < 2) (hq : y.q ≠ 0) :
    ContDiffAt ℝ ∞ (fun z : P × Pt => critical (h z.1) z.2) (p, y) :=
  contDiffAt_pi.mpr fun j =>
    H_joint (a := (p, y)) (u := fun z : P × Pt => πx z.2) (b := fun z : P × Pt => h z.1)
      (πx.contDiff.contDiffAt.comp (f := Prod.snd) (p, y) contDiffAt_snd)
      (fun v hv => (hc p v hv).comp (f := fun z => (z.1.1, z.2)) ((p, y), v)
        (contDiffAt_fst.fst.prodMk contDiffAt_snd)) hq hx (index j)

omit [Seeley.Theory] in
public theorem critical_ext {g : Q → ℂ} (he : ∀ q, q ≠ 0 → f q = g q) :
    critical f = critical g := by
  unfold critical
  rw [H_congr he]

public theorem critical_const (c : ℂ)
    {y : Pt} (hx : y.x ∈ Ico (0 : ℝ) 2) (hq : y.q ≠ 0) (j : Fin 5) :
    critical (fun _ => c) y j = if j = 2 then c else 0 := by
  have e : index j = 0 ↔ j = 2 := by unfold index; omega
  simpa only [e] using! H_const hq c (upper j) hx

omit [Seeley.Theory] in
public theorem critical_time (f : Q → ℂ) (t t' x : ℝ) (q : Q) :
    critical f ((t, x), q) = critical f ((t', x), q) := by funext; rfl

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Profile
