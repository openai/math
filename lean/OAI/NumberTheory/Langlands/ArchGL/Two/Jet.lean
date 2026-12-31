module

public import OAI.NumberTheory.Langlands.LocalChar.ZigzagDefs
public import OAI.NumberTheory.Langlands.RCLike
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Projective jets

A BGG differential operator via the homogeneous model. If `f` is smooth and
homogeneous of holomorphic weight `k-1` off 0, its kth holomorphic directional
derivative along v at x ≠ 0 does not change if we add a multiple of x to v.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ContDiff

namespace OAI.NumberTheory.Langlands.ArchGL.Two

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]

namespace Jet
open LocalChar

lemma holo_mul (χ η : LocalChar K) : (χ*η).holo = χ.holo + η.holo := by
  unfold holo
  rw [param_mul, weight_mul]
  split
  · rfl
  · push_cast
    ring

lemma holo_inv (χ : LocalChar K) : χ⁻¹.holo = -χ.holo := by
  unfold holo
  rw [param_inv, weight_inv]
  split
  · rfl
  · push_cast
    ring

lemma holo_normPow (s : ℂ) : (normPow K s).holo = s := by simp [holo]

lemma holo_holPow (k : ℤ) : (holPow K k).holo = k := by
  rcases absDegree_arch K with d|d <;> simp [holPow, holo, weight_arch, d]

lemma coe_holPow (k : ℤ) (x : Kˣ) : (holPow K k x : ℂ) = archEmb K x ^ k := by
  have hx := norm_pos_iff.mpr x.ne_zero
  have hd : (absDegree K : ℂ) ≠ 0 := by rcases absDegree_arch K with d|d <;> simp [d]
  rw [holPow, coe_arch, coe_modulus, Real.log_pow, Complex.ofReal_mul, Complex.ofReal_natCast,
    ← mul_assoc, div_mul_cancel₀ _ hd, Complex.exp_int_mul, ← Complex.ofReal_exp,
    Real.exp_log hx, ← mul_zpow, div_mul_cancel₀]
  exact_mod_cast hx.ne'

variable [NormedAlgebra ℝ K]
local notation "E" => K × K

def D (v : E) (f : E → ℂ) (x : E) : ℂ :=
  (fderiv ℝ f x v - Complex.I * fderiv ℝ f x (archI K • v)) / absDegree K

lemma add (v w : E) (f : E → ℂ) (x) :
    D (v+w) f x = D v f x + D w f x := by
  simp only [D, smul_add, map_add]
  ring

lemma real_smul (a : ℝ) (v : E) (f : E → ℂ) (x) :
    D (a • v) f x = a * D v f x := by
  unfold D
  rw [smul_comm (archI K) a]
  simp only [map_smul, Complex.real_smul]
  ring

lemma smul (a : K) (v : E) (f : E → ℂ) (x) :
    D (a • v) f x = archEmb K a * D v f x := by
  rcases absDegree_arch K with d|d
  · obtain ⟨b, rfl⟩ := surjective_realHom d a
    rw [archEmb_realHom, ← algebraMap_real, algebraMap_smul, real_smul]
  · have h := archEmb_archI K
    rw [ite_eq_left d] at h
    have h2 : archI K * archI K = -1 :=
      (archEmb K).injective (by simp [h])
    have hI : D (archI K • v) f x = Complex.I * D v f x := by
      unfold D
      rw [smul_smul, h2, neg_smul, one_smul, map_neg, ← mul_div_assoc,
        mul_sub, ← mul_assoc, Complex.I_mul_I]
      ring
    have he : a = algebraMap ℝ K (archEmb K a).re + algebraMap ℝ K (archEmb K a).im * archI K :=
      (archEmb K).injective (by simp [h, algebraMap_real])
    conv_lhs => rw [he]
    rw [add_smul, mul_smul, algebraMap_smul, algebraMap_smul, add, real_smul, real_smul, hI,
      ← mul_assoc, ← add_mul, Complex.re_add_im]

def Smooth (f : E → ℂ) : Prop := ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ f x

lemma Smooth.D {f : E → ℂ} (hf : Smooth f) (v : E) : Smooth (D v f) := by
  intro x hx
  have h := (hf x hx).fderiv_right (m := ∞) (by simp)
  unfold Jet.D
  fun_prop

variable {f g : K × K → ℂ}

private lemma fdD (hf : Smooth f) {x} (hx : x ≠ 0) (v w : E) :
    fderiv ℝ (D v f) x w = (fderiv ℝ (fderiv ℝ f) x w v -
      Complex.I * fderiv ℝ (fderiv ℝ f) x w (archI K • v)) / absDegree K := by
  have h := (hf x hx).fderiv_right (m := ∞) (by simp)
  have e (u) := (h.differentiableAt (by simp)).hasFDerivAt.clm_apply (hasFDerivAt_const u x)
  have d := (((e v).sub ((e (archI K • v)).const_smul Complex.I)).const_smul
    ((absDegree K : ℂ)⁻¹)).fderiv
  unfold D
  simp only [div_eq_inv_mul, ← smul_eq_mul]
  refine (DFunLike.congr_fun d w).trans ?_
  simp

lemma comm (hf : Smooth f) {x} (hx : x ≠ 0) (v w : E) :
    D v (D w f) x = D w (D v f) x := by
  have h := (hf x hx).isSymmSndFDerivAt (by simp)
  conv_lhs => rw [D]
  conv_rhs => rw [D]
  simp only [fdD hf hx]
  rw [h v w, h v _, h (archI K • v) w, h (archI K • v) _]
  ring

omit [LocalFld K] [IsArch K] in
lemma line (hf : Smooth f) {x} (hx : x ≠ 0) (v : E) :
    HasDerivAt (fun t : ℝ => f (x + t • v)) (fderiv ℝ f x v) 0 := by
  have h : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  exact HasFDerivAt.comp_hasDerivAt 0 (by
    simpa using ((hf x hx).differentiableAt (by simp)).hasFDerivAt) h

lemma chain (hf : Smooth f) (hg : Smooth g) (A : E →ₗ[K] E) (c : ℂ)
    (h : ∀ z, z ≠ 0 → g z = c * f (A z)) {x} (hx : x ≠ 0) (hAx : A x ≠ 0) (v : E) :
    D v g x = c * D (A v) f (A x) := by
  have e (w : E) : fderiv ℝ g x w = c * fderiv ℝ f (A x) (A w) := by
    refine (line hg hx w).unique (((line hf hAx (A w)).const_mul c).congr_of_eventuallyEq ?_)
    have ht : Tendsto (fun t : ℝ => x + t • w) (𝓝 0) (𝓝 x) := by
      simpa using (show Continuous (fun t : ℝ => x + t • w) from by fun_prop).tendsto 0
    filter_upwards [ht.eventually (eventually_ne_nhds hx)] with t ht
    rw [h _ ht, map_add, A.map_smul_of_tower]
  rw [D, D, e, e, map_smul]
  ring

structure Weight (f : E → ℂ) (χ : LocalChar K) : Prop where
  smooth : Smooth f
  scale : ∀ (a : Kˣ) x, x ≠ 0 → f ((a : K) • x) = χ a * f x

variable {χ : LocalChar K}

omit [LocalFld K] [IsArch K] in
private lemma Weight.flow (hf : Weight f χ) {x : E} (hx : x ≠ 0) (v : E)
    (a : ℝ → Kˣ) (s : ℂ)
    (ha : a 0 = 1)
    (hd : HasDerivAt (fun t => (a t : K) • x) v 0)
    (hs : ∀ t, (χ (a t) : ℂ) = Complex.exp (s * t)) :
    fderiv ℝ f x v = s * f x := by
  have h : HasDerivAt (fun t : ℝ => Complex.exp (s * t) * f x) (s * f x) 0 := by
    simpa using (((Complex.ofRealCLM.hasDerivAt (x := 0)).const_mul s).cexp.mul_const (f x))
  have H : HasFDerivAt f (fderiv ℝ f x) ((a 0 : K) • x) := by
    simpa [ha] using ((hf.smooth x hx).differentiableAt (by simp)).hasFDerivAt
  refine (H.comp_hasDerivAt 0 hd).unique (h.congr_of_eventuallyEq ?_)
  exact Eventually.of_forall fun t => by simp [hf.scale _ x hx, hs]

private lemma Weight.spin (hf : Weight f χ) {x : E} (hx : x ≠ 0) (d : absDegree K = 2) :
    fderiv ℝ f x (archI K • x) = (χ.weight * Complex.I) * f x := by
  let z (t : ℝ) := algebraMap ℝ K (Real.cos t) + algebraMap ℝ K (Real.sin t) * archI K
  have hz (t) : archEmb K (z t) = Complex.exp (t * Complex.I) := by
    simp [z, algebraMap_real, archEmb_archI, d, Complex.exp_mul_I]
  let a (t) := Units.mk0 (z t)
    ((map_ne_zero (archEmb K)).mp (by rw [hz]; exact Complex.exp_ne_zero _))
  apply hf.flow hx _ a
  · ext; simp [a, z]
  · simp only [a, Units.val_mk0, z, add_smul, mul_smul, algebraMap_smul]
    simpa using! ((Real.hasDerivAt_cos 0).smul_const x).add
      ((Real.hasDerivAt_sin 0).smul_const (archI K • x))
  · intro t
    have ht : archEmb K (a t) = Complex.exp (t * Complex.I) := hz _
    have hn : ‖(a t : K)‖ = 1 := by rw [← norm_archEmb, ht]; simp
    conv_lhs => rw [← χ.arch_weight_param, coe_arch, coe_modulus, hn, ht]
    rw [mul_assoc, mul_comm Complex.I, Complex.exp_int_mul]
    simp

lemma Weight.euler (hf : Weight f χ) {x : E} (hx : x ≠ 0) :
    D x f x = χ.holo * f x := by
  have h : fderiv ℝ f x x = (χ.param * absDegree K) * f x := by
    apply hf.flow hx _ (fun t => radial K (absDegree K * t))
    · simp [radial_zero]
    · have hd : (absDegree K : ℝ) ≠ 0 := by exact_mod_cast (absDegree_pos K).ne'
      simp only [radial, Units.val_mk0, mul_div_cancel_left₀ _ hd, ← algebraMap_real,
        algebraMap_smul]
      simpa using (Real.hasDerivAt_exp 0).smul_const x
    · intro t; rw [param_radial]; simp [mul_assoc]
  rw [D, holo, h]
  rcases absDegree_arch K with d|d
  · have hz : archI K = 0 := (archEmb K).injective (by simp [archEmb_archI, d])
    simp [hz,d]
  · rw [hf.spin hx d, d]
    norm_num
    linear_combination (-χ.weight * f x / 2) * Complex.I_mul_I

def jet (n : ℕ) (v : E) (f : E → ℂ) : E → ℂ := (D v)^[n] f

lemma jet_succ (n : ℕ) (v : E) (f) : jet (n+1) v f = D v (jet n v f) :=
  Function.iterate_succ_apply' _ _ _

lemma jet_succ' (n : ℕ) (v : E) (f) : jet (n+1) v f = jet n v (D v f) := rfl

lemma Smooth.jet (hf : Smooth f) (n : ℕ) (v : E) : Smooth (jet n v f) := by
  induction n with
  | zero => exact hf
  | succ n ih => rw [jet_succ]; exact ih.D _

lemma jet_chain (hf : Smooth f) (hg : Smooth g)
    (A : E →ₗ[K] E) (hA : ∀ x, x ≠ 0 → A x ≠ 0)
    (c : ℂ) (h : ∀ z, z ≠ 0 → g z = c * f (A z))
    (v w : E) (b : K) (hv : A v = b • w) (n : ℕ) :
    ∀ x, x ≠ 0 → jet n v g x = (c * archEmb K b ^ n) * jet n w f (A x) := by
  induction n with
  | zero => simp only [pow_zero, mul_one]; exact h
  | succ n ih =>
    intro x hx
    rw [jet_succ, jet_succ, chain (hf.jet n w) (hg.jet n v) A _ ih hx (hA x hx), hv, smul,
      pow_succ]
    ring

lemma Weight.jet (hf : Weight f χ) (n : ℕ) (v : E) :
    Weight (jet n v f) (χ * holPow K (-n)) where
  smooth := hf.smooth.jet _ _
  scale a x hx := by
    let A : E →ₗ[K] E := (a : K) • LinearMap.id
    have h (z) (hz : z ≠ 0) : f z = (χ a : ℂ)⁻¹ * f (A z) :=
      by change _ = _ * f ((a : K) • z); rw [hf.scale a z hz, inv_mul_cancel_left₀ (χ a).ne_zero]
    conv_rhs =>
      rw [jet_chain hf.smooth hf.smooth A (fun _ hy => smul_ne_zero a.ne_zero hy)
        _ h v v (a : K) rfl n x hx]
    change _ = (((χ a : ℂ) * (holPow K (-n) a : ℂ))) * (_ * Jet.jet n v f ((a : K) • x))
    rw [coe_holPow, zpow_neg, zpow_natCast]
    have ha := (map_ne_zero (archEmb K)).mpr a.ne_zero
    have hc := (χ a).ne_zero
    field_simp

private lemma congr (hf : Smooth f) (hg : Smooth g)
    (h : ∀ z, z ≠ 0 → g z = f z) {x} (hx : x ≠ 0) (v : E) :
    D v g x = D v f x := by
  simpa using chain hf hg LinearMap.id 1 (by simpa using h) hx hx v

lemma jet_comm (hf : Smooth f) (v w : E) (n : ℕ) :
    ∀ x, x ≠ 0 → D w (jet n v f) x = jet n v (D w f) x := by
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro x hx
    rw [jet_succ, comm (hf.jet n v) hx, jet_succ]
    exact congr ((hf.D w).jet n v) ((hf.jet n v).D w) ih hx _

/-- Invariance under changing the direction by a multiple of the base point. -/
lemma projective (hf : Weight f χ) (k : ℕ) (hk : χ.holo = k - 1)
    {x : E} (hx : x ≠ 0) (v w : E) (c : K) (hw : w = v + c • x) :
    jet k v f x = jet k w f x := by
  induction k generalizing χ f with
  | zero => rfl
  | succ k ih =>
    have h : D w (jet k v f) x = D v (jet k v f) x := by
      rw [hw, add, smul, (hf.jet k v).euler hx, holo_mul, holo_holPow, hk]
      push_cast
      ring
    rw [jet_succ, ← h, jet_comm hf.smooth v w k x hx, jet_succ']
    exact ih (hf.jet 1 w) (by rw [holo_mul, holo_holPow, hk]; push_cast; ring)

end Jet
end OAI.NumberTheory.Langlands.ArchGL.Two
