module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SpinDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! # Spin field calculus -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter
open Complex (I)
open scoped Topology ContDiff ComplexConjugate SmoothBranching.FastInstances

variable {k l : ℤ} {f g : Q → ℂ} {u : Q} {c : ℂ} {m : ℕ∞ω}

/-! ### Frame rotations -/

@[simp] lemma rot_one : rot 1 = 1 := by simp [rot]

lemma rot_ne_zero (h : c ≠ 0) : rot c ≠ 0 := div_ne_zero h (by simpa)

lemma rot_mul (a b : ℂ) : rot (a*b) = rot a * rot b := by
  simp only [rot, map_mul, div_mul_div_comm]

lemma conj_rot (c : ℂ) : conj (rot c) = (rot c)⁻¹ := by simp [rot]

lemma rot_unit (hc : c ≠ 0) : rot c * conj (rot c) = 1 := by
  rw [conj_rot, mul_inv_cancel₀ (rot_ne_zero hc)]

lemma norm_rot (h : c ≠ 0) : ‖rot c‖ = 1 := by simp [rot, h]

lemma rot_ofReal {r : ℝ} (h : r ≠ 0) : rot r = 1 := by simp [rot, h]

lemma contDiffAt_rot (hc : c ≠ 0) : ContDiffAt ℝ m rot c := by
  unfold rot
  simp only [div_eq_mul_inv]
  have h : ContDiffAt ℝ m (conj : ℂ → ℂ) c :=
    Complex.conjCLE.contDiff.contDiffAt
  exact contDiffAt_id.mul (h.fun_inv (by simpa))

/-! ### Algebra -/

lemma spin_const (a : ℂ) : Spin 0 (fun _ => a) := by simp [Spin]

lemma spin_zero (k : ℤ) : Spin k (fun _ => 0) := by simp [Spin]

lemma Spin.congr (hf : Spin k f) (h : ∀ u, u ≠ 0 → f u = g u) : Spin k g := by
  intro c u hc hu
  rw [← h _ (smul_ne_zero hc hu), ← h _ hu]
  exact hf c u hc hu

lemma Spin.add (hf : Spin k f) (hg : Spin k g) : Spin k (fun u => f u + g u) := by
  intro c u hc hu
  dsimp only
  rw [hf c u hc hu, hg c u hc hu, mul_add]

lemma Spin.sub (hf : Spin k f) (hg : Spin k g) : Spin k (fun u => f u - g u) := by
  intro c u hc hu
  dsimp only
  rw [hf c u hc hu, hg c u hc hu, mul_sub]

lemma Spin.neg (hf : Spin k f) : Spin k (fun u => -f u) := by
  intro c u hc hu
  dsimp only
  rw [hf c u hc hu, mul_neg]

lemma Spin.mul (hf : Spin k f) (hg : Spin l g) : Spin (k+l) (fun u => f u * g u) := by
  intro c u hc hu
  dsimp only
  rw [hf c u hc hu, hg c u hc hu, zpow_add₀ (rot_ne_zero hc), mul_mul_mul_comm]

lemma Spin.div (hf : Spin k f) (hg : Spin l g) : Spin (k-l) (fun u => f u / g u) := by
  intro c u hc hu
  dsimp only
  rw [hf c u hc hu, hg c u hc hu, zpow_sub₀ (rot_ne_zero hc), div_mul_div_comm]

lemma Spin.const_mul (hf : Spin k f) (a : ℂ) : Spin k (fun u => a * f u) := by
  simpa only [zero_add] using (spin_const a).mul hf

lemma Spin.mul_const (hf : Spin k f) (a : ℂ) : Spin k (fun u => f u * a) := by
  simpa only [add_zero] using hf.mul (spin_const a)

lemma Spin.conj (hf : Spin k f) : Spin (-k) (fun u => conj (f u)) := by
  intro c u hc hu
  dsimp only
  rw [hf c u hc hu, map_mul, map_zpow₀, conj_rot, inv_zpow, zpow_neg]

lemma spin_zero_iff : Spin 0 f ↔ SpinZero f := by simp [Spin, SpinZero]

lemma SpinZero.comp {α β : Type*} {f : Q → α} (hf : SpinZero f) (g : α → β) :
    SpinZero (fun u => g (f u)) := fun c u hc hu => congrArg g (hf c u hc hu)

lemma SpinZero.ofReal {f : Q → ℝ} (hf : SpinZero f) : Spin 0 (fun u => f u) :=
  spin_zero_iff.mpr (hf.comp _)

/-! ### Horizontal vectors -/

lemma horiz_smul (c : ℂ) (u : Q) : horiz (c • u) = conj c • horiz u := by
  simp only [horiz, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, map_mul, Prod.smul_mk]
  apply Prod.ext <;> dsimp <;> ring

lemma horiz_add (u v : Q) : horiz (u+v) = horiz u + horiz v := by
  simp only [horiz, Prod.fst_add, Prod.snd_add, map_add]
  apply Prod.ext <;> dsimp <;> ring

lemma horiz_real_smul (r : ℝ) (u : Q) : horiz (r • u) = r • horiz u := by
  simpa using horiz_smul (r:ℂ) u

private def horizL : Q →L[ℝ] Q :=
  LinearMap.toContinuousLinearMap
    { toFun := horiz
      map_add' := horiz_add
      map_smul' := horiz_real_smul }

lemma contDiff_horiz : ContDiff ℝ m horiz := horizL.contDiff

lemma fderiv_horiz (u v : Q) : fderiv ℝ horiz u v = horiz v := DFunLike.congr_fun horizL.fderiv v

lemma horiz_horiz (u : Q) : horiz (horiz u) = (-1/4 : ℝ) • u := by
  apply Prod.ext <;> simp [horiz, Complex.real_smul, map_ofNat] <;> ring

/-! ### Eth rules -/

variable {m' : ℕ∞ω} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma contDiffAt_fun_eth {g : E → Q → ℂ} {v : E → Q} {x : E}
    (hg : ContDiffAt ℝ m' (Function.uncurry g) (x, v x)) (hv : ContDiffAt ℝ m v x)
    (hm : m+1 ≤ m') :
    ContDiffAt ℝ m (fun y => eth (g y) (v y)) x := by
  have h := hg.fderiv hv hm
  have hz := contDiff_horiz.contDiffAt.comp x hv
  have hi : ContDiffAt ℝ m (fun _ => I) x := contDiffAt_const
  have h' := hi.mul (h.clm_apply (hi.smul hz))
  exact ((h.clm_apply hz).sub h').div_const (Real.sqrt 2 : ℂ)

lemma contDiffAt_eth (hf : ContDiffAt ℝ m' f u) (hm : m+1 ≤ m') :
    ContDiffAt ℝ m (eth f) u := by
  exact contDiffAt_fun_eth (g := fun _ => f) (hf.comp _ contDiffAt_snd) contDiffAt_id hm

lemma eth_congr (h : f =ᶠ[𝓝 u] g) : eth f u = eth g u := by
  unfold eth
  rw [h.fderiv_eq]

lemma eth_const (a : ℂ) (u : Q) : eth (fun _ => a) u = 0 := by simp [eth]

lemma contDiffAt_fun_ethBar {g : E → Q → ℂ} {v : E → Q} {x : E}
    (hg : ContDiffAt ℝ m' (Function.uncurry g) (x, v x)) (hv : ContDiffAt ℝ m v x)
    (hm : m+1 ≤ m') :
    ContDiffAt ℝ m (fun y => ethBar (g y) (v y)) x := by
  have h := hg.fderiv hv hm
  have hz := contDiff_horiz.contDiffAt.comp x hv
  have hi : ContDiffAt ℝ m (fun _ => I) x := contDiffAt_const
  have h' := hi.mul (h.clm_apply (hi.smul hz))
  exact ((h.clm_apply hz).add h').div_const (Real.sqrt 2 : ℂ)

lemma contDiffAt_ethBar (hf : ContDiffAt ℝ m' f u) (hm : m+1 ≤ m') :
    ContDiffAt ℝ m (ethBar f) u := by
  exact contDiffAt_fun_ethBar (g := fun _ => f) (hf.comp _ contDiffAt_snd) contDiffAt_id hm

lemma ethBar_congr (h : f =ᶠ[𝓝 u] g) : ethBar f u = ethBar g u := by
  unfold ethBar
  rw [h.fderiv_eq]

lemma ethBar_const (a : ℂ) (u : Q) : ethBar (fun _ => a) u = 0 := by simp [ethBar]

lemma spin_fderiv_conj (f : E → ℂ) (x v : E) :
    fderiv ℝ (fun y => conj (f y)) x v = conj (fderiv ℝ f x v) :=
  DFunLike.congr_fun (Complex.conjCLE.comp_fderiv (f := f) (x := x)) v

private lemma diff_conj {x : E} {f : E → ℂ} (hf : DifferentiableAt ℝ f x) :
    DifferentiableAt ℝ (fun y => conj (f y)) x :=
  Complex.conjCLE.differentiableAt.comp x hf

lemma eth_conj (f : Q → ℂ) (u : Q) : eth (fun u => conj (f u)) u = conj (ethBar f u) := by
  simp [eth, ethBar, spin_fderiv_conj, sub_eq_add_neg]

lemma ethBar_conj (f : Q → ℂ) (u : Q) : ethBar (fun u => conj (f u)) u = conj (eth f u) := by
  simp [eth, ethBar, spin_fderiv_conj]

-- Eth at u is a complex-linear functional of the derivative.

private def lower (u : Q) : (Q →L[ℝ] ℂ) →ₗ[ℂ] ℂ where
  toFun d := (d (horiz u) - I * d (I • horiz u)) / (Real.sqrt 2 : ℂ)
  map_add' _ _ := by simp only [add_apply]; ring
  map_smul' _ _ := by simp only [smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private lemma eth_lower : eth f u = lower u (fderiv ℝ f u) := rfl

lemma eth_neg (f : Q → ℂ) (u : Q) : eth (fun u => -f u) u = -eth f u := by
  rw [eth_lower, eth_lower, fderiv_fun_neg, map_neg]

lemma eth_const_mul (a : ℂ) (f : Q → ℂ) (u : Q) :
    eth (fun u => a * f u) u = a * eth f u := by
  rw [eth_lower, eth_lower]
  change lower u (fderiv ℝ (a • f) u) = _
  rw [fderiv_const_smul_field, Pi.smul_apply, map_smul, smul_eq_mul]

lemma eth_mul_const (f : Q → ℂ) (a : ℂ) (u : Q) :
    eth (fun u => f u * a) u = eth f u * a := by
  simpa only [mul_comm a] using eth_const_mul a f u

lemma eth_add (hf : DifferentiableAt ℝ f u) (hg : DifferentiableAt ℝ g u) :
    eth (fun u => f u + g u) u = eth f u + eth g u := by
  rw [eth_lower, eth_lower, eth_lower, fderiv_fun_add hf hg, map_add]

lemma eth_sub (hf : DifferentiableAt ℝ f u) (hg : DifferentiableAt ℝ g u) :
    eth (fun u => f u - g u) u = eth f u - eth g u := by
  rw [eth_lower, eth_lower, eth_lower, fderiv_fun_sub hf hg, map_sub]

lemma eth_mul (hf : DifferentiableAt ℝ f u) (hg : DifferentiableAt ℝ g u) :
    eth (fun u => f u * g u) u = eth f u * g u + f u * eth g u := by
  rw [eth_lower, eth_lower, eth_lower, fderiv_fun_mul hf hg, map_add, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul, add_comm, mul_comm (g u)]

lemma eth_div (hf : DifferentiableAt ℝ f u) (hg : DifferentiableAt ℝ g u) (hne : g u ≠ 0) :
    eth (fun u => f u / g u) u = (eth f u * g u - f u * eth g u) / (g u)^2 := by
  let p v := f v / g v
  have hp : DifferentiableAt ℝ p u := by
    simpa only [p, div_eq_mul_inv] using hf.fun_mul (hg.fun_inv hne)
  have heq : f =ᶠ[𝓝 u] (fun v => p v * g v) := by
    filter_upwards [hg.continuousAt.eventually_ne hne] with v hv
    exact (div_mul_cancel₀ _ hv).symm
  change eth p u = _
  rw [eq_div_iff (pow_ne_zero _ hne), eth_congr heq, eth_mul hp hg, heq.eq_of_nhds]
  ring

lemma ethBar_neg (f : Q → ℂ) (u : Q) : ethBar (fun u => -f u) u = -ethBar f u := by
  apply (starRingEnd ℂ).injective
  simp only [map_neg, ← eth_conj, eth_neg]

lemma ethBar_const_mul (a : ℂ) (f : Q → ℂ) (u : Q) :
    ethBar (fun u => a * f u) u = a * ethBar f u := by
  apply (starRingEnd ℂ).injective
  simp only [map_mul, ← eth_conj, eth_const_mul]

lemma ethBar_mul_const (f : Q → ℂ) (a : ℂ) (u : Q) :
    ethBar (fun u => f u * a) u = ethBar f u * a := by
  simpa only [mul_comm a] using ethBar_const_mul a f u

lemma ethBar_add (hf : DifferentiableAt ℝ f u) (hg : DifferentiableAt ℝ g u) :
    ethBar (fun u => f u + g u) u = ethBar f u + ethBar g u := by
  apply (starRingEnd ℂ).injective
  simpa only [map_add, ← eth_conj] using eth_add (diff_conj hf) (diff_conj hg)

lemma ethBar_sub (hf : DifferentiableAt ℝ f u) (hg : DifferentiableAt ℝ g u) :
    ethBar (fun u => f u - g u) u = ethBar f u - ethBar g u := by
  apply (starRingEnd ℂ).injective
  simpa only [map_sub, ← eth_conj] using eth_sub (diff_conj hf) (diff_conj hg)

lemma ethBar_mul (hf : DifferentiableAt ℝ f u) (hg : DifferentiableAt ℝ g u) :
    ethBar (fun u => f u * g u) u = ethBar f u * g u + f u * ethBar g u := by
  apply (starRingEnd ℂ).injective
  simpa only [map_mul, map_add, ← eth_conj] using eth_mul (diff_conj hf) (diff_conj hg)

lemma ethBar_div (hf : DifferentiableAt ℝ f u) (hg : DifferentiableAt ℝ g u) (hne : g u ≠ 0) :
    ethBar (fun u => f u / g u) u = (ethBar f u * g u - f u * ethBar g u) / (g u)^2 := by
  apply (starRingEnd ℂ).injective
  simpa only [map_div₀, map_mul, map_sub, map_pow, ← eth_conj] using
    eth_div (diff_conj hf) (diff_conj hg) (by simpa)

/-! ### Commuting with parametric derivatives -/

section Partial

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {x : E} {y : F} {p : E × F → G}

private lemma slice₁ (hp : DifferentiableAt ℝ p (x,y)) (v : E) :
    fderiv ℝ (fun x => p (x,y)) x v = fderiv ℝ p (x,y) (v,0) := by
  have h := HasFDerivAt.comp x (g := p) (by exact hp.hasFDerivAt)
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) x y)
  exact DFunLike.congr_fun h.fderiv v

private lemma slice₂ (hp : DifferentiableAt ℝ p (x,y)) (w : F) :
    fderiv ℝ (fun y => p (x,y)) y w = fderiv ℝ p (x,y) (0,w) := by
  have h := HasFDerivAt.comp y (g := p) (by exact hp.hasFDerivAt)
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) x y)
  exact DFunLike.congr_fun h.fderiv w

private lemma diffD {p : E → G} (hp : ContDiffAt ℝ 2 p x) :
    DifferentiableAt ℝ (fderiv ℝ p) x :=
  (hp.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero

private lemma fderiv_eval {D : E → F →L[ℝ] G} (hD : DifferentiableAt ℝ D x) (v : E) (w : F) :
    fderiv ℝ (fun x => D x w) x v = fderiv ℝ D x v w := by
  rw [fderiv_clm_apply hD (differentiableAt_const w)]
  simp

private lemma mixed (hp : ContDiffAt ℝ 2 p (x,y)) (v : E) (w : F) :
    fderiv ℝ (fun x => fderiv ℝ (fun y => p (x,y)) y w) x v =
    fderiv ℝ (fun y => fderiv ℝ (fun x => p (x,y)) x v) y w := by
  let d (v : E × F) (z : E × F) := fderiv ℝ p z v
  have hd v' : DifferentiableAt ℝ (d v') (x,y) :=
    (diffD hp).clm_apply (differentiableAt_const _)
  have he : ∀ᶠ z in 𝓝 (x,y), DifferentiableAt ℝ p z :=
    (hp.eventually (by decide)).mono fun _ hz => hz.differentiableAt (by decide)
  have e₁ : (fun x => fderiv ℝ (fun y => p (x,y)) y w)
      =ᶠ[𝓝 x] (fun x => d (0,w) (x,y)) :=
    ((tendsto_id.prodMk_nhds tendsto_const_nhds).eventually he).mono fun _ h => slice₂ h w
  have e₂ : (fun y => fderiv ℝ (fun x => p (x,y)) x v)
      =ᶠ[𝓝 y] (fun y => d (v,0) (x,y)) :=
    ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually he).mono fun _ h => slice₁ h v
  rw [e₁.fderiv_eq, e₂.fderiv_eq, slice₁ (hd _), slice₂ (hd _)]
  unfold d
  rw [fderiv_eval (diffD hp), fderiv_eval (diffD hp)]
  exact hp.isSymmSndFDerivAt (by simp) _ _

end Partial

lemma fderiv_eth_param {x : E} {g : E → Q → ℂ}
    (hg : ContDiffAt ℝ 2 (Function.uncurry g) (x,u)) (v : E) :
    fderiv ℝ (fun y => eth (g y) u) x v = eth (fun u => fderiv ℝ (fun y => g y u) x v) u := by
  let D y := fderiv ℝ (g y) u
  have hd : DifferentiableAt ℝ D x :=
    (hg.fderiv (contDiffAt_const (c := u)) (m := 1) le_rfl).differentiableAt one_ne_zero
  let L := ((lower u).restrictScalars ℝ).toContinuousLinearMap
  change fderiv ℝ (L ∘ D) x v = L _
  rw [(L.hasFDerivAt.comp x hd.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply]
  refine congrArg L (ContinuousLinearMap.ext fun w => ?_)
  rw [← fderiv_eval hd]
  exact mixed hg v w

lemma fderiv_ethBar_param {x : E} {g : E → Q → ℂ}
    (hg : ContDiffAt ℝ 2 (Function.uncurry g) (x,u)) (v : E) :
    fderiv ℝ (fun y => ethBar (g y) u) x v = ethBar (fun u => fderiv ℝ (fun y => g y u) x v) u := by
  apply (starRingEnd ℂ).injective
  rw [← spin_fderiv_conj, ← eth_conj]
  simp only [← eth_conj, ← spin_fderiv_conj]
  exact fderiv_eth_param (g := fun y u => conj (g y u))
    (Complex.conjCLE.contDiff.contDiffAt.comp _ hg) v

/-! ### Spin dependence -/

lemma Spin.fderiv_smul (hf : Spin k f) (hc : c ≠ 0) (hu : u ≠ 0) (v : Q) :
    fderiv ℝ f (c • u) (c • v) = rot c ^ k * fderiv ℝ f u v := by
  let e : Q ≃L[ℝ] Q := ContinuousLinearEquiv.smulLeft (Units.mk0 c hc)
  have h : (f ∘ e) =ᶠ[𝓝 u] (rot c ^ k • f) := by
    filter_upwards [eventually_ne_nhds hu] with u' hu'
    exact hf c u' hc hu'
  have h' := h.fderiv_eq (𝕜 := ℝ)
  rw [e.comp_right_fderiv, fderiv_const_smul_field] at h'
  exact DFunLike.congr_fun h' v

lemma deriv_vertLine (a : ℂ) : HasDerivAt (fun t : ℝ => 1 + t • a) a 0 := by
  simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const a).const_add 1

lemma vertLine_rot (a : ℂ) : HasDerivAt (fun t : ℝ => rot (1 + t • a)) (a - conj a) 0 := by
  have h := deriv_vertLine a
  have hb := Complex.conjCLE.hasFDerivAt.comp_hasDerivAt _ h
  simpa [rot] using h.fun_div hb (by simp)

/-- Differentiate a vertical transformation law using the straight line
through 1 with tangent `a`. -/
lemma vertical_eq {g : Q → E} {D : Q →L[ℝ] E} {p : ℂ → E} {dp : E} {a : ℂ}
    (hg : HasFDerivAt g D u)
    (he : ∀ c : ℂ, c ≠ 0 → g (c • u) = p c)
    (hd : HasDerivAt (fun t : ℝ => p (1 + t • a)) dp 0) :
    D (a • u) = dp := by
  have h := deriv_vertLine a
  exact (hg.comp_hasDerivAt_of_eq 0 (h.smul_const u) (by simp)).unique
    (hd.congr_of_eventuallyEq
      ((h.continuousAt.eventually_ne (y := 0) (by simp)).mono fun _ => he _))

lemma fderiv_vertical (h : ∀ c : ℂ, c ≠ 0 → f (c • u) = rot c ^ k * f u)
    (hd : DifferentiableAt ℝ f u) (a : ℂ) :
    fderiv ℝ f u (a • u) = (k:ℂ) * (a - conj a) * f u := by
  refine vertical_eq hd.hasFDerivAt h ?_
  simpa using ((hasDerivAt_zpow k 1 (.inl one_ne_zero)).comp_of_eq (0 : ℝ)
    (vertLine_rot a) (by simp)).mul_const (f u)

lemma Spin.fderiv_vertical (hf : Spin k f) (hu : u ≠ 0) (hd : DifferentiableAt ℝ f u)
    (a : ℂ) : fderiv ℝ f u (a • u) = (k:ℂ) * (a - conj a) * f u :=
  AP.fderiv_vertical (fun c hc => hf c u hc hu) hd a

lemma complex_smul_frame (a : ℂ) (v : Q) :
    a • v = a.re • v + a.im • (I • v) := by
  rw [← smul_assoc, ← Complex.coe_smul, ← add_smul]
  simp

lemma cr_smul (d : Q →L[ℝ] ℂ) (a : ℂ) (v : Q) :
    d (a • v) - I * d (I • a • v) = a * (d v - I * d (I • v)) := by
  rw [smul_smul, complex_smul_frame a, complex_smul_frame (I*a)]
  simp only [map_add, map_smul, Complex.real_smul, Complex.I_mul_re, Complex.I_mul_im,
    Complex.ofReal_neg]
  conv_rhs => lhs; rw [← Complex.re_add_im a]
  linear_combination (Complex.ofReal a.im * d (I • v)) * Complex.I_sq

/-- No differentiability needed: the default derivative (zero) also transforms. -/
lemma Spin.eth (hf : Spin k f) : Spin (k-1) (eth f) := by
  intro c u hc hu
  let b := (rot c)⁻¹
  have h : horiz (c • u) = c • b • horiz u := by
    rw [smul_smul, horiz_smul,
      show c*b = conj c from by unfold b rot; rw [inv_div, mul_div_cancel₀ _ hc]]
  unfold AP.eth
  rw [h, smul_comm I c, hf.fderiv_smul hc hu, hf.fderiv_smul hc hu, mul_left_comm I,
    ← mul_sub, cr_smul, zpow_sub₀ (rot_ne_zero hc), zpow_one]
  unfold b
  ring

lemma Spin.ethBar (hf : Spin k f) : Spin (k+1) (ethBar f) := by
  have h := hf.conj.eth.conj
  rw [show -(-k-1)=k+1 by omega] at h
  simpa only [eth_conj, starRingEnd_self_apply] using h

/-! ### Curvature

The bracket of the horizontal vectors `horiz` and `I • horiz` at `u` is
`-I/2 • u`, purely vertical. The commutator of `eth` and `ethBar` thus
records the vertical derivative, which on a spin field acts by a scalar.
-/

private lemma inv_sqrt_two_sq : (Real.sqrt 2 : ℂ)⁻¹ ^ 2 = 1/2 := by
  rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private lemma eth_combo {p q : Q → ℂ} (hp : DifferentiableAt ℝ p u)
    (hq : DifferentiableAt ℝ q u) :
    eth (fun u => (p u + I * q u) / (Real.sqrt 2 : ℂ)) u -
    ethBar (fun u => (p u - I * q u) / (Real.sqrt 2 : ℂ)) u =
    I * (fderiv ℝ q u (horiz u) - fderiv ℝ p u (I • horiz u)) := by
  have h : DifferentiableAt ℝ (fun u => I * q u) u := hq.const_mul _
  simp only [div_eq_mul_inv]
  rw [eth_mul_const, ethBar_mul_const, eth_add hp h, ethBar_sub hp h,
    eth_const_mul, ethBar_const_mul]
  unfold eth ethBar
  linear_combination
    2*I*(fderiv ℝ q u (horiz u) - fderiv ℝ p u (I • horiz u)) * inv_sqrt_two_sq

lemma eth_bracket (hd : ContDiffAt ℝ 2 f u) :
    eth (ethBar f) u - ethBar (eth f) u = -I/2 * fderiv ℝ f u (I • u) := by
  let X := horizL
  let Y := I • X
  let d (Z : Q →L[ℝ] Q) (u : Q) := fderiv ℝ f u (Z u)
  have dd (Z) : DifferentiableAt ℝ (d Z) u := (diffD hd).clm_apply Z.differentiableAt
  have dd' (Z) (w) :
      fderiv ℝ (d Z) u w =
      fderiv ℝ f u (Z w) + fderiv ℝ (fderiv ℝ f) u w (Z u) := by
    unfold d
    rw [fderiv_clm_apply (diffD hd) Z.differentiableAt, Z.fderiv]
    rfl
  refine (eth_combo (dd X) (dd Y)).trans ?_
  rw [dd', dd']
  change I * ((_ + fderiv ℝ (fderiv ℝ f) u (horiz u) (I • horiz u)) -
    (_ + fderiv ℝ (fderiv ℝ f) u (I • horiz u) (horiz u))) = _
  rw [hd.isSymmSndFDerivAt (by simp) (horiz u), add_sub_add_right_eq_sub]
  change I * (fderiv ℝ f u (I • horiz (horiz u)) - fderiv ℝ f u (horiz (I • horiz u))) = _
  rw [horiz_smul, horiz_horiz, Complex.conj_I, neg_smul, map_neg, smul_comm I, map_smul,
    Complex.real_smul]
  push_cast
  ring

lemma Spin.eth_comm (hf : Spin k f) (hu : u ≠ 0) (hd : ContDiffAt ℝ 2 f u) :
    AP.eth (AP.ethBar f) u - AP.ethBar (AP.eth f) u = (k:ℂ) * f u := by
  rw [eth_bracket hd, hf.fderiv_vertical hu (hd.differentiableAt (by decide)), Complex.conj_I]
  linear_combination -(k:ℂ) * f u * Complex.I_sq

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP
