module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CbDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetPow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import Mathlib.Analysis.Normed.Module.RCLike.Extend
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Local packet analysis

Packet detection rules used for the CPU (Cb/Vc manuscript, incurring
small fixed dimension losses against the large precisions). We use
individual frequencies rather than dyadic norms here. A detection is a
witness, not a supremum. It is existential: sharper than a price or
decay bound alone, it can serve for phase-space rules, asymmetric
prices or detection after cancellation.

See `Found` (complex), `FoundR` (real, symmetric
frequencies), and the common `FoundK`. Packet width exponent `p`
nonnegative; mask support microscopic at width `hh ^ p` with subpower
losses; price `a` means a sample magnitude **at least** `hh ^ a` modulo
subpower factors. Includes volume; no normalization of the Fourier
transform.

Convention here: in analytic rules with standard exponents, typically
assume

* `ok : Scale.Ok`,
* `sp : Std YY p` and `hp : Ev (0 ≤ p)`,
* `sa : Std YY a`, etc.

`MicTyped p q f x` means `f` has frequency-exponent bound `q` in
derivative estimates (`Typed`), locally in a `Mic p x` neighborhood,
at some standard price.

The elementary lemmas come first. Detectors (`detector`) use
extended integrals: basic algebraic lemmas (e.g. `FoundK.of_add`)
require no regularity. We also prove integral and value price
bounds and compare real and complex detection.

For higher rules, see the contract `[FocusTheory]` below.

Almost all rules support dot notation.
Most `FoundK` lemmas use the function spelled as a lambda, not
pointwise notation. In a few higher-order matches (e.g. using
`FoundK.of_clm` or `FoundK.of_sum` by forward reasoning), you may
want to supply implicit arguments like `(f := ...)`. Always type
hyper binders explicitly even in inner lambdas if there's no
expected type.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false
@[expose] public section

noncomputable section

section
open scoped Ultra.Grow

open Ultra Param
open scoped ComplexConjugate FastInstances

variable {n : ℕ} {𝕜 : Type} [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ]
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- Probe detector after scalar projection. -/
def detector [NormedSpace 𝕜 E] (m : E →L[𝕜] ℂ)
    (χ : V n → ℂ) (k : V n) : (V n → E) →ₗ[𝕜] ℂ :=
  (probe χ k).restrictScalars 𝕜 ∘ₗ LinearMap.pi (fun x => m.toLinearMap ∘ₗ LinearMap.proj x)

theorem detector_apply [NormedSpace 𝕜 E] (m : E →L[𝕜] ℂ)
    (χ : V n → ℂ) (k : V n) (f : V n → E) :
    detector m χ k f = probe χ k (fun y ↦ m (f y)) := rfl

section Probe
variable (χ : V n → ℂ) (k : V n)

theorem probe_congr {f g : V n → ℂ} (e : ∀ y, χ y ≠ 0 → f y = g y) :
    probe χ k f = probe χ k g := by
  rw [probe_def, probe_def]
  congr 1
  funext y
  by_cases h : χ y = 0
  · rw [h, zero_mul, zero_mul]
  · rw [e y h]

theorem probe_mul (f g : V n → ℂ) :
    probe χ k (fun y ↦ f y * g y) = probe (fun y ↦ χ y * f y) k g := by
  rw [probe_def, probe_def]
  simp only [mul_assoc]

open Micro (cis) in
theorem probe_cis_mul (l : V n) (f : V n → ℂ) :
    probe χ k (fun y ↦ cis (l ⬝ᵥ y) * f y) = probe χ (k - l) f := by
  rw [probe_def, probe_def]
  congr 1
  funext y
  rw [sub_dotProduct, neg_sub, sub_eq_add_neg]
  unfold cis
  rw [Complex.ofReal_add, mul_add, Complex.exp_add]
  ac_rfl

theorem probe_conj (f : V n → ℂ) :
    probe (fun y ↦ conj (χ y)) (-k) (fun y ↦ conj (f y)) = conj (probe χ k f) := by
  rw [probe_def, probe_def]
  change _ = star _
  rw [← Micro.hintegral_star]
  congr 1
  funext y
  change _ = conj (_ * _)
  rw [neg_dotProduct, neg_neg, map_mul, map_mul]
  simp only [Micro.cis, ← Complex.exp_conj, map_mul, Complex.conj_I,
    map_neg, Complex.conj_ofReal, Complex.ofReal_neg, neg_mul_neg]

end Probe

variable [Scale] {p a b : Hy ℝ} {x k : Hy (V n)}

theorem WFMask.probe_congr {χ f g : Hy (V n → ℂ)} (h : WFMask p x χ)
    (k : Hy (V n)) (e : ∀ y : Hy (V n), Mic p x y → Ev (f y = g y)) :
    Ev (probe χ k f = probe χ k g) := by
  have v : Ev (∀ y, χ y ≠ 0 → f y = g y) :=
    ev_forall.mpr fun y ↦ ev_imp.mpr fun hy ↦ e y (h.2 y hy)
  exact v.mono fun v ↦ SmoothBranching.CPU.probe_congr _ _ v

/-! ## Found algebra -/

section

variable [NormedSpace 𝕜 E] {f g : Hy (V n → E)}

theorem foundK_iff_detector :
    FoundK 𝕜 p f x k a ↔
      ∃ m : Hy (E →L[𝕜] ℂ), ‖m‖ ≲[sub] 1 ∧ ∃ χ : Hy (V n → ℂ), WFMask p x χ ∧
        hh ^ a ≲[sub] ‖detector m χ k f‖ := Iff.rfl

namespace FoundK

theorem congr (h : FoundK 𝕜 p f x k a)
    (e : ∀ y : Hy (V n), Mic p x y → Ev (f y = g y)) :
    FoundK 𝕜 p g x k a := by
  obtain ⟨m, hm, χ, hχ, v⟩ := h
  refine ⟨m, hm, χ, hχ, v.trans (.of_ev_eq ?_)⟩
  exact (hχ.probe_congr (f := fun y ↦ m (f y)) (g := fun y ↦ m (g y)) k fun y hy ↦
    (e y hy).mono (congrArg m)).mono (congrArg _)

theorem congr_ev (h : FoundK 𝕜 p f x k a) (e : Ev (f = g)) :
    FoundK 𝕜 p g x k a :=
  h.congr fun y _ ↦ e.mono fun e ↦ congrFun e y

theorem mono (h : FoundK 𝕜 p f x k a) (ok : Scale.Ok) (e : Ev (a ≤ b)) :
    FoundK 𝕜 p f x k b :=
  let ⟨m, hm, χ, hχ, v⟩ := h
  ⟨m, hm, χ, hχ, (ok.rpow_le e).trans v⟩

theorem neg (h : FoundK 𝕜 p f x k a) :
    FoundK 𝕜 p (fun y ↦ -f y) x k a := by
  obtain ⟨m, hm, χ, hχ, v⟩ := foundK_iff_detector.mp h
  refine foundK_iff_detector.mpr ⟨m, hm, χ, hχ, ?_⟩
  change hh ^ a ≲[sub] ‖detector m χ k (-f)‖
  simp only [map_neg, norm_neg]
  exact v

theorem of_neg (h : FoundK 𝕜 p (fun y ↦ -f y) x k a) :
    FoundK 𝕜 p f x k a := by
  simpa only [neg_neg] using h.neg

private theorem lower_add {u v : Hy ℂ} {z : Hy ℝ} (h : z ≲[sub] ‖u + v‖) :
    z ≲[sub] ‖u‖ ∨ z ≲[sub] ‖v‖ := by
  ugrow [h, show Ev (‖u + v‖ ≤ ‖u‖ + ‖v‖) from .of_forall (norm_add_le _ _)]

theorem of_add (h : FoundK 𝕜 p (fun y ↦ f y + g y) x k a) :
    FoundK 𝕜 p f x k a ∨ FoundK 𝕜 p g x k a := by
  obtain ⟨m, hm, χ, hχ, v⟩ := foundK_iff_detector.mp h
  change hh ^ a ≲[sub] ‖detector m χ k (f + g)‖ at v
  simp only [map_add] at v
  rcases lower_add v with h | h
  · exact .inl (foundK_iff_detector.mpr ⟨m, hm, χ, hχ, h⟩)
  · exact .inr (foundK_iff_detector.mpr ⟨m, hm, χ, hχ, h⟩)

theorem of_sub (h : FoundK 𝕜 p (fun y ↦ f y - g y) x k a) :
    FoundK 𝕜 p f x k a ∨ FoundK 𝕜 p g x k a := by
  simp only [sub_eq_add_neg] at h
  exact h.of_add.imp_right of_neg

end FoundK

theorem not_foundK_zero (ok : Scale.Ok) :
    ¬ FoundK 𝕜 p (fun _ ↦ (0 : E)) x k a := by
  rw [foundK_iff_detector]
  rintro ⟨m, _, χ, _, v⟩
  change hh ^ a ≲[sub] ‖detector m χ k 0‖ at v
  simp only [map_zero, norm_zero] at v
  ugrow [v, ok.pos]

end

/-! ### Finite sum extraction -/

theorem exists_mem_of_sum_cost {I : Type} (ok : Scale.Ok) {s : Hy (Finset I)}
    {u : Hy (I → E)} (h : hh ^ a ≲[sub] ‖∑ i ∈ s, u i‖) (hs : s.card ≲[sub] hh ^ (-b)) :
    ∃ i : Hy I, Ev (i ∈ s) ∧ hh ^ (a + b) ≲[sub] ‖u i‖ := by
  have hs' : Ev (∑ i ∈ s, u i ≠ 0) := by
    suffices e : Ev (‖∑ i ∈ s, u i‖ ≠ 0) from e.mono norm_ne_zero_iff.mp
    ugrow [h, ok.pos]
  obtain ⟨i, e⟩ := ev_exists.mp (show Ev (∃ i ∈ s, ∀ j ∈ s, ‖u j‖ ≤ ‖u i‖) from hs'.mono fun v ↦
    s.exists_max_image _ (Finset.nonempty_iff_ne_empty.mpr (fun e ↦ v (by rw [e]; simp))))
  refine ⟨i, e.left, ?_⟩
  have w : Ev (‖∑ j ∈ s, u j‖ ≤ s.card * ‖u i‖) :=
    e.right.mono fun w ↦ by simpa using norm_sum_le_of_le s w
  ugrow [h, hs, ok.pos, w]

theorem FoundK.of_sum [NormedSpace 𝕜 E] {I : Type} {s : Hy (Finset I)}
    {f : Hy (I → V n → E)}
    (h : FoundK 𝕜 p (fun y ↦ ∑ i ∈ s, f i y) x k a)
    (ok : Scale.Ok) (hs : s.card ≲[sub] hh ^ (-b)) :
    ∃ i : Hy I, Ev (i ∈ s) ∧ FoundK 𝕜 p (f i) x k (a + b) := by
  obtain ⟨m, hm, χ, hχ, v⟩ := foundK_iff_detector.mp h
  have w : hh ^ a ≲[sub] ‖∑ i ∈ s, detector m χ k (f i)‖ := v.trans (.of_ev_eq (.of_forall (by
    intro inst
    rw [← map_sum]
    congr 2
    funext y
    exact (Finset.sum_apply ..).symm)))
  obtain ⟨i, hi, h⟩ := exists_mem_of_sum_cost ok w hs
  exact ⟨i, hi, foundK_iff_detector.mpr ⟨m, hm, χ, hχ, h⟩⟩

theorem FoundK.of_sum_small [NormedSpace 𝕜 E] {I : Type} {s : Hy (Finset I)}
    {f : Hy (I → V n → E)}
    (h : FoundK 𝕜 p (fun y ↦ ∑ i ∈ s, f i y) x k a)
    (ok : Scale.Ok) (hs : s.card ≲[sub] 1) :
    ∃ i : Hy I, Ev (i ∈ s) ∧ FoundK 𝕜 p (f i) x k a := by
  simpa only [add_zero] using h.of_sum (b := 0) ok (by simpa only [neg_zero, Real.rpow_zero])

theorem FoundK.of_fintype_sum [NormedSpace 𝕜 E] {I : Type} [Fintype I]
    {f : Hy (I → V n → E)}
    (h : FoundK 𝕜 p (fun y ↦ ∑ i, f i y) x k a)
    (ok : Scale.Ok) : ∃ i : I, FoundK 𝕜 p (f i) x k a := by
  obtain ⟨i, _, h⟩ := h.of_sum_small ok (.const _)
  have hi : Std 0 i := Std.of_mem_finite (.const Set.univ)
    (.of_forall Set.finite_univ) (.of_forall (Set.mem_univ _))
  obtain ⟨j, e⟩ := std_zero_iff.mp hi
  exact ⟨j, h.congr_ev (e.mono (congrArg f))⟩

/-! ## Projection and scalar versions -/

section

/-- If the projecting functional costs b rather than 0, subtract b from the price. -/
theorem foundK_of_probe [NormedSpace 𝕜 E] (ok : Scale.Ok)
    {m : Hy (E →L[𝕜] ℂ)} (hm : ‖m‖ ≲[sub] hh ^ b)
    {χ : Hy (V n → ℂ)} (hχ : WFMask p x χ)
    {f : Hy (V n → E)} (v : hh ^ a ≲[sub] ‖probe χ k (fun y ↦ m (f y))‖) :
    FoundK 𝕜 p f x k (a - b) := by
  let c : Hy ℂ := ↑(hh ^ (-b))
  have hc : Ev (‖c‖ = hh ^ (-b)) := by
    filter_upwards [ok.rpow_pos (-b)] with _ hp
    exact Complex.norm_real _ |>.trans (abs_of_pos hp)
  refine ⟨c • m, ?_, χ, hχ, ?_⟩
  · simp only [norm_smul]
    ugrow [ok.pos, hc, hm]
  · change _ ≲[sub] ‖probe χ k (c • (fun y ↦ m (f y)))‖
    simp only [map_smul, norm_smul]
    ugrow [ok.pos, hc, v]

variable [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] {f : Hy (V n → E)}

theorem FoundK.of_clm_cost {l : Hy (E →L[𝕜] F)}
    (h : FoundK 𝕜 p (fun y ↦ l (f y)) x k a)
    (ok : Scale.Ok) (hl : ‖l‖ ≲[sub] hh ^ b) :
    FoundK 𝕜 p f x k (a - b) := by
  obtain ⟨m, hm, χ, hχ, v⟩ := h
  have ht : ‖m.comp l‖ ≲[sub] ‖m‖ * ‖l‖ :=
    .of_le (.of_forall (norm_nonneg _)) (.of_forall (m.opNorm_comp_le l))
  exact foundK_of_probe ok (ht.trans (hm.mul_left hl)) hχ v

theorem FoundK.of_clm {l : Hy (E →L[𝕜] F)}
    (h : FoundK 𝕜 p (fun y ↦ l (f y)) x k a)
    (hl : ‖l‖ ≲[sub] 1) :
    FoundK 𝕜 p f x k a := by
  obtain ⟨m, hm, χ, hχ, v⟩ := h
  have ht : ‖m.comp l‖ ≲[sub] ‖m‖ * ‖l‖ :=
    .of_le (.of_forall (norm_nonneg _)) (.of_forall (m.opNorm_comp_le l))
  exact ⟨m.comp l, ht.trans (hm.mul_left hl), χ, hχ, v⟩

theorem FoundK.of_clm_const (l : E →L[𝕜] F)
    (h : FoundK 𝕜 p (fun y ↦ l (f y)) x k a) : FoundK 𝕜 p f x k a :=
  FoundK.of_clm (f := @f) (l := l) h (.const _)

end

omit [Scale] in
private theorem probe_scalar_linear {χ : V n → ℂ} {k : V n}
    (m : 𝕜 →L[𝕜] ℂ) (f : V n → 𝕜) :
    ‖probe χ k (fun y ↦ m (f y))‖ ≤
      ‖m‖ * ‖probe χ k (fun y ↦ algebraMap 𝕜 ℂ (f y))‖ := by
  have e : (fun y ↦ m (f y)) = m 1 • (fun y ↦ algebraMap 𝕜 ℂ (f y)) := by
    funext y
    rw [Pi.smul_apply, smul_eq_mul, mul_comm, ← Algebra.smul_def, ← map_smul, smul_eq_mul, mul_one]
  rw [e, map_smul, norm_smul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  simpa only [norm_one, mul_one] using m.le_opNorm 1

private theorem foundK_scalar_iff' {f : Hy (V n → 𝕜)} :
    FoundK 𝕜 p f x k a ↔
      ∃ χ : Hy (V n → ℂ), WFMask p x χ ∧
        hh ^ a ≲[sub] ‖probe χ k (fun y ↦ algebraMap 𝕜 ℂ (f y))‖ := by
  constructor
  · rintro ⟨m, hm, χ, hχ, v⟩
    exact ⟨χ, hχ, v.trans ((Budget.Bound.of_le (.of_forall (norm_nonneg _))
      (.of_forall (probe_scalar_linear m f))).trans (hm.mul_left .rfl))⟩
  · rintro ⟨χ, hχ, v⟩
    exact ⟨algebraMapCLM 𝕜 ℂ, .const _, χ, hχ, v⟩

theorem found_iff {f : Hy (V n → ℂ)} :
    Found p f x k a ↔
      ∃ χ : Hy (V n → ℂ), WFMask p x χ ∧ hh ^ a ≲[sub] ‖probe χ k f‖ :=
  foundK_scalar_iff'

theorem foundK_scalar_iff {f : Hy (V n → 𝕜)} :
    FoundK 𝕜 p f x k a ↔ Found p (fun y ↦ algebraMap 𝕜 ℂ (f y)) x k a :=
  foundK_scalar_iff'.trans found_iff.symm

theorem foundR_real_iff {f : Hy (V n → ℝ)} :
    FoundR p f x k a ↔ Found p (fun y ↦ (f y : ℂ)) x k a :=
  foundK_scalar_iff

theorem foundK_iff [NormedSpace 𝕜 E] {f : Hy (V n → E)} :
    FoundK 𝕜 p f x k a ↔
      ∃ m : Hy (E →L[𝕜] ℂ), ‖m‖ ≲[sub] 1 ∧ Found p (fun y ↦ m (f y)) x k a := by
  simp only [found_iff]
  rfl

theorem foundK_equiv_iff [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] {f : Hy (V n → E)}
    (l : E ≃L[𝕜] F) :
    FoundK 𝕜 p (fun y ↦ l (f y)) x k a ↔ FoundK 𝕜 p f x k a := by
  refine ⟨FoundK.of_clm_const l.toContinuousLinearMap, fun h ↦ ?_⟩
  apply FoundK.of_clm_const l.symm.toContinuousLinearMap
  change FoundK 𝕜 p (fun y ↦ l.symm (l (f y))) x k a
  simp only [ContinuousLinearEquiv.symm_apply_apply]
  exact h

theorem foundK_prod_iff [NormedSpace 𝕜 E] [NormedSpace 𝕜 F]
    {f : Hy (V n → E × F)} :
    FoundK 𝕜 p f x k a ↔
      FoundK 𝕜 p (fun y ↦ (f y).1) x k a ∨ FoundK 𝕜 p (fun y ↦ (f y).2) x k a := by
  constructor
  · intro h
    have h' : FoundK 𝕜 p (fun y ↦ ((f y).1, (0 : F)) + (0, (f y).2)) x k a :=
      h.congr_ev (.of_forall (funext fun y ↦ by simp))
    exact h'.of_add.imp (FoundK.of_clm_const (f := fun y ↦ (f y).1) (ContinuousLinearMap.inl 𝕜 E F))
      (FoundK.of_clm_const (f := fun y ↦ (f y).2) (ContinuousLinearMap.inr 𝕜 E F))
  · intro h
    exact h.elim (FoundK.of_clm_const (f := @f) (ContinuousLinearMap.fst 𝕜 E F))
      (FoundK.of_clm_const (f := @f) (ContinuousLinearMap.snd 𝕜 E F))

theorem foundK_pi_iff {I : Type} [Fintype I] {G : I → Type}
    [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace 𝕜 (G i)]
    (ok : Scale.Ok) {f : Hy (V n → (i : I) → G i)} :
    FoundK 𝕜 p f x k a ↔ ∃ i : I, FoundK 𝕜 p (fun y ↦ f y i) x k a := by
  classical
  constructor
  · intro h
    have h' : FoundK 𝕜 p (fun y ↦ ∑ i, Pi.single i (f y i)) x k a :=
      h.congr_ev (.of_forall (funext fun y ↦ (Finset.univ_sum_single _).symm))
    obtain ⟨i, hi⟩ := h'.of_fintype_sum ok
    exact ⟨i, FoundK.of_clm_const (f := fun y ↦ f y i) (ContinuousLinearMap.single 𝕜 G i) hi⟩
  · rintro ⟨i, hi⟩
    exact FoundK.of_clm_const (f := @f) (ContinuousLinearMap.proj i) hi

/-! ## Modulation -/

open Micro (cis)

theorem found_cis_smul_iff [NormedSpace ℂ E] (l : Hy (V n)) {f : Hy (V n → E)} :
    Found p (fun y ↦ cis (l ⬝ᵥ y) • f y) x k a ↔ Found p f x (k - l) a := by
  unfold Found FoundK
  simp only [map_smul, smul_eq_mul, probe_cis_mul]

theorem found_cis_mul_iff (l : Hy (V n)) {f : Hy (V n → ℂ)} :
    Found p (fun y ↦ cis (l ⬝ᵥ y) * f y) x k a ↔ Found p f x (k - l) a :=
  found_cis_smul_iff l

/-! ## Localization

These lemmas are on internal sets contained in a microscopic region.
Such sets fit in a closed ball which is still microscopic.
-/

section Localization

open Metric

def MicSet (p : Hy ℝ) (x : Hy E) (s : Hy (Set E)) :=
  ∀ y : Hy E, Ev (y ∈ s) → Mic p x y

def MicSupp (p : Hy ℝ) (x : Hy E) (f : Hy (E → F)) :=
  ∀ y : Hy E, Ev (f y ≠ 0) → Mic p x y

variable {x : Hy E}

theorem MicSupp.support {f : Hy (E → F)} (h : MicSupp p x f) :
    MicSet p x (Function.support f) := h

namespace MicSet

variable {s : Hy (Set E)}

theorem ball (h : MicSet p x s) {r : ℝ} (hr : 0 < r) :
    Ev (s ⊆ Metric.ball x r) := by
  refine ev_forall.mpr fun y ↦ ev_imp.mpr fun hy ↦ ?_
  simp only [mem_ball, dist_eq_norm]
  ugrow [(h y hy).1, hr]

omit [Scale] in
private theorem cover {s : Set E} {x : E} (h : s ⊆ Metric.ball x 1) :
    ∃ y, (y = x ∨ y ∈ s) ∧ s ⊆ closedBall x (2 * ‖y - x‖) := by
  let d := (dist · x) '' s
  have hd : BddAbove d := ⟨1, by rintro _ ⟨z, hz, rfl⟩; exact (mem_ball.mp (h hz)).le⟩
  by_cases h' : s.Nonempty ∧ 0 < sSup d
  · obtain ⟨_, ⟨y, hy, rfl⟩, e⟩ := exists_lt_of_lt_csSup
      (h'.1.image (dist · x)) (half_lt_self h'.2)
    refine ⟨y, .inr hy, fun z hz ↦ mem_closedBall.mpr ((le_csSup hd ⟨z, hz, rfl⟩).trans ?_)⟩
    rw [← dist_eq_norm, ← div_le_iff₀' (by norm_num : (0 : ℝ) < 2)]
    exact e.le
  · refine ⟨x, .inl rfl, fun z hz ↦ mem_closedBall.mpr ((le_csSup hd ⟨z, hz, rfl⟩).trans ?_)⟩
    rw [sub_self, norm_zero, mul_zero]
    exact not_lt.mp (fun hp ↦ h' ⟨⟨z, hz⟩, hp⟩)

theorem radius (h : MicSet p x s) :
    ∃ r : Hy ℝ, Ev (0 ≤ r) ∧ r ≺[Budget.level YY] 1 ∧ r ≲[sub] hh ^ p ∧
      Ev (s ⊆ closedBall x r) := by
  obtain ⟨y, hy⟩ := ev_exists.mp ((h.ball one_pos).mono cover)
  refine ⟨2 * ‖y - x‖, .of_forall (mul_nonneg (by norm_num) (norm_nonneg _)), ?_⟩
  have m : ‖y - x‖ ≺[Budget.level YY] 1 ∧ ‖y - x‖ ≲[sub] hh ^ p := by
    rcases ev_or.mp hy.left with e | e
    · have z : Ev (‖y - x‖ = 0) := e.mono fun e ↦ by rw [e, sub_self, norm_zero]
      ugrow [z]
    · exact h y e
  exact ⟨by ugrow [m.1], by ugrow [m.2], hy.right⟩

theorem of_closedBall {r : Hy ℝ}
    (hr : r ≺[Budget.level YY] 1) (hr' : r ≲[sub] hh ^ p) (e : Ev (s ⊆ closedBall x r)) :
    MicSet p x s := by
  intro y hy
  have b : Ev (‖y - x‖ ≤ r) := by
    filter_upwards [e, hy] with _ e hy
    exact dist_eq_norm y x ▸ mem_closedBall.mp (e hy)
  exact ⟨by ugrow [hr, b], by ugrow [hr', b]⟩

theorem radius_large (h : MicSet p x s) (ok : Scale.Ok) (hp : Ev (0 ≤ p)) :
    ∃ r : Hy ℝ, Ev (0 < r) ∧ r ≺[Budget.level YY] 1 ∧ r ≐[sub] hh ^ p ∧
      Ev (s ⊆ closedBall x r) := by
  obtain ⟨r, hr, hr', hr'', e⟩ := h.radius
  have le : Ev (hh ^ p ≤ 1) := by
    filter_upwards [ok.pos, ok.lt_one, hp] with _ h₀ h₁ hp
    exact Real.rpow_le_one h₀.le h₁.le hp
  refine ⟨r + hh ^ p / L, ?_, ?_, ?_, ?_⟩
  · ugrow [hr, ok.pos, ok.L_pos]
  · ugrow [hr', ok.pos, le, ok.one_strict_L]
  · ugrow [hr'', ok.L_sub, hr, ok.pos, ok.L_pos]
  · filter_upwards [e, ok.rpow_pos p, ok.L_pos] with _ e hp hl
    exact e.trans (closedBall_subset_closedBall (le_add_of_nonneg_right (div_nonneg hp.le hl.le)))

theorem closure (h : MicSet p x s) : MicSet p x (closure s) := by
  obtain ⟨r, _, hr, hr', e⟩ := h.radius
  exact of_closedBall hr hr' (e.mono fun e ↦ closure_minimal e isClosed_closedBall)

end MicSet

theorem MicSupp.tsupport {f : Hy (E → F)} (h : MicSupp p x f) :
    MicSet p x (tsupport f) :=
  h.support.closure

theorem MicSupp.zero_nhds {f : Hy (E → F)} (h : MicSupp p x f) {y : Hy E} (hy : ¬ Mic p x y) :
    Ev (f =ᶠ[nhds y] 0) := by
  simp only [← notMem_tsupport_iff_eventuallyEq]
  exact ev_not.mpr (mt (h.tsupport y) hy)

theorem MicSupp.hasCompactSupport [ProperSpace E] {f : Hy (E → F)} (h : MicSupp p x f) :
    Ev (HasCompactSupport f) :=
  (h.support.ball one_pos).mono fun e ↦ .of_support_subset_isCompact
    (isCompact_closedBall _ _) (e.trans ball_subset_closedBall)

theorem WFMask.micSupp {x : Hy (V n)} {χ : Hy (V n → ℂ)} (h : WFMask p x χ) :
    MicSupp p x χ := h.2

end Localization

/-! ## Microscopic integrals -/

open MeasureTheory

section

open Metric

variable [NormedSpace ℝ E]

omit [Scale] in
private theorem integral_bound_witness {f : V n → E} {x : V n} {r : ℝ} (hr : 0 ≤ r)
    (e : Function.support f ⊆ closedBall x r) :
    ∃ y ∈ closedBall x r, ‖∫ z, f z‖ ≤ 2 * ‖f y‖ * (2 * r) ^ n := by
  let s := closedBall x r
  have h0 : 0 ≤ (2 * r) ^ n := by positivity
  have v : volume s = ENNReal.ofReal ((2 * r) ^ n) := by
    simpa only [Fintype.card_fin] using Real.volume_pi_closedBall x hr
  have vx : x ∈ s := mem_closedBall_self hr
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := s)
    (fun y hy ↦ not_ne_iff.mp (mt (@e y) hy))]
  rcases h0.eq_or_lt with h0 | hp
  · have m : volume s = 0 := by rw [v, ← h0, ENNReal.ofReal_zero]
    exact ⟨x, vx, by rw [Measure.restrict_eq_zero.mpr m, integral_zero_measure,
      norm_zero, ← h0, mul_zero]⟩
  let B := ‖∫ z in s, f z‖
  rcases (norm_nonneg (∫ z in s, f z)).eq_or_lt with h | h
  · exact ⟨x, vx, h ▸ mul_nonneg (by positivity) h0⟩
  by_contra! w
  have b : B ≤ (B / 2 / (2 * r) ^ n) * volume.real s := by
    apply norm_setIntegral_le_of_norm_le_const (by rw [v]; exact ENNReal.ofReal_lt_top)
    intro y hy
    rw [le_div_iff₀ hp, le_div_iff₀' (by norm_num), ← mul_assoc]
    exact (w y hy).le
  rw [measureReal_def, v, ENNReal.toReal_ofReal h0, div_mul_cancel₀ _ hp.ne'] at b
  exact not_le.mpr (half_lt_self h) b

variable {f : Hy (V n → E)}

/-- Integral estimate with a point witness. -/
theorem MicSupp.integral_witness (h : MicSupp p x f) (ok : Scale.Ok) :
    ∃ y : Hy (V n), Mic p x y ∧ ‖∫ z, f z‖ ≲[sub] ‖f y‖ * hh ^ ((n : ℝ) * p) := by
  obtain ⟨r, hr, hr', hr'', e⟩ := h.support.radius
  obtain ⟨y, hy⟩ := ev_exists.mp ((hr.and e).mono fun h ↦ integral_bound_witness h.1 h.2)
  refine ⟨y, MicSet.of_closedBall (s := closedBall x r) hr' hr''
    (.of_forall (fun h ↦ h)) y hy.left, ?_⟩
  have w : (2 * r) ^ n ≲[sub] hh ^ ((n : ℝ) * p) :=
    ((show 2 * r ≲[sub] hh ^ p from (.mul_left (.const _) hr'')).pow n).trans
      (.of_ev_eq (ok.pos.mono fun hp ↦ by rw [mul_comm, Real.rpow_mul_natCast hp.le]))
  ugrow [hy.right, w]

theorem MicSupp.integral_bound (h : MicSupp p x f) (ok : Scale.Ok)
    (v : ∀ y : Hy (V n), Mic p x y → ‖f y‖ ≲[sub] hh ^ a) :
    ‖∫ z, f z‖ ≲[sub] hh ^ (a + n * p) := by
  obtain ⟨y, hy, e⟩ := h.integral_witness ok
  ugrow [e, ok.pos, v y hy]

end

/-! ## Genuine integral and prices -/

/-- Local continuity near a packet. -/
abbrev MicCont (p : Hy ℝ) (f : Hy (E → F)) (x : Hy E) :=
  ∀ y : Hy E, Mic p x y → Ev (ContinuousAt f y)

/-- Local continuity and polynomial growth near a packet. -/
def MicMod (p : Hy ℝ) (f : Hy (E → F)) (x : Hy E) :=
  MicCont p f x ∧ ∀ y : Hy E, Mic p x y → ‖f y‖ ≲[powb] 1

/-- Smooth symbol of frequency exponent `q` near a packet, at some polynomial cost. -/
def MicTyped [NormedSpace ℝ E] [NormedSpace ℝ F] (p q : Hy ℝ) (f : Hy (E → F)) (x : Hy E) :=
  ∃ b : Hy ℝ, Std YY b ∧ ∀ y : Hy E, Mic p x y → Typed q b f y

omit [NormedAlgebra 𝕜 ℂ] in
theorem MicCont.clm_comp [NormedSpace 𝕜 E] [NormedSpace 𝕜 F]
    {f : Hy (V n → E)} (hf : MicCont p f x) (l : Hy (E →L[𝕜] F)) :
    MicCont p (fun y ↦ l (f y)) x :=
  fun y hy ↦ (hf y hy).mono (fun e ↦ l.continuous.continuousAt.comp e)

namespace WFMask

variable {χ f : Hy (V n → ℂ)}

theorem continuous (h : WFMask p x χ) : Ev (Continuous χ) := by
  simp only [continuous_iff_continuousAt]
  exact ev_forall.mpr fun y ↦ (h.1 y 0 (.const _)).1.mono (fun e ↦ e.continuousAt)

theorem hasCompactSupport (h : WFMask p x χ) : Ev (HasCompactSupport χ) :=
  h.micSupp.hasCompactSupport

theorem bound (h : WFMask p x χ) (y : Hy (V n)) :
    ‖χ y‖ ≲[sub] 1 := by
  simpa using (h.1 y 0 (.const _)).2 0 (.of_forall le_rfl)

theorem continuous_mul (h : WFMask p x χ) (hf : MicCont p f x) :
    Ev (Continuous fun y ↦ χ y * f y) := by
  simp only [continuous_iff_continuousAt]
  apply ev_forall.mpr
  intro y
  by_cases hy : Mic p x y
  · filter_upwards [h.continuous, hf y hy] with _ hc hf
    exact hc.continuousAt.mul hf
  · filter_upwards [h.micSupp.zero_nhds hy] with _ z
    apply (continuousAt_const (y := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [z] with w hw
    exact (congrArg (· * f w) hw).trans (zero_mul _)

theorem integrable (h : WFMask p x χ) (hf : MicCont p f x) (k : Hy (V n)) :
    Ev (Integrable (fun y ↦ cis (-(k ⬝ᵥ y)) * (χ y * f y))) := by
  filter_upwards [h.continuous_mul hf, h.hasCompactSupport] with _ hc hs
  have e : Continuous fun y ↦ cis (-(k ⬝ᵥ y)) :=
    (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.dotProduct continuous_id).neg)).cexp
  exact (e.mul hc).integrable_of_hasCompactSupport hs.mul_right.mul_left

theorem probe_eq_ft (h : WFMask p x χ) (hf : MicCont p f x) (k : Hy (V n)) :
    Ev (probe χ k f = Micro.ft (fun y ↦ χ y * f y) k) := by
  filter_upwards [h.integrable hf k] with _ hk
  rw [probe_def]
  exact Micro.hintegral_eq volume hk

theorem probe_eq_integral (h : WFMask p x χ) (hf : MicCont p f x) (k : Hy (V n)) :
    Ev (probe χ k f = ∫ y, cis (-(k ⬝ᵥ y)) * (χ y * f y)) :=
  h.probe_eq_ft hf k

theorem probe_witness (h : WFMask p x χ) (ok : Scale.Ok) (hf : MicCont p f x) (k : Hy (V n)) :
    ∃ y : Hy (V n), Mic p x y ∧ ‖probe χ k f‖ ≲[sub] ‖f y‖ * hh ^ ((n : ℝ) * p) := by
  let g : Hy (V n → ℂ) := fun y ↦ cis (-(k ⬝ᵥ y)) * (χ y * f y)
  have hs : MicSupp p x g := by
    intro y hy
    apply h.2
    filter_upwards [hy] with _ hy
    exact left_ne_zero_of_mul (right_ne_zero_of_mul hy)
  obtain ⟨y, hy, e⟩ := hs.integral_witness ok
  refine ⟨y, hy, ?_⟩
  calc
    ‖probe χ k f‖ ≲[sub] ‖∫ z, g z‖ := .of_ev_eq ((h.probe_eq_integral hf k).mono (congrArg _))
    _ ≲[sub] ‖g y‖ * hh ^ ((n : ℝ) * p) := e
    _ ≲[sub] _ := by
      refine Budget.Bound.mul ?_ .rfl
      simp only [g, norm_mul]
      have u (z : ℝ) : ‖cis z‖ = 1 := by
        rw [Micro.cis, mul_comm, Complex.norm_exp_ofReal_mul_I]
      simp only [u, one_mul]
      exact (h.bound y).mul_left .rfl

theorem probe_bound (h : WFMask p x χ) (ok : Scale.Ok) (hf : MicCont p f x)
    (v : ∀ y : Hy (V n), Mic p x y → ‖f y‖ ≲[sub] hh ^ a)
    (k : Hy (V n)) :
    ‖probe χ k f‖ ≲[sub] hh ^ (a + n * p) := by
  obtain ⟨y, hy, e⟩ := h.probe_witness ok hf k
  ugrow [e, v y hy, ok.pos]

theorem detector_witness [NormedSpace 𝕜 E] {f : Hy (V n → E)}
    (h : WFMask p x χ) (ok : Scale.Ok) (hf : MicCont p f x)
    {m : Hy (E →L[𝕜] ℂ)} (hm : ‖m‖ ≲[sub] 1) (k : Hy (V n)) :
    ∃ y : Hy (V n), Mic p x y ∧ ‖detector m χ k f‖ ≲[sub] ‖f y‖ * hh ^ ((n : ℝ) * p) := by
  obtain ⟨y, hy, e⟩ := h.probe_witness ok (hf.clm_comp m) k
  refine ⟨y, hy, e.trans (.mul ?_ .rfl)⟩
  exact (Budget.Bound.of_le (.of_forall (norm_nonneg _))
    (.of_forall (m.le_opNorm _))).trans (hm.mul_left .rfl)

theorem detector_bound [NormedSpace 𝕜 E] {f : Hy (V n → E)}
    (h : WFMask p x χ) (ok : Scale.Ok) (hf : MicCont p f x)
    (v : ∀ y : Hy (V n), Mic p x y → ‖f y‖ ≲[sub] hh ^ a)
    {m : Hy (E →L[𝕜] ℂ)} (hm : ‖m‖ ≲[sub] 1) (k : Hy (V n)) :
    ‖detector m χ k f‖ ≲[sub] hh ^ (a + n * p) := by
  obtain ⟨y, hy, e⟩ := h.detector_witness ok hf hm k
  ugrow [e, v y hy, ok.pos]

end WFMask

theorem found_iff_ft {f : Hy (V n → ℂ)} (hf : MicCont p f x) :
    Found p f x k a ↔ ∃ χ : Hy (V n → ℂ), WFMask p x χ ∧
      hh ^ a ≲[sub] ‖Micro.ft (fun y ↦ χ y * f y) k‖ := by
  rw [found_iff]
  refine exists_congr fun χ ↦ and_congr_right fun h ↦ ?_
  have e := h.probe_eq_ft hf k
  exact ⟨fun v ↦ v.trans (.of_ev_eq (e.mono (congrArg _))),
    fun v ↦ v.trans (.of_ev_eq (e.mono fun e ↦ congrArg _ e.symm))⟩

namespace FoundK

variable [NormedSpace 𝕜 E] {f g : Hy (V n → E)}

/-- From a packet to a point value, earning the volume factor. -/
theorem value (h : FoundK 𝕜 p f x k a) (ok : Scale.Ok) (hf : MicCont p f x) :
    ∃ y : Hy (V n), Mic p x y ∧ hh ^ (a - n * p) ≲[sub] ‖f y‖ := by
  obtain ⟨m, hm, χ, hχ, v⟩ := foundK_iff_detector.mp h
  obtain ⟨y, hy, e⟩ := hχ.detector_witness ok hf hm k
  exact ⟨y, hy, by ugrow [v.trans e, ok.pos]⟩

theorem price (h : FoundK 𝕜 p f x k a) (ok : Scale.Ok)
    (hp : Std YY p) (ha : Std YY a) (hb : Std YY b) (hf : MicCont p f x)
    (v : ∀ y : Hy (V n), Mic p x y → ‖f y‖ ≲[sub] hh ^ b) :
    Ev (b + n * p ≤ a) := by
  obtain ⟨m, hm, χ, hχ, e⟩ := foundK_iff_detector.mp h
  exact (ok.rpow_le_rpow ha (by ustd [hp, hb])).mp
    (e.trans (hχ.detector_bound ok hf v hm k))

/-- Stability under smaller pointwise errors. -/
theorem approx (h : FoundK 𝕜 p f x k a) (ok : Scale.Ok)
    (hc : MicCont p (fun y ↦ f y - g y) x)
    (v : ∀ y : Hy (V n), Mic p x y → ‖f y - g y‖ ≺[sub] hh ^ (a - n * p)) :
    FoundK 𝕜 p g x k a := by
  have t : FoundK 𝕜 p (fun y ↦ (f y - g y) + g y) x k a :=
    h.congr_ev (.of_forall (funext fun _ ↦ (sub_add_cancel _ _).symm))
  rcases t.of_add with t | t
  · obtain ⟨y, hy, e⟩ := t.value ok hc
    exact (v y hy e).elim
  · exact t

theorem of_tiny (h : FoundK 𝕜 p f x k a) (ok : Scale.Ok)
    (hp : Std YY p) (ha : Std YY a) (hf : MicCont p f x) (hg : MicCont p g x)
    (v : ∀ y : Hy (V n), Mic p x y → ‖f y - g y‖ ≺[powb] 1) :
    FoundK 𝕜 p g x k a := by
  refine h.approx ok (fun y hy ↦ ((hf y hy).and (hg y hy)).mono fun t ↦ t.1.sub t.2)
    (fun y hy e ↦ v y hy ?_)
  exact (ok.powb_rpow (by ustd [hp, ha])).2.trans (e.mono sub_le_powb)

end FoundK

/-! ## Signs -/

theorem WFMask.conj {χ : Hy (V n → ℂ)} (h : WFMask p x χ) :
    WFMask p x (fun y ↦ conj (χ y)) := by
  constructor
  · intro y j hj
    obtain ⟨hc, hb⟩ := h.1 y j hj
    refine ⟨hc.mono fun e ↦ Complex.conjCLE.contDiff.contDiffAt.comp _ e, ?_⟩
    intro i hi
    exact (Budget.Bound.of_ev_eq (.of_forall
      (Complex.conjLIE.norm_iteratedFDeriv_comp_left ..))).trans (hb i hi)
  · intro y hy
    apply h.2
    simpa using hy

theorem FoundK.conj {f : Hy (V n → ℂ)} (h : Found p f x k a) :
    Found p (fun y ↦ conj (f y)) x (-k) a := by
  obtain ⟨χ, hχ, v⟩ := found_iff.mp h
  refine found_iff.mpr ⟨_, hχ.conj, ?_⟩
  simpa only [probe_conj, Complex.norm_conj]

theorem found_conj_iff {f : Hy (V n → ℂ)} :
    Found p (fun y ↦ conj (f y)) x k a ↔ Found p f x (-k) a :=
  ⟨fun h ↦ by simpa using h.conj, fun h ↦ by simpa using h.conj⟩

theorem FoundK.neg_freq [NormedSpace ℝ E] {f : Hy (V n → E)} (h : FoundR p f x k a) :
    FoundR p f x (-k) a := by
  obtain ⟨m, hm, h⟩ := foundK_iff.mp h
  let l := Complex.conjCLE.toContinuousLinearMap
  refine foundK_iff.mpr ⟨l.comp m, ?_, h.conj⟩
  exact (Budget.Bound.of_le (.of_forall (norm_nonneg _))
    (.of_forall (l.opNorm_comp_le m))).trans ((Budget.Bound.const _).mul_left hm)

theorem FoundK.of_smul_cost [NormedSpace 𝕜 E]
    {c : Hy 𝕜} {f : Hy (V n → E)}
    (h : FoundK 𝕜 p (fun y ↦ c • f y) x k a)
    (ok : Scale.Ok) (hc : ‖c‖ ≲[sub] hh ^ b) :
    FoundK 𝕜 p f x k (a - b) := by
  obtain ⟨m, hm, χ, hχ, h⟩ := foundK_iff_detector.mp h
  change hh ^ a ≲[sub] ‖detector m χ k (c • f)‖ at h
  simp only [map_smul, norm_smul] at h
  exact foundK_iff_detector.mpr ⟨m, hm, χ, hχ, by ugrow [ok.pos, h, hc]⟩

theorem FoundK.of_smul [NormedSpace 𝕜 E]
    {c : Hy 𝕜} {f : Hy (V n → E)}
    (h : FoundK 𝕜 p (fun y ↦ c • f y) x k a)
    (hc : ‖c‖ ≲[sub] 1) :
    FoundK 𝕜 p f x k a := by
  obtain ⟨m, hm, χ, hχ, h⟩ := foundK_iff_detector.mp h
  change hh ^ a ≲[sub] ‖detector m χ k (c • f)‖ at h
  simp only [map_smul, norm_smul] at h
  exact foundK_iff_detector.mpr ⟨m, hm, χ, hχ, h.trans (hc.mul_left .rfl)⟩

theorem FoundK.real_proj [NormedSpace ℝ E] {f : Hy (V n → E)}
    (h : FoundR p f x k a) :
    ∃ l : Hy (E →L[ℝ] ℝ), ‖l‖ ≲[sub] 1 ∧ FoundR p (fun y ↦ l (f y)) x k a := by
  obtain ⟨m, hm, h⟩ := foundK_iff.mp h
  have norml (l : ℂ →L[ℝ] ℝ) : ‖l.comp m‖ ≲[sub] 1 :=
    (Budget.Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall (l.opNorm_comp_le m))).trans
      ((Budget.Bound.const _).mul_left hm)
  have h' : Found p (fun y ↦ ((m (f y)).re : ℂ) + Complex.I • ((m (f y)).im : ℂ)) x k a :=
    h.congr_ev (.of_forall (funext fun _ ↦ by
      rw [smul_eq_mul, mul_comm, Complex.re_add_im]))
  rcases h'.of_add with h | h
  · exact ⟨_, norml Complex.reCLM, foundR_real_iff.mpr h⟩
  · exact ⟨_, norml Complex.imCLM, foundR_real_iff.mpr (h.of_smul (.const _))⟩

section

variable [NormedSpace ℝ E] [NormedSpace ℂ E]
    {f : Hy (V n → E)}

theorem FoundK.foundR (h : Found p f x k a) : FoundR p f x k a := by
  obtain ⟨m, hm, h⟩ := foundK_iff.mp h
  refine foundK_iff.mpr ⟨m.restrictScalars ℝ, ?_, h⟩
  simpa only [ContinuousLinearMap.norm_restrictScalars]

/-- Packets detected by real-linear projections: symmetrization in frequency. -/
theorem foundR_iff :
    FoundR p f x k a ↔ Found p f x k a ∨ Found p f x (-k) a := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨l, hl, h⟩ := h.real_proj
    let m : Hy (E →L[ℂ] ℂ) := StrongDual.extendRCLike l
    have hm : ‖m‖ ≲[sub] 1 :=
      (Budget.Bound.of_ev_eq (.of_forall (StrongDual.norm_extendRCLike l))).trans hl
    have h' : Found p
        (fun y ↦ (2 : ℂ)⁻¹ • (m (f y) + (starRingEnd ℂ) (m (f y)))) x k a := by
      refine (foundR_real_iff.mp h).congr_ev (.of_forall ?_)
      intro inst
      funext y
      have e : (m (f y)).re = l (f y) := StrongDual.re_extendRCLike_apply (𝕜 := ℂ) l _
      rw [← e, Complex.re_eq_add_conj, div_eq_inv_mul, smul_eq_mul]
    rcases (h'.of_smul (.const _)).of_add with h | h
    · exact .inl (foundK_iff.mpr ⟨m, hm, h⟩)
    · exact .inr (foundK_iff.mpr ⟨m, hm, found_conj_iff.mp h⟩)
  · rcases h with h | h
    · exact h.foundR
    · simpa only [neg_neg] using h.foundR.neg_freq

end

end

/-! ## Higher analysis contract -/

open Ultra Param
open scoped ContDiff FastInstances

class FocusTheory : Prop where
  /-- Multiply a mask locally by a bounded symbol at the same width. -/
  mul_typed [Scale] {n : ℕ}
    {p : Hy ℝ} {x : Hy (V n)} {χ f : Hy (V n → ℂ)}
    (h : WFMask p x χ) (ok : Scale.Ok) (sp : Std YY p) (hp : Ev (0 ≤ p))
    (hf : ∀ y : Hy (V n), Mic p x y → Typed p 0 f y) :
    WFMask p x (fun y ↦ χ y * f y)

  recenter [Scale] {n : ℕ}
    {p : Hy ℝ} {x y : Hy (V n)} {χ : Hy (V n → ℂ)}
    (h : WFMask p x χ) (e : Mic p x y) : WFMask p y χ

  /-- An arbitrarily generous plateau still of the same width. -/
  plateau [Scale] {n : ℕ}
    {p : Hy ℝ} {x : Hy (V n)} {s : Hy (Set (V n))}
    (h : MicSet p x s) (ok : Scale.Ok) (sp : Std YY p) (hp : Ev (0 ≤ p)) :
    ∃ χ : Hy (V n → ℂ), WFMask p x χ ∧ Ev (ContDiff ℝ ∞ χ) ∧
      Ev (∀ y ∈ s, χ =ᶠ[nhds y] (fun _ ↦ 1))

  /-- Frequencies can shift at no price within packet uncertainty.
  No smoothness required on the field. -/
  shift [Scale] {n : ℕ} {𝕜 : Type} [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ]
    {E : Type} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {p a : Hy ℝ} {x k l : Hy (V n)} {f : Hy (V n → E)}
    (h : FoundK 𝕜 p f x k a) (ok : Scale.Ok) (sp : Std YY p) (hp : Ev (0 ≤ p))
    (e : ‖l - k‖ ≲[sub] hh ^ (-p)) :
    FoundK 𝕜 p f x l a

  /-- Pass through (possibly high-order) differentiation, paying the
  appropriate packet frequency factor per derivative. -/
  of_pds [Scale] {n : ℕ} {𝕜 : Type} [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ]
    {E : Type} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E]
    {p a w : Hy ℝ} {x k : Hy (V n)} {l : Hy (List (Fin n))} {f : Hy (V n → E)}
    (h : FoundK 𝕜 p (pds l f) x k a)
    (ok : Scale.Ok) (sp : Std YY p) (hp : Ev (0 ≤ p)) (sl : Std YY l.length)
    (hf : ∀ y : Hy (V n), Mic p x y → Ev (ContDiffAt ℝ l.length f y))
    (hw : Ev (p ≤ w)) (hk : ‖k‖ ≲[sub] hh ^ (-w)) :
    FoundK 𝕜 p f x k (a + l.length * w)

  /-- Finite-order decay. If derivatives through order `j` have symbol bounds,
  pay the frequency gap that many times. -/
  decay [Scale] {n : ℕ} {𝕜 : Type} [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ]
    {E : Type} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E]
    {p a q b w : Hy ℝ} {x k : Hy (V n)} {j : Hy ℕ} {f : Hy (V n → E)}
    (h : FoundK 𝕜 p f x k a)
    (ok : Scale.Ok) (sp : Std YY p) (hp : Ev (0 ≤ p)) (sa : Std YY a)
    (sq : Std YY q) (sb : Std YY b) (sj : Std YY j)
    (hf : ∀ y : Hy (V n), Mic p x y → Jet j q b f y)
    (sw : Std YY w) (hk : hh ^ (-w) ≲[sub] ‖k‖ + 1) :
    Ev (b + n * p + j * (w - max p q) ≤ a)

  /-- Regularity forces an upper frequency bound. -/
  freq [Scale] {n : ℕ} {𝕜 : Type} [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ]
    {E : Type} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E]
    {p a q : Hy ℝ} {x k : Hy (V n)} {f : Hy (V n → E)}
    (h : FoundK 𝕜 p f x k a)
    (ok : Scale.Ok) (sp : Std YY p) (hp : Ev (0 ≤ p)) (sa : Std YY a)
    (sq : Std YY q) (hf : MicTyped p q f x) :
    ‖k‖ ≲[sub] hh ^ (-(max p q))

  /-- Conversely, sharp symbol bounds follow from weaker symbol bounds,
  a value bound and frequency control. -/
  typed_of_foundK [Scale] {n : ℕ} (𝕜 : Type) [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ]
    {E : Type} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E]
    {p q b r : Hy ℝ} {x : Hy (V n)} {f : Hy (V n → E)}
    (ok : Scale.Ok) (sp : Std YY p) (hp : Ev (0 ≤ p))
    (sq : Std YY q) (sb : Std YY b) (sr : Std YY r) (hr : Ev (p ≤ r))
    (hf : MicTyped p q f x)
    (v : ∀ y : Hy (V n), Mic p x y → ‖f y‖ ≲[sub] hh ^ b)
    (h : ∀ (k : Hy (V n)) (a : Hy ℝ), Std YY a → FoundK 𝕜 p f x k a →
      ‖k‖ ≲[sub] hh ^ (-r)) :
    Typed r b f x

  /-- Value-to-frequency inversion. -/
  exists_foundK [Scale] {n : ℕ} (𝕜 : Type) [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ]
    {E : Type} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E]
    {p q a : Hy ℝ} {x : Hy (V n)} {f : Hy (V n → E)}
    (ok : Scale.Ok) (sp : Std YY p) (hp : Ev (0 ≤ p)) (sa : Std YY a)
    (sq : Std YY q) (hf : MicTyped p q f x)
    (v : hh ^ a ≲[sub] ‖f x‖) :
    ∃ k : Hy (V n), FoundK 𝕜 p f x k (a + n * max p q)

  /-- Bilinear rule. The left factor has symbol bounds; the right factor
  need only be continuous with moderate growth. Split the frequency
  *exactly*, and split the price with dimension charge. -/
  of_bilinear [Scale] {n : ℕ} {𝕜 : Type} [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ]
    {E : Type} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E]
    {F : Type} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {G : Type} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    [FiniteDimensional 𝕜 E]
    {p q a : Hy ℝ} {x k : Hy (V n)}
    {B : Hy (E →L[𝕜] F →L[𝕜] G)} {f : Hy (V n → E)} {g : Hy (V n → F)}
    (h : FoundK 𝕜 p (fun y ↦ B (f y) (g y)) x k a)
    (ok : Scale.Ok) (sp : Std YY p) (hp : Ev (0 ≤ p)) (sa : Std YY a)
    (sq : Std YY q) (hf : MicTyped p q f x) (hg : MicMod p g x)
    (hB : ‖B‖ ≲[sub] 1) :
    ∃ (l : Hy (V n)) (c : Hy ℝ), Std YY c ∧ FoundK 𝕜 p f x l c ∧
      FoundK 𝕜 p g x (k - l) (a + n * max p q - c)

  /-- Pass to a finer packet by moving center and paying volume. -/
  finer [Scale] {n : ℕ} {𝕜 : Type} [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ]
    {E : Type} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {p q a : Hy ℝ} {x k : Hy (V n)} {f : Hy (V n → E)}
    (h : FoundK 𝕜 p f x k a)
    (ok : Scale.Ok) (sp : Std YY p) (hp : Ev (0 ≤ p))
    (sq : Std YY q) (hq : Ev (p ≤ q)) (hf : MicCont p f x) :
    ∃ y : Hy (V n), Mic p x y ∧ FoundK 𝕜 q f y k (a + n * (q - p))

  /-- Pass to a coarser packet by moving frequency. -/
  coarser [Scale] {n : ℕ} {𝕜 : Type} [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ]
    {E : Type} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {p q a : Hy ℝ} {x k : Hy (V n)} {f : Hy (V n → E)}
    (h : FoundK 𝕜 p f x k a)
    (ok : Scale.Ok) (sp : Std YY p) (sa : Std YY a)
    (sq : Std YY q) (hq : Ev (0 ≤ q)) (hp : Ev (q ≤ p))
    (hf : MicMod q f x) :
    ∃ l : Hy (V n), ‖l - k‖ ≲[sub] hh ^ (-p) ∧ FoundK 𝕜 q f x l a

  /-- Passing through arbitrary continuous composition (including slice
  or coordinate map). Returned second packet is a **signed** phase even
  for real fields: it has the frequency with no sign ambiguity. -/
  of_comp [Scale] {n : ℕ} {𝕜 : Type} [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ]
    {E : Type} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E]
    {m : ℕ} {p r q a : Hy ℝ} {x k : Hy (V n)} {z : Hy (V m)}
    {φ : Hy (V n → V m)} {f : Hy (V m → E)}
    (h : FoundK 𝕜 p (fun y ↦ f (φ y)) x k a)
    (ok : Scale.Ok) (sp : Std YY p) (hp : Ev (0 ≤ p)) (sa : Std YY a)
    (sr : Std YY r) (hr : Ev (0 ≤ r)) (sq : Std YY q)
    (hf : MicTyped r q f z) (hc : MicCont p φ x)
    (hφ : ∀ y : Hy (V n), Mic p x y → Mic r z (φ y)) :
    ∃ (l : Hy (V m)) (c : Hy ℝ), Std YY c ∧ FoundK 𝕜 r f z l c ∧
      Found p (fun y ↦ Micro.cis (l ⬝ᵥ φ y)) x k (a + m * max r q - c)

  /-- Finite synthesis in a fixed size ball, with any frequency cutoff
  enclosing the symbol scale. -/
  synthesis_global [Scale] {n : ℕ}
    {q b : Hy ℝ} {x : Hy (V n)} {f : Hy (V n → ℂ)}
    (ok : Scale.Ok) (sq : Std YY q) (hq : Ev (0 ≤ q)) (sb : Std YY b)
    (hf : ∀ z : Hy (V n), Typed q b f z)
    (hsupp : Ev (Function.support f ⊆ Metric.closedBall x (1 / 4)))
    {s : Hy (Finset (Micro.Λ n))}
    (hs : ∀ j : Hy (Micro.Λ n), ‖Micro.freq j‖ ≲[sub] hh ^ (-q) → Ev (j ∈ s))
    {y : Hy (V n)} (hy : Ev (‖y - x‖ ≤ 1 / 3)) :
    ‖f y - ∑ j ∈ s, Micro.ft f (Micro.freq j) * Micro.osc j y‖ ≺[powb] 1

  /-- Local finite synthesis with any frequency cutoff enclosing
  the effective support. (Lattice is the unit-periodic one.) -/
  synthesis [Scale] {n : ℕ}
    {p q : Hy ℝ} {x : Hy (V n)} {χ f : Hy (V n → ℂ)}
    (h : WFMask p x χ)
    (ok : Scale.Ok) (sp : Std YY p) (hp : Ev (0 ≤ p))
    (sq : Std YY q) (hf : MicTyped p q f x)
    {s : Hy (Finset (Micro.Λ n))}
    (hs : ∀ j : Hy (Micro.Λ n), ‖Micro.freq j‖ ≲[sub] hh ^ (-(max p q)) → Ev (j ∈ s))
    {y : Hy (V n)} (hy : Ev (‖y - x‖ ≤ 1 / 3)) :
    ‖χ y * f y - ∑ j ∈ s, probe χ (Micro.freq j) f * Micro.osc j y‖ ≺[powb] 1

  /-- Synthesis using only effective frequencies, with sharp count. -/
  synthesis_sharp [Scale] {n : ℕ}
    {p q : Hy ℝ} {x : Hy (V n)} {χ f : Hy (V n → ℂ)}
    (h : WFMask p x χ)
    (ok : Scale.Ok) (sp : Std YY p) (hp : Ev (0 ≤ p))
    (sq : Std YY q) (hf : MicTyped p q f x) :
    ∃ s : Hy (Finset (Micro.Λ n)), s.card ≲[sub] hh ^ (-(n * max p q)) ∧
      (∀ j : Hy (Micro.Λ n), Ev (j ∈ s) → ‖Micro.freq j‖ ≲[sub] hh ^ (-(max p q))) ∧
      (∀ y : Hy (V n), Ev (‖y - x‖ ≤ 1 / 3) →
        ‖χ y * f y - ∑ j ∈ s, probe χ (Micro.freq j) f * Micro.osc j y‖ ≺[powb] 1)

  /-- Replace a mask by an everywhere-smooth mask. -/
  exists_smooth [Scale] {n : ℕ}
    {p : Hy ℝ} {x : Hy (V n)} {χ : Hy (V n → ℂ)}
    (h : WFMask p x χ)
    (ok : Scale.Ok) (sp : Std YY p) (hp : Ev (0 ≤ p)) :
    ∃ ψ : Hy (V n → ℂ), WFMask p x ψ ∧ Ev (ContDiff ℝ ∞ ψ) ∧
      ∀ y : Hy (V n), ‖ψ y - χ y‖ ≺[powb] 1

  /-- Demand an everywhere-smooth mask witnessing the detection. -/
  smooth_witness [Scale] {n : ℕ} {𝕜 : Type} [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ]
    {E : Type} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {p a : Hy ℝ} {x k : Hy (V n)} {f : Hy (V n → E)}
    (h : FoundK 𝕜 p f x k a)
    (ok : Scale.Ok) (sp : Std YY p) (hp : Ev (0 ≤ p)) (sa : Std YY a)
    (hf : MicMod p f x) :
    ∃ m : Hy (E →L[𝕜] ℂ), ‖m‖ ≲[sub] 1 ∧
      ∃ χ : Hy (V n → ℂ), WFMask p x χ ∧ Ev (ContDiff ℝ ∞ χ) ∧
        hh ^ a ≲[sub] ‖probe χ k (fun y ↦ m (f y))‖

namespace FoundK
export FocusTheory (shift of_pds decay freq of_bilinear finer coarser of_comp smooth_witness)
end FoundK

namespace WFMask
export FocusTheory (mul_typed recenter synthesis synthesis_sharp exists_smooth)
end WFMask

namespace MicSet
export FocusTheory (plateau)
end MicSet

export FocusTheory (typed_of_foundK exists_foundK synthesis_global)

/-! ## Some variants -/

variable [Scale] {n : ℕ} {p q a b : Hy ℝ} {x y k : Hy (V n)}
variable {𝕜 : Type} [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ]
variable {E F G : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]

theorem MicTyped.cont [NormedSpace ℝ E] {f : Hy (V n → E)} (h : MicTyped p q f x) :
    MicCont p f x :=
  let ⟨_, _, hf⟩ := h
  fun y hy ↦ (hf y hy 0 (.const _)).1.mono (fun h ↦ h.continuousAt)

theorem MicTyped.mod [NormedSpace ℝ E] {f : Hy (V n → E)}
    (h : MicTyped p q f x) (ok : Scale.Ok) : MicMod p f x := by
  refine ⟨h.cont, fun y hy ↦ ?_⟩
  obtain ⟨b, sb, hf⟩ := h
  refine ok.moderate_iff.mpr ⟨b, sb, ?_⟩
  simpa using (hf y hy 0 (.const _)).2 0 (.of_forall le_rfl)

variable [FocusTheory]

theorem WFMask.mul {χ ψ : Hy (V n → ℂ)}
    (h : WFMask p x χ) (ok : Scale.Ok) (sp : Std YY p) (hp : Ev (0 ≤ p))
    (g : WFMask p x ψ) :
    WFMask p x (fun y ↦ χ y * ψ y) :=
  h.mul_typed ok sp hp (fun y _ ↦ g.1 y)

namespace FoundK

variable [NormedSpace 𝕜 E] {f : Hy (V n → E)}

theorem recenter (h : FoundK 𝕜 p f x k a) (e : Mic p x y) :
    FoundK 𝕜 p f y k a :=
  let ⟨m, hm, χ, hχ, v⟩ := h
  ⟨m, hm, χ, hχ.recenter e, v⟩

theorem of_pd [NormedSpace ℝ E]
    {w : Hy ℝ} {i : Hy (Fin n)}
    (h : FoundK 𝕜 p (pd i f) x k a)
    (ok : Scale.Ok) (sp : Std YY p) (hp : Ev (0 ≤ p))
    (hf : ∀ y : Hy (V n), Mic p x y → Ev (ContDiffAt ℝ 1 f y))
    (hw : Ev (p ≤ w)) (hk : ‖k‖ ≲[sub] hh ^ (-w)) :
    FoundK 𝕜 p f x k (a + w) := by
  change FoundK 𝕜 p (pds [i] f) x k a at h
  simpa using h.of_pds ok sp hp (.const 1) (by simpa using hf) hw hk

theorem of_smul_fun {g : Hy (V n → 𝕜)}
    (h : FoundK 𝕜 p (fun y ↦ g y • f y) x k a)
    (ok : Scale.Ok) (sp : Std YY p) (hp : Ev (0 ≤ p)) (sa : Std YY a)
    (sq : Std YY q) (hg : MicTyped p q g x) (hf : MicMod p f x) :
    ∃ (l : Hy (V n)) (c : Hy ℝ), Std YY c ∧ FoundK 𝕜 p g x l c ∧
      FoundK 𝕜 p f x (k - l) (a + n * max p q - c) :=
  of_bilinear (B := ContinuousLinearMap.lsmul 𝕜 𝕜) h ok sp hp sa sq hg hf (.const _)

theorem of_mul {g₁ g₂ : Hy (V n → 𝕜)}
    (h : FoundK 𝕜 p (fun y ↦ g₁ y * g₂ y) x k a)
    (ok : Scale.Ok) (sp : Std YY p) (hp : Ev (0 ≤ p)) (sa : Std YY a)
    (sq : Std YY q) (h₁ : MicTyped p q g₁ x) (h₂ : MicMod p g₂ x) :
    ∃ (l : Hy (V n)) (c : Hy ℝ), Std YY c ∧ FoundK 𝕜 p g₁ x l c ∧
      FoundK 𝕜 p g₂ x (k - l) (a + n * max p q - c) :=
  of_smul_fun h ok sp hp sa sq h₁ h₂

/-- If the left factor obeys symbol estimates at the packet scale,
there is no frequency or dimension charge for it. -/
theorem of_bilinear_right [NormedSpace ℝ E] [FiniteDimensional 𝕜 E]
    [NormedSpace 𝕜 F] [NormedSpace 𝕜 G]
    {B : Hy (E →L[𝕜] F →L[𝕜] G)} {g : Hy (V n → F)}
    (h : FoundK 𝕜 p (fun y ↦ B (f y) (g y)) x k a)
    (ok : Scale.Ok) (sp : Std YY p) (hp : Ev (0 ≤ p)) (sa : Std YY a)
    (sb : Std YY b) (hf : ∀ y : Hy (V n), Mic p x y → Typed p b f y)
    (hg : MicMod p g x)
    (hB : ‖B‖ ≲[sub] 1) :
    FoundK 𝕜 p g x k (a - b) := by
  have t : MicTyped p p f x := ⟨b, sb, hf⟩
  obtain ⟨l, c, sc, lf, rg⟩ := h.of_bilinear ok sp hp sa sp t hg hB
  have freq := lf.freq ok sp hp sc sp t
  have le : Ev (b + n * p ≤ c) := by
    refine lf.price ok sp sc sb t.cont (fun y hy ↦ ?_)
    simpa using (hf y hy 0 (.const _)).2 0 (.of_forall le_rfl)
  simp only [max_self] at rg freq
  refine (rg.shift ok sp hp (l := @k) ?_).mono ok ?_
  · simpa using freq
  · filter_upwards [le] with _ e
    rw [add_sub_assoc, sub_eq_add_neg a]
    exact add_le_add_right ((sub_le_iff_le_add).mpr (by rwa [neg_add_eq_sub, le_sub_iff_add_le'])) _

theorem smooth_scalar_witness {g : Hy (V n → ℂ)} (h : Found p g x k a)
    (ok : Scale.Ok) (sp : Std YY p) (hp : Ev (0 ≤ p)) (sa : Std YY a)
    (hg : MicMod p g x) :
    ∃ χ : Hy (V n → ℂ), WFMask p x χ ∧ Ev (ContDiff ℝ ∞ χ) ∧
      hh ^ a ≲[sub] ‖probe χ k g‖ := by
  obtain ⟨m, hm, χ, hχ, hs, v⟩ := h.smooth_witness ok sp hp sa hg
  exact ⟨χ, hχ, hs, v.trans ((Budget.Bound.of_le (.of_forall (norm_nonneg _))
    (.of_forall (probe_scalar_linear m g))).trans (hm.mul_left .rfl))⟩

end FoundK

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
