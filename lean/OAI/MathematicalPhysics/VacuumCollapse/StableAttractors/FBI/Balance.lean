module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FBI.FifthPurifyEnergyDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FIO.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDivide
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcIntegralPD
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDot
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Two-point FBI calculus

Pair two FBI transforms under a phase-space integral; allow amplitude
to also depend on both physical points. Exact rules for
commuting semiclassical derivatives through a pairing and reducing
the amplitude to diagonal plus lower order remainder.

Part of the proof of `Energy.balance` (`Energy`).
The first sections here are for scalar fields on spacetime and amplitudes
`C((x,κ),(y',y))`; in particular `liftA` restricts dependence to
phase (x,κ). Main identities for the pairing `J`:

* `J_lift` relates it to pairing FBI transforms.
* `comm` is the principal commutator identity.
* `remove_diff` takes derivatives off the fields.
* `reduce` replaces C by its diagonal (y'=y=x) plus an exact remainder.

Starting at “System expansion”, we assemble the commutator
calculation. The two outputs are `Quality.source` (exact pairing) and
`Quality.target` (diagonal energy form), using the same template
`expansion`. This arrangement makes it easy to compare them term by term,
using `remove_diff`, `reduce` and estimates, in `Energy`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FBI.Balance

set_option autoImplicit false
open scoped Accelerate FastAdditive

section
open MeasureTheory
open scoped ComplexConjugate
open Complex (I)
variable {d : ℕ}

abbrev Phase := Ray.Phase
abbrev Y (d : ℕ) := X d × X d
abbrev W (d : ℕ) := Phase d × Y d
abbrev Amp (d : ℕ) := W d → ℂ
abbrev Field (d : ℕ) := X d → ℂ

/-- Kernel product; slots are (phase, left, right). -/
def K (r : ℝ) (w : W d) : ℂ :=
  conj (kernel r w.1 w.2.1) * kernel r w.1 w.2.2

def density (r : ℝ) (u v : Field d) (C : Amp d) (w : W d) : ℂ :=
  K r w * C w * conj (u w.2.1) * v w.2.2

/-- Integral over phase and both physical slots. Use arbitrary linear extension
from integrable functions, purely to streamline intermediate algebra. -/
def J (r : ℝ) (u v : Field d) : Amp d →ₗ[ℂ] ℂ where
  toFun C := FIO.integralLin volume (density r u v C)
  map_add' C T := by
    rw [← map_add]
    congr 1
    funext w; simp [density, mul_add, add_mul]
  map_smul' a C := by
    rw [RingHom.id_apply, ← map_smul]
    congr 1
    funext w; simp [density, mul_left_comm, mul_assoc]

lemma J_eq (r : ℝ) (u v : Field d) (C : Amp d) :
    J r u v C = FIO.integralLin volume (density r u v C) := rfl

section
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

structure CS (n : ℕ) (f : E → F) : Prop where
  cd : ContDiff ℝ n f
  compact : HasCompactSupport f

variable {n : ℕ} {f g : E → F}

lemma CS.lower (hf : CS n f) {m : ℕ} (h : m ≤ n) : CS m f :=
  ⟨hf.cd.of_le (by exact_mod_cast h), hf.compact⟩

lemma CS.pd {ι : Type} [Axes E ι] (hf : CS (n+1) f) (i : ι) :
    CS n (pd i f) :=
  ⟨(hf.cd.fderiv_right (by simp)).clm_apply contDiff_const, hf.compact.fderiv_apply ℝ _⟩

lemma CS.int [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [IsFiniteMeasureOnCompacts μ] (hf : CS n f) : Integrable f μ :=
  hf.cd.continuous.integrable_of_hasCompactSupport hf.compact

lemma CS.post (h : CS n f) (L : F →L[ℝ] G) : CS n (L ∘ f) :=
  ⟨L.contDiff.comp h.cd, h.compact.comp_left L.map_zero⟩

lemma CS.plus (h : CS n f) (h' : CS n g) : CS n (f+g) :=
  ⟨h.cd.add h'.cd, h.compact.add h'.compact⟩

lemma CS.sum {κ : Type} [Fintype κ] {f : κ → E → F} (h : ∀ i, CS n (f i)) :
    CS n (∑ i, f i) :=
  Finset.sum_induction _ _ (fun _ _ => CS.plus) ⟨contDiff_const, HasCompactSupport.zero⟩
    fun i _ => h i

lemma CS.smul {f : E → ℂ} (h : CS n f) (b : ℂ) : CS n (b • f) :=
  ⟨contDiff_const.smul h.cd, h.compact.smul_left⟩

end

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure]
    {ι : Type} [Axes E ι]

lemma CS.ibp {f : E → ℂ} (hf : CS 1 f) (i : ι) :
    FIO.integralLin μ (StableAttractors.pd i f) = 0 := by
  rw [FIO.integralLin_eq (hf.pd i).int]
  exact integral_pd_zero_of_compact hf.compact (fun _ => hf.cd.contDiffAt) i

end

/-- Compact phase support (uniform in the two physical points). -/
structure Nice (n : ℕ) (C : Amp d) : Prop where
  cd : ContDiff ℝ n C
  cp : ∃ S : Set (Phase d), IsCompact S ∧ Function.support C ⊆ Prod.fst ⁻¹' S

variable {n : ℕ} {C : Amp d} {u v : Field d} {r : ℝ}

lemma conj_cd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {f : E → ℂ} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun x => conj (f x)) :=
  Complex.conjCLE.contDiff.comp hf

lemma kernel_pair_cd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → Phase d} {g : E → X d}
    (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (fun x => kernel r (f x) (g x)) := by
  unfold kernel dotProduct
  simp_rw [← Complex.ofRealCLM_apply]
  fun_prop

lemma K_cd : ContDiff ℝ n (K r : Amp d) := by
  refine ContDiff.mul (conj_cd ?_) ?_
  · exact kernel_pair_cd contDiff_fst (by fun_prop)
  · exact kernel_pair_cd contDiff_fst (by fun_prop)

lemma Nice.density (h : Nice n C) (hu : CS n u) (hv : CS n v) :
    CS n (density r u v C) := by
  refine ⟨((K_cd.mul h.cd).mul (conj_cd
    (hu.cd.comp (contDiff_fst.comp contDiff_snd)))).mul
    (hv.cd.comp (contDiff_snd.comp contDiff_snd)), ?_⟩
  obtain ⟨S, hS, hC⟩ := h.cp
  refine HasCompactSupport.of_support_subset_isCompact
    (hS.prod (hu.compact.prod hv.compact)) ?_
  intro w hw
  simp only [Function.mem_support, Balance.density, ne_eq, mul_eq_zero, map_eq_zero,
    not_or] at hw
  exact ⟨hC hw.1.1.2, subset_closure hw.1.2, subset_closure hw.2⟩

/-! ## First derivatives of the paired kernel -/

section derivative
open Extensions

/-- Single-kernel log derivative divided by r. -/
def logSlope (z Z : Phase d) (x X' : X d) : ℂ :=
  let η := x - z.1
  let η' := X' - Z.1;
  -((η ⬝ᵥ η' : ℝ) + I * ↑(Z.2 ⬝ᵥ η + z.2 ⬝ᵥ η'))

private lemma kernel_deriv {z : ℝ → Phase d} {z' : Phase d} {x : ℝ → X d}
    {x' : X d} {t : ℝ} (hz : HasDerivAt z z' t) (hx : HasDerivAt x x' t) :
    HasDerivAt (fun t => kernel r (z t) (x t))
      (kernel r (z t) (x t) * (r * logSlope (z t) z' (x t) x')) t := by
  have h := hx.sub hz.fst_val
  have ha := (h.dotProd h).ofReal_comp
  have hb := (hz.snd_val.dotProd h).ofReal_comp
  refine ((((ha.div_const 2).add (hb.const_mul I)).const_mul (-↑r)).cexp).congr_deriv ?_
  congr 1
  dsimp only [logSlope, Pi.sub_apply]
  rw [dotProduct_comm (x' - z'.1)]
  push_cast
  ring

private lemma conj_deriv {f : ℝ → ℂ} {f' : ℂ} {t}
    (h : HasDerivAt f f' t) : HasDerivAt (fun t => conj (f t)) (conj f') t :=
  Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t h

abbrev Id2 (d : ℕ) := Fin d ⊕ Fin d

private def logGrad (p : W d) : Id2 d ⊕ Id2 d → ℂ :=
  let l := p.2.1 - p.1.1
  let r := p.2.2 - p.1.1
  let κ := p.1.2
  fun
    | .inl (.inl i) => l i + (r i : ℂ)
    | .inl (.inr i) => I * (l i - (r i : ℂ))
    | .inr (.inl i) => I * κ i - l i
    | .inr (.inr i) => -(I * κ i) - r i

private lemma logGrad_eq (p : W d) (i : Id2 d ⊕ Id2 d) :
    let a := axis (W d) i
    conj (logSlope p.1 a.1 p.2.1 a.2.1) + logSlope p.1 a.1 p.2.2 a.2.2 =
      logGrad p i := by
  rcases i with ((i | i) | (i | i)) <;>
    simp only [logSlope, logGrad, axis_inl, axis_inr, axis_pi, Prod.fst_zero, Prod.snd_zero,
      sub_self, sub_zero, zero_sub, dotProduct_zero, zero_dotProduct, dotProduct_single,
      single_dotProduct, dotProduct_neg, mul_one, one_mul, zero_add, add_zero,
      Complex.ofReal_zero, Complex.ofReal_neg, map_neg, map_add, map_mul, map_zero,
      Complex.conj_I, Complex.conj_ofReal] <;> ring

private lemma pd_density (i : Id2 d ⊕ Id2 d)
    (hu : CS 1 u) (hv : CS 1 v) (hc : Nice 1 C) (p : W d) :
    pd i (density r u v C) p =
      K r p * (
        (↑r * logGrad p i * C p + pd i C p) * conj (u p.2.1) * v p.2.2 +
        C p * conj (fderiv ℝ u p.2.1 (axis (W d) i).2.1) * v p.2.2 +
        C p * conj (u p.2.1) * fderiv ℝ v p.2.2 (axis (W d) i).2.2) := by
  let a := axis (W d) i
  refine ((hc.density (r := r) hu hv).cd.differentiable (by simp) p).along_line a |>.unique ?_
  have hw := hasDerivAt_affine p a 0
  have hk := (conj_deriv (kernel_deriv (r := r) hw.fst_val hw.snd_val.fst_val)).mul
    (kernel_deriv (r := r) hw.fst_val hw.snd_val.snd_val)
  have hu' := (hu.cd.differentiable (by simp) _).along_path hw.snd_val.fst_val rfl
  have hv' := (hv.cd.differentiable (by simp) _).along_path hw.snd_val.snd_val rfl
  have hc' := (hc.cd.differentiable (by simp) _).along_path hw rfl
  refine (((hk.mul hc').mul (conj_deriv hu')).mul hv').congr_deriv ?_
  rw [← logGrad_eq]
  simp only [map_mul, Complex.conj_ofReal, Pi.mul_apply, zero_smul, add_zero, K, pd, a]
  ring

end derivative

/-! ## Integration-by-parts rules

Applying the particular complex phase derivative `phaseL` to the product
of kernels singles out one of the two physical points: it multiplies
by `r * eta`, where `eta` measures that point's displacement from
the phase center. Thus by parts we can replace displacement by a
phase derivative of the amplitude, with gain. Combining with physical
integration by parts, the semiclassical derivative on a field acts like
frequency multiplication plus an explicit correction (`remove_diff`).
-/

/-- First-order phase derivative selecting one site (left/right). -/
def phaseL (i : Id2 d) (C : Amp d) : Amp d :=
  match i with
  | .inl k => (2⁻¹ : ℂ) • (pd (.inl (.inl k)) C - I • pd (.inl (.inr k)) C)
  | .inr k => (2⁻¹ : ℂ) • (pd (.inl (.inl k)) C + I • pd (.inl (.inr k)) C)

-- The instance search tree for volume of a nested product is large.

set_option synthInstance.maxSize 512 in
lemma W_haar : Measure.IsAddHaarMeasure (volume : Measure (W d)) := by
  rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
  infer_instance

attribute [local instance] W_haar

lemma phaseL_zero (i : Id2 d) (hf : CS 1 C) :
    FIO.integralLin volume (phaseL i C) = 0 := by
  cases i <;> simp [phaseL, hf.ibp (μ := volume)]

def eta (i : Id2 d) (w : W d) : ℂ :=
  match i with
  | .inl k => (w.2.1 - w.1.1) k
  | .inr k => (w.2.2 - w.1.1) k

lemma phaseL_density (i : Id2 d) (hu : CS 1 u) (hv : CS 1 v) (hc : Nice 1 C) :
    phaseL i (density r u v C) = density r u v ((r : ℂ) • (eta i * C) + phaseL i C) := by
  funext w
  cases i <;> simp only [phaseL, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    pd_density _ hu hv hc, density, logGrad, axis_inl, Prod.fst_zero, map_zero, mul_zero,
    zero_mul, add_zero, Prod.snd_zero, axis_inr, smul_eq_mul, Pi.mul_apply, eta]
  all_goals grind only [Complex.I_sq]

lemma moment (i : Id2 d) (hu : CS 1 u) (hv : CS 1 v) (hc : Nice 1 C) :
    (r : ℂ) * J r u v (eta i * C) = -J r u v (phaseL i C) := by
  rw [eq_neg_iff_add_eq_zero, ← smul_eq_mul, ← map_smul, ← map_add, J_eq,
    ← phaseL_density i hu hv hc]
  exact phaseL_zero i (hc.density hu hv)

abbrev Slot (d : ℕ) := Option (Fin d)

/-- Scalar semiclassical differentiation. -/
def diff (r : ℝ) : Slot d → Field d → Field d
  | none, f => f
  | some i, f => (-I * (r : ℂ)⁻¹) • pd i f

def freqAmp (i : Slot d) : Amp d := fun w => freq i w.1.2

def raiseL : Slot d → Amp d → Amp d
  | none, _ => 0
  | some i, C => (-I) • (pd (.inr (.inl i)) C + phaseL (.inl i) C)

def raiseR : Slot d → Amp d → Amp d
  | none, _ => 0
  | some i, C => I • (pd (.inr (.inr i)) C + phaseL (.inr i) C)

section transfer
variable (hu : CS 1 u) (hv : CS 1 v) (hc : Nice 1 C) (hr : 0 < r)
include hu hv hc

private lemma transfer {f g : Amp d} (i : Id2 d) (c : ℂ)
    (he : f - g = c • (pd (.inr i) (density r u v C) + phaseL i (density r u v C))) :
    FIO.integralLin volume f = FIO.integralLin volume g := by
  rw [← sub_eq_zero, ← map_sub, he, map_smul, map_add,
    (hc.density hu hv).ibp, phaseL_zero _ (hc.density hu hv), add_zero, smul_zero]

include hr

/-- Remove a derivative on either field: it acts like frequency multiplication,
plus an explicit first-order correction on the amplitude. Indeed, on the density,
a signed (i/r) times the sum of physical derivative and corresponding `phaseL`
gives exactly the difference of the desired integrands. -/
lemma remove_diff (i : Slot d) :
    J r (diff r i u) v C = J r u v (freqAmp i * C + (r : ℂ)⁻¹ • raiseL i C) ∧
    J r u (diff r i v) C = J r u v (freqAmp i * C + (r : ℂ)⁻¹ • raiseR i C) := by
  cases i with
  | none =>
    have h : freqAmp (none : Slot d) = 1 := funext fun _ => Complex.ofReal_one
    simp [h, diff, raiseL, raiseR]
  | some i =>
    have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have hk : (r : ℂ)⁻¹ * r * I^2 = -1 := by rw [inv_mul_cancel₀ hr', one_mul, Complex.I_sq]
    simp only [J_eq]
    refine ⟨transfer (r := r) hu hv hc (.inl i) (I * (r : ℂ)⁻¹) ?_,
            transfer (r := r) hu hv hc (.inr i) (-I * (r : ℂ)⁻¹) ?_⟩
    all_goals
      rw [phaseL_density _ hu hv hc]
      funext w
      rw [Pi.smul_apply, Pi.add_apply, pd_density _ hu hv hc]
      simp only [diff, raiseL, raiseR, density, logGrad, eta, freqAmp, freq, pd, Pi.sub_apply,
        Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, map_neg, map_mul, map_inv₀,
        Complex.conj_I, Complex.conj_ofReal, axis_inr, axis_inl, map_zero]
      linear_combination
        -(w.1.2 i : ℂ) * K r w * C w * conj (u w.2.1) * v w.2.2 * hk

end transfer

/-- Multiplier as a diagonal (phase-only) amplitude. -/
def liftA (A : Phase d → ℂ) : Amp d := fun w => A w.1

lemma CS.lift {A : Phase d → ℂ} (h : CS n A) : Nice n (liftA A) :=
  ⟨h.cd.comp contDiff_fst, _, h.compact, fun _ hw => subset_closure hw⟩

lemma pd_lift {A : Phase d → ℂ} (h : CS 1 A) (i : Id2 d ⊕ Id2 d) :
    pd i (liftA A) = i.elim (fun j => liftA (pd j A)) (fun _ => 0) := by
  funext w
  have he := pd_of i ((h.cd.differentiable (by simp) _).hasFDerivAt.comp w hasFDerivAt_fst)
  change pd i (liftA A) w = _ at he
  rw [he]
  cases i <;> simp [liftA, pd]

def dx (i : Slot d) (A : Phase d → ℂ) : Phase d → ℂ :=
  i.elim 0 (fun j => pd (.inl j) A)

/-- Commuting D through J with diagonal amplitude A. The two correction
operators differ by i times the phase-position derivative. -/
lemma comm_diff (hr : 0 < r) (hu : CS 1 u) (hv : CS 1 v)
    {A : Phase d → ℂ} (h : CS 1 A) (i : Slot d) :
    -I * r * (J r u (diff r i v) (liftA A) - J r (diff r i u) v (liftA A)) =
      J r u v (liftA (dx i A)) := by
  obtain ⟨hl, hr'⟩ := remove_diff hu hv h.lift hr i
  rw [hl, hr',
    ← map_sub, add_sub_add_left_eq_sub, ← smul_sub,
    ← smul_eq_mul, ← map_smul, smul_smul, mul_assoc, mul_inv_cancel₀, mul_one]
  · congr 1
    cases i with
    | none =>
      rw [raiseL, raiseR, sub_self, smul_zero]
      rfl
    | some i =>
      simp only [raiseL, raiseR, phaseL, pd_lift h]
      funext w
      simp only [dx, liftA, Sum.elim_inr, Sum.elim_inl, zero_add, Pi.smul_apply, Pi.add_apply,
        smul_eq_mul, Pi.sub_apply, Option.elim_some]
      linear_combination -pd (.inl i) A w.1 * Complex.I_sq
  · exact_mod_cast hr.ne'

/-! ## Diagonal reduction -/

section mean
variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]

/-- Mean derivative as in `slopeMap`, taking components before
integration to make symbol estimates cleaner. -/
def mean (i : ι) (f : E → ℂ) (p : E × E) : ℂ :=
  ∫ t in (0 : ℝ)..1, pd i f (p.1 + t • (p.2-p.1))

variable {f : E → ℂ}

lemma mean_self (i : ι) (f : E → ℂ) (x : E) :
    mean i f (x, x) = pd i f x := by simp [mean]

lemma mean_slope (hf : ContDiff ℝ 1 f) (p : E × E) (i : ι) :
    mean i f p = slopeMap f (p.1, p.2-p.1) (axis E i) := by
  rw [slopeMap_def, ContinuousLinearMap.intervalIntegral_apply]
  · rfl
  · exact ((hf.continuous_fderiv one_ne_zero).comp' (by fun_prop)).intervalIntegrable _ _

lemma mean_cd (hf : ContDiff ℝ 2 f) (i : ι) :
    ContDiff ℝ 1 (mean i f) := by
  rw [funext (fun p => mean_slope (hf.of_le (by decide)) p i)]
  have hc : ContDiff ℝ 1 (slopeMap f) := contDiff_slopeMap (k := 1) hf
  exact (hc.comp (by fun_prop : ContDiff ℝ 1
    (fun p : E × E => (p.1, p.2-p.1)))).clm_apply contDiff_const

lemma mean_ftc [Fintype ι] (hf : ContDiff ℝ 1 f) (x y : E) :
    f y - f x = ∑ i : ι, Axes.coord i (y-x) • mean i f (x, y) := by
  simp_rw [mean_slope hf, ← map_smul, ← map_sum, Axes.expansion]
  simpa using (slopeMap_apply (x := x) (u := y-x) fun _ _ => hf.contDiffAt).symm

end mean

def diag (z : Phase d) : W d := (z, z.1, z.1)

def slope (C : Amp d) (i : Id2 d) : Amp d :=
  fun w => mean (Sum.inr i) C (diag w.1, w)

/-- Remainder after subtracting the diagonal. Lower order because the
factor 1/r more than pays for two derivatives. -/
def lower (r : ℝ) (C : Amp d) : Amp d :=
  (r : ℂ)⁻¹ • -(∑ i : Id2 d, phaseL i (slope C i))

/-- Exact first-order Taylor with displacement converted into amplitude gain. -/
lemma reduce (hr : 0 < r) (hu : CS 1 u) (hv : CS 1 v)
    (hc : ContDiff ℝ 1 C) (hs : ∀ i, Nice 1 (slope C i)) :
    J r u v C = J r u v (liftA (C ∘ diag)) + J r u v (lower r C) := by
  have he : C - liftA (C ∘ diag) = ∑ i, eta i * slope C i := by
    funext w
    change C w - C (diag _) = _
    rw [mean_ftc hc, Fintype.sum_sum_type, Finset.sum_apply]
    rw [Finset.sum_eq_zero, zero_add]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.real_smul]
      cases i <;> rfl
    · intro i _
      change Axes.coord i (w.1 - w.1) • _ = _
      simp
  rw [add_comm, ← sub_eq_iff_eq_add, ← map_sub, he]
  rw [lower, ← Finset.sum_neg_distrib, Finset.smul_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, map_neg, ← moment i hu hv (hs i), inv_mul_cancel_left₀]
  exact_mod_cast hr.ne'

/-! ## Commutator

Compute the skew part for a divergence-form term: moving the
derivatives gives phase-position derivatives of the multiplier.
Moving the coefficient yields a difference at the two physical points;
this becomes phase-frequency derivative times average coefficient gradient.
The result (`comm`) is exactly in the format we will use: at most one
semiclassical derivative per slot.
-/

def pair (A : Phase d → ℂ) (a : Y d → ℂ) : Amp d :=
  fun w => A w.1 * a w.2

variable {A : Phase d → ℂ}

lemma CS.pair (h : CS n A) {a : Y d → ℂ} (ha : ContDiff ℝ n a) :
    Nice n (pair A a) := by
  refine ⟨(h.cd.comp contDiff_fst).mul (ha.comp contDiff_snd),
    _, h.compact, fun w hw => subset_closure ?_⟩
  exact left_ne_zero_of_mul hw

lemma pair_moment (hu : CS 1 u) (hv : CS 1 v)
    (h : CS 1 A) {a : Y d → ℂ} (ha : ContDiff ℝ 1 a)
    (k : Fin d) :
    -I * r * J r u v ((eta (.inr k) - eta (.inl k)) * pair A a) =
    J r u v (pair (-pd (.inr k) A) a) := by
  have hc := h.pair (n := 1) ha
  have hp : pd (.inl (.inr k)) (pair A a) = pair (pd (.inr k) A) a := by
    funext w
    rcases w with ⟨z, y⟩
    rw [pd_inl _ (hc.cd.differentiable (by simp) _)]
    dsimp only [Balance.pair]
    rw [pd_mul _ (h.cd.differentiable (by simp) _) (differentiableAt_const _),
      pd_const]
    simp
  -- Pure frequency derivative selects displacement difference.
  rw [← smul_eq_mul, ← map_smul, ← sub_eq_zero, ← map_sub, J_eq]
  convert (hc.density (r := r) hu hv).ibp (μ := volume) (.inl (.inr k)) using 2
  funext w
  rw [pd_density _ hu hv hc, hp]
  simp only [density, eta, pair, logGrad, axis_inl, axis_inr, Prod.fst_zero, map_zero,
    Prod.snd_zero, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
  ring

lemma mul_right (a : Field d) :
    J r u (a * v) (liftA A) = J r u v (pair A (a ∘ Prod.snd)) := by
  simp only [J_eq]
  congr 1
  funext w
  simp [density, pair, liftA, mul_assoc, mul_left_comm]

lemma mul_left (a : Field d) :
    J r (star a * u) v (liftA A) = J r u v (pair A (a ∘ Prod.fst)) := by
  simp only [J_eq]
  congr 1
  funext w
  simp [density, pair, liftA, mul_assoc, mul_left_comm]

lemma comm_mul (hu : CS 1 u) (hv : CS 1 v)
    (h : CS 1 A) {a : Field d} (ha : ContDiff ℝ 2 a) :
    -I * r * (J r u (a*v) (liftA A) - J r (star a * u) v (liftA A)) =
      ∑ k, J r u v (pair (-pd (.inr k) A) (mean k a)) := by
  have he : pair A (a ∘ Prod.snd) - pair A (a ∘ Prod.fst) =
      ∑ k, (eta (.inr k) - eta (.inl k)) * pair A (mean k a) := by
    funext w
    simp only [Pi.sub_apply, pair, Function.comp_apply, Finset.sum_apply, Pi.mul_apply, eta]
    rw [← mul_sub, mean_ftc (ha.of_le (by decide)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.real_smul]
    change _ * ((↑((w.2.2-w.2.1) i) : ℂ) * _) = _
    simp [mul_left_comm]
  rw [mul_right, mul_left, ← map_sub, he, map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => pair_moment hu hv h (mean_cd ha k) k

lemma CS.differentiate (hu : CS (n+1) u) (r : ℝ) (i : Slot d) :
    CS n (diff r i u) := by
  cases i with
  | none => exact hu.lower (by omega)
  | some i => exact (hu.pd i).smul _

lemma CS.mul_left {a : Field d} (hu : CS n u) (ha : ContDiff ℝ n a) :
    CS n (a*u) := ⟨ha.mul hu.cd, hu.compact.mul_left⟩

lemma comm (hr : 0 < r) (hu : CS 2 u) (hv : CS 2 v)
    (h : CS 1 A) {a : Field d} (ha : ContDiff ℝ 2 a) (hs : star a = a) (i j : Slot d) :
    -I * r * (J r u (diff r i (a * diff r j v)) (liftA A) -
      J r (diff r j (a * diff r i u)) v (liftA A)) =
    J r u (diff r j v) (pair (dx i A) (a ∘ Prod.snd)) +
    (∑ k, J r (diff r i u) (diff r j v) (pair (-pd (.inr k) A) (mean k a))) +
    J r (diff r i u) v (pair (dx j A) (a ∘ Prod.fst)) := by
  have hu1 := hu.differentiate r i
  have hv1 := hv.differentiate r j
  have ha1 : ContDiff ℝ (1 : ℕ) a := ha.of_le (by decide)
  rw [← mul_right a, ← mul_left a, ← comm_mul hu1 hv1 h ha, hs,
    ← comm_diff hr (hu.lower (by decide)) (hv1.mul_left ha1) h,
    ← comm_diff hr (hu1.mul_left ha1) (hv.lower (by decide)) h]
  ring

/-! ## Diagonal pairing -/

/-- Diagonal amplitudes correspond exactly to pairing windowed fields. -/
lemma J_lift (r : ℝ) (hu : CS 0 u) (hv : CS 0 v) (h : CS 0 A) :
    let f := fun z => A z * (conj (window r u z) * window r v z)
    Integrable f ∧ J r u v (liftA A) = ∫ z, f z := by
  have he (z) : A z * (conj (window r u z) * window r v z) =
      ∫ y, density r u v (liftA A) (z, y) := by
    unfold window
    rw [← integral_conj, ← integral_prod_mul, ← integral_const_mul]
    rw [← Measure.volume_eq_prod]
    congr 1
    funext y
    simp [density, K, liftA, mul_assoc, mul_left_comm]
  simp only [he]
  have hi := (h.lift.density (r := r) hu hv).int (μ := volume)
  rw [J_eq, FIO.integralLin_eq hi]
  rw [Measure.volume_eq_prod] at hi ⊢
  exact ⟨hi.integral_prod_left, integral_prod _ hi⟩

lemma J_swap (hu : CS 0 u) (hv : CS 0 v) (h : CS 0 A) (ha : ∀ z, conj (A z) = A z) :
    J r u v (liftA A) = conj (J r v u (liftA A)) := by
  rw [(J_lift r hu hv h).2, (J_lift r hv hu h).2, ← integral_conj]
  congr 1
  funext z
  simp [ha, mul_comm]

def rightLinear (r : ℝ) (u : Field d) (C : Amp d) : Field d →ₗ[ℂ] ℂ where
  toFun v := J r u v C
  map_add' v w := by
    simp only [J_eq, ← map_add]
    congr 1
    funext z
    simp [density, mul_add]
  map_smul' a v := by
    rw [RingHom.id_apply]
    simp only [J_eq, ← map_smul]
    congr 1
    funext z
    simp [density, mul_assoc, mul_left_comm]

end

/-! ## System expansion

The same finite list of terms handles both sides of the energy
identity: sum over `J` on differentiated fields, versus replace by
frequency multiplication on the diagonal, also dropping potential.
-/

open MeasureTheory
open scoped ComplexConjugate Matrix Matrix.Norms.Elementwise
open Complex (I)
variable {d : ℕ} {ι : Type}

/-- Rule for evaluating a term (pair of components, differentiated once on
each side or less, with amplitude). See `exactEval`, `diagEval`. -/
abbrev Eval (d : ℕ) (ι : Type) := ι → ι → Slot d → Slot d → Amp d → ℂ
abbrev Mult (d : ℕ) (ι : Type) := Phase d → Matrix ι ι ℝ

/-- Template for one principal term: take RHS of `comm`. -/
def princ (ev : Eval d ι) (A : Phase d → ℂ) (α β : ι)
    (i j : Slot d) (a : Field d) : ℂ :=
  ev α β none j (pair (dx i A) (a ∘ Prod.snd)) +
  (∑ k, ev α β i j (pair (-pd (.inr k) A) (mean k a))) +
  ev α β i none (pair (dx j A) (a ∘ Prod.fst))

/-- Template for one lower term: no commutator. -/
def low (ev : Eval d ι) (A : Phase d → ℂ) (α β : ι)
    (i : Slot d) (a : Field d) : ℂ :=
  ev α β none i (pair A (a ∘ Prod.snd))

def entry {E : Type} (M : E → Matrix ι ι ℝ) (α β : ι) (x : E) : ℂ := M x α β

def coeA (P : Op d ι) (i j : Slot d) : Field d := fun x => P.a i j x

variable [Fintype ι]

def principal (ev : Eval d ι) (P : Op d ι) (A : Phase d → ℂ) (α β : ι) : ℂ :=
  ∑ i, ∑ j, princ ev A α β i j (coeA P i j)

def drift (ev : Eval d ι) (P : Op d ι) (A : Phase d → ℂ) (α β : ι) : ℂ :=
  ∑ i, ∑ γ, low ev A α γ i (entry (P.b i) β γ)

def pot (ev : Eval d ι) (P : Op d ι) (A : Phase d → ℂ) (α β : ι) : ℂ :=
  ∑ γ, low ev A α γ none (entry P.c β γ)

/-- Universal RHS of the balance. We want twice the imaginary part of the source
pairing, so multiply by −2i and take real part. Thus in the principal part we use
−i times the commutator; for drift terms we have −2i × i = 2. -/
def expansion (ev : Eval d ι) (P : Op d ι) (A : Mult d ι) (keep : Bool) : ℂ :=
  ∑ α, ∑ β,
    (principal ev P (entry A α β) α β + 2 * drift ev P (entry A α β) α β +
      (if keep then -I * 2 * pot ev P (entry A α β) α β else 0))

def component (u : X d → ι → ℂ) (α : ι) : Field d := fun x => u x α

def exactEval (r : ℝ) (u : X d → ι → ℂ) : Eval d ι :=
  fun α β i j => J r (diff r i (component u α)) (diff r j (component u β))

def diagEval (z : Phase d) (U : ι → ℂ) : Eval d ι :=
  fun α β i j C =>
    (C (diag z) * freq i z.2 * freq j z.2) * (conj (U α) * U β)

/-- Basic hypotheses for all exact identities (no symbol estimates). -/
structure Quality (r : ℝ) (P : Op d ι) (A : Mult d ι) (u : X d → ι → ℂ) : Prop where
  hr : 0 < r
  ha (i j) : ContDiff ℝ 2 (P.a i j)
  sa (i j) : P.a i j = P.a j i
  hb (i) : ContDiff ℝ 1 (P.b i)
  hc : ContDiff ℝ 1 P.c
  m : CS 1 A
  mt (z) : (A z).transpose = A z
  hu : CS 2 u

lemma CS.componentCS {n : ℕ} {f : X d → ι → ℂ} (h : CS n f) (α : ι) :
    CS n (component f α) := h.post (ContinuousLinearMap.proj α)

def entryL (α β : ι) : Matrix ι ι ℝ →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (Matrix.entryLinearMap ℝ ℝ α β).toContinuousLinearMap

/-! ### Assembly for the exact pairing -/

namespace Quality
variable {r : ℝ} {P : Op d ι} {A : Mult d ι} {u : X d → ι → ℂ}
    (h : Quality r P A u)
include h

lemma a (i j) : ContDiff ℝ 2 (coeA P i j) :=
  Complex.ofRealCLM.contDiff.comp (h.ha i j)

lemma cs_entry (α β) : CS 1 (entry A α β) := h.m.post (entryL α β)

/-- Divergence monomial before the factor r. -/
def mon (r : ℝ) (P : Op d ι) (u : X d → ι → ℂ)
    (β : ι) (i j : Slot d) : Field d :=
  diff r i (coeA P i j * diff r j (component u β))

lemma cs_mon (β i j) : CS 0 (mon r P u β i j) :=
  (((h.hu.componentCS β).differentiate r j).mul_left
    ((h.a i j).of_le (by decide))).differentiate r i

omit h in
lemma component_diff {u : X d → ι → ℂ}
    (hu : Differentiable ℝ u) (r : ℝ) (i : Slot d) (α : ι) :
    component (D r i u) α = diff r i (component u α) := by
  cases i with
  | none => rfl
  | some i =>
    funext x
    unfold component
    rw [diff, Pi.smul_apply, pd_apply _ (hu x)]
    rfl

lemma component_mon (β i j) :
    component (D r i (fun y => P.a i j y • D r j u y)) β = mon r P u β i j := by
  have hv : ContDiff ℝ 1 (D r j u) := by
    cases j with
    | none => exact h.hu.cd.of_le (by decide)
    | some j => exact (contDiff_const (c := -I * (r : ℂ)⁻¹)).smul (h.hu.pd j).cd
  rw [component_diff (u := fun y => P.a i j y • D r j u y)
    (((h.ha i j).differentiable (by decide)).smul (hv.differentiable (by decide))),
    mon, ← component_diff (h.hu.cd.differentiable (by decide))]
  congr 1

lemma component_apply (β) :
    component (P.apply r u) β =
      (r : ℂ) • (∑ i, ∑ j, mon r P u β i j) +
      I • (∑ i, ∑ γ, entry (P.b i) β γ * diff r i (component u γ)) +
      ∑ γ, entry P.c β γ * component u γ := by
  simp_rw [← h.component_mon, ← component_diff (h.hu.cd.differentiable (by decide))]
  funext x
  simp only [component, Op.apply, act, entry, Pi.smul_apply, Pi.add_apply,
    Finset.sum_apply, Pi.mul_apply, Complex.real_smul, smul_eq_mul]

lemma cs_f (β) : CS 0 (component (P.apply r u) β) := by
  rw [h.component_apply]
  refine (((CS.sum (fun i => CS.sum (fun j => h.cs_mon β i j))).smul _).plus ?_).plus ?_
  · refine (CS.sum (fun i => CS.sum (fun γ => ?_))).smul _
    exact ((((h.hu.componentCS γ).differentiate r i).mul_left
      ((entryL β γ).contDiff.comp (h.hb i))).lower (by decide))
  · exact CS.sum (fun γ => ((h.hu.componentCS γ).lower (by decide)).mul_left
      (((entryL β γ).contDiff.comp h.hc).of_le (by decide)))

/-- Integral terms from RHS source. -/
def sourceEntry (r : ℝ) (P : Op d ι) (A : Mult d ι) (u : X d → ι → ℂ) (α β : ι) :=
  J r (component u α) (component (P.apply r u) β) (liftA (entry A α β))

/-- Uncommuted principal contribution. -/
def principalEntry (r : ℝ) (P : Op d ι) (A : Mult d ι) (u : X d → ι → ℂ) (α β : ι) :=
  (r : ℂ) * ∑ i, ∑ j, J r (component u α) (mon r P u β i j) (liftA (entry A α β))

lemma sourceEntry_parts (α β) :
    sourceEntry r P A u α β = principalEntry r P A u α β +
      I * drift (exactEval r u) P (entry A α β) α β +
      pot (exactEval r u) P (entry A α β) α β := by
  unfold sourceEntry principalEntry drift pot low exactEval
  simp_rw [h.component_apply, ← mul_right]
  change rightLinear r _ _ _ = _
  simp only [map_add, map_sum, map_smul]
  rfl

/-- Apply the scalar divergence commutator and use symmetry
(the adjoint swaps i,j as well as components). -/
lemma princ_parts (α β) :
    principal (exactEval r u) P (entry A α β) α β =
      -I * (principalEntry r P A u α β - conj (principalEntry r P A u β α)) := by
  have hm : entry A β α = entry A α β := by
    funext z
    exact congrArg (fun M : Matrix ι ι ℝ => (M α β : ℂ)) (h.mt z)
  unfold principal principalEntry
  conv_rhs => rhs; rhs; rhs; rhs; rw [Finset.sum_comm]
  rw [hm, map_mul, Complex.conj_ofReal, ← mul_sub, ← mul_assoc]
  simp only [map_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← J_swap (h.cs_mon α j i) ((h.hu.componentCS β).lower (by decide))
    ((h.cs_entry α β).lower (by decide)) (by intro z; simp [entry])]
  have ha : coeA P j i = coeA P i j := by unfold coeA; rw [h.sa]
  unfold mon
  rw [ha]
  exact (comm h.hr (h.hu.componentCS α) (h.hu.componentCS β)
    (h.cs_entry α β) (h.a i j) (by ext x; simp [coeA]) i j).symm

lemma actual :
    (expansion (exactEval r u) P A true).re =
      2 * (∑ α, ∑ β, sourceEntry r P A u α β).im := by
  unfold expansion
  simp only [h.princ_parts, h.sourceEntry_parts, ite_true,
    Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, ← map_sum]
  rw [Finset.sum_comm (f := fun i j => principalEntry r P A u j i)]
  suffices ∀ a b c : ℂ,
      (-I * (a - conj a) + 2*b + -I*2*c).re = 2 * (a + I*b + c).im from this ..
  intro a b c
  simp
  ring

end Quality

lemma window_apply {u : X d → ι → ℂ} (hu : ∀ α, CS 0 (component u α))
    (r : ℝ) (z : Phase d) (α : ι) :
    window r (component u α) z = window r u z α := by
  have hi (β) : Integrable (fun x => kernel r z x * u x β) :=
    ((hu β).mul_left (kernel_pair_cd contDiff_const contDiff_id)).int
  exact (ContinuousLinearMap.proj (R := ℝ) α).integral_comp_comm
    (φ := fun x => kernel r z x • u x) (integrable_pi_iff.mpr hi)

/-- Source density: twice the imaginary part of the usual FBI pairing
of u against Pu with multiplier A. -/
def source (r : ℝ) (P : Op d ι) (A : Mult d ι) (u : X d → ι → ℂ)
    (z : Phase d) : ℝ :=
  2 * (∑ α, ∑ β, entry A α β z *
    (conj (window r u z α) * window r (P.apply r u) z β)).im

/-- Assembly identity for physical-space evaluation. -/
lemma Quality.source {r : ℝ} {P : Op d ι} {A : Mult d ι} {u : X d → ι → ℂ}
    (h : Quality r P A u) :
    Integrable (source r P A u) ∧
    (expansion (exactEval r u) P A true).re = ∫ z, source r P A u z := by
  have hu (α) : CS 0 (component u α) := (h.hu.componentCS α).lower (by decide)
  have hs (α β) := J_lift r (hu α) (h.cs_f β) ((h.cs_entry α β).lower (by decide))
  simp only [window_apply hu, window_apply h.cs_f] at hs
  unfold Balance.source
  have h1 (α) := integrable_finsetSum Finset.univ (fun β _ => (hs α β).1)
  have h2 := integrable_finsetSum Finset.univ (fun α _ => h1 α)
  refine ⟨h2.im.const_mul _, ?_⟩
  rw [h.actual, integral_const_mul]
  congr 1
  refine Eq.trans (congrArg Complex.im ?_) (integral_im h2).symm
  rw [integral_finsetSum _ (fun α _ => h1 α)]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [integral_finsetSum _ (fun β _ => (hs α β).1)]
  exact Finset.sum_congr rfl fun β _ => (hs α β).2

/-! ### Assembly for the diagonal: Hamilton derivative -/

section bracket
variable (z : Phase d)

def br (A : Phase d → ℂ) (p : Phase d → ℝ) : ℂ :=
  fderiv ℝ A z (Ray.hamil p z)

variable (A : Phase d → ℂ)

lemma br_mul {p q : Phase d → ℝ} (hp : DifferentiableAt ℝ p z) (hq : DifferentiableAt ℝ q z) :
    br z A (fun w => p w * q w) = br z A p * q z + p z * br z A q := by
  have he : Ray.hamil (fun w => p w * q w) z = q z • Ray.hamil p z + p z • Ray.hamil q z := by
    ext i <;> simp [Ray.hamil, pd_mul _ hp hq] <;> ring
  simp [br, he, Complex.real_smul, mul_comm]

lemma br_sum {κ : Type} [Fintype κ] {p : κ → Phase d → ℝ}
    (hp : ∀ i, DifferentiableAt ℝ (p i) z) :
    br z A (fun w => ∑ i, p i w) = ∑ i, br z A (p i) := by
  unfold br
  rw [← map_sum]
  congr 1
  ext i <;> simp [Ray.hamil, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply,
    pd_sum _ (fun i _ => hp i)]

lemma br_k (i : Slot d) :
    br z A (fun w => freq i w.2) = dx i A z := by
  cases i with
  | none =>
    have he : Ray.hamil (fun _ => 1) z = 0 := by ext <;> simp [Ray.hamil]
    exact (congrArg (fderiv ℝ A z) he).trans (map_zero _)
  | some i =>
    suffices he : Ray.hamil (fun w => w.2 i) z = axis (Phase d) (.inl i) from
      congrArg (fderiv ℝ A z) he
    have hp k : pd k (fun w : Phase d => w.2 i) z = (axis (Phase d) k).2 i :=
      pd_of k ((ContinuousLinearMap.proj i : X d →L[ℝ] ℝ).hasFDerivAt.comp z hasFDerivAt_snd)
    ext <;> simp [Ray.hamil, hp, eq_comm]

lemma br_a (a : X d → ℝ) (ha : DifferentiableAt ℝ a z.1) :
    br z A (fun w => a w.1) =
      ∑ k, -pd (.inr k) A z * pd k (fun x => (a x : ℂ)) z.1 := by
  have he k : pd k (fun w : Phase d => a w.1) z = fderiv ℝ a z.1 (axis (Phase d) k).1 :=
    pd_of k (ha.hasFDerivAt.comp z hasFDerivAt_fst)
  have he' k : pd k (fun x => (a x : ℂ)) z.1 = pd k a z.1 :=
    pd_clm k Complex.ofRealCLM ha
  rw [br, fderiv_eq_sum, Fintype.sum_sum_type, Finset.sum_eq_zero, zero_add]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [he']
    change (-pd (.inl k) _ z) • _ = _
    rw [he]
    simp [pd, Complex.real_smul, mul_comm]
  · intro k _
    change pd (.inr k) _ z • _ = _
    simp [he]

omit [Fintype ι] in
lemma diag_principal (U : ι → ℂ) (P : Op d ι)
    (ha : ∀ i j, DifferentiableAt ℝ (P.a i j) z.1) (α β : ι) :
    principal (diagEval z U) P A α β =
      br z A P.symbol * (conj (U α) * U β) := by
  have hd i j : DifferentiableAt ℝ (fun w => P.a i j w.1) z :=
    (ha i j).comp z differentiableAt_fst
  have hk i : DifferentiableAt ℝ (fun w => freq i w.2) z := by
    cases i <;> simp only [freq] <;> fun_prop
  have h1 i j := (hd i j).fun_mul (hk i)
  have h2 i j := (h1 i j).fun_mul (hk j)
  unfold principal Op.symbol
  rw [br_sum _ _ (fun i => DifferentiableAt.fun_sum fun j _ => h2 i j),
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [br_sum _ _ (h2 i), Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [br_mul z A (h1 i j) (hk j), br_mul z A (hd i j) (hk i), br_k, br_k, br_a z A _ (ha i j)]
  simp only [princ, diagEval, pair, diag, Function.comp_apply, freq, Complex.ofReal_one,
    Pi.neg_apply, mean_self, ← Finset.sum_mul, Complex.ofReal_mul]
  unfold coeA
  ring

lemma diag_drift (U : ι → ℂ) (P : Op d ι) (α β : ι) :
    drift (diagEval z U) P A α β =
      ∑ γ, A z * (P.drift z β γ : ℂ) * (conj (U α) * U γ) := by
  rw [drift, Finset.sum_comm]
  simp only [low, diagEval, pair, entry, diag, Function.comp_apply,
    Op.drift, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_sum,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun i _ => ?_
  simp [freq, mul_comm, mul_left_comm, mul_assoc]

end bracket

/-- Assembly identity for the pointwise diagonal evaluation. -/
lemma Quality.target {r : ℝ} {P : Op d ι} {A : Mult d ι} {u : X d → ι → ℂ}
    (h : Quality r P A u) (z : Phase d) (U : ι → ℂ) :
    (expansion (diagEval z U) P A false).re = P.cform A z U := by
  have ha (i j) := (h.ha i j).differentiable (by decide) z.1
  have he (α β) : br z (entry A α β) P.symbol =
      (fderiv ℝ A z (Ray.hamil P.symbol z) α β : ℂ) := by
    have hb := ((entryL α β).hasFDerivAt.comp z
      (h.m.cd.differentiable (by decide) z).hasFDerivAt).fderiv
    exact congrArg (fun L : Phase d →L[ℝ] ℂ => L (Ray.hamil P.symbol z)) hb
  simp only [expansion, diag_principal _ _ _ _ ha, diag_drift, he, Bool.false_eq_true, ↓reduceIte,
    add_zero, Complex.re_sum, Op.cform, Op.form, Matrix.mulVec, dotProduct, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
  rw [Complex.add_re, Complex.re_sum]
  have pair (a : ℝ) (u v : ℂ) : (a * (conj u * v) : ℂ).re =
      a * (u.re * v.re + u.im * v.im) := by simp
  conv_rhs => rw [add_add_add_comm, ← Finset.sum_add_distrib]
  congr 1
  · rw [pair]; ring
  · refine Finset.sum_congr rfl fun γ _ => ?_
    rw [← mul_assoc, entry, ← Complex.ofReal_mul, ← Complex.ofReal_ofNat,
      ← Complex.ofReal_mul, pair]
    ring

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FBI.Balance
