module

public import OAI.NumberTheory.Langlands.TimeGroup.Measure
public import OAI.Analysis.Langlands.IsSignal.SignalBasic
public import OAI.NumberTheory.Langlands.UDual.FourierPoly
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import OAI.GroupTheory.Langlands.FourierTrig
import OAI.NumberTheory.Langlands.PeterWeylDual
public import OAI.Analysis.Langlands.CorrConv
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import OAI.Analysis.Langlands.ConvBasic

/-!
# Smooth finite-mode signals
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open _root_.MeasureTheory Function Filter TimeGroup
open scoped ENNReal NNReal ComplexConjugate

namespace SpecSky

open Multiplicative
open scoped ContDiff


def sep {G : Type*} (f : ℝ → ℂ) (g : G → ℂ) : TimeGroup G → ℂ :=
  fun z ↦ f z.1.toAdd * g z.2

variable {G : Type*} [Group G] [TopologicalSpace G]
variable {F H : TimeGroup G → ℂ} {f : ℝ → ℂ}

/-- The algebraic tensor product of smooth compactly supported functions in time
and trigonometric polynomials on the compact group. -/
inductive Fine : (TimeGroup G → ℂ) → Prop
| zero : Fine 0
| poly {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (X : UDual G) (A : X.Mat) : Fine (sep f (X.poly A))
| add {F H : TimeGroup G → ℂ} : Fine F → Fine H → Fine (F+H)

namespace Fine

open Analysis.Langlands GroupTheory.Langlands MeasureTheory.Langlands Langlands

lemma separated (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    {g : C(G, ℂ)} (hg : g ∈ trig G) : Fine (sep f g) := by
  refine trig_induction (p := fun g ↦ Fine (sep f g)) (poly hf hc) ?_ ?_ hg
  · unfold sep
    simp; exact zero
  · intro g h _ _ i j
    rw [show sep f ⇑(g+h) = sep f g + sep f h by funext; simp [sep, mul_add]]
    exact i.add j

lemma time (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Fine (fun z : TimeGroup G ↦ f z.1.toAdd) := by
  have h := separated hf hc (one_mem_trig (G := G))
  unfold sep at h
  simpa using h

lemma continuous (h : Fine F) : Continuous F := by
  induction h with
  | zero => exact continuous_const
  | poly hf _ _ _ => exact (hf.continuous.comp continuous_fst.toAdd).mul (by fun_prop)
  | add _ _ i j => exact i.add j

lemma compact [CompactSpace G] [T2Space G] (h : Fine F) : HasCompactSupport F := by
  induction h with
  | zero => exact HasCompactSupport.zero
  | @poly f _ hc _ _ =>
    have hp : IsProperMap (fun z : TimeGroup G ↦ z.1.toAdd) :=
      isProperMap_fst_of_compactSpace
    have ht : HasCompactSupport (fun z : TimeGroup G ↦ f z.1.toAdd) :=
      .of_support_subset_isCompact (hp.isCompact_preimage hc)
        (fun _ hz ↦ subset_tsupport f hz)
    exact ht.mul_right
  | add _ _ i j => exact i.add j

lemma signal [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (h : Fine F) : IsSignal F := .of_continuous h.continuous h.compact

lemma time_mul (h : Fine F) (hf : ContDiff ℝ ∞ f) :
    Fine (fun z ↦ f z.1.toAdd * F z) := by
  induction h with
  | zero => simp; exact zero
  | poly hg hc X A =>
    simp only [sep, ← mul_assoc]
    exact poly (hf.mul hg) hc.mul_left X A
  | add _ _ i j =>
    simp only [Pi.add_apply, mul_add]
    exact i.add j

lemma smul (h : Fine F) (c : ℂ) : Fine (c • F) := h.time_mul (contDiff_const (c := c))

lemma neg (h : Fine F) : Fine (-F) := by simpa using h.smul (-1)

lemma sub (h : Fine F) (k : Fine H) : Fine (F-H) := by rw [sub_eq_add_neg]; exact h.add k.neg

lemma sum {ι : Type*} {s : Finset ι} {f : ι → TimeGroup G → ℂ} (h : ∀ i ∈ s, Fine (f i)) :
    Fine (∑ i ∈ s, f i) :=
  Finset.sum_induction _ Fine (fun _ _ ↦ add) zero h

lemma starred (h : Fine F) : Fine (star F) := by
  induction h with
  | zero => rw [star_zero]; exact zero
  | @poly f hf hc X A =>
    rw [show star (sep f (X.poly A)) = sep (conj ∘ f) (star (X.poly A)) by
      funext; simp [sep]]
    exact separated (Complex.conjCLE.contDiff.comp hf) (hc.comp_left (map_zero _))
      (star_mem_trig (X.poly_mem_trig A))
  | add _ _ i j => rw [star_add]; exact i.add j

lemma inversion (h : Fine F) : Fine (fun z ↦ F z⁻¹) := by
  induction h with
  | zero => exact zero
  | @poly f hf hc X A =>
    let g := X.poly (star A)
    have he (x) : X.poly A x⁻¹ = star (g x) := by
      simpa [g, Matrix.star_eq_conjTranspose] using (X.conj_poly_apply (star A) x).symm
    simp only [sep, Prod.snd_inv, he, Prod.fst_inv, toAdd_inv]
    exact separated (f := f ∘ Neg.neg) (hf.comp contDiff_id.neg)
      (hc.comp_homeomorph (Homeomorph.neg ℝ)) (star_mem_trig (X.poly_mem_trig _))
  | add _ _ i j => exact i.add j

lemma left (h : Fine F) (x : TimeGroup G) : Fine (fun z ↦ F (x*z)) := by
  induction h with
  | zero => exact zero
  | @poly f hf hc X A =>
    simp only [sep, Prod.snd_mul, Prod.fst_mul, toAdd_mul, UDual.poly_mul_left]
    exact poly (f := f ∘ (x.1.toAdd + ·)) (hf.comp (contDiff_const.add contDiff_id))
      (hc.comp_homeomorph (Homeomorph.addLeft _)) X _
  | add _ _ i j => exact i.add j

lemma right (h : Fine F) (x : TimeGroup G) : Fine (fun z ↦ F (z*x)) := by
  simpa using (h.inversion.left x⁻¹).inversion

variable [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable [T2Space G] [SecondCountableTopology G]

omit [T2Space G] in
private lemma stretch (h : IsSignal F) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    {g : C(G,ℂ)} (hg : g ∈ trig G) :
    Fine (fun z : TimeGroup G ↦ (∫ y, F y * f (z.1.toAdd-y.1.toAdd) ∂kappa G) * g z.2) := by
  let u (x : ℝ) := ∫ a, F (ofAdd x,a) ∂haarProb G
  have hi : Integrable u := (show Integrable F (volume.prod (haarProb G)) from
    (h.integrable (μ := kappa G))).integral_prod_left
  have hu : HasCompactSupport u := by
    refine .of_support_subset_isCompact
      (h.hasCompactSupport.image continuous_fst.toAdd) ?_
    intro x hx
    by_contra he
    apply hx
    have hz (a) : F (ofAdd x,a) = 0 := by
      by_contra ha
      exact he ⟨_, subset_tsupport F ha, rfl⟩
    simp [u, hz]
  have he (x : ℝ) : (∫ y, F y * f (x-y.1.toAdd) ∂kappa G) =
      convolution u f (ContinuousLinearMap.mul ℝ ℂ) volume x := by
    rw [kappa, integral_prod, convolution_def]
    · simp_rw [integral_mul_const]
      rfl
    · change Integrable _ (kappa G)
      exact (h.mul_continuous (hf.continuous.comp (by fun_prop))).integrable
  simp_rw [he]
  exact separated (hc.contDiff_convolution_right _ hi.locallyIntegrable hf)
    (hu.convolution _ hc) hg

lemma conv (k : Fine H) (h : IsSignal F) : Fine (mulConv (kappa G) F H) := by
  induction k with
  | zero => rw [mulConv_zero]; exact zero
  | add h1 h2 i j => rw [mulConv_add h h1.signal h2.signal]; exact i.add j
  | @poly f hf hc X A =>
    let I := Fin X.dim × Fin X.dim
    let v (i : I) (y : TimeGroup G) := (X.dim:ℂ) * (A * X.ρ y.2⁻¹) i.1 i.2
    have hv (i : I) : IsSignal (F * v i) := by
      have hρ := X.urep.continuous_ρ
      apply h.mul_continuous
      unfold v
      fun_prop
    let g (i : I) := X.coeff i.2 i.1
    have he (y z : TimeGroup G) : sep f (X.poly A) (y⁻¹*z) =
        f (z.1.toAdd-y.1.toAdd) * ∑ i, v i y * g i z.2 := by
      rw [sep, Prod.snd_mul, UDual.poly_mul_left]
      simp [neg_add_eq_sub, UDual.poly_eq_sum, I, v, g,
        Fintype.sum_prod_type]
    let w (i : I) (z y : TimeGroup G) :=
      (F * v i) y * f (z.1.toAdd-y.1.toAdd) * g i z.2
    have hi (z i) : Integrable (w i z) (kappa G) :=
      ((hv i).mul_continuous (hf.continuous.comp (by fun_prop))).integrable.mul_const _
    have e (z y) : F y * sep f (X.poly A) (y⁻¹*z) = ∑ i, w i z y := by
      rw [he, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ ↦ by simp [w]; ring)
    rw [show mulConv (kappa G) F (sep f (X.poly A)) =
        ∑ i, fun z ↦ ∫ y, w i z y ∂kappa G by
      funext z
      simp only [Finset.sum_apply, mulConv_apply, e, integral_finsetSum _ (fun i _ ↦ hi z i)]]
    refine sum fun i _ ↦ ?_
    simp only [w, integral_mul_const]
    exact stretch (hv i) hf hc (X.urep.coeff_mem_trig _ _)

lemma conv_left (h : Fine F) (k : IsSignal H) : Fine (mulConv (kappa G) F H) := by
  have hi : IsSignal (fun z ↦ H z⁻¹) := k.comp_homeomorph (Homeomorph.inv _)
  simpa only [mulConv_inv, inv_inv] using (h.inversion.conv hi).inversion

lemma corr (k : Fine H) (h : IsSignal F) : Fine (mulCorr (kappa G) F H) := by
  rw [mulCorr_eq_mulConv]
  exact k.conv h.conj_inv

end Fine
end SpecSky
end OAI.NumberTheory.Langlands.ArithmeticIntersections
