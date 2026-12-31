module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Rectangle
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.RawKernelMode
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.RawKernelCorr

/-!
# Translated box cross terms
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Analysis.Langlands

open _root_.MeasureTheory Function Filter TimeGroup
open scoped ENNReal NNReal ComplexConjugate

section
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable [SecondCountableTopology G]
variable (S : Set Nat.Primes) (h : Nat.Primes → Measure G) [∀ p, IsFiniteMeasure (h p)]
variable {f g : TimeGroup G → ℂ}

omit [SecondCountableTopology G] in
lemma rawKernel_re (hf : IsSignal f) :
    rawKernel S h (fun z => (f z).re) = ↑(rawKernel S h f).re := by
  apply mul_left_cancel₀ (two_ne_zero' ℂ)
  rw [← rawKernel_smul, show (2 : ℂ) • (fun z => ((f z).re : ℂ)) =
      f + (fun z => conj (f z)) from funext fun z => by
        change 2 * ((f z).re : ℂ) = f z + conj (f z)
        rw [Complex.add_conj]; push_cast; rfl,
    rawKernel_add S h hf (show IsSignal (fun z => conj (f z)) from
      hf.map Complex.continuous_conj (by simp)),
    rawKernel_conj, Complex.add_conj]
  push_cast
  rfl

lemma rawKernel_corr_re (hf : IsSignal f) (hg : IsSignal g) :
    (rawKernel S h (mulCorr (kappa G) f g)).re =
      rawCross S h (Complex.re ∘ f) (Complex.re ∘ g) +
      rawCross S h (Complex.im ∘ f) (Complex.im ∘ g) := by
  have fr := hf.map Complex.continuous_re rfl
  have gr := hg.map Complex.continuous_re rfl
  have fi := hf.map Complex.continuous_im rfl
  have gi := hg.map Complex.continuous_im rfl
  apply Complex.ofReal_injective
  rw [← rawKernel_re S h (hf.mulCorr hg), Complex.ofReal_add,
    ← rawKernel_mulCorr S h fr gr, ← rawKernel_mulCorr S h fi gi, ← rawKernel_add]
  · apply congrArg
    funext z
    rw [Pi.add_apply, ← Complex.ofReal_add]
    congr 1
    unfold mulCorr
    refine (integral_re (integrable_mulCorr (kappa G) hf hg z)).symm.trans ?_
    rw [← integral_add (integrable_mulCorr (kappa G) fr gr z)
      (integrable_mulCorr (kappa G) fi gi z)]
    simp
  · exact (fr.mulCorr gr).map Complex.continuous_ofReal (by simp)
  · exact (fi.mulCorr gi).map Complex.continuous_ofReal (by simp)

end

namespace Boxes

open MeasureTheory.Langlands

variable {G : Type*} [TopologicalSpace G]

open Multiplicative

variable (r u x y : ℝ) (f g : C(G, ℂ))

def box (z : TimeGroup G) : ℂ := pulse r u (z.1.toAdd + x) * (f z.2)

def tile : TimeGroup G → ℝ := Complex.re ∘ box r u x f

lemma box_smul (c : ℂ) : box r u x (c • f) = c • box r u x f := by
  funext z
  simp [box, mul_left_comm]

lemma tile_eq [Group G] : tile r u x f = fun z => rectangle r u f (z * (ofAdd x, 1)) := by
  funext z
  simp [tile, box, rectangle]

lemma im_box : Complex.im ∘ box r u x f = tile r u x (-Complex.I • f) := by
  rw [tile, box_smul]
  funext z
  simp

lemma tile_add : tile r u x (f + g) = tile r u x f + tile r u x g := by
  funext z
  simp [tile, box, mul_add]

lemma tile_neg : tile r u x (-f) = -tile r u x f := by
  funext z
  simp [tile, box]

variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

lemma box_corr (z : TimeGroup G) :
    mulCorr (kappa G) (box r u x f) (box r u y g) z =
      pulseCorr r u (x-y-z.1.toAdd) * mulCorr (haarProb G) f g z.2 := by
  let F (t : Multiplicative ℝ) : ℂ :=
    ↑(pulse r u (t.toAdd + x) * pulse r u (t.toAdd + z.1.toAdd + y))
  have hf : (∫ t, F t) = ↑(pulseCorr r u (x-y-z.1.toAdd)) := by
    rw [← pulseCorr_neg, pulseCorr, ← integral_complex_ofReal, ← integral_add_right_eq_self _ x]
    simp only [show ∀ t : ℝ, t + x + -(x - y - z.1.toAdd) = t + z.1.toAdd + y by intro; ring]
    rfl
  rw [← hf, mulCorr, mulCorr, ← integral_prod_mul, kappa]
  apply integral_congr_ae
  refine Eventually.of_forall fun p => ?_
  simp only [box, F, map_mul, Complex.conj_ofReal, Prod.fst_mul, Prod.snd_mul, toAdd_mul,
    Complex.ofReal_mul]
  ring

variable [T2Space G] [SecondCountableTopology G]

lemma tile_signal : IsSignal (tile r u x f) := by
  rw [tile_eq]
  exact (isSignal_rectangle ..).comp_homeomorph (Homeomorph.mulRight _)

lemma box_signal : IsSignal (box r u x f) := by
  have fr : IsSignal (Complex.re ∘ box r u x f) := tile_signal ..
  have fi : IsSignal (Complex.im ∘ box r u x f) := by rw [im_box]; exact tile_signal ..
  simpa only [Function.comp_def, Complex.re_add_im] using
    ((fr.prodMk fi).map (show Continuous (fun p : ℝ × ℝ => (p.1:ℂ) + p.2 * Complex.I)
      from by fun_prop) (by simp))

variable (S : Set Nat.Primes) (h : Nat.Primes → Measure G) [∀ p, IsProbabilityMeasure (h p)]

lemma tile_corr :
    rawCross S h (tile r u x f) (tile r u y g) +
      rawCross S h (tile r u x (-Complex.I • f)) (tile r u y (-Complex.I • g)) =
      (rawKernel S h (mulCorr (kappa G) (box r u x f) (box r u y g))).re := by
  rw [rawKernel_corr_re S h (box_signal ..) (box_signal ..), im_box, im_box]
  rfl

lemma tile_scalar :
    rawCross S h (tile r u x 1) (tile r u y 1) = (pulseK S 1 1 r u (x-y)).re := by
  have k : tile r u y (-Complex.I • (1 : C(G, ℂ))) = 0 := by
    funext z
    simp [tile, box]
  have t := tile_corr r u x y 1 1 S h
  rw [k, show rawCross S h _ 0 = 0 from by
      simp [rawCross, rawForward_zero_left, rawForward_zero_right], add_zero] at t
  rw [t, pulseK]
  apply congrArg
  apply rawKernel_eq_scalar S h ((box_signal ..).mulCorr (box_signal ..))
  intro z
  rw [box_corr]
  simp [mulCorr]

end Boxes
end OAI.NumberTheory.Langlands.ArithmeticIntersections
