module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Bits.Fair.FairBits
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Bits.Target

/-!
# Independent bits by successively halving cylinders
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Bits
open Filter MeasureTheory
open scoped Topology ENNReal

variable {Ω I : Type} [MeasurableSpace Ω]

variable [LinearOrder I] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {b : I → Set Ω}

/-- Each new sign orthogonal to all prior cylinders. -/
def Halve (μ : Measure Ω) (b : I → Set Ω) (i : I) :=
  ∀ s : Finset I, (∀ j ∈ s, j < i) → ∀ v : I → Bool,
    ∫ x in ⋂ j ∈ s, (if v j then b j else (b j)ᶜ), sign (b i) x ∂μ = 0


private lemma half_prob {B D : Set Ω} (hB : MeasurableSet B)
    (h : ∫ x in D, sign B x ∂μ = 0) (v : Bool) :
    μ.real ((if v then B else Bᶜ) ∩ D) = μ.real D * (1 / 2) := by
  have e := integral_sign (μ := μ.restrict D) hB (integrable_const 1)
  rw [setIntegral_const, setIntegral_const, measureReal_restrict_apply hB,
    measureReal_restrict_apply hB.compl] at e
  simp only [one_mul, h, smul_eq_mul, mul_one] at e
  have c : μ.real (B ∩ D) + μ.real (Bᶜ ∩ D) = μ.real D := by
    rw [Set.inter_comm, Set.inter_comm Bᶜ]
    exact measureReal_inter_add_sdiff hB
  split <;> linarith

lemma halve_prob (mb : ∀ i, MeasurableSet (b i)) (hh : ∀ i, Halve μ b i)
    (s : Finset I) (v : I → Bool) :
    μ.real (⋂ i ∈ s, if v i then b i else (b i)ᶜ) = (1 / 2) ^ s.card := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert i s hs ih =>
    have hi : i ∉ s := fun h => lt_irrefl i (hs i h)
    rw [Finset.card_insert_of_notMem hi, pow_succ, ← ih, ← half_prob (mb i) (hh i s hs v) (v i)]
    simp

lemma stock_of_halve (mb : ∀ i, MeasurableSet (b i)) (hh : ∀ i, Halve μ b i) :
    Stock μ (fun i => sign (b i)) := by
  refine ⟨fun i => sign_meas (mb i), fun _ => abs_sign _, ?_⟩
  have c {i j} (h : j < i) : ∫ x, sign (b i) x * sign (b j) x ∂μ = 0 := by
    have e := hh i {j} (by simpa using h)
    have p := e (fun _ => true)
    have q := e (fun _ => false)
    simp at p q
    rw [integral_sign (mb j) (sign_int (mb i)), p, q, sub_self]
  intro i j hn
  rcases lt_or_gt_of_ne hn with h | h
  · simpa [mul_comm] using c h
  · exact c h

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Bits
