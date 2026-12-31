module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Pier.Foot
import OAI.NumberTheory.Langlands.PhaseUnfold

/-!
# Unrolling
The arc is short: evaluate each function supported there
along the unique ray leg. Thus product integral formulas.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Pier
open _root_.MeasureTheory TimeGroup Set Pump Surface

variable {μ : Mission} {k : ℕ} {p : Nat.Primes}

abbrev pairLaw (μ : Mission) (k) := legMeasure (μ.C.G k)
abbrev poleLaw (μ : Mission) (k) := phaseMeasure (μ.C.G k)

abbrev ticket (w : Match μ k) (d : (μ.B k).D) (f : Ray μ k → ℝ) (i) :=
  w.foot d i / w.s * f i

abbrev lineBill (w : Match μ k) (d : (μ.B k).D) (f : Ray μ k → ℝ) (p) :=
  ∫ z in w.sel p, ticket w d f ⟨p,z⟩ ∂pairLaw μ k p

lemma bill_sum (w : Match μ k) (d f) :
    w.bill d f = ∑ p ∈ w.primes, lineBill w d f p := rfl

def Strip (b : Arc μ k) (f : Step μ k → ℝ) :=
  Integrable f (kappa _) ∧ ∀ x, x ∉ b.zone → f x = 0

namespace Strip

variable {b : Arc μ k} {f : Step μ k → ℝ} {g : PhaseAt μ k p → ℝ}

lemma scale (s : Strip b f) (c) : Strip b (fun x => c * f x) :=
  ⟨s.1.const_mul _, fun x q => by beta_reduce; rw [s.2 x q,mul_zero]⟩

lemma clip (s : Strip b f) {v} (m : MeasurableSet v) : Strip b (v.indicator f) :=
  ⟨s.1.indicator m,fun x q => by classical rw [indicator_apply,s.2 x q]; simp⟩

lemma unroll (s : Strip b f) (t : Integrable g (poleLaw μ k p)) (j) :
    let F := fun z => f (b.ray ⟨p,z⟩) * g (pole j ⟨p,z⟩)
    Integrable F (pairLaw μ k p) ∧
    (∫ z, F z ∂pairLaw μ k p) = (∫ x, f x ∂kappa _) * (∫ y, g y ∂poleLaw μ k p) := by
  intro F
  have m := measurePreserving_phaseRun p (μ.C.phi k p) j
  have h := s.1.mul_prod t
  have d := (m.integrable_comp h.aestronglyMeasurable).mpr h
  have e :
      (fun z => ∫ n, f (leg ⟨p,z⟩ n) * g (pole j ⟨p,z⟩) ∂Measure.count) = F := by
    funext z
    let n := b.line ⟨p,z⟩
    have e : (fun m => f (leg ⟨p,z⟩ m) * g (pole j ⟨p,z⟩)) =
        ({n} : Set ℤ).indicator (fun _ => F z) := by
      ext m
      by_cases v : m ∈ ({n} : Set ℤ)
      · rw [indicator_of_mem v,show m = n from v]
      · rw [indicator_of_notMem v,s.2 _ (fun h => v (Arc.line_eq h).symm),zero_mul]
    rw [e,integral_indicator (measurableSet_singleton _),setIntegral_const]
    simp [Measure.real]
  refine ⟨?_,?_⟩
  · rw [← e]; exact d.integral_prod_right
  · rw [← e, ← integral_prod_mul, ← m.map_eq, integral_map m.measurable.aemeasurable
      (by rw [m.map_eq]; exact h.aestronglyMeasurable)]
    exact (integral_prod_symm _ d).symm


variable {w : Match μ k} {d : (μ.B k).D} {u : Ray μ k → ℝ}

lemma push (s : Strip b f) (t : Integrable g (poleLaw μ k p)) (j)
    (m : MeasurableSet (w.sel p))
    (on : ∀ z ∈ w.sel p, ticket w d u ⟨p,z⟩ = f (b.ray ⟨p,z⟩) * g (pole j ⟨p,z⟩))
    (off : ∀ z ∉ w.sel p, f (b.ray ⟨p,z⟩) = 0) :
    lineBill w d u p = (∫ x, f x ∂kappa _) * (∫ y, g y ∂poleLaw μ k p) := by
  rw [lineBill, ← integral_indicator m, ← (s.unroll t j).2]
  apply integral_congr_ae
  filter_upwards with z
  by_cases h : z ∈ w.sel p
  · rw [indicator_of_mem h]; exact on z h
  · rw [indicator_of_notMem h,off z h,zero_mul]

lemma push_le (s : Strip b f) (t : Integrable g (poleLaw μ k p)) (j)
    (m : MeasurableSet (w.sel p)) (a : 0 ≤ f) (r : 0 ≤ g)
    (on : ∀ z ∈ w.sel p, ticket w d u ⟨p,z⟩ ≤ f (b.ray ⟨p,z⟩) * g (pole j ⟨p,z⟩)) :
    lineBill w d u p ≤ (∫ x, f x ∂kappa _) * (∫ y, g y ∂poleLaw μ k p) := by
  rw [lineBill, ← integral_indicator m]
  by_cases e : Integrable ((w.sel p).indicator fun z => ticket w d u ⟨p,z⟩) (pairLaw μ k p)
  · rw [← (s.unroll t j).2]
    refine integral_mono e (s.unroll t j).1 ?_
    intro z
    by_cases h : z ∈ w.sel p
    · rw [indicator_of_mem h]; exact on z h
    · rw [indicator_of_notMem h]; exact mul_nonneg (a _) (r _)
  · rw [integral_undef e]
    exact mul_nonneg (integral_nonneg a) (integral_nonneg r)

lemma send (s : Strip b f) (m : MeasurableSet (w.sel p))
    (on : ∀ z ∈ w.sel p, ticket w d u ⟨p,z⟩ = f (b.ray ⟨p,z⟩))
    (off : ∀ z ∉ w.sel p, f (b.ray ⟨p,z⟩) = 0) :
    lineBill w d u p = logPrime p * ∫ x, f x ∂kappa _ := by
  rw [s.push (integrable_const (1:ℝ)) true m (fun z h => by rw [on z h,mul_one]) off,
    integral_const,poleLaw,phaseMeasure_real_univ,smul_eq_mul,mul_one,mul_comm]

lemma send_le (s : Strip b f) (m : MeasurableSet (w.sel p)) (a : 0 ≤ f)
    (on : ∀ z ∈ w.sel p, ticket w d u ⟨p,z⟩ ≤ f (b.ray ⟨p,z⟩)) :
    lineBill w d u p ≤ logPrime p * ∫ x, f x ∂kappa _ := by
  refine (s.push_le (integrable_const (1:ℝ)) true m a (fun _ => zero_le_one)
    (fun z h => by rw [mul_one]; exact on z h)).trans_eq ?_
  rw [integral_const,poleLaw,phaseMeasure_real_univ,smul_eq_mul,mul_one,mul_comm]

end Strip

end OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Pier
