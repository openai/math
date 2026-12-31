module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Raw
public import OAI.NumberTheory.Langlands.Profile.Basic

/-!
# Submodularity and the raw mixed inequality
-/

@[expose] public section
noncomputable section

open MeasureTheory Function Filter
open scoped ComplexConjugate
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Analysis.Langlands

lemma ereal_mixed_iff {a b c d : EReal} {p q r s t : ℝ}
    (h : p + q = r + s + t) :
    a + b ≤ c + d + t ↔ (a - p) + (b - q) ≤ (c - r) + (d - s) := by
  rw [← (EReal.addLECancellable_coe (-(p+q))).add_le_add_iff_right]
  rw [add_assoc (c+d), ← EReal.coe_add, show t + -(p+q) = -r + -s by linarith, neg_add]
  simp only [EReal.coe_add, EReal.coe_neg]
  rw [add_add_add_comm a b, add_add_add_comm c d]
  rfl

open TimeGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (E : (TimeGroup G → ℝ) → ℝ≥0∞) (S : Set Nat.Primes) (h : Nat.Primes → Measure G)

/-- Energy with raw form subtracted. -/
def rawDefect (f : TimeGroup G → ℝ) : EReal :=
  E f - (rawForward S h f f : EReal)

variable [SecondCountableTopology G] [∀ p, IsFiniteMeasure (h p)]

lemma rawForward_polarize {w u v : TimeGroup G → ℝ}
    (hw : IsSignal w) (hu : IsSignal u) (hv : IsSignal v) :
    rawForward S h (w + u + v) (w + u + v) + rawForward S h w w =
      rawForward S h (w + u) (w + u) + rawForward S h (w + v) (w + v) + rawCross S h u v := by
  simp (disch := first | assumption | apply IsSignal.add <;> assumption |
    exact (hw.add hu).add hv) only [rawCross, rawForward_add_left, rawForward_add_right]
  ring

variable {E S h}

lemma HasMixed.of_submodular
    (ha : ∀ {f g}, IsSignal f → 0 ≤ f → IsSignal g → 0 ≤ g →
        f =ᵐ[kappa G] g → E f = E g)
    (hs : ∀ f g : Profile G,
      rawDefect E S h (f ⊔ g : Profile G) + rawDefect E S h (f ⊓ g : Profile G) ≤
        rawDefect E S h f + rawDefect E S h g) :
    HasMixed (kappa G) E (rawCross S h) := by
  intro w u v hw hu hv hw0 hu0 hv0 hd
  rw [ereal_mixed_iff (rawForward_polarize S h hw hu hv)]
  have congr (f g : Profile G) (e : f.toFun =ᵐ[kappa G] g.toFun) :
      rawDefect E S h f = rawDefect E S h g := by
    rw [rawDefect, rawDefect, ha f.isSignal f.nonneg g.isSignal g.nonneg e,
      rawForward_congr S h f.isSignal f.isSignal g.isSignal g.isSignal e e]
  let b : Profile G := ⟨w, hw, hw0⟩
  let f : Profile G := ⟨w+u, hw.add hu, add_nonneg hw0 hu0⟩
  let g : Profile G := ⟨w+v, hw.add hv, add_nonneg hw0 hv0⟩
  let a : Profile G := ⟨w+u+v, f.isSignal.add hv, add_nonneg f.nonneg hv0⟩
  have eq : ∀ᵐ z ∂kappa G,
      a z = (f ⊔ g : Profile G) z ∧ b z = (f ⊓ g : Profile G) z := by
    filter_upwards [hd] with z hz
    simp only [a, b, f, g, Profile.sup_apply, Profile.inf_apply, Pi.add_apply]
    rcases mul_eq_zero.mp hz with e | e
    · have h' := le_add_of_nonneg_right (a := w z) (hv0 z)
      rw [e, add_zero, sup_of_le_right h', inf_of_le_left h']
      exact ⟨rfl, rfl⟩
    · have h' := le_add_of_nonneg_right (a := w z) (hu0 z)
      rw [e, add_zero, add_zero, sup_of_le_left h', inf_of_le_right h']
      exact ⟨rfl, rfl⟩
  change rawDefect E S h a + rawDefect E S h b ≤ _
  rw [congr _ (f ⊔ g) (eq.mono fun _ => And.left), congr _ (f ⊓ g) (eq.mono fun _ => And.right)]
  exact hs f g

end OAI.NumberTheory.Langlands.ArithmeticIntersections
