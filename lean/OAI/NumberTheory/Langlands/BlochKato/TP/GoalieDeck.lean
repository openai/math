module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.Scalar
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Batch
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.RadiusBall
import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.RadiusPi

/-!
# Slide deck: the canonical gauge for a batch of scalar shots
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre

open Scale Filter

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
variable [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {D : Cadre K} {P : ∀ (m : ℕ) [NeZero m], ℝ → Set (D.scalar m)}

lemma Oiled.deck (h : D.Oiled P) (I : Batch) :
    Gauge (fun _ => D.E) (fun n s => {t : I n → D.scalar (mg n) | ∀ i, t i ∈ P _ s}) := by
  obtain ⟨C, h⟩ := h
  refine ⟨C, _, I.small, Eventually.of_forall fun n => ?_⟩
  simpa [finsum_eq_sum_of_fintype] using Radius.pi (mg_pos n) (h (mg n)).one_le
    (fun _ : I n => h (mg n))

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Ball

variable {R V : Type} [Ring R] [AddCommGroup V] [Module R V]

structure Canopy (B : Ball R V) where
  X : Type
  [add : AddCommGroup X]
  [modu : Module R X]
  window : Window B X

attribute [instance] Canopy.add Canopy.modu

/-- Package the quotient window. Use a chosen model of the quotient
to avoid expensive unfolding. -/
def canopy (B : Ball R V) : B.Canopy :=
  Classical.choice ⟨⟨B.Quotient, B.quotientWindow⟩⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Ball
