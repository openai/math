module

public import OAI.NumberTheory.BSD.RADCOM.C05.Gauss.Avg

/-!
# Splitting products of Gaussian inputs
-/

noncomputable section
open MeasureTheory Filter
open scoped BigOperators ENNReal NNReal RealInnerProductSpace
open Topology
open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.BSD.RADCOM.Gauss

namespace OAI.NumberTheory.BSD.RADCOM.Gauss
public section

variable {A B C D : Type*} [MeasurableSpace A] [Std A] [MeasurableSpace B] [Std B]
  [MeasurableSpace C] [Std C] [MeasurableSpace D] [Std D]

theorem preserving_swap : MeasurePreserving Prod.swap (gauss (A × B)) (gauss (B × A)) :=
  Measure.measurePreserving_swap

theorem preserving_exchange :
    MeasurePreserving (fun x ↦ ((x.1.1,x.2.1),(x.1.2,x.2.2)))
      (gauss ((A × B) × (C × D))) (gauss ((A × C) × (B × D))) := by
  have h₁ := measurePreserving_prodAssoc (gauss A) (gauss B) (gauss (C × D))
  have h₂ := (measurePreserving_prodAssoc (gauss B) (gauss C) (gauss D)).symm
  have h₃ := (preserving_swap (A := B) (B := C)).prod (MeasurePreserving.id (gauss D))
  have h₄ := measurePreserving_prodAssoc (gauss C) (gauss B) (gauss D)
  have h₅ := (measurePreserving_prodAssoc (gauss A) (gauss C) (gauss (B × D))).symm
  exact h₅.comp (((MeasurePreserving.id (gauss A)).prod (h₄.comp (h₃.comp h₂))).comp h₁)

theorem preserving_snoc {m : ℕ} :
    MeasurePreserving (fun x ↦ Fin.snoc x.1 x.2) (gauss ((Fin m → A) × A))
      (gauss (Fin (m+1) → A)) := by
  have h := ((measurePreserving_piFinSuccAbove (fun _ ↦ gauss A) (Fin.last m)).symm)
    |>.comp (preserving_swap (A := Fin m → A) (B := A))
  have he : (fun x : (Fin m → A) × A ↦ (Fin.snoc x.1 x.2 : Fin (m+1) → A)) =
      (fun x ↦ (Fin.last m).insertNth x.2 x.1) := by
    funext x; rw [Fin.insertNth_last]; rfl
  rw [he]; exact h

instance [PseudoMetricSpace A] [Zero A] [PseudoMetricSpace B] [Zero B]
    [Nice (gauss A)] [Nice (gauss B)] : Nice (gauss (A × B)) := by
  rw [gauss_prod]; infer_instance

variable {P Q : Type*} [PseudoMetricSpace P] [Zero P] [PseudoMetricSpace Q] [Zero Q]
  [PseudoMetricSpace A] [Zero A] [PseudoMetricSpace B] [Zero B]
  [PseudoMetricSpace C] [Zero C] [PseudoMetricSpace D] [Zero D]
  [Nice (gauss A)] [Nice (gauss B)] [Nice (gauss C)] [Nice (gauss D)]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem prod_congr
    (p₁ : A → P) (p₂ : C → P) (q₁ : B → Q) (q₂ : D → Q)
    (hp : ∀ f : P → V, Pleasant f → avg (gauss A) (fun x ↦ f (p₁ x)) =
      avg (gauss C) (fun x ↦ f (p₂ x)))
    (hq : ∀ f : Q → V, Pleasant f → avg (gauss B) (fun x ↦ f (q₁ x)) =
      avg (gauss D) (fun x ↦ f (q₂ x)))
    (f : P × Q → V) (hf : Pleasant f := by fun_prop)
    (hp₁ : Pleasant p₁ := by fun_prop) (hp₂ : Pleasant p₂ := by fun_prop)
    (hq₁ : Pleasant q₁ := by fun_prop) (hq₂ : Pleasant q₂ := by fun_prop) :
    avg (gauss (A × B)) (fun x ↦ f (p₁ x.1,q₁ x.2)) =
      avg (gauss (C × D)) (fun x ↦ f (p₂ x.1,q₂ x.2)) := by
  rw [gauss_prod,gauss_prod,avg_prod (by fun_prop),avg_prod (by fun_prop)]
  rw [hp (fun y ↦ avg (gauss B) (fun z ↦ f (y,q₁ z))) (by fun_prop)]
  exact avg_congr (fun x ↦ hq (fun y ↦ f (p₂ x,y)) (by fun_prop))

end
end OAI.NumberTheory.BSD.RADCOM.Gauss
