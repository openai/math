module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Sequential

/-!
# Capacity on products
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
open scoped ENNReal

namespace BSD.Probe

open RAb RAb.Part

universe u v
variable {P : Probe.{max u v}} {ι : Type v} {X : ι → P.RAb} {U : P.C}

namespace RAb

section
variable [DecidableEq ι]

def piUpdate (X : ι → P.RAb) (i : ι) : (pi X).prod (X i) ⟶ pi X where
  app z := Function.update z.1 i z.2
  natural f z := by
    funext j
    obtain rfl | h := eq_or_ne j i
    · simp
    · simp [h]
  app_add z z' := by
    funext j
    rw [RAb.pi_add]
    obtain rfl | h := eq_or_ne j i
    · simp
    · simp [h]

@[simp] theorem piUpdate_apply (i : ι) (z : (pi X).prod (X i) U) :
    piUpdate X i z = Function.update z.1 i z.2 := rfl

theorem piUpdate_mem {A : ∀ i, (X i).Part} (i : ι)
    {z : (pi X).prod (X i) U} (h : ((Part.pi A).prod (A i)) z) :
    Part.pi A (piUpdate X i z) := by
  simp only [Part.prod_apply,Part.pi_apply,piUpdate_apply] at *
  intro j
  obtain rfl | hj := eq_or_ne j i
  · simpa using h.2
  · simpa [hj] using h.1 j

end

end RAb

theorem h_pi_finset (A B : ∀ i, (X i).Part) (s : Finset ι) :
    h (Part.pi A) (⨅ i ∈ s, (B i).preimage (proj X i)) =
      ∑ i ∈ s, h (A i) (B i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    let D := ⨅ j ∈ s, (B j).preimage (proj X j)
    let E := (B i).preimage (proj X i) ⊓ D
    rw [Finset.sum_insert hi, ←ih, Finset.iInf_insert]
    change h (Part.pi A) E = h (A i) (B i) + h (Part.pi A) D
    apply le_antisymm
    · refine (h_inf_le ..).trans (add_le_add ?_ le_rfl)
      rw [←h_image, image_proj]
    · have eq : E.preimage (piUpdate X i) = D.prod (B i) := by
        ext V z
        have jne (j) (hj : j ∈ s) : j ≠ i := by rintro rfl; exact hi hj
        simp +contextual [E,D,jne, and_comm]
      rw [add_comm, ←h_prod, ←eq, ←h_image]
      exact h_mono_left (image_le_iff.mpr fun _ _ hz => piUpdate_mem _ hz) _


theorem h_pi_finite [Fintype ι] (A B : ∀ i, (X i).Part) :
    h (Part.pi A) (Part.pi B) = ∑ i, h (A i) (B i) := by
  have e : Part.pi B = ⨅ i ∈ Finset.univ, (B i).preimage (proj X i) := by ext; simp
  rw [e]
  exact h_pi_finset ..

theorem tsum_le_h_pi (A B : ∀ i, (X i).Part) :
    ∑' i, h (A i) (B i) ≤ h (Part.pi A) (Part.pi B) := by
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  rw [← h_pi_finset]
  exact h_anti_right _ (le_iInf fun i => le_iInf fun _ => iInf_le _ i)

theorem h_pi [P.Saturated] [Countable ι] (A B : ∀ i, (X i).Part) :
    h (Part.pi A) (Part.pi B) = ∑' i, h (A i) (B i) := by
  refine le_antisymm ((h_iInf_le ..).trans ?_) (tsum_le_h_pi ..)
  simp only [← h_image,image_proj,le_refl]

theorem RAb.entropy_pi [P.Saturated] [Countable ι] (X : ι → P.RAb) :
    (pi X).entropy = ∑' i, (X i).entropy := by
  have e := h_pi (X := X) (fun _ => ⊤) (fun _ => ⊥)
  rw [Part.pi_top,Part.pi_bot] at e
  exact e

theorem RAb.entropy_pi_finite [Fintype ι] (X : ι → P.RAb) :
    (pi X).entropy = ∑ i, (X i).entropy := by
  have e := h_pi_finite (X := X) (fun _ => ⊤) (fun _ => ⊥)
  rw [Part.pi_top,Part.pi_bot] at e
  exact e

end BSD.Probe

end OAI.NumberTheory.BirchSwinnertonDyer
