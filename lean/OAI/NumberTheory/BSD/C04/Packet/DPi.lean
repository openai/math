module
public import OAI.NumberTheory.BSD.Cat.CutPi
public import OAI.NumberTheory.BSD.Cat.TensPi
public import OAI.NumberTheory.BSD.C14.Dual.TensorDefs
import OAI.NumberTheory.BSD.Cat.Grid.CutBasic

/-!
# Finite sums of dual cuts
-/

@[expose] public noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.HeckeWeil.AR OrderDual
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj

variable {C : Stage} {ι : Type} {X : ι → C.Obj}

namespace DCut

section
variable [Finite ι]

def pi (u : ∀ i, (X i).DCut) : (C.pi X).DCut :=
  toDual (Cut.pi fun i => ofDual (u i))

@[simp] theorem ofDual_pi (u : ∀ i, (X i).DCut) :
    ofDual (pi u) = Cut.pi fun i => ofDual (u i) := rfl

@[simp] theorem pi_le_pi {u v : ∀ i, (X i).DCut} :
    pi u ≤ pi v ↔ ∀ i, u i ≤ v i :=
  Cut.pi_le_pi

theorem pi_sup (u v : ∀ i, (X i).DCut) :
    pi (fun i => u i ⊔ v i) = pi u ⊔ pi v :=
  Cut.pi_inf ..

theorem pi_inf (u v : ∀ i, (X i).DCut) :
    pi (fun i => u i ⊓ v i) = pi u ⊓ pi v :=
  Cut.pi_sup ..

@[simp] theorem pi_bot : pi (X := X) (fun _ => ⊥) = ⊥ := Cut.pi_top
@[simp] theorem pi_top : pi (X := X) (fun _ => ⊤) = ⊤ := Cut.pi_bot

theorem pi_iSup [C.Full] {κ : Sort*} (u : κ → ∀ i, (X i).DCut) :
    pi (fun i => ⨆ k, u k i) = ⨆ k, pi (u k) := by
  apply ofDual.injective
  simp only [ofDual_pi, ofDual_iSup]
  exact Cut.pi_iInf ..

theorem pi_iInf [C.Full] {κ : Sort*} (u : κ → ∀ i, (X i).DCut) :
    pi (fun i => ⨅ k, u k i) = ⨅ k, pi (u k) := by
  apply ofDual.injective
  simp only [ofDual_pi, ofDual_iInf]
  exact Cut.pi_iSup ..

theorem pi_finset_sup {κ : Type*} (s : Finset κ) (u : κ → ∀ i, (X i).DCut) :
    pi (fun i => s.sup fun k => u k i) = s.sup fun k => pi (u k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ _ ih => simp only [Finset.sup_insert, pi_sup, ih]

theorem pi_finset_inf {κ : Type*} (s : Finset κ) (u : κ → ∀ i, (X i).DCut) :
    pi (fun i => s.inf fun k => u k i) = s.inf fun k => pi (u k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ _ ih => simp only [Finset.inf_insert, pi_inf, ih]

theorem pi_tens [C.Tensor] {Y : C.Obj} (u : ∀ i, (X i).DCut) (v : Y.DCut) :
    pi u ⊗ᵈ v = (piTens X Y).hom.dmap (pi fun i => u i ⊗ᵈ v) := by
  classical
  apply ofDual.injective
  simp only [ofDual_tens, ofDual_pi, Hom.ofDual_dmap]
  have h :
      (piTens X Y).hom.map ((Cut.pi fun i => ofDual (u i)).cross (ofDual v)) =
        Cut.pi fun i => (ofDual (u i)).cross (ofDual v) := by
    refine le_antisymm (Cut.le_pi.mpr fun i => ?_) (Cut.pi_le.mpr fun i => ?_)
    · rw [← Hom.comp_map, eval_piTens]
      exact Hom.map_cross_le_cross (by simp) (by simp)
    · rw [← piTens_single, Hom.comp_map]
      exact (piTens X Y).hom.map_mono
        (Hom.map_cross_le_cross (Cut.single_map_le_pi ..) (by simp))
  rw [← h, Hom.comap_map_of_injective (piTens X Y).injective]

end

variable [Fintype ι]

theorem len_pi (u : ∀ i, (X i).DCut) :
    len (pi u) = ∑ i, len (u i) := by
  simp only [len_def, vol_pi, ofDual_pi, Cut.len_pi, Finset.sum_sub_distrib]

theorem gap_pi (u v : ∀ i, (X i).DCut) :
    gap (pi u) (pi v) = ∑ i, gap (u i) (v i) := by
  simp only [gap_def, ofDual_pi, Cut.gap_pi]

end ShaFiniteness.Stage.Obj.DCut
