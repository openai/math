module
public import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.Down
public import Mathlib.Algebra.Homology.HomotopyCategory.Shift

/-!
The explicit looping functor `loops` and the cancellation isomorphism
`unLoop`: shifting its output forward by 1 (negative differential in
both shifts) recovers the input. Component is just `snd`, with plus sign.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers
open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex

open CochainComplex.mappingFiber
open scoped ZeroObject

variable (D : Type*) [Category* D] [Abelian D]

def loops : CochainComplex D ℤ ⥤ CochainComplex D ℤ where
  obj := loop
  map := loopMap
  map_id _ := map_id _
  map_comp f g := by simp only [loopMap, ← map_comp, Category.id_comp]

variable {D} {X Y : CochainComplex D ℤ}

def unLoop (X : CochainComplex D ℤ) : (loop X)⟦(1:ℤ)⟧ ⟶ X where
  f i := snd (0 : (0 : CochainComplex D ℤ) ⟶ X) (i+1) i rfl
  comm' i j h := by
    change i + 1 = j at h
    subst j
    change snd (0 : (0 : CochainComplex D ℤ) ⟶ X) (i+1) i rfl ≫ X.d i (i+1) =
      (Int.negOnePow 1 • (loop X).d (i+1) (i+1+1)) ≫ snd _ _ _ _
    rw [Linear.units_smul_comp, d_snd _ _ _ i rfl rfl]
    simp

lemma unLoop_f (X : CochainComplex D ℤ) (i : ℤ) :
    (unLoop X).f i = snd 0 (i+1) i rfl := rfl

instance (X : CochainComplex D ℤ) : IsIso (unLoop X) :=
  have : ∀ i, IsIso ((unLoop X).f i) :=
    fun _ ↦ CochainComplex.down.isIso_loop_snd _ _ _ rfl
  Hom.isIso_of_components _

@[reassoc]
lemma unLoop_natural (f : X ⟶ Y) :
    (loopMap f)⟦(1:ℤ)⟧' ≫ unLoop Y = unLoop X ≫ f := by
  ext i
  exact map_f_snd _ _ _ _ (by simp) (i+1) i rfl

variable (D)

def unLoopNatIso : loops D ⋙ shiftFunctor _ (1:ℤ) ≅ 𝟭 _ :=
  NatIso.ofComponents (fun X ↦ show (loop X)⟦(1:ℤ)⟧ ≅ X from asIso (unLoop X))
    (fun f ↦ unLoop_natural f)

instance : (loops D).IsEquivalence :=
  have := Functor.isEquivalence_of_iso (unLoopNatIso D).symm
  Functor.isEquivalence_of_comp_right _ (shiftFunctor _ (1:ℤ))

instance : (loops D).Additive :=
  Functor.additive_of_preserves_binary_products _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers
