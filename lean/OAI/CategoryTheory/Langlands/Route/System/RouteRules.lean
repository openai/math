module

public import OAI.CategoryTheory.Langlands.ProlongationTensor
public import OAI.CategoryTheory.Langlands.Route.System.Catch

/-!
# Additivity and tensor rules for general directed systems
-/

@[expose] public noncomputable section

namespace OAI.CategoryTheory.Langlands.Route.System

open NumberTheory.Langlands

open scoped Ac

universe u

variable {C : Ac} {I : Type*} [Preorder I]

def tensor [Tensor C] (X Y : System C I) : System C I where
  atI i := X.atI i ⊗ₒ Y.atI i
  step h := X.step h ⊗ₐ Y.step h
  refl i := by simp [X.refl, Y.refl]
  seq h h' := by rw [X.seq h h', Y.seq h h', tMap_seq]

variable [Abel C] [Measured C] [IsDirectedOrder I] [Nonempty I]

theorem length_exact {X Y Z : System C I}
    (f : ∀ i, Mor (X.atI i) (Y.atI i)) (g : ∀ i, Mor (Y.atI i) (Z.atI i))
    (hf : ∀ i j (h : i ≤ j), f i ≫ₐ Y.step h = X.step h ≫ₐ f j)
    (hg : ∀ i j (h : i ≤ j), g i ≫ₐ Z.step h = Y.step h ≫ₐ g j)
    (he : ∀ i, ShortExactA (f i) (g i)) :
    Y.length = X.length + Z.length := by
  obtain ⟨p,hX,hY,hZ⟩ := catch_three X Y Z
  rw [← hX.length, ← hY.length, ← hZ.length]
  let a : Mor (X.select p) (Y.select p) :=
    SeqA.shape.hom (fun n => f (p n)) fun n => hf _ _ (p.monotone (Nat.le_succ n))
  let b : Mor (Y.select p) (Z.select p) :=
    SeqA.shape.hom (fun n => g (p n)) fun n => hg _ _ (p.monotone (Nat.le_succ n))
  have hs : ShortExactA a b := SeqA.shape.short_iff.mpr fun n => he (p n)
  exact (SeqA.length C).add hs


theorem length_tensor [Tensor C] [TensorMeasured C] (X Y : System C I) :
    (X.tensor Y).length = X.length * Y.length := by
  obtain ⟨p,hX,hY,h⟩ := catch_three X Y (X.tensor Y)
  rw [← hX.length, ← hY.length, ← h.length]
  exact SeqA.length_tensor (X.select p) (Y.select p)

end OAI.CategoryTheory.Langlands.Route.System
