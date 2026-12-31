module

public import OAI.NumberTheory.Langlands.AG.EQC.Word

/-!
# Geometric fiber purity of a tensor
-/

@[expose] public noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.Tangent

variable {k : Type} [CommRing k]
variable {X Y Z : Space k} {G : GD X} {H : GD Y} {I : GD Z}

variable {ι : Type} {E : ι → EQC G} {l : List ι} {N : EQC G}

/-- The value is obtained from a functional per factor and a vector
of the target. Repeated factors reuse the *same* functional. -/
def PureAt (s : EQC.word E l ⟶ N) {A} (x : X A) : Prop :=
  ∃ (u : ∀ j, (E j).val.obj x →ₗ[A] A) (v : N.val.obj x),
    ∀ t, s.hom.app x t = WordTensor.eval u l t • v

def FiberPure (s : EQC.word E l ⟶ N) : Prop :=
  ∀ {K : Type} [Field K] [Algebra k K] (x : X (CommAlgCat.of k K)),
    ∃ (L : Type) (_ : Field L) (_ : Algebra k L)
      (f : CommAlgCat.of k K ⟶ CommAlgCat.of k L), PureAt s (X.map f x)

lemma FiberPure.pull {s : EQC.word E l ⟶ N} (h : FiberPure s)
    {f : Y ⟶ X} (g : GD.Map H G f) :
    FiberPure (E := fun j => (EQC.pull g).obj (E j)) ((EQC.pull g).map s) := by
  intro K _ _ y
  obtain ⟨L,_,_,φ,hφ⟩ := h (f.app y)
  refine ⟨L, inferInstance, inferInstance, φ, ?_⟩
  change PureAt s (f.app (Y.map φ y))
  rw [f.naturality]
  exact hφ

end OAI.NumberTheory.Langlands.AG.Tangent
