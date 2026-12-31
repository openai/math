module

public import OAI.NumberTheory.Langlands.FB.FBTensor
public import OAI.NumberTheory.Langlands.TensorSb

/-! Window replica distance witness. -/

@[expose] public section
noncomputable section
namespace OAI.CategoryTheory.Langlands.WindowWitness

open NumberTheory.Langlands

open scoped Ac

variable {N : Ac.{0}} [Tensor N] {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C]
  [LocalCore C] [SemTensor C] [TailTensor C]
  (F : TFun N (FB C)) (d : ℝ) {X Y : N}

def cyl (Y : N) (x : Sb (win d (F X))) : Sb (win d (F (X ⊗ₒ Y))) :=
  ((win d).map (F.mul X Y).hom).push (x.tensor (⊤ : Sb (win d (F Y))))

def act (f : Mor X Y) (x : Sb (win d (F X))) : Sb (win d (F Y)) :=
  ((win d).map (F.map f)).push x

def twin (p : Sb (win d (F (X ⊗ₒ Y)))) : Sb (win d (F (X ⊗ₒ Y ⊗ₒ Y))) :=
  act F d (tAssoc X Y Y).hom (cyl F d Y p)

def flip (p : Sb (win d (F (X ⊗ₒ Y)))) : Sb (win d (F (X ⊗ₒ Y ⊗ₒ Y))) :=
  act F d (X ◁ₐ (tBraid Y Y).hom) (twin F d p)

def Holds (ℓ : Length C ℝ) (X Y : N) (r : ℝ) : Prop :=
  ∀ p : Sb (win d (F (X ⊗ₒ Y))), ∃ x : Sb (win d (F X)),
    ℓ.sbDist (cyl F d Y x) p * r ≤ 2 * ℓ.sbDist (twin F d p) (flip F d p)

end OAI.CategoryTheory.Langlands.WindowWitness
