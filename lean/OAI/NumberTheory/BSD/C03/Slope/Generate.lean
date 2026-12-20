module
public import OAI.NumberTheory.BSD.C03.Slope.BundleTilt
public import OAI.NumberTheory.BSD.Cat.Env.Over
import OAI.NumberTheory.BSD.C03.Slope.TiltFull
import OAI.NumberTheory.BSD.Cat.Env.Interval
import OAI.NumberTheory.BSD.C03.Slope.Crop
import OAI.NumberTheory.BSD.C03.TensorStrict

/-!
# Generating tilted compatibility

When bundles are generated as intervals in some family, to check
tilted convolution on the category, it suffices to check it for
all generator pairs.

Indeed, strict embeddings on both factors, or surjections on both
factors, identify the smaller rectangle with a cell in the larger.
Thus tilted compatibility descends to the smaller rectangle.
-/

public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Obj Function

namespace OAI.NumberTheory.BSD.AC
variable {A : AC} [A.Tensor]

namespace Bundle

theorem cellConv [A.Tilted] (B C : A.Bundle) :
    (B.rect C).CellConv B.D C.D (B ⊗ᵦ C).D :=
  (B.tilted C).cellConv B.closed_D C.closed_D (B ⊗ᵦ C).closed_D

variable {B C B' C' : A.Bundle}

private theorem Hom.IsSatMono.isCell {f : B ⟶ᵦ B'} {g : C ⟶ᵦ C'}
    (hf : f.IsSatMono) (hg : g.IsSatMono) :
    (B.rect C).IsCell B.D C.D (B ⊗ᵦ C).D
      (B'.rect C') B'.D C'.D (B' ⊗ᵦ C').D
      f.fiber.map g.fiber.map (f.fiber ⊗ₕ g.fiber).map where
  left := f.crops_map hf.isStrict hf.injective
  right := g.crops_map hg.isStrict hg.injective
  out := (f ⊗ₕᵦ g).crops_map (hf.isStrict.tens hg.isStrict)
    (Hom.tens_injective hf.injective hg.injective)
  bot := by simp
  box x y := by simp [rect]

private theorem Hom.isCell_comap (f : B' ⟶ᵦ B) (g : C' ⟶ᵦ C)
    (hf : Surjective f.obj) (hg : Surjective g.obj) :
    (B.rect C).IsCell B.D C.D (B ⊗ᵦ C).D
      (B'.rect C') B'.D C'.D (B' ⊗ᵦ C').D
      f.fiber.comap g.fiber.comap (f.fiber ⊗ₕ g.fiber).comap where
  left := f.crops_comap hf
  right := g.crops_comap hg
  out := (f ⊗ₕᵦ g).crops_comap (Hom.tens_surjective hf hg)
  bot := by
    simp only [Hom.comap_bot, Hom.ker_tens, rect, Hom.comap_top, Rect.corner_top_top]
    exact (Obj.rect_cross ..).symm
  box x y := by simp [rect, Obj.Hom.comap_tens]

theorem IsIntervalOf.tilted (b : B.IsIntervalOf B') (c : C.IsIntervalOf C')
    (t : (B'.rect C').Tilted B'.D C'.D (B' ⊗ᵦ C').D) :
    (B.rect C).Tilted B.D C.D (B ⊗ᵦ C).D := by
  obtain ⟨K,i,f,hi,hf⟩ := b.exists_arrows
  obtain ⟨L,j,g,hj,hg⟩ := c.exists_arrows
  have t₀ := t.of_isCell B'.closed_D C'.closed_D (B' ⊗ᵦ C').closed_D (hi.isCell hj)
  exact t₀.of_isCell K.closed_D L.closed_D (K ⊗ᵦ L).closed_D (f.isCell_comap g hf hg)

end Bundle

theorem Generates.tilted {ι : Sort*} {X : ι → A.Bundle} (g : Generates X)
    (t : ∀ i j, ((X i).rect (X j)).Tilted (X i).D (X j).D (X i ⊗ᵦ X j).D) :
    A.Tilted := by
  refine (tilted_iff A).mpr fun B C => ?_
  obtain ⟨i,b⟩ := g B
  obtain ⟨j,c⟩ := g C
  exact b.tilted c (t i j)

end OAI.NumberTheory.BSD.AC
