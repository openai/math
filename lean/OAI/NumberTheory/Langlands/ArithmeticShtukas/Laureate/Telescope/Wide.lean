module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Hue.Slide
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Bright.Torch

/-!
# Enlarging the telescope
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open CategoryTheory DG

open DG.Brand

variable {K : Ac.{0}} [Tensor K] {R : Store.{0}} {V : Stock K R} {Y : Type}
variable {A C : DGCat.{0}} [Stable A] [Stable C] {x : Y → K → A.Obj}
variable {j : Enh A C} {t : Hue V x j}
variable {J : Type} {p : J → Price A.triCat} {q : J → Price C.triCat}

lemma Telescope.wide {Z : Type} {ι : Z → Y} (a : Telescope p q (t.reduce ι))
    (bright : ∀ y, Bright q (j.ob ∘ x y)) :
    Telescope p q t where
  speed := a.speed
  compare c _ _ _ _ _ _ _ _ f h s u :=
    a.compare c f h (s.reduce ι) (u.reduce ι)
  lift c d _ _ u G g _ _ h s := by
    obtain ⟨F,w,f,r⟩ := a.lift (u := u.reduce ι) c d g h (s.reduce ι)
    obtain ⟨z,b,e⟩ := a.compare d (f.post g) h (r.push G) (s.reduce ι)
    have l := s.slide b
    rw [e] at l
    refine ⟨F,w,f,r.fits,?_⟩
    intro y X Z k
    apply ((bright y).map f).reflect g X Z (r.fits.vertex _) (r.fits.vertex _)
    have n := l.across y k
    rw [vertex_post,vertex_post,G.comp_h_map] at n
    exact n

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
