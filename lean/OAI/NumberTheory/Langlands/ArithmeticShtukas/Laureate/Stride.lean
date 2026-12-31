module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Porch
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Choir
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Carousel.Climb

/-!
# Extrapolate at all readings
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG
open LatticeModifications

variable {A B C : DGCat.{0}} [Stable A] [Stable B] [Stable C]
variable {G : Graph} {J : Type} {m : Seal.Mode} {p : J → Price A.triCat}
  {q : J → Price B.triCat} {r : J → Price C.triCat} {v : G.Rep A.Obj} {k l : ℝ}

/-- If the restriction to the original pin shows another nearby price
at one index, the same is true on its upgrade. -/
def Stride (p : J → Price A.triCat) (q : J → Price B.triCat) (d : Enh A B) : Prop :=
  ∀ {C : DGCat.{0}} [Stable C] {g : Enh B C}
    {Q Q' : Price C.triCat} {k : ℝ} {i : J},
    Pace (q i) Q k g → Q'.Complete → (∃ l, Q.Close Q' l) →
    Pace (p i) Q' k (g.comp d) → Pace (q i) Q' k g

variable {d : Enh A B} {F : Enh A C} {H : Enh B C}

lemma Porch.stride [BUP.Law] (s : Porch p q r d F H) (c : Choir q) : Stride p q d := by
  obtain ⟨_,_,_,_,u⟩ := s
  rintro D _ g Q Q' k i e t ⟨_,b⟩ w
  rcases e.nonneg.eq_or_lt with a|pos
  · subst k; exact .zero e.zeroObj
  have z := w.shows pos
  rw [DMap.mk_comp] at z
  exact Pace.of_shows (u.extrapolate c.close t.regular
    ((e.shows pos).bounded.trans b.mapBounded) z)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
