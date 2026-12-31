module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Choir
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Carousel.Turn
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Carousel.Climb
import OAI.NumberTheory.Langlands.DG.DiagZero

/-!
# Stairs from upgrades
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG
open LatticeModifications

variable {A B C : DGCat.{0}} [Stable A] [Stable B] [Stable C]
variable {G : Graph} {J : Type} {m : Seal.Mode} {p : J → Price A.triCat}
  {q : J → Price B.triCat} {r : J → Price C.triCat} {v : G.Rep A.Obj} {k l : ℝ}
open Limits Carousel
open scoped ZeroObject


private lemma zero_rise (i : J) (d : Enh A B) {F : Enh A C} (f : Speed p r 0 F) :
    ∃ H : Enh B C, ∃ m, Speed q r 0 H ∧ Brand.Fits m F (H.comp d) := by
  let H : Enh B C := 0
  have z X : IsZero (H.ob X) := (vert C X).enh.h.map_isZero (isZero_zero _)
  have e : IsZero (H.comp d) := Diag.isZero_of_ob (fun X => z (d.ob X))
  exact ⟨H,_,.zero z, Brand.fits ((Diag.isZero_of_ob (f i).zeroObj).iso e)⟩


lemma stair [BUP.Law] {T : SealBase} {o b : Seal T} {d : Enh o.S b.S}
    (u : Upgrade o b d) (c : Choir b.price) :
    Stair o.price b.price d where
  speed := Speed.one.mpr u.display
  rise {_} _ {_} h {F k} f := by
    obtain ⟨i,_⟩ := u.back
    rcases (f i).nonneg.eq_or_lt with e|pos
    · subst k; exact zero_rise i d f
    obtain ⟨g,e,s⟩ := u.ascent c.close h.complete h.close (fun j => (f j).shows pos)
    have eq : DMap.mk F = DMap.mk (g.rep.comp d) := by rw [DMap.mk_comp,DMap.mk_rep,e]
    exact ⟨g.rep,_,fun j => .of_rep_shows (s j),Brand.fits (DMap.mk_eq.mp eq).some⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
