module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Swings.Swing
public import OAI.NumberTheory.Langlands.Reservoir.Paint
import OAI.NumberTheory.Langlands.Price.Display
import OAI.NumberTheory.Langlands.Price.Scale

/-! Positive send criterion at one reading, for dressed seed actions. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve

open DG _root_.CategoryTheory UpperHalfPlane LatticeModifications.Sweep Reservoir

variable {J : Type} {U : UFrame J} {P : J → Cloud} {w : Width}
  [Serre.Available.{0}] [Brew] [∀ i, QLinear (P i).C] [Db.Law]

lemma seed_color {Y : Davit} {L : (Eff U P w).triCat ⥤ Y.Act}
    (le : TriCat.Exact L) {a b : ℝ} {z : ℍ}
    (coarse : ∀ M, (Y.P z).Icc a b (L.obj ((Db.up (basin U P w)).obj M)))
    {Γ : Y.Act ⥤ Y.Coef} (ge : TriCat.Exact Γ)
    {F : Y.Act ⥤ Y.Act} {π : Y.dial.C ⟶ Y.dial.C} {r : ℝ} (s : Swings F π r)
    {D : TriCat.{0}} {Q : Price D}
    {G : Y.dial.C.triCat ⥤ D} {ι : Y.Coef ⥤ D}
    {c} (bound : (Y.dial.price z).Sends Q G c)
    (p : Y.Q.Display Q ι) (i : Nonempty (Y.enter ⋙ G ≅ Γ ⋙ ι))
    (pure : ∀ X, Q.Icc 0 0 (G.obj (π.obj (Y.enter.obj (L.obj (full U P w X)))))) :
    (effPrice U P w).Sends Y.Q ((L ⋙ F) ⋙ Γ) 0 := by
  have pull {d e v} {u} (k : Q.Icc d e u) (j : u ≅ ι.obj v) : Y.Q.Icc d e v :=
    ⟨p.ge_iff.mp (fun _ g => Q.high_iso (k.1 g) j), p.low_iff.mp (Q.low_iso k.2 j)⟩
  refine sends_of_pure ((le.comp s.exact).comp ge) (a := a - c) (b := b + c) ?_ ?_
  · intro M
    have g : (Y.dial.price z).Icc a b
        (Y.enter.obj (F.obj (L.obj ((Db.up (basin U P w)).obj M)))) := by
      refine ⟨fun _ t => (Y.view z).high ((s.display z).high ?_),
        (Y.view z).low (s.low (coarse M).2)⟩
      simpa only [Price.scale_high, sub_zero] using (coarse M).1 t
    exact pull ⟨bound.ge g.1, bound.low g.2⟩ (i.some.app _)
  · intro X
    exact pull (pure X) ((G.mapIso (s.agree _).some.symm) ≪≫ i.some.app _)
