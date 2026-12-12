import OAI.Geometry.Skein.CupDescent.ComparisonDiagrams

/-!
Roof components behave naturally in squares whose vertical maps preserve the marks strictly.
-/

/-! Ratio via a single mirror arrow preserving the marks literally. `MarkedFamily` color
calculus for such strict arrows. -/

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace CategoryTheory.DG.MarkedFamily
open _root_.CategoryTheory Category

variable {C : Type*} [Category* C] [Relative C]
    {M : Type*} {V : M → C ⥤ MarkedDG}
    {A B A' B' : MarkedFamily V}

def StrictMarks (f : A ⟶ B) := ∀ m, f.arrowUnit m = 1

theorem StrictMarks.comp_arrowUnit {f : A ⟶ B} (h : StrictMarks f) (g : B ⟶ B') (m) :
    (f ≫ g).arrowUnit m = g.arrowUnit m := by
  rw [MarkedFamily.comp_arrowUnit, h, map_one, one_mul]

theorem roofComponent_pre {f : A ⟶ A'} (h : StrictMarks f) (s : RightRoof A' B) (m) :
    roofComponent (s.pre f) m = roofComponent s m :=
  congrArg (· * _) (h.comp_arrowUnit _ m)

theorem roofComponent_of {f : A ⟶ B} (h : StrictMarks f) (m) :
    roofComponent (RightRoof.of f) m = 1 := by
  simp [roofComponent, RightRoof.of, h m]

def MapsComponent {X Y : MarkedDG} (t : X ⟶ Y) (a : ArrowUnit X.dg) (b : ArrowUnit Y.dg) : Prop :=
  t.arrowUnit a = b

lemma mapsComponent_id {X : MarkedDG} (a : ArrowUnit X.dg) : MapsComponent (𝟙 X) a a :=
  MarkedDG.id_arrowUnit _

lemma mapsComponent_one {X Y : MarkedDG} (t : X ⟶ Y) : MapsComponent t 1 1 :=
  map_one _

theorem strictMarks_square (r : RightRoof A B) (s : RightRoof A' B')
    (f : A ⟶ A') (g : B ⟶ B') (hf : StrictMarks f) (hg : StrictMarks g)
    (t : r.tip.base ⟶ s.tip.base) (we : WeakEq t)
    (nf : r.left.base ≫ t = f.base ≫ s.left.base)
    (ng : r.right.base ≫ t = g.base ≫ s.right.base)
    (tone : ∀ m, MapsComponent ((V m).map t) (roofComponent r m) (roofComponent s m)) :
    ho f ≫ s.toHomotopy = r.toHomotopy ≫ ho g := by
  let u : RightRoof A B := ⟨s.tip, f ≫ s.left, g ≫ s.right, MarkedFamily.weakEq _⟩
  have le : r.Refines u := by
    refine (le_iff r u).mpr ⟨t, we, nf, ng, fun m => Eq.trans (tone m) ?_⟩
    simp only [roofComponent, u, hf.comp_arrowUnit, hg.comp_arrowUnit]
  obtain ⟨v, l, h⟩ := le
  exact r.square s f g v l.symm h.symm

end CategoryTheory.DG.MarkedFamily

end

end OAI
