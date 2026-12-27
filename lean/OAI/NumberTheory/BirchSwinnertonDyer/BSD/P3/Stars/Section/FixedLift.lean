module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Fixed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Sections
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Proof.ExactProof

/-!
# Exact lifting on a face with fixed root
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars

open _root_.CategoryTheory CategoryTheory Limits

universe v v' u u'
variable {ι G : Type} [Group G]
variable {p q : Aster ι G → Prop} {b b' : Base ι G} {C : Type u} [Category.{v} C]

variable [LinearOrder ι] [Abelian C] [HasLimitsOfSize.{0,0} C] [AB5StarOfSize.{0,0} C]
variable {s : Finset ι} {i : ι} {X Y Z : Subtype (Fixed p i) ⥤ C}

/-- Sections over stars on an exact face and root admit lifting up to epimorphism,
given the SES there. -/
theorem Section.lift_fixed {K : C} (z : Section Z (fun A => A.val.face = s) K)
    (hp : Domain b p) (hx : Subdivision X) (hy : Subdivision Y) (hz : Subdivision Z)
    (ac : AcyclicShrink X)
    (f : X ⟶ Y) (g : Y ⟶ Z)
    (h : ∀ A, A.val.face = s → IsSES (f.app A) (g.app A)) :
    ∃ (T : C) (e : T ⟶ K) (y : Section Y (fun A => A.val.face = s) T),
      Epi e ∧ ∀ A a, y.proj A a ≫ g.app A = e ≫ z.proj A a := by
  exact Proof.lift_fixed z hp hx hy hz ac f g h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars
