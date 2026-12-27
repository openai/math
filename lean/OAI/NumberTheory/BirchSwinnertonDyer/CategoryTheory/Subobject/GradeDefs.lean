module

public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Defs

/-!
# Intervals
-/

@[expose] public section

noncomputable section

universe v u

namespace OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory _root_.CategoryTheory.Subobject

open Limits

variable {C : Type u} [Category.{v} C] [Abelian C] {X Y Z : C}

/-- Subquotient `T / S`, more generally `(S + T) / S ≅ T / (S ∩ T)`. -/
def grade (S T : Subobject X) : C := T.push S.proj

/-- Inclusion of the subquotient into `X / S`. -/
def gradeι (S T : Subobject X) : grade S T ⟶ S.quot := (T.push S.proj).arrow

/-- Projection onto the subquotient. -/
def gradeπ (S T : Subobject X) : (T : C) ⟶ grade S T :=
  factorThruImageSubobject (T.arrow ≫ S.proj)

instance (S T : Subobject X) : Mono (gradeι S T) :=
  show Mono (T.push S.proj).arrow from inferInstance

instance (S T : Subobject X) : Epi (gradeπ S T) :=
  show Epi (factorThruImageSubobject (T.arrow ≫ S.proj)) from inferInstance

@[reassoc (attr := simp)]
lemma gradeπ_gradeι (S T : Subobject X) :
    gradeπ S T ≫ gradeι S T = T.arrow ≫ S.proj :=
  imageSubobject_arrow_comp (T.arrow ≫ S.proj)

end OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject
