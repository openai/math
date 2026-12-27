module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.OpticImpl
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.OpticAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Wake

/-!
# Optic accessor
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category
namespace BSD.P4.Basin

open SharedCat P3.Stars Shore Rect

variable (B : Basin)
variable {C : Type*} [Category* C] [Abelian C]
variable (J : Air B.R ⥤ C) [J.Additive]
variable {p : Site} {Y Z : Primary} (y : p.Admits Y) (z : p.Admits Z)

lemma ghost_see (s : B.Rim) (I) :
    (B.ghost J y).see s I =
      B.back.wave (Air.lee J) p.S Y (B.rim_here s) I := by
  rfl

end BSD.P4.Basin

end OAI.NumberTheory.BirchSwinnertonDyer
