module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Fold
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.FaceLimit.Exact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Post

/-!
Exactness of formal faces, wrappers for Fold.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw


open _root_.CategoryTheory CategoryTheory Limits Stars

namespace Fold

variable {n : Node} {live : Set ℝ}
  {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasLimitsOfSize.{0,0} D] [AB5StarOfSize.{0,0} D]
variable {F : C ⥤ D} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

variable {X Y Z : n.Site live ⥤ C}
  (A : Fold F X) (B : Fold F Y) (E : Fold F Z)

lemma epi_proj (hX : Regular X (n.base live)) (s a) (e : a.val.face = s) :
    Epi (A.proj a e.ge) :=
  A.limit.epi_proj (hX.post F) s a e

lemma isSES_face (hX : Regular X (n.base live)) (s : Finset ℝ)
    (f : X ⟶ Y) (g : Y ⟶ Z)
    (h : ∀ a, a.val.face = s → IsSES (f.app a) (g.app a)) :
    IsSES ((A.map B le_rfl f).app s) ((B.map E le_rfl g).app s) :=
  A.limit.isSES_face B.limit E.limit (hX.post F) B.subdiv E.subdiv
    s (Functor.whiskerRight f F) (Functor.whiskerRight g F)
    fun a e => (h a e).map F

lemma isSES (hX : Regular X (n.base live)) {f : X ⟶ Y} {g : Y ⟶ Z}
    (h : IsSES f g) :
    IsSES (A.map B le_rfl f) (B.map E le_rfl g) :=
  .of_app fun s => A.isSES_face B E hX s f g fun a _ => h.app a

end Fold

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
