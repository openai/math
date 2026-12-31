module

public import OAI.NumberTheory.Langlands.DG.VerticalAction

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG


namespace Diag

open Shape

variable {K : Shape} {D : DGCat} {X Y Z : Diag K D}

/-- Vertical map. -/
def Thin (p : (K ⤇ D).hom X Y) : Prop := Vertical (co p)

theorem Thin.add {p q : (K ⤇ D).hom X Y} (hp : Thin p) (hq : Thin q) : Thin (p+q) := by
  rw [Thin,map_add]
  exact Vertical.add hp hq

theorem Thin.ext {p q : (K ⤇ D).hom X Y} (hp : Thin p) (hq : Thin q)
    (e : ∀ i, (vert D i).map p = (vert D i).map q) : p = q :=
  vertical_ext hp hq e

theorem thin_id (X : Diag K D) : Thin ((K ⤇ D).id X) := vertical_unit

theorem thin_strict (x : ∀ i, D.Z (X.ob i) (Y.ob i)) (nat) :
    Thin (strict X Y x nat).1 := by
  erw [Thin,strict,co_vertex]
  exact vertical_vertexCo _

theorem Thin.eval {p : (K ⤇ D).hom X Y} (hp : Thin p)
    (q : (K ⤇ D).hom Y Z)
    {m} (dp : Deg m p) {i j} (a : K.edge i j) :
    Diag.eval ((K ⤇ D).comp q p) a =
      D.comp (Diag.eval q ((K.edge _ _).signs m a)) ((vert D i).map p) := by
  change val (co ((K ⤇ D).comp q p)) a = _
  rw [co_comp, Vertical.eq_vertexCo hp (deg_co_iff.mpr dp)]
  exact val_conv_vertex ..

theorem Thin.comp {q : (K ⤇ D).hom Y Z} {p : (K ⤇ D).hom X Y}
    (hq : Thin q) (hp : Thin p) {m} (dq : Deg m q) :
    Thin ((K ⤇ D).comp q p) := by
  rw [Thin,co_comp]
  exact Vertical.conv hq hp (deg_co_iff.mpr dq)

end Diag
end OAI.NumberTheory.Langlands.DG
