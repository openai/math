module

public import OAI.NumberTheory.BSD.RADCOM.C02.Print.Press
public import OAI.NumberTheory.BSD.RADCOM.C02.Print.Sane
import OAI.NumberTheory.BSD.RADCOM.C02.Print.Concrete

/-!
# Local printer factory

Reduce realization and sanity claims to the table pairing laws (`Factory`).
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Print
open Stamp Moment

public class Factory : Prop where
  press {I : Type 1} [Nonempty I] {K τ : Type} [Field K] [CharZero K]
      {S : Setup K I} {D : Decor τ} {s : Spec S} (r : Ribbon s D) (T : Table S) :
    ∃ G : T.Bond D, Table.Press r G

public theorem printers [Factory] [Glue.API] : Goal where
  realize {I} _ _ _ _ _ S _ _ r := by
    obtain ⟨T⟩ := table_exists S
    obtain ⟨_, h⟩ := Factory.press r T
    exact h.realize

namespace Factory

open Layout OAI.NumberTheory.HeckeWeil.G PP
open scoped ENNReal

variable {I : Type 1} [Nonempty I] {K τ : Type} [Field K] [CharZero K]
    {S : Setup K I} {D : Decor τ} {s : Spec S} {r : Ribbon s D}
    {F : Printer S D} [F.Ink] {G : F.table.Bond D} {A B : Rows I}

variable (t : F.Tested r) (H : Table.Press r G)

include t H in
theorem link {J} (hJ : 0 < J) (L) (x y : F.X A) :
    (F.bare A).Q x y J = (G.desk A L).Q x (F.pad L y) J := by
  refine Eq.trans ?_ (H.pad x y L J).symm
  obtain ⟨x, hx, rfl⟩ := Printer.Ink.repr (F := F) x
  obtain ⟨y, hy, rfl⟩ := Printer.Ink.repr (F := F) y
  exact (t.bare hJ hx hy).trans (H.bare hJ hx hy).symm

omit [Nonempty I] in
lemma mix_tr (P : Slots) (g h : P.GLQ)
    (tr : ∀ i j, entry P h i j = entry P g.symm j i) :
    (Mat.mix P h (A := A)).tr = Mat.mix P g.symm := by
  classical
  ext i ⟨a,x⟩ ⟨b,y⟩
  simp [Mat.mix, Mat.prod_apply, Matrix.one_apply]
  exact if_congr eq_comm (tr ..) rfl

variable (F)

lemma mixer (P : Slots) (g : P.GLQ) (x : F.X (copies P A)) :
    F.pad empty (F.mix P g x) = (F.table.right D).mix P g (F.pad empty x) := by
  rw [F.pad_mix]
  exact (F.table.right_mix ..).symm

variable {F}

include H in
lemma adj {J} (hJ : 0 < J) (f : Mat A A) (x : F.X A) (y : F.Y A empty) :
    (G.desk A empty).Q ((F.table.left τ).push (L := empty) f x) y J =
      (G.desk A empty).Q x ((F.table.right D).push f.tr y) J :=
  (ENNReal.mul_right_inj
    (ENNReal.ofReal_pos.mpr (mass_pos A)).ne' ENNReal.ofReal_ne_top).mp
    ((H.laws.scale hJ).adj .rfl f x y)

include t H
theorem mix (P : Slots) {J} (hJ : 0 < J) (g h : P.GLQ)
    (tr : ∀ i j, entry P h i j = entry P g.symm j i) (x y : F.X (copies P A)) :
    (F.bare _).Q (F.mix P h x) (F.mix P g y) J = (F.bare _).Q x y J := by
  rw [link t H hJ empty, link t H hJ empty]
  have e : F.mix P h x = (F.table.left τ).mix P h (L := empty) x :=
    (F.table.left_mix ..).symm
  rw [e, Tile.mix, adj H hJ, mix_tr P g h tr]
  have c : F.mix P g.symm (F.mix P g y) = y := F.table.mix_cancel ..
  congr 2
  exact (mixer F _ _ _).symm.trans (congrArg _ c)

variable [Glue.API]

theorem sane : F.Sane where
  Q_prod hJ _ _ _ _ h k := by
    rw [link t H hJ empty] at h k
    rw [link t H hJ (empty ++ₗ empty), link t H hJ empty, link t H hJ empty,
      F.pad_prod]
    exact H.laws.ten hJ h k
  Q_perm hJ g x y := by
    rw [link t H hJ empty, link t H hJ empty, F.pad_perm g (.refl _)]
    refine Eq.trans ?_ ((Glue.API.full H.laws).Q_gate hJ g x _)
    congr 2
    · exact (F.table.act_gate ..).symm
    · exact (F.table.actY_gate ..).symm
  Q_stk P A _ hJ x y := by
    simp only [link t H hJ empty, F.pad_stk]
    rw [← (Glue.API.full H.laws).Q_stack hJ P x]
    rw [F.table.left_stack, F.table.right_stack, mul_comm, ENNReal.mul_div_cancel_right]
    · rfl
    · positivity
    · simp
  Q_mix P _ _ hJ := mix t H P hJ

end Factory

public theorem saneGoal [Factory] [Glue.API] : SaneGoal where
  sane {I} _ _ _ _ _ _ _ _ F r _ t := by
    obtain ⟨_, h⟩ := Factory.press r F.table
    exact Factory.sane t h

end OAI.NumberTheory.BSD.RADCOM.Print
