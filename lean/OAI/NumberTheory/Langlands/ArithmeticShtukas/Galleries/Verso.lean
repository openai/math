module

public import OAI.NumberTheory.Langlands.Serre.AbelDefs
public import OAI.NumberTheory.Langlands.AbelOp
import OAI.NumberTheory.Langlands.Serre.AbelBasic
import OAI.NumberTheory.Langlands.OpExact

/-!
# Quotient on the other side

Op of a Serre quotient exhibits a Serre quotient.
Opposite carrier and arrows are definitionally unchanged.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galleries

open scoped Ac

section
variable {C : Ac}

def versoData (d : Serre.Data C) : Serre.Data C.op where
  Hom X Y := d.Hom Y.unop X.unop
  group X Y := d.group Y.unop X.unop
  seq f g := d.seq g f
  map f := d.map f.unop
  map_seq f g := d.map_seq g.unop f.unop
  map_add f g := d.map_add f.unop g.unop
  id_seq := fun f => d.seq_id f
  seq_id := fun f => d.id_seq f
  seq_assoc f g h := (d.seq_assoc h g f).symm
  add_seq f f' g := d.seq_add g f f'
  seq_add f g g' := d.add_seq g g' f

variable [Abel C]

def verso (S : Serre C) : Serre C.op where
  null X := S.null X.unop
  zero := S.zero
  exact := by intro _ _ _ _ _ h; exact (S.exact (ShortExactA.unop_iff.mpr h)).trans and_comm

variable {S : Serre C} (Q : S.Quo)

/-- DefEq: `(versoQuo Q).cat` = `Q.cat.op` (its Abel model too);
the quotient functor is `Q.F.op`. -/
def versoQuo : (verso S).Quo where
  data := versoData Q.data
  abelCat' := inferInstanceAs (Abel Q.cat.op)
  exact' := by exact Q.F.exact_op.mpr Q.exact
  null_iff' X := Q.null_iff X.unop
  roof' := by
    intro X Y g
    change Mor (Q.F X.unop).op (Q.F Y.unop).op at g
    obtain ⟨A,s,f,w,h⟩ := Q.left_roof g.unop
    have iso := (Q.F.map s).isIso_op.mpr (Q.map_isIso w)
    exact ⟨A.op, s.op, f.op, ⟨iso.monic, iso.epic⟩, h⟩

theorem versoQuo_cat : (versoQuo Q).cat = Q.cat.op := rfl

theorem versoQuo_fun : (versoQuo Q).F = Q.F.op := rfl

end

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galleries
