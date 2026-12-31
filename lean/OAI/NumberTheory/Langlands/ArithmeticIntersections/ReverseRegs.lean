module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Regs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalBundle
public import OAI.NumberTheory.Langlands.ReversalNeutral

/-! Reversal of register systems, at arbitrary groupoids. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Arith
open scoped Ac SG

variable {R : Arith} {S : Arith}

namespace Arith.Reversal

variable (d : Reversal R S)

@[instance_reducible] def revRow (A : Row R.B) : Row S.B :=
  (d.bundle A.bdl).row (by rw [d.rank_bundle]; exact A.rank_pos_bdl)

def revRowIso {A B : Row R.B} (e : A.Iso B) : (d.revRow A).Iso (d.revRow B) :=
  ⟨(d.b.iso e.toIsoA).symm, rfl⟩

@[instance_reducible] def revRows : SGFun (Row.core R.B) (Row.core S.B) where
  obj := d.revRow
  map f := d.revRowIso f
  map_id A := Row.Iso.ext (d.b.map_aid (Row.ofCore A).obj)
  map_seq f g := Row.Iso.ext (d.b.map_seq (Row.Iso.ofCore g).inv (Row.Iso.ofCore f).inv)
  mul A B := ⟨d.bt.mul (Row.ofCore A).obj (Row.ofCore B).obj, rfl⟩
  unit := ⟨d.bt.unit, rfl⟩
  mul_nat f g := Row.Iso.ext (d.bt.mul_nat (Row.Iso.ofCore f).inv (Row.Iso.ofCore g).inv)
  assoc A B C := Row.Iso.ext (d.bt.assoc (Row.ofCore A).obj (Row.ofCore B).obj (Row.ofCore C).obj)
  braid A B := Row.Iso.ext (d.bt.braid (Row.ofCore A).obj (Row.ofCore B).obj)
  lunit A := Row.Iso.ext (d.bt.lunit (Row.ofCore A).obj)
  runit A := Row.Iso.ext (d.bt.runit (Row.ofCore A).obj)

end Arith.Reversal

namespace Regs

variable {Γ : SG} (r : Regs Γ R) (d : Reversal R S)

@[instance_reducible] def reverse : Regs Γ S where
  toSGFun := r.toSGFun.seq d.revRows
  neutral A := d.neutral (r.neutral A)
  dim A := (d.rank_bundle (r.row A).bdl).trans (r.dim A)

theorem reverse_bdl (A) : ((r.reverse d).row A).bdl = d.bundle (r.row A).bdl := rfl

theorem reverse_iso {A B} (g : GA A B) :
    ((r.reverse d).iso g).bdlGen = (d.g.iso (r.iso g).bdlGen).symm :=
  IsoA.ext (d.map_map (r.row B).bdl (r.row A).bdl (r.iso g).bdlObj.inv)

theorem reverse_mulIso (A B) :
    ((r.reverse d).mulIso A B).bdlGen =
      (d.mul _ _).trans (d.g.iso (r.mulIso A B).bdlGen).symm := by
  let X := (r.row A).bdl
  let Y := (r.row B).bdl
  let Z := (r.row (A ⋄₉ B)).bdl
  let i : Mor Z.obj (X.tensor Y).obj := (r.mulIso A B).bdlObj.inv
  apply IsoA.ext
  change ((d.bundle X).tensor (d.bundle Y)).map (d.bundle Z)
      ((d.mulBundle X Y).hom ≫ₐ d.map Z (X.tensor Y) i) = _
  rw [Bundle.map_seq _ (d.bundle (X.tensor Y)), d.map_map, d.map_mulBundle_hom]
  rfl

theorem reverse_unitIso :
    (r.reverse d).unitIso.bdlGen = d.unit.trans (d.g.iso r.unitIso.bdlGen).symm := by
  let Z := (r.row Γ.one).bdl
  let i : Mor Z.obj R.unit.obj := r.unitIso.bdlObj.inv
  apply IsoA.ext
  change S.unit.map (d.bundle Z) (d.unitBundle.hom ≫ₐ d.map Z R.unit i) = _
  rw [Bundle.map_seq _ (d.bundle R.unit), d.map_map, d.map_unitBundle_hom]
  rfl

end Regs
end OAI.NumberTheory.Langlands.ArithmeticIntersections
