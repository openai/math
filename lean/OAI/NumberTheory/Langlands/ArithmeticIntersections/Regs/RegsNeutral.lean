module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Regs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCat

/-! # Registers in the neutral category -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Regs

open scoped SG

variable {Γ : SG} {R : Arith}

def isoN {X Y : R.N} (e : IsoA (R.nIncl X) (R.nIncl Y)) : IsoA X Y :=
  ⟨e.hom,e.inv,e.hom_inv,e.inv_hom⟩

theorem hom_congr {A B : Row R.B} {e f : GA A.toCore B.toCore} (h : e = f) :
    (Row.Iso.ofCore e).hom = (Row.Iso.ofCore f).hom :=
  by rw [h]

variable [R.NeutralTensor] (r : Regs Γ R)

@[instance_reducible]
def onNeutral : SGFun Γ R.N.core where
  obj X := (r.neutral X).inN
  map g := isoN (r.iso g).toIsoA
  map_id X := core_ext_aux (hom_congr (r.map_id X))
  map_seq f g := core_ext_aux (hom_congr (r.map_seq f g))
  mul X Y := isoN (r.mulIso X Y).toIsoA
  unit := isoN r.unitIso.toIsoA
  mul_nat f g := core_ext_aux (hom_congr (r.mul_nat f g))
  assoc X Y Z := core_ext_aux (hom_congr (r.assoc X Y Z))
  braid X Y := core_ext_aux (hom_congr (r.braid X Y))
  lunit X := core_ext_aux (hom_congr (r.lunit X))
  runit X := core_ext_aux (hom_congr (r.runit X))

theorem onNeutral_rank (X) : R.rank (R.ofN (r.onNeutral X)).gen = 1 :=
  r.dim X

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Regs
