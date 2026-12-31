module

public import OAI.NumberTheory.Langlands.TensorPortBasic
public import OAI.NumberTheory.Langlands.TensorInsert
import OAI.NumberTheory.Langlands.AcBasic

/-! # Ports act via cylinder actions -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} [Tensor C] {P : C → Type*} {X Y Z : C}

namespace CylAction

variable (A : CylAction P)

/-- Transport along ports. This is total without validity; the computation
rule requires validity. -/
def port (p : Port X Y) (a : P X) : P Y :=
  let t := (Quotient.out p : PortRep X Y)
  A.map t.iso (A.cyl t.passive a)

variable {A} (hA : A.Valid)
include hA

theorem Valid.port_mk (Z : C) (e : IsoA (X ⊗ₒ Z) Y) (a : P X) :
    A.port (.mk Z e) a = A.map e (A.cyl Z a) := by
  let t : PortRep X Y := Quotient.out (Port.mk Z e)
  have ht : Port.mk t.passive t.iso = Port.mk Z e := Quotient.out_eq _
  obtain ⟨i, hi⟩ := Port.mk_eq_mk.mp ht
  have hh : ((IsoA.refl X).tensor i).trans e = t.iso := IsoA.ext hi
  change A.map t.iso _ = _
  rw [← hh, hA.trans, hA.natural, hA.refl]

theorem Valid.port_ofIso (e : IsoA X Y) (a : P X) :
    A.port (.ofIso e) a = A.map e a := by
  rw [Port.ofIso, hA.port_mk, hA.trans, hA.unit]

theorem Valid.port_inl (a : P X) (Y : C) :
    A.port (.inl _ Y) a = A.cyl Y a := by
  rw [Port.inl, hA.port_mk, hA.refl]

theorem Valid.port_refl (a : P X) : A.port (.refl X) a = a := by
  rw [Port.refl, hA.port_ofIso, hA.refl]

theorem Valid.port_trans (p : Port X Y) (q : Port Y Z) (a : P X) :
    A.port (p.trans q) a = A.port q (A.port p a) := by
  cases p; cases q
  rw [Port.trans_mk, hA.port_mk, hA.port_mk, hA.port_mk,
    ← hA.assoc, hA.trans, hA.trans, ← hA.trans (tAssoc ..), IsoA.self_trans_symm,
    hA.refl, hA.natural]

end CylAction
end OAI.NumberTheory.Langlands
