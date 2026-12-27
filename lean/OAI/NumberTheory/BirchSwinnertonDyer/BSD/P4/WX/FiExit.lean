module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FiTest
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Stage

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open _root_.CategoryTheory CategoryTheory P2 SharedCat
variable {C : Context} {W : WX C}

attribute [local instance] Vec.pushComp

lemma samePush_exitFi (W : WX C) (p : Nat.Primes) :
    Vec.SamePush
      ((Glass.towerIntPlus C.R p).change W ⋙ (Glass.towerIncPlus C.R p).change W)
      ((Glass.towerPlus C.R p).change W) := by
  apply -synthAssignedInstances Vec.SamePush.symm
  apply -synthAssignedInstances Vec.to_pair
  have t : Vec.SamePush
      ((Glass.towerIntPlus C.R p).pushVP W ⋙ (Glass.towerIncPlus C.R p).pushVP W)
      (((Glass.towerIntPlus C.R p).trans (Glass.towerIncPlus C.R p)).pushVP W) :=
    .of_unit rfl .rfl
  have h {g g' : Glass C.R} (e : g = g') :
      HEq (g.pushVP W) (g'.pushVP W) ∧
      HEq (Vec.push (g.pushVP W) Vec.one) (Vec.push (g'.pushVP W) Vec.one) := by
    subst g'; exact ⟨.rfl,.rfl⟩
  have v := h (Glass.towerPlus_eq C.R p)
  exact t.trans (.of_unit (eq_of_heq v.1) v.2)

private lemma model_exitFi (W : WX C) (p : Nat.Primes) (w) :
    (Sh.push ((Glass.towerIncPlus C.R p).change W)).obj
      (W.XG (.towerIntPlus _ p) w) = W.XG (.towerPlus _ p) w := by
  rw [XG_def,XG_def]
  exact (Sh.push_comp_obj (W.samePush_exitFi p).eq.symm _).symm

namespace Tray
variable (x y : W.Tray) (p : Nat.Primes)

noncomputable def exitFi :
    Txn ((Glass.towerIncPlus C.R p).change W) (.id _) (x.slotFi p) (x.slotF p) := by
  exact Txn.canonSlot _ (model_exitFi W p _) _

lemma same_exitFi :
    ((x.enterFi p).trans (x.exitFi p)).Same (x.pushSlot (.towerPlus _ p)) := by
  have h := Txn.canonSlot_trans x.ps (W.samePush_exitFi p).eq
    (W.XG_trans (.clear _) (Glass.towerIntPlus _ p) x.w).symm (model_exitFi W p _)
  exact (Txn.Same.change _ _).trans (.of_eq h.symm)

lemma pt_exitFi (u : Pt x.slot) :
    (x.exitFi p).pt ((x.enterFi p).pt u) = (x.pushSlot (.towerPlus _ p)).pt u :=
  (Txn.pt_trans (x.enterFi p) (x.exitFi p) u).symm.trans
    ((x.same_exitFi p).pt (W.samePush_exitFi p) _)

variable {d : W.T}

noncomputable def outSat (f : Sat (x.slotFi p) (y.slotFi p) d) :
    Sat (x.slotF p) (y.slotF p) d := by
  exact Txn.canonCast (model_exitFi W p _) (model_exitFi W p _) f

lemma rel_outSat (f : Sat (x.slotFi p) (y.slotFi p) d) :
    (x.exitFi p).Rel (y.exitFi p) f (x.outSat y p f) := by
  exact Txn.rel_canonCast ..


@[expose] def out (f : x.slotFi p ⟶ y.slotFi p) :
    x.slotF p ⟶ y.slotF p :=
  (x.outSat y p (.ofNat f)).nat

lemma rel_out (f : x.slotFi p ⟶ y.slotFi p) :
    (x.exitFi p).NatRel (y.exitFi p) f (x.out y p f) := by
  simpa only [out, Sat.nat_ofNat] using (x.rel_outSat y p (.ofNat f)).nat



@[expose] def PaidFi (f : x.slotF p ⟶ y.slotF p) : Prop :=
  ∃ i : x.slotFi p ⟶ y.slotFi p, (x.exitFi p).NatRel (y.exitFi p) i f

end Tray
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
