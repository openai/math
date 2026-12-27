module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Move
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.StepTame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.SpinControl

/-! # Width reset on primary stars -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon

open _root_.CategoryTheory CategoryTheory P2 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Wide Depth

variable {C : Context} {v : Place ℚ}

section
variable {X Y : Ribbon}
variable (hx : X.Valid C) (hy : Y.Valid C) (h : Reset X Y v)

abbrev dropCost (X Y : Ribbon) (v : Place ℚ) : Wide.Pole (Place ℚ) :=
  Finsupp.single v (X.resetFee v Y.width)

def Valid.winT (h : Reset X Y v) (A : Primary) :
    (hx.calm A).toTide ⟶ (hy.calm A).toTide where
  app q := res C (X.prim A q) (Y.prim A q)
  comm e := (primary_le_link hx e A).comm ((h.tag _).link (hx.tag _) (hy.tag _))
    ((h.tag _).link (hx.tag _) (hy.tag _)) (primary_le_link hy e A)

lemma Valid.win_flat (A : Primary) : Calm.Flat (hx.winT hy h A) (X.dropCost Y v) :=
  fun _ => (h.tag _).fits (hx.tag _) (hy.tag _)

end

namespace Ctrl
variable {I : Type} {u : I → ℝ} {X Y : I → Ribbon} (hx : Ctrl C u X) (hy : Ctrl C u Y)

lemma still_win (h : ∀ i, Reset (X i) (Y i) v) (A : Primary) :
    Calm.Still u (fun i => (hx.valid i).shore A) (fun i => (hy.valid i).shore A)
      (fun i => (hx.valid i).winT (hy.valid i) (h i) A)
      (fun i => (X i).dropCost (Y i) v) where
  source := hx.shore_tame A
  target := hy.shore_tame A
  small := (hx.resetCost hy h).2.smallPole
  flat i := (hx.valid i).win_flat (hy.valid i) (h i) A
  steady := by
    intro J w r e q mq
    obtain ⟨_,⟨l,k⟩,b⟩ := (((boost_poly w).and e.boost).and mq.boost).exists
    exact (reset_tame ((hx.reindex r k).prim A b) ((hy.reindex r k).prim A b)
      (fun _ => (h _).tag _)).mono l

end Ctrl

namespace Valid
variable {X Y : Ribbon} (hx : X.Valid C) (hy : Y.Valid C)

/-- The calm arrow returning from a width reset. -/
def dropBack (h : Reset X Y v) (A : Primary) : hy.calm A ⟶ hx.calm A :=
  Calm.ofSingle (hy.winT hx h.symm A)
    ⟨_,(Ctrl.const _ hy).still_win (Ctrl.const _ hx) (fun _ => h.symm) A⟩

variable (h : Reset X Y v) (A : Primary)

lemma fits_dropBack : Calm.Fits (hx.dropBack hy h A) (Y.dropCost X v) :=
  hy.win_flat hx h.symm A

lemma dropBack_symm :
    hy.dropBack hx h.symm A ≫ hx.dropBack hy h A = 𝟙 _ :=
  Calm.ext_app 0 <|
    (((h.tag _).link (hx.tag _) (hy.tag _)).comp ((h.symm.tag _).link (hy.tag _) (hx.tag _))).trans
      (res_self (hx.tag _))

lemma dropBack_coeff {A B} (f : A ⟶ B) :
    hx.dropBack hy h A ≫ hx.coeff f = hy.coeff f ≫ hx.dropBack hy h B :=
  Calm.ext_app 0 <|
    ((h.symm.tag _).link (hy.tag _) (hx.tag _)).naturality
      ((h.symm.tag _).link (hy.tag _) (hx.tag _))
      (primary_has hy f.hom 0) (primary_has hx f.hom 0) .rfl

end Valid
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon
