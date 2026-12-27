module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Charge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Buffer

/-!
# Ribbon switches: shapes and fees
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon

open P3.Stars P2

/-- Compatibility for a basic switch: move any word and restrict
to a smaller mask (also allow base increase). -/
structure Switch (X Y : Ribbon) : Prop where
  star : X.star ≤ Y.star
  base : X.base ≤ Y.base
  coeff : X.star.Switch Y.star X.coeff Y.coeff

/-- Canonical fee for switching X→Y. -/
abbrev switchFee (X Y : Ribbon) :=
  X.star.switchFee Y.star X.coeff

/-- Charge part of `switchFee`. -/
abbrev charge (X Y : Ribbon) :=
  X.star.charge Y.star X.coeff

variable {X Y : Ribbon}

lemma switchFee_same (e : X.star.root = Y.star.root) : X.switchFee Y = 1 :=
  Aster.switchFee_same _ e

lemma charge_same (e : X.star.root = Y.star.root) : X.charge Y = 0 :=
  Aster.charge_same _ e

lemma switchFee_apply (X Y) (v a) :
    switchFee X Y v a = X.star.shiftFee Y.star v a + charge X Y v := rfl

lemma switchFee_pay (X Y) (a) :
    (switchFee X Y).pay a = (X.star.shiftFee Y.star).pay a + charge X Y :=
  Spoke.switchFee_pay ..

@[simp] lemma switchFee_self (X) : switchFee X X = 1 := switchFee_same rfl

@[simp] lemma charge_self (X) : charge X X = 0 := charge_same rfl

lemma switchFee_tag (X Y : Ribbon) (x y) :
    switchFee (X.tag x) (Y.tag y) = X.star.switchFee Y.star x := rfl

lemma charge_tag (X Y : Ribbon) (x y) :
    charge (X.tag x) (Y.tag y) = X.star.charge Y.star x := rfl

lemma switchFee_scalar (X Y : Ribbon) :
    switchFee (X.tag 1) (Y.tag 1) = X.star.shiftFee Y.star :=
  Spoke.switchFee_one ..

lemma charge_scalar (X Y : Ribbon) : charge (X.tag 1) (Y.tag 1) = 0 := rfl

lemma switchFee_primary (X Y : Ribbon) (A a b) :
    switchFee (X.prim A a) (Y.prim A b) = X.star.primaryFee Y.star A := rfl

lemma charge_primary (X Y : Ribbon) (A a b) :
    charge (X.prim A a) (Y.prim A b) = X.star.cost Y.star A := rfl

lemma Restrict.switch (h : Restrict X Y) : Switch X Y :=
  ⟨h.star,h.base,by rw [Aster.switch_same h.root,h.coeff]; exact Wrd.rise_refl _⟩

namespace Switch

@[simp] lemma refl (X) : Switch X X := (Restrict.refl X).switch

lemma shape (h : Switch X Y) : X.coeff.ι = Y.coeff.ι := h.coeff.shape_eq

lemma fee_tgt (h : Switch X Y) :
    X.switchFee Y = X.star.switchFee Y.star Y.coeff :=
  h.coeff.switchFee _

lemma charge_tgt (h : Switch X Y) :
    X.charge Y = X.star.charge Y.star Y.coeff :=
  h.coeff.charge _

lemma tag {x y} (le : X.star ≤ Y.star) (base : X.base ≤ Y.base)
    (c : X.star.Switch Y.star x y) : Switch (X.tag x) (Y.tag y) :=
  ⟨le,base,c⟩

lemma scalar (le : X.star ≤ Y.star) (base : X.base ≤ Y.base) :
    Switch (X.tag 1) (Y.tag 1) :=
  tag le base Wrd.Match.one

lemma primary (le : X.star ≤ Y.star) (base : X.base ≤ Y.base)
    {a b} (c : X.star.CanSwitch Y.star a b) (A) :
    Switch (X.prim A a) (Y.prim A b) :=
  tag le base (c.plus A)

lemma rise (X : Ribbon) {x y} (r : Wrd.Rise x y) :
    Switch (X.tag x) (X.tag y) :=
  tag le_rfl le_rfl ((Aster.switch_same rfl).mpr r)

lemma primary_le (X : Ribbon) {a b} (le : a ≤ b) (A) :
    Switch (X.prim A a) (X.prim A b) :=
  primary le_rfl le_rfl (Aster.canSwitch_same rfl le) A

end Switch

/-- Fee for resetting X to Y at v. -/
abbrev resetShift (X Y : Ribbon) (v : Place ℚ) :=
  Wide.Fee.shift (Finsupp.single v (X.resetFee v Y.width))

lemma resetShift_apply (X Y v a) :
    resetShift X Y v v a = a + X.resetFee v Y.width := by
  simp [resetShift]

lemma resetShift_away {v w} (X Y) (h : w ≠ v) :
    resetShift X Y v w = 1 := by
  simp [resetShift,Finsupp.single_eq_of_ne h]

variable (X : Ribbon) (v : Place ℚ)

lemma Reset.reset (b : ℝ → ℝ) (hb : ∀ i, i ∉ X.leaves → b i = X.width i) :
    Reset X (X.reset v b) v :=
  ⟨rfl,rfl,fun i hi => (X.reset_of_eq v b (hb i hi)).symm,
    fun i => by rw [width_reset]; rfl⟩

lemma Reset.adjust : Reset X (X.adjust v) v :=
  reset X v _ (fun _ => X.target_off)

lemma Reset.raise : Reset X (X.raise v) v :=
  reset X v _ (fun _ => X.raised_off)

lemma Restrict.raise : Restrict X (X.raise v) :=
  ⟨le_rfl,rfl,rfl,X.le_raise v⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon
