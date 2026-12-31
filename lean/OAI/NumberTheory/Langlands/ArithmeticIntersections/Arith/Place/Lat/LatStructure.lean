module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lat.LatBT
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormStructure
import OAI.NumberTheory.Langlands.AF.AFIso

/-!
# Action of bundle isomorphisms on local lattices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lat

open scoped Ac

variable {R : Arith} {v : R.Place} {A B C D : R.B}

def act (e : IsoA A B) : v.Lat (R.asBundle A) → v.Lat (R.asBundle B) :=
  changeBase (R.gen.iso (X := A) (Y := B) e) (by
    change v.Near (R.genForm B) ((R.genForm A).reframe _)
    simpa only [reframe_gen_iso] using Near.refl v (R.genForm B))

@[simp] theorem form_act (e : IsoA A B) (x : v.Lat (R.asBundle A)) :
    (act e x).form = x.form.reframe (R.gen.iso (X := A) (Y := B) e) := rfl

@[simp] theorem act_zero (e : IsoA A B) : act (v := v) e 0 = 0 :=
  form_injective (R.reframe_gen_iso e)

variable (x : v.Lat (R.asBundle A)) (y : v.Lat (R.asBundle B)) (z : v.Lat (R.asBundle C))

@[simp] theorem act_refl : act (.refl A) x = x := by
  apply form_injective
  rw [form_act, AF.iso_refl]
  exact Form.reframe_refl ..

theorem act_trans (e : IsoA A B) (f : IsoA B C) :
    act (e.trans f) x = act f (act e x) := by
  apply form_injective
  rw [form_act, AF.iso_trans, Form.reframe_trans]
  rfl

theorem act_shift (e : IsoA A B) (t : ℝ) :
    act e (BT.shift x t) = BT.shift (act e x) t :=
  form_injective (Form.shift_reframe ..)

theorem act_mono (e : IsoA A B) : Monotone (act (v := v) e) :=
  fun _ _ h => Form.reframe_mono h _

theorem rank_act (e : IsoA A B) : Ranked.rk (act e x) = Ranked.rk x := by
  rw [rank_eq, rank_eq, form_act, Form.deg_reframe]
  have h : (R.asBundle A).deg = (R.asBundle B).deg := R.deg_iso (R.obj.iso e)
  rw [h]

theorem act_bip (e : IsoA A C) (f : IsoA B D) :
    act (bip.iso e f) (x.bip y) = (act e x).bip (act f y) := by
  apply form_injective
  rw [form_act, gen_iso_bip]
  exact (Form.bip_reframe ..).symm

theorem act_tensor (e : IsoA A C) (f : IsoA B D) :
    act (e.tensor f) (x.tensor y) = (act e x).tensor (act f y) := by
  apply form_injective
  rw [form_act, gen_iso_tensor]
  exact (Form.tensor_reframe ..).symm

theorem act_assoc :
    act (bip.assoc A B C) ((x.bip y).bip z) = x.bip (y.bip z) := by
  apply form_injective
  rw [form_act, gen_iso_assoc]
  exact Form.reframe_assoc ..

theorem act_swap :
    act (bip.swap A B) (x.bip y) = y.bip x := by
  apply form_injective
  rw [form_act, gen_iso_swap]
  exact Form.reframe_swap ..

theorem act_bipTensor :
    act ((tRight C).bipIso A B) ((x.bip y).tensor z) = (x.tensor z).bip (y.tensor z) := by
  apply form_injective
  rw [form_act, gen_iso_bipTensor]
  exact Form.reframe_bipTensor ..

theorem act_tensorBip :
    act ((tLeft A).bipIso B C) (x.tensor (y.bip z)) = (x.tensor y).bip (x.tensor z) := by
  apply form_injective
  rw [form_act, gen_iso_tensorBip]
  exact Form.reframe_tensorBip ..

theorem act_tAssoc :
    act (tAssoc A B C) ((x.tensor y).tensor z) = x.tensor (y.tensor z) := by
  apply form_injective
  rw [form_act, gen_iso_tAssoc]
  exact Form.reframe_tAssoc ..

theorem act_tBraid :
    act (tBraid A B) (x.tensor y) = y.tensor x := by
  apply form_injective
  rw [form_act, gen_iso_tBraid]
  exact Form.reframe_tBraid ..

theorem act_tLUnit :
    act (tLUnit A) ((0 : v.Lat R.unit).tensor x) = x := by
  apply form_injective
  rw [form_act, gen_iso_tLUnit]
  exact Form.reframe_tLUnit ..

theorem act_tRUnit :
    act (tRUnit A) (x.tensor (0 : v.Lat R.unit)) = x := by
  apply form_injective
  rw [form_act, gen_iso_tRUnit]
  exact Form.reframe_tRUnit ..

variable {U V : R.Bundle} (u : v.Lat U) (w : v.Lat V)

theorem bip_shift (t : ℝ) :
    (BT.shift u t).bip (BT.shift w t) = BT.shift (u.bip w) t :=
  form_injective (Form.shift_bip ..).symm

theorem shift_tensor (t : ℝ) :
    (BT.shift u t).tensor w = BT.shift (u.tensor w) t :=
  form_injective (Form.shift_tensor ..)

theorem tensor_shift (t : ℝ) :
    u.tensor (BT.shift w t) = BT.shift (u.tensor w) t :=
  form_injective (Form.tensor_shift ..)

@[simp] theorem zero_bip_zero : (0 : v.Lat U).bip (0 : v.Lat V) = 0 :=
  form_injective (Bundle.bip_form ..)

@[simp] theorem zero_tensor_zero : (0 : v.Lat U).tensor (0 : v.Lat V) = 0 :=
  form_injective (Bundle.tensor_form ..)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lat
