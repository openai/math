module
public import OAI.NumberTheory.BSD.MRP.BankOps
public import OAI.NumberTheory.BSD.C08.Slot.Core
import OAI.NumberTheory.BSD.C08.Slot.Action
import OAI.NumberTheory.BSD.Cat.Exact

/-!
# Using enlargements

This file supplies basic equations for enlargements of banks and
their actions, including for the standard spectator enlargements
`tensorLeft` and `tensorRight` from BankOps.
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.MRP
open ShaFiniteness Stage Obj

variable {C : Stage} [C.Tensor] {ι : Type}

section

variable [C.TensorVol] [C.Strict] {X Y : C.Obj}

theorem left_end_mul_right_end (a : X ⟶ₒ X) (b : Y ⟶ₒ Y) :
    (Slot.left X Y).end a * (Slot.right X Y).end b = a ⊗ₕ b := by
  rw [Slot.left_end, Slot.right_end]
  change _ ∘ₒ _ = _
  rw [← Hom.tens_comp, Hom.id_comp, Hom.comp_id]

theorem left_right_commute (a : X ⟶ₒ X) (b : Y ⟶ₒ Y) :
    Commute ((Slot.left X Y).end a) ((Slot.right X Y).end b) := by
  unfold Commute SemiconjBy
  rw [left_end_mul_right_end, Slot.left_end, Slot.right_end]
  change _ = _ ∘ₒ _
  rw [← Hom.tens_comp, Hom.id_comp, Hom.comp_id]

theorem Bank.inL_inR_commute (B : Bank C ι) (x : B.EndL) (y : B.EndR) :
    Commute (B.inL x) (B.inR y) := by
  show _ = _
  funext i j
  exact left_right_commute ..

end

variable {B B' B'' : Bank C ι}

namespace Enlarge

variable (e : Enlarge B B') (f : Enlarge B' B'')

/-! ## Composition, and slots of position pairs -/

section
variable [Slot.Core C]

theorem trans_refl : e.trans (refl B') = e :=
  ext (fun _ => Slot.id_comp _) (fun _ => Slot.id_comp _)

theorem refl_trans : (refl B).trans e = e :=
  ext (fun _ => Slot.comp_id _) (fun _ => Slot.comp_id _)

theorem trans_assoc {B''' : Bank C ι} (g : Enlarge B'' B''') :
    (e.trans f).trans g = e.trans (f.trans g) :=
  ext (fun _ => (Slot.comp_assoc ..).symm) (fun _ => (Slot.comp_assoc ..).symm)

variable (i j : ι)

theorem pair_comp_left :
    (e.pair i j).comp (Slot.left ..) = (Slot.left ..).comp (e.left i) :=
  Slot.tens_comp_left ..

theorem pair_comp_right :
    (e.pair i j).comp (Slot.right ..) = (Slot.right ..).comp (e.right j) :=
  Slot.tens_comp_right ..

theorem refl_pair : (refl B).pair i j = Slot.id _ := by
  apply Slot.ext_lr
  · rw [pair_comp_left, Slot.id_comp, refl_left, Slot.comp_id]
  · rw [pair_comp_right, Slot.id_comp, refl_right, Slot.comp_id]

theorem trans_pair : (e.trans f).pair i j = (f.pair i j).comp (e.pair i j) := by
  apply Slot.ext_lr
  · rw [Slot.comp_assoc, pair_comp_left, pair_comp_left, trans_left,
      ← Slot.comp_assoc, ← pair_comp_left, Slot.comp_assoc]
  · rw [Slot.comp_assoc, pair_comp_right, pair_comp_right, trans_right,
      ← Slot.comp_assoc, ← pair_comp_right, Slot.comp_assoc]

end

/-! ## Action on cuts -/

theorem cut_mono : Monotone e.cut := fun _ _ h i j => (e.pair i j).cut_mono (h i j)

theorem cut_top : e.cut ⊤ = ⊤ := funext fun i => funext fun j => (e.pair i j).cut_top

theorem cut_bot : e.cut ⊥ = ⊥ := funext fun i => funext fun j => (e.pair i j).cut_bot

theorem cut_sup (U V) : e.cut (U ⊔ V) = e.cut U ⊔ e.cut V :=
  funext fun i => funext fun j => (e.pair i j).cut_sup _ _

theorem cut_inf [C.TensorFlat] (U V) : e.cut (U ⊓ V) = e.cut U ⊓ e.cut V :=
  funext fun i => funext fun j => (e.pair i j).cut_inf _ _

section
variable [C.TensorVol] [C.TensorFlat] [C.Full] {κ : Sort*}

theorem cut_iSup (f : κ → B.Cut) : e.cut (⨆ i, f i) = ⨆ i, e.cut (f i) := by
  funext i j
  simp only [iSup_apply, cut_apply, Slot.cut_iSup]

theorem cut_iInf (f : κ → B.Cut) : e.cut (⨅ i, f i) = ⨅ i, e.cut (f i) := by
  funext i j
  simp only [iInf_apply, cut_apply, Slot.cut_iInf]

end

theorem cut_range (x : B.End) : e.cut x.range = (e.push x).range :=
  funext fun i => funext fun j => (e.pair i j).cut_range _

theorem cut_ker [C.TensorFlat] (x : B.End) : e.cut x.ker = (e.push x).ker :=
  funext fun i => funext fun j => (e.pair i j).cut_ker _

/-! ## Actions under composition -/

section
variable [C.TensorVol] [C.Strict]

theorem refl_pushL (x : B.EndL) : (refl B).pushL x = x :=
  funext fun _ => Slot.id_end _

theorem trans_pushL (x) : (e.trans f).pushL x = f.pushL (e.pushL x) :=
  funext fun _ => Slot.comp_end ..

theorem refl_pushR (x : B.EndR) : (refl B).pushR x = x :=
  funext fun _ => Slot.id_end _

theorem trans_pushR (x) : (e.trans f).pushR x = f.pushR (e.pushR x) :=
  funext fun _ => Slot.comp_end ..

variable [Slot.Core C]

theorem refl_push (x : B.End) : (refl B).push x = x := by
  funext i j
  rw [push_apply, refl_pair, Slot.id_end]

theorem trans_push (x) : (e.trans f).push x = f.push (e.push x) := by
  funext i j
  rw [push_apply, push_apply, push_apply, trans_pair, Slot.comp_end]

theorem refl_cut (U : B.Cut) : (refl B).cut U = U := by
  funext i j
  rw [cut_apply, refl_pair, Slot.id_cut]

theorem trans_cut (U) : (e.trans f).cut U = f.cut (e.cut U) := by
  funext i j
  rw [cut_apply, cut_apply, cut_apply, trans_pair, Slot.comp_cut]

theorem push_inL (x) : e.push (B.inL x) = B'.inL (e.pushL x) := by
  funext i j
  rw [push_apply, Bank.inL_apply, ← Slot.comp_end, pair_comp_left,
    Slot.comp_end, Bank.inL_apply, pushL_apply]

theorem push_inR (x) : e.push (B.inR x) = B'.inR (e.pushR x) := by
  funext i j
  rw [push_apply, Bank.inR_apply, ← Slot.comp_end, pair_comp_right,
    Slot.comp_end, Bank.inR_apply, pushR_apply]

end

/-! ## Spectators -/

variable [C.TensorVol]
variable (B) (X : C.Obj) (h : 0 < X.vol)

theorem tensorLeft_left (i) : (tensorLeft B X h).left i = Slot.right X _ := rfl

theorem tensorLeft_right (j) : (tensorLeft B X h).right j = Slot.id _ := rfl

theorem tensorRight_left (i) : (tensorRight B X h).left i = Slot.id _ := rfl

theorem tensorRight_right (j) : (tensorRight B X h).right j = Slot.left _ X := rfl

theorem tensorLeft_left_backed (i) : ((tensorLeft B X h).left i).Backed X :=
  Slot.backed_of _

theorem tensorRight_right_backed (j) : ((tensorRight B X h).right j).Backed X :=
  Slot.backed_of _

variable [Slot.Core C]

omit [C.TensorVol] in
theorem via_iso {Y Z T : C.Obj} (e : Y ≅ₒ Z) {p : Slot T Y} {q : Slot T Z}
    (h : (Slot.iso e).comp p = q) : p = (Slot.iso e.symm).comp q := by
  rw [← h, ← Slot.comp_assoc, ← Slot.iso_trans, Iso.trans_symm]
  exact (Slot.id_comp p).symm

variable (i j : ι)

theorem tensorLeft_pair :
    (tensorLeft B X h).pair i j =
      (Slot.iso (X.assoc (B.left i) (B.right j)).symm).comp
        (Slot.right X (B.pair i j)) := by
  apply via_iso
  apply Slot.ext_lr
  · rw [Slot.comp_assoc, pair_comp_left, tensorLeft_left]
    exact Slot.iso_assoc_comp_lr ..
  · rw [Slot.comp_assoc, pair_comp_right, tensorLeft_right, Slot.comp_id]
    exact Slot.iso_assoc_comp_r ..

theorem tensorLeft_pair_backed :
    ((tensorLeft B X h).pair i j).Backed X := by
  rw [tensorLeft_pair, ← Slot.iso_braid_comp_left, ← Slot.comp_assoc,
    ← Slot.iso_trans, Slot.iso_comp_left]
  exact Slot.backed_of _

theorem tensorRight_pair :
    (tensorRight B X h).pair i j =
      (Slot.iso ((B.left i).assoc (B.right j) X)).comp
        (Slot.left (B.pair i j) X) := by
  apply Slot.ext_lr
  · rw [Slot.comp_assoc, pair_comp_left, tensorRight_left, Slot.comp_id]
    exact (Slot.iso_assoc_comp_ll ..).symm
  · rw [Slot.comp_assoc, pair_comp_right, tensorRight_right]
    exact (Slot.iso_assoc_comp_lr ..).symm

theorem tensorRight_pair_backed :
    ((tensorRight B X h).pair i j).Backed X := by
  rw [tensorRight_pair, Slot.iso_comp_left]
  exact Slot.backed_of _

end Enlarge

/-! ## Rank -/

theorem Bank.End.RankLE.push [C.TensorVol] [C.Strict]
    {x : B.End} {r : ℝ} (hx : x.RankLE r) (e : Enlarge B B') :
    (e.push x).RankLE r := by
  intro i j
  rw [Enlarge.push_apply, ← Slot.cut_range, Slot.len_cut, (e.pair i j).vol,
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hx i j) (e.pair i j).aux.vol_nonneg

end OAI.NumberTheory.BSD.MRP
