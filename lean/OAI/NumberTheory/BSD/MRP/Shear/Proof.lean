module
public import OAI.NumberTheory.BSD.MRP.Shear.Gauge
public import OAI.NumberTheory.BSD.MRP.Shear.Inversion
import OAI.NumberTheory.BSD.MRP.Shear.Separator
import OAI.NumberTheory.BSD.MRP.BankLaws
import OAI.NumberTheory.BSD.C08.Slot.Action
import OAI.NumberTheory.BSD.C08.Slot.Pair
import OAI.NumberTheory.BSD.C08.Slot.CoreProof
import OAI.NumberTheory.BSD.Cat.Wire
import OAI.NumberTheory.BSD.MRP.Catalyst.Slot

/-!
# Enlargements for shear inversion

Supply the geometric enlargement arguments backing the ring estimates:
we get low-cost separators using swaps and catalysts.
-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.MRP
open ShaFiniteness Stage Obj

variable {C : Stage} [C.Tensor] [C.TensorVol] [C.Strict] {ι : Type}

local notation "bit" => C.unit ×ₒ C.unit
local notation "bitEnd" => ((bit) ⟶ₒ (bit))

namespace Bank
variable (B B' : Bank C ι)

/-! ## Doubling a bank -/

section
variable (i j : ι)

-- Bit action on the left (contains digitL)
def onLeft (a : bitEnd) : B.double.EndL :=
  fun k => (Slot.left bit (B.left k)).end a

-- Slot from (bit ⊗ pair)
def doubled : Slot (bit ⊗ₒ B.pair i j) (B.double.pair i j) :=
  Slot.iso ((bit).assoc (B.left i) (B.right j)).symm

theorem doubled_left :
    (B.doubled i j).comp (Slot.left ..) =
      (Slot.left _ (B.right j)).comp (Slot.left bit (B.left i)) :=
  (Enlarge.via_iso _ (Slot.iso_assoc_comp_ll ..)).symm

theorem doubled_right :
    (B.doubled i j).comp (Slot.right ..) = B.boost.pair i j :=
  (Enlarge.tensorLeft_pair ..).symm

theorem doubled_bit (a : bitEnd) :
    (B.doubled i j).end ((Slot.left ..).end a) = B.double.inL (B.onLeft a) i j := by
  rw [← Slot.comp_end, doubled_left]
  exact Slot.comp_end ..

theorem doubled_pair (x : B.End) :
    (B.doubled i j).end ((Slot.right ..).end (x i j)) = B.boost.push x i j := by
  rw [← Slot.comp_end, doubled_right]
  rfl

theorem doubled_central (x : B.End) (a : bitEnd) :
    Commute (B.boost.push x) (B.double.inL (B.onLeft a)) := by
  show _ = _
  funext i j
  simp only [Pi.mul_apply]
  rw [← doubled_pair, ← doubled_bit]
  exact (left_right_commute ..).symm.map _

theorem doubled_centralL (x : B.EndL) (a : bitEnd) :
    Commute (B.boost.pushL x) (B.onLeft a) := by
  show _ = _
  funext i
  exact (left_right_commute a (x i)).symm

end

section
variable {B B'} (e : Enlarge B B')

def doubledMap : Enlarge B.double B'.double where
  left i := (Slot.id bit).tens (e.left i)
  right j := e.right j

theorem doubled_natural :
    B.boost.trans (doubledMap e) = e.trans B'.boost := by
  apply Enlarge.ext
  · intro i
    exact Slot.tens_comp_right (Slot.id bit) (e.left i)
  · intro j
    exact (Slot.comp_id (e.right j)).trans (Slot.id_comp _).symm

theorem doubledMap_bit (a : bitEnd) :
    (doubledMap e).push (B.double.inL (B.onLeft a)) = B'.double.inL (B'.onLeft a) := by
  rw [Enlarge.push_inL]
  refine congrArg _ (funext fun i => ?_)
  change ((Slot.id bit).tens (e.left i)).end ((Slot.left bit _).end a)
    = (Slot.left bit _).end a
  rw [← Slot.comp_end, Slot.tens_comp_left, Slot.comp_id]

end

theorem doubleRules : DoubleRules C ι where
  central {B} x :=
    ⟨B.doubled_central x (BitPair.copies C.unit).e,
      B.doubled_central x (BitPair.copies C.unit).f⟩
  centralL {B} x :=
    ⟨B.doubled_centralL x (BitPair.copies C.unit).e,
      B.doubled_centralL x (BitPair.copies C.unit).f⟩
  inL {B} := B.boost.push_inL
  inR {B} := B.boost.push_inR
  rankLE hx := hx.push _
  naturality e :=
    ⟨doubledMap e, doubledMap_bit e (BitPair.copies C.unit).e, fun _ => by
      rw [← Enlarge.trans_push, doubled_natural, Enlarge.trans_push]⟩


/-! ## Pair swaps – geometry of the augmentation step -/

def square : Bank C ι where
  left i := B.left i ⊗ₒ B.left i
  right j := B.right j ⊗ₒ B.right j
  left_pos i := by rw [TensorVol.vol_tens]; exact mul_pos (B.left_pos i) (B.left_pos i)
  right_pos j := by rw [TensorVol.vol_tens]; exact mul_pos (B.right_pos j) (B.right_pos j)

def first : Enlarge B B.square where
  left _ := Slot.left ..
  right _ := Slot.left ..

def swapL : B.square.EndL := fun i => ((B.left i).braid (B.left i)).hom
def swapR : B.square.EndR := fun j => ((B.right j).braid (B.right j)).hom

def step : Enlarge B B.square.double := B.first.trans B.square.boost

def stepL (a : bitEnd) : B.square.double.EndL :=
  B.square.onLeft a * B.square.boost.pushL B.swapL

def stepR : B.square.double.EndR :=
  B.square.boost.pushR B.swapR

section
variable (i j : ι)
local notation "P" => B.pair i j

def weave : Slot (P ⊗ₒ P) (B.square.pair i j) :=
  Slot.iso ((B.left i).interchange (B.right j) (B.left i) (B.right j))

def augment : Slot (bit ⊗ₒ P ⊗ₒ P) (B.square.double.pair i j) :=
  (B.square.doubled i j).comp ((Slot.id bit).tens (B.weave i j))

theorem augment_right :
    (B.augment i j).comp (Slot.right ..) =
      (B.square.boost.pair i j).comp (B.weave i j) := by
  rw [augment, Slot.comp_assoc, Slot.tens_comp_right, ← Slot.comp_assoc, doubled_right]

theorem weave_left :
    (B.weave i j).comp (Slot.left ..) = B.first.pair i j :=
  Slot.iso_interchange_comp_left ..

theorem augment_first :
    ((B.augment i j).comp (Slot.right ..)).comp (Slot.left ..) = B.step.pair i j := by
  rw [augment_right, Slot.comp_assoc, weave_left, step, Enlarge.trans_pair]

theorem augment_left :
    (B.augment i j).comp (Slot.left ..) =
      (B.square.doubled i j).comp (Slot.left ..) := by
  rw [augment, Slot.comp_assoc, Slot.tens_comp_left, Slot.comp_id]

end

omit [C.TensorVol] [C.Strict] in
lemma exchange (X Y : C.Obj) :
    Sq (X.interchange Y X Y).hom (X.interchange Y X Y).hom
      ((X ⊗ₒ Y).braid (X ⊗ₒ Y)).hom ((X.braid X).hom ⊗ₕ (Y.braid Y).hom) := by
  constructor
  unfold interchange
  string_diagram

section
variable (i j : ι)
local notation "P" => B.pair i j

theorem weave_swap :
    (B.weave i j).end (braid P P).hom =
      (B.square.inL B.swapL * B.square.inR B.swapR) i j := by
  rw [Pi.mul_apply, Pi.mul_apply, inL_apply, inR_apply, left_end_mul_right_end]
  exact Slot.iso_end_eq_of_sq (exchange ..)

theorem augment_swap (a : bitEnd) :
    ((B.augment i j).comp (Slot.left ..)).end a *
      ((B.augment i j).comp (Slot.right ..)).end (braid P P).hom =
      (B.square.double.inL (B.stepL a) * B.square.double.inR B.stepR) i j := by
  rw [augment_left, Slot.comp_end, doubled_bit, augment_right, Slot.comp_end,
    weave_swap, ← Enlarge.push_apply, map_mul, Enlarge.push_inL, Enlarge.push_inR,
    stepL, stepR, map_mul, mul_assoc]
  rfl

end

end Bank

namespace Shear

variable {B B' : Bank C ι}

lemma rk_push (e : Enlarge B B') (x : B.End) (i j : ι) :
    (e.push x i j).rk =
      ((x i j).rk / (B.pair i j).vol) * (B'.pair i j).vol := by
  rw [Enlarge.push_apply, (e.pair i j).backed_aux.rk_end, (e.pair i j).vol,
    ← mul_assoc, div_mul_cancel₀ _ (B.pair_pos i j).ne']

variable [C.TensorFlat]

lemma augment (x t : B.End) (i j : ι) :
    defect (B.step.push x)
      (B.step.push t +
        B.square.double.inL (B.stepL (BitPair.copies C.unit).e) *
          B.square.double.inR B.stepR) i j =
    defect x t i j - (defect x t i j)^2/2 := by
  have h := Catalyst.rk_augment (B.augment i j) (x i j) (t i j)
  dsimp only at h
  rw [Bank.augment_swap, Bank.augment_first, ← Enlarge.push_apply,
    ← Enlarge.push_apply] at h
  rw [defect, defect, Pi.add_apply, Pi.add_apply, h, rk_push, ← sub_mul,
    mul_div_cancel_right₀ _ (B.square.double.pair_pos i j).ne', sub_div]
  ring

open Filter

theorem inputs [Finite ι] [Catalyst C] : Inputs C ι where
  compose e f := Enlarge.trans_push e f
  augment {B} x t := ⟨_, B.step, _, _, fun i j => (augment x t i j).le⟩
  correct {B} x t := by
    have he := eventually_all.mpr fun i => eventually_all.mpr fun j =>
      Catalyst.eventually_repair (x i j) (t i j)
    obtain ⟨S,hS,he⟩ := ((eventually_vol_one C).and he).exists
    have hp : 0 < S.vol := by rw [hS]; exact zero_lt_one
    have backed := Enlarge.tensorRight_pair_backed B S hp
    choose s hs hr using fun i j => he i j _ _ (backed i j)
    refine ⟨_, Enlarge.tensorRight B S hp, s, hs, fun i j => (hr i j).trans_eq ?_⟩
    rw [defect, (backed i j).vol, ← mul_assoc, div_mul_cancel₀ _ (B.pair_pos i j).ne']

end Shear

/-! ## Assembling the estimates -/

public theorem doublingRules : DoublingRules where
  rules := Bank.doubleRules

public theorem shearInversion [DoublingRules] : ShearInversion where
  inner hε := by
    obtain ⟨δ,hδ,h⟩ := Shear.inner hε
    refine ⟨δ,hδ,?_⟩
    intro C _ _ _ _ _ ι _ B
    exact h Shear.inputs

end OAI.NumberTheory.BSD.MRP
