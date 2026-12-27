module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Neutral
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Gap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.DetectionDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Base
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.TensorCut
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Depth.Length
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Exact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Pins

/-!
# Linear place equations
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology

namespace BSD.P2.Tape
open SharedCat H

variable {A : Arith} {F : Level} {X Y Z : A.C}

/-- The depth at a translate. -/
def wind (A : Arith) [Shifts A] (F : Level) (v : Place F) (s : ℝ) (y : TimeAxis) : Depth A :=
  A.shiftAt F ((F.res y.g)⁻¹ • v) (y.R * s)

lemma wind_one [Shifts A] {v : Place F} {s : ℝ} : wind A F v s 1 = A.shiftAt F v s := by simp [wind]

/-- A linear condition at one place: vanish to the specified depth
after an integral coefficient map. -/
structure Knot (F : Level) (X : A.C) where
  Y : A.C
  neutral : Neutral Y
  f : X ⟶ Y
  v : Place F
  s : ℝ
  pos : 0 < s

attribute [instance] Knot.neutral

/-- Shift condition on the coefficient lattice (also at a translate). -/
def Knot.place [Shifts A] (k : Knot F X) (y : TimeAxis) : Subobject X :=
  ((wind A F k.v k.s y).down k.Y).pull k.f

/-- Corresponding pin condition on sections. -/
def Knot.pin (k : Knot F X) (T : Tape A) (w : ℝ) : Cut (T.obj w ⊗ X) :=
  pullCut (_ ◁ k.f) (cylL (T.cut w (k.s • (Cell.place F k.v).pole)) k.Y)

def patch [Shifts A] (K : Finset (Knot F X)) (y : TimeAxis) : Subobject X :=
  K.inf fun k => k.place y

def braid (T : Tape A) (K : Finset (Knot F X)) (w : ℝ) : Cut (T.obj w ⊗ X) :=
  K.inf fun k => k.pin T w

variable (T : Tape A) (K L : Finset (Knot F X)) (k : Knot F X)

def Knot.pre (f : Y ⟶ X) (k : Knot F X) : Knot F Y := { k with f := f ≫ k.f }

section
variable [Shifts A] (y : TimeAxis)

@[simp] lemma patch_empty : patch (∅ : Finset (Knot F X)) y = ⊤ := by simp [patch]

lemma patch_insert [DecidableEq (Knot F X)] :
    patch (insert k K) y = k.place y ⊓ patch K y :=
  Finset.inf_insert

lemma patch_union [DecidableEq (Knot F X)] :
    patch (K ∪ L) y = patch K y ⊓ patch L y :=
  Finset.inf_union

lemma Knot.liftCut_place : liftCut (k.place y) = ⊤ := by simp [place, liftCut_pull]

lemma liftCut_patch : liftCut (patch K y) = ⊤ := by
  classical
  induction K using Finset.induction with
  | empty => simp
  | insert k K _ ih => rw [patch_insert, liftCut_inf, k.liftCut_place, ih, inf_idem]

lemma patch_pre [DecidableEq (Knot F Y)] (f : Y ⟶ X) :
    patch (K.image (Knot.pre f)) y = (patch K y).pull f := by
  classical
  induction K using Finset.induction with
  | empty => simp
  | insert k K _ ih =>
    rw [Finset.image_insert, patch_insert, patch_insert, ih, Subobject.pull_inf]
    simp [Knot.place, Knot.pre, Subobject.pull_comp]

end

section
variable (w : ℝ)

@[simp] lemma braid_empty : T.braid (∅ : Finset (Knot F X)) w = ⊤ := by simp [braid]

lemma braid_insert [DecidableEq (Knot F X)] :
    T.braid (insert k K) w = k.pin T w ⊓ T.braid K w :=
  Finset.inf_insert

lemma braid_union [DecidableEq (Knot F X)] :
    T.braid (K ∪ L) w = T.braid K w ⊓ T.braid L w :=
  Finset.inf_union

lemma braid_pre [DecidableEq (Knot F Y)] (f : Y ⟶ X) :
    T.braid (K.image (Knot.pre f)) w = pullCut (_ ◁ f) (T.braid K w) := by
  classical
  induction K using Finset.induction with
  | empty => simp
  | insert k K _ ih =>
    rw [Finset.image_insert, braid_insert, braid_insert, ih, pullCut_inf]
    simp [Knot.pin, Knot.pre, pullCut_comp]

variable [Neutral X] [T.Base]

lemma Knot.clear_pin : Clear (k.pin T w) :=
  ((T.clear_cut_pin w (smul_nonneg k.pos.le (Cell.pole_nonneg _))
    ((Cell.isPin_place F k.v).smul _)).tensor (clear_top k.Y)).pull _

lemma clear_braid : Clear (T.braid K w) := by
  classical
  induction K using Finset.induction with
  | empty => rw [braid_empty]; exact clear_top _
  | insert k K _ ih =>
    rw [braid_insert]
    exact (k.clear_pin T w).inf ih

end

end BSD.P2.Tape

namespace BSD.P2.H

open SharedCat

/-! Some helpers for lattice and constraint calculus. -/

variable {A : Arith} {X Y Z : A.C}

lemma GapLE.H0_le {L M : Subobject X} {r : ℝ} (h : GapLE L M r) (a : ℝ) :
    H0 (L : A.C) a ≤ H0 (M : A.C) a + r := by
  refine H0_sub_le_of_le fun S le => ?_
  have h' := h.mono le le_rfl
  refine (sub_le_iff_le_add'.mp ?_)
  refine (sub_le_sub_left (subchi_le_H0_sub (inf_le_right (a := S)) a) _).trans ?_
  change subdeg S + _ - (subdeg (S ⊓ M) + _) ≤ _
  rw [← size_liftCut, ← size_liftCut, liftCut_inf, inf_eq_left.mpr h'.lift,
    add_sub_add_right_eq_sub, ← dgap_eq]
  exact h'.le

lemma DNear.abs_H0 {L M : Subobject X} {r : ℝ} (h : DNear L M r) (a : ℝ) :
    |H0 (L : A.C) a - H0 (M : A.C) a| ≤ r :=
  abs_sub_le_iff.mpr ⟨sub_le_iff_le_add'.mpr (h.fwd.H0_le a),
    sub_le_iff_le_add'.mpr (h.bwd.H0_le a)⟩

open Abelian.PullbackToBiproductIsKernel in
lemma neutral_pullback [Neutral X] [Neutral Y] [Neutral Z] (f : X ⟶ Z) (g : Y ⟶ Z) :
    Neutral (pullback f g) :=
  let e : pullback f g ≅ Limits.kernel (biprod.desc f (-g)) :=
    (isLimitPullbackToBiproduct f g).conePointUniqueUpToIso (limit.isLimit _)
  Neutral.of_iso e inferInstance

end BSD.P2.H

end OAI.NumberTheory.BirchSwinnertonDyer
