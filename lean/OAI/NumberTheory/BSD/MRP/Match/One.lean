module

public import OAI.NumberTheory.BSD.MRP.Match.Defs
public import OAI.NumberTheory.BSD.Cat.Arrow.Rank
public import OAI.NumberTheory.BSD.MRP.MuxBasic
public import OAI.NumberTheory.BSD.C08.Slot.Nary
import OAI.NumberTheory.BSD.Cat.Arrow.Tensor
import OAI.NumberTheory.BSD.Cat.CutPi
import OAI.NumberTheory.BSD.C08.Slot.PairAction

/-!
# Single-pair matched actions

Slot formulas for single-pair actions; commutation; rank;
enlargement. With multiplexing, we act on a different pair in each sector.
-/

public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj Equiv

variable {C : Stage} [C.Tensor] {S : Type}

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj

variable (X : S → C.Obj) {Y Z : C.Obj}

lemma rk_mux [C.TensorVol] [Fintype S] (f : S → Y.End) :
    (mux X Y f).rk = ∑ s, (X s).vol * (f s).rk := by
  rw [← (piTens X Y).rk_post, piTens_mux, Iso.rk_pre, Hom.rk_eq,
    Cut.piMap_range, Cut.len_pi]
  simp only [← Hom.rk_eq, Hom.rk_tens, Hom.rk_id]

lemma rk_mux_le [C.TensorVol] [Finite S] (f : S → Y.End) {δ : ℝ}
    (h : ∀ s, (f s).rk ≤ δ * Y.vol) :
    (mux X Y f).rk ≤ δ * (C.pi X ⊗ₒ Y).vol := by
  cases nonempty_fintype S
  rw [rk_mux, TensorVol.vol_tens, mul_left_comm, vol_pi, Finset.sum_mul]
  exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h s) (X s).vol_nonneg

lemma commute_mux [Finite S] {f g : S → Y.End} (h : ∀ s, Commute (f s) (g s)) :
    Commute (mux X Y f) (mux X Y g) := by
  apply Commute.map
  exact funext fun s => (h s).eq

lemma slot_mux [C.TensorVol] [C.Strict] [Finite S] (p : Slot Y Z) (f : S → Y.End) :
    ((Slot.id (C.pi X)).tens p).end (mux X Y f) =
      mux X Z (fun s => p.end (f s)) := by
  classical
  let := Fintype.ofFinite S
  rw [mux_sum, map_sum, mux_sum]
  simp only [Slot.tens_end, Slot.id_end]

lemma mux_noncommProd [Finite S] {ι : Type*} (u : Finset ι) (f : S → ι → Y.End)
    (h : ∀ s, (u : Set ι).Pairwise fun i j => Commute (f s i) (f s j)) :
    mux X Y (fun s => u.noncommProd (f s) (h s)) =
      u.noncommProd (fun i => mux X Y (fun s => f s i))
        (fun _ hi _ hj hne => commute_mux X (fun s => h s hi hj hne)) := by
  let g := fun i s => f s i
  have hg : (u : Set ι).Pairwise fun i j => Commute (g i) (g j) :=
    fun _ hi _ hj hne => funext fun s => (h s hi hj hne).eq
  apply Eq.trans _ (u.map_noncommProd g hg (mux X Y))
  congr 1
  funext s
  exact (u.map_noncommProd g hg (Pi.evalRingHom (fun _ => Y.End) s)).symm

end OAI.NumberTheory.ShaFiniteness.Stage.Obj

namespace OAI.NumberTheory.BSD.MRP

variable {ι : Type} [Finite S]

namespace Bank
variable (B : Bank C ι) (X : S → C.Obj) (π : S → Perm ι)

/-- Expand a single left position's matched action into right positions
controlled by fiber masks. -/
lemma actOne_sum [Fintype ι] (i : ι) (f : B.End) :
    B.actOne X π i f =
      ∑ j, maskHom X {s | π s i = j} ⊗ₕ B.actPair i j f :=
  mux_sum_mask X _ (fun s => π s i) (fun j => B.actPair i j f)

variable [Finite ι]

section
variable [C.TensorVol] [C.Strict] {B} {f : B.End} {δ : ℝ}

lemma End.RankLE.rk_actPair_le (hf : f.RankLE δ) (i j : ι) :
    (B.actPair i j f).rk ≤ δ * B.obj.vol := by
  rw [actPair_apply, Hom.rk_eq, ← Slot.cut_range, Slot.len_cut,
    (B.pairSlot i j).vol, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hf i j) (B.pairSlot i j).aux.vol_nonneg

lemma End.RankLE.rk_actOne_le (hf : f.RankLE δ) (i : ι) :
    (B.actOne X π i f).rk ≤ δ * (C.pi X ⊗ₒ B.obj).vol :=
  rk_mux_le _ _ (fun _ => hf.rk_actPair_le ..)

end

variable [Slot.Core C]

lemma apart_leftSlot {i i' : ι} (h : i ≠ i') :
    (B.leftSlot i).Apart (B.leftSlot i') :=
  ((Slot.joint_single _).apart h).post _

lemma apart_rightSlot {j j' : ι} (h : j ≠ j') :
    (B.rightSlot j).Apart (B.rightSlot j') :=
  ((Slot.joint_single _).apart h).post _

lemma apart_leftSlot_rightSlot (i j : ι) :
    (B.leftSlot i).Apart (B.rightSlot j) :=
  Slot.apart_left_right_comp ..

lemma apart_pairSlot {i i' j j' : ι} (hi : i ≠ i') (hj : j ≠ j') :
    (B.pairSlot i j).Apart (B.pairSlot i' j') :=
  ((Slot.joint_single _).apart hi).tens ((Slot.joint_single _).apart hj)

@[simp] lemma pairSlot_comp_left (i j : ι) :
    (B.pairSlot i j).comp (Slot.left _ _) = B.leftSlot i :=
  Slot.tens_comp_left ..

@[simp] lemma pairSlot_comp_right (i j : ι) :
    (B.pairSlot i j).comp (Slot.right _ _) = B.rightSlot j :=
  Slot.tens_comp_right ..

variable [C.TensorVol] [C.Strict]

lemma commute_actPair {i i' j j' : ι} (hi : i ≠ i') (hj : j ≠ j') (f g : B.End) :
    Commute (B.actPair i j f) (B.actPair i' j' g) :=
  (B.apart_pairSlot hi hj).commute ..

lemma commute_actOne {i i' : ι} (h : i ≠ i') (f g : B.End) :
    Commute (B.actOne X π i f) (B.actOne X π i' g) :=
  commute_mux X fun s => B.commute_actPair h ((π s).injective.ne h) ..

lemma actPair_inL (i j : ι) (f : B.EndL) :
    B.actPair i j (B.inL f) = (B.leftSlot i).end (f i) := by
  rw [actPair_apply, inL_apply, ← Slot.comp_end, pairSlot_comp_left]

lemma actPair_inR (i j : ι) (f : B.EndR) :
    B.actPair i j (B.inR f) = (B.rightSlot j).end (f j) := by
  rw [actPair_apply, inR_apply, ← Slot.comp_end, pairSlot_comp_right]

lemma actOne_inL (i : ι) (f : B.EndL) :
    B.actOne X π i (B.inL f) = (C.pi X).id ⊗ₕ (B.leftSlot i).end (f i) := by
  simp only [actOne_apply, actPair_inL, mux_const]

lemma actOne_inR (i : ι) (f : B.EndR) :
    B.actOne X π i (B.inR f) = mux X B.obj (fun s => (B.rightSlot (π s i)).end (f (π s i))) := by
  simp only [actOne_apply, actPair_inR]

end Bank

namespace Enlarge
variable [Slot.Core C] [Finite ι]
variable {B B' : Bank C ι} (e : Enlarge B B')

@[simp] lemma total_comp_pairSlot (i j : ι) :
    e.total.comp (B.pairSlot i j) = (B'.pairSlot i j).comp (e.pair i j) := by
  simp [total, Bank.pairSlot, ← Slot.tens_comp, pair]

@[simp] lemma total_comp_leftSlot (i : ι) :
    e.total.comp (B.leftSlot i) = (B'.leftSlot i).comp (e.left i) := by
  simp [total, Bank.leftSlot]

@[simp] lemma total_comp_rightSlot (j : ι) :
    e.total.comp (B.rightSlot j) = (B'.rightSlot j).comp (e.right j) := by
  simp [total, Bank.rightSlot]

variable [C.TensorVol] [C.Strict]

lemma total_actPair (i j : ι) (f : B.End) :
    e.total.end (B.actPair i j f) = B'.actPair i j (e.push f) := by
  rw [Bank.actPair_apply, ← Slot.comp_end, total_comp_pairSlot,
    Slot.comp_end, Bank.actPair_apply, push_apply]

lemma total_actOne (X : S → C.Obj) (π : S → Perm ι) (i : ι) (f : B.End) :
    ((Slot.id _).tens e.total).end (B.actOne X π i f) = B'.actOne X π i (e.push f) := by
  simp only [Bank.actOne_apply, slot_mux, total_actPair]

end Enlarge
end OAI.NumberTheory.BSD.MRP
