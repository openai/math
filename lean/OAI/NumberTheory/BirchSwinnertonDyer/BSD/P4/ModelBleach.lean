module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pivot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WAtom.Macro

/-!
# Simultaneous Betti operation

On an arch pin, read *all* letters at or above a cutoff in Betti coordinates,
or insert inversely, with the pin as sole key.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open P2 SharedCat
open scoped Kronecker Classical

variable {I J : Type}

namespace WW

/-- Shared matrix for the two operations; argument for `bleachOut` direction
is `(ArchSector.ofRep g).gal`, for `bleachIn` direction its inverse. -/
def bleachMat (w : Wrd I) (x : I) (c : ℝ) (p : Nat.Primes) (g : GQ) :
    Matrix w.ι w.ι ℤ_[p] :=
  w.act (fun a t => if Bleaching x c a t then a.coeff.act p g else 1)

variable (w v : Wrd I) (x y : I) (c d : ℝ) (p : Nat.Primes) (g h : GQ)

@[simp] theorem bleachMat_base (s : Shape) : (base s).bleachMat x c p g = 1 := rfl
@[simp] theorem bleachMat_one : bleachMat 1 x c p g = 1 := rfl
@[simp] theorem bleachMat_mul :
    (w * v).bleachMat x c p g = w.bleachMat x c p g ⊗ₖ v.bleachMat x c p g := rfl

theorem bleachMat_all (ha : w.All (Bleaching x c)) :
    w.bleachMat x c p g = w.coeff.act p g :=
  act_congr (ha.imp fun _ _ hz => _root_.ite_eq_left hz)

theorem bleachMat_no (ha : ¬ w.Hit x c) :
    w.bleachMat x c p g = 1 :=
  (act_congr (((not_hit_iff ..).mp ha).imp fun _ _ hz => _root_.ite_eq_right hz)).trans (act_ones w)

theorem bleachMat_reaxis {e : I → J} (he : Function.Injective e) :
    (w.reaxis e).bleachMat (e x) c p g = w.bleachMat x c p g := by
  unfold bleachMat
  rw [act_reaxis]
  apply act_congr
  intro a t _
  exact if_congr (and_congr he.eq_iff Iff.rfl) rfl rfl

@[simp] theorem bleachMat_id : w.bleachMat x c p 1 = 1 := by simp [bleachMat]

theorem bleachMat_comp :
    w.bleachMat x c p (g * h) = w.bleachMat x c p g * w.bleachMat x c p h := by
  unfold bleachMat
  rw [← act_muls]
  apply act_congr
  intro a t _
  split <;> simp

theorem bleachMat_comm (ne : x ≠ y) :
    (w.bleach x c).bleachMat y d p h * w.bleachMat x c p g =
      (w.bleach y d).bleachMat x c p g * w.bleachMat y d p h := by
  unfold bleachMat
  rw [act_erase, act_erase, ← act_muls, ← act_muls]
  apply act_congr
  intro a t _
  by_cases h : Bleaching x c a t
  · simp [h, show ¬ Bleaching y d a t from fun h' => ne (h.1.symm.trans h'.1)]
  · simp [h]

theorem Uniform.bleachMat {w v : Wrd I} {F : Matrix v.ι w.ι ℤ}
    (hu : w.Uniform v F) :
    F.castInt _ * w.bleachMat x c p g = v.bleachMat x c p g * F.castInt _ :=
  hu.act _

end WW

namespace WAtom

variable (w : Wrd I) (x : I) (c : ℝ) (s : Cut ℝ)

@[simps] def bleachOut : WAtom w (w.bleach x c) where
  key := .pin x (.infinite ratInf) s
  fee := []
  mat p g := w.bleachMat x c p (ArchSector.ofRep g).gal

@[simps] def bleachIn : WAtom (w.bleach x c) w where
  key := .pin x (.infinite ratInf) s
  fee := []
  mat p g := w.bleachMat x c p ((ArchSector.ofRep g).gal⁻¹)

@[simp] theorem cost_bleachOut : (bleachOut w x c s).cost = 0 := rfl
@[simp] theorem cost_bleachIn : (bleachIn w x c s).cost = 0 := rfl
@[simp] theorem wf_bleachOut : (bleachOut w x c s).WF := by simp [WF]
@[simp] theorem wf_bleachIn : (bleachIn w x c s).WF := by simp [WF]

variable (p : Nat.Primes) (g : GQ)

theorem bleachOut_in :
    (bleachOut w x c s).mat p g * (bleachIn w x c s).mat p g = 1 := by
  rw [bleachOut_mat, bleachIn_mat, ← WW.bleachMat_comp, mul_inv_cancel, WW.bleachMat_id]

theorem bleachIn_out :
    (bleachIn w x c s).mat p g * (bleachOut w x c s).mat p g = 1 := by
  rw [bleachOut_mat, bleachIn_mat, ← WW.bleachMat_comp, inv_mul_cancel, WW.bleachMat_id]

end WAtom

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
