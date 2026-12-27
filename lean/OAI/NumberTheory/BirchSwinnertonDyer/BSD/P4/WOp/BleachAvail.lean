module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ModelBleach
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.InsertAvail
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOp.Fuse
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOp.MacroAPI

/-! # Availability of simultaneous Betti operations -/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOp
open P2 SharedCat
open scoped Kronecker Classical

variable {I : Type} (x : I) (c : ℝ) (s : Cut ℝ)

@[simps] private def castArch (u v : Wrd I)
    (D : (p : Nat.Primes) → GQ → Matrix v.ι u.ι ℤ_[p]) : WAtom u v where
  key := .pin x (.infinite ratInf) s
  fee := []
  mat := D

@[simp] private theorem castArch_cost (u v : Wrd I) (D) :
    (castArch x s u v D).cost = 0 := rfl

private theorem castArch_one (w : Wrd I) :
    (castArch x s w w (fun _ _ => 1)).op.Avail := by
  refine (avail_id (x := w)).collapse (by simp) ?_ (by simp) (fun _ _ => rfl)
  intro p
  constructor
  · simp [WAtom.WF]
  · simp
  · exact fun _ => continuous_const
  · intros; rfl

private theorem castArch_prod {u v w z : Wrd I} {D E}
    (hd : (castArch x s u v D).op.Avail)
    (he : (castArch x s w z E).op.Avail) :
    (castArch x s (u*w) (v*z) (fun p g => D p g ⊗ₖ E p g)).op.Avail := by
  refine (hd.tensor he).collapse (by simp) ?_ (by simp) (by simp)
  intro p
  have hd' : (castArch x s u v D).WFAt p := hd.wfAt p
  have he' : (castArch x s w z E).WFAt p := he.wfAt p
  constructor
  · simp [WAtom.WF]
  · simp
  · intro hk
    exact continuous_matrix fun _ _ =>
      ((hd'.cont hk).matrix_elem _ _).mul ((he'.cont hk).matrix_elem _ _)
  · intro i v' s' hk g h hh
    exact congrArg₂ (· ⊗ₖ ·)
      (hd'.decomp i v' s' hk g h hh) (he'.decomp i v' s' hk g h hh)

private theorem both (w : Wrd I) :
    (castArch x s w (w.bleach x c)
      (fun p g => w.bleachMat x c p (ArchSector.ofRep g).gal)).op.Avail ∧
    (castArch x s (w.bleach x c) w
      (fun p g => w.bleachMat x c p ((ArchSector.ofRep g).gal⁻¹))).op.Avail := by
  induction w with
  | base b => exact ⟨castArch_one x s (.base b), castArch_one x s (.base b)⟩
  | ins a y d =>
    let u := Wrd.ins a y d
    let h := WW.Bleaching x c a (y,d)
    change (castArch x s u (⟨a.ι, if h then .base _ else .atom a _⟩)
      (fun p g => if h then a.coeff.act p (ArchSector.ofRep g).gal else 1)).op.Avail ∧
      (castArch x s (⟨a.ι, if h then .base _ else .atom a _⟩) u
      (fun p g => if h then a.coeff.act p ((ArchSector.ofRep g).gal⁻¹) else 1)).op.Avail
    by_cases h' : h
    · simp only [ite_eq_left h']
      rw [ite_eq_left h']
      have hu : u.axes ⊆ {x} := by simpa [u] using (h'.1 : y = x)
      exact ⟨bettiOut_avail hu s, bettiIn_avail hu s⟩
    · simp only [ite_eq_right h']
      rw [ite_eq_right h']
      exact ⟨castArch_one x s u, castArch_one x s u⟩
  | mul w z ih ih' =>
    exact ⟨castArch_prod x s ih.1 ih'.1, castArch_prod x s ih.2 ih'.2⟩

public theorem bleachOut_avail (w : Wrd I) (x : I) (c : ℝ) (s : Cut ℝ) :
    (WAtom.bleachOut w x c s).op.Avail :=
  (both x c s w).1

public theorem bleachIn_avail (w : Wrd I) (x : I) (c : ℝ) (s : Cut ℝ) :
    (WAtom.bleachIn w x c s).op.Avail :=
  (both x c s w).2

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOp
