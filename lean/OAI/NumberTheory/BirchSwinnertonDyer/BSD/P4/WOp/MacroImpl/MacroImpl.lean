module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOp.MacroGlobal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fee
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tran
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.AwayImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Display
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchSector.Place

/-!
# Availability for archimedean sectors and transport
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOp.MacroImpl
open P2 SharedCat ArchSector

variable {I : Type} {i : I} {x y : Wrd I} {s : Cut ℝ}

private lemma arch_wf {a : WAtom x y} {p : Nat.Primes}
    (hw : a.WF) (hk : a.key = .pin i (.infinite ratInf) s)
    (m : ArchSector → Matrix y.ι x.ι ℤ_[p]) (hc : Continuous m) (he : a.mat p = m ∘ ofRep) :
    a.WFAt p where
  wf := hw
  key := by simp [hk]
  cont _ := by rw [he]; exact hc.comp continuous_ofRep
  decomp := by
    intro _ _ _ ek g h hh
    rw [hk] at ek
    cases ek
    -- Same calculation as `OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchWeight`.
    have e (g) : toPlace (ofRep g) = g • PlaceOver.origin (.infinite ratInf) := by
      refine Subtype.ext (AbsPlace.ext_abs fun x => ?_)
      rw [toPlace_abs, norm_emb_ofRep, PlaceOver.val_smul,
        AbsPlace.abs_smul, AbsPlace.abs_origin]
      exact ratInf.norm_complexClosure _
    have eq : ofRep (g*h) = ofRep g :=
      toPlace.injective (by rw [e,e,mul_smul,PlaceOver.smul_origin_eq_iff.mpr hh])
    rw [he, Function.comp_apply,eq]
    rfl

lemma bettiOut_avail (h : x.axes ⊆ {i}) (s : Cut ℝ) :
    (WAtom.bettiOut x i s).op.Avail := fun p =>
  Impl.pin_availAt (arch_wf (by simp) rfl _
    ((x.coeff.continuous_act p).comp continuous_subtype_val) rfl) rfl le_rfl h (by simp)

lemma bettiIn_avail (h : x.axes ⊆ {i}) (s : Cut ℝ) :
    (WAtom.bettiIn x i s).op.Avail := fun p =>
  Impl.pin_availAt (arch_wf (by simp) rfl _
    ((x.coeff.continuous_act p).comp continuous_subtype_val.inv) rfl) rfl le_rfl (by simp) h

variable {φ : ArchSector → ℤ}

private lemma wf (x : Wrd I) (i : I) (s : Cut ℝ) (hφ : IsLocallyConstant φ)
    (p : Nat.Primes) :
    (WAtom.archWeight x i s φ).WFAt p :=
  arch_wf (by simp) rfl (fun g => φ g • 1) (hφ.comp (fun n => n • 1)).continuous rfl

private lemma ready [Finite I] [LinearOrder I] {p : Nat.Primes}
    {R : Realization} [R.World] (S : Sense R p I)
    (x : Wrd I) (i : I) (s : Cut ℝ) (hφ : IsLocallyConstant φ) :
    (WAtom.archWeight x i s φ).Ready S := by
  refine Sense.ready_port (wf _ _ _ hφ _) rfl (fun t g => ?_)
  rw [WAtom.testMat,WAtom.archWeight_mat]
  have eq : ((φ (ofRep g) • 1 : Matrix x.ι x.ι ℤ_[p])).map (PadicInt.toZModPow S.n) =
      φ (ofRep g) • 1 := by
    ext
    rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.one_apply]
    split <;> simp
  rw [eq]
  exact ⟨_,((Sense.Display.id.zsmul _).relax (by simp))⟩

lemma archWeight_avail (x : Wrd I) (i : I) (s : Cut ℝ) (hφ : IsLocallyConstant φ) :
    (WAtom.archWeight x i s φ).op.Avail :=
  fun _ =>
  { wfAt := wf x i s hφ _
    all := fun S _ _ => by
      rw [WAtom.op_eq,reaxis_atom,WAtom.reaxis_archWeight,robust_atom]
      refine WAtom.robust_of_right (wf _ _ _ hφ _) (fun _ => ?_)
      rw [WAtom.right_archWeight]
      exact ready S _ _ _ hφ }

lemma tran_avail {A : Primary} {i j : I} {ci cj : ℝ} {e : Cut Seam} {w : Bool} {P : Pole}
    (h : i ≠ j) (hf : Forward e ci cj) (hp : Pays A e w P) :
    (WAtom.tran A i j ci cj e w P).op.Avail := Impl.tran_avail h hf hp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOp.MacroImpl
