module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WalkData
public import OAI.NumberTheory.BirchSwinnertonDyer.Ops
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Primary.EdgeCAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CoeffAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.LocalAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Height

/-! # Eligibility for the transport walk -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open Disk P2 P3 SharedCat

variable (p : Nat.Primes) {I : Type}

namespace Primary

def job (A : Primary) (p : Nat.Primes) (o : Dir) (cx cy : ℝ) : Surf.Job p A.obj.ι :=
  ⟨A.obj.localRep p,o,cx,cy⟩

lemma edgeC_ge (A : Primary) :
    A.edgeC p ≥ 2 + (A.obj.localRep p).fee := by
  unfold edgeC
  split
  · next h => rw [h.isCris.fee_eq_zero, add_zero]
  · rw [edgeExtra_eq]
    exact add_le_add_right (le_trans (le_max_left _ (Impl.ramCut A p)) (le_max_right _ _)) _

end Primary

namespace SBase

def ordPin (x : I) : Cut Pole →+o Cut (SBase p I) :=
  (TMap.ofHom ((Twist.unaryHom x).comp (ordinary (RefinedPole p)))).cut

@[simp]
lemma coe_ordPin (x : I) (P : Cut Pole) :
    (ordPin p x P).val = Twist.unary x (ordinary (RefinedPole p) P.val) := rfl

lemma physPin_le_ordPin (x : I) {P : Cut Pole} {b : NNReal}
    (h : (b:ℝ) • Pole.atBase (.finite (ratPlace p)) ≤ P.val) :
    physPin p x b ≤ ordPin p x P := by
  apply Subtype.coe_le_coe.mp
  rw [coe_ordPin, coe_physPin, ← RefinedPole.ordinary_uniform]
  exact (Twist.unaryHom x).monotone' ((ordinary _).monotone' h)

end SBase

variable {x y : I} {A : Primary} {E : Cut Seam} {o : Dir} {cx cy : ℝ} {P : Pole}

lemma Pays.walkable (h : Pays A E.val true P)
    (hne : x ≠ y) (hc : E.val.Compact) (hm : o.Margin E.val cx cy) :
    Surf.Walkable x y E (A.job p o cx cy) (SBase.ordPin p x ⟨P,h.nonneg⟩) := by
  refine ⟨hne,hc,⟨⟨A.height,A.height_spec.localRep p⟩,hm⟩,?_⟩
  obtain ⟨b,hb,hb'⟩ := Surf.Job.paid_of_pays (j := A.job p o cx cy)
    (fun hp => hp.isCris) (A.edgeC_ge p) h
  exact ⟨⟨b,hb.nonneg⟩,hb,SBase.physPin_le_ordPin p x hb'⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
