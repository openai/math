module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WAtom.Macro
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.InsertAvail
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.SharpPays
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tran

/-!
# Sensor transport
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WAtom
open P2 SharedCat

variable {I : Type}

/-- Transport of an effective word from `j` to `i`, paying `P` and `Q`
at `i` and `j` respectively. -/
@[simps] def jump (w : WW Unit) (i j : I) (ci cj : ℝ) (e : Cut Seam) (P Q : Pole) :
    WAtom (w.focus j cj) (w.focus i ci) where
  key := .edge i j e
  fee := [(i,P,0),(j,Q,0)]
  mat p g := w.coeff.act p g

@[simp] lemma cost_jump (w : WW Unit) (i j : I) (ci cj : ℝ) (e : Cut Seam) (P Q : Pole) :
    (jump w i j ci cj e P Q).cost = LegTwist.unary i P + LegTwist.unary j Q := by
  simp [cost]

/-- Sensor transport with endpoint choice at each place,
including p, and sharpened winding bounds. -/
lemma jump_availAt {w : WW Unit} {i j : I} {ci cj : ℝ} {e : Cut Seam} {P Q : Pole}
    {p : Nat.Primes} (h : i ≠ j) (hc : e.val.Compact) (hf : Forward e.val ci cj)
    (hw : ∃ m : ℕ, (w.coeff.localRep p).DRWeights 0 m)
    (hp : SharpPays p w.coeff e.val P Q) :
    (jump w i j ci cj e P Q).op.AvailAt p := by
  have ha : (jump w i j ci cj e P Q).WFAt p := {
    wf := by simp [WF,h,hc,hp.first,hp.first_pin,hp.second,hp.second_pin]
    key := (WKey.wfAt_edge ..).mpr ⟨h,hc⟩
    cont := fun _ => w.coeff.continuous_act p
    decomp := by simp }
  exact sharp_availAt w h hc hf hw hp ha rfl (fun _ => rfl) (cost_jump ..).ge

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WAtom
