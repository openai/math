module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Model.Transport
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WAtom.Jump
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PriceTable.PriceTable
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RefineFee
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Station.Works
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Model.FullValid
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.LocalClosure
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.LocalAccess


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open P2 SharedCat BSD.Bound Log

/-- A tensor of primaries has nonnegative pole weights. -/
public theorem WW.exists_posWeights {L : Type} {w : WW L} (h : w.All fun a _ => a.neg = false) :
    ∃ m : ℕ, w.coeff.DRWeights 0 m := by
  induction w with
  | base => exact ⟨0, .trivial _⟩
  | atom a =>
    rw [all_atom] at h
    obtain ⟨A, _|_⟩ := a
    · exact ⟨_, A.height_spec⟩
    · cases h
  | mul x y ix iy =>
    rw [all_mul] at h
    obtain ⟨m, hx⟩ := ix h.1
    obtain ⟨n, hy⟩ := iy h.2
    refine ⟨m+n, ?_⟩
    rw [Nat.cast_add, WW.coeff_mul]
    simpa only [add_zero] using hx.tensor hy

namespace Model

variable {R : Realization} [R.World] (M : Model R) [M.Full]
variable {α I : Type} [Finite I] [LinearOrder I] {b : Budget α} {B : α → AxBlock ℝ I}
variable {w : WW Unit} {x y : I} {c d : α → ℝ} {e : Cut (Ctrl b.u Seam)}


private theorem sum_trip
    (hw : w.All fun a _ => a.neg = false)
    (he : (Gate.edge (b := b) x y e).WF)
    (hc : Lin b.u c) (hd : Lin b.u d)
    (hf : ∀ i, Forward (e.val i) (c i) (d i))
    (hb : b.Light) (hB : ∀ i, M.Allows (B i)) :
    ∃ P : Ctrl b.u Pole, 0 ≤ P ∧
    ∃ f : ∀ i, WOp (w.focus y (d i)) (w.focus x (c i)),
      (M.station b B).Works (.edge x y e) (Twist.unary x P) f ∧
      ∀ i p l, (f i).mat p l = w.coeff.act p (l x / l y) := by
  induction w with
  | base s =>
    refine ⟨0, le_rfl, (fun _ => WOp.id (.base s)), ?_, ?_⟩
    · rw [Twist.unary_zero]
      exact (M.station b B).id he (ModelPlan.Valid.base b hB _)
    · simp
  | atom a =>
    rw [WW.all_atom] at hw
    obtain ⟨A, _|_⟩ := a
    case true => cases hw
    obtain ⟨P,hP,h⟩ := PriceTable.pays_control A e.val.controlled he.2
    refine ⟨⟨P,hP⟩, fun i => (h i).nonneg, _, Station.Transport.tranSign
      (.plus A) _ _ c d e true ⟨P,hP⟩ he hf h
      (M.valid hb hB (.ins _ _ hc)) (M.valid hb hB (.ins _ _ hd)), ?_⟩
    intros
    rw [WOp.mat_tranSign]
    rfl
  | mul u v iu iv =>
    rw [WW.all_mul] at hw
    obtain ⟨P,hP,f,F,a⟩ := iu hw.1
    obtain ⟨Q,hQ,g,G,b⟩ := iv hw.2
    refine ⟨P+Q, add_nonneg hP hQ, (fun i => (f i).tensor (g i)), ?_, ?_⟩
    · rw [Twist.unary_add]
      exact F.tensor G
    · intro i p l
      rw [WOp.mat_tensor,a,b]
      rfl


/-- Transport of a fixed tensor of primaries across an effective compact seam,
with controlled payments chosen at both endpoints; only a *single* fee,
calculated for the whole tensor. -/
public theorem jump {P Q : Ctrl b.u Pole}
    (hw : w.All fun a _ => a.neg = false)
    (he : (Gate.edge (b := b) x y e).WF)
    (hc : Lin b.u c) (hd : Lin b.u d)
    (hf : ∀ i, Forward (e.val i) (c i) (d i))
    (hb : b.Light) (hB : ∀ i, M.Allows (B i))
    (hpay : ∀ i p, SharpPays p w.coeff (e.val i) (P i) (Q i)) :
    (M.station b B).Works (.edge x y e) (Twist.unary x P + Twist.unary y Q)
      (fun i => (WAtom.jump w x y (c i) (d i) (e.atIndex i) (P i) (Q i)).op) := by
  obtain ⟨m, weight⟩ := WW.exists_posWeights hw
  obtain ⟨T,hT,f,F,a⟩ := M.sum_trip hw he hc hd hf hb hB

  let Z : OTb b I := Twist.unary x P + Twist.unary y Q
  let g := fun i => (WAtom.jump w x y (c i) (d i) (e.atIndex i) (P i) (Q i)).op
  have hz : 0 ≤ Z := add_nonneg
    (Twist.unary_nonneg _ fun i => (hpay i default).first)
    (Twist.unary_nonneg _ fun i => (hpay i default).second)
  have cost (i) : (g i).cost ≤ (Dial.ord b I).eval i Z := by
    simp [g,Z]
    exact le_rfl

  -- Add the constituent fees, and replace at this larger twist.
  have avail (i) : (g i).Avail := fun p =>
    WAtom.jump_availAt he.1 (he.2.compact _) (hf i) ⟨m,weight.localRep p⟩ (hpay i p)
  let k : Cut (OTb b I) := unaryCut x ⟨T,hT⟩
  have large : (M.station b B).Works (.edge x y e) (Z + k.val) g := by
    refine (F.relax (le_add_of_nonneg_left hz)).replace ?_ avail
      (fun i => (cost i).trans (((Dial.ord b I).eval i).monotone'
        (le_add_of_nonneg_right k.property))) ?_
    · simp [g, WOp.Single]
    · intro i p l _
      exact a i p l

  -- Retract the increase, by regularity.
  refine large.tighten k ?_ cost
  intro z vz
  have h := (M.frame vz).regular_contact (M.isPMat vz).toIsSheaf (.seam he.1 e ⟨T,hT⟩)
  exact (h.subperm (List.Perm.swap ..).subperm).head

end Model
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
