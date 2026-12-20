module
public import OAI.NumberTheory.EllipticRank.Oscillator.Guest.Rooms

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

private theorem flatSwap {I A B C : Type} [Finite A] [Nonempty A] (i : I)
    {X : A → B} {Y : A → C} (h : Indep X Y) :
    ∃ p : Equiv.Perm (A × (I → A)),
      (∀ j ≠ i, ∀ x, (p x).2 j = x.2 j) ∧
      (∀ x, X (p x).1 = X x.1) ∧ (∀ x, Y (p x).1 = Y (x.2 i)) := by
  classical
  obtain ⟨e,s,t⟩ := h.shunt
  let f := ((Equiv.refl A).prodCongr (Equiv.piSplitAt i (fun _ => A))).trans
    (Equiv.prodAssoc ..).symm
  let p := (f.trans (e.prodCongr (Equiv.refl _))).trans f.symm
  have u x : f (p x) = (e (x.1,x.2 i), (fun j => x.2 j.val)) :=
    f.apply_symm_apply _
  refine ⟨p,fun j hj x => congrFun (congrArg Prod.snd (u x)) ⟨j,hj⟩,
    fun x => ?_,fun x => ?_⟩
  · exact (congrArg X (congrArg Prod.fst (congrArg Prod.fst (u x)))).trans (s _)
  · exact (congrArg Y (congrArg Prod.fst (congrArg Prod.fst (u x)))).trans (t _)

variable {E : EC.Env} {B C : Obj.{0}} {i : ℕˢ}

theorem route (hi : i < Radio.rooms) {X : Read E B} {Y : Read E C}
    (h : hIndep X Y) (bx : WideArrow X) (by' : WideArrow Y) :
    ∃ p : HPerm (Source E), Broad p ∧ ChecksIn p i ∧
      (∀ x, X (lobby E (p x)) = X (lobby E x)) ∧
      (∀ x, Y (lobby E (p x)) = Y (guest E i x)) := by
  have bi := broad_room hi
  have e : ∃ p : HPerm (Source E), ChecksIn p i ∧
      (∀ x, X (lobby E (p x)) = X (lobby E x)) ∧
      (∀ x, Y (lobby E (p x)) = Y (guest E i x)) := by
    standardize with hi h
    obtain ⟨p,k,t,u⟩ := flatSwap (⟨i,hi⟩ : Fin _) h
    refine ⟨p,fun j hj x => ?_,t,by simpa only [dite_eq_left hi]⟩
    simp only [dite_eq_left (hj.trans hi)]
    exact k _ (fun e => hj.ne (congrArg Fin.val e)) x
  exact ⟨★(Classical.choose e),by brief,★(Classical.choose_spec e)⟩
