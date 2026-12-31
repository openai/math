module

public import OAI.Geometry.PlaneColoring.Angular.SeededReachability
public import OAI.Geometry.PlaneColoring.Angular.GapCodes

/-! Reachability by interpolating along an interval. -/

open OAI.Tactic

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Angular
open Pipes Book SIMD
open Relation Set

variable {A K : Type}

def Interpolating (F : ℝ → Bool → K) : Prop :=
  ∀ ⦃x y⦄, x < y → TransGen (fun u v => u < v ∧ F u true = F v false) x y

theorem RegularKey.interpolating {H : Cover} {s : Score H} {f : Ang → Bool → K}
    {g : GI} (hf : RegularKey s g.rev f) (a : Ang) :
    Interpolating (fun x => f (go g a x)) := by
  intro x y h
  induction a using QuotientAddGroup.induction_on with | _ t =>
    let R (u v : ℝ) := u < v ∧ f (go g t u) true = f (go g t v) false
    change TransGen R x y
    cases e : g.rev
    · have motion (z : ℝ) : go g t (z-t) = z := by
        simp [go, Frame.sgn, e]
      rw [e] at hf
      rw [← add_sub_cancel_right x t, ← add_sub_cancel_right y t]
      refine TransGen.lift (p := R) (fun z => z-t) ?_ _ _ (hf.interp (add_lt_add_left h t))
      rintro u v ⟨lt, eq⟩
      exact ⟨sub_lt_sub_right lt _, by rwa [motion, motion]⟩
    · have motion (z : ℝ) : go g t (t-z) = z := by
        simp [go, Frame.sgn, e]
      rw [e] at hf
      rw [← sub_sub_cancel t x, ← sub_sub_cancel t y]
      refine TransGen.lift (p := R) (fun z => t-z) ?_ _ _
        (TransGen.swap _ _ (hf.interp (sub_lt_sub_left h t)))
      rintro u v ⟨lt, eq⟩
      exact ⟨sub_lt_sub_left lt _, by rw [motion, motion]; exact eq.symm⟩

/-- Reach in both directions to both ends of any arc along an interval.

Arc 0 is a seed, with right key at parameter 0 and left key at the very
end. At every interior parameter there is an arc with the given left/right
keys, and the keys can be interpolated in increasing order.
-/
theorem Reach.of_walk {ok : A → Prop} {seed : A → Bool} {key : A → Bool → K}
    {F : ℝ → Bool → K} {L : ℝ}
    (arc : ℝ → A) (hint : Interpolating F)
    (hok : ∀ t ∈ Ico 0 L, ok (arc t)) (hs : seed (arc 0))
    (hl : ∀ t ∈ Ioo 0 L, key (arc t) false = F t false)
    (hr : ∀ t ∈ Ico 0 L, key (arc t) true = F t true)
    (hend : key (arc 0) false = F L false)
    {t : ℝ} (ht : t ∈ Ico 0 L) (forward side : Bool) :
    Reach ok seed key forward (key (arc t) side) := by
  let R := Reach ok seed key
  have path {x y} (hx : 0 ≤ x) (hy : y ≤ L) (h : x < y) :
      x < y ∧
      (R true (F x true) → R true (F y false)) ∧
      (R false (F y false) → R false (F x true)) := by
    have p := hint h
    clear h
    induction p with
    | single h => rw [h.2]; exact ⟨h.1, id, id⟩
    | @tail z y _ h ih =>
      have hz := h.1.trans_le hy
      obtain ⟨lt, fw, bw⟩ := ih hz.le
      have hm : z ∈ Ioo 0 L := ⟨hx.trans_lt lt, hz⟩
      have hm' : z ∈ Ico 0 L := ⟨hm.1.le, hm.2⟩
      rw [← hl _ hm] at fw bw
      rw [← h.2, ← hr _ hm']
      exact ⟨lt.trans h.1, fun a => .step (hok _ hm') (fw a),
            fun b => bw (.step (hok _ hm') b)⟩
  have h0 : 0 ∈ Ico 0 L := ⟨le_rfl, ht.1.trans_lt ht.2⟩
  have start : R true (F 0 true) := by
    rw [← hr _ h0]
    exact .start (hok _ h0) hs
  have finish : R false (F L false) := by
    rw [← hend]
    exact .start (hok _ h0) hs
  have fw : R true (key (arc t) false) := by
    rcases ht.1.lt_or_eq with h | h
    · rw [hl _ ⟨h,ht.2⟩]
      exact (path le_rfl ht.2.le h).2.1 start
    · rw [← h, hend]
      exact (path le_rfl le_rfl h0.2).2.1 start
  have bw : R false (key (arc t) true) := by
    rw [hr _ ht]
    exact (path ht.1 le_rfl ht.2).2.2 finish
  cases forward <;> cases side
  · exact .step (hok _ ht) bw
  · exact bw
  · exact fw
  · exact .step (hok _ ht) fw

end OAI.Geometry.PlaneColoring.Angular
