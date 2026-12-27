module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.GuardKill
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Reveal.Reveal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Quot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Place
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.RefinedPole.Ordinary

/-!
# Splitting at p

For edge + unary, split the unary into its p-part and the away part. On
the first we have propagation, on the second opposite p-pin invertible
(by propagation back and incidence), with spectators forest-regular
on this latter part.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open BSD P2 P3 Patch SharedCat
open scoped BSD.SharedCat.Cut

namespace BSD.P4.Sense

private lemma via_iso {C : Type*} [Category* C]
    {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {X : T ⥤ C} {a : Cut T} (h : ∀ d, IsIso (QSlot.inc X a d)) : QSlot.Reg X a :=
  fun d => by infer_instance

variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I] (S : Sense R p I)
variable (x : Wrd I) (l : I → Leg)

variable {i j : I} (hij : i ≠ j) {s : Cut Seam} (hs : edge s.val)
  {r : Cut (RefinedPole p)}

open RefinesPole

omit [Finite I] [LinearOrder I] in
private lemma major (hr : r.val.away = 0) (i : I) : ∃ b,
    unaryCut (S := Seam) i r ≤ unaryCut i (pinCut (RefinedPole p) (.finite p) b) := by
  refine ⟨⟨‖r.val.here‖, norm_nonneg _⟩, (Twist.unaryHom i).monotone' ?_⟩
  rw [coe_pinCut, RefinedPole.ordinary_uniform]
  exact ⟨hr.le, (le_abs_self _).trans (Duration.abs_le_const_norm _)⟩

include hij

private lemma clean_side : QSlot.Regular S.mat [seamCut i j s, unaryCut i r] :=
  S.mat_frame.regular_contact S.mat_pMat.toIsSheaf (.seam hij _ _)

omit [LinearOrder I] hij in
/-- Restricting the unary. -/
private lemma here_pair {g} (h : QSlot.Killed
    (QSlot S.mat [seamCut i j s, unaryCut i r]) g)
    {b : Cut (RefinedPole p)} (hb : unaryCut (S := Seam) i b ≤ unaryCut i r) :
    QSlot.Killed (QSlot S.mat [seamCut i j s, unaryCut i b]) g := by
  refine h.res ?_
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rintro _ (rfl|rfl)
  · exact QSlot.killed _ List.mem_cons_self
  · exact (QSlot.killed _ (by simp)).mono hb

include hs

private lemma paid_here (hr : r.val.away = 0) :
    ∃ g, QSlot.Killed (QSlot S.mat [seamCut i j s, unaryCut i r]) (unaryCut j g) := by
  obtain ⟨b,hb⟩ := major hr i
  obtain ⟨_,pay⟩ := exists_costPin (RefinedPole p) s (.of_edge hs) (.finite p) b
  exact ⟨_, S.here_pair (S.mat_frame.killed_pair S.mat_pMat.toIsSheaf (.costPin hij pay)) hb⟩

private lemma paid_away (hr : r.val.here = 0)
    {q : Cut (RefinedPole p)} (hq : q.val.away = 0) :
    SlotAcyclic (RΓ S.mat) [unaryCut j q, seamCut i j s, unaryCut i r] := by
  obtain ⟨b,hb⟩ := major hq j
  refine SlotAcyclic.of_le ?_ hb
  obtain ⟨w,pay⟩ := exists_costPin (RefinedPole p) (revCut s)
    (.of_edge (ForestSite.rev_edge (RefinedPole p) ℝ hs)) (.finite p) b
  have ha : apart (pinCut (RefinedPole p) (.finite p) w).val r.val := by
    rw [coe_pinCut, RefinedPole.ordinary_uniform, r.val.apart_ofDuration_left]
    simp [hr]
  have z := S.mat_frame.paid (.costPin hij.symm pay) ha
  rw [seamCut_rev] at z
  exact z.subperm (List.Perm.swap ..).subperm

private lemma endpoint_iso (hr : r.val.here = 0)
    {k} (hk : k = i ∨ k = j)
    {q : Cut (RefinedPole p)} (hq : q.val.away = 0) :
    ∀ d, IsIso (QSlot.inc
      (QSlot (S.slice x l) [seamCut i j s, unaryCut i r]) (unaryCut k q) d) := by
  suffices z : SlotAcyclic (RΓ S.mat) [unaryCut k q, seamCut i j s, unaryCut i r] from
    ((S.sheaf_slice x l).iso_qslot_iff (S.slice_regular x l (S.clean_side hij))).mpr
      (fun _ _ => S.slice_exactAt x l (fun _ _ => z _ _))
  rcases hk with rfl|rfl
  · have ha : apart q.val r.val := by simp [RefinedPole.apart_iff,hq,hr]
    exact SlotAcyclic.of_mem (S.mat_frame.cr k ha) (by simp)
  · exact S.paid_away hij hs hr hq

private lemma endpoint_reg (hr : r.val.here = 0) {k} (hk : k = i ∨ k = j) :
    QSlot.Reg (QSlot (S.slice x l) [seamCut i j s, unaryCut i r]) (S.unet.c k) := by
  have h := via_iso (S.endpoint_iso x l hij hs hr hk (q := winPole p) rfl)
  exact h

private lemma part_transfer (hr : r.val.away = 0 ∨ r.val.here = 0) :
    S.Transfers [seamCut i j s, unaryCut i r] := by
  rcases hr with here|away
  · obtain ⟨_,g⟩ := S.paid_here hij hs here
    exact S.transfers_pair (S.clean_side hij) hij
      (QSlot.killed _ (List.mem_cons_of_mem _ List.mem_cons_self)) g
  refine S.transfers_regular fun x l k => ?_
  rcases eq_or_ne k i with rfl|hi
  · exact S.endpoint_reg x l hij hs away (.inl rfl)
  rcases eq_or_ne k j with rfl|hj
  · exact S.endpoint_reg x l hij hs away (.inr rfl)
  have t : Twist.EdgeRooted (fun s => edge s.val) [seamCut i j s, unaryCut i r] [j,i] :=
    ⟨fun k => if i = k then 0 else 1,
      .cons (.edge i (by simp [hij]) ⟨revCut s, ForestSite.rev_edge (RefinedPole p) ℝ hs,
        (seamCut_rev ..).symm⟩)
        (by simp [hij.symm]) (.cons (.mark ⟨_, rfl⟩) (by simp) .nil)⟩
  exact S.slice_reg x l (S.clean_side hij) (S.mat_pMat.toIsSheaf.reg_qslot (S.clean_side hij)
    (S.mat_frame.forest .edgeFrame
      (t.unary (by simp [hi,hj]) (winPole p)).forest).nonneg)

public theorem edge_kill {g}
    (h : QSlot.Killed (QSlot S.mat [seamCut i j s, unaryCut i r]) g) :
    QSlot.Killed (QSlot (S.slice x l) [seamCut i j s, unaryCut i r]) g := by
  let ps := [seamCut i j s, unaryCut i r]
  have part (a b : Cut (RefinedPole p)) (he : a+b = r)
      (hr : a.val.away = 0 ∨ a.val.here = 0) :
      QSlot.Killed (QSlot (S.slice x l) ps) (g + unaryCut i b) := by
    have e : unaryCut (S := Seam) i a + unaryCut i b = unaryCut i r := by
      rw [← he]; exact Subtype.ext (Twist.unary_add ..).symm
    refine Reveal.pay (qs := [unaryCut i a]) ?_ ?_
    · intro c hc
      obtain rfl := List.mem_singleton.mp hc
      rw [e]; exact QSlot.killed _ (by simp [ps])
    · exact (S.part_transfer hij hs hr x l (S.here_pair h (by rw [← e]; exact le_self_add))).res
        (QSlot.killed_of_subset _ (qs := unaryCut i a :: ps) (by simp [ps]))
  obtain ⟨a,b,e,ha,hb⟩ := separate r
  have hd : apart a.val b.val := by simp [RefinedPole.apart_iff,ha,hb]
  exact Reveal.both
    ((S.slice_regular x l (S.clean_side hij)).crt (S.sheaf_slice x l)
      (S.slice_cr x l i hd)).1
    (part b a ((add_comm ..).trans e) (.inr hb)) (part a b e (.inl ha))

end BSD.P4.Sense

end OAI.NumberTheory.BirchSwinnertonDyer
