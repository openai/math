module
public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.Proof.Square
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Wt
import OAI.NumberTheory.BSD.RADCOM.C03.Stack.Total
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.DepthBasic
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Basic
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Semi
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Loss.Basic

/-!
# Squares and rank tests
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Table
open Ob Arr

section
variable {C : Sheet} {F G : C.RF}

def tapeTest (F : C.RF) (p q : Nat.Primes) (u v : ℝ) :=
  (F.tape.rad p u (u+v)).copair (F.tape.rad q v (u+v))

lemma Valid.tapeTest_on (h : F.Valid) (p q u v) :
    F.tapeTest p q u v :ₒ F.T u ⊞ F.T v ⟶ F.T (u+v) :=
  (h.tape.rad ..).copair (h.tape.rad ..)

namespace IsHom
variable {m : SlotV → C.Arr} (hm : F.IsHom G m) (hf : F.Valid) (hg : G.Valid)
include hm hf hg

lemma tapeSq (p q u v) :
    TransportSq (F.tapeTest p q u v) (G.tapeTest p q u v)
      (m (.tape u) ⊞ m (.tape v)) (m (.tape (u+v))) := by
  refine .of_on (hf.tapeTest_on ..) (hg.tapeTest_on ..)
    ((hm.on _).plus (hm.on _)) (hm.on _) ?_
  unfold tapeTest
  rwₒ [comp_copair, copair_plus, hm.tape.rad, hm.tape.rad]

lemma radSq (B p u v) :
    TransportSq ((F.slot B).rad p u v) ((G.slot B).rad p u v)
      (m (.slot B u)) (m (.slot B v)) :=
  .of_on ((hf.slot B).rad ..) ((hg.slot B).rad ..)
    (hm.on _) (hm.on _) ((hm.slot B).rad ..)

lemma evalSq (B w) :
    TransportSq (F.eval B w) (G.eval B w) (m (.tape w)) (m (.slot B w)) :=
  .of_on (hf.eval ..) (hg.eval ..) (hm.on _) (hm.on _) (hm.eval ..)

omit hf hg in
lemma jointSq {ι : Type*} [Finite ι] (A : ι → Box) (w) :
    TransportSq (F.joint A w) (G.joint A w) (m (.tape w))
      ((F.slots A w).diag (G.slots A w) fun i => m (.slot (A i) w)) := by
  refine .of_on (F.joint_on ..) (G.joint_on ..) (hm.on _) (Stack.diag_on ..) ?_
  rw [joint, joint, Stack.diag_lift, Stack.lift_comp _ (hm.on _)]
  · simp only [hm.eval]
  · exact fun _ => hm.on _

end IsHom
end

variable {W : Coh} {P : GoodSet} {F : W.C.RF}

structure Formed (F : W.C.RF) (P : GoodSet) : Prop extends F.RFLaws P where
  bundle (i) : W.Bundle (F.obj i)
  neutral (w) : W.Neutral (F.T w)
  rank (i) : W.r (F.obj i) = F.ρ * i.scale

lemma BaseRF.formed [W.Here] (h : F.BaseRF P) : F.Formed P :=
  ⟨h.toRFLaws,h.bundle,h.tape.neutral,h.rank⟩

namespace Formed
variable (h : F.Formed P)
include h

lemma r_T (w) : W.r (F.T w) = F.ρ * max w 0 := h.rank _
lemma r_S (B w) : W.r (F.S B w) = F.ρ * B.mass := h.rank _

lemma tapeRank (p q) {u v} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    RankTest (F.tapeTest p q u v) :=
  .mk_on (h.valid.tapeTest_on ..)
    ((h.neutral u).plus (h.neutral v)).bundle (h.bundle _)
    (by rw [W.r_plus, h.r_T, h.r_T, h.r_T,
      max_eq_left hu, max_eq_left hv, max_eq_left (add_nonneg hu hv), mul_add])

lemma radRank (B p u v) : RankTest ((F.slot B).rad p u v) :=
  .mk_on ((h.valid.slot B).rad ..) (h.bundle _) (h.bundle _)
    ((h.r_S _ _).trans (h.r_S _ _).symm)

lemma evalRank (B) : RankTest (F.eval B B.mass) :=
  .mk_on (h.valid.eval ..) (h.bundle _) (h.bundle _)
    (by rw [h.r_T, h.r_S, max_eq_left B.mass_nonneg])

lemma tape_iso {p q u v} (g : (W.η.arr (F.tapeTest p q u v)).Iso) :
    (F.tapeTest p q u v).Iso := by
  have a := (h.neutral u).plus (h.neutral v)
  have b := h.neutral (u+v)
  exact Coh.Isogeny.iso ⟨a.bundle, b.bundle, h.valid.tapeTest_on .., g⟩
    (by rw [a.eq, b.eq])

lemma jointRank {p t} {ι : Type} [Finite ι] {A : ι → Box}
    (pa : Box.Period p t A) : RankTest (F.joint A (t * logPrime p)) := by
  let := Fintype.ofFinite ι
  refine .mk_on (F.joint_on ..) (h.bundle _)
    ((W.bundle_stack_iff _).mpr fun _ => h.bundle _) ?_
  have nn : 0 ≤ t * logPrime p := pa.sum_mass ▸ Finset.sum_nonneg fun _ _ => Box.mass_nonneg _
  rw [h.r_T, W.r_stack, max_eq_left nn]
  calc
    _ = F.ρ * ∑ i, (A i).mass := by rw [pa.sum_mass]
    _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => (h.r_S ..).symm

end Formed
end OAI.NumberTheory.BSD.RADCOM.Sheet.Table
