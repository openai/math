module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Sound

/-! # Low-degree identities -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope


open P3.Paired CategoryTheory Limits

variable {P : Config}

namespace Config
variable (P)

def second : Test P := P.endpoint 0 {1} ⟨1,by simp⟩


lemma solo_le {a b : Test P} {i} (e : a.face = {i}) (hi : i ∈ b.face) : a ≤ b := by
  have s : a.face ⊆ b.face := by simpa [e]
  refine ⟨s,fun _ hb => ⟨fun _ h => hb.1 _ (s h),fun _ h => ?_⟩⟩
  have eq0 {j} (hj : j ∈ a.face) : j = i := by simpa only [e, Finset.mem_singleton] using hj
  exact (h.2 ((eq0 h.1).trans (eq0 a.mem).symm)).elim

lemma left (i) : P.cell 0 1 first ≤ P.cell 1 2 i :=
  P.solo_le (i := 0) (show Relay.initial 1 = _ by decide) (show 0 ∈ Relay.initial 2 by decide)

lemma right (i) : P.second ≤ P.cell 1 2 i :=
  P.solo_le rfl (show 1 ∈ Relay.initial 2 by decide)

lemma solo (k l) : P.cell k 1 first ≤ P.cell l 1 first :=
  P.solo_le (i := 0) (show Relay.initial 1 = _ by decide) first.property

end Config

variable {C : Type*} [Category* C] [Preadditive C]

def turn {A : C} (f : A ⟶ A) : ℕ → (A ⟶ A)
  | 0 => 𝟙 _
  | n+1 => f ≫ turn f n

namespace Script

abbrev rawP (s : Script P) : Grid P 0 1 0 1 := s.delta .p 1
abbrev rawC (s : Script P) : Grid P 0 1 0 2 := s.delta .c 1
abbrev readTwo (s : Script P) : Grid P 1 2 0 1 := s.readOld 2

/-- Low-degree identities, at the actual matrix level (so preserved by
any additive functor). Reading singleton 0 in degree 2 yields exactly
the differential at the head, and reading singleton 1 there gives zero.
Delayed evaluation at singleton 0 is given by the pivot. -/
structure Pulse (s : Script P) (X : Sys P C) : Prop where
  active : X.active 0 1 first = 𝟙 _
  left_p :
    ∑ i, X.arr (P.left i) ≫ X.run s.readTwo i first =
      𝟙 _ + X.run s.rawP first first
  left_c (j : Center 2) :
    ∑ i, X.arr (P.left i) ≫ X.run (s.readNew 2) i j =
      X.run s.rawC first j
  right_p :
    ∑ i, X.arr (P.right i) ≫ X.run s.readTwo i first = 0
  right_c (j : Center 2) :
    ∑ i, X.arr (P.right i) ≫ X.run (s.readNew 2) i j = 0
  spot (k) :
    X.run (s.spotNew k 1) first first =
      turn (-X.run s.rawP first first) (k+1) ≫ X.arr (P.solo 0 k)

abbrev cHead (s : Script P) {X : Sys P C} {R : ℤ → C} (L : Lines X R) : R 1 ⟶ R 2 :=
  (s.blocks L).c 1

namespace Pulse

variable {s : Script P} {X : Sys P C}
variable (b : s.Pulse X)


section Base
variable {D : Type*} [Category* D] [Preadditive D] (F : C ⥤ D) [F.Additive]

omit [Preadditive C] [Preadditive D] [F.Additive] in
private lemma map_arr {a a'} (h : a ≤ a') :
    F.map (X.arr h) = (X.map F).arr h := rfl

omit [Preadditive C] [Preadditive D] [F.Additive] in
private lemma map_turn {A : C} (f : A ⟶ A) (k) :
    F.map (turn f k) = turn (F.map f) k := by
  induction k with
  | zero => exact F.map_id _
  | succ k ih => rw [turn, F.map_comp, ih, turn]

include b in
lemma map : s.Pulse (X.map F) where
  active := by rw [← X.map_active, b.active, F.map_id]; rfl
  left_p := by simpa [map_arr, Sys.map_run] using! congrArg F.map b.left_p
  left_c j := by simpa [map_arr, Sys.map_run] using congrArg F.map (b.left_c j)
  right_p := by simpa [map_arr, Sys.map_run] using congrArg F.map b.right_p
  right_c j := by simpa [map_arr, Sys.map_run] using congrArg F.map (b.right_c j)
  spot k := by simpa [map_turn,map_arr, Sys.map_run] using congrArg F.map (b.spot k)

lemma of_map [F.Faithful] (h : s.Pulse (X.map F)) : s.Pulse X := by
  constructor <;> intros <;> apply F.map_injective
  · rw [X.map_active,h.active,F.map_id]; rfl
  all_goals simp only [map_turn,map_arr,Sys.map_run,F.map_comp,F.map_neg,F.map_sum,
    F.map_zero,F.map_add,F.map_id]
  · exact h.left_p
  · exact h.left_c _
  · exact h.right_p
  · exact h.right_c _
  · exact h.spot _

end Base

variable {R : ℤ → C}
variable {L : Lines X R}
variable (fit : L.Fits)
include b fit

@[reassoc] lemma give_take : L.give 1 first ≫ L.take 1 first = 𝟙 _ := by
  simpa only [b.active,Category.comp_id] using fit.diag 1 first

omit b fit in
lemma p_head :
    (s.blocks L).p 1 = 𝟙 _ +
      L.take 1 first ≫ X.run s.rawP first first ≫ L.give 1 first := by
  rw [blocks, Blocks.add_p, Blocks.basic_p]
  congr 1
  refine (s.perturbation_get L .p 1).trans ?_
  change ∑ i, ∑ j, L.take 1 i ≫ X.run s.rawP i j ≫ L.give 1 j = _
  rw [Fintype.sum_unique,Fintype.sum_unique]; rfl

omit b fit in
lemma c_head :
    s.cHead L = ∑ j, L.take 1 first ≫ X.run s.rawC first j ≫ L.give 2 j := by
  rw [cHead, blocks, Blocks.add_c, Blocks.basic_c, zero_add]
  refine (s.perturbation_get L .c 1).trans ?_
  change ∑ i, ∑ j, L.take 1 i ≫ X.run s.rawC i j ≫ L.give 2 j = _
  rw [Fintype.sum_unique]; rfl

lemma give_p :
    L.give 1 first ≫ (s.blocks L).p 1 =
      (𝟙 _ + X.run s.rawP first first) ≫ L.give 1 first := by
  rw [p_head, Preadditive.comp_add, Category.comp_id, Preadditive.add_comp, Category.id_comp,
      b.give_take_assoc fit]

lemma give_c :
    L.give 1 first ≫ s.cHead L =
      ∑ j, X.run s.rawC first j ≫ L.give 2 j := by
  rw [c_head]
  simp_rw [Preadditive.comp_sum,b.give_take_assoc fit]

variable {A : C}
variable (z : A ⟶ X.cell 0 1 first)
variable (z' : A ⟶ X.obj P.second)
variable (h : ∀ i, z ≫ X.arr (P.left i) = z' ≫ X.arr (P.right i))
include h

omit b fit in
lemma agree {B : C} (f : ∀ i, X.cell 1 2 i ⟶ B) :
    z ≫ (∑ i, X.arr (P.left i) ≫ f i) = z' ≫ (∑ i, X.arr (P.right i) ≫ f i) := by
  simp_rw [Preadditive.comp_sum, ← Category.assoc,h]

@[reassoc]
lemma p_zero : z ≫ L.give 1 first ≫ (s.blocks L).p 1 = 0 := by
  rw [b.give_p fit, ← b.left_p, ← Category.assoc, agree z z' h, b.right_p, comp_zero, zero_comp]

@[reassoc]
lemma c_zero : z ≫ L.give 1 first ≫ (s.blocks L).c 1 = 0 := by
  change z ≫ L.give 1 first ≫ s.cHead L = 0
  rw [b.give_c fit, Preadditive.comp_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← b.left_c, ← Category.assoc, agree z z' h, b.right_c, comp_zero, zero_comp]

lemma d_zero (S : Sums R) :
    z ≫ L.give 1 first ≫ (S 1).inr ≫ (s.blocks L).d S 1 = 0 := by
  change z ≫ L.give 1 first ≫ (S 1).inr ≫
    (s.blocks L).block' (sub_add_cancel ..) (add_sub_cancel_right _ _).symm rfl _ _ = 0
  rw [Blocks.block', BinSum.inr_mat, BinSum.comp_lift,BinSum.comp_lift]
  rw [b.p_zero_assoc fit z z' h, b.c_zero_assoc fit z z' h]
  simp only [BinSum.lift, zero_comp, zero_add]

omit h

lemma p_take :
    (s.blocks L).p 1 ≫ L.take 1 first =
      L.take 1 first ≫ (𝟙 _ + X.run s.rawP first first) := by
  simp [p_head,b.give_take fit]

lemma fixed_spot (w : A ⟶ R 1) (hw : w ≫ (s.blocks L).p 1 = 0) (k : ℕ) :
    w ≫ L.take 1 first ≫ X.run (s.spotNew k 1) first first =
      w ≫ L.take 1 first ≫ X.arr (P.solo 0 k) := by
  let x := w ≫ L.take 1 first
  let d := X.run s.rawP first first
  have e : x ≫ (𝟙 _ + d) = 0 := by
    rw [show x = _ from rfl, Category.assoc, ← b.p_take fit, ← Category.assoc,hw,zero_comp]
  rw [Preadditive.comp_add, Category.comp_id] at e
  have t : x ≫ (-d) = x := by rw [Preadditive.comp_neg]; exact (eq_neg_of_add_eq_zero_left e).symm

  have u (n) : x ≫ turn (-d) n = x := by
    induction n with
    | zero => rw [turn, Category.comp_id]
    | succ n ih => rw [turn, ← Category.assoc,t,ih]
  rw [b.spot, ← Category.assoc, ← Category.assoc,u,← Category.assoc]

end Pulse
end Script
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope
