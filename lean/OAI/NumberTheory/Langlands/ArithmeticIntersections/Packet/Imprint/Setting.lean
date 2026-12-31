module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Imprint.Bundle
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotMDS
import OAI.NumberTheory.Langlands.PP.Prod

/-!
# Placing bundled predicates on the packet axes

The keys for two different packet names need not be disjoint
(one is zero!), but form *tensor* coordinates in the direct-key
sense of the Packet apparatus. We compare the single placed
predicate in bundled unit coordinates with the cut
obtained by putting a copy on each key.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Imprint

open Set
open scoped Ac

variable {S : Space}

private lemma branch {a b : Mat} (x : S.pred a) (y : S.pred b) (e : Frame (bip a b)) :
    (∃ l : Frame a, (∀ i, l i = e (Mat.left i)) ∧
      Cut.place l x ≤ Cut.place e (S.prod x y)) ∧
    (∃ r : Frame b, (∀ i, r i = e (Mat.right i)) ∧
      Cut.place r y ≤ Cut.place e (S.prod x y)) := by
  constructor
  · let l : Frame a := ⟨⟨fun i => e (Mat.left i),
      fun _ _ h => Sum.inl.inj (e.emb.injective h)⟩⟩
    have sub : l.range ⊆ e.range := by rintro _ ⟨i,rfl⟩; exact e.mem_range (Mat.left i)
    have eq : l.change e = bip.inl := by
      refine Mat.ext fun i j => ?_
      rw [Frame.change, Mat.get_of, Mat.get_inl]
      have arg : l j = e i ↔ i = Mat.left j := eq_comm.trans e.emb.injective.eq_iff
      simp only [arg]
    refine ⟨l,fun _ => rfl,?_⟩
    rw [← Cut.place_expand sub, Cut.place_le_place, eq, S.map_le_iff, S.pre_inl_prod]
  · let l : Frame b := ⟨⟨fun i => e (Mat.right i),
      fun _ _ h => Sum.inr.inj (e.emb.injective h)⟩⟩
    have sub : l.range ⊆ e.range := by rintro _ ⟨i,rfl⟩; exact e.mem_range (Mat.right i)
    have eq : l.change e = bip.inr := by
      refine Mat.ext fun i j => ?_
      rw [Frame.change, Mat.get_of, Mat.get_inr]
      have arg : l j = e i ↔ i = Mat.right j := eq_comm.trans e.emb.injective.eq_iff
      simp only [arg]
    refine ⟨l,fun _ => rfl,?_⟩
    rw [← Cut.place_expand sub, Cut.place_le_place, eq, S.map_le_iff, S.pre_inr_prod]

private lemma here_single (e : Frame Mat.one) (i) :
    Frame.single (e i) = e := by
  ext j : 1
  rw [Frame.single_apply,Subsingleton.elim i j]

private lemma leaf (x : S.pred Mat.one) (n : ℕ) (e : Frame (bundle n)) (i) :
    Cut.place (.single (e i)) x ≤ Cut.place e (stack S x n) := by
  induction n with
  | zero =>
    erw [here_single e i]
    exact le_refl _
  | succ n ih =>
    obtain ⟨⟨l,le,h⟩,⟨r,re,k⟩⟩ := branch x (stack S x n) e
    cases i with
    | inl j =>
      change Cut.place (.single (e (Mat.left j))) x ≤ _
      erw [← le j,here_single]
      exact h
    | inr j =>
      change Cut.place (.single (e (Mat.right j))) x ≤ _
      erw [← re j]
      exact (ih r j).trans k

namespace PacketName

variable (p : PacketName)

lemma setting (x : S.pred Mat.one) (e : Frame p.shape) (r : e.range = ↑p.pack.keys) :
    Cut.place e (p.fill x) = Cut.copies p.pack.keys x := by
  symm
  have sub : Cut.copies p.pack.keys x ≤ Cut.place e (p.fill x) := Finset.sup_le fun k hk => by
    obtain ⟨i,rfl⟩ := r.ge hk
    exact leaf x _ e i
  apply Cut.eq_of_le_of_rk_ge sub
  rw [Cut.rk_place,p.len_fill,Cut.rk_copies,Pack.card_keys, ← p.size_eq]
  exact le_refl _

private lemma card_bundle (n : ℕ) : Fintype.card (Idx (bundle n)) = n+1 := by
  induction n with
  | zero =>
    change Fintype.card (Idx Mat.one) = 1
    simp
  | succ n ih =>
    have step := Fintype.card_congr
      (show Idx (bundle (n+1)) ≃ Idx Mat.one ⊕ Idx (bundle n) from Equiv.refl _)
    rw [step,Fintype.card_sum,ih]
    simp [Nat.add_comm]

lemma frame : ∃ e : Frame p.shape, e.range = ↑p.pack.keys := by
  let f : Idx p.shape ≃ p.pack.keys := Fintype.equivOfCardEq (by
    rw [Fintype.card_coe,Pack.card_keys,shape,card_bundle]
    rfl)
  let e : Frame p.shape := ⟨⟨fun i => (f i).1,Subtype.val_injective.comp f.injective⟩⟩
  refine ⟨e,Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨i,rfl⟩; exact (f i).2
  · intro k hk
    obtain ⟨i,h⟩ := f.surjective ⟨k,hk⟩
    exact ⟨i,congrArg Subtype.val h⟩

end PacketName

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Imprint
