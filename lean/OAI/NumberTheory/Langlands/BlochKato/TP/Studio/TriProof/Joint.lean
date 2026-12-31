module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Loom.CutFar
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Cover

/-!
# Joint detection for disjoint mark pieces
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

namespace TriProof

open Function

variable {R : Type} [Ring R]

section
variable {D : Type} [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable {F : Fabric R D} {K : Set D}

private lemma cut_zero_zero (d : D) (x : F.slot K d) : (F.cut K 0 d).f x = 0 := by
  apply (F.exact_cut K le_rfl d _).mpr
  suffices ∀ e (he : e = d) (p : e ≤ d), x ∈ Set.range (F.up K p).f from
    this _ (sub_zero _) _
  rintro _ rfl p
  exact ⟨x, F.up_self ..⟩

private lemma cut_zero_add {a b : D} (crt : F.CRT a b) (hK : K.Finite) (reg : F.Reg K)
    {d : D} {x : F.slot K d}
    (ha : (F.cut K a d).f x = 0) (hb : (F.cut K b d).f x = 0) :
    (F.cut K (a+b) d).f x = 0 := by
  obtain ⟨xa,hxa⟩ := (F.exact_cut K crt.left d _).mp ha
  obtain ⟨xb,hxb⟩ := (F.exact_cut K crt.right d _).mp hb
  have p : d-(a+b) ≤ d-b := sub_le_sub le_rfl (le_add_of_nonneg_left crt.left)
  have q : d-(a+b) ≤ d-a := sub_le_sub le_rfl (le_add_of_nonneg_right crt.right)
  have r := sub_le_self d crt.right
  have mv := crt.mv hK reg p q r (sub_le_self d crt.left)
    (by rw [add_comm a b, sub_add_eq_sub_sub, sub_add_cancel])
    (by rw [sub_add_eq_sub_sub, sub_add_cancel]) (sub_add_cancel ..).symm
  obtain ⟨y,hy,-⟩ := mv.glue (hxb.trans hxa.symm)
  refine (F.exact_cut K (add_nonneg crt.left crt.right) d _).mpr ⟨y, ?_⟩
  rw [← F.up_up _ p r,hy,hxb]

end

variable {P S : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Turn S]

private lemma disjoint_sum {ι : Type} {p : P} (hp : 0 ≤ p) (q : ι → P)
    (hq : ∀ i, 0 ≤ q i) (s : Finset ι) (h : ∀ i ∈ s, p ⊓ q i = 0) :
    p ⊓ (∑ i ∈ s, q i) = 0 := by
  refine le_antisymm ?_ (le_inf hp (Finset.sum_nonneg (fun i _ => hq i)))
  suffices ∀ x, x ≤ p → x ≤ ∑ i ∈ s, q i → x ≤ 0 from this _ inf_le_left inf_le_right
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, add_comm]
    intro x hx he
    have hs := ih (fun j hj => h _ (Finset.mem_insert_of_mem hj))
    have h' := hs _ ((sub_le_self x (hq i)).trans hx) (sub_le_iff_le_add.mpr he)
    rw [← h i (by simp)]
    exact le_inf hx (sub_nonpos.mp h')

variable {B : Type} [AddCommGroup B] [Lattice B] [IsOrderedAddMonoid B]
  {F : Fabric R (Twist P S)} {t : Bed P S B} {a : Roads S}

lemma joint (h : F.Loom t a) (hb : F.Bounds t a) {l : Route P S} (hl : l.Legal a)
    {i : ℕ} (hi : i ∉ l.pay) (d : Twist P S) :
    ∃ b : B, ∀ ⦃n : ℕ⦄ (p : Fin n → P), (∀ j, 0 ≤ p j) →
      Pairwise (fun j k => p j ⊓ p k = 0) → b ≤ ∑ j, t.pole (p j) →
      ∀ x : (F.slot l.cuts d).H 0, (∀ j, (F.cut l.cuts (mark i (p j)) d).H 0 x = 0) →
      x = 0 := by
  obtain ⟨b,hb⟩ := h.cut_far hb hl hi d
  refine ⟨b, ?_⟩
  intro n p hp hd hm x hx
  apply hb (Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => hp j)) (by rwa [map_sum])
  rw [map_zero]
  obtain ⟨x,rfl⟩ := DC.mkH_surjective _ _ x
  suffices ∀ s : Finset (Fin n),
      (F.cut l.cuts (mark i (∑ j ∈ s, p j)) d).f x = 0 by
    rw [DC.Hom.H_mkH]
    exact (congrArg _ (Subtype.ext (this _))).trans (map_zero _)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,map_zero]
    exact cut_zero_zero _ _
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj,map_add]
    have dis := disjoint_sum (hp j) p hp s (fun k hk => hd (ne_of_mem_of_not_mem hk hj).symm)
    refine cut_zero_add (h.covered i dis) l.cuts_finite (h.reg hl.forest) ?_ ih
    let y := (F.cut l.cuts (mark i (p j)) d).cycles 0 x
    have hy : y = 0 := (h.pos.slot _ _).inj ((hx j).trans (map_zero _).symm)
    exact congrArg Subtype.val hy

end TriProof

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
