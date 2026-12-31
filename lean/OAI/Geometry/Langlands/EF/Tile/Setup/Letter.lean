module

public import OAI.Geometry.Langlands.EF.Tile.Setup

/-!
# Packing lane letters into sparse Post slots
-/


@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Tile.Setup

open Currency.Param

variable (c : Setup)

abbrev Slot := BitVec c.slots
abbrev Pad := Fin (2 ^ c.slots - c.slots)
abbrev Word := BitVec c.v

def slot : c.Slot ≃ (c.Lane ⊕ c.Pad) :=
  Classical.choice <| Finite.card_eq.mp <| by
    rw [Bits.card, width_bitVec, Nat.card_sum, Nat.card_fin]
    exact (Nat.add_sub_cancel' (Nat.lt_two_pow_self (n := c.slots)).le).symm

/-- Letter at one address: acceptor flag and message; sender flag and
address and message. All destinations are within-lane. -/
abbrev Letter := (Bool × c.Word) × (Bool × c.Addr × c.Word)

abbrev Letters := c.Lane → c.Addr → c.Letter

variable (L : c.Letters)

def castSlot (s : c.Slot) : c.Addr → c.Letter :=
  Sum.elim L (fun _ a => ((false,0), (false,a,0))) (c.slot s)

def post : c.Mail :=
  (fun i => (c.castSlot L i.2 i.1).1,
   fun i =>
      let t := (c.castSlot L i.2 i.1).2
      (t.1, (t.2.1, i.2), t.2.2))

lemma card_as_sum {ι : Type} [Finite ι] (f : ι → Bool) :
    Nat.card {i // f i = true} = ∑ᶠ i, (f i).toNat := by
  let := Fintype.ofFinite ι
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, finsum_eq_sum_of_fintype]
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ => by cases f i <;> rfl

lemma post_load :
    Post.load (c.post L) = ∑ᶠ a, ∑ᶠ l, (L l a).1.1.toNat := by
  change Nat.card {i : c.Addr × c.Slot // (c.castSlot L i.2 i.1).1.1 = true} = _
  rw [card_as_sum, FS.sum_prod_type]
  apply finsum_congr
  intro a
  unfold castSlot
  refine (FS.sum_equiv c.slot (g := fun s =>
    ((Sum.elim L (fun _ a => ((false,0), (false,a,0))) s) a).1.1.toNat) (fun _ => rfl)).trans ?_
  rw [FS.sum_sum_type]
  simp

/-- A sufficient condition to match. -/
def Aligned (f : c.Addr → c.Letter) : Prop :=
  ∃ σ : c.Perm, ∀ a, (f a).2 = ((f (σ a)).1.1, σ a, (f (σ a)).1.2)

lemma post_match (h : ∀ l, c.Aligned (L l)) : Post.Matches (c.post L) := by
  have g (s : c.Slot) : c.Aligned (c.castSlot L s) := by
    unfold castSlot
    cases c.slot s
    · exact h _
    · exact ⟨Equiv.refl _, fun _ => rfl⟩
  choose σ hσ using g
  let e : Equiv.Perm (c.Addr × c.Slot) :=
    ⟨fun i => (σ i.2 i.1, i.2), fun i => ((σ i.2).symm i.1, i.2),
     by intro i; simp, by intro i; simp⟩
  refine ⟨e.subtypeEquiv ?_, ?_⟩
  · intro i
    change (c.castSlot L i.2 i.1).2.1 = true ↔ _
    rw [hσ]
    rfl
  intro i
  let a := i.val.1
  let s := i.val.2
  change (((c.castSlot L s a).2.2.1, s), (c.castSlot L s a).2.2.2) = _
  rw [hσ]
  rfl


structure Coherent (f : c.Addr → c.Letter) : Prop where
  message (a) (ha : (f a).2.1 = true) :
    (f a).2.2.2 = (f (f a).2.2.1).1.2
  inj (a b) (ha : (f a).2.1 = true) (hb : (f b).2.1 = true) :
    (f a).2.2.1 = (f b).2.2.1 → a = b

lemma coherent (h : Post.Matches (c.post L)) (l) : c.Coherent (L l) := by
  have g (s : c.Slot) : c.Coherent (c.castSlot L s) := by
    obtain ⟨e, he⟩ := h
    let f := c.castSlot L s
    have dst (a) (ha : (f a).2.1 = true) :
        (e ⟨(a,s),ha⟩).val = ((f a).2.2.1,s) :=
      (congrArg Prod.fst (he ⟨(a,s),ha⟩)).symm
    constructor
    · intro a ha
      have H := congrArg Prod.snd (he ⟨(a,s),ha⟩)
      rw [dst] at H
      exact H
    · intro a b ha hb eq
      have eq' : (f a).2.2.1 = (f b).2.2.1 := eq
      have h₁ : e ⟨(a,s),ha⟩ = e ⟨(b,s),hb⟩ :=
        Subtype.ext (by rw [dst, dst, eq'])
      exact congrArg (fun x => x.val.1) (e.injective h₁)
  simpa [castSlot] using g (c.slot.symm (.inl l))

end OAI.Geometry.Langlands.EF.Tile.Setup
