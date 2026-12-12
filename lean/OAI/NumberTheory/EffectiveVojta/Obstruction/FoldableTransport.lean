module

public import OAI.NumberTheory.EffectiveVojta.Obstruction.TransportFamilies
import OAI.NumberTheory.ABC.Transport.Match
import OAI.NumberTheory.ABC.Transport.EvenFibers

/-!
# Simultaneous transport between encoded lists

Each label has a mask encoding with an extra index for padding. A list
indexed by `ι` gives an encoded list indexed by `ι × B`, where `B` indexes
the padding. We require congruent transports in both directions even
after arbitrary left translation of the input lists before encoding.
The construction is compatible with independent transports on blocks.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
open OAI.NumberTheory.ABC.Transport OAI.NumberTheory.ABC.Decoder

variable {P : ProbeParameters} {B ι κ : Type} [Fintype ι] [Fintype κ] [Fintype B]
  {C : Setup P} {f : Label P → Mask P → B → Mask P}
  {x y z : ι → Mask P} {l l' : ℝ}

/-- Encode a list by sending each of its entries to a block in each scenario. -/
def encode (f : Label P → Mask P → B → Mask P) (u : Mask P) (x : ι → Mask P) :
    Label P → ι × B → Mask P :=
  fun i jb => f i (u * x jb.1) jb.2

/-- Transports both ways in all scenarios and after
arbitrary left multiplication before encoding. -/
structure FoldableTransport (C : Setup P)
    (f : Label P → Mask P → B → Mask P) (x y : ι → Mask P) (l : ℝ) : Prop where
  forward (u : Mask P) : CongruentTransport C (encode f u x) (encode f u y) l
  backward (u : Mask P) : CongruentTransport C (encode f u y) (encode f u x) l

namespace FoldableTransport

theorem mono (t : FoldableTransport C f x y l) (hl : l ≤ l') :
    FoldableTransport C f x y l' :=
  ⟨fun u => (t.forward u).mono hl, fun u => (t.backward u).mono hl⟩

theorem symm (t : FoldableTransport C f x y l) : FoldableTransport C f y x l :=
  ⟨t.backward, t.forward⟩

theorem trans (s : FoldableTransport C f x y l) (t : FoldableTransport C f y z l') :
    FoldableTransport C f x z (l + l') := by
  refine ⟨fun u => (s.forward u).trans (t.forward u), fun u => ?_⟩
  rw [add_comm l]
  exact (t.backward u).trans (s.backward u)

theorem reindex (t : FoldableTransport C f x y l) (e d : κ ≃ ι) :
    FoldableTransport C f (x ∘ e) (y ∘ d) l :=
  ⟨fun u => (t.forward u).reindex (e.prodCongr (.refl B)) (d.prodCongr (.refl B)),
    fun u => (t.backward u).reindex (d.prodCongr (.refl B)) (e.prodCongr (.refl B))⟩

private lemma batch_encoded {x y : ι × κ → Mask P} {u : Mask P}
    (t : ∀ j : ι, CongruentTransport C
      (encode f u fun k => x (j, k)) (encode f u fun k => y (j, k)) l) :
    CongruentTransport C (encode f u x) (encode f u y) l := by
  let e := Equiv.prodAssoc ι κ B
  have v : CongruentTransport C
      (fun i => encode f u x i ∘ e.symm) (fun i => encode f u y i ∘ e.symm) l :=
    CongruentTransport.batch t
  exact v.reindex e e

theorem batch {x y : ι × κ → Mask P}
    (t : ∀ j : ι, FoldableTransport C f (fun k => x (j, k)) (fun k => y (j, k)) l) :
    FoldableTransport C f x y l :=
  ⟨fun u => batch_encoded fun j => (t j).forward u,
   fun u => batch_encoded fun j => (t j).backward u⟩

/-- Matching is automatically respected by all encodings. -/
theorem of_match (hm : Match x y l) : FoldableTransport C f x y l :=
  ⟨fun u => CongruentTransport.batch_right fun b => CongruentTransport.of_match C hm
     (fun i g => f i (u * g) b),
   fun u => CongruentTransport.batch_right fun b => CongruentTransport.of_match C hm.symm
     (fun i g => f i (u * g) b)⟩

theorem leftTranslate (t : FoldableTransport C f x y l) (a : Mask P) :
    FoldableTransport C f (fun j => a * x j) (fun j => a * y j) l := by
  refine ⟨fun u => ?_, fun u => ?_⟩
  · unfold encode
    simp only [← mul_assoc]
    exact t.forward (u * a)
  · unfold encode
    simp only [← mul_assoc]
    exact t.backward (u * a)

theorem refl : FoldableTransport C f x x 0 :=
  of_match ⟨.refl _, by simp⟩

theorem batch_right {x y : ι × κ → Mask P}
    (t : ∀ k : κ, FoldableTransport C f (fun j => x (j, k)) (fun j => y (j, k)) l) :
    FoldableTransport C f x y l := by
  have u : FoldableTransport C f (x ∘ Prod.swap) (y ∘ Prod.swap) l := batch t
  exact u.reindex (.prodComm ι κ) (.prodComm ι κ)

/-- Repeat lists evenly. -/
theorem replicate (t : FoldableTransport C f x y l)
    {p : κ → ι} (hp : EvenFibers p) :
    FoldableTransport C f (x ∘ p) (y ∘ p) l := by
  obtain ⟨e, he⟩ := hp.exists_prod
  have u : FoldableTransport C f
      (x ∘ (Prod.fst : ι × Fin (Fintype.card κ / Fintype.card ι) → ι)) (y ∘ Prod.fst) l :=
    batch_right fun _ => t
  simpa only [Function.comp_def, he] using u.reindex e e

/-- Align two realizations of the same list. -/
theorem align {p q : κ → ι} (hp : EvenFibers p) (hq : EvenFibers q) :
    FoldableTransport C f (x ∘ p) (x ∘ q) 0 := by
  obtain ⟨e, he⟩ := hp.exists_perm hq
  exact of_match ⟨e, by simp [he]⟩

end FoldableTransport
end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
