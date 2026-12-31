module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Stack.StackRec
public import OAI.NumberTheory.Langlands.BlochKato.Cal.Echo

/-!
# Stack tensor assembly

A stack-wide pressure state is the product of local states. The
specification using canvas products is useful for paying gate costs
locally.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal
open EN

namespace Stack

variable {κ : Type} {E : κ → Type} [∀ k, Nonempty (E k)] {I J : Type}

/-- Slots in sum stack. -/
def slotsSum (S : Stack E I) (T : Stack E J) :
    S.Slot ⊕ T.Slot ≃ (S.sum T).Slot :=
  Equiv.ofBijective
    (Sum.elim (fun a => ⟨a.toBlock.push .inl,mem_sum_inl a.mem⟩)
      (fun a => ⟨a.toBlock.push .inr,mem_sum_inr a.mem⟩)) (by
        constructor
        · let pt (b : (S.sum T).Slot) := b.emb Classical.ofNonempty
          rintro (a|a) (b|b) h <;> have e := congrArg pt h
          · exact congrArg _ (slot_uniq (Sum.inl.inj e))
          · contradiction
          · contradiction
          · exact congrArg _ (slot_uniq (Sum.inr.inj e))
        · rintro ⟨c,hc⟩
          rcases hc with ⟨a,h,rfl⟩|⟨a,h,rfl⟩
          · exact ⟨.inl ⟨a,h⟩,rfl⟩
          · exact ⟨.inr ⟨a,h⟩,rfl⟩)

def slotsReindex (S : Stack E I) (e : I ≃ J) :
    S.Slot ≃ (S.reindex e).Slot :=
  Equiv.ofBijective
    (fun a => ⟨a.toBlock.push e.toEmbedding, ⟨_,a.mem,rfl⟩⟩) (by
      constructor
      · rintro ⟨a,_⟩ ⟨b,_⟩ h
        obtain rfl := (Block.push_inj e.toEmbedding a b).mp (congrArg Slot.toBlock h)
        rfl
      · rintro ⟨_,⟨a,h,rfl⟩⟩
        exact ⟨⟨a,h⟩,rfl⟩)

def slotsOne (E : κ → Type) (k : κ) :
    Unit ≃ (single E k).Slot where
  toFun _ := ⟨⟨k,.refl _⟩,rfl⟩
  invFun _ := ()
  left_inv _ := rfl
  right_inv := by rintro ⟨_,rfl⟩; rfl

instance [Finite I] (S : Stack E I) : Fintype S.Slot := Fintype.ofFinite _

end Stack

variable {κ : Type} {E : κ → Type} [∀ k, Nonempty (E k)] [∀ k, Finite (E k)]
  {I J W : Type} [Finite I] [Finite J] [Finite W] [AddCommGroup W]
  {G : Geo finiteKit} {Ω : Type*}

/-- Local coordinate. -/
abbrev tap (s : J ↪ I) (z : Pairline W I) : Pairline W J :=
  (z.1 ∘ s,z.2 ∘ s)

abbrev unrub (e : I ≃ J) : Ribbon W I ≃ Ribbon W J :=
  Equiv.arrowCongr e (.refl _)
abbrev unpair (e : I ≃ J) : Pairline W I ≃ Pairline W J :=
  (unrub e).prodCongr (unrub e)

variable (p : ∀ k, Node G (Pairline W (E k)))

/-- Tensor assembles a state. -/
def Choir (S : Stack E I) (x : Node G (Pairline W I)) : Prop :=
  note x id = ∏ a : S.Slot, note (p a.kind) (tap a.emb)

/-- Tensor assembly. -/
def chorus (S : Stack E I) : Node G (Pairline W I) :=
  Classical.epsilon (Choir p S)

variable {p} {S : Stack E I} {T : Stack E J}
  {x : Node G (Pairline W I)} {y : Node G (Pairline W J)}

lemma Choir.note_eq (h : Choir p S x) (f : Ω → Pairline W I) :
    note x f = ∏ a : S.Slot, note (p a.kind) (fun i => tap a.emb (f i)) := by
  have hh := congrArg (Canvas.pre f) h
  rw [map_prod] at hh
  exact hh

lemma Choir.sum (hx : Choir p S x) (hy : Choir p T y) :
    Choir p (S.sum T) (sendBy catPair (tandem x y)) := by
  unfold Choir
  rw [note_sendBy,← Equiv.prod_comp (S.slotsSum T), Fintype.prod_sum_type]
  exact congrArg₂ (· * ·)
    (hx.note_eq (tap .inl))
    (hy.note_eq (tap .inr))

lemma Choir.reindex (hx : Choir p S x) (e : I ≃ J) :
    Choir p (S.reindex e) (sendBy (unpair e) x) := by
  unfold Choir
  rw [note_sendBy,← Equiv.prod_comp (S.slotsReindex e)]
  exact hx.note_eq (tap e.toEmbedding)

variable (p)

lemma choir_one (k : κ) : Choir p (.single E k) (p k) := by
  unfold Choir
  rw [← Equiv.prod_comp (Stack.slotsOne E k), Fintype.prod_unique]
  rfl

lemma choir_nil [IsEmpty I] (S : Stack E I) : Choir p S 0 := by
  let : IsEmpty S.Slot := ⟨fun a => isEmptyElim (a.emb Classical.ofNonempty)⟩
  let e : Unit ≃ Pairline W I :=
    ⟨fun _ => 0,fun _ => (),fun _ => rfl,fun _ => Subsingleton.elim ..⟩
  rw [← show sendBy e (0 : Node G Unit) = 0 from push_zero G (regate e)]
  rw [Choir,note_sendBy,Fintype.prod_empty]
  rfl

lemma choir_chorus (S : Stack E I) : Choir p S (chorus p S) := by
  apply Classical.epsilon_spec
  refine Stack.build (fun _ _ t => ∃ x, Choir p t x) ?_
    (fun k => ⟨_,choir_one p k⟩) ?_ ?_ I S
  · intro I _ hi S
    exact ⟨_,choir_nil p S⟩
  · rintro _ _ _ _ _ _ ⟨_,h⟩ ⟨_,h'⟩
    exact ⟨_, h.sum h'⟩
  · rintro _ _ _ _ _ e ⟨_,h⟩
    exact ⟨_, h.reindex e⟩

lemma chorus_eq {p : ∀ k, Node G (Pairline W (E k))} (h : Choir p S x) :
    chorus p S = x :=
  tile_injective Function.surjective_id ((choir_chorus p S).trans h.symm)

lemma chorus_sum (S : Stack E I) (T : Stack E J) :
    chorus p (S.sum T) = sendBy catPair (tandem (chorus p S) (chorus p T)) :=
  chorus_eq ((choir_chorus p S).sum (choir_chorus p T))

lemma chorus_reindex (S : Stack E I) (e : I ≃ J) :
    chorus p (S.reindex e) = sendBy (unpair e) (chorus p S) :=
  chorus_eq ((choir_chorus p S).reindex e)

lemma chorus_single (k : κ) :
    chorus p (.single E k) = p k :=
  chorus_eq (choir_one p k)

/-- Global sign. -/
lemma chorus_neg (S : Stack E I)
    (h : ∀ k, sendBy (Equiv.neg _) (p k) = p k) :
    sendBy (Equiv.neg _) (chorus p S) = chorus p S := by
  suffices e : note (sendBy (Equiv.neg _) (chorus p S)) id = note (chorus p S) id from
    tile_injective Function.surjective_id e
  rw [note_sendBy,(choir_chorus p S).note_eq,(choir_chorus p S).note_eq]
  refine Finset.prod_congr rfl fun a _ => ?_
  exact (note_sendBy (Equiv.neg _) (p _) (tap a.emb)).symm.trans (by rw [h]; rfl)

end OAI.NumberTheory.Langlands.BlochKato.Cal
