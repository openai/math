module

public import OAI.NumberTheory.Langlands.Equip
public import OAI.NumberTheory.Langlands.Partition

/-!
# More results on uniform maps

Stability under products, cancellation and factoring. Surjective additive maps are uniform.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Equip

open Function

variable {α β γ : Type} {f : α → β}

theorem id : Equip (@id α) := equiv (.refl _)

theorem pi (hf : Equip f) (ι : Type) : Equip (fun x : ι → α => f ∘ x) := by
  obtain ⟨S, e, h⟩ := hf
  exact ⟨ι → S, ((Equiv.refl ι).arrowCongr e).trans (.arrowProdEquivProdArrow ..),
    fun _ => funext fun _ => h _⟩

theorem pi_pair {g : α → γ} (h : Equip (fun x => (f x, g x))) (ι : Type) :
    Equip (fun x : ι → α => (f ∘ x, g ∘ x)) :=
  (equiv (.arrowProdEquivProdArrow ..)).comp (h.pi ι)

theorem swap {g : α → γ} (h : Equip (fun x => (f x, g x))) :
    Equip (fun x => (g x, f x)) :=
  (equiv (.prodComm ..)).comp h

theorem left {g : α → γ} (h : Equip (fun x => (f x, g x))) : Equip f := prod_fst.comp h

theorem right {g : α → γ} (h : Equip (fun x => (f x, g x))) : Equip g := prod_snd.comp h

variable [Finite α]

theorem of_subsingleton [Subsingleton β] (f : α → β) : Equip f :=
  of_card_preimage (fun b b' => by rw [Subsingleton.elim b b'])

/-- Often a translation proves equal fibers. -/
theorem of_equiv (h : ∀ b b', ∃ e : Equiv.Perm α, ∀ x, f x = b ↔ f (e x) = b') :
    Equip f :=
  of_card_preimage fun b b' => by
    obtain ⟨e, he⟩ := h b b'
    exact Nat.card_congr (e.subtypeEquiv he)

/-- Uniform by quasi-periodicity under translations. No assumption of additivity. -/
theorem of_translation [AddCommGroup α] [AddCommGroup β]
    (h : ∀ b, ∃ t, ∀ x, f (x + t) = f x + b) : Equip f :=
  of_equiv fun b b' => by
    obtain ⟨t, ht⟩ := h (b' - b)
    refine ⟨Equiv.addRight t, fun x => ?_⟩
    change _ ↔ f (x + t) = _
    rw [ht, ← eq_sub_iff_add_eq, sub_sub_cancel]

theorem of_add [AddCommGroup α] [AddCommGroup β]
    (ha : ∀ x y, f (x + y) = f x + f y) (hf : Surjective f) : Equip f :=
  of_translation fun b => by
    obtain ⟨t, rfl⟩ := hf b
    exact ⟨t, fun x => ha x t⟩

/-- Uniformity descends through a uniform map. -/
theorem cancel [Nonempty α] {g : β → γ} (hf : Equip f) (h : Equip (g ∘ f)) : Equip g := by
  have : Finite β := Finite.of_surjective f hf.surjective
  obtain ⟨S, e, he⟩ := hf
  have : Nonempty S := ⟨(e (Classical.ofNonempty)).2⟩
  have : Finite S := Finite.of_surjective _ (prod_snd.comp (equiv e)).surjective
  have key (c : γ) : Nat.card {x // (g ∘ f) x = c} =
      Nat.card {y // g y = c} * Nat.card S := by
    rw [← Nat.card_prod]
    refine (Nat.card_congr (Equiv.subtypeEquiv (q := fun p => g p.1 = c) e ?_)).trans ?_
    · intro x
      simp [he]
    · exact Nat.card_congr
        { toFun := fun x => (⟨x.val.1, x.property⟩, x.val.2)
          invFun := fun y => ⟨(y.1.val, y.2), y.1.property⟩
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  refine of_card_preimage fun c c' => mul_right_cancel₀ (b := Nat.card S) Nat.card_pos.ne' ?_
  rw [← key, ← key]
  exact h.card_preimage c c'

theorem factor [Nonempty α] {g : α → γ} (hf : Equip f) (hg : Equip g)
    (h : ∀ x y, f x = f y → g x = g y) : ∃ i, Equip i ∧ g = i ∘ f := by
  obtain ⟨s, hs⟩ := hf.surjective.hasRightInverse
  have h' : g = (g ∘ s) ∘ f := funext fun x => h x _ (hs _).symm
  exact ⟨_, hf.cancel (h' ▸ hg), h'⟩

/-- Pull a reading along a uniform map. -/
def pre [Finite β] (hf : Equip f) (r : Reading β) : Reading α :=
  (r.equip.comp hf).read

omit [Finite α] in
theorem pre_same [Finite β] (hf : Equip f) (r : Reading β) (x y) :
    (hf.pre r).part.same x y ↔ r.part.same (f x) (f y) := Quotient.eq

variable [Nonempty α]

/-- The uniformity of a pair descends to coarser readings. -/
theorem weaken {g : α → γ} (h : Equip fun x => (f x, g x))
    {β' γ' : Type} {p : α → β'} {q : α → γ'} (hp : Equip p) (hq : Equip q)
    (hfp : ∀ x y, f x = f y → p x = p y) (hgq : ∀ x y, g x = g y → q x = q y) :
    Equip fun x => (p x, q x) := by
  obtain ⟨i, hi, rfl⟩ := h.left.factor hp hfp
  obtain ⟨j, hj, rfl⟩ := h.right.factor hq hgq
  exact (hi.prodMap hj).comp h

theorem pair_trivial {g : α → γ} (hf : Equip f) (hg : Equip g) (h : ∀ x y, g x = g y) :
    Equip fun x => (f x, g x) :=
  ((equiv (Equiv.prodPUnit β).symm).comp hf).weaken hf hg
    (fun _ _ hh => hh) (fun _ _ _ => h ..)

/-- A relabeling is also uniform. -/
theorem relabel {g : α → β} (hf : Equip f)
    (h : ∀ x y, g x = g y ↔ f x = f y) : Equip g := by
  have : Finite β := Finite.of_surjective f hf.surjective
  obtain ⟨s, hs⟩ := hf.surjective.hasRightInverse
  have hi : Injective (g ∘ s) := fun _ _ he => by
    obtain h' := (h ..).mp he
    rwa [hs, hs] at h'
  have heq : (g ∘ s) ∘ f = g := funext fun _ => (h ..).mpr (hs _)
  exact heq ▸ (of_bijective ⟨hi, Finite.injective_iff_surjective.mp hi⟩).comp hf

end OAI.NumberTheory.Langlands.Equip
