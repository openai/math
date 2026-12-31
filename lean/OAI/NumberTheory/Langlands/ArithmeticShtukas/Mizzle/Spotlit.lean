module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle.Tint
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle.Glow
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle.Cuts

/-!
# Relating the markedness conditions
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle

open CategoryTheory LatticeModifications.Cache

variable {M C : Type*} [GeneralizedBooleanAlgebra M] [Category* C] [Preadditive C]
 {P : M → Prop} {r : M → Row M C}

namespace Spotlit

lemma cuts (h : Spotlit P r) : Cuts P (fun m => (r m).tgt) := by
  constructor
  intro _ m p δ
  obtain ⟨q, j, a, b, c, _⟩ := (h.glow m p).some.pack δ
  exact ⟨q, j, a, b, c⟩

lemma tinted (h : Spotlit P r) (epi : ∀ m, P m →
    ∀ f g : (r m).tgt ⟶ (r m).tgt,
      (∀ c, (r m).cash c ≫ f = (r m).cash c ≫ g) → f = g) :
    Tinted P r := by
  constructor
  intro m p
  obtain ⟨g⟩ := h.glow m p
  refine ⟨g.cash_add, g.cut, g.void, epi m p, ?_⟩
  intro d l s
  obtain ⟨q, j, e, k⟩ := g.split d l s
  exact ⟨q, j, e, fun c => by rw [k, g.mark]⟩

end Spotlit


lemma Tint.tap {t : M → C} {m} {s} {cash : M → (s ⟶ t m)}
    (h : Tint P t m cash) (d) :
    ∃ u : t m ⟶ t m, ∀ c, cash c ≫ u = cash (c ⊓ d) := by
  by_cases p : P (d ⊓ m)
  · obtain ⟨q, j, _, k⟩ := h.part _ inf_le_right p
    exact ⟨q ≫ j, fun c => by rw [k, ← inf_assoc, h.cut]⟩
  · exact ⟨0, fun c => by
      rw [Limits.comp_zero, ← h.cut (c ⊓ d), inf_assoc,
        h.null (d ⊓ m) inf_le_right p _ inf_le_right]⟩

lemma Tinted.spotlit (h : Tinted P r) : Spotlit P r := by
  constructor
  intro m p
  have b := h.tint m p
  choose u k using b.tap
  refine ⟨⟨u, b.epi _ _ (fun c => by rw [k, b.cut, Category.comp_id]), ?_, ?_, fun c d => k d c, ?_, ?_⟩⟩
  · constructor
    · exact b.epi _ _ (fun c => by rw [k, inf_bot_eq, b.add.bot, Limits.comp_zero])
    · exact fun _ _ d => b.epi _ _ (fun c => by
        rw [Preadditive.comp_add, k, k, k]
        exact (b.add.inf c).add d)
  · exact fun c d => b.epi _ _ (fun z => by rw [← Category.assoc, k, k, k, inf_assoc])
  · exact fun d l n => b.epi _ _ (fun c => by rw [k, b.null d l n _ inf_le_right, Limits.comp_zero])

  · intro d l v
    obtain ⟨q, j, e, z⟩ := b.part d l v
    exact ⟨q, j, e, b.epi _ _ (fun c => by rw [z, k])⟩

lemma Tinted.change (h : Tinted P r) {s : M → Row M C}
    (i : ∀ d, P d → Nonempty (r d ≅ s d)) :
    Tinted P s := by
  apply (h.spotlit.change i).tinted
  intro m p f g k
  obtain ⟨e⟩ := i m p
  rw [← cancel_epi (Row.tgtIso e).hom, ← cancel_mono (Row.tgtIso e).inv]
  apply (h.tint m p).epi
  intro c
  have w : (r m).cash c ≫ (Row.tgtIso e).hom = _ := e.hom.comm c
  rw [Category.assoc, Category.assoc, reassoc_of% w, reassoc_of% w, reassoc_of% k]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle
