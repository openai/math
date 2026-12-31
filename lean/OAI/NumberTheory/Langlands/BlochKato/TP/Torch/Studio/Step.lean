module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Echo
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Flake
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.LitLaw

/-!
# Echo for the literal language and field invariance
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Studio

open Filter MPoly

variable {μ : Type} [Finite μ] {u : Ultrafilter ℕ} (hu : (u : Filter ℕ) ≤ atTop)
variable {F E : GField} {p q : Pin} {d : Dial μ}

include hu

lemma echo_book (M : Mirror F E) (hp : p.Through F) (l h : μ → ℝ) :
    Echo M (book u F p l h) (book u E p l h) where
  left := book_over
  right := book_over
  up i _ hz := by
    have hs := (light_const hu (M.ok i)).sendBook p l h
    rw [zero_add] at hs
    exact hs (book_up M.incl hz)
  down i _ hz := by
    have hs := (light_const hu (M.ok' i)).sendBook p l h
    rw [zero_add] at hs
    exact M.tr_book hp l h (hs hz)

lemma echo_lit (M : Mirror F E) (hp : p.Through F) (hd : d.Over F) (a : μ → ℝ) (t : ℝ) :
    Echo M (d.lit u F p a t) (d.lit u E p a t) where
  left := Dial.lit_le.trans deck_over
  right := Dial.lit_le.trans deck_over
  up i _ hz := by
    have hs := (light_const hu (M.ok i)).sendLit p a d t
    rw [zero_add] at hs
    exact hs (Dial.lit_up M.incl hz)
  down i _ hz := by
    have hs := (light_const hu (M.ok' i)).sendLit p a d t
    rw [zero_add] at hs
    exact M.tr_lit hp a hd t (hs hz)

variable [BookAPI]

lemma lift_rate (he : F ≤ E) (hp : p.Through F) (hd : d.Over F) (a : μ → ℝ) (t : ℝ) :
    rate E (d.lit u E p a t) = rate F (d.lit u F p a t) := by
  obtain ⟨M⟩ := exists_mirror he
  exact ((echo_lit hu M hp hd a t).mass hu (Dial.legal_lit hu)).2

lemma lift_test (he : F ≤ E) (hp : p.Through F) (hd : d.Over F) (hq : q.Through F)
    {τ : Raw μ u} (ht : τ ∈ over u F) (a l h : μ → ℝ) (t : ℝ) :
    rate E (d.lit u E p a t ⊓ times τ (book u E q l h)) =
      rate F (d.lit u F p a t ⊓ times τ (book u F q l h)) := by
  obtain ⟨M⟩ := exists_mirror he
  have hm := (echo_lit hu M hp hd a t).inf ((echo_book hu M hq l h).shift ht)
  exact (hm.mass hu ((Dial.legal_lit hu).inf ((legal_book hu).times hu τ))).2

end Studio
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
