module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Book

/-!
# Volume of literal books
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

open Filter

class BookAPI : Prop where
  legal_book {μ : Type} [Finite μ] {u : Ultrafilter ℕ} (hu : (u : Filter ℕ) ≤ atTop)
    {F p} {l h : μ → ℝ} : Legal (book u F p l h)
  book_neg {μ : Type} [Finite μ] {u : Ultrafilter ℕ} (hu : (u : Filter ℕ) ≤ atTop)
    {F p} {l h : μ → ℝ} (hp : Pin.width p < 0) :
    book u F p l h = ⊥
  rate_book {μ : Type} [Finite μ] {u : Ultrafilter ℕ} (hu : (u : Filter ℕ) ≤ atTop)
    {F : GField} {p : Pin} {l h : μ → ℝ} (hp : p.Through F) :
    rate F (book u F p l h) = breadth l h * max (Pin.width p) 0

export BookAPI (legal_book book_neg rate_book)

variable {μ : Type} [Finite μ] {u : Ultrafilter ℕ} (hu : (u : Filter ℕ) ≤ atTop)
variable {F : GField} {p : Pin} {a : μ → ℝ}
variable [BookAPI]
include hu

lemma legal_deck : Legal (deck u F p a) := legal_book hu
lemma deck_neg (hp : Pin.width p < 0) : deck u F p a = ⊥ := book_neg hu hp
lemma rate_deck (hp : p.Through F) :
    rate F (deck u F p a) = breadth 0 a * max (Pin.width p) 0 := rate_book hu hp

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
