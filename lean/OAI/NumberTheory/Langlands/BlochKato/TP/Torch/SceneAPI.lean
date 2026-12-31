module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Bill
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ink
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Volume

/-!
# Main interface for literal pencil statistics

`SceneAPI` supplies the non-elementary inputs: volume-of-books,
regularity estimates, Dirichlet ink, extension of the reading field,
width-zero shift invariance, and continuity of jet volumes.
See `Front` for corollaries and transfer techniques under
these assumptions. The back-end producer of P1 First displays has
a separate interface for its result.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

open Filter

/-- Non-elementary inputs for the literal scene. -/
class SceneAPI : Prop extends BookAPI, RegularAPI, InkAPI where
  rate_lit_up {μ : Type} [Finite μ] {u : Ultrafilter ℕ} (hu : (u : Filter ℕ) ≤ atTop)
    {F E : GField} (hF : F ≤ E) {p : Pin} (hp : p.Through F) {d : Dial μ} (hd : d.Over F)
    (a : μ → ℝ) (t : ℝ) :
    rate E (d.lit u E p a t) = rate F (d.lit u F p a t)
  rate_test_up {μ : Type} [Finite μ] {u : Ultrafilter ℕ} (hu : (u : Filter ℕ) ≤ atTop)
    {F E : GField} (hF : F ≤ E) {p : Pin} (hp : p.Through F) {d : Dial μ} (hd : d.Over F)
    {q : Pin} (hq : q.Through F) {τ : Raw μ u} (ht : Regular τ) (ht' : τ ∈ over u F)
    (a l h : μ → ℝ) (t : ℝ) :
    rate E (d.lit u E p a t ⊓ times τ (book u E q l h)) =
      rate F (d.lit u F p a t ⊓ times τ (book u F q l h))
  lit_shift_pin {μ : Type} [Finite μ] {u : Ultrafilter ℕ} (hu : (u : Filter ℕ) ≤ atTop)
    {F : GField} {p q : Pin} (hp : p.Through F) (hq : q.Through F)
    (hw : Pin.width p = Pin.width q) :
    ∃ τ : Raw μ u, Regular τ ∧ τ ∈ over u F ∧
      ∀ (a : μ → ℝ) (d : Dial μ) (t : ℝ),
        times τ (d.lit u F p a t) = d.lit u F q a t
  continuous_pile_site {μ : Type} [Finite μ] {u : Ultrafilter ℕ}
    (hu : (u : Filter ℕ) ≤ atTop) (w : ℝ) (a : μ → ℝ) (i : μ) (x : Option (AlgClosure ℚ)) :
    Continuous ((Dial.site i x).pile u w a)

export SceneAPI (rate_lit_up rate_test_up lit_shift_pin continuous_pile_site)

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
