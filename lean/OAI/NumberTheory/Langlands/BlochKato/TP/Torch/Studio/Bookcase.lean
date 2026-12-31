module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Store
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Move
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Step

/-!
# Volume theorem for a book
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Studio

open Filter

variable [Balance] {μ : Type} [Finite μ] {u : Ultrafilter ℕ}
  (hu : (u : Filter ℕ) ≤ atTop)
variable {l h : μ → ℝ}
include hu

lemma volume_sky (F : GField) (w : ℝ) : Legal (book u F (sky w) l h) ∧
    rate F (book u F (sky w) l h) = breadth l h * max w 0 := by
  obtain ⟨M⟩ := exists_mirror (show lowland ≤ F from bot_le)
  obtain ⟨hl,hr⟩ := store_mass (l := l) (h := h) (w := w) hu
  rw [← hr]
  exact (echo_book hu M (sky_through _ _) l h).mass hu hl

variable [InkAPI] {F : GField} {p : Pin}

lemma volume_through (hp : p.Through F) : Legal (book u F p l h) ∧
    rate F (book u F p l h) = breadth l h * max (Pin.width p) 0 := by
  obtain ⟨hl,hr⟩ := volume_sky (l := l) (h := h) hu F (Pin.width p)
  obtain ⟨α,hα⟩ := exists_stamp (hp.sub (sky_through (Pin.width p) F))
    (by rw [map_sub, sky_width, sub_self])
  have hm := hα.move hu
  have he := hm.times_book (sky (Pin.width p)) l h
  rw [sub_add_cancel] at he
  rw [← he]
  exact ⟨hl.times hu _, (rate_times hu F hm.ne hl).trans hr⟩

lemma book_legal : Legal (book u F p l h) := by
  obtain ⟨E,hF,hE⟩ := ((eventually_ge_atTop F).and p.eventually_galois).exists
  exact ⟨tame_book, (volume_through hu hE).1.fits.mono (book_up hF)⟩

omit hu in
theorem bookAPI : BookAPI where
  legal_book hu := book_legal hu
  book_neg hu := dark hu
  rate_book hu := fun hp => (volume_through hu hp).2

end Studio
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
