module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Peak.Stock
public import OAI.NumberTheory.Langlands.BlochKato.TP.Peak.Market.Translation

/-! The pressure sandwich for opposite-facet splits. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Peak

open Tensor Spec.SE Tap Classical

variable {ι Ω A R I J K : Type} [Ring A]

variable [Algebra ℚ A]

namespace Market
variable (w : Market ι A Ω)
  {S T : Scene ι A R} {f g : Signal A R} {t : Entry ι A R}

abbrev ticket (D : Stock ι) := w.premium D.book

variable {Z : Zone A R} (hs : Z.OK S)

include hs

theorem upgrade (B : Bundle ι) (old : B.taps f ⊆ S) (c h) :
    w.P (insert (f, .mark c, h) S) + w.ticket (stock B) ≤
      w.P S + w.ticket ((stock B).cons (.mark c h)) := by
  unfold ticket
  rw [Stock.book_cons]
  exact w.translate hs (hs.mem (old (base_mem B f))) _ (by rwa [stock_taps]) (.mark c,h)

theorem split_lower (B : Bundle ι) (old : B.taps f ⊆ S) {i} (hi : Fresh S i) (d b) :
    w.P S + w.ticket (both B d b) ≤ w.P (S ∪ B.split f i d b) := by
  have avoid := fresh_iff.mp hi _ (old (base_mem B f))
  rw [ticket, ← w.independent hs _ hi,both,Stock.book_cons,Book.cons_taps,Set.union_insert,
    split_eq,← Set.union_assoc,blue,Stock.book_cons,Book.cons_taps,Set.union_insert]
  have u := hs.book (red B d b).book (Z.var i)
  refine (w.sign u (Z.var i) _).trans ?_
  refine (w.slide hs hi (Z.neg (Z.var i)) _ _ (Crest.high avoid)).trans ?_
  exact w.mono (Set.insert_subset_insert Set.subset_union_left)

theorem split_upper (B : Bundle ι) (old : B.taps f ⊆ S) {i} (hi : Fresh S i) (d b) :
    w.P (S ∪ B.split f i d b) + w.ticket (stock B) ≤
      w.P S + w.ticket (red B d b) + w.ticket (blue B d b) := by
  have hf : Z.good f := hs.mem (old (base_mem B f))
  have good := Z.sub hf (Z.var i)
  have u := hs.book (red B d b).book (Z.var i)
  have v := u.book (stock B).book good
  unfold ticket
  rw [← w.independent hs _ hi,split_eq,← Set.union_assoc,blue,Stock.book_cons,
    Book.cons_taps,Set.union_insert]
  refine (w.translate v good _ Set.subset_union_right _).trans (add_le_add ?_ le_rfl)
  apply w.sub_taps u _ good
  · rw [stock_taps]; exact fun _ h => .inl (old h)
  · rw [red,Stock.book_cons,Book.cons_taps]
    exact fun _ h => .inr (.inr h)

end Market
end OAI.NumberTheory.Langlands.BlochKato.TP.Peak
