module
public import OAI.NumberTheory.HeckeWeil.T.Core.Words

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (View soft)
open scoped Classical

variable {E K X : Type} [NormedAddCommGroup E] [Field K]
variable {C : Tariff K} {p : Book E K}
variable [Finite X]

variable {s : Finset E} {w : ℝ} {V : View E X} {n : ℕ}
variable {I : Type} [Fintype I] {T : I → X → K}

namespace Rules

variable (h : Rules C p)
include h

lemma groupWord_bill (hs : s.Nonempty) (hv : V.supp ⊆ s) (hd : DisjointFamily s V T)
    (a : Counts I n) :
    p.vval (V.pow n) (groupWord T a) =
      bill (p.rate s) (fun i => p.vval V (T i)) a := by
  cases isEmpty_or_nonempty (Cell a) with
  | inl => simp [groupWord, h.vval_zero, bill]
  | inr hn =>
    let f : Cell a := Classical.choice hn
    have hpow := (V.supp_pow n).trans hv
    choose e he hm using fun g => Cell.word_iso g f V T
    rw [groupWord, h.vval_disjoint (T := fun g : Cell a => word T g.val)
      ((hd.word_pow n).restrict Subtype.val_injective),
      h.tag_iso hpow (T := fun g => word T g.val) (U := fun _ => word T f.val) e he hm,
      h.tag_constant, h.ghz_eq hs, bill_eq _ _ f]
    exact congrArg (· + _) (h.vval_pi _ _)

lemma le_disjoint (hs : s.Nonempty) (hv : V.supp ⊆ s) (hd : DisjointFamily s V T) :
    soft (p.rate s) (fun i => p.vval V (T i)) ≤ p.vval V (∑ i, T i) := by
  refine le_of_counts I (p.rate s) fun n => ?_
  rw [bills, ← h.vval_pow, sum_word, h.vval_disjoint (hd.word_pow n),
    Nat.card_eq_fintype_card]
  refine OAI.NumberTheory.ExtendedRiemannHypothesis.soft_le_add_log_card (h.rate_nonneg hs) fun a => ?_
  rw [← h.groupWord_bill hs hv hd, groupWord,
    h.vval_disjoint (T := fun g : Cell a => word T g.val)
      ((hd.word_pow n).restrict Subtype.val_injective)]
  exact h.tag_embed hs (V.pow n) (word T) (Subtype.val : Cell a → _) Subtype.val_injective

lemma le_of_groupWord (hw : 0 ≤ w) {u : ℝ} (hc : Crude p s u) (hv : V.supp ⊆ s)
    (hb : ∀ n (a : Counts I n), p.vval (V.pow n) (groupWord T a) ≤
      bill w (fun i => p.vval V (T i)) a) :
    p.vval V (∑ i, T i) ≤ soft w (fun i => p.vval V (T i)) := by
  refine le_of_counts I u fun n => ?_
  rw [bills, ← h.vval_pow, sum_groupWord]
  exact hc.vbound ((V.supp_pow n).trans hv) _ fun a =>
    (hb n a).trans (OAI.NumberTheory.ExtendedRiemannHypothesis.le_soft hw _ a)

lemma split (hs : s.Nonempty) (hc : Crude p s w) :
    Split p s (p.rate s) := by
  constructor
  intro X I _ _ L hv T hd
  have e := le_antisymm
    (h.le_of_groupWord (T := T) (V := L.view) (h.rate_nonneg hs) hc hv
      (fun _ a => (h.groupWord_bill (V := L.view) hs hv hd a).le))
    (h.le_disjoint (V := L.view) hs hv hd)
  simpa only [h.vval_view] using e

lemma fold (hc : Crude p s w) : Fold p s w := by
  refine ⟨hc.nonneg, ?_⟩
  intro X I _ _ L hL T
  simp_rw [← h.vval_view]
  apply h.le_of_groupWord (V := L.view) hc.nonneg hc hL
  intro n a
  cases isEmpty_or_nonempty (Cell a) with
  | inl => simp [groupWord, h.vval_zero]
  | inr hn =>
    let f : Cell a := Classical.choice hn
    rw [bill_eq _ _ f]
    refine hc.vbound ((L.view.supp_pow n).trans hL) (fun g : Cell a => word T g.val)
      (fun g => le_of_eq ?_)
    exact (h.vval_pi _ _).trans (Cell.sum_eq g f (fun i => p.vval L.view (T i)))

lemma endogenous_fold (hs : s.Nonempty) (hc : Crude p s w) :
    Fold p s (p.rate s + s.card * C.c) :=
  h.fold ((h.split hs hc).crude h hs)

end Rules

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Padded width: block-sum width plus erasure allowance. -/
def Tariff.pad (C : Tariff K) (s : Finset E) := width s + C.c + s.card * C.c

lemma Price.split (P : Price E C) (hs : s.Nonempty) : Split P.book s (width s + C.c) :=
  P.direct_book.split hs

lemma Price.fold (P : Price E C) (hs : s.Nonempty) : Fold P.book s (C.pad s) :=
  P.rules.fold ((P.split hs).crude P.rules hs)

end OAI.NumberTheory.HeckeWeil.T
