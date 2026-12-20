module
public import OAI.NumberTheory.HeckeWeil.T.Core.Words

/-!
# Local type partition

Same-marginals partition into boxes, preserving scores, with subexponentially
many classes.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open scoped Classical

variable {S X : Type} {n : ℕ}

/-- Same counts marginally at each site. -/
def Same (V : View S X) (x y : Fin n → X) : Prop :=
  ∀ a, ∃ e : Equiv.Perm (Fin n), ∀ i, V.rel a (x i) (y (e i))

namespace Same

variable {V : View S X} {x y z : Fin n → X}

lemma refl (x : Fin n → X) : Same V x x :=
  fun _ => ⟨Equiv.refl _, fun _ => V.refl ..⟩

lemma symm (h : Same V x y) : Same V y x := by
  intro a
  obtain ⟨e, g⟩ := h a
  exact ⟨e.symm, fun i => V.symm (by simpa using g (e.symm i))⟩

lemma trans (h : Same V x y) (k : Same V y z) : Same V x z := by
  intro a
  obtain ⟨e, g⟩ := h a
  obtain ⟨f, j⟩ := k a
  exact ⟨e.trans f, fun i => V.trans (g _) (j _)⟩

lemma of_type (h : wordType x = wordType y) : Same V x y := by
  obtain ⟨e, k⟩ := perm_of_wordType_eq h
  intro a
  exact ⟨e, fun i => by rw [k i]⟩

lemma score (h : Same V x y) {s} (hs : V.Score s) :
    ∑ i, s (x i) = ∑ i, s (y i) := by
  induction hs with
  | const => rfl
  | site a g =>
    obtain ⟨e, k⟩ := h a
    exact Fintype.sum_equiv e _ _ fun i => g (k i)
  | add _ _ hx hy => simp only [Finset.sum_add_distrib, hx, hy]

lemma pure [Finite X] {L : Layout S X} {K : Type} [CommMonoid K]
    (h : Same L.view x y) {f : X → K} (hf : L.Pure f) :
    ∏ i, f (x i) = ∏ i, f (y i) := by
  obtain ⟨s, c, g, hg, hf⟩ := hf
  simp_rw [hf, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_comm, Finset.prod_comm (s := Finset.univ)]
  refine Finset.prod_congr rfl fun a _ => ?_
  obtain ⟨e, k⟩ := h a
  exact Fintype.prod_equiv e _ _ fun i => hg a _ _ (k i)

end Same

/-- Marginal equivalence. -/
def margSetoid (V : View S X) (n : ℕ) : Setoid (Fin n → X) :=
  ⟨Same V, Same.refl, Same.symm, Same.trans⟩

/-- Class of words up to sitewise counts. -/
def Marginal (V : View S X) (n : ℕ) := Quotient (margSetoid V n)

/-- Marginal type of a word. -/
def marginal (V : View S X) (x : Fin n → X) : Marginal V n :=
  Quotient.mk _ x

namespace Marginal

variable {V : View S X}

/-- Some word of that type. -/
def rep (m : Marginal V n) : Fin n → X := Quotient.out m

lemma eq_iff {x y : Fin n → X} : marginal V x = marginal V y ↔ Same V x y :=
  Quotient.eq

@[simp] lemma rep_margin (m : Marginal V n) : marginal V m.rep = m :=
  Quotient.out_eq _

/-- At most as many types as full count lists. -/
def embed (V : View S X) (n : ℕ) : Marginal V n ↪ Counts X n where
  toFun m := wordType m.rep
  inj' := by
    intro x y e
    simpa using eq_iff.mpr (Same.of_type (V := V) e)

instance [Finite X] : Finite (Marginal V n) :=
  Finite.of_injective _ (embed V n).injective

instance [Finite X] : Fintype (Marginal V n) :=
  Fintype.ofFinite _

lemma log_le [Finite X] (V : View S X) (n : ℕ) :
    Real.log (Fintype.card (Marginal V n)) ≤ Real.log (Nat.card (Counts X n)) := by
  rcases isEmpty_or_nonempty (Marginal V n) with h | h
  · simpa using log_natCard_nonneg (Counts X n)
  · refine Real.log_le_log (by positivity) ?_
    rw [← Nat.card_eq_fintype_card]
    exact_mod_cast Nat.card_le_card_of_injective _ (embed V n).injective

/-- Words with that marginal type. -/
def cell (m : Marginal V n) := {x | marginal V x = m}

lemma same {m : Marginal V n} {x} (hx : x ∈ m.cell) : Same V x m.rep :=
  eq_iff.mp (hx.trans m.rep_margin.symm)

lemma box (m : Marginal V n) : Box (V.pow n) m.cell := by
  intro x h
  suffices Same V x m.rep from (eq_iff.mpr this).trans m.rep_margin
  intro a
  obtain ⟨y, hy, e⟩ := h a
  obtain ⟨d, g⟩ := same hy a
  exact ⟨d, fun i => V.trans (e i) (g i)⟩

end Marginal

end OAI.NumberTheory.HeckeWeil.T
