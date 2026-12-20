module
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.DigitAPI
public import OAI.NumberTheory.BSD.RADCOM.C02.Witt.Rows
public import OAI.NumberTheory.BSD.RADCOM.C02.Witt.Jet


/-! # Branch and row profile demands -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Dusk


open Filter OAI.NumberTheory.RankCircuits Spectrum Momentum MeasureTheory NumberField Witt
open scoped RealInnerProductSpace

abbrev Folio (p : Nat.Primes) (D : Type) [AddCommGroup D] (E : Type) :=
  List (Row p D × (E → ℝ))

variable {S : Scene} {p : Nat.Primes} {α : Type} {D : Type} [AddCommGroup D]

namespace Folio
variable {E : Type}

/-- Rows at one point. -/
def eval (l : Folio p D E) (u : E) : Rows p D :=
  l.map fun r => (r.1,r.2 u)

/-- Uniform profile. -/
def uniform (l : List (Row p D)) (h : E → ℝ) : Folio p D E :=
  l.map fun r => (r,h)

/-- Full rows. -/
def full (p : Nat.Primes) (D : Type) [AddCommGroup D] (h : E → ℝ) : Folio p D E :=
  uniform (Rows.coords p D) h

/-- All profiles licit. -/
def OK [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E]
    (l : Folio p D E) : Prop :=
  ∀ r ∈ l, Licit r.2

end Folio


variable (F : Frame S)

/-- Row-list demand; includes stamp of f. -/
def ask (x : F.M) (f : α → D) (l : Folio p D F.M) : Ledger S p α :=
  stamp S p (F.site x) f + (l.map fun r => digit F x (r.1.val ∘ f) r.1.k r.2).sum


section
variable (x : F.M) (f : α → D)

@[simp] lemma ask_nil : ask F x f ([] : Folio p D F.M) = stamp S p (F.site x) f := by
  simp [ask]


@[simp] lemma ask_cons (r) (l : Folio p D F.M) :
    ask F x f (r :: l) = digit F x (r.1.val ∘ f) r.1.k r.2 + ask F x f l := by
  simp [ask, add_left_comm]

variable [Finite α] [Nonempty α]

instance (l : Folio p D F.M) : Token (ask F x f l) := by
  induction l with
  | nil => rw [ask_nil]; infer_instance
  | cons r l ih => rw [ask_cons]; infer_instance

lemma ask_le_iff (l : Folio p D F.M) (z : Ledger S p α) [Token z] :
    ask F x f l ≤ z ↔ stamp S p (F.site x) f ≤ z ∧
      ∀ r ∈ l, digit F x (r.1.val ∘ f) r.1.k r.2 ≤ z := by
  induction l with
  | nil => simp
  | cons r l ih =>
    rw [ask_cons, List.forall_mem_cons, and_left_comm, ← ih]
    exact ⟨fun h => ⟨(le_add_of_nonneg_right (token_nn _)).trans h,
      (le_add_of_nonneg_left (token_nn _)).trans h⟩,
      fun h => add_le_token h.1 h.2⟩

lemma stamp_le_ask (l : Folio p D F.M) :
    stamp S p (F.site x) f ≤ ask F x f l :=
  ((ask_le_iff ..).mp le_rfl).1

lemma digit_le_ask {l : Folio p D F.M} {r} (hr : r ∈ l) :
    digit F x (r.1.val ∘ f) r.1.k r.2 ≤ ask F x f l :=
  ((ask_le_iff ..).mp le_rfl).2 _ hr


lemma ask_mono {l k : Folio p D F.M} (h : l ⊆ k) :
    ask F x f l ≤ ask F x f k :=
  (ask_le_iff ..).mpr ⟨stamp_le_ask ..,fun _ hr => digit_le_ask _ _ _ (h hr)⟩

@[simp] lemma ask_append (l k : Folio p D F.M) :
    ask F x f (l ++ k) = ask F x f l + ask F x f k := by
  simp only [ask, List.map_append, List.sum_append]
  rw [add_add_add_comm (stamp ..) _ (stamp ..), token_sq]

end

section
variable {K : Type} [Field K]

/-- Branch demand through order q with depth profile h (taking positive part).
Includes stamp f at x.

Defined as the supremum of uniform row demands which realize the jet kernel on
some smaller profile. Intended for nonempty finite α, Galois number field, and
licit h.
-/
def branch (σ : K →+* Cp p) (x : F.M) (f : α → 𝓞 K) (q : ℕ)
    (h : F.M → ℝ) : Ledger S p α :=
  chooseToken (IsLUB {l | ∃ rs g, Licit g ∧
    (∀ᵐ u ∂Λ F.M, g u ≤ (h u)⁺ ∧ (Rows.uniform rs (g u)).ker = jet σ 0 q (g u)) ∧
    l = ask F x f (Folio.uniform rs g)})

instance (σ : K →+* Cp p) (x : F.M) (f : α → 𝓞 K) (q : ℕ)
    (h : F.M → ℝ) : Token (branch F σ x f q h) := by
  unfold branch; infer_instance


structure BranchLaws (σ : K →+* Cp p)
    (α : Type) [Finite α] [Nonempty α] : Prop
    extends DemandLaws α (fun x f q h => branch F σ x f q h) where

  conversion (x : F.M) (f : α → 𝓞 K) (q) {h} (i : Licit h) (rs)
      (hc : ∀ᵐ u ∂Λ F.M, (Rows.uniform rs (h u)).ker = jet σ 0 q (h u)) :
    branch F σ x f q h = ask F x f (Folio.uniform rs h)

end

class BranchAPI : Prop where
  branchLaw {S : Scene} (F : Frame S) {p : Nat.Primes}
      {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
      (σ : K →+* Cp p) {α} [Finite α] [Nonempty α] :
    BranchLaws F σ α

export BranchAPI (branchLaw)
