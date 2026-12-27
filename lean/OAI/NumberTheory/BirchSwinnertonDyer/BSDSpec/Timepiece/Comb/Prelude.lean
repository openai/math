module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Shift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Probe

/-!
# Translation setup
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb

open _root_.CategoryTheory CategoryTheory BSD.SharedCat BSD.P3.Radial Filter
open scoped Classical

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C] [Length C] {X : C}
variable {I : Type} [Fintype I]

def duet : Edge Bool := ⟨false, true, by decide⟩

def early {E : Type} (e : Edge E) : Edge (E ⊕ Bool) :=
  e.map (Function.Embedding.inl)

def late {E : Type} : Edge (E ⊕ Bool) :=
  duet.map (Function.Embedding.inr)

namespace Net

/-- Arbitrarily tiny-square matches. -/
def Coincidence (N : Net I X) (e : Edge I) (r s : ℝ) : Prop :=
  0 < r ∧ 0 < s ∧ ∀ d : ℝ, 0 < d →
    ∃ (a b : ℝ) (x y : Series I X), x ≠ 0 ∧ N.Same e r x y ∧
    (∀ᶠ t in N.supp x, t e.i ∈ Set.Ico a (a+d) ∧ t e.j ∈ Set.Ico b (b+d)) ∧
    (∀ᶠ t in N.supp y, t e.i ∈ Set.Ico (a+s) (a+s+d) ∧ t e.j ∈ Set.Ico (b-s) (b-s+d))

/-- Test for a step of size s at width r. Allow slack (here d), so a single
test is just asking for approximate transport. -/
def Click (N : Net I X) (e : Edge I) (r s : ℝ) : Prop :=
  ∀ a d : ℝ, 0 < d → 8*d ≤ r →
    (1 - N.cut (slab (ax e.i) (a+s-d) (a+s+2*d))) * N.wr e r (a+s-d) *
      N.cut (slab (ax e.i) a (a+d)) = 0

/-- Local tests for a given pair. -/
def region (N : Net I X) (e : Edge I) : Subring (LM I (End X)) :=
  (N.eval.comp (Term.onAxes e.emb)).range

variable {E : Type} [Fintype E]

/-- Independence from early to late. -/
def Passage (N : Net (E ⊕ Bool) X) : Prop :=
  ∀ e : Edge E,
  ∀ F ∈ N.region (early e), ∀ G ∈ N.region (early e),
  ∀ H ∈ N.region (early e), ∀ K ∈ N.region (early e), ∀ Q ∈ N.region late,
    (∃ x y, x ≠ 0 ∧ F.act x = G.act y ∧ H.act x = 0 ∧ K.act y = 0) →
    (∀ x y, F.act x = G.act y → H.act x = 0 → K.act y = 0 → Q.act x = 0) →
    Q = 0

/-- Motions throughout a phase, with the monomial relations on all edges. -/
def ThinAt (p : Nat.Primes) (N : Net (E ⊕ Bool) X) (q : Phase p) : Prop :=
  ∀ h : ℝ, 0 < h → phase p h = q → ∃ t : Translation N h h, ∀ e, t.Thin e

end Net

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
