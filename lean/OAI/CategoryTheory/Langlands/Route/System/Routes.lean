module

public import OAI.CategoryTheory.Langlands.SeqA.Live
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Dictionary supplement for arbitrary-size ind-objects
-/

@[expose] public noncomputable section

namespace OAI.CategoryTheory.Langlands.Route

open NumberTheory.Langlands

open scoped Ac

universe u

open scoped ENNReal

variable {C : Ac} {I J : Type*} [Preorder I] [Preorder J]

/-- A directed system; use nonempty directed preorders for the additive and tensor rules. -/
structure System (C : Ac) (I : Type*) [Preorder I] where
  atI : I → C
  step {i j} : i ≤ j → Mor (atI i) (atI j)
  refl i : step (le_refl i) = aid _
  seq {i j k} (h : i ≤ j) (h' : j ≤ k) :
    step (h.trans h') = step h ≫ₐ step h'

namespace System

/-- Certificate implied when the map from stage `i` of `X` into its colimit
factors through `colim Y`. In use one only needs that a factorization implies
this certificate, immediate by Ind-Hom formulas: write into `colim Y` at stage
`j`, and for any `k ≥ j` compose from stage k into `colim X`, enlarging the
target `l` to witness the equality. -/
def Routed (X : System C I) (i : I) (Y : System C J) : Prop :=
  ∃ (j : J) (f : Mor (X.atI i) (Y.atI j)), ∀ k (h : j ≤ k),
    ∃ (l : I) (h' : i ≤ l) (g : Mor (Y.atI k) (X.atI l)),
      f ≫ₐ Y.step h ≫ₐ g = X.step h'


variable [Abel C] [Measured C]

def rank (X : System C I) {i j : I} (h : i ≤ j) : ℝ≥0∞ :=
  ENNReal.ofReal ((len C).rk (X.step h))

def live (X : System C I) (i : I) : ℝ≥0∞ := ⨅ j, ⨅ h : i ≤ j, X.rank h

def length (X : System C I) : ℝ≥0∞ := ⨆ i, X.live i

variable (X : System C I) {i j k : I}

theorem live_le (h : i ≤ j) : X.live i ≤ X.rank h := iInf₂_le j h

theorem rank_trans_le (h : i ≤ j) (h' : j ≤ k) :
    X.rank (h.trans h') ≤ X.rank h := by
  apply ENNReal.ofReal_le_ofReal
  rw [X.seq h h']
  exact (len C).rk_seq_le_left _ _

theorem live_mono : Monotone X.live := by
  intro i j h
  refine le_iInf₂ fun k h' => (X.live_le (h.trans h')).trans ?_
  apply ENNReal.ofReal_le_ofReal
  rw [X.seq h h']
  exact (len C).rk_seq_le_right _ _

variable {X} {Y : System C J}

theorem Routed.live_le (r : X.Routed i Y) : X.live i ≤ Y.length := by
  obtain ⟨j, f, H⟩ := r
  refine le_iSup_of_le j (le_iInf₂ fun k h => ?_)
  obtain ⟨l, h', g, e⟩ := H k h
  refine (X.live_le h').trans (ENNReal.ofReal_le_ofReal ?_)
  rw [← e]
  exact ((len C).rk_seq_le_right _ _).trans ((len C).rk_seq_le_left _ _)


/-- Thus length ≤ of any Ind through which all stage maps factor; in particular
length invariant under Ind-isomorphism. -/
theorem length_le (h : ∀ i, X.Routed i Y) : X.length ≤ Y.length :=
  iSup_le fun i => (h i).live_le

universe v

/-- In particular filtered colimit of length-zero Inds has length zero,
as each stage of the colimit presentation factors through a term. -/
theorem length_zero (h : ∀ i, ∃ (K : Type v) (_ : Preorder K)
    (Z : System C K), X.Routed i Z ∧ Z.length = 0) :
    X.length = 0 := by
  apply le_antisymm _ zero_le
  apply iSup_le
  intro i
  obtain ⟨K, _, Z, r, z⟩ := h i
  exact r.live_le.trans_eq z

end System
end OAI.CategoryTheory.Langlands.Route
