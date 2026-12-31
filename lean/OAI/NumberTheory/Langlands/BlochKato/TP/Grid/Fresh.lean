module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Kernel
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Simultaneous fresh tests
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Grid

open Function Filter Studio
open scoped ENNReal


structure Request (P S : Type) where
  tests : Finset S
  avoid : Finset P
  ε : ℝ
  pos : 0 < ε

namespace Request

variable {P S : Type}

instance : Nonempty (Request P S) := ⟨⟨∅,∅,1,zero_lt_one⟩⟩

instance : Preorder (Request P S) where
  le r t := r.tests ⊆ t.tests ∧ r.avoid ⊆ t.avoid ∧ t.ε ≤ r.ε
  le_refl _ := ⟨le_rfl, le_rfl, le_rfl⟩
  le_trans _ _ _ h k := ⟨h.1.trans k.1, h.2.1.trans k.2.1, k.2.2.trans h.2.2⟩

instance : IsDirectedOrder (Request P S) := by
  classical
  refine ⟨fun r t ↦ ⟨⟨r.tests ∪ t.tests, r.avoid ∪ t.avoid, min r.ε t.ε,
    lt_min r.pos t.pos⟩, ?_, ?_⟩⟩
  · exact ⟨Finset.subset_union_left, Finset.subset_union_left, min_le_left ..⟩
  · exact ⟨Finset.subset_union_right, Finset.subset_union_right, min_le_right ..⟩

end Request

abbrev Air (P S : Type) := ℕ → Request P S

abbrev fresh (P S : Type) : Filter (Air P S) := atTop

section

variable {P S : Type} {I : ℕ → Type}

instance : IsDirectedOrder (Air P S) := by
  refine ⟨fun r t ↦ ?_⟩
  choose w hr ht using fun n ↦ exists_ge_ge (r n) (t n)
  exact ⟨w, hr, ht⟩

theorem fresh_precision (δ : ℕ → ℝ) (h : ∀ n, 0 < δ n) :
    ∀ᶠ r in fresh P S, ∀ n, (r n).ε ≤ δ n :=
  (eventually_ge_atTop (α := Air P S) (fun n ↦ ⟨∅,∅,_,h n⟩)).mono fun _ hr n ↦ (hr n).2.2

theorem fresh_tests (P : Type) (hI : ∀ n, Finite (I n)) (q : ∀ n, I n → S) :
    ∀ᶠ r in fresh P S, ∀ n i, q n i ∈ (r n).tests := by
  let b : Air P S := fun n ↦ ⟨(Set.finite_range (q n)).toFinset,∅,1,zero_lt_one⟩
  refine (eventually_ge_atTop b).mono fun _ hr n i ↦ (hr n).1 ?_
  exact (Set.finite_range (q n)).mem_toFinset.mpr ⟨i, rfl⟩

theorem fresh_avoid (S : Type) (hI : ∀ n, Finite (I n)) (p : ∀ n, I n → P) :
    ∀ᶠ r in fresh P S, ∀ n i, p n i ∈ (r n).avoid := by
  let b : Air P S := fun n ↦ ⟨∅,(Set.finite_range (p n)).toFinset,1,zero_lt_one⟩
  refine (eventually_ge_atTop b).mono fun _ hr n i ↦ (hr n).2.1 ?_
  exact (Set.finite_range (p n)).mem_toFinset.mpr ⟨i, rfl⟩

end

namespace Space

variable {P S : Type} [AddCommGroup P] [AddCommGroup S] [Lattice P] [PartialOrder S] [Turn S]
variable (s : Space P S)

structure Serves (t : Request P S) (m : P) (a : S → P) : Prop where
  nonneg : 0 ≤ m
  off {p} : p ∈ t.avoid → Off |p| m
  jaw {q} : q ∈ t.tests → s.Effective q → s.Jaw q t.ε m (a q)
  avoids {p q} : q ∈ t.tests → s.Effective q → p ∈ t.avoid → Off |p| (a q)
  apart {q r} : q ∈ t.tests → s.Effective q → r ∈ t.tests → s.Effective r →
    s.sep q r → Off (a q) (a r)

def bite (t : Request P S) (m : P) : S → P :=
  Classical.epsilon fun a ↦ s.Serves t m a

abbrev Ready (t : Request P S) (m : P) : Prop := s.Serves t m (s.bite t m)

structure Venue (t : Request P S) (w : ℝ) (g : Finset P) : Prop where
  apart : Apart g
  price : s.price g = max w 0
  ready {m} : m ∈ g → s.Ready t m

def grid (t : Request P S) (w : ℝ) : Finset P :=
  Classical.epsilon (s.Venue t w)

variable {s}

theorem ready_of {t : Request P S} {m : P} {a : S → P} (h : s.Serves t m a) : s.Ready t m :=
  Classical.epsilon_spec ⟨a, h⟩

theorem Ready.fresh {t : Request P S} {m : P} {d : Twist P S} {x : ℕ}
    (h : s.Ready t m) (hx : d.1 x ∈ t.avoid) : Agree x m d 0 := by
  simpa [Agree] using! h.off hx

theorem OK.venue [IsOrderedAddMonoid P] (ok : s.OK) (t : Request P S) (w : ℝ) :
    s.Venue t w (s.grid t w) := by
  classical
  apply Classical.epsilon_spec
  let p := ∑ p ∈ t.avoid, |p|
  have hp : 0 ≤ p := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have away {p' m} (h : Off m p) (h' : p' ∈ t.avoid) : Off |p'| m :=
    h.symm.mono (abs_nonneg _) (Finset.single_le_sum (f := fun p ↦ |p|)
      (fun _ _ ↦ abs_nonneg _) h')
  obtain ⟨g, hg, price, h⟩ := ok.grids (t.tests.filter s.Effective)
    (fun _ h ↦ (Finset.mem_filter.mp h).2) _ (le_max_right w 0) _ t.pos p hp
  refine ⟨g, hg, price, fun {m} hm ↦ ?_⟩
  obtain ⟨ho, a, ha, sep⟩ := h m hm
  simp only [Finset.mem_filter, and_imp] at ha sep
  exact ready_of (a := a) ⟨hg.nonneg m hm, away ho,
    fun h k ↦ (ha _ h k).1, fun h k ↦ away (ha _ h k).2,
    fun h k h' k' ↦ sep _ h k _ h' k'⟩

end Space

end OAI.NumberTheory.Langlands.BlochKato.TP.Grid
