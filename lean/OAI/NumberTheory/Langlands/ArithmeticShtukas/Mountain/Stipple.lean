module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Layout
public import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Zorn

/-!
# Sparse recurrent sets

A role's frequency requires one point in every block of nine.
Any such set remains frequent after thinning it to have **at most two**
points per block. Hence given two pairs of thinned frequent sets, we
can insert a fifth role disjoint from all four.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Stipple

open Galley Layout Set

def Sparse (s : Set ℕ) (n : ℕ) : Prop :=
  ∀ i, (s ∩ Icc i (i + 8)).ncard ≤ n

lemma Sparse.union {s t m n} (h : Sparse s m) (g : Sparse t n) :
    Sparse (s ∪ t) (m+n) := by
  intro i
  rw [union_inter_distrib_right]
  exact (ncard_union_le _ _).trans (Nat.add_le_add (h _) (g _))

lemma Sparse.frequent_compl {s n} (h : Sparse s n) (e : n < 9) :
    Frequent sᶜ := by
  intro i
  have eq : (Icc i (i + 8)).ncard = 9 := by
    rw [←Finset.coe_Icc, ncard_coe_finset, Nat.card_Icc]
    omega
  have no : ¬ (Icc i (i+8) ⊆ s) := by
    intro sub
    have := h i
    rw [inter_eq_right.mpr sub, eq] at this
    omega
  obtain ⟨j,a,b⟩ := not_subset.mp no
  exact ⟨j,b,a⟩

private lemma minimal {s} (h : Frequent s) :
    ∃ t ⊆ s, Minimal Frequent t := by
  apply zorn_superset_nonempty {u | Frequent u} _ _ h
  intro c hc chain ne
  refine ⟨⋂₀ c, ?_, fun _ => sInter_subset_of_mem⟩
  intro i
  let P := Icc i (i + 8)
  obtain ⟨u,hu,m⟩ := WellFounded.has_min
    (measure (fun u : Set ℕ => (u ∩ P).ncard)).wf c ne
  obtain ⟨j,hj,r⟩ := hc hu i
  refine ⟨j, ?_, r⟩
  intro v hv
  rcases chain.total hu hv with l|g
  · exact l hj
  have e : v ∩ P = u ∩ P :=
    eq_of_subset_of_ncard_le (inter_subset_inter_left _ g)
      (not_lt.mp (m v hv)) ((finite_Icc _ _).inter_of_right _)
  have : j ∈ v ∩ P := e.symm ▸ (show j ∈ u ∩ P from ⟨hj,r⟩)
  exact this.1

lemma thin {s} (h : Frequent s) : ∃ t ⊆ s, Frequent t ∧ Sparse t 2 := by
  obtain ⟨t,sub,m⟩ := minimal h
  refine ⟨t,sub,m.1,fun i => ?_⟩
  obtain ⟨j,g,r⟩ := m.1 i
  have ne : (t ∩ Icc i (i+8)).Nonempty := ⟨j,g,r⟩
  obtain ⟨a,ha,l⟩ := Nat.lt_wfRel.wf.has_min _ ne
  obtain ⟨b,hb,u⟩ := (measure (fun x => i+8-x)).wf.has_min _ ne
  have small : t ∩ Icc i (i+8) ⊆ {a,b} := by
    intro x hx
    by_contra h
    have xa : x ≠ a := fun e => h (Or.inl e)
    have xb : x ≠ b := fun e => h (Or.inr e)
    have ax : a ≤ x := not_lt.mp (l x hx)
    have ub : i+8-b ≤ i+8-x := not_lt.mp (u x hx)
    rcases hx with ⟨hx,xl,xu⟩
    rcases ha with ⟨ha,al,au⟩
    rcases hb with ⟨hb,bl,bu⟩
    have thin : Frequent (t \ {x}) := by
      intro n
      obtain ⟨y,hy,yl,yu⟩ := m.1 n
      by_cases e : y = x
      · by_cases e' : n ≤ a
        · exact ⟨a,⟨ha,xa.symm⟩,e',by omega⟩
        exact ⟨b,⟨hb,xb.symm⟩,by omega,by omega⟩
      exact ⟨y,⟨hy,e⟩,yl,yu⟩
    exact (m.2 thin sdiff_subset hx).2 rfl
  exact (ncard_le_ncard small).trans (by simpa using ncard_insert_le a {b})

structure Usable (a b : Set ℕ) : Prop where
  left : Frequent a
  right : Frequent b
  disjoint : Disjoint a b
  spare : Frequent (a ∪ b)ᶜ

private lemma sparse_usable {a b m n} (fa : Frequent a) (fb : Frequent b)
    (sa : Sparse a m) (sb : Sparse b n) (mn : m+n < 9) (d : Disjoint a b) :
    Usable a b :=
  ⟨fa,fb,d,(sa.union sb).frequent_compl mn⟩

variable (P : Set ℕ → Set ℕ → Prop)
    (step : ∀ ⦃a b c d⦄, Usable a b → Usable c d → a ⊆ c → b ⊆ d → (P a b ↔ P c d))
include step

private lemma thin_both {a b} (u : Usable a b) :
    ∃ c d, Usable c d ∧ Sparse c 2 ∧ Sparse d 2 ∧ (P a b ↔ P c d) := by
  obtain ⟨c,l,fc,sc⟩ := thin u.left
  obtain ⟨d,r,fd,sd⟩ := thin u.right
  have v := sparse_usable fc fd sc sd (by decide) (u.disjoint.mono l r)
  exact ⟨c,d,v,sc,sd,(step v u l r).symm⟩

private lemma move {a b c} (u : Usable a b) (v : Usable c b)
    (sa : Sparse a 2) (sb : Sparse b 2) (sc : Sparse c 2) : P a b ↔ P c b := by
  have w := sparse_usable (u.left.mono subset_union_left) u.right
    (sa.union sc) sb (by decide) (disjoint_union_left.mpr ⟨u.disjoint,v.disjoint⟩)
  exact (step u w subset_union_left le_rfl).trans (step v w subset_union_right le_rfl).symm

/-- Usable pairs form a connected graph under inclusion. -/
lemma connected {a₀ b₀ c₀ d₀} (u : Usable a₀ b₀) (v : Usable c₀ d₀) :
    P a₀ b₀ ↔ P c₀ d₀ := by
  obtain ⟨a,b,x,sa,sb,l⟩ := thin_both P step u
  obtain ⟨c,d,y,sc,sd,r⟩ := thin_both P step v
  obtain ⟨e,sub,fe,se⟩ := thin ((sb.union sd).frequent_compl (by decide))
  have g : Disjoint e (b ∪ d) := disjoint_left.mpr fun _ h => sub h
  have X := sparse_usable fe x.right se sb (by decide) (g.mono_right subset_union_left)
  have Y := sparse_usable fe y.right se sd (by decide) (g.mono_right subset_union_right)
  have Z := sparse_usable fe (x.right.mono subset_union_left)
    se (sb.union sd) (by decide) g
  rw [l, r, move P step x X sa sb se, move P step y Y sc sd se,
      step X Z le_rfl subset_union_left, step Y Z le_rfl subset_union_right]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Stipple
