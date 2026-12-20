module
public import Mathlib.Analysis.Convex.Radon
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Algebra.Ring.Real

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Particle

open Finset
open scoped Classical

/-- Coordinate index X. The coordinates here are already costs. -/
abbrev Point (X : Type) := X → ℝ

structure Cell (X : Type) where
  zone : Set (Point X)
  closed : IsClosed zone
  convex : Convex ℝ zone

abbrev Ledger (X : Type) := Set (Cell X)

structure Desk (X : Type) where
  domain : Set (Point X)
  compact : IsCompact domain
  convex : Convex ℝ domain

namespace Desk

variable {X : Type} (D : Desk X)

def locus (s : Finset (Cell X)) : Set (Point X) :=
  D.domain ∩ {x | ∀ c ∈ s, x ∈ c.zone}

def Ded (L : Ledger X) (n : ℕ) (P : Point X → Prop) :=
  ∃ s : Finset (Cell X), ↑s ⊆ L ∧ s.card ≤ n ∧ ∀ x ∈ D.locus s, P x

def Viable (L : Ledger X) (n : ℕ) :=
  ¬ D.Ded L n (fun _ => False)

theorem locus_anti {s t : Finset (Cell X)} (h : s ⊆ t) :
    D.locus t ⊆ D.locus s :=
  fun _ hx => ⟨hx.1,fun _ k => hx.2 _ (h k)⟩

theorem compact_locus s : IsCompact (D.locus s) := by
  apply D.compact.inter_right
  rw [Set.ofPred_forall]
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun c => isClosed_iInter fun _ => c.closed

theorem convex_locus s : Convex ℝ (D.locus s) := by
  rintro x ⟨x0,xs⟩ y ⟨y0,ys⟩ a b ha hb h
  exact ⟨D.convex x0 y0 ha hb h,fun c hc => c.convex (xs c hc) (ys c hc) ha hb h⟩

variable {D} {L L' : Ledger X} {n m : ℕ} {P Q : Point X → Prop}

theorem Ded.implies (h : D.Ded L n P) (f : ∀ x, P x → Q x) : D.Ded L n Q :=
  let ⟨_,s,w,h⟩ := h
  ⟨_,s,w,fun x hx => f _ (h x hx)⟩

theorem Ded.mono (h : D.Ded L n P) (l : L ⊆ L') : D.Ded L' n P :=
  let ⟨_,s,w,h⟩ := h
  ⟨_,s.trans l,w,h⟩

theorem Ded.weaken (h : D.Ded L n P) (l : n ≤ m) : D.Ded L m P :=
  let ⟨_,s,w,h⟩ := h
  ⟨_,s,w.trans l,h⟩

theorem Viable.weaken (h : D.Viable L n) (l : m ≤ n) : D.Viable L m :=
  fun e => h (e.weaken l)

theorem Viable.here (h : D.Viable L n) {s : Finset (Cell X)}
    (hs : ↑s ⊆ L) (w : s.card ≤ n) : (D.locus s).Nonempty :=
  by_contradiction fun no => h ⟨_,hs,w,fun x hx => no ⟨x,hx⟩⟩

theorem Viable.witness (h : D.Viable L m) (e : D.Ded L n P) (w : n ≤ m) : ∃ x, P x :=
  by_contradiction fun no => h ((e.weaken w).implies fun x hx => no ⟨x,hx⟩)

theorem Ded.pair (h : D.Ded L n P) (g : D.Ded L m Q) :
    D.Ded L (n+m) (fun x => P x ∧ Q x) := by
  obtain ⟨s,a,b,h⟩ := h
  obtain ⟨t,c,d,g⟩ := g
  refine ⟨s ∪ t,?_,(card_union_le ..).trans (Nat.add_le_add b d),?_⟩
  · rw [coe_union]; exact Set.union_subset a c
  · exact fun x hx =>
      ⟨h x (D.locus_anti subset_union_left hx),g x (D.locus_anti subset_union_right hx)⟩

variable {J : Type}

theorem gather {F : J → Point X → Prop}
    (h : ∀ i, D.Ded L n (F i)) (s : Finset J) :
    D.Ded L (s.card*n) (fun x => ∀ i ∈ s, F i x) := by
  choose t m w p using h
  refine ⟨s.biUnion t, ?_,card_biUnion_le_card_mul _ _ _ (fun _ _ => w _), ?_⟩
  · intro c hc; obtain ⟨i,_,g⟩ := mem_biUnion.mp hc; exact m i g

  · exact fun x hx i hi => p i x (D.locus_anti (subset_biUnion_of_mem _ hi) hx)

theorem ax {c : Cell X} (h : c ∈ L) :
    D.Ded L 1 (fun x => x ∈ c.zone) :=
  ⟨{c},by simpa, by simp, fun _ hx => hx.2 _ (mem_singleton_self _)⟩

theorem fail {cs : J → Cell X} (h : ¬ D.Viable (L ∪ Set.range cs) n) :
    ∃ s : Finset J, s.card ≤ n ∧ D.Ded L n (fun x => ¬∀ i ∈ s, x ∈ (cs i).zone) := by
  obtain ⟨t,m,w,h⟩ := not_not.mp h
  let new := t.filter (· ∈ Set.range cs)
  choose index hi using fun c : new => (mem_filter.mp c.property).2
  refine ⟨univ.image index, ?_,t.filter (· ∈ L),fun _ hc => (mem_filter.mp hc).2,
    (card_filter_le ..).trans w, ?_⟩
  · refine card_image_le.trans ?_
    rw [card_univ,Fintype.card_coe]
    exact (card_filter_le ..).trans w
  · intro x hx hs
    refine h x ⟨hx.1,?_⟩
    intro c hc
    rcases m hc with old|add
    · exact hx.2 c (mem_filter.mpr ⟨hc,old⟩)
    · let a : new := ⟨c,mem_filter.mpr ⟨hc,add⟩⟩
      exact (show x ∈ a.val.zone by rw [← hi a]; exact hs _ (mem_image_of_mem _ (mem_univ _)))

theorem fail_one {c : Cell X} (h : ¬ D.Viable (insert c L) n) :
    D.Ded L n (fun x => x ∉ c.zone) := by
  rw [show insert c L = L ∪ Set.range (fun _ : Unit => c) by
    rw [Set.union_comm]; simp] at h
  obtain ⟨_,_,g⟩ := fail h
  exact g.implies fun _ a b => a (fun _ _ => b)
