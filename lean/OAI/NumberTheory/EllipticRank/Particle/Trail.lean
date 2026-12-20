module
public import OAI.NumberTheory.EllipticRank.Particle.Params
public import OAI.NumberTheory.EllipticRank.Particle.Tree
public import OAI.NumberTheory.EllipticRank.Particle.Scroll

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Particle

open OAI.NumberTheory.RankCircuits.NSA
open Finset
open scoped Classical

namespace Run
open ShelfModel Oracle

abbrev Book := Hy (Ledger Reader)

@[internal] def incl (A B : Book) := ★(A ⊆ B)

def origin : Book :=
  ★[p := precision,w := width,n := size](Tickets.base p w n)

def desk : Hy (Desk Reader) :=
  ★[p := precision](Tickets.desk p)

@[internal] def viable (A : Book) (n : ℕˢ) : Prop :=
  ★[D := desk](D.Viable A n)

@[internal] def cost (n : ℕˢ) : ℕˢ :=
  ★[c := dial](c.span n)

@[internal] def response (A : Book) (k : ℕˢ) (q : Hy Request) : Prop :=
  ★[D := desk,c := dial,Z := origin](D.Response c Z A k q)

structure Trail (reserve : ℕˢ) where
  stage : Plane.Stage → Book
  mono {i j} (h : i ≤ j) : incl (stage i) (stage j)
  low j : incl origin (stage j)
  live j : viable (stage j) 3
  hit (q : Hy Request) (small : ★[n := size](q.Below n)) :
    ∃ j, response (stage j) reserve q

@[internal] private def messages (l : Hy (List Scroll)) : Hy (List Request) :=
  ★[n := size](l.map (bundle n))

theorem trail (r : ℕˢ) (A : Book) (b : incl origin A) (v : viable A (cost (r+capacity))) :
    ∃ t : Trail r, incl A (t.stage Plane.Stage.first) := by
  have ok := window.1
  obtain ⟨f,lo,m,h⟩ :
      ∃ f : fixed (List Request) ⟶ᵢ fixed (Ledger Reader),
        (∀ l, incl A (f l)) ∧
        (∀ a b : Hy (List Request), ★(a <+: b) → incl (f a) (f b)) ∧
        ∀ l : Hy (List Request), ★[k := capacity](l.length ≤ k) →
          viable (f l) 3 ∧
          ∀ q : Hy Request, ★(q ∈ l) → ★[c := dial](q.Below c.N) →
            response (f l) r q := by
    standardize with b v ok
    exact Desk.tree ok b _ _ v

  let l (j) := messages (queue j)
  have h' j := h (l j) (by
    have e := queue_short j
    unfold l
    standardize with e
    simpa)
  refine ⟨⟨fun j => f (l j),?_,?_,fun j => (h' j).1,?_⟩,lo _⟩
  · intro i j g
    apply m
    have e := queue_mono g
    unfold l
    standardize with e
    exact e.map _
  · intro j
    have e := lo (l j)
    standardize with b e; exact b.trans e
  · intro q small
    obtain ⟨a,eq⟩ : ∃ a : Hy Letter, ★(decode a = q) := by standardize; exact decode_onto _
    obtain ⟨j,aj⟩ := queue_hits a
    have g := (h' j).2
    have n := queue_bound j
    have u := horizon
    have tick : ★[c := dial, s := size](c.N = s*s) := by unfold dial; standardize; rfl
    refine ⟨j,?_⟩
    unfold l at g ⊢
    standardize with ok tick g n u small eq aj
    obtain ⟨s,hs,as'⟩ := List.mem_flatten.mp aj
    subst q
    exact (g _ (List.mem_map_of_mem hs)
      (tick.symm ▸ bundle_below ((n _ hs).trans u))).lift ok (by rfl) le_rfl
        (bundle_contains as' small)

theorem first : Nonempty (Trail capacity) := by
  have w := window.2
  obtain ⟨t,_⟩ := trail capacity origin (by standardize; rfl) (by
    unfold viable desk origin
    standardize with w
    exact Tickets.feasible _ _ _ w)
  exact ⟨t⟩
