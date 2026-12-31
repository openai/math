module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Thin.API
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Skin.Net.Echo
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Skin.Net.Linked
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide.Batch.Menu
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Skinny.Reflect
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Thin.Shell

/-!
# Linking the expressions in horizontal price requests
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Skinny

open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
open scoped Ac

open PF PF.Wide PF.Skin Entropy Entropy.Thin
set_option autoImplicit false

variable {N L : Type} [Finite L] {B : Samples N} {G : Net B}

theorem linked_prod {ι : Type} (s : Finset ι)
    {x : ι → G.samples.Pack L} {y : ι → B.Pack L} (h : ∀ i, G.Linked (x i) (y i)) :
    G.Linked (∏ i ∈ s, x i) (∏ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (G.one (L := L))
  | @insert a s e ih => rw [Finset.prod_insert e, Finset.prod_insert e]; exact (h a).mul ih

private theorem linked_finprod {ι : Type} [Finite ι]
    {x : ι → G.samples.Pack L} {y : ι → B.Pack L} (h : ∀ i, G.Linked (x i) (y i)) :
    G.Linked (∏ᶠ i, x i) (∏ᶠ i, y i) := by
  let := Fintype.ofFinite ι
  rw [finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype]
  exact linked_prod _ h

variable [Nontrivial N] [VerticalSystem] (e : G.Echo)
include e

variable {P : ℝ → G.samples.Pack L} {Q : ℝ → B.Pack L} {t : ℝ} {E : Finset Nat.Primes}

section

variable (a : Apt N)
variable {I : Type} [Finite I] {r : I → Request} (x : ∀ i, Signal (r i) L)

theorem linked_wall {s : Request} (z : Signal s L) (t : ℝ) :
    G.Linked (z.wall G.samples a t) (z.wall B a t) :=
  linked_prod _ fun _ => e.score _ _ _

theorem linked_test [TestAPI] {s : Request} (hs : s.Valid E) (z : Signal s L) (t : ℝ) :
    G.Linked (z.test G.samples a t) (z.test B a t) := by
  intro p i
  let R := Reading.arith (s.P.emb B p i) s.q z.y
  have h : R.Valid := Reading.valid_branch ..
  exact (e.test p i a 0 h (hs.cheap t).depth).pull z.π

theorem linked_walls (t : ℝ) :
    G.Linked (walls G.samples a x t) (walls B a x t) :=
  linked_finprod fun i => linked_wall e a (x i) t

theorem linked_extensions (t : ℝ) :
    G.Linked (extensions G.samples a x t) (extensions B a x t) :=
  (linked_walls e a x t).mul (linked_finprod fun _ => e.score _ _ _)

theorem linked_read [TestAPI] (hr : ∀ i, (r i).Valid E)
    (h : G.Linked (P t) (Q t)) :
    G.Linked (read G.samples a x P t) (read B a x Q t) :=
  h.mul (linked_finprod fun i =>
    (linked_wall e a _ t).mul (linked_test e a (hr i) (x i) t))

theorem reflect_tolerates {Δ : ℝ} (h : ∀ t, 0 < t → G.Linked (P t) (Q t))
    (k : Tolerates B a x Q Δ) : Tolerates G.samples a x P Δ := by
  rcases k with h₀|k
  · exact .inl h₀
  · right
    intro t ht p i
    exact reflect_le
      ((h t ht).mul (linked_extensions e a x t) p i)
      (((h t ht).mul (linked_walls e a x t) p i).shift _)
      (k t ht p i)

end

variable [TestAPI] (b : Batch N L)
variable {x : G.samples.Pack L} {y : B.Pack L}

theorem linked_grow (h : G.Linked (P t) (Q t)) :
    G.Linked (b.grow G.samples P t) (b.grow B Q t) :=
  h.mul (linked_prod _ fun _ => e.readAt _ _ _ _ _)

theorem linked_support (h : G.Linked x y) (z : b.Param) :
    G.Linked (b.support G.samples x z) (b.support B y z) :=
  h.mul (linked_prod _ fun _ => e.readAt _ _ _ _ _)

theorem linked_shiftAt (h : G.Linked x y) (t : ℝ) (z : b.Param) :
    G.Linked (b.shiftAt G.samples x t z) (b.shiftAt B y t z) :=
  h.mul (linked_prod _ fun _ => e.readAt _ _ _ _ _)

theorem batch_price (h : G.Linked x y) :
    b.price G.samples x = b.price B y :=
  funext fun z => (linked_support e b h z).price

theorem reflect_pooled {a : Batch N L} {pool} (h : b.Pooled B a pool) :
    b.Pooled G.samples a pool := by
  refine ⟨h.1, fun t ht x z => ?_⟩
  choose y ky using fun p i => (G.web p i).left_total (x p i)
  have k : G.Linked x y := ky
  funext p i
  exact reflect_eq (linked_shiftAt e b k t z p i) (linked_shiftAt e a k t (pool z) p i)
    (congrFun (congrFun (h.2 t ht y z) p) i)

theorem reflect_menu (h : G.Linked x y) {err fee : ℝ} (m : b.Menu B y E err fee) :
    b.Menu G.samples x E err fee := by
  intro v d hd ε hε
  have hd' : b.Plausible B y err d := by
    rw [Batch.Plausible, ← batch_price e b h]
    exact hd
  obtain ⟨a, va, pool, hp, k⟩ := m v d hd' ε hε
  exact ⟨a, va, pool, reflect_pooled e b hp, k⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Skinny
