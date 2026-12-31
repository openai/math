module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Capture.Plan
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Cell.SubdivisionExists

/-!
Geometry for accuracy.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Easel

open Assembly Capture

variable {I : Type}

structure Reach (cut : I → Cell Plane) where
  sign : Bool
  near : ℝ
  far : ℝ
  pos : 0 < near
  lt : near < far
  half (i) : ∀ q ∈ cut i, near < if sign then q.im else -q.im
  band (i) : ∀ q ∈ cut i, |q.im| < far

structure Design (cut : I → Cell Plane) extends Reach cut where
  J : Type
  [fintype : Fintype J]
  main : J
  tile : I → J → Cell Plane
  first : ∀ i, tile i main = cut i
  apart : ∀ i j, j ≠ main → Disjoint (tile i j) (cut i)
  cover : ∀ i (q : Plane), ∃ j, q ∈ closure (tile i j : Set Plane)

attribute [instance] Design.fintype

variable {cut : I → Cell Plane}

instance (g : Design cut) : Nonempty g.J := ⟨g.main⟩

lemma design [Finite I] (r : Reach cut) : Nonempty (Design cut) := by
  classical
  choose s ks cs using fun i => Cell.exists_isSubdivision_mem (c := ⊤) (show cut i ≤ ⊤ from le_top)
  let := Fintype.ofFinite I
  let J := Option (Σ i, s i)
  let f (i) : J → Cell Plane :=
    fun j => j.elim (cut i) fun k =>
      if k.2.val ∈ s i ∧ k.2.val ≠ cut i then k.2.val else ⊥
  refine ⟨⟨r, J, none, f, fun _ => rfl, ?_, ?_⟩⟩
  · rintro i (_|k) h
    · exact (h rfl).elim
    · simp only [f,Option.elim]
      split
      · next h => exact (ks i).disjoint h.1 (cs i) h.2
      · simp
  · intro i q
    obtain ⟨d,hd,hq⟩ := (ks i).cover_closure (subset_closure (Cell.mem_top q))
    by_cases h : d = cut i
    · subst d; exact ⟨none,hq⟩
    · exact ⟨some ⟨i,d,hd⟩,by simpa [f,h,hd] using hq⟩

namespace Design

variable (g : Design cut)

def whisk : Price := (if g.sign then Complex.I else -Complex.I, -g.near)
def back : Cell Plane := .halfCell g.whisk.1 g.near g.pos.ne'
def panel (i : I) (u : Bool) (j : g.J) : Cell Plane :=
  if u = g.sign then g.tile i j else ⊥
def facets (i u j) := (facets_exist (g.panel i u j)).some

lemma eval_whisk (q) :
    eval g.whisk q = (if g.sign then q.im else -q.im) - g.near := by
  unfold eval whisk
  cases g.sign <;> simp [sub_eq_add_neg]

lemma back_eq : (g.back : Set Plane) = region {g.whisk} := by
  ext q
  simp [back,region,eval,whisk]

def whiskFacets : Facets g.back where
  s := {g.whisk}
  eq := g.back_eq
  ne := by
    simp only [Finset.mem_singleton, forall_eq, whisk]
    split <;> simp
  gap := .inl (by
    change (0 : Plane) ∈ g.back
    simpa [back] using g.pos)

lemma back_disjoint (i) : Disjoint g.back (cut i) := by
  refine Cell.disjoint_iff_notMem.mpr (fun q hb hc => ?_)
  have e : eval g.whisk q < 0 :=
    (g.back_eq ▸ (show q ∈ (g.back : Set Plane) from hb) : q ∈ region {g.whisk})
      _ (Finset.mem_singleton_self _)
  rw [g.eval_whisk,sub_neg] at e
  exact (g.half i q hc).not_ge e.le

lemma positive : 0 < g.far := g.pos.trans g.lt

def window : Cell Plane := stripe (neg_ne_zero.mpr g.positive.ne') g.positive.ne'

lemma inside (i) : cut i ≤ g.window :=
  fun q h => mem_stripe.mpr (abs_lt.mp (g.band i q h))

/-- The projection is recovered from a panel decomposition of
the band projection. -/
lemma select {A : Type*} [CommRing A] {P : CellCuts Plane A}
    (i : I) {x v : A} (y : Bool → g.J → A)
    (hb : P.On g.back v) (hp : ∀ u j, P.On (g.panel i u j) (y u j))
    (hs : P.proj g.window x = v + ∑ u, ∑ j, y u j) :
    y g.sign g.main = P.proj (cut i) x := by
  symm
  have e : P.proj (cut i) (P.proj g.window x) = P.proj (cut i) x := by
    rw [P.proj_proj,inf_eq_left.mpr (g.inside i)]
  rw [← e,hs,map_add,hb.disjoint (g.back_disjoint i),zero_add,map_sum,
    Finset.sum_eq_single_of_mem g.sign (Finset.mem_univ _)]
  · rw [map_sum, Finset.sum_eq_single_of_mem g.main (Finset.mem_univ _)]
    · simpa [panel,g.first] using (hp g.sign g.main).proj_eq
    · intro j _ h
      exact (hp _ _).disjoint (by simpa [panel] using g.apart i j h)
  · intro u _ h
    rw [map_sum]
    exact Finset.sum_eq_zero fun j _ => (hp _ _).disjoint (by simp [panel,h])

end Design

end Easel

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
