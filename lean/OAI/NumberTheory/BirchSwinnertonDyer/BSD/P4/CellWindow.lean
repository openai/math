module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.LogDefs

/-!
# Windows for integral-model calculations

Bundle an axes shape and budget-varying layout. A cover of a finite axes set is a
singleton such window containing the given axes. For defining operations independent
of the window, we also use the filter of sufficiently large covers (we can there
assume universal support).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2

open Log

namespace Context

/-- Finite set of test axes. -/
structure Block (C : Context) (s : Set ℝ) : Prop where
  finite : s.Finite
  subset : s ⊆ C.model.axes

namespace Block
variable {C : Context} {s t : Set ℝ}

lemma mono (ht : C.Block t) (hst : s ⊆ t) : C.Block s :=
  ⟨ht.finite.subset hst, hst.trans ht.subset⟩

lemma empty (C : Context) : C.Block ∅ :=
  ⟨Set.finite_empty, Set.empty_subset _⟩

lemma singleton {a : ℝ} (h : a ∈ C.model.axes) : C.Block {a} :=
  ⟨Set.finite_singleton _, Set.singleton_subset_iff.mpr h⟩

lemma union (hs : C.Block s) (ht : C.Block t) : C.Block (s ∪ t) :=
  ⟨hs.finite.union ht.finite, Set.union_subset hs.subset ht.subset⟩

lemma iUnion {J : Type*} [Finite J] {s : J → Set ℝ} (h : ∀ j, C.Block (s j)) :
    C.Block (⋃ j, s j) :=
  ⟨Set.finite_iUnion (fun j => (h j).finite), Set.iUnion_subset (fun j => (h j).subset)⟩

end Block
end Context


/-- A budgeted block family, or window. -/
structure WX (C : Context) where
  α : Type
  I : Type
  [fin : Fintype I]
  [ord : LinearOrder I]
  b : Budget α
  B : α → AxBlock ℝ I
  allows : ∀ i, C.model.Allows (B i)

attribute [instance] WX.fin WX.ord

namespace WX

variable {C : Context} (W V U : WX C) (i : W.α)

abbrev k : W.I ↪ ℝ := (W.B i).k
abbrev range : Set ℝ := Set.range (W.k i)
abbrev support : Set ℝ := (W.B i).s

lemma block : C.Block (W.range i) :=
  ⟨Set.finite_range _, (W.allows i).range_subset⟩

lemma spread_subset {s : Set ℝ} (h : s ⊆ W.range i) :
    C.model.spread s ⊆ W.support i :=
  (C.model.spread_mono h).trans (W.allows i).spread_subset

/-- Covering point window. -/
structure Covers (s : Set ℝ) (i : W.α) : Prop where
  one : Subsingleton W.α
  subset : s ⊆ W.range i

namespace Covers
variable {W i} {s t : Set ℝ}

lemma mono (h : W.Covers t i) (hst : s ⊆ t) : W.Covers s i :=
  ⟨h.one, hst.trans h.subset⟩

lemma block (h : W.Covers s i) : C.Block s :=
  (W.block i).mono h.subset

lemma spread_subset (h : W.Covers s i) :
    C.model.spread s ⊆ W.support i :=
  W.spread_subset i h.subset

end Covers


/-- Specialize along a map on indices, keeping layouts. -/
@[instance_reducible]
def pull {β : Type} (r : β → W.α) (b : Budget β) : WX C where
  α := β
  I := W.I
  b := b
  B j := W.B (r j)
  allows j := W.allows (r j)

/-- Specialize to one index over a trivial budget. -/
@[instance_reducible]
def spot : WX C :=
  W.pull (β := Unit) (fun _ => i) ⟨0, 0⟩

lemma covers_spot : (W.spot i).Covers (W.range i) () :=
  ⟨inferInstanceAs (Subsingleton Unit), Set.Subset.rfl⟩

/-- Allow universal support. -/
@[instance_reducible]
def fullSupport : WX C where
  α := W.α
  I := W.I
  b := W.b
  B j := { W.B j with s := Set.univ, mem := fun _ => trivial }
  allows j := ⟨(W.allows j).mem, fun _ => Set.subset_univ _⟩

variable {s t : Set ℝ}

lemma Covers.fullSupport {W : WX C} {i : W.α} (h : W.Covers s i) :
    W.fullSupport.Covers s i :=
  ⟨h.one, h.subset⟩

/-- Minimal covering window. -/
@[instance_reducible]
def basis (h : C.Block s) : WX C where
  α := Unit
  I := s
  fin := h.finite.fintype
  b := ⟨0, 0⟩
  B _ := C.model.block ⟨Subtype.val, Subtype.val_injective⟩
  allows _ := C.model.allows_block (fun j => h.subset j.2)

lemma range_basis (h : C.Block s) :
    (basis h).range () = s :=
  Subtype.range_coe

lemma support_basis (h : C.Block s) :
    (basis h).support () = C.model.spread s :=
  congrArg C.model.spread (range_basis h)


lemma covers_basis (h : C.Block s) : (basis h).Covers s () :=
  ⟨inferInstanceAs (Subsingleton Unit), (range_basis h).ge⟩

/-- One window extends another at a point, with a singleton target. -/
structure Extends (V : WX C) (j : V.α) (W : WX C) (i : W.α) : Prop where
  covers : V.Covers (W.range i) j
  support : W.support i ⊆ V.support j

lemma Extends.refl [Subsingleton W.α] : W.Extends i W i :=
  ⟨⟨inferInstance, Set.Subset.rfl⟩, Set.Subset.rfl⟩

lemma extends_spot : (W.spot i).Extends () W i :=
  ⟨W.covers_spot i, Set.Subset.rfl⟩

variable {W V U i} {j : V.α} {k : U.α}

lemma Covers.basis (h : W.Covers s i) :
    W.Extends i (WX.basis h.block) () :=
  ⟨h.mono (range_basis h.block).le, (support_basis h.block).le.trans h.spread_subset⟩

lemma Extends.trans (h : U.Extends k V j) (h' : V.Extends j W i) :
    U.Extends k W i :=
  ⟨h.covers.mono h'.covers.subset, h'.support.trans h.support⟩

lemma Extends.spot (h : V.Extends j W i) :
    V.Extends j (W.spot i) () :=
  ⟨h.covers, h.support⟩

end WX


namespace Context
open Filter

structure View (C : Context) where
  w : WX C
  i : w.α

/-- Sufficiently large point windows. -/
def large (C : Context) : Filter (View C) where
  sets := {u | ∃ s, C.Block s ∧ ∀ v : View C,
    v.w.Covers s v.i → v.w.support v.i = Set.univ → v ∈ u}
  univ_sets := ⟨∅, .empty C, fun _ _ _ => trivial⟩
  sets_of_superset := by
    rintro u u' ⟨s, hs, h⟩ hu
    exact ⟨s, hs, fun v c e => hu (h v c e)⟩
  inter_sets := by
    rintro u u' ⟨s, hs, h⟩ ⟨s', hs', h'⟩
    exact ⟨_, hs.union hs', fun v c e =>
      ⟨h v (c.mono Set.subset_union_left) e, h' v (c.mono Set.subset_union_right) e⟩⟩

instance (C : Context) : C.large.NeBot := by
  constructor
  intro h
  have e : ∅ ∈ C.large := by rw [h]; simp
  obtain ⟨s, hs, k⟩ := e
  exact k ⟨(WX.basis hs).fullSupport, ()⟩ (WX.covers_basis hs).fullSupport rfl

variable {C : Context} {s : Set ℝ}

lemma Block.covers (hs : C.Block s) :
    ∀ᶠ v in C.large, v.w.Covers s v.i :=
  ⟨s, hs, fun _ c _ => c⟩

lemma Block.eventually {p : View C → Prop} (hs : C.Block s)
    (h : ∀ (W : WX C) (i : W.α), W.Covers s i → p ⟨W,i⟩) :
    ∀ᶠ v in C.large, p v :=
  hs.covers.mono fun _ => h _ _


lemma Block.exists_cover (hs : C.Block s) :
    ∃ (W : WX C) (i : W.α), W.Covers s i :=
  ⟨WX.basis hs, (), WX.covers_basis hs⟩

/-- For working with specified support. -/
lemma Block.exists_exact (hs : C.Block s) :
    ∃ (W : WX C) (i : W.α), W.Covers s i ∧ W.support i = C.model.spread s :=
  ⟨WX.basis hs, (), WX.covers_basis hs, WX.support_basis hs⟩

end Context

lemma WX.large_extends {C : Context} (W : WX C) (i : W.α) :
    ∀ᶠ v in C.large, v.w.Extends v.i W i :=
  ⟨_, W.block i, fun _ c e => ⟨c, (Set.subset_univ _).trans e.ge⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
