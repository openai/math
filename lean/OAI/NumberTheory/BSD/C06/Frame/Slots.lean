module

public import OAI.NumberTheory.BSD.C06.Frame.Pattern
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Rat.Encodable
import Mathlib.Basic.Countable.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Perm

/-!
# Symmetrization index sets

To obtain an exchangeable system at ultralimit, starting with
a module per large arity, we symmetrize over placements of requested
patterns. Here we construct suitable placement families with
permutation symmetry.

* `Pattern.bare`: the unlabeled edges.
* `Pattern.ofSet`: import a unary pattern from unlabeled edges.
* `Pattern.pool`: edges of a given color.
* `Frame.exists_placements`: placement families, given sufficiently
  many slots of each color.
-/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace OAI.NumberTheory.BSD.C06

@[expose] public section

namespace Pattern

variable {σ : Type} {u v : Pattern σ} {e : Edge} {g : Axis → Axis}

/-- Edges, ignoring letters. -/
def bare (u : Pattern σ) : Finset Edge := u.edges.image Prod.fst

@[simp] lemma mem_bare : e ∈ u.bare ↔ ∃ i, (e, i) ∈ u := by
  simp [bare]

lemma unit_bare {u : Pattern Unit} : e ∈ u.bare ↔ (e, ()) ∈ u :=
  mem_bare.trans ⟨fun ⟨_, h⟩ => h, fun h => ⟨_, h⟩⟩

@[simp] lemma card_bare (u : Pattern σ) : u.bare.card = u.edges.card :=
  Finset.card_image_of_injOn (u.edge_inj)

lemma bare_mono (h : u ≤ v) : u.bare ⊆ v.bare := Finset.image_subset_image h

lemma bare_scope (he : e ∈ u.bare) : e.scope ⊆ u.scope := by
  obtain ⟨i, hei⟩ := mem_bare.mp he
  exact scope_sub hei

lemma scope_eq (u : Pattern σ) :
    u.scope = u.bare.biUnion Edge.scope := by rw [bare, Finset.image_biUnion]; rfl

lemma mem_scope' {x : Axis} : x ∈ u.scope ↔ ∃ e ∈ u.bare, x ∈ e.scope := by
  rw [scope_eq, Finset.mem_biUnion]

lemma pairwise_bare (u : Pattern σ) :
    Set.Pairwise (u.bare : Set Edge) (fun e f => Disjoint e.scope f.scope) := by
  intro e he f hf ne
  obtain ⟨i, hei⟩ := mem_bare.mp he
  obtain ⟨j, hfj⟩ := mem_bare.mp hf
  exact apart_of_mem hei hfj (fun h => ne (Prod.mk.inj h).1)

lemma bare_common {f : Edge} (he : e ∈ u.bare) (hf : f ∈ u.bare) {x : Axis}
    (xe : x ∈ e.scope) (xf : x ∈ f.scope) : e = f := by
  by_contra ne
  exact Finset.disjoint_left.mp (pairwise_bare _ he hf ne) xe xf

lemma bare_disjoint (d : Disjoint u.scope v.scope) : Disjoint u.bare v.bare :=
  Finset.disjoint_left.mpr fun e he he' =>
    Finset.disjoint_left.mp d (bare_scope he e.a_mem) (bare_scope he' e.a_mem)

@[simp] lemma bare_map {τ : Type} (u : Pattern σ) (f : σ → τ) :
    (u.map f).bare = u.bare := by rw [bare, edges_map, Finset.image_image]; rfl

@[simp] lemma bare_empty : (∅ : Pattern σ).bare = ∅ := by simp [bare]
@[simp] lemma bare_single (e : Edge) (i : σ) : (single e i).bare = {e} := by simp [bare]

lemma bare_union (d : Disjoint u.scope v.scope) : (u ∪ v).bare = u.bare ∪ v.bare := by
  rw [bare, edges_union d, Finset.image_union]; rfl

lemma bare_rename (hg : Renames u.scope g) :
    (u.rename g).bare = u.bare.image fun e => e.rename g := by
  rw [bare, edges_rename hg, bare, Finset.image_image, Finset.image_image]; rfl

lemma renamed_mem (hg : Renames u.scope g) (he : e ∈ u.bare) :
    e.rename g ∈ (u.rename g).bare :=
  (bare_rename hg).symm ▸ Finset.mem_image_of_mem _ he

lemma injOn_bare (hg : Renames u.scope g) :
    Set.InjOn (fun e : Edge => e.rename g) u.bare := by
  intro e he f hf h
  refine bare_common he hf e.a_mem ?_
  have ha := congrArg Edge.a h
  rw [Edge.rename_a (hg.mono (bare_scope he)), Edge.rename_a (hg.mono (bare_scope hf))] at ha
  rw [hg.inj (bare_scope he e.a_mem) (bare_scope hf f.a_mem) ha]
  exact f.a_mem

variable {c : Color}

/-- Pool of slots of color `c`. -/
def pool (u : Pattern σ) (c : Color) : Finset Edge := u.bare.filter fun e => e.a.color = c

lemma mem_pool : e ∈ u.pool c ↔ e ∈ u.bare ∧ e.a.color = c := Finset.mem_filter

lemma pool_mono (h : u ≤ v) (c : Color) : u.pool c ⊆ v.pool c :=
  Finset.filter_subset_filter _ (bare_mono h)

lemma pool_rename (hg : Renames u.scope g) (c : Color) :
    (u.rename g).pool c = (u.pool c).image fun e => e.rename g := by
  rw [pool, bare_rename hg, Finset.filter_image, pool]
  congr 1
  exact Finset.filter_congr (fun e he => by rw [Edge.rename_color (hg.mono (bare_scope he))])

lemma card_pool_rename (hg : Renames u.scope g) (c : Color) :
    ((u.rename g).pool c).card = (u.pool c).card := by
  rw [pool_rename hg]
  exact Finset.card_image_of_injOn ((injOn_bare hg).mono (Finset.filter_subset ..))

variable (s : Finset Edge)
  (hs : Set.Pairwise (s : Set Edge) (fun e f => Disjoint e.scope f.scope))

include hs

/-- Unary pattern from unlabelled edges. -/
def ofSet : Pattern Unit where
  edges := s.image fun e => (e, ())
  apart := by
    intro a ha b hb ne
    obtain ⟨_, he, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨_, hf, rfl⟩ := Finset.mem_image.mp hb
    exact hs he hf (by rintro rfl; exact ne rfl)

@[simp] lemma bare_ofSet : (ofSet s hs).bare = s := by
  dsimp only [ofSet, bare]
  rw [Finset.image_image]
  exact Finset.image_id

@[simp] lemma scope_ofSet : (ofSet s hs).scope = s.biUnion Edge.scope := by
  rw [scope_eq, bare_ofSet]

end Pattern

namespace Frame

open Filter

/-- Data for asymptotically coherent and symmetric placements of patterns.

Used to symmetrize, summing over `I n` on layer `n`; for a desired
renaming of a pattern, `symmetry` gives a reindexing of each sum
with the requisite eventual effect on that pattern, and eventually
no effect on any disjoint fixed pattern. -/
structure Placements (B : ℕ → Pattern Unit) where
  I : ℕ → Type
  [finite : ∀ n, Fintype (I n)]
  [nonempty : ∀ n, Nonempty (I n)]
  f : ∀ n, I n → Pattern Unit → Axis → Axis
  places (u) : ∀ᶠ n in atTop, ∀ i, Renames u.scope (f n i u) ∧ u.rename (f n i u) ≤ B n
  mono (n i) {u v} : u ≤ v → Set.EqOn (f n i u) (f n i v) u.scope
  symmetry {u : Pattern Unit} {g : Axis → Axis} : Renames u.scope g →
    ∃ σ : ∀ n, Equiv.Perm (I n),
      (∀ᶠ n in atTop, ∀ i, Set.EqOn (f n (σ n i) (u.rename g) ∘ g) (f n i u) u.scope) ∧
      ∀ w : Pattern Unit, Disjoint w.scope u.scope → Disjoint w.scope (u.rename g).scope →
        ∀ᶠ n in atTop, ∀ i, Set.EqOn (f n (σ n i) w) (f n i w) w.scope

attribute [instance] Placements.finite Placements.nonempty

end Frame

end

namespace Frame

open Filter Pattern
open Equiv (Perm)

namespace Slots

variable {u v : Pattern Unit} {d d' : Edge → Edge} {e : Edge}

/-! ### Axis map induced by an edge map -/

def lift (u : Pattern Unit) (d : Edge → Edge) (x : Axis) : Axis :=
  if h : x ∈ u.scope then
    let e := (mem_scope'.mp h).choose
    if x = e.a then (d e).a else (d e).b
  else x

lemma lift_val (he : e ∈ u.bare) {x : Axis} (hx : x ∈ e.scope) :
    lift u d x = if x = e.a then (d e).a else (d e).b := by
  have hu := bare_scope he hx
  rw [lift, dite_eq_left hu]
  obtain ⟨hf, xf⟩ := (mem_scope'.mp hu).choose_spec
  rw [bare_common hf he xf hx]

lemma lift_a (he : e ∈ u.bare) :
    lift u d e.a = (d e).a := by rw [lift_val he e.a_mem, ite_eq_left rfl]

lemma lift_b (he : e ∈ u.bare) :
    lift u d e.b = (d e).b := by rw [lift_val he e.b_mem, ite_eq_right e.ne.symm]

lemma lift_mem (he : e ∈ u.bare) {x : Axis} (hx : x ∈ e.scope) :
    lift u d x ∈ (d e).scope := by
  rw [lift_val he hx]
  split <;> simp

lemma lift_places (h : ∀ e : Edge, d e ∈ v.pool e.a.color)
    (hi : Set.InjOn d u.bare) :
    Renames u.scope (lift u d) ∧ u.rename (lift u d) ≤ v := by
  have hv (e) := (mem_pool.mp (h e)).1
  have r : Renames u.scope (lift u d) := by
    constructor
    · intro x hx y hy xy
      obtain ⟨e, he, xe⟩ := mem_scope'.mp hx
      obtain ⟨f, hf, yf⟩ := mem_scope'.mp hy
      obtain rfl := hi he hf <| bare_common (hv e) (hv f) (lift_mem he xe)
        (xy.symm ▸ lift_mem hf yf)
      rcases e.mem_scope.mp xe with rfl|rfl <;> rcases e.mem_scope.mp yf with rfl|rfl
      · rfl
      · rw [lift_a he, lift_b he] at xy
        exact ((d e).ne xy).elim
      · rw [lift_b he, lift_a he] at xy
        exact ((d e).ne xy.symm).elim
      · rfl
    · intro x hx
      obtain ⟨e, he, xe⟩ := mem_scope'.mp hx
      rcases e.mem_scope.mp xe with rfl|rfl
      · rw [lift_a he, (mem_pool.mp (h e)).2]
      · rw [lift_b he, (d e).bc, e.bc]
    · intro x hx
      obtain ⟨e, he, xe⟩ := mem_scope'.mp hx
      rw [e.allDiv xe, (d e).allDiv (lift_mem he xe)]
  refine ⟨r, fun a ha => ?_⟩
  obtain ⟨⟨e, _⟩, he', rfl⟩ := (mem_rename r).mp ha
  have he := unit_bare.mpr he'
  suffices e.rename (lift u d) ∈ v.bare from unit_bare.mp this
  have r' := r.mono (bare_scope he)
  have hde : e.rename (lift u d) = d e :=
    Edge.ext ((Edge.rename_a r').trans (lift_a he)) ((Edge.rename_b r').trans (lift_b he))
  rw [hde]; exact hv e

lemma lift_eqOn (uv : u ≤ v) (h : Set.EqOn d d' u.bare) :
    Set.EqOn (lift u d) (lift v d') u.scope := by
  intro x hx
  obtain ⟨e, he, xe⟩ := mem_scope'.mp hx
  rw [lift_val he xe, lift_val (bare_mono uv he) xe, h he]

lemma lift_rename {g : Axis → Axis} (r : Renames u.scope g)
    (h : ∀ e ∈ u.bare, d' (e.rename g) = d e) :
    Set.EqOn (lift (u.rename g) d' ∘ g) (lift u d) u.scope := by
  intro x hx
  obtain ⟨e, he, xe⟩ := mem_scope'.mp hx
  rw [Function.comp_apply]
  have r' := r.mono (bare_scope he)
  rcases e.mem_scope.mp xe with rfl|rfl
  · rw [← Edge.rename_a r', lift_a (renamed_mem r he), h e he, lift_a he]
  · rw [← Edge.rename_b r', lift_b (renamed_mem r he), h e he, lift_b he]

/-! ### Binary coding of edge names -/

lemma exists_encode : ∃ f : Edge → ℕ → Bool, Function.Injective f := by
  let probe (e : Edge) : Color ⊕ ℚ ⊕ ℚ → Prop :=
    Sum.elim (fun c => c = e.a.color) (Sum.elim (fun q => (q : ℝ) < e.a.tag)
      (fun q => (q : ℝ) < e.b.tag))
  obtain ⟨p, hp⟩ := exists_surjective_nat (Color ⊕ ℚ ⊕ ℚ)
  refine ⟨fun e n => decide (probe e (p n)), ?_⟩
  intro e f h
  have eq (r) : probe e r ↔ probe f r := by
    obtain ⟨n, rfl⟩ := hp r
    simpa using congrFun h n
  exact Edge.ext
    (Axis.ext ((eq (.inl e.a.color)).mp rfl) (e.adiv.trans f.adiv.symm)
      (eq_of_forall_rat_lt_iff_lt (fun q => eq (.inr (.inl q)))))
    (Axis.ext (e.bc.trans f.bc.symm) (e.bdiv.trans f.bdiv.symm)
      (eq_of_forall_rat_lt_iff_lt (fun q => eq (.inr (.inr q)))))

abbrev Word (n : ℕ) := Fin n → Bool

def code (n : ℕ) (e : Edge) : Word n := fun i => exists_encode.choose e i

lemma code_inj (s : Finset Edge) :
    ∀ᶠ n in atTop, Set.InjOn (code n) s := by
  suffices ∀ᶠ n in atTop, ∀ e ∈ s, ∀ f ∈ s, code n e = code n f → e = f from
    this.mono (fun _ h => fun _ he _ hf => h _ he _ hf)
  refine (eventually_all_finset s).mpr fun e _ => (eventually_all_finset s).mpr fun f _ => ?_
  by_cases h : e = f
  · exact Eventually.of_forall fun _ _ => h
  obtain ⟨k, hk⟩ : ∃ k, exists_encode.choose e k ≠ exists_encode.choose f k :=
    not_forall.mp fun H => h (exists_encode.choose_spec (funext H))
  exact (eventually_gt_atTop k).mono fun n hn eq => (hk (congrFun eq ⟨k, hn⟩)).elim

lemma code_apart (d : Disjoint u.scope v.scope) :
    ∀ᶠ n in atTop, ∀ e ∈ u.bare, ∀ f ∈ v.bare, code n e ≠ code n f :=
  (code_inj (u.bare ∪ v.bare)).mono fun _ h _ he _ hf eq => by
    obtain rfl := h (Finset.mem_union_left _ he) (Finset.mem_union_right _ hf) eq
    exact Finset.disjoint_left.mp (bare_disjoint d) he hf

/-! ### Implementing a renaming by permutations of codes -/

lemma extend_perm {α β : Type} [Finite α] (f g : α → β)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ σ : Perm β, (∀ a, σ (f a) = g a) ∧
      ∀ b, (∀ a, b ≠ f a) → (∀ a, b ≠ g a) → σ b = b := by
  let p b := b ∈ Set.range f ∪ Set.range g
  let u (a) : Subtype p := ⟨f a, Or.inl ⟨_, rfl⟩⟩
  let v (a) : Subtype p := ⟨g a, Or.inr ⟨_, rfl⟩⟩
  obtain ⟨t, ht⟩ := Equiv.Perm.exists_extending_pair u v
    (fun _ _ e => hf (congrArg Subtype.val e)) (fun _ _ e => hg (congrArg Subtype.val e))
  refine ⟨t.extendDomain (Equiv.refl (Subtype p)), fun a => ?_, fun b hbf hbg => ?_⟩
  · rw [t.extendDomain_apply_subtype _ (u a).property]
    exact congrArg Subtype.val (ht a)
  · apply Equiv.Perm.extendDomain_apply_not_subtype
    rintro (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · exact hbf a rfl
    · exact hbg a rfl

lemma eventual_choose {T : ℕ → Type} [∀ n, Nonempty (T n)] {p : ∀ n, T n → Prop}
    (h : ∀ᶠ n in atTop, ∃ t, p n t) :
    ∃ t : ∀ n, T n, ∀ᶠ n in atTop, p n (t n) :=
  ⟨fun n => Classical.epsilon (p n), h.mono fun _ hn => Classical.epsilon_spec hn⟩

lemma perm_rename {g : Axis → Axis} (r : Renames u.scope g) :
    ∃ σ : ∀ n, Perm (Word n),
      (∀ᶠ n in atTop, ∀ e ∈ u.bare, σ n (code n (e.rename g)) = code n e) ∧
      ∀ w : Pattern Unit, Disjoint w.scope u.scope → Disjoint w.scope (u.rename g).scope →
        ∀ᶠ n in atTop, ∀ e ∈ w.bare, σ n (code n e) = code n e := by
  let f (n) (e : u.bare) := code n (e.val.rename g)
  let f' (n) (e : u.bare) := code n e.val
  obtain ⟨σ, hσ⟩ := eventual_choose (((code_inj (u.rename g).bare).and (code_inj u.bare)).mono
    (fun n h => extend_perm (f n) (f' n)
      (fun e b eq => Subtype.ext <| injOn_bare r e.property b.property
        (h.1 (renamed_mem r e.property) (renamed_mem r b.property) eq))
      (fun e b eq => Subtype.ext <| h.2 e.property b.property eq)))
  refine ⟨σ, hσ.mono (fun _ h e he => h.1 ⟨e, he⟩), fun w d d' => ?_⟩
  exact (hσ.and ((code_apart d).and (code_apart d'))).mono fun _ h e he =>
    h.1.2 _ (fun b => h.2.2 e he _ (renamed_mem r b.property)) (fun b => h.2.1 e he _ b.property)

lemma allocate (u : Pattern Unit) (n : ℕ) (h : ∀ c, 2^n ≤ (u.pool c).card) :
    ∃ a : Color → Word n → Edge,
      (∀ c w, a c w ∈ u.pool c) ∧
      ∀ c c' w w', a c w = a c' w' → w = w' := by
  let f (c) : Word n ↪ u.pool c :=
    Classical.choice (Function.Embedding.nonempty_of_card_le (by
      simpa [Word] using h c))
  have hc (c w) := (mem_pool.mp (f c w).property).2
  refine ⟨fun c w => (f c w).val, fun c w => (f c w).property, fun c c' w w' eq => ?_⟩
  dsimp only at eq
  obtain rfl : c = c' := by rw [← hc c w, eq, hc]
  exact (f c).injective (Subtype.ext eq)

end Slots

open Slots

/-- Construct asymptotic placement data. Symmetrize by all permutations
of the finite words coding edges to precision `n`. -/
public lemma exists_placements (B : ℕ → Pattern Unit)
    (h : ∀ n c, 2^n ≤ ((B n).pool c).card) : Nonempty (Placements B) := by
  let a (n) := (allocate (B n) n (h n)).choose
  have mem (n c w) : a n c w ∈ (B n).pool c := (allocate (B n) n (h n)).choose_spec.1 c w
  have inj (n c c' w w') : a n c w = a n c' w' → w = w' :=
    (allocate (B n) n (h n)).choose_spec.2 c c' w w'
  let d (n) (i : Perm (Word n)) (e : Edge) := a n e.a.color (i (code n e))
  refine ⟨{
    I n := Perm (Word n)
    f n i u := Slots.lift u (d n i)
    places u := (code_inj u.bare).mono fun n hcode i => lift_places
      (fun _ => mem n _ _)
      (fun _ he _ hf eq => hcode he hf (i.injective (inj n _ _ _ _ eq)))
    mono _ _ _ _ uv := lift_eqOn uv (fun _ _ => rfl)
    symmetry := ?_
  }⟩
  intro u g r
  obtain ⟨t, ht, ht'⟩ := perm_rename r
  refine ⟨fun n => Equiv.mulRight (t n), ht.mono (fun n hn i => lift_rename r ?_),
    fun w wu wv => (ht' w wu wv).mono fun n hn i => lift_eqOn le_rfl ?_⟩
  · intro e he
    change a n _ (i (t n (code n (e.rename g)))) = a n _ _
    rw [hn e he, Edge.rename_color (r.mono (bare_scope he))]
  · intro e he
    change a n _ (i (t n (code n e))) = a n _ _
    rw [hn e he]

end Frame
end OAI.NumberTheory.BSD.C06
