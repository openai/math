module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Events.AE

/-!
# Local reasoning for events

A `Piece X` is a measurable set `p.s` with a point `p.x` of it.

`∀ᶠ p in E.localFilter, P p` (“piecewise”, “locally”) means that there is a countable
measurable a.e. cover such that P holds whenever `p.s` is contained in one member. The filter
interface automates finite common refinements: just use `filter_upwards`.

* `local_of_ae`: a.e. implies locally on all of `p.s`.
* `local_cover`: locally `p.s` is contained in a member of a specified countable cover.
* `local_decides`: locally `p.s` is either inside or outside a specified measurable set.
* For countably additive events, `eq_of_local`: to prove `a = b` in the ring, prove
  `a * E p.s = b * E p.s` locally.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set Filter Topology

namespace BSD.SharedCat.Events

variable {X Y Z : Type*} {m : MeasurableSpace X} [MeasurableSpace Y] [MeasurableSpace Z]
variable {R S T : Type*} [Ring R] [Ring S] [Ring T]
variable (E : Events X R) {s t : Set X}


/-- A pointed measurable set. -/
structure Piece (X : Type*) [MeasurableSpace X] where
  s : Set X
  x : X
  meas : MeasurableSet s
  mem : x ∈ s

/-- Filter of pieces subordinate to countable measurable a.e. covers. -/
def localFilter : Filter (Piece X) where
  sets := {P | ∃ s : ℕ → Set X, (∀ i, MeasurableSet (s i)) ∧ (⋃ i, s i) ∈ E.ae ∧
    ∀ i p, p.s ⊆ s i → p ∈ P}
  univ_sets := ⟨fun _ => Set.univ, fun _ => .univ, by rw [iUnion_const]; exact univ_mem, fun _ _ _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨s, hs, hu, hp⟩ h
    exact ⟨s, hs, hu, fun i p ht => h (hp i p ht)⟩
  inter_sets := by
    rintro _ _ ⟨s, hs, hu, hp⟩ ⟨t, ht, hv, hq⟩
    obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ × ℕ)
    refine ⟨fun i => s (f i).1 ∩ t (f i).2, fun i => (hs _).inter (ht _), ?_, fun i p h =>
      ⟨hp _ p (h.trans inter_subset_left), hq _ p (h.trans inter_subset_right)⟩⟩
    apply mem_of_superset (inter_mem hu hv)
    rintro x ⟨hsx, htx⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hsx
    obtain ⟨j, hj⟩ := mem_iUnion.mp htx
    obtain ⟨k, hk⟩ := hf (i,j)
    exact mem_iUnion.mpr ⟨k, by rw [hk]; exact ⟨hi,hj⟩⟩

variable {P : Piece X → Prop}

theorem eventually_local_iff :
    (∀ᶠ p in E.localFilter, P p) ↔
      ∃ s : ℕ → Set X, (∀ i, MeasurableSet (s i)) ∧ (⋃ i, s i) ∈ E.ae ∧
        ∀ i p, p.s ⊆ s i → P p :=
  Iff.rfl

variable {ι : Type*} [Countable ι]

theorem eventually_local {s : ι → Set X}
    (hs : ∀ i, MeasurableSet (s i)) (hu : (⋃ i, s i) ∈ E.ae)
    (hp : ∀ i p, p.s ⊆ s i → P p) : ∀ᶠ p in E.localFilter, P p := by
  cases isEmpty_or_nonempty ι
  · rw [iUnion_of_empty] at hu
    exact ⟨fun _ => ∅, fun _ => .empty, by rwa [iUnion_const],
      fun _ p h => (h p.mem).elim⟩
  · obtain ⟨f, hf⟩ := exists_surjective_nat ι
    exact ⟨fun i => s (f i), fun i => hs _, by rwa [hf.iUnion_comp], fun i => hp _⟩

theorem local_cover {s : ι → Set X}
    (hs : ∀ i, MeasurableSet (s i)) (hu : (⋃ i, s i) ∈ E.ae) :
    ∀ᶠ p in E.localFilter, ∃ i, p.s ⊆ s i :=
  E.eventually_local hs hu fun i _ h => ⟨i,h⟩

theorem local_decides (hs : MeasurableSet s) :
    ∀ᶠ p in E.localFilter, p.s ⊆ s ∨ p.s ⊆ sᶜ := by
  let t : Bool → Set X | false => s | true => sᶜ
  have hu : (⋃ i, t i) = Set.univ := by ext; simp [t, em]
  refine E.eventually_local (s := t) ?_ (hu.symm ▸ univ_mem) ?_
  · rintro (_|_)
    · exact hs
    · exact hs.compl
  · rintro (_|_) _ h
    · exact .inl h
    · exact .inr h

theorem local_of_ae {Q : X → Prop} (h : ∀ᶠ x in E.ae, Q x) :
    ∀ᶠ p in E.localFilter, ∀ x ∈ p.s, Q x := by
  obtain ⟨s, hs, he, hq⟩ := h
  exact ⟨fun _ => s, fun _ => hs, by rw [iUnion_const]; exact (E.mem_ae_iff hs).mpr he,
    fun _ _ h _ hx => hq (h hx)⟩

theorem local_x_iff {Q : X → Prop} :
    (∀ᶠ p in E.localFilter, Q p.x) ↔ ∀ᶠ x in E.ae, Q x := by
  constructor
  · rintro ⟨s, hs, hu, h⟩
    filter_upwards [hu] with x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact h i ⟨_, x, hs i, hi⟩ Subset.rfl
  · intro h
    filter_upwards [E.local_of_ae h] with p hp
    exact hp _ p.mem

theorem local_refine (h : ∀ᶠ p in E.localFilter, P p) :
    ∀ᶠ p in E.localFilter, ∀ q, q.s ⊆ p.s → P q := by
  obtain ⟨s, hs, hu, hp⟩ := h
  exact ⟨s, hs, hu, fun i _ hi _ hq => hp i _ (hq.trans hi)⟩

theorem localFilter_mono {F : Events X S} (h : F.ae ≤ E.ae) :
    F.localFilter ≤ E.localFilter := by
  rintro _ ⟨s, hs, hu, hp⟩
  exact ⟨s, hs, h hu, hp⟩

theorem local_map_le (φ : R →+* S) : (E.map φ).localFilter ≤ E.localFilter :=
  E.localFilter_mono (E.ae_map_le φ)

instance [Nontrivial R] : NeBot E.localFilter := by
  have he : Filter.map Piece.x E.localFilter = E.ae := Filter.ext fun _ => E.local_x_iff
  exact (map_neBot_iff Piece.x).mp (he.symm ▸ inferInstance)

theorem local_push {P : Piece Y → Prop} {f : X → Y} {hf : Measurable f}
    (h : ∀ᶠ p in (E.push f hf).localFilter, P p) :
    ∀ᶠ p in E.localFilter, ∃ q, P q ∧ q.x = f p.x ∧ MapsTo f p.s q.s := by
  obtain ⟨s, hs, hu, hp⟩ := h
  refine ⟨_, fun i => hf (hs i), ?_, fun i p hi => ?_⟩
  · rw [← preimage_iUnion]
    exact E.tendsto_push_ae hf hu
  · exact ⟨⟨_, _, hs i, hi p.mem⟩, hp i _ Subset.rfl, rfl, hi⟩

namespace IsCountablyAdditive

variable [TopologicalSpace R] [T2Space R] {E}

/-- Glue local predicates over a countable measurable a.e. cover. -/
theorem local_glue (hE : E.IsCountablyAdditive) {s : ι → Set X}
    (hs : ∀ i, MeasurableSet (s i)) (hu : (⋃ i, s i) ∈ E.ae)
    (h : ∀ i, ∀ᶠ p in E.localFilter, p.s ⊆ s i → P p) :
    ∀ᶠ p in E.localFilter, P p := by
  have := hE.countableInterFilter
  choose t ht hv hp using fun i => E.eventually_local_iff.mp (h i)

  refine E.eventually_local (fun j : ι × ℕ => (hs j.1).inter (ht j.1 j.2)) ?_ ?_
  · have ha : ∀ᶠ x in E.ae, ∀ i, x ∈ ⋃ n, t i n := eventually_countable_forall.mpr hv
    apply mem_of_superset (inter_mem hu ha)
    rintro x ⟨hx, hx'⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp (hx' i)
    exact mem_iUnion.mpr ⟨(i, n), hi, hn⟩
  · exact fun _ _ h => hp _ _ _ (h.trans inter_subset_right) (h.trans inter_subset_left)

variable [SeparatelyContinuousMul R] {a b : R}

theorem eq_of_local (hE : E.IsCountablyAdditive)
    (h : ∀ᶠ p in E.localFilter, a * E p.s = b * E p.s) : a = b := by
  obtain ⟨s, hs, hu, hp⟩ := h
  refine hE.eq_of_ae_cover hs hu fun i => ?_
  rcases (s i).eq_empty_or_nonempty with he | ⟨x, hx⟩
  · simp [he]
  · exact hp i ⟨_, x, hs i, hx⟩ Subset.rfl

theorem mul_eq_of_local (hE : E.IsCountablyAdditive) (hs : MeasurableSet s)
    (h : ∀ᶠ p in E.localFilter, p.s ⊆ s → a * E p.s = b * E p.s) :
    a * E s = b * E s := by
  apply hE.eq_of_local
  filter_upwards [h, E.local_decides hs] with p hp hdec
  rw [mul_assoc, mul_assoc]
  rcases hdec with hsub|hsub
  · rw [E.mul_of_subset' hsub hs, hp hsub]
  · rw [E.mul_of_disjoint (disjoint_compl_right.mono_right hsub), mul_zero, mul_zero]

end IsCountablyAdditive

end BSD.SharedCat.Events

end OAI.NumberTheory.BirchSwinnertonDyer
