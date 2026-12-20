module

public import OAI.NumberTheory.BSD.C06.Forge.Edge

/-!
# Patterns for frame labels

A finite collection of disjoint edges, each labeled by a letter.
This file is just the combinatorics of patterns, especially union
(on disjoint scopes), renaming axes, and relabeling by a map.
Operations on patterns are defined as total functions even when
additional hypotheses restrict their intended use.
-/

@[expose] public section
noncomputable section
open scoped Classical
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C06

namespace Edge

variable {e : Edge} {f g : Axis → Axis}

/-- Total version of `map`. -/
def rename (e : Edge) (f : Axis → Axis) : Edge :=
  if h : Renames e.scope f then e.map f h else e

lemma rename_eq_map (hf : Renames e.scope f) :
    e.rename f = e.map f hf := dite_eq_left hf

lemma scope_rename (hf : Renames e.scope f) :
    (e.rename f).scope = e.scope.image f := by rw [rename_eq_map hf, scope_map]

lemma rename_a (hf : Renames e.scope f) :
    (e.rename f).a = f e.a := by rw [rename_eq_map hf, map_a]

lemma rename_b (hf : Renames e.scope f) :
    (e.rename f).b = f e.b := by rw [rename_eq_map hf, map_b]

lemma rename_color (hf : Renames e.scope f) :
    (e.rename f).a.color = e.a.color := by rw [rename_a hf, hf.color e.a e.a_mem]

@[simp] lemma rename_id (e : Edge) : e.rename id = e := by
  rw [rename_eq_map (.id _)]
  rfl

lemma rename_congr (he : Set.EqOn f g e.scope) :
    e.rename f = e.rename g := by
  by_cases hf : Renames e.scope f
  · rw [rename_eq_map hf, rename_eq_map (hf.congr (fun _ hi => he hi))]
    exact Edge.ext (he e.a_mem) (he e.b_mem)
  have hg : ¬ Renames e.scope g := fun h => hf (h.congr (fun _ hi => (he hi).symm))
  simp [rename, hf, hg]

lemma rename_comp (hf : Renames e.scope f) (hg : Renames (e.scope.image f) g) :
    e.rename (g ∘ f) = (e.rename f).rename g := by
  rw [rename_eq_map (hg.comp hf), rename_eq_map (e := e) hf,
    rename_eq_map (f := g) (by rwa [scope_map])]
  rfl

end Edge

/-- Finite set of letter-labeled edges, with scopes pairwise disjoint. -/
structure Pattern (σ : Type) where
  edges : Finset (Edge × σ)
  apart : Set.Pairwise (edges : Set (Edge × σ)) (fun a b => Disjoint a.1.scope b.1.scope)

namespace Pattern

variable {σ τ υ : Type} {u v w : Pattern σ} {a b : Edge × σ} {e : Edge}
variable {f g : Axis → Axis}

instance : Membership (Edge × σ) (Pattern σ) := ⟨fun u a => a ∈ u.edges⟩

@[simp] lemma mem_edges : a ∈ u.edges ↔ a ∈ u := Iff.rfl

lemma edges_injective : Function.Injective (edges (σ := σ)) := by
  rintro ⟨_, _⟩ ⟨_, _⟩ rfl
  rfl

@[ext] lemma ext (h : ∀ a, a ∈ u ↔ a ∈ v) : u = v :=
  edges_injective (Finset.ext h)

instance : PartialOrder (Pattern σ) := PartialOrder.lift edges edges_injective

lemma le_def : u ≤ v ↔ ∀ ⦃a⦄, a ∈ u → a ∈ v := Iff.rfl
lemma le_iff : u ≤ v ↔ u.edges ⊆ v.edges := Iff.rfl

lemma apart_of_mem (ha : a ∈ u) (hb : b ∈ u) (ne : a ≠ b) :
    Disjoint a.1.scope b.1.scope := u.apart ha hb ne

lemma eq_of_common (ha : a ∈ u) (hb : b ∈ u) {x : Axis}
    (h : x ∈ a.1.scope) (k : x ∈ b.1.scope) : a = b := by
  by_contra ne
  exact Finset.disjoint_left.mp (apart_of_mem ha hb ne) h k

lemma edge_inj (u : Pattern σ) : Set.InjOn Prod.fst (u.edges : Set (Edge × σ)) := by
  intro a ha b hb he
  apply eq_of_common (u := u) ha hb a.1.a_mem
  rw [he]; exact b.1.a_mem

/-- Axes involved in `u`. -/
def scope (u : Pattern σ) : Scope := u.edges.biUnion fun a => a.1.scope

lemma mem_scope {x : Axis} : x ∈ u.scope ↔ ∃ a ∈ u, x ∈ a.1.scope := Finset.mem_biUnion

lemma scope_sub (ha : a ∈ u) : a.1.scope ⊆ u.scope :=
  fun _ hx => mem_scope.mpr ⟨a, ha, hx⟩

lemma allDiv (u : Pattern σ) : AllDiv u.scope := by
  intro x hx
  obtain ⟨a, _, he⟩ := mem_scope.mp hx
  exact a.1.allDiv he

lemma scope_mono (h : u ≤ v) : u.scope ⊆ v.scope := by
  intro x hx
  obtain ⟨a, ha, he⟩ := mem_scope.mp hx
  exact scope_sub (h ha) he

lemma disjoint_edges (d : Disjoint u.scope v.scope) :
    Disjoint u.edges v.edges :=
  Finset.disjoint_left.mpr fun a ha hb =>
    Finset.disjoint_left.mp d (scope_sub ha a.1.a_mem) (scope_sub hb a.1.a_mem)

instance : EmptyCollection (Pattern σ) := ⟨⟨∅, by simp⟩⟩

@[simp] lemma edges_empty : (∅ : Pattern σ).edges = ∅ := rfl
@[simp] lemma scope_empty : (∅ : Pattern σ).scope = ∅ := by simp [scope]
@[simp] lemma notMem_empty (a : Edge × σ) : a ∉ (∅ : Pattern σ) := Finset.notMem_empty a
lemma empty_le (u : Pattern σ) : ∅ ≤ u := Finset.empty_subset _

/-- One labeled edge. -/
def single (e : Edge) (i : σ) : Pattern σ := ⟨{(e, i)}, by simp⟩

@[simp] lemma edges_single (e : Edge) (i : σ) :
    (single e i).edges = {(e, i)} := rfl
@[simp] lemma mem_single {i : σ} : a ∈ single e i ↔ a = (e, i) := Finset.mem_singleton
@[simp] lemma single_le {i : σ} : single e i ≤ u ↔ (e, i) ∈ u := Finset.singleton_subset_iff
@[simp] lemma scope_single (e : Edge) (i : σ) :
    (single e i).scope = e.scope := by simp [scope]

/-- Disjoint union, padded by ∅ in the undefined case. -/
def union (u v : Pattern σ) : Pattern σ :=
  if d : Disjoint u.scope v.scope then
    ⟨u.edges ∪ v.edges, by
      rw [Finset.coe_union, Set.pairwise_union]
      refine ⟨u.apart, v.apart, fun a ha b hb _ => ?_⟩
      have h := d.mono (scope_sub ha) (scope_sub hb)
      exact ⟨h, h.symm⟩⟩
  else ∅

instance : Union (Pattern σ) := ⟨union⟩

lemma union_of_not_disjoint (d : ¬ Disjoint u.scope v.scope) : u ∪ v = ∅ := dite_eq_right d

lemma mem_union (d : Disjoint u.scope v.scope) :
    a ∈ u ∪ v ↔ a ∈ u ∨ a ∈ v := by
  change a ∈ union u v ↔ _
  rw [union, dite_eq_left d]
  exact Finset.mem_union

lemma edges_union [DecidableEq σ] (d : Disjoint u.scope v.scope) :
    (u ∪ v).edges = u.edges ∪ v.edges :=
  Finset.ext fun _ => by rw [mem_edges, mem_union d, Finset.mem_union]; rfl

lemma scope_union (d : Disjoint u.scope v.scope) :
    (u ∪ v).scope = u.scope ∪ v.scope := by rw [scope, edges_union d, Finset.union_biUnion]; rfl

lemma scope_union_subset (u v : Pattern σ) : (u ∪ v).scope ⊆ u.scope ∪ v.scope := by
  by_cases d : Disjoint u.scope v.scope
  · exact (scope_union d).subset
  · simp [union_of_not_disjoint d]

lemma le_union_left (d : Disjoint u.scope v.scope) : u ≤ u ∪ v :=
  fun _ ha => (mem_union d).mpr (.inl ha)

lemma le_union_right (d : Disjoint u.scope v.scope) : v ≤ u ∪ v :=
  fun _ ha => (mem_union d).mpr (.inr ha)

lemma union_le (h : u ≤ w) (k : v ≤ w) : u ∪ v ≤ w := by
  by_cases d : Disjoint u.scope v.scope
  · exact fun _ ha => ((mem_union d).mp ha).elim (fun x => h x) (fun x => k x)
  · rw [union_of_not_disjoint d]; exact empty_le w

lemma disjoint_union_left {I : Scope}
    (h : Disjoint u.scope I) (k : Disjoint v.scope I) :
    Disjoint (u ∪ v).scope I :=
  (Finset.disjoint_union_left.mpr ⟨h, k⟩).mono_left (scope_union_subset ..)

lemma disjoint_union_right {I : Scope}
    (h : Disjoint I u.scope) (k : Disjoint I v.scope) :
    Disjoint I (u ∪ v).scope := (disjoint_union_left h.symm k.symm).symm

lemma union_comm (u v : Pattern σ) : u ∪ v = v ∪ u := by
  by_cases d : Disjoint u.scope v.scope
  · exact ext fun _ => by rw [mem_union d, mem_union d.symm, or_comm]
  · rw [union_of_not_disjoint d, union_of_not_disjoint (fun hd => d hd.symm)]

lemma union_assoc (h : Disjoint u.scope v.scope) (q : Disjoint u.scope w.scope)
    (k : Disjoint v.scope w.scope) :
    u ∪ v ∪ w = u ∪ (v ∪ w) :=
  ext fun _ => by
    rw [mem_union (disjoint_union_left q k), mem_union h,
      mem_union (disjoint_union_right h q), mem_union k, or_assoc]

@[simp] lemma union_empty (u : Pattern σ) : u ∪ ∅ = u :=
  ext fun _ => by rw [mem_union (by simp)]; simp

@[simp] lemma empty_union (u : Pattern σ) : ∅ ∪ u = u := by rw [union_comm, union_empty]

/-- Relabel the edges by mapping the letters (scopes unchanged). -/
def map (u : Pattern σ) (k : σ → τ) : Pattern τ :=
  ⟨u.edges.image (fun a => (a.1, k a.2)), by
    intro a ha b hb ne
    obtain ⟨a, ha', rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b, hb', rfl⟩ := Finset.mem_image.mp hb
    exact apart_of_mem (a := a) (b := b) ha' hb' (by rintro rfl; exact ne rfl)⟩

lemma mem_map {k : σ → τ} {x : Edge × τ} :
    x ∈ u.map k ↔ ∃ a ∈ u, (a.1, k a.2) = x := Finset.mem_image

lemma edges_map [DecidableEq τ] (u : Pattern σ) (k : σ → τ) :
    (u.map k).edges = u.edges.image (fun a => (a.1, k a.2)) :=
  Finset.ext fun _ => mem_map.trans Finset.mem_image.symm

@[simp] lemma scope_map (u : Pattern σ) (k : σ → τ) :
    (u.map k).scope = u.scope := by rw [scope, edges_map, Finset.image_biUnion]; rfl

@[simp] lemma map_empty (k : σ → τ) :
    (∅ : Pattern σ).map k = ∅ := edges_injective (by simp [edges_map])

@[simp] lemma map_single (k : σ → τ) (e : Edge) (i : σ) :
    (single e i).map k = single e (k i) := edges_injective (by simp [edges_map])

@[simp] lemma map_id (u : Pattern σ) : u.map id = u :=
  edges_injective (by rw [edges_map]; exact Finset.image_id)

lemma map_comp (u : Pattern σ) (k : σ → τ) (l : τ → υ) :
    u.map (l ∘ k) = (u.map k).map l :=
  edges_injective (by rw [edges_map, edges_map, edges_map, Finset.image_image]; rfl)

lemma map_mono (k : σ → τ) (h : u ≤ v) : u.map k ≤ v.map k := by
  rw [le_iff, edges_map, edges_map]
  exact Finset.image_subset_image h

lemma map_injOn (u : Pattern σ) (k : σ → τ) :
    Set.InjOn (fun a => (a.1, k a.2)) (u.edges : Set (Edge × σ)) :=
  fun _ ha _ hb he => u.edge_inj ha hb (Prod.mk.inj he).1

@[simp] lemma map_union (k : σ → τ) (u v : Pattern σ) :
    (u ∪ v).map k = u.map k ∪ v.map k := by
  by_cases d : Disjoint u.scope v.scope
  · exact edges_injective (by
      rw [edges_map, edges_union d, edges_union (by simpa using d),
        edges_map, edges_map, Finset.image_union])
  · rw [union_of_not_disjoint d, union_of_not_disjoint (by simpa using d), map_empty]

/-- Apply an axis renaming. -/
def rename (u : Pattern σ) (f : Axis → Axis) : Pattern σ :=
  if hf : Renames u.scope f then
    ⟨u.edges.image (fun a => (a.1.rename f, a.2)), by
      intro a ha b hb ne
      obtain ⟨a, ha', rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨b, hb', rfl⟩ := Finset.mem_image.mp hb
      have hua := scope_sub ha'
      have hub := scope_sub hb'
      dsimp only
      rw [Edge.scope_rename (hf.mono hua), Edge.scope_rename (hf.mono hub)]
      exact (hf.mono (Finset.union_subset hua hub)).maps_disjoint
        (apart_of_mem ha' hb' (by rintro rfl; exact ne rfl))⟩
  else ∅

lemma rename_of_not (hf : ¬ Renames u.scope f) : u.rename f = ∅ := dite_eq_right hf

lemma mem_rename (hf : Renames u.scope f) :
    b ∈ u.rename f ↔ ∃ a ∈ u, (a.1.rename f, a.2) = b := by
  rw [rename, dite_eq_left hf]
  exact Finset.mem_image

lemma edges_rename [DecidableEq σ] (hf : Renames u.scope f) :
    (u.rename f).edges = u.edges.image (fun a => (a.1.rename f, a.2)) :=
  Finset.ext fun _ => (mem_rename hf).trans Finset.mem_image.symm

lemma scope_rename (hf : Renames u.scope f) :
    (u.rename f).scope = u.scope.image f := by
  rw [scope, edges_rename hf, Finset.image_biUnion, scope, Finset.biUnion_image]
  exact Finset.biUnion_congr rfl (fun a ha => Edge.scope_rename (hf.mono (scope_sub ha)))

@[simp] lemma rename_empty (f : Axis → Axis) : (∅ : Pattern σ).rename f = ∅ := by
  by_cases hf : Renames (∅ : Pattern σ).scope f
  · exact edges_injective (by rw [edges_rename hf]; simp)
  · exact rename_of_not hf

lemma rename_single (hf : Renames e.scope f) (i : σ) :
    (single e i).rename f = single (e.map f hf) i :=
  edges_injective (by
    rw [edges_rename (by rwa [scope_single])]
    simp [Edge.rename_eq_map hf])

@[simp] lemma rename_id (u : Pattern σ) : u.rename id = u :=
  edges_injective (by rw [edges_rename (.id _)]; simp)

lemma rename_congr (he : Set.EqOn f g u.scope) : u.rename f = u.rename g := by
  by_cases hf : Renames u.scope f
  · have hg := hf.congr (fun _ hi => he hi)
    apply edges_injective
    rw [edges_rename hf, edges_rename hg]
    exact Finset.image_congr (fun _ ha =>
      Prod.ext (Edge.rename_congr (he.mono (scope_sub ha))) rfl)
  · have hg : ¬ Renames u.scope g := fun h => hf (h.congr (fun _ hi => he.symm hi))
    rw [rename_of_not hf, rename_of_not hg]

lemma rename_comp (hf : Renames u.scope f) (hg : Renames (u.scope.image f) g) :
    u.rename (g ∘ f) = (u.rename f).rename g := by
  apply edges_injective
  rw [edges_rename (hg.comp hf), edges_rename (by rwa [scope_rename hf]), edges_rename hf,
    Finset.image_image]
  refine Finset.image_congr (fun a ha => ?_)
  have hs := scope_sub ha
  exact Prod.ext (Edge.rename_comp (hf.mono hs) (hg.mono (Finset.image_subset_image hs))) rfl

lemma rename_union (d : Disjoint u.scope v.scope) (hf : Renames (u.scope ∪ v.scope) f) :
    (u ∪ v).rename f = u.rename f ∪ v.rename f := by
  have hu := hf.mono Finset.subset_union_left
  have hv := hf.mono Finset.subset_union_right
  have d' : Disjoint (u.rename f).scope (v.rename f).scope := by
    rw [scope_rename hu, scope_rename hv]; exact hf.maps_disjoint d
  apply edges_injective
  rw [edges_union d', edges_rename hu, edges_rename hv,
    edges_rename (hf.mono (scope_union_subset u v)), edges_union d, Finset.image_union]

lemma rename_mono (h : u ≤ v) (hf : Renames v.scope f) :
    u.rename f ≤ v.rename f := by
  rw [le_iff, edges_rename (hf.mono (scope_mono h)), edges_rename hf]
  exact Finset.image_subset_image h

lemma rename_inv (hf : Renames u.scope f) :
    (u.rename f).rename (Function.invFunOn f u.scope) = u := by
  rw [← rename_comp hf hf.inv, rename_congr (g := id), rename_id]
  exact fun _ hi => hf.inj.leftInvOn_invFunOn hi

lemma map_rename (u : Pattern σ) (f : Axis → Axis) (k : σ → τ) :
    (u.rename f).map k = (u.map k).rename f := by
  by_cases hf : Renames u.scope f
  · apply edges_injective
    rw [edges_map, edges_rename hf, edges_rename (by rwa [scope_map]), edges_map,
      Finset.image_image, Finset.image_image]
    rfl
  · rw [rename_of_not hf, map_empty, rename_of_not (by rwa [scope_map])]

lemma rename_injOn (hf : Renames u.scope f) :
    Set.InjOn (fun a => (a.1.rename f, a.2)) (u.edges : Set (Edge × σ)) := by
  intro a ha b hb h
  have hh := congrArg Edge.a (Prod.mk.inj h).1
  rw [Edge.rename_a (hf.mono (scope_sub ha)), Edge.rename_a (hf.mono (scope_sub hb))] at hh
  have ha' := scope_sub ha a.1.a_mem
  have hb' := scope_sub hb b.1.a_mem
  exact eq_of_common ha hb a.1.a_mem (by rw [hf.inj ha' hb' hh]; exact b.1.a_mem)

/-- Keep just the edges satisfying a predicate. -/
def filter (u : Pattern σ) (p : Edge × σ → Prop) : Pattern σ where
  edges := u.edges.filter p
  apart := u.apart.mono (Finset.filter_subset ..)

@[simp] lemma mem_filter {p : Edge × σ → Prop} :
    a ∈ u.filter p ↔ a ∈ u ∧ p a := Finset.mem_filter

lemma filter_le (u : Pattern σ) (p : Edge × σ → Prop) : u.filter p ≤ u :=
  Finset.filter_subset ..

instance : SDiff (Pattern σ) := ⟨fun u v => u.filter fun a => a ∉ v⟩

@[simp] lemma mem_sdiff : a ∈ u \ v ↔ a ∈ u ∧ a ∉ v := mem_filter

lemma sdiff_le (u v : Pattern σ) : u \ v ≤ u := filter_le ..

lemma disjoint_iff (h : u ≤ w) (k : v ≤ w) :
    Disjoint u.scope v.scope ↔ Disjoint u.edges v.edges := by
  refine ⟨disjoint_edges, fun d => Finset.disjoint_left.mpr fun _ hxu hxv => ?_⟩
  obtain ⟨a, ha, hua⟩ := mem_scope.mp hxu
  obtain ⟨b, hb, hvb⟩ := mem_scope.mp hxv
  obtain rfl := eq_of_common (h ha) (k hb) hua hvb
  exact Finset.disjoint_left.mp d ha hb

lemma disjoint_sdiff (h : u ≤ v) :
    Disjoint u.scope (v \ u).scope := by
  rw [disjoint_iff h (sdiff_le v u)]
  exact Finset.disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp hb).2 ha

lemma union_sdiff (h : u ≤ v) : u ∪ (v \ u) = v :=
  le_antisymm (union_le h (sdiff_le ..)) fun a ha => (mem_union (disjoint_sdiff h)).mpr (by
    by_cases hx : a ∈ u
    · exact .inl hx
    · exact .inr (mem_sdiff.mpr ⟨ha, hx⟩))

lemma scope_sdiff (h : u ≤ v) : (v \ u).scope = v.scope \ u.scope := by
  have d := disjoint_sdiff h
  conv => rhs; lhs; rw [← union_sdiff h, scope_union d]
  ext x
  rw [Finset.mem_sdiff, Finset.mem_union]
  exact ⟨fun hx => ⟨.inr hx, Finset.disjoint_left.mp d.symm hx⟩, fun h => h.1.resolve_left h.2⟩

lemma union_sdiff_eq (d : Disjoint u.scope v.scope) : (u ∪ v) \ u = v := by
  ext a
  rw [mem_sdiff, mem_union d]
  exact ⟨fun h => h.1.resolve_left h.2,
    fun ha => ⟨.inr ha, Finset.disjoint_left.mp (disjoint_edges d.symm) ha⟩⟩

lemma card_union (d : Disjoint u.scope v.scope) :
    (u ∪ v).edges.card = u.edges.card + v.edges.card := by
  rw [edges_union d, Finset.card_union_of_disjoint (disjoint_edges d)]

@[simp] lemma card_map (u : Pattern σ) (k : σ → τ) :
    (u.map k).edges.card = u.edges.card := by
  rw [edges_map, Finset.card_image_of_injOn (map_injOn ..)]

lemma card_rename (hf : Renames u.scope f) :
    (u.rename f).edges.card = u.edges.card := by
  rw [edges_rename hf, Finset.card_image_of_injOn (rename_injOn hf)]

@[elab_as_elim] lemma induction {p : Pattern σ → Prop} (empty : p ∅)
    (step : ∀ e i u, Disjoint e.scope u.scope → p u → p (single e i ∪ u))
    (u : Pattern σ) : p u := by
  refine (measure (fun v : Pattern σ => v.edges.card)).wf.induction u ?_
  intro v ih
  rcases v.edges.eq_empty_or_nonempty with hv | hv
  · exact (edges_injective (show v.edges = (∅ : Pattern σ).edges from hv)).symm ▸ empty
  obtain ⟨⟨e, i⟩, ha⟩ := hv
  have h : single e i ≤ v := single_le.mpr ha
  have d := disjoint_sdiff h
  rw [← union_sdiff h]
  refine step _ _ _ (by simpa using d) (ih _ ?_)
  change (v \ single e i).edges.card < v.edges.card
  conv => rhs; rw [← union_sdiff h, card_union d]
  simp

/-- Representatives up to axis renaming, indexed by lists (a countable
family for finite letter type). -/
def representative : List (Color × σ) → Pattern σ
  | [] => ∅
  | (c, i) :: l =>
    let u := representative l
    single (Edge.fresh c u.scope).choose i ∪ u

lemma exists_rename_representative (u : Pattern σ) :
    ∃ l f, Renames u.scope f ∧ u.rename f = representative l := by
  induction u using induction with
  | empty => exact ⟨[], id, .id _, by simp [representative]⟩
  | step e i u d ih =>
    obtain ⟨l, f, hf, huf⟩ := ih
    let c := e.a.color
    let b := (Edge.fresh c (representative l).scope).choose
    have hs : b.a.color = c ∧ Disjoint b.scope (representative l).scope :=
      (Edge.fresh ..).choose_spec
    obtain ⟨g, hg, hbg⟩ := e.exists_map b hs.1.symm
    have dj : Disjoint (e.scope.image g) (u.scope.image f) := by
      rw [← e.scope_map hg, hbg, ← scope_rename hf, huf]
      exact hs.2
    obtain ⟨k, hk, hkg, hkf⟩ := Renames.amalgamate d hg hf dj
    have dj0 : Disjoint (single e i).scope u.scope := by rwa [scope_single]
    refine ⟨(c, i) :: l, k, by rwa [scope_union dj0, scope_single], ?_⟩
    rw [rename_union dj0 (by rwa [scope_single]),
      rename_congr (g := g) (by rwa [scope_single]), rename_congr hkf,
      rename_single hg, hbg, huf, representative]

end Pattern
end OAI.NumberTheory.BSD.C06
