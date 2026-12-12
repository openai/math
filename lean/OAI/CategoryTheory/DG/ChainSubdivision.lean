import OAI.CategoryTheory.DG.SplitRestriction

/-!
Nonempty chains and injective face maps form a subdivision with a last-vertex functor.
-/

/-!
## Subdivision for sparse presentations

A category of nonempty strings, with arrows injective face maps, and a last vertex
projection.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

section
open _root_.CategoryTheory Category Functor

universe v u

namespace SimplexChain

structure Shape where
  ι : Type
  [order : LinearOrder ι]
  [top : OrderTop ι]

attribute [instance] Shape.order Shape.top

abbrev one : Shape := ⟨Unit⟩

abbrev withTop (s : Shape) : Shape := ⟨WithTop s.ι⟩

abbrev shape : ℕ → Shape :=
  Nat.rec one (fun _ => withTop)

abbrev Index (n : ℕ) := (shape n).ι

end SimplexChain
open SimplexChain

structure SimplexChain (J : Type u) [Category.{v} J] where
  len : ℕ
  vertex : Index len → J
  edge {i j : Index len} (h : i ≤ j) : vertex i ⟶ vertex j
  edge_id (i : Index len) : edge (le_refl i) = 𝟙 _
  edge_comp {i j k : Index len} (h : i ≤ j) (h' : j ≤ k) :
    edge h ≫ edge h' = edge (h.trans h')

namespace SimplexChain

variable {J : Type u} [Category.{v} J] {x y z : SimplexChain J}

structure Hom (x y : SimplexChain J) where
  map : Index x.len → Index y.len
  strict : StrictMono map
  eq (i : Index x.len) : x.vertex i = y.vertex (map i)
  natural {i j : Index x.len} (h : i ≤ j) :
    x.edge h ≫ eqToHom (eq j) = eqToHom (eq i) ≫ y.edge (strict.monotone h)

attribute [reassoc] Hom.natural

private lemma hom_ext_aux {f g : Hom x y} (h : f.map = g.map) : f = g := by
  cases f; cases g; cases h; rfl

instance : Category.{0} (SimplexChain J) where
  Hom := Hom
  id x := {
    map i := i
    strict := strictMono_id
    eq _ := rfl
    natural _ := by simp }
  comp f g := {
    map i := g.map (f.map i)
    strict := g.strict.comp f.strict
    eq i := (f.eq i).trans (g.eq _)
    natural {i j} h := by
      rw [← eqToHom_trans (f.eq j) (g.eq _), f.natural_assoc, g.natural,
        eqToHom_trans_assoc] }
  id_comp _ := hom_ext_aux rfl
  comp_id _ := hom_ext_aux rfl
  assoc _ _ _ := hom_ext_aux rfl

lemma hom_ext {f g : x ⟶ y} (h : ∀ i, f.map i = g.map i) : f = g :=
  hom_ext_aux (funext h)

instance mono (f : x ⟶ y) : Mono f where
  right_cancellation _ _ h := hom_ext (fun i => f.strict.injective
    (congrArg (fun g => g.map i) h))

abbrev endObj (x : SimplexChain J) := x.vertex ⊤

def tail (x : SimplexChain J) (i : Index x.len) : x.vertex i ⟶ x.endObj :=
  x.edge le_top

def endMap (f : x ⟶ y) : x.endObj ⟶ y.endObj :=
  eqToHom (f.eq ⊤) ≫ y.tail (f.map ⊤)

@[reassoc]
lemma tail_endMap (f : x ⟶ y) (i : Index x.len) :
    x.tail i ≫ endMap f = eqToHom (f.eq i) ≫ y.tail (f.map i) := by
  unfold endMap tail
  erw [f.natural_assoc, edge_comp]

/-- Last vertex projection. -/
def last (J : Type u) [Category.{v} J] : SimplexChain J ⥤ J where
  obj := endObj
  map := endMap
  map_id x := by
    unfold endMap tail
    change eqToHom (Eq.refl (x.vertex ⊤)) ≫ x.edge (le_refl ⊤) = _
    erw [edge_id, eqToHom_refl, comp_id]
  map_comp f g := by
    rw [endMap, endMap, assoc, tail_endMap, eqToHom_trans_assoc]
    rfl

private lemma prefix_index (n : ℕ) (p : Index n → Prop)
    (mono : ∀ {i j}, i ≤ j → p j → p i)
    (h : ∃ i, p i) :
    ∃ (m : ℕ) (q : Index m → Index n), StrictMono q ∧ p (q ⊤) ∧
      ∀ i, p i → ∃ j, q j = i := by
  induction n with
  | zero =>
    obtain ⟨⟨⟩, h⟩ := h
    exact ⟨0, id, strictMono_id, h, fun i _ => ⟨i, rfl⟩⟩
  | succ n ih =>
    by_cases ht : p ⊤
    · exact ⟨_, id, strictMono_id, ht, fun i _ => ⟨i, rfl⟩⟩
    change WithTop (Index n) → Prop at p
    obtain ⟨m, q, hq, pq, w⟩ := ih (fun i => p i)
      (fun h => mono (WithTop.coe_le_coe.mpr h))
      (WithTop.exists.mp h |>.resolve_left ht)
    refine ⟨m, fun i => (q i : WithTop (Index n)), fun _ _ a => WithTop.coe_lt_coe.mpr (hq a),
      pq, ?_⟩
    change ∀ i : WithTop (Index n), p i → _
    intro i
    induction i with
    | top => exact fun hip => (ht hip).elim
    | coe i =>
      intro hi
      obtain ⟨j, rfl⟩ := w i hi
      exact ⟨j, rfl⟩

lemma prefix_exists (x : SimplexChain J) (p : Index x.len → Prop)
    (mono : ∀ {i j}, i ≤ j → p j → p i)
    (h : ∃ i, p i) :
    ∃ (y : SimplexChain J) (f : y ⟶ x), p (f.map ⊤) ∧
      ∀ z (g : z ⟶ x), p (g.map ⊤) → ∃ k : z ⟶ y, k ≫ f = g := by
  obtain ⟨m, q, hq, pq, w⟩ := prefix_index x.len p mono h
  let y : SimplexChain J := {
    len := m
    vertex i := x.vertex (q i)
    edge h := x.edge (hq.monotone h)
    edge_id _ := x.edge_id _
    edge_comp _ _ := x.edge_comp _ _ }
  let f : y ⟶ x := {
    map := q
    strict := hq
    eq _ := rfl
    natural _ := by
      simp only [y, eqToHom_refl, comp_id, id_comp] }
  refine ⟨y, f, pq, ?_⟩
  rintro z ⟨g, hg, eg, ng⟩ pg
  choose k hk using fun i => w (g i) (mono (hg.monotone le_top) pg)
  have : q ∘ k = g := funext hk
  subst g
  have h' : StrictMono k := fun _ _ hi => hq.lt_iff_lt.mp (hg hi)
  exact ⟨⟨k, h', eg, ng⟩, hom_ext (fun _ => rfl)⟩

/-! ## Appending a vertex -/

section
variable {b : J}

private abbrev snocVertex (x : SimplexChain J) (b : J) : WithTop (Index x.len) → J :=
  WithTop.recTopCoe b x.vertex

private def snocEdge (a : x.endObj ⟶ b) {i j : WithTop (Index x.len)} (h : i ≤ j) :
    snocVertex x b i ⟶ snocVertex x b j := by
  induction i with
  | top =>
    induction j with
    | top => exact 𝟙 _
    | coe _ => exact (WithTop.not_top_le_coe _ h).elim
  | coe i =>
    induction j with
    | top => exact x.tail i ≫ a
    | coe _ => exact x.edge (WithTop.coe_le_coe.mp h)

private lemma snocEdge_comp (a : x.endObj ⟶ b) {i j k : WithTop (Index x.len)}
    (h : i ≤ j) (h' : j ≤ k) :
    snocEdge a h ≫ snocEdge a h' = snocEdge a (h.trans h') := by
  induction j with
  | top =>
    induction k with
    | coe _ => exact (WithTop.not_top_le_coe _ h').elim
    | top => exact comp_id _
  | coe j =>
    induction i with
    | top => exact (WithTop.not_top_le_coe _ h).elim
    | coe i =>
      induction k with
      | top =>
        change x.edge (WithTop.coe_le_coe.mp h) ≫ x.edge (show j ≤ ⊤ from le_top) ≫ a = _
        rw [← assoc, x.edge_comp]
        rfl
      | coe k => exact x.edge_comp _ _

def snoc (x : SimplexChain J) (a : x.endObj ⟶ b) : SimplexChain J where
  len := x.len+1
  vertex := snocVertex x b
  edge h := snocEdge a h
  edge_id := WithTop.recTopCoe rfl (fun _ => x.edge_id _)
  edge_comp := snocEdge_comp a

def start (x : SimplexChain J) (a : x.endObj ⟶ b) : x ⟶ x.snoc a where
  map i := (i : WithTop (Index x.len))
  strict _ _ h := WithTop.coe_lt_coe.mpr h
  eq _ := rfl
  natural h := by
    change x.edge h ≫ 𝟙 _ = 𝟙 _ ≫ x.edge h
    rw [comp_id, id_comp]

lemma last_start (a : x.endObj ⟶ b) : (last J).map (x.start a) = a := by
  change 𝟙 _ ≫ x.edge (le_refl ⊤) ≫ a = a
  rw [id_comp, x.edge_id, id_comp]

/-- Append `b` to an arrow over `b`. -/
def snocMap {a : x.endObj ⟶ b} {a' : y.endObj ⟶ b}
    (f : x ⟶ y) (e : (last J).map f ≫ a' = a) :
    x.snoc a ⟶ y.snoc a' where
  map := WithTop.map f.map
  strict := f.strict.withTop_map
  eq := WithTop.recTopCoe rfl (fun _ => f.eq _)
  natural := by
    intro i j h

    change WithTop (Index x.len) at i j
    induction i with
    | top =>
      induction j with
      | top => rfl
      | coe _ => exact (WithTop.not_top_le_coe _ h).elim
    | coe i =>
      induction j with
      | top =>
        change (x.tail i ≫ a) ≫ 𝟙 _ = eqToHom (f.eq i) ≫ y.tail (f.map i) ≫ a'
        change endMap f ≫ a' = a at e
        rw [comp_id, ← e, tail_endMap_assoc]
      | coe _ => exact f.natural (WithTop.coe_le_coe.mp h)

variable {a : x.endObj ⟶ b} {a' : y.endObj ⟶ b} {a'' : z.endObj ⟶ b}

lemma last_snocMap (f : x ⟶ y) (e : (last J).map f ≫ a' = a) :
    (last J).map (snocMap f e) = 𝟙 b := id_comp (𝟙 b)

@[reassoc]
lemma start_snocMap (f : x ⟶ y) (e : (last J).map f ≫ a' = a) :
    x.start a ≫ snocMap f e = f ≫ y.start a' :=
  hom_ext (fun _ => rfl)

lemma snocMap_id (e : (last J).map (𝟙 x) ≫ a = a) : snocMap (𝟙 x) e = 𝟙 _ :=
  hom_ext (WithTop.recTopCoe rfl (fun _ => rfl))

@[reassoc]
lemma snocMap_comp (f : x ⟶ y) (g : y ⟶ z)
    (e : (last J).map f ≫ a' = a) (e' : (last J).map g ≫ a'' = a') :
    snocMap f e ≫ snocMap g e' = snocMap (a := a) (a' := a'') (f ≫ g)
      (by rw [map_comp, assoc, e', e]) :=
  hom_ext (WithTop.recTopCoe rfl (fun _ => rfl))

def single (b : J) : SimplexChain J where
  len := 0
  vertex _ := b
  edge _ := 𝟙 b
  edge_id _ := rfl
  edge_comp _ _ := id_comp _

def lastVertex (x : SimplexChain J) (a : x.endObj ⟶ b) : single b ⟶ x.snoc a where
  map _ := ⊤
  strict := by
    rintro ⟨⟩ ⟨⟩ e
    exact (lt_irrefl _ e).elim
  eq _ := rfl
  natural _ := rfl

lemma last_lastVertex (a : x.endObj ⟶ b) : (last J).map (x.lastVertex a) = 𝟙 b :=
  id_comp (𝟙 b)

@[reassoc]
lemma lastVertex_snocMap (f : x ⟶ y) (e : (last J).map f ≫ a' = a) :
    x.lastVertex a ≫ snocMap f e = y.lastVertex a' :=
  hom_ext (fun _ => rfl)

end

/-! ## Functoriality -/

universe v₂ v₃ u₂ u₃

variable {K : Type u₂} [Category.{v₂} K] (F : J ⥤ K)

def liftMap : SimplexChain J ⥤ SimplexChain K where
  obj x := {
    len := x.len
    vertex i := F.obj (x.vertex i)
    edge h := F.map (x.edge h)
    edge_id i := by rw [edge_id, F.map_id]
    edge_comp h h' := by rw [← F.map_comp, edge_comp] }
  map {x y} f := {
    map := f.map
    strict := f.strict
    eq i := congrArg F.obj (f.eq i)
    natural {i j} h := by
      change F.map (x.edge h) ≫ eqToHom (congrArg F.obj (f.eq j)) =
        eqToHom (congrArg F.obj (f.eq i)) ≫ F.map (y.edge _)
      rw [← eqToHom_map F (f.eq j), ← eqToHom_map F (f.eq i), ← F.map_comp,
        ← F.map_comp, f.natural] }
  map_id _ := hom_ext (fun _ => rfl)
  map_comp _ _ := hom_ext (fun _ => rfl)

lemma last_liftMap_map (f : x ⟶ y) :
    (last K).map ((liftMap F).map f) = F.map ((last J).map f) := by
  change _ = F.map (eqToHom (f.eq ⊤) ≫ y.tail (f.map ⊤))
  rw [F.map_comp, eqToHom_map]
  rfl

lemma liftMap_last : liftMap F ⋙ last K = last J ⋙ F :=
  Functor.hext (fun _ => rfl) (fun _ _ f => heq_of_eq (last_liftMap_map F f))

end SimplexChain
end

open _root_.CategoryTheory Category Functor

universe v u

universe v' u'

def HasUniversalLift {I : Type u} {J : Type u'} [Category.{v} I] [Category.{v'} J] (u : I ⥤ J) :
    Prop :=
  ∀ j, ∃ a : I, u.obj a = j ∧ ∀ i : I, Function.Bijective
    (fun f : i ⟶ a => u.map f)

variable {J : Type u} [Category.{v} J] [HasProjections J]

section
variable {I : Type u'} [Category.{v'} I] [HasProjections I] {u : I ⥤ J}

lemma PreservesSlots.pull_active (h : PreservesSlots u) {x y : I} {f : x ⟶ y}
    (hf : Active (u.map f)) : Active f :=
  fun i => (h.mem_live_map f i).mp (hf _)

lemma HasUniversalLift.activeCat (h : HasUniversalLift u) (t : PreservesSlots u) :
    HasUniversalLift t.toPreservesCuts.activeCat := by
  rintro ⟨j⟩
  obtain ⟨x, rfl, b⟩ := h j
  refine ⟨⟨x⟩, rfl, ?_⟩
  rintro ⟨i⟩
  constructor
  · intro f g e
    exact ActiveCat.Hom.ext ((b i).1 (congrArg ActiveCat.Hom.underlying e))
  · rintro ⟨g, hg⟩
    obtain ⟨f, rfl⟩ := (b i).2 g
    exact ⟨⟨f, t.pull_active hg⟩, ActiveCat.Hom.ext rfl⟩

end

section
variable {x y : J}

lemma ProjectionFrom.desc_live (p : ProjectionFrom x) (f : x ⟶ y) (h : live f ⊆ live p.map) :
    ∃ g : p.obj ⟶ y, p.map ≫ g = f := by
  obtain ⟨z, q, g, hq, hg, rfl⟩ := HasProjections.factor f
  rw [hg.live_comp] at h
  exact ⟨p.restrict ⟨z, q, hq⟩ h ≫ g, p.restrict_comm_assoc ⟨z, q, hq⟩ h g⟩

end

namespace UnmarkedSlots

def markedSlots (J : Type u) [Category.{v} J] [HasProjections J] : MarkedSlots J :=
  MarkedSlots.ofHasSlots (fun _ => ∅) (fun _ h => h.elim)

variable {x y : SlotSubset (markedSlots J)}

lemma used (f : x ⟶ y) : (markedSlots J).preimage f.base y.subset = f.domain :=
  Set.Subset.antisymm (fun _ hi => (f.markedCompl hi).resolve_right (fun h => h)) f.domain_subset

lemma arrow_ext {f g : x ⟶ y} (e : f.base = g.base) : f = g :=
  SlotSubset.Hom.ext e (by rw [← used, ← used, e])

abbrev projection (x : SlotSubset (markedSlots J)) := ProjectionFrom.get x.base x.subset

lemma live_projection (x : SlotSubset (markedSlots J)) : live (projection x).map = x.subset :=
  ProjectionFrom.live_get _ _

local instance (x : SlotSubset (markedSlots J)) : Epi (projection x).map :=
  HasProjections.proj_epi (projection x).good

lemma live_map (f : x ⟶ y) : live (f.base ≫ (projection y).map) = f.domain := by
  rw [← used]
  ext i
  constructor
  · rintro ⟨j, h⟩
    rw [slotMap_comp, Option.bind_eq_some_iff] at h
    obtain ⟨k, hk, hj⟩ := h
    exact ⟨k, hk, (live_projection y) ▸ (show k ∈ live (projection y).map from ⟨j, hj⟩)⟩
  · rintro ⟨j, hj, h⟩
    change slotMap _ _ = some _ at hj
    rw [mem_live_comp hj, live_projection]
    exact h

private lemma lifts (f : x ⟶ y) :
    ∃ a : (projection x).obj ⟶ (projection y).obj, (projection x).map ≫ a = f.base ≫
      (projection y).map :=
  (projection x).desc_live _ (by rw [live_map, live_projection]; exact f.sub)

def evaluate (J : Type u) [Category.{v} J] [HasProjections J] :
    SlotSubset (markedSlots J) ⥤ J where
  obj x := (projection x).obj
  map f := (lifts f).choose
  map_id x := by
    rw [← cancel_epi (projection x).map, (lifts _).choose_spec, SlotSubset.base_id, id_comp,
        comp_id]
  map_comp {x y z} f g := by
    rw [← cancel_epi (projection x).map, (lifts _).choose_spec, ← assoc, (lifts _).choose_spec,
      assoc, (lifts _).choose_spec, SlotSubset.base_comp, assoc]

@[reassoc]
lemma w (f : x ⟶ y) :
    (projection x).map ≫ (evaluate J).map f = f.base ≫ (projection y).map :=
  (lifts f).choose_spec

def slots (x : SlotSubset (markedSlots J)) : Slot x ≃ Slot ((evaluate J).obj x) :=
  (Set.equivOfEq (live_projection x).symm).trans (projection x).inert.equiv

lemma slotMap_slot (x : SlotSubset (markedSlots J)) (i : Slot x) :
    slotMap (projection x).map i.val = some (slots x i) :=
  (projection x).inert.slotMap_equiv (Set.equivOfEq (live_projection x).symm i)

lemma slotMap_evaluate_iff (f : x ⟶ y) (i : Slot x) (j : Slot y) :
    slotMap ((evaluate J).map f) (slots x i) = some (slots y j) ↔ slotMap f i = some j := by
  have eq : slotMap ((projection x).map ≫ (evaluate J).map f) i.val =
      slotMap ((evaluate J).map f) (slots x i) := by
    rw [slotMap_comp, slotMap_slot]; rfl
  rw [← eq, w, SlotSubset.slotMap_iff, slotMap_comp, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨k, hk, h⟩
    have : k = j.val := ((projection y).inert _).unique h (slotMap_slot y j)
    subst k
    rw [← used]
    exact ⟨hk, j.val, hk, j.prop⟩
  · rintro ⟨h, -⟩
    exact ⟨j.val, h, slotMap_slot y j⟩

lemma preservesSlots_evaluate (J : Type u) [Category.{v} J] [HasProjections J] :
    PreservesSlots (evaluate J) := by
  refine PreservesSlots.of_slotMap _ slots slotMap_evaluate_iff ?_
  rintro x _ _ ⟨T, h⟩
  let y : SlotSubset (markedSlots J) := ⟨x.base, T⟩
  have h' : live (projection y).map ⊆ live (projection x).map := by
    rw [live_projection, live_projection]
    exact h
  have : (evaluate J).map (x.proj T h) = (projection x).restrict (projection y) h' := by
    rw [← cancel_epi (projection x).map, w, ProjectionFrom.restrict_comm]
    exact id_comp _
  rw [this]
  exact (projection x).restrict_good (projection y) h'

abbrev activeCat (J : Type u) [Category.{v} J] [HasProjections J] :=
  (preservesSlots_evaluate J).toPreservesCuts.activeCat

def full (j : J) : SlotSubset (markedSlots J) := ⟨j, Set.univ⟩

lemma projection_full (j : J) : projection (full j) = ProjectionFrom.id j :=
  ProjectionFrom.get_univ _

lemma evaluate_full (j : J) : (evaluate J).obj (full j) = j :=
  congrArg ProjectionFrom.obj (projection_full j)

lemma project_full (j : J) :
    (projection (full j)).map = eqToHom (evaluate_full j).symm := by
  suffices ∀ (p : ProjectionFrom j)
      (e : j = p.obj), p = ProjectionFrom.id j → p.map = eqToHom e from
    this _ _ (projection_full j)
  rintro p e rfl
  exact (eqToHom_refl j e).symm

local instance (j : J) : IsIso (projection (full j)).map := by
  rw [project_full]
  infer_instance

lemma pre_full {j : J} (a : x.base ⟶ j) :
    (markedSlots J).preimage a (full j).subset = live a :=
  Set.ext fun _ => exists_congr fun _ => and_iff_left (Set.mem_univ _)

def toFull {j : J} (a : x.base ⟶ j) (h : live a ⊆ x.subset) :
    x ⟶ full j where
  base := a
  domain := live a
  sub := h
  domain_subset := by erw [pre_full a]
  markedCompl := by erw [pre_full a]; exact Set.subset_union_left

lemma bijective_evaluate (j : J) (x : SlotSubset (markedSlots J)) :
    Function.Bijective (fun f : x ⟶ full j => (evaluate J).map f) := by
  constructor
  · intro f g e
    apply arrow_ext
    dsimp only at e
    rw [← cancel_mono (projection (full j)).map, ← w, ← w, e]
  · intro b
    let a := (projection x).map ≫ b ≫ inv (projection (full j)).map
    have ha : live a ⊆ x.subset := (live_comp_le _ _).trans (live_projection x).le
    refine ⟨toFull a ha, ?_⟩
    rw [← cancel_epi (projection x).map, w]
    change ((projection x).map ≫ b ≫ inv _) ≫ _ = _
    rw [assoc, assoc, IsIso.inv_hom_id, comp_id]

lemma universalLift_evaluate (J : Type u) [Category.{v} J] [HasProjections J] :
    HasUniversalLift (evaluate J) :=
  fun j => ⟨_, evaluate_full j, bijective_evaluate j⟩

lemma universalLift_activeCat (J : Type u) [Category.{v} J] [HasProjections J] :
    HasUniversalLift (activeCat J) :=
  (universalLift_evaluate J).activeCat (preservesSlots_evaluate J)

end UnmarkedSlots

end

end OAI.CategoryTheory.DG
