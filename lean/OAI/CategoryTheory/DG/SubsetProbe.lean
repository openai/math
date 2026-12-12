import OAI.CategoryTheory.DG.SplitRestriction
import OAI.CategoryTheory.DG.SubsetDiagram

/-!
A subset probe indexes the projections of an object by reverse inclusion. Restriction to a probe
gives a diagram of subsets.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Functor

universe v v' v'' u u' u''

@[ext] structure SubsetIndex (I : Type) where
  val : Set I

variable {I : Type}

namespace SubsetIndex

structure Hom (x y : SubsetIndex I) : Type where
  sub : y.val ⊆ x.val

instance : SmallCategory (SubsetIndex I) where
  Hom := Hom
  id _ := ⟨Set.Subset.rfl⟩
  comp f g := ⟨g.sub.trans f.sub⟩

instance (x y : SubsetIndex I) : Subsingleton (x ⟶ y) where
  allEq f g := by cases f; cases g; rfl

def proj {a b : Set I} (h : b ⊆ a) :
    (⟨a⟩ : SubsetIndex I) ⟶ ⟨b⟩ := ⟨h⟩

open Classical in
def restrictSlot (x y : SubsetIndex I) (s : x.val) : Option y.val :=
  if h : (s : I) ∈ y.val then some ⟨s, h⟩ else none

variable [Finite I] {x y z : SubsetIndex I}

instance : HasSlots (SubsetIndex I) where
  Slot x := x.val
  slotMap {x y} _ := restrictSlot x y
  slotMap_id _ := by simp [restrictSlot]
  slotMap_comp {x y z} _ g s := by
    by_cases h : s.val ∈ y.val
    · simp [restrictSlot, h]
    · simp [restrictSlot, h, mt (@g.sub s.val) h]

lemma slotMap_eq (f : x ⟶ y) (s : x.val) (t : y.val) :
    slotMap f s = some t ↔ s.val = t.val := by
  change restrictSlot _ _ _ = _ ↔ _
  by_cases h : s.val ∈ y.val
  · simp [restrictSlot, h, Subtype.ext_iff]
  · have : s.val ≠ t.val := fun e => h (e.symm ▸ t.prop)
    simp [restrictSlot, h, this]

lemma live_iff (f : x ⟶ y) (s : x.val) :
    s ∈ live f ↔ s.val ∈ y.val := by
  constructor
  · rintro ⟨t, e⟩
    rw [(slotMap_eq f s t).mp e]
    exact t.2
  · exact fun h => ⟨⟨_, h⟩, (slotMap_eq ..).mpr rfl⟩

lemma eq_of_live {f : x ⟶ y} {g : x ⟶ z} (e : live f = live g) :
    y = z := by
  ext s
  by_cases hs : s ∈ x.val
  · exact ((live_iff f ⟨s, hs⟩).symm.trans ((Set.ext_iff.mp e ⟨s, hs⟩).trans (live_iff g _)))
  · exact iff_of_false (fun a => hs (f.sub a)) (fun a => hs (g.sub a))

lemma eq_active {f : x ⟶ y} (hf : Active f) : x = y :=
  eq_of_live ((live_id _).trans (active_iff_live.mp hf).symm)

instance : HasProjections (SubsetIndex I) where
  Projects := ⊤
  proj_inert := by
    intro x y f _ t
    let s : x.val := ⟨t.1, f.sub t.2⟩
    exact ⟨s, (slotMap_eq ..).mpr rfl, fun s' e =>
      Subtype.ext ((slotMap_eq f s' t).mp e)⟩
  proj_exists x S := by
    let y : SubsetIndex I := ⟨Subtype.val '' (S : Set x.val)⟩
    let f : x ⟶ y := ⟨by rintro _ ⟨s, _, rfl⟩; exact s.2⟩
    refine ⟨y, f, trivial, ?_⟩
    ext s
    refine (live_iff f s).trans ⟨?_, fun e => ⟨s, e, rfl⟩⟩
    rintro ⟨t, h, e⟩
    have : t = s := Subtype.ext e
    exact this ▸ h
  proj_unique := by intros; exact ⟨eq_of_live (by assumption), Subsingleton.elim _ _⟩
  proj_epi := fun _ => ⟨fun _ _ _ => Subsingleton.elim _ _⟩
  factor f := ⟨_, f, 𝟙 _, trivial, Active.id _, rfl⟩

lemma arity_eq (x : SubsetIndex I) : arity x = x.val.ncard := by
  rw [← Nat.card_coe_set_eq]
  rfl

lemma empty_iff (x : SubsetIndex I) : IsEmpty (Slot x) ↔ x.val = ∅ := by
  rw [← arity_eq_zero, arity_eq]
  exact Set.ncard_eq_zero

lemma empty_nil : IsEmpty (Slot (mk (∅ : Set I))) := (empty_iff _).mpr rfl

lemma cuts_iff (p : x ⟶ y) (q : x ⟶ z) :
    Cuts p q ↔ DisjointUnion x.val y.val z.val := by
  constructor
  · intro c
    have iff (s : I) (hs : s ∈ x.val) : s ∈ z.val ↔ s ∉ y.val :=
      (live_iff q ⟨s, hs⟩).symm.trans ((Set.ext_iff.mp c.compl _).trans
        (not_congr (live_iff p ⟨s, hs⟩)))
    refine ⟨Set.disjoint_left.mpr (fun s sy sz => (iff s (p.sub sy)).mp sz sy),
      Set.Subset.antisymm (Set.union_subset p.sub q.sub) ?_⟩
    exact fun s hs => (em (s ∈ y.val)).imp_right (iff s hs).mpr
  · intro b
    refine ⟨trivial, trivial, ?_⟩
    ext s
    rw [Set.mem_compl_iff]
    refine (live_iff q s).trans (Iff.trans ?_ (not_congr (live_iff p s).symm))
    exact ⟨fun sz sy => Set.disjoint_left.mp b.disj sy sz, fun sy =>
      (Set.mem_union .. |>.mp (b.union_eq.symm ▸ s.2)).resolve_left sy⟩

lemma cuts {x a b : Set I} (p : DisjointUnion x a b) :
    Cuts (proj p.left_sub) (proj p.right_sub) :=
  (cuts_iff _ _).mpr p

lemma projects (f : x ⟶ y) : Projects f := trivial

end SubsetIndex

variable [Finite I]
variable {C : Type u} [Category.{v} C]
variable [MonoidalCategory C] [SymmetricCategory C]

open MonoidalCategory

namespace SubsetIndex

def toSubsetDiagram (X : SplitDiagram (SubsetIndex I) C) : SubsetDiagram I C where
  obj x := X.obj ⟨x⟩
  unit := X.unit empty_nil
  split p := X.split (cuts p.toDisjointUnion)
  flip p := X.flip (cuts p.toDisjointUnion)
  coassoc p q r s :=
    X.coassoc (cuts r.toDisjointUnion) (cuts s.toDisjointUnion)
      (cuts p.toDisjointUnion) (cuts q.toDisjointUnion)
      (Subsingleton.elim ..) (Subsingleton.elim ..) (Subsingleton.elim ..)

variable (I C) in
def toSubsetDiagramFunctor : SplitDiagram (SubsetIndex I) C ⥤ SubsetDiagram I C where
  obj := toSubsetDiagram
  map f := {
    app := fun x => f.app ⟨x⟩
    unit := f.unit _
    split := fun p => f.split (cuts p.toDisjointUnion)
  }
  map_id _ := rfl
  map_comp _ _ := rfl

lemma toSubsetDiagram_apart (X : SplitDiagram (SubsetIndex I) C) {x a b : Set I}
    (p : DisjointUnion x a b) :
    (toSubsetDiagram X).decompose p = X.split (cuts p) := by
  have head :
      ∀ y, (toSubsetDiagram X).decompose (.emptyLeft y) = X.split (cuts (.emptyLeft y)) := by
    intro y
    erw [← cancel_mono ((toSubsetDiagram X).unit.hom ▷ (toSubsetDiagram X).obj y),
        SubsetDiagram.decompose_emptyLeft]
    exact (X.cons _ rfl empty_nil).symm

  induction p using DisjointUnion.byParts with
  | head => exact head x
  | tail =>
    rw [(toSubsetDiagram X).decompose_flip (.emptyLeft x), head]
    exact (X.flip (cuts (.emptyLeft x))).symm
  | parts q => exact (toSubsetDiagram X).decompose_parts q

lemma eq_empty {x : SubsetIndex I} (hx : IsEmpty (Slot x)) : x = ⟨∅⟩ :=
  SubsetIndex.ext ((empty_iff _).mp hx)

def fromSubsetDiagram (R : SubsetDiagram I C) : SplitDiagram (SubsetIndex I) C where
  obj x := R.obj x.val
  map hf := eqToHom (congrArg (fun y => R.obj y.val) (eq_active hf))
  map_id _ := rfl
  map_comp _ _ := by simp
  unit hx := eqToIso (congrArg R.obj ((empty_iff _).mp hx)) ≪≫ R.unit
  unit_natural _ _ _ := by simp
  split c := R.decompose ((cuts_iff _ _).mp c)
  natural _ _ hf hl hr _ _ := by
    obtain rfl := eq_active hf
    obtain rfl := eq_active hl
    obtain rfl := eq_active hr
    simp
  flip c := R.decompose_flip ((cuts_iff _ _).mp c)
  cons := by
    intro x e p q c eq he
    obtain rfl := eq_empty he
    simpa using (R.decompose_emptyLeft x.val)
  coassoc d e f g _ _ _ :=
    R.decompose_coassoc ((cuts_iff _ _).mp f) ((cuts_iff _ _).mp g)
      ((cuts_iff _ _).mp d) ((cuts_iff _ _).mp e)

/-- Reconstruction on homs uses apart to include degenerate cuts. -/
def reassemble {X Y : SplitDiagram (SubsetIndex I) C} (f : toSubsetDiagram X ⟶ toSubsetDiagram Y) :
    X ⟶ Y where
  app x := f.app x.val
  natural := by
    intro x y g hg
    obtain rfl := eq_active hg
    obtain rfl : g = 𝟙 _ := Subsingleton.elim _ _
    erw [SplitDiagram.map_id, SplitDiagram.map_id, id_comp, comp_id]
  unit hx := by
    obtain rfl := eq_empty hx
    exact f.unit
  split c := by
    have e := f.decompose ((cuts_iff _ _).mp c)
    rw [toSubsetDiagram_apart, toSubsetDiagram_apart] at e
    exact e

set_option backward.isDefEq.respectTransparency false in
def subsetDiagramIso (R : SubsetDiagram I C) : toSubsetDiagram (fromSubsetDiagram R) ≅ R where
  hom := {
    app := fun _ => 𝟙 _
    unit := by simp [toSubsetDiagram, fromSubsetDiagram]
    split := fun p => by
      simp only [toSubsetDiagram, fromSubsetDiagram, id_comp, id_tensorHom_id, comp_id]
      exact (R.decompose_parts p).symm
  }
  inv := {
    app := fun _ => 𝟙 _
    unit := by simp [toSubsetDiagram, fromSubsetDiagram]
    split := fun p => by
      simp only [toSubsetDiagram, fromSubsetDiagram, id_comp, id_tensorHom_id, comp_id]
      exact R.decompose_parts p
  }
  hom_inv_id := by apply SubsetDiagram.Hom.ext; funext; exact id_comp _
  inv_hom_id := by apply SubsetDiagram.Hom.ext; funext; exact id_comp _

set_option backward.isDefEq.respectTransparency false

variable (I C) in
def fromSubsetDiagramFunctor : SubsetDiagram I C ⥤ SplitDiagram (SubsetIndex I) C where
  obj := fromSubsetDiagram
  map f := {
    app := fun x => f.app x.val
    natural := fun hf => by
      obtain rfl := eq_active hf
      simp [fromSubsetDiagram]
    unit := fun hx => by
      obtain rfl := eq_empty hx
      simpa [fromSubsetDiagram] using f.unit
    split := fun c => f.decompose ((cuts_iff _ _).mp c)
  }
  map_id _ := rfl
  map_comp _ _ := rfl

def subsetDiagramSplitDiagramIso (X : SplitDiagram (SubsetIndex I) C) :
    X ≅ fromSubsetDiagram (toSubsetDiagram X) where
  hom := reassemble (subsetDiagramIso (toSubsetDiagram X)).inv
  inv := reassemble (subsetDiagramIso (toSubsetDiagram X)).hom
  hom_inv_id := by apply SplitDiagram.Hom.ext; funext; exact id_comp _
  inv_hom_id := by apply SplitDiagram.Hom.ext; funext; exact id_comp _

variable (I C) in

def subsetDiagramEquiv : SplitDiagram (SubsetIndex I) C ≌ SubsetDiagram I C where
  functor := toSubsetDiagramFunctor I C
  inverse := fromSubsetDiagramFunctor I C
  unitIso := NatIso.ofComponents subsetDiagramSplitDiagramIso (fun f => by
    apply SplitDiagram.Hom.ext
    funext x
    exact (comp_id _).trans (id_comp (f.app x)).symm)
  counitIso := NatIso.ofComponents subsetDiagramIso (fun f => by
    apply SubsetDiagram.Hom.ext
    funext x
    exact (comp_id _).trans (id_comp (f.app x)).symm)
  functor_unitIso_comp X := by apply SubsetDiagram.Hom.ext; funext; exact id_comp _

end SubsetIndex

/-- A choice of a system of projection maps indexed by the subsets of I. -/
structure SubsetProbe (I : Type) [Finite I] (J : Type u) [Category.{v} J] [HasProjections J] where
  functor : SubsetIndex I ⥤ J
  preservesSlots : PreservesSlots functor

namespace SubsetProbe
variable {J : Type u'} [Category.{v'} J] [HasProjections J]
variable (P : SubsetProbe I J)

def obj (s : Set I) : J := P.functor.obj ⟨s⟩

abbrev root : J := P.obj Set.univ

def slot (s : Set I) : s ≃ Slot (P.obj s) := P.preservesSlots.equivalence _

lemma arity_obj (s : Set I) : arity (P.obj s) = s.ncard :=
  (P.preservesSlots.arity_obj _).trans (SubsetIndex.arity_eq _)

lemma blank : IsEmpty (Slot (P.obj ∅)) := P.preservesSlots.blank _ SubsetIndex.empty_nil

variable {s t a b : Set I}

def proj (h : a ⊆ s) : P.obj s ⟶ P.obj a := P.functor.map (SubsetIndex.proj h)

lemma good (h : a ⊆ s) : Projects (P.proj h) :=
  P.preservesSlots.projects (SubsetIndex.projects _)

lemma proj_id (s : Set I) : P.proj (Set.Subset.refl s) = 𝟙 _ :=
  P.functor.map_id _

@[reassoc]
lemma proj_comp (h : a ⊆ s) (g : b ⊆ a) :
    P.proj h ≫ P.proj g = P.proj (g.trans h) :=
  (P.functor.map_comp _ _).symm

lemma cuts (p : DisjointUnion s a b) :
    Cuts (P.proj p.left_sub) (P.proj p.right_sub) :=
  P.preservesSlots.cuts (SubsetIndex.cuts p)

lemma proj_live (h : a ⊆ s) (i : s) :
    P.slot s i ∈ live (P.proj h) ↔ i.val ∈ a :=
  (P.preservesSlots.mem_live_map _ i).trans (SubsetIndex.live_iff _ _)

lemma cuts_iff (h : a ⊆ s) (g : b ⊆ s) :
    Cuts (P.proj h) (P.proj g) ↔ DisjointUnion s a b := by
  constructor
  · intro c
    apply (SubsetIndex.cuts_iff (SubsetIndex.proj h) (SubsetIndex.proj g)).mp
    refine ⟨trivial, trivial, ?_⟩
    ext i
    exact (P.preservesSlots.mem_live_map _ i).symm.trans
      ((Set.ext_iff.mp c.compl _).trans (not_congr (P.preservesSlots.mem_live_map _ i)))
  · exact fun p => P.cuts p

lemma proj_unique (h : a ⊆ s) (g : b ⊆ s)
    (e : live (P.proj h) = live (P.proj g)) : a = b := by
  ext i
  by_cases hi : i ∈ s
  · exact (P.proj_live h ⟨i, hi⟩).symm.trans
      ((Set.ext_iff.mp e _).trans (P.proj_live g ⟨i, hi⟩))
  · exact iff_of_false (fun z => hi (h z)) (fun z => hi (g z))

section
variable {A : Type*} {B : Type*} (e : A ≃ B) (C : B → Sort*)
  (g : ∀ a, C (e a))

private def reindex (b : B) : C b :=
  e.apply_symm_apply b ▸ g (e.symm b)

private lemma reindex_apply (a : A) : reindex e C g (e a) = g a := by
  have h (a' : A) (eq : a' = a) :
      (show e a' = e a by rw [eq]) ▸ g a' = (g a : C (e a)) := by
    subst eq; rfl
  exact h _ (e.symm_apply_apply a)

end

def projectionEquiv (s : Set I) : {a : Set I // a ⊆ s} ≃ ProjectionFrom (P.obj s) := by
  refine Equiv.ofBijective
    (fun a => ⟨_, P.proj a.2, P.good a.2⟩) ⟨?_, ?_⟩
  · intro a b e
    exact Subtype.ext (P.proj_unique a.2 b.2
      (congrArg (fun p : ProjectionFrom _ => live p.map) e))
  · intro q
    let a : Set I := {i | ∃ hi : i ∈ s, P.slot s ⟨i,hi⟩ ∈ live q.map}
    have h : a ⊆ s := fun i hi => hi.choose
    refine ⟨⟨a, h⟩, ProjectionFrom.ext ?_⟩
    change live (P.proj h) = live q.map
    ext j
    obtain ⟨i, rfl⟩ := (P.slot s).surjective j
    rw [P.proj_live]
    exact ⟨fun e => e.choose_spec, fun e => ⟨i.2, e⟩⟩

def projInduction {motive : ∀ {y : J} (f : P.obj s ⟶ y), Projects f → Sort*}
    (step : ∀ {a} (h : a ⊆ s), motive (P.proj h) (P.good h)) :
    ∀ {y : J} (f : P.obj s ⟶ y) (h : Projects f), motive f h := by

  intro y f h
  exact reindex (P.projectionEquiv s) (fun q => motive q.map q.good) (fun a => step a.prop)
    ⟨_, f, h⟩

lemma projInduction_proj
    {motive : ∀ {y : J} (f : P.obj s ⟶ y), Projects f → Sort*}
    (step : ∀ {a} (h : a ⊆ s), motive (P.proj h) (P.good h))
    (h : a ⊆ s) :
    P.projInduction (motive := motive) step (P.proj h) (P.good h) = step h :=
  reindex_apply (P.projectionEquiv s) (fun q => motive q.map q.good) (fun a => step a.prop)
    ⟨_, h⟩

def cutCases
    {motive : ∀ {x y : J} {p : P.obj s ⟶ x} {q : P.obj s ⟶ y}, Cuts p q → Sort*}
    (step : ∀ {a b} (d : DisjointUnion s a b), motive (P.cuts d)) :
    ∀ {x y : J} {p : P.obj s ⟶ x} {q : P.obj s ⟶ y} (d : Cuts p q), motive d :=
  fun d =>
    P.projInduction
      (motive := fun f _ => ∀ {y} (g : P.obj s ⟶ y) (_ : Projects g)
        (d : Cuts f g), motive d)
      (fun h =>
        P.projInduction
          (motive := fun g _ => ∀ (d : Cuts (P.proj h) g), motive d)
          (fun k d => step ((P.cuts_iff h k).mp d)))
      _ d.fst _ d.snd d

lemma cutCases_cut
    {motive : ∀ {x y : J} {p : P.obj s ⟶ x} {q : P.obj s ⟶ y}, Cuts p q → Sort*}
    (step : ∀ {a b} (d : DisjointUnion s a b), motive (P.cuts d))
    (d : DisjointUnion s a b) :
    P.cutCases (motive := motive) step (P.cuts d) = step d := by
  unfold cutCases
  rw [projInduction_proj, projInduction_proj]

variable (C) in
def subsetDiagramFunctor : SplitDiagram J C ⥤ SubsetDiagram I C :=
  P.preservesSlots.pull C ⋙ SubsetIndex.toSubsetDiagramFunctor I C

def subsetDiagram (X : SplitDiagram J C) : SubsetDiagram I C := (P.subsetDiagramFunctor C).obj X

lemma apart (X : SplitDiagram J C) (p : DisjointUnion s a b) :
    (P.subsetDiagram X).decompose p = X.split (P.cuts p) :=
  SubsetIndex.toSubsetDiagram_apart (P.preservesSlots.pullObj X) p

variable {K : Type u''} [Category.{v''} K] [HasProjections K]

def post {F : J ⥤ K} (h : PreservesSlots F) : SubsetProbe I K :=
  ⟨P.functor ⋙ F, P.preservesSlots.comp h⟩

end SubsetProbe

lemma PreservesSlots.ofSlotMap {J : Type u'} [Category.{v'} J] [HasProjections J]
    {K : Type u''} [Category.{v''} K] [HasProjections K]
    {F : J ⥤ K} (e : ∀ x, Slot x ≃ Slot (F.obj x))
    (hw : ∀ {x y : J} (f : x ⟶ y) (s : Slot x),
      slotMap (F.map f) (e x s) = (slotMap f s).map (e y))
    (hp : ∀ {x y : J} (f : x ⟶ y), Projects f → Projects (F.map f)) :
    PreservesSlots F := by
  have hl {x y : J} (f : x ⟶ y) (s : Slot x) :
      e x s ∈ live (F.map f) ↔ s ∈ live f := by
    rw [mem_live, mem_live, hw]
    cases slotMap f s <;> simp
  refine ⟨⟨?_, ?_, fun h => hp _ h, ?_⟩, e, hw⟩
  · intro x y f hf i
    obtain ⟨i, rfl⟩ := (e x).surjective i
    exact (hl f i).mpr (hf i)
  · exact fun x hx => ⟨fun i => hx.false ((e x).symm i)⟩
  · intro x a b p q c
    refine ⟨hp _ c.fst, hp _ c.snd, ?_⟩
    ext i
    obtain ⟨i, rfl⟩ := (e x).surjective i
    rw [Set.mem_compl_iff, hl, hl, c.compl]
    rfl

namespace SubsetProbe
variable {J : Type u'} [Category.{v'} J] [HasProjections J]

namespace Canonical

variable (x : J)
variable {s t : SubsetIndex (Slot x)}

def projection (s : SubsetIndex (Slot x)) := ProjectionFrom.get x s.val

lemma projection_live (s : SubsetIndex (Slot x)) :
    live (projection x s).map = s.val :=
  ProjectionFrom.live_get x s.val

lemma projection_sub (f : s ⟶ t) :
    live (projection x t).map ⊆ live (projection x s).map := by
  rw [projection_live, projection_live]
  exact f.sub

def subsetFunctor : SubsetIndex (Slot x) ⥤ J where
  obj s := (projection x s).obj
  map f := (projection x _).restrict (projection x _) (projection_sub x f)
  map_id s := by
    have := HasProjections.proj_epi (projection x s).good
    rw [← cancel_epi (projection x s).map, ProjectionFrom.restrict_comm, comp_id]
  map_comp {s _ _} _ _ := by
    have := HasProjections.proj_epi (projection x s).good
    rw [← cancel_epi (projection x s).map, ProjectionFrom.restrict_comm,
        ProjectionFrom.restrict_comm_assoc,
      ProjectionFrom.restrict_comm]

@[reassoc]
lemma subsetFunctor_comm (f : s ⟶ t) :
    (projection x s).map ≫ (subsetFunctor x).map f = (projection x t).map :=
  ProjectionFrom.restrict_comm _ _ (projection_sub x f)

def slotEquiv (s : SubsetIndex (Slot x)) : s.val ≃ Slot ((subsetFunctor x).obj s) :=
  (Set.equivOfEq (projection_live x s).symm).trans (projection x s).inert.equiv

lemma slotMap_slotEquiv (s : SubsetIndex (Slot x)) (i : s.val) :
    slotMap (projection x s).map i = some (slotEquiv x s i) :=
  (projection x s).inert.slotMap_equiv (Set.equivOfEq (projection_live x s).symm i)

set_option backward.isDefEq.respectTransparency false in
lemma subsetFunctor_preservesSlots : PreservesSlots (subsetFunctor x) := by
  refine PreservesSlots.ofSlotMap (slotEquiv x) ?_ (fun f _ => ProjectionFrom.restrict_good _ _
      (projection_sub x f))
  intro s t f i
  change slotMap _ (slotEquiv x s i) = _
  have eq :
      slotMap ((subsetFunctor x).map f) (slotEquiv x s i) = slotMap (projection x t).map i.1 := by
    rw [← subsetFunctor_comm x f, slotMap_comp, slotMap_slotEquiv x s i]
    rfl
  rw [eq]
  cases h : slotMap f i with
  | some j =>
    rw [(SubsetIndex.slotMap_eq f i j).mp h, slotMap_slotEquiv]
    rfl
  | none =>
    have : i.1 ∉ live (projection x t).map := by
      rw [projection_live, ← SubsetIndex.live_iff f, mem_live, h]
      simp
    rw [mem_live] at this
    cases k : slotMap (projection x t).map i.1 with
    | none => rfl
    | some j => exact (this ⟨j,k⟩).elim

end Canonical

def canonical (x : J) : SubsetProbe (Slot x) J :=
  ⟨Canonical.subsetFunctor x, Canonical.subsetFunctor_preservesSlots x⟩

lemma canonical_root (x : J) : (canonical x).root = x :=
  congrArg ProjectionFrom.obj (ProjectionFrom.get_univ x)

def induction {motive : J → Sort*}
    (step : ∀ (I : Type) [Finite I] (P : SubsetProbe I J), motive P.root)
    (x : J) : motive x :=
  (canonical_root x) ▸ step _ (canonical x)

def cutInduction
    {motive : ∀ {x a b : J} {p : x ⟶ a} {q : x ⟶ b}, Cuts p q → Sort*}
    (step : ∀ (I : Type) [Finite I] (P : SubsetProbe I J)
      {a b} (d : DisjointUnion Set.univ a b), motive (P.cuts d)) :
    ∀ {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q), motive c :=
  fun {x} =>
    induction (motive := fun z =>
      ∀ {a b : J} {p : z ⟶ a} {q : z ⟶ b} (c : Cuts p q), motive c)
      (fun I _ P => P.cutCases (motive := @motive _) (step I P)) x

end SubsetProbe

end

end OAI.CategoryTheory.DG
