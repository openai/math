import OAI.CategoryTheory.StrictBar.NonpositiveResolution

/-!
Splitting off the marked strands and projecting their morphisms to cohomology defines a quotient
diagram.
-/

namespace OAI.CategoryTheory.StrictBar

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory Category MonoidalCategory
open BigradedDG OAI.Algebra.BigradedComplex
open DG DG.DGCat

open BraidedCategory

variable {J : Type*} [Category* J] [HasProjections J] {F G K : SplitDiagram J DG.DGCat}

structure QuotientDiagram (F : SplitDiagram J DG.DGCat) where
  obj : J → DG.DGCat
  π (x : J) : F.obj x ⟶ obj x
  epi (x) : Epi (π x)
  blank (x) (h : IsEmpty (Slot x)) : IsIso (π x)
  active {x y : J} {f : x ⟶ y} (h : Active f) :
    Factors (π x) (F.map h ≫ π y)
  split {x y z : J} {p : x ⟶ y} {q : x ⟶ z} (c : Cuts p q) :
    Factors (π x) (F.split c ≫ (π y ⊗ₘ π z))

namespace QuotientDiagram

attribute [local instance] epi

variable (s : QuotientDiagram F) {x y z : J} {f p : x ⟶ y} {q : x ⟶ z}

def map (h : Active f) := (s.active h).choose

def cut (c : Cuts p q) := (s.split c).choose

def unit (h : IsEmpty (Slot x)) : s.obj x ≅ 𝟙_ DGCat :=
  letI := s.blank x h
  (asIso (s.π x)).symm ≪≫ F.unit h

@[reassoc] lemma π_map (h : Active f) :
    s.π x ≫ s.map h = F.map h ≫ s.π y :=
  (s.active h).choose_spec

@[reassoc] lemma π_cut (c : Cuts p q) :
    s.π x ≫ s.cut c = F.split c ≫ (s.π y ⊗ₘ s.π z) :=
  (s.split c).choose_spec

lemma π_unit (h : IsEmpty (Slot x)) :
    s.π x ≫ (s.unit h).hom = (F.unit h).hom :=
  letI := s.blank x h
  IsIso.hom_inv_id_assoc _ _

def raw : SplitDiagram J DG.DGCat where
  obj := s.obj
  map h := s.map h
  map_id x := by rw [← cancel_epi (s.π x),π_map,F.map_id,comp_id,id_comp]
  map_comp {x _ _ _ _} _ _ := by
    rw [← cancel_epi (s.π x), π_map, F.map_comp_assoc, π_map_assoc, π_map]
  unit := s.unit
  unit_natural {x _ _} _ _ _ := by
    rw [← cancel_epi (s.π x), π_map_assoc, π_unit, F.unit_natural, π_unit]
  split c := s.cut c
  natural {x _ _ _ _ _ _ _ _ _ _ _ _} cx cy hf hl hr el er := by
    rw [← cancel_epi (s.π x), π_map_assoc, π_cut, π_cut_assoc,
      tensorHom_comp_tensorHom, π_map, π_map, ← tensorHom_comp_tensorHom,
      ← F.natural_assoc cx cy hf hl hr el er]
  flip {x _ _ _ _} c := by
    rw [← cancel_epi (s.π x), π_cut, F.flip_assoc, π_cut_assoc,
      braiding_naturality]
  cons {x _ _ _} c eq he := by
    rw [← cancel_epi (s.π x), π_cut_assoc, tensorHom_comp_whiskerRight,
      π_unit, tensorHom_def, F.cons_assoc c eq he,
      leftUnitor_inv_naturality]

  coassoc {x _ _ _ _ _ _ _ _ _ _ _ _ _} d e f g e₁ e₂ e₃ := by
    rw [← cancel_epi (s.π x), π_cut_assoc, tensorHom_comp_whiskerRight_assoc,
      π_cut, ← whiskerRight_comp_tensorHom_assoc, associator_naturality,
      F.coassoc_assoc d e f g e₁ e₂ e₃,
      π_cut_assoc, tensorHom_comp_whiskerLeft, π_cut,
      whiskerLeft_comp_tensorHom]

abbrev hom : F ⟶ s.raw where
  app := s.π
  natural h := (s.π_map h).symm
  split := s.π_cut
  unit := s.π_unit

end QuotientDiagram

abbrev ObjectwiseEpi (f : F ⟶ G) := ∀ x, Epi (f.app x)

lemma ObjectwiseEpi.epi {f : F ⟶ G} (h : ObjectwiseEpi f) : Epi f where
  left_cancellation := by
    intro X g g' e
    exact SplitDiagram.Hom.ext (funext fun x =>
      letI := h x
      (cancel_epi (f.app x)).mp (congrArg (fun v => v.app x) e))

lemma ObjectwiseEpi.desc {f : F ⟶ G} (h : ObjectwiseEpi f)
    (g : F ⟶ K) (w : ∀ x, Factors (f.app x) (g.app x)) :
    ∃ k : G ⟶ K, f ≫ k = g := by
  unfold Factors at w
  choose k eqn using w
  refine ⟨⟨k, ?_, ?_, ?_⟩, SplitDiagram.Hom.ext (funext eqn)⟩
  · intro x y a ha
    have := h x
    rw [← cancel_epi (f.app x), ← f.natural_assoc, eqn, g.natural, ← assoc, eqn]
  · intro x hx
    have := h x
    rw [← cancel_epi (f.app x), ← assoc, eqn, g.unit, f.unit]
  · intro x y z p q c
    have := h x
    rw [← cancel_epi (f.app x), ← assoc, eqn, g.split,
      f.split_assoc, tensorHom_comp_tensorHom, eqn, eqn]

end

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory Category MonoidalCategory
open BigradedDG OAI.Algebra.BigradedComplex
open DG OAI.Geometry.Skein.WeightedTangle.PortAction
  OAI.Geometry.Skein.WeightedTangle.PortAction.StrandGrammar
  OAI.Geometry.Skein.WeightedTangle.PortAction.PortShape

universe u v w t

variable {I : Type u} [Category.{v} I]
  {C : I → Type w} [∀ i, SubstitutionSystem.{t} (C i)] [∀ i, StrandGrammar (C i)]
  [IndexedSubstitution C] [StrandGrammar.FunctorialWiring C]

variable (C) in
structure MarkedContext where
  context : TotalContext C
  marked : Set (Slot context)
  strandSlots : ∀ ⦃i⦄, i ∈ marked → portShape context i = strand

namespace MarkedContext

variable {x y z : MarkedContext C}

abbrev Permits (x y : MarkedContext C) (f : x.context ⟶ y.context) :=
  ∀ ⦃i j⦄, slotMap f i = some j → i ∈ x.marked → j ∈ y.marked

abbrev Strict (x y : MarkedContext C) (f : x.context ⟶ y.context) :=
  ∀ ⦃i j⦄, slotMap f i = some j → (i ∈ x.marked ↔ j ∈ y.marked)

structure Mor (x y : MarkedContext C) where
  context : x.context ⟶ y.context
  marked : Permits x y context

omit [StrandGrammar.FunctorialWiring C]

lemma mor_ext {f g : Mor x y} (e : f.context = g.context) : f = g := by
  cases f; cases g; cases e; rfl

lemma strict_id : Strict x x (𝟙 x.context) := by
  intro i j e
  rw [slotMap_id, Option.some.injEq] at e
  rw [e]

instance : Category (MarkedContext C) where
  Hom := Mor
  id _ := ⟨𝟙 _, fun _ _ e => (strict_id e).mp⟩
  comp p q := ⟨p.context ≫ q.context, by
    intro i k e h
    rw [slotMap_comp, Option.bind_eq_some_iff] at e
    obtain ⟨_, u, v⟩ := e
    exact q.marked v (p.marked u h)⟩
  id_comp _ := mor_ext (id_comp _)
  comp_id _ := mor_ext (comp_id _)
  assoc _ _ _ := mor_ext (assoc ..)

lemma arrow_ext {f g : x ⟶ y} (e : f.context = g.context) : f = g := mor_ext e

lemma context_comp (p : x ⟶ y) (q : y ⟶ z) : (p ≫ q).context = p.context ≫ q.context := rfl

abbrev selected (x : MarkedContext C) {a : TotalContext C} {p : x.context ⟶ a}
    (h : Projects p) : MarkedContext C where
  context := a
  marked := {j | ∃ i ∈ x.marked, slotMap p i = some j}
  strandSlots := by
    rintro j ⟨i, k, w⟩
    exact (forest_proj h w).1.symm.trans (x.strandSlots k)

abbrev select (x : MarkedContext C) {a : TotalContext C} {p : x.context ⟶ a}
    (h : Projects p) : x ⟶ selected x h :=
  ⟨p, fun _ _ w k => ⟨_, k, w⟩⟩

lemma select_strict (x : MarkedContext C) {a : TotalContext C} {p : x.context ⟶ a}
    (h : Projects p) : Strict x (selected x h) p := by
  intro i j w
  refine ⟨fun k => ⟨_, k, w⟩, ?_⟩
  rintro ⟨k, hk, v⟩
  exact ((HasProjections.proj_inert h j).unique v w) ▸ hk

instance : HasProjections (MarkedContext C) where
  Slot x := Slot x.context
  slotMap p := slotMap p.context
  slotMap_id i := slotMap_id i
  slotMap_comp p q := slotMap_comp p.context q.context
  Projects x y p := Projects p.context ∧ Strict x y p.context
  proj_mult := {
    id_mem := fun x => ⟨proj_id x.context, strict_id⟩
    comp_mem := fun _ _ h g => ⟨proj_comp h.1 g.1, by
      intro i k w
      rw [context_comp, slotMap_comp, Option.bind_eq_some_iff] at w
      obtain ⟨_, u, v⟩ := w
      exact (h.2 u).trans (g.2 v)⟩
  }
  proj_inert h := HasProjections.proj_inert h.1
  proj_exists x s := by
    obtain ⟨a, p, h, e⟩ := HasProjections.proj_exists x.context s
    exact ⟨_, select x h, ⟨h, select_strict x h⟩, e⟩
  proj_unique := by
    rintro x ⟨a, s, _⟩ ⟨b, t, _⟩ p q h g e
    obtain ⟨eq, l⟩ := HasProjections.proj_unique h.1 g.1 e
    obtain rfl : a = b := eq
    rw [eqToHom_refl, comp_id] at l
    obtain rfl : s = t := by
      refine Set.ext fun j => ?_
      obtain ⟨_, w, -⟩ := HasProjections.proj_inert h.1 j
      exact (h.2 w).symm.trans (g.2 (by rw [← l]; exact w))
    exact ⟨rfl, (comp_id _).trans (arrow_ext l)⟩
  proj_epi h := by
    have := HasProjections.proj_epi h.1
    exact ⟨fun _ _ e => arrow_ext ((cancel_epi _).mp (congrArg Mor.context e))⟩
  factor {x y} f := by
    obtain ⟨a, p, g, h, d, e⟩ := HasProjections.factor f.context
    refine ⟨_, select x h, ⟨g, ?_⟩, ⟨h, select_strict x h⟩, d, arrow_ext e⟩
    rintro j k w ⟨i, m, v⟩
    exact f.marked (by rw [← e, slotMap_comp, v]; exact w) m

lemma active_context (p : x ⟶ y) : Active p.context ↔ Active p := Iff.rfl

lemma cuts_context {p : x ⟶ y} {q : x ⟶ z} (c : Cuts p q) : Cuts p.context q.context :=
  ⟨c.fst.1, c.snd.1, c.compl⟩

variable (C)

def forget : MarkedContext C ⥤ TotalContext C where
  obj x := x.context
  map p := p.context

lemma forget_trim : StrictOnSlots (forget C) where
  slots _ := rfl
  slotMaps p i := (congrFun Option.map_id (slotMap p i)).symm
  proj h := h.1

abbrev before := (forget_trim C).preservesSlots.toPreservesCuts.pull DG.DGCat

variable {C}

def Unmarked (x : MarkedContext C) := x.marked = ∅

def FullyMarked (x : MarkedContext C) := x.marked = Set.univ

lemma Unmarked.no (d : x.Unmarked) (i : Slot x) : i ∉ x.marked := by rw [d]; exact id

lemma FullyMarked.all (d : x.FullyMarked) (i : Slot x) : i ∈ x.marked := by
  rw [d]; exact Set.mem_univ _

lemma FullyMarked.strandsOnly (d : x.FullyMarked) : StrandsOnly x.context :=
  fun i => x.strandSlots (d.all i)

lemma unmarked_nil (h : IsEmpty (Slot x)) : x.Unmarked := Set.ext (fun i => (h.false i).elim)

lemma fullyMarked_nil (h : IsEmpty (Slot x)) : x.FullyMarked := Set.ext (fun i => (h.false i).elim)

lemma unmarked_proj {f : x ⟶ y} (h : Projects f) :
    y.Unmarked ↔ ∀ i ∈ live f, i ∉ x.marked := by
  constructor
  · rintro d i ⟨j, w⟩ k
    exact d.no j ((h.2 w).mp k)
  · intro k
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro j v
    obtain ⟨i, w, -⟩ := HasProjections.proj_inert h j
    exact k i ⟨_, w⟩ ((h.2 w).mpr v)

lemma fullyMarked_proj {f : x ⟶ y} (h : Projects f) :
    y.FullyMarked ↔ live f ⊆ x.marked := by
  constructor
  · rintro d i ⟨j, w⟩
    exact (h.2 w).mpr (d.all j)
  · intro k
    apply Set.eq_univ_iff_forall.mpr
    intro j
    obtain ⟨i, w, -⟩ := HasProjections.proj_inert h j
    exact (h.2 w).mp (k ⟨_, w⟩)

lemma FullyMarked.proj (d : x.FullyMarked) {f : x ⟶ y} (h : Projects f) : y.FullyMarked :=
  (fullyMarked_proj h).mpr fun _ _ => d.all _

lemma unmarked_cut {p : x ⟶ y} {q : x ⟶ z} (c : Cuts p q) (d : y.Unmarked) (e : z.Unmarked) :
    x.Unmarked := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro i
  by_cases h : i ∈ live p
  · exact (unmarked_proj c.fst).mp d i h
  · exact (unmarked_proj c.snd).mp e i (by rw [c.compl]; exact h)

lemma fullyMarked_cut {p : x ⟶ y} {q : x ⟶ z} (c : Cuts p q) (d : y.FullyMarked)
    (e : z.FullyMarked) :
    x.FullyMarked := by
  apply Set.eq_univ_iff_forall.mpr
  intro i
  by_cases h : i ∈ live p
  · exact (fullyMarked_proj c.fst).mp d h
  · exact (fullyMarked_proj c.snd).mp e (by rw [c.compl]; exact h)

lemma Unmarked.pre (d : y.Unmarked) {f : x ⟶ y} (h : Active f) : x.Unmarked := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro i k
  obtain ⟨j, w⟩ := h i
  exact d.no j (f.marked w k)

structure MarkingSplit (x : MarkedContext C) where
  y : MarkedContext C
  z : MarkedContext C
  p : x ⟶ y
  q : x ⟶ z
  cut : Cuts p q
  unmarked : y.Unmarked
  fullyMarked : z.FullyMarked

lemma MarkingSplit.live_right (d : MarkingSplit x) : live d.q = x.marked := by
  refine Set.Subset.antisymm ((fullyMarked_proj d.cut.snd).mp d.fullyMarked) ?_
  rw [d.cut.compl]
  exact fun i hi w => (unmarked_proj d.cut.fst).mp d.unmarked i w hi

instance (x : MarkedContext C) : Subsingleton (MarkingSplit x) where
  allEq a b := by
    have t := a.live_right.trans b.live_right.symm
    have s : live a.p = live b.p := by rw [a.cut.flip.compl,b.cut.flip.compl,t]
    obtain ⟨h, k⟩ := HasProjections.proj_unique a.cut.fst b.cut.fst s
    obtain ⟨e, v⟩ := HasProjections.proj_unique a.cut.snd b.cut.snd t
    cases a; cases b
    dsimp only at h k e v
    cases h; cases e
    rw [eqToHom_refl, comp_id] at k v
    cases k; cases v; rfl

lemma markingSplit_exists (x : MarkedContext C) : Nonempty (MarkingSplit x) := by
  obtain ⟨z, q, h, e⟩ := HasProjections.proj_exists x x.marked
  obtain ⟨y, p, c⟩ := complement h
  exact ⟨⟨y, z, p, q, c.flip,
    (unmarked_proj c.snd).mpr (by rw [c.compl, e]; exact fun _ => id),
    (fullyMarked_proj h).mpr (by rw [e])⟩⟩

def markingSplit (x : MarkedContext C) : MarkingSplit x := (markingSplit_exists x).some

end MarkedContext

end

/-! Rotating trees of cuts. -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory Category MonoidalCategory
open BigradedDG OAI.Algebra.BigradedComplex
open DG DG.DGCat

variable {J : Type*} [Category* J] [HasProjections J] {x y a b c : J}

lemma live_diff {p : y ⟶ a} {q : y ⟶ b} (d : Cuts p q) (i : x ⟶ y) :
    live (i ≫ q) = live i \ live (i ≫ p) := by
  apply Set.ext
  intro s
  rw [Set.mem_sdiff]
  by_cases h : s ∈ live i
  · rw [and_iff_right h]
    obtain ⟨t, w⟩ := h
    rw [mem_live_comp w, mem_live_comp w, d.compl]
    rfl
  · exact iff_of_false (fun k => h (live_comp_le _ _ k)) (fun k => h k.1)

lemma restrict_cut {l : x ⟶ a} {j : x ⟶ y}
    (hl : Projects l) (hj : Projects j) (h : live l ⊆ live j) :
    ∃ r, Projects r ∧ j ≫ r = l :=
  ProjectionFrom.exists_restrict ⟨_, j, hj⟩ ⟨_, l, hl⟩ h

/-- Produce the right-associated tree from the left one. -/
lemma rotate_right {i : x ⟶ y} {h : x ⟶ c} (f : Cuts i h)
    {p : y ⟶ a} {q : y ⟶ b} (d : Cuts p q) :
    ∃ (z : J) (j : x ⟶ z) (r : z ⟶ b) (s : z ⟶ c),
      Cuts (i ≫ p) j ∧ Cuts r s ∧ i ≫ q = j ≫ r ∧ j ≫ s = h := by
  obtain ⟨z, j, g⟩ := complement (proj_comp f.fst d.fst)
  obtain ⟨r, hr, e⟩ := restrict_cut (proj_comp f.fst d.snd) g.snd
    (by rw [live_diff d, g.compl]; exact fun _ k => k.2)
  obtain ⟨s, hs, t⟩ := restrict_cut f.snd g.snd
    (by rw [f.compl, g.compl]; exact fun _ k u => k (live_comp_le i p u))
  refine ⟨z, j, r, s, g, ⟨hr, hs, ?_⟩, e.symm, t⟩
  apply Set.ext
  intro u
  obtain ⟨v, w, -⟩ := HasProjections.proj_inert g.snd u
  have k : v ∉ live (i ≫ p) := by
    change v ∈ (live _)ᶜ
    rw [← g.compl]
    exact ⟨u, w⟩
  rw [Set.mem_compl_iff, ← mem_live_comp w, ← mem_live_comp w,
    t, e, live_diff d, f.compl, Set.mem_sdiff, and_iff_left k]
  rfl

lemma rotate_left {l : x ⟶ a} {j : x ⟶ y} (g : Cuts l j)
    {r : y ⟶ b} {s : y ⟶ c} (e : Cuts r s) :
    ∃ (z : J) (i : x ⟶ z) (p : z ⟶ a) (q : z ⟶ b),
      Cuts i (j ≫ s) ∧ Cuts p q ∧ i ≫ p = l ∧ i ≫ q = j ≫ r := by
  obtain ⟨_, _, _, _, d, f, h, k⟩ := rotate_right g.flip e.flip
  exact ⟨_, _, _, _, d.flip, f.flip, k, h.symm⟩

variable {R : SplitDiagram J DG.DGCat} {A B C A' B' : DG.DGCat}

/-- Cut and then two arrows. -/
def splitMap (R : SplitDiagram J DG.DGCat) {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q)
    (u : R.obj a ⟶ A) (v : R.obj b ⟶ B) :=
  R.split c ≫ (u ⊗ₘ v)

section
variable {p : x ⟶ a} {q : x ⟶ b} (d : Cuts p q)
  {u : R.obj a ⟶ A} {v : R.obj b ⟶ B}

lemma Factors.splitMap {s : R.obj a ⟶ A'} {t : R.obj b ⟶ B'}
    (h : Factors u s) (k : Factors v t) : Factors (splitMap R d u v) (splitMap R d s t) :=
  (h.tensor k).pre _

lemma splitMap_flip (u : R.obj a ⟶ A) (v : R.obj b ⟶ B) :
    splitMap R d.flip v u = splitMap R d u v ≫ (β_ _ _).hom := by
  rw [splitMap, splitMap, R.flip d, assoc, assoc, BraidedCategory.braiding_naturality]

end

lemma splitMap_assoc {ab bc : J}
    {i : x ⟶ ab} {j : x ⟶ bc} {p : ab ⟶ a} {q : ab ⟶ b} {r : bc ⟶ b} {s : bc ⟶ c}
    {l : x ⟶ a} {h : x ⟶ c} (d : Cuts p q) (e : Cuts r s)
    (f : Cuts i h) (g : Cuts l j)
    (e₁ : i ≫ p = l) (e₂ : i ≫ q = j ≫ r) (e₃ : j ≫ s = h)
    (u : R.obj a ⟶ A) (v : R.obj b ⟶ B) (w : R.obj c ⟶ C) :
    splitMap R f (splitMap R d u v) w ≫ (α_ _ _ _).hom = splitMap R g u (splitMap R e v w) := by
  unfold splitMap
  rw [← whiskerRight_comp_tensorHom, assoc, assoc, associator_naturality,
    R.coassoc_assoc d e f g e₁ e₂ e₃, whiskerLeft_comp_tensorHom]

end

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory Category MonoidalCategory
open BigradedDG OAI.Algebra.BigradedComplex
open DG OAI.Geometry.Skein.WeightedTangle.PortAction
  OAI.Geometry.Skein.WeightedTangle.PortAction.StrandGrammar
  OAI.Geometry.Skein.WeightedTangle.PortAction.PortShape

universe u v w t

variable {I : Type u} [Category.{v} I]
  {C : I → Type w} [∀ i, SubstitutionSystem.{t} (C i)] [∀ i, StrandGrammar (C i)]
  [IndexedSubstitution C] [StrandGrammar.FunctorialWiring C]

open DG.DGCat MarkedContext

variable {R : SplitDiagram (MarkedContext C) DG.DGCat} {x y z : MarkedContext C}

structure GradedSplitting (R : SplitDiagram (MarkedContext C) DG.DGCat) : Prop where
  nonpositiveResolution {x : MarkedContext C} (d : StrandsOnly x.context) : NonpositiveResolution (R.obj x)
  trivialCover {x y z : MarkedContext C} {p : x ⟶ y} {q : x ⟶ z}
    (c : Cuts p q) (d : StrandsOnly z.context) : TrivialCover (R.split c)

lemma ReducedDiagram.gradedSplitting {F : SplitDiagram (TotalContext C) DG.DGCat}
    (h : ReducedDiagram F) :
    GradedSplitting ((before C).obj F) where
  nonpositiveResolution := h.nonpositiveResolution
  trivialCover c := h.trivialCover (cuts_context c)

namespace GradedSplitting

variable (h : GradedSplitting R)

def markedProjection (d : MarkingSplit x) :=
  splitMap R d.cut (𝟙 _) (h.nonpositiveResolution d.fullyMarked.strandsOnly).projection

def π (x : MarkedContext C) := h.markedProjection (markingSplit x)

abbrev MarkedProduct (R : SplitDiagram (MarkedContext C) DG.DGCat) (x : MarkedContext C) :=
  R.obj (markingSplit x).y ⊗ NonpositiveResolution.cohomologyCat (R.obj (markingSplit x).z)

section
omit [StrandGrammar.FunctorialWiring C]

lemma markedProjection_trivialCover (d : MarkingSplit x) : TrivialCover (h.markedProjection d) :=
  (h.trivialCover d.cut d.fullyMarked.strandsOnly).comp ((TrivialCover.iso _).tensor
      (h.nonpositiveResolution d.fullyMarked.strandsOnly).projects)

lemma π_trivialCover : TrivialCover (h.π x) := h.markedProjection_trivialCover _

lemma π_dark (dx : x.Unmarked) : IsIso (h.π x) := by
  obtain ⟨z, q, c⟩ := complement (proj_id x)
  have ez := (HasProjections.proj_inert c.snd).isEmpty_iff.mpr
    (by rw [c.compl, live_id, Set.compl_univ])
  let d : MarkingSplit x := ⟨x, z, 𝟙 x, q, c, dx, fullyMarked_nil ez⟩
  unfold π
  rw [Subsingleton.elim (markingSplit x) d]
  have : IsIso (R.split c.flip ≫ (R.unit ez).hom ▷ R.obj x) := by
    rw [R.cons _ rfl ez]; infer_instance
  have : IsIso (R.split c.flip) :=
    IsIso.of_isIso_comp_right _ ((R.unit ez).hom ▷ _)
  have : IsIso (R.split d.cut) := by
    change IsIso (R.split c.flip.flip)
    rw [R.flip c.flip]
    infer_instance
  have k : ConcentratedCat (R.obj d.z) := ConcentratedCat.unit.pull (R.unit ez).hom
  have := k.iso (h.nonpositiveResolution d.fullyMarked.strandsOnly).projects
  unfold markedProjection splitMap
  infer_instance

include h in
lemma concentratedCat (lx : x.FullyMarked) : ConcentratedCat (MarkedProduct R x) := by
  let d := markingSplit x
  have ey : IsEmpty (Slot d.y) :=
    ⟨fun i => d.unmarked.no i ((lx.proj d.cut.fst).all i)⟩
  exact (ConcentratedCat.unit.pull (R.unit ey).hom).tensor
    (h.nonpositiveResolution d.fullyMarked.strandsOnly).cohomologyModel_concentratedCat

lemma π_concentratedCat {A : DG.DGCat} (t : StrandsOnly x.context) (k : ConcentratedCat A)
    (f : R.obj x ⟶ A) :
    Factors (h.π x) f := by
  let d := markingSplit x
  have ly := h.nonpositiveResolution (t.proj (cuts_context d.cut).fst)
  let e := ly.projection ⊗ₘ 𝟙 (NonpositiveResolution.cohomologyCat (R.obj d.z))
  have w :=
    (h.markedProjection_trivialCover d).comp (g := e) (ly.projects.tensor (TrivialCover.iso _))
  exact (Factors.factor e rfl).trans ((h.nonpositiveResolution t).factors w
    (ly.cohomologyModel_concentratedCat.tensor (h.nonpositiveResolution d.fullyMarked.strandsOnly).cohomologyModel_concentratedCat) k f)

variable {p : x ⟶ y} {q : x ⟶ z} {A B : DG.DGCat}

lemma factorsProjection (c : Cuts p q) (dy : y.Unmarked) (lz : z.FullyMarked)
    (k : ConcentratedCat B) (u : R.obj y ⟶ A) (v : R.obj z ⟶ B) :
    Factors (h.π x) (splitMap R c u v) := by
  let d : MarkingSplit x := ⟨y, z, p, q, c, dy, lz⟩
  unfold π
  rw [Subsingleton.elim (markingSplit x) d]
  exact Factors.splitMap c (Factors.iso _ _)
    ((h.nonpositiveResolution lz.strandsOnly).factors_projection k v)

lemma factorsProjection_back (c : Cuts p q) (dy : y.Unmarked) (lz : z.FullyMarked)
    (k : ConcentratedCat B) {v : R.obj z ⟶ B} (w : TrivialCover v) :
    Factors (splitMap R c (𝟙 _) v) (h.π x) := by
  let d : MarkingSplit x := ⟨y, z, p, q, c, dy, lz⟩
  unfold π
  rw [Subsingleton.elim (markingSplit x) d]
  have t := h.nonpositiveResolution lz.strandsOnly
  exact Factors.splitMap c (.self _) (t.factors w k t.cohomologyModel_concentratedCat _)

lemma fullyMarked_split (c : Cuts p q) (lz : z.FullyMarked) :
    Factors (h.π x) (splitMap R c (h.π y) (h.π z)) ∧
    Factors (splitMap R c (h.π y) (h.π z)) (h.π x) := by
  let d := markingSplit y
  obtain ⟨t, _, _, _, g, e, r, s⟩ := rotate_right c d.cut
  let v := (h.nonpositiveResolution d.fullyMarked.strandsOnly).projection
  have k :=
    (h.nonpositiveResolution d.fullyMarked.strandsOnly).cohomologyModel_concentratedCat.tensor
      (h.concentratedCat lz)
  have l := fullyMarked_cut e d.fullyMarked lz
  have w := splitMap_assoc (R := R) d.cut e c g rfl r s (𝟙 _) v (h.π z)
  constructor
  · refine (Factors.post_iso (α_ (R.obj d.y) (NonpositiveResolution.cohomologyCat (R.obj d.z))
          (MarkedProduct R z)).hom).mp ?_
    change Factors _ (splitMap R c (splitMap R d.cut (𝟙 _) v) _ ≫ (α_ _ _ _).hom)
    rw [w]
    exact h.factorsProjection g d.unmarked l k _ _
  · exact (Factors.factor _ w).trans (h.factorsProjection_back g d.unmarked l k
      ((h.trivialCover e lz.strandsOnly).comp ((h.nonpositiveResolution d.fullyMarked.strandsOnly).projects.tensor h.π_trivialCover)))

lemma dark_split (c : Cuts p q) (dy : y.Unmarked) (u : R.obj y ⟶ A) :
    Factors (h.π x) (splitMap R c u (h.π z)) := by
  let d := markingSplit z
  obtain ⟨t, _, _, _, f, e, l, m⟩ := rotate_left c d.cut
  let v := (h.nonpositiveResolution d.fullyMarked.strandsOnly).projection
  change Factors _ (splitMap R c u (splitMap R d.cut (𝟙 _) v))
  rw [← splitMap_assoc e d.cut f c l m rfl]
  exact (h.factorsProjection f (unmarked_cut e dy d.unmarked) d.fullyMarked
      (h.nonpositiveResolution d.fullyMarked.strandsOnly).cohomologyModel_concentratedCat _ _).post _

lemma split (c : Cuts p q) :
    Factors (h.π x) (splitMap R c (h.π y) (h.π z)) := by
  let d := markingSplit z
  obtain ⟨t, _, _, _, f, e, l, m⟩ := rotate_left c d.cut
  let v := (h.nonpositiveResolution d.fullyMarked.strandsOnly).projection
  change Factors _ (splitMap R c (h.π y) (splitMap R d.cut (𝟙 _) v))
  rw [← splitMap_assoc e d.cut f c l m rfl]
  apply Factors.post
  refine (h.fullyMarked_split f d.fullyMarked).1.trans (Factors.splitMap f ?_ ?_)
  · exact (h.dark_split e.flip d.unmarked (𝟙 _)).trans (by
      rw [splitMap_flip]
      exact ⟨inv _, by rw [assoc,IsIso.hom_inv_id,comp_id]⟩)
  · exact h.π_concentratedCat d.fullyMarked.strandsOnly
      (h.nonpositiveResolution d.fullyMarked.strandsOnly).cohomologyModel_concentratedCat _

end

lemma active {f : x ⟶ y} (a : Active f) :
    Factors (h.π x) (R.map a ≫ h.π y) := by
  let d := markingSplit y
  obtain ⟨_, p, l, hp, b, e⟩ := HasProjections.factor (f ≫ d.p)
  obtain ⟨z, q, r, hq, k, t⟩ := HasProjections.factor (f ≫ d.q)
  have c : Cuts p q := ⟨hp, hq, by
    rw [← k.live_comp q, t, ← b.live_comp p, e]
    exact a.comp_live_compl d.cut.compl⟩
  change Factors _ (R.map a ≫ h.markedProjection d)
  rw [markedProjection, splitMap, R.natural_assoc c d.cut a b k e.symm t.symm,
      tensorHom_comp_tensorHom]
  have := h.π_dark (d.unmarked.pre b)
  exact (h.split c).trans (Factors.splitMap c (Factors.iso _ _)
    (h.π_concentratedCat (d.fullyMarked.strandsOnly.pre ((active_context _).mpr k))
      (h.nonpositiveResolution d.fullyMarked.strandsOnly).cohomologyModel_concentratedCat _))

end GradedSplitting

end

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory Category MonoidalCategory
open BigradedDG OAI.Algebra.BigradedComplex
open DG OAI.Geometry.Skein.WeightedTangle.PortAction
  OAI.Geometry.Skein.WeightedTangle.PortAction.StrandGrammar
  OAI.Geometry.Skein.WeightedTangle.PortAction.PortShape

universe u v w t

variable {I : Type u} [Category.{v} I]
  {C : I → Type w} [∀ i, SubstitutionSystem.{t} (C i)] [∀ i, StrandGrammar (C i)]
  [IndexedSubstitution C] [StrandGrammar.FunctorialWiring C]

open DG.DGCat MarkedContext

structure MarkedGrading (P : SplitDiagram (MarkedContext C) DG.DGCat) : Prop where
  concentratedCat (x : MarkedContext C) (l : x.FullyMarked) : ConcentratedCat (P.obj x)
  split {x y z : MarkedContext C} {p : x ⟶ y} {q : x ⟶ z}
    (c : Cuts p q) (l : z.FullyMarked) : IsIso (P.split c)

structure MarkedQuotient (R : SplitDiagram (TotalContext C) DG.DGCat) where
  P : SplitDiagram (MarkedContext C) DG.DGCat
  π : (before C).obj R ⟶ P
  fullyMarked : MarkedGrading P
  trivialCover (x : MarkedContext C) : TrivialCover (π.app x)
  dark (x : MarkedContext C) (d : x.Unmarked) : IsIso (π.app x)
  universal {Q : SplitDiagram (MarkedContext C) DG.DGCat} (l : MarkedGrading Q) (f : (before C).obj R ⟶ Q) :
    ∃ g : P ⟶ Q, π ≫ g = f

namespace GradedSplitting

variable {R Q : SplitDiagram (MarkedContext C) DG.DGCat} (h : GradedSplitting R)

def quotientDiagram : QuotientDiagram R where
  obj := MarkedProduct R
  π := h.π
  epi _ := h.π_trivialCover.epi
  blank _ e := h.π_dark (unmarked_nil e)
  active a := h.active a
  split c := h.split c

lemma fullyMarked : MarkedGrading h.quotientDiagram.raw where
  concentratedCat _ l := h.concentratedCat l
  split {x y z _ _} c l := by
    let s := h.quotientDiagram.hom
    have : Epi (s.app x) := h.quotientDiagram.epi x
    have : Epi (s.app x ≫ h.quotientDiagram.raw.split c) := by
      rw [s.split]
      exact ((h.trivialCover c l.strandsOnly).comp (h.π_trivialCover.tensor h.π_trivialCover)).epi
    apply Factors.iso_right (p := s.app x)
    rw [s.split]
    exact (h.fullyMarked_split c l).2

lemma universal (k : MarkedGrading Q) (f : R ⟶ Q) :
    ∃ g, h.quotientDiagram.hom ≫ g = f := by
  refine ObjectwiseEpi.desc h.quotientDiagram.epi f ?_
  intro x
  let d := markingSplit x
  have := k.split d.cut d.fullyMarked
  rw [← Factors.post_iso (Q.split d.cut), f.split]
  exact h.factorsProjection d.cut d.unmarked d.fullyMarked (k.concentratedCat _ d.fullyMarked) _ _

end GradedSplitting

def ReducedDiagram.markedQuotient {R : SplitDiagram (TotalContext C) DG.DGCat}
    (h : ReducedDiagram R) :
    MarkedQuotient R where
  P := h.gradedSplitting.quotientDiagram.raw
  π := h.gradedSplitting.quotientDiagram.hom
  fullyMarked := h.gradedSplitting.fullyMarked
  trivialCover _ := h.gradedSplitting.π_trivialCover
  dark _ := h.gradedSplitting.π_dark
  universal := h.gradedSplitting.universal

end

end OAI.CategoryTheory.StrictBar
