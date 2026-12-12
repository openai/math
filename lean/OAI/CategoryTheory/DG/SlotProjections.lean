import Mathlib.CategoryTheory.MorphismProperty.Composition
import Mathlib.Data.Fintype.Powerset

/-!
A diagram shape assigns finite sets of slots to objects and admits projections onto subsets. Marking
slots allows constants to be substituted for inputs.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Functor

universe v v' v'' u u' u''

/-- Category over finite pointed sets. Slot type fixed in `Type`. -/
class HasSlots (J : Type u) [Category.{v} J] where
  Slot (x : J) : Type
  [finite (x : J) : Finite (Slot x)]
  slotMap {x y : J} (f : x ⟶ y) : Slot x → Option (Slot y)
  slotMap_id {x : J} (s : Slot x) : slotMap (𝟙 _) s = some s
  slotMap_comp {x y z : J} (f : x ⟶ y) (g : y ⟶ z) (s : Slot x) :
    slotMap (f ≫ g) s = (slotMap f s).bind (slotMap g)

attribute [instance] HasSlots.finite
attribute [simp] HasSlots.slotMap_id HasSlots.slotMap_comp

export HasSlots (Slot slotMap slotMap_id slotMap_comp)

section

variable {J : Type u} [Category.{v} J] [HasSlots J] {x y z : J}

def Active (f : x ⟶ y) : Prop := ∀ s, ∃ t, slotMap f s = some t

def Inert (f : x ⟶ y) : Prop := ∀ t, ∃! s, slotMap f s = some t

def live (f : x ⟶ y) : Set (Slot x) :=
  {s | ∃ t, slotMap f s = some t}

@[simp] theorem Active.id (x : J) : Active (𝟙 x) :=
  fun s => ⟨s, slotMap_id s⟩

theorem Active.comp {f : x ⟶ y} {g : y ⟶ z} (hf : Active f) (hg : Active g) :
    Active (f ≫ g) := by
  intro s
  obtain ⟨t, ht⟩ := hf s
  simpa [ht] using hg t

end

@[ext] structure ActiveCat (J : Type u) [Category.{v} J] [HasSlots J] where
  underlying : J

namespace ActiveCat

variable {J : Type u} [Category.{v} J] [HasSlots J]

@[ext] structure Hom (x y : ActiveCat J) where
  underlying : x.underlying ⟶ y.underlying
  active : Active underlying

instance : Category.{v} (ActiveCat J) where
  Hom := Hom
  id x := ⟨𝟙 x.underlying, Active.id _⟩
  comp f g := ⟨f.underlying ≫ g.underlying, f.active.comp g.active⟩

@[simp] theorem underlying_id (x : ActiveCat J) : (𝟙 x : x ⟶ x).underlying = 𝟙 _ := rfl

@[simp] theorem underlying_comp {x y z : ActiveCat J} (f : x ⟶ y) (g : y ⟶ z) :
    (f ≫ g).underlying = f.underlying ≫ g.underlying := rfl

end ActiveCat

class HasProjections (J : Type u) [Category.{v} J] extends HasSlots J where
  Projects : MorphismProperty J
  [proj_mult : Projects.IsMultiplicative]
  proj_inert : ∀ {x y : J} {p : x ⟶ y}, Projects p → Inert p
  proj_exists (x : J) (s : Set (Slot x)) :
    ∃ (y : J) (p : x ⟶ y), Projects p ∧ live p = s
  proj_unique : ∀ {x y z : J} {p : x ⟶ y} {q : x ⟶ z},
    Projects p → Projects q → live p = live q → ∃ e : y = z, p ≫ eqToHom e = q
  proj_epi : ∀ {x y : J} {p : x ⟶ y}, Projects p → Epi p
  factor {x y : J} (f : x ⟶ y) :
    ∃ (z : J) (p : x ⟶ z) (a : z ⟶ y), Projects p ∧ Active a ∧ p ≫ a = f

attribute [instance] HasProjections.proj_mult
export HasProjections (Projects)

variable {J : Type u} [Category.{v} J] [HasProjections J]

/-- Complementary projection arrows. -/
structure Cuts {x a b : J} (p : x ⟶ a) (q : x ⟶ b) : Prop where
  fst : Projects p
  snd : Projects q
  compl : live q = (live p)ᶜ

theorem Cuts.flip {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (h : Cuts p q) :
    Cuts q p :=
  ⟨h.snd, h.fst, by rw [h.compl, compl_compl]⟩

variable {K : Type u'} [Category.{v'} K] [HasProjections K]

structure PreservesCuts (F : J ⥤ K) : Prop where
  active : ∀ {x y : J} {f : x ⟶ y}, Active f → Active (F.map f)
  blank (x : J) : IsEmpty (Slot x) → IsEmpty (Slot (F.obj x))
  projects : ∀ {x y : J} {p : x ⟶ y}, Projects p → Projects (F.map p)
  cuts : ∀ {x a b : J} {p : x ⟶ a} {q : x ⟶ b}, Cuts p q → Cuts (F.map p) (F.map q)

structure PreservesSlots (F : J ⥤ K) : Prop extends PreservesCuts F where
  slots : ∃ e : ∀ x, Slot x ≃ Slot (F.obj x), ∀ {x y : J} (f : x ⟶ y) (s : Slot x),
    slotMap (F.map f) (e x s) = (slotMap f s).map (e y)

variable {F : J ⥤ K}

@[simps]
def PreservesCuts.activeCat (h : PreservesCuts F) : ActiveCat J ⥤ ActiveCat K where
  obj x := ⟨F.obj x.underlying⟩
  map f := ⟨F.map f.underlying, h.active f.active⟩

theorem PreservesCuts.id (J : Type u) [Category.{v} J] [HasProjections J] :
    PreservesCuts (𝟭 J) := by constructor <;> simp

theorem PreservesSlots.id (J : Type u) [Category.{v} J] [HasProjections J] :
    PreservesSlots (𝟭 J) :=
  ⟨PreservesCuts.id _, fun _ => Equiv.refl _, by
    intro x y f s
    change slotMap f s = (slotMap f s).map (fun s => s)
    cases slotMap f s <;> rfl⟩

variable {L : Type u''} [Category.{v''} L] [HasProjections L] {G : K ⥤ L}

theorem PreservesCuts.comp (h : PreservesCuts F) (k : PreservesCuts G) :
    PreservesCuts (F ⋙ G) where
  active a := k.active (h.active a)
  blank _ e := k.blank _ (h.blank _ e)
  projects a := k.projects (h.projects a)
  cuts c := k.cuts (h.cuts c)

theorem PreservesSlots.comp (h : PreservesSlots F) (k : PreservesSlots G) :
    PreservesSlots (F ⋙ G) := by
  obtain ⟨f, hf⟩ := h.slots
  obtain ⟨g, hg⟩ := k.slots
  exact ⟨h.toPreservesCuts.comp k.toPreservesCuts, fun x => (f x).trans (g _), by
    intro x y l s
    change slotMap (G.map (F.map l)) (g (F.obj x) (f x s)) =
      (slotMap l s).map (g (F.obj y) ∘ f y)
    rw [hg, hf]
    cases slotMap l s <;> rfl⟩

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category

universe v v' u u'

variable {J : Type u} [Category.{v} J] {A : Type u'} [Category.{v'} A]

theorem PreservesSlots.of_slotMap [HasProjections J] [HasProjections A] (F : J ⥤ A)
    (e : ∀ x, Slot x ≃ Slot (F.obj x))
    (hits : ∀ {x y : J} (f : x ⟶ y) i j, slotMap (F.map f) (e x i) = some (e y j) ↔ slotMap f i =
        some j)
    (p : ∀ {x y : J} (f : x ⟶ y), Projects f → Projects (F.map f)) : PreservesSlots F := by
  have life {x y : J} (f : x ⟶ y) (i) : e x i ∈ live (F.map f) ↔ i ∈ live f := by
    change (∃ j, slotMap (F.map f) (e x i) = some j) ↔ (∃ j, slotMap f i = some j)
    rw [(e y).surjective.exists]
    exact exists_congr fun j => hits f i j

  exact
    { active := by
        intro x y f h i
        obtain ⟨i, rfl⟩ := (e x).surjective i
        exact (life f i).mpr (h i)
      blank := fun x h => ⟨fun i => h.false ((e x).symm i)⟩
      projects := p _
      cuts := by
        intro x a b f g h
        refine ⟨p _ h.fst, p _ h.snd, ?_⟩
        ext i; obtain ⟨i, rfl⟩ := (e x).surjective i
        rw [Set.mem_compl_iff, life, life, h.compl]
        rfl
      slots := ⟨e, by
        intro x y f i
        cases h : slotMap f i with
        | none =>
          cases h' : slotMap (F.map f) (e x i) with
          | none => rfl
          | some t =>
            obtain ⟨t, rfl⟩ := (e y).surjective t
            rw [hits, h] at h'
            contradiction
        | some j => exact (hits ..).mpr h⟩ }

/-- Cells, each optionally marked. If a cell contributes into a marked cell, it must itself be
marked. -/
structure MarkedSlots (J : Type u) [Category.{v} J] where
  Cell (x : J) : Type
  [finite (x : J) : Finite (Cell x)]
  hit {x y : J} : (x ⟶ y) → Cell x → Cell y → Prop
  unique {x y : J} {f : x ⟶ y} {i j k} : hit f i j → hit f i k → j = k
  hit_id {x : J} (i j) : hit (𝟙 x) i j ↔ i = j
  hit_comp {x y z : J} (f : x ⟶ y) (g : y ⟶ z) i k :
    hit (f ≫ g) i k ↔ ∃ j, hit f i j ∧ hit g j k
  mark (x : J) : Set (Cell x)
  marked_preimage {x y : J} {f : x ⟶ y} {i j} : hit f i j → j ∈ mark y → i ∈ mark x

attribute [instance] MarkedSlots.finite

namespace MarkedSlots

def ofHasSlots [HasSlots J] (mark : ∀ x : J, Set (Slot x))
    (locked : ∀ {x y : J} {f : x ⟶ y} {i j}, slotMap f i = some j → j ∈ mark y → i ∈ mark x) :
    MarkedSlots J where
  Cell := Slot
  hit f i j := slotMap f i = some j
  unique h h' := Option.some.inj (h.symm.trans h')
  hit_id i j := by rw [slotMap_id, Option.some.injEq]
  hit_comp f g i k := by rw [slotMap_comp, Option.bind_eq_some_iff]
  mark := mark
  marked_preimage := locked

variable (s : MarkedSlots J)

def pull (q : A ⥤ J) : MarkedSlots A where
  Cell x := s.Cell (q.obj x)
  hit f := s.hit (q.map f)
  unique := s.unique
  hit_id i j := by rw [q.map_id, s.hit_id]
  hit_comp f g i k := by rw [q.map_comp, s.hit_comp]
  mark x := s.mark (q.obj x)
  marked_preimage := s.marked_preimage

variable {x y z : J}

def preimage (f : x ⟶ y) (T : Set (s.Cell y)) : Set (s.Cell x) :=
  { i | ∃ j, s.hit f i j ∧ j ∈ T }

theorem preimage_mono (f : x ⟶ y) {T T' : Set (s.Cell y)} (h : T ⊆ T') :
    s.preimage f T ⊆ s.preimage f T' :=
  fun _ ⟨j, h₁, h₂⟩ => ⟨j, h₁, h h₂⟩

theorem preimage_hit {f : x ⟶ y} {i j} {T : Set (s.Cell y)} (h : s.hit f i j) :
    i ∈ s.preimage f T ↔ j ∈ T := by
  constructor
  · rintro ⟨k, hk, hT⟩
    rwa [s.unique h hk]
  · exact fun hT => ⟨j, h, hT⟩

theorem preimage_id (S : Set (s.Cell x)) : s.preimage (𝟙 x) S = S :=
  Set.ext fun i => s.preimage_hit ((s.hit_id i i).mpr rfl)

theorem preimage_comp (f : x ⟶ y) (g : y ⟶ z) (T : Set (s.Cell z)) :
    s.preimage (f ≫ g) T = s.preimage f (s.preimage g T) := by
  ext i
  simp only [preimage, Set.mem_ofPred_eq, s.hit_comp]
  exact ⟨fun ⟨k, ⟨j, h, h'⟩, t⟩ => ⟨j, h, k, h', t⟩,
    fun ⟨j, h, k, h', t⟩ => ⟨k, ⟨j, h, h'⟩, t⟩⟩

theorem preimage_inter (f : x ⟶ y) (T U : Set (s.Cell y)) :
    s.preimage f (T ∩ U) = s.preimage f T ∩ s.preimage f U := by
  apply Set.Subset.antisymm
  · exact Set.subset_inter (s.preimage_mono f Set.inter_subset_left)
      (s.preimage_mono f Set.inter_subset_right)
  · rintro i ⟨⟨j, h, ht⟩, hu⟩
    exact ⟨j, h, ht, (s.preimage_hit h).mp hu⟩

end MarkedSlots

structure SlotSubset (s : MarkedSlots J) where
  base : J
  subset : Set (s.Cell base)

namespace SlotSubset

variable {s : MarkedSlots J}

@[ext] structure Hom (x y : SlotSubset s) where
  base : x.base ⟶ y.base
  domain : Set (s.Cell x.base)
  sub : domain ⊆ x.subset
  domain_subset : domain ⊆ s.preimage base y.subset
  markedCompl : s.preimage base y.subset ⊆ domain ∪ s.mark x.base

variable {x y z : SlotSubset s}

instance : Category.{v} (SlotSubset s) where
  Hom := Hom
  id x := {
    base := 𝟙 _
    domain := x.subset
    sub := Set.Subset.rfl
    domain_subset := by rw [s.preimage_id]
    markedCompl := by rw [s.preimage_id]; exact Set.subset_union_left }
  comp f g := {
    base := f.base ≫ g.base
    domain := f.domain ∩ s.preimage f.base g.domain
    sub := Set.inter_subset_left.trans f.sub
    domain_subset := by
      rw [s.preimage_comp]
      exact Set.inter_subset_right.trans (s.preimage_mono _ g.domain_subset)
    markedCompl := by
      rw [s.preimage_comp]
      rintro i ⟨j, h, hj⟩
      rcases g.markedCompl hj with hj' | hj'
      · rcases f.markedCompl ⟨j, h, g.sub hj'⟩ with hi | hi
        · exact .inl ⟨hi, j, h, hj'⟩
        · exact .inr hi
      · exact .inr (s.marked_preimage h hj') }
  id_comp f := Hom.ext (id_comp _) (by dsimp; rw [s.preimage_id, Set.inter_eq_self_of_subset_right f.sub])
  comp_id f := Hom.ext (comp_id _) (Set.inter_eq_self_of_subset_left f.domain_subset)
  assoc f g h := Hom.ext (assoc ..) (by dsimp; rw [s.preimage_comp, s.preimage_inter, Set.inter_assoc])

theorem base_id (x : SlotSubset s) : (𝟙 x : x ⟶ x).base = 𝟙 _ := rfl

theorem base_comp (f : x ⟶ y) (g : y ⟶ z) : (f ≫ g).base = f.base ≫ g.base := rfl

theorem domain_id (x : SlotSubset s) : (𝟙 x : x ⟶ x).domain = x.subset := rfl

theorem domain_comp (f : x ⟶ y) (g : y ⟶ z) :
    (f ≫ g).domain = f.domain ∩ s.preimage f.base g.domain := rfl

open Classical in
private def route (f : x ⟶ y) (i : x.subset) : Option y.subset :=
  if h : i.val ∈ f.domain then
    some ⟨(f.domain_subset h).choose, (f.domain_subset h).choose_spec.2⟩
  else none

private theorem route_iff (f : x ⟶ y) (i : x.subset) (j : y.subset) :
    route f i = some j ↔ s.hit f.base i j ∧ i.val ∈ f.domain := by
  unfold route
  split
  next h =>
    rw [Option.some.injEq]
    exact ⟨by rintro rfl; exact ⟨(f.domain_subset h).choose_spec.1, h⟩,
      fun h' => Subtype.ext (s.unique (f.domain_subset h).choose_spec.1 h'.1)⟩
  next h => simp [h]

instance : HasSlots (SlotSubset s) where
  Slot x := x.subset
  slotMap := route
  slotMap_id i := by rw [route_iff, base_id, s.hit_id, domain_id]; exact ⟨rfl, i.2⟩
  slotMap_comp {x y z} f g i := by
    ext k
    simp only [route_iff, Option.bind_eq_some_iff, base_comp, s.hit_comp, domain_comp]
    constructor
    · rintro ⟨⟨j, h, h'⟩, hi, hj⟩
      have hj' := (s.preimage_hit h).mp hj
      exact ⟨⟨j, g.sub hj'⟩, ⟨h, hi⟩, h', hj'⟩
    · rintro ⟨j, ⟨h, hi⟩, h', hj⟩
      exact ⟨⟨j, h, h'⟩, hi, j, h, hj⟩

theorem slotMap_iff (f : x ⟶ y) (i : Slot x) (j : Slot y) :
    slotMap f i = some j ↔ s.hit f.base i.val j.val ∧ i.val ∈ f.domain :=
  route_iff f i j

theorem mem_live (f : x ⟶ y) (i : Slot x) :
    i ∈ live f ↔ i.val ∈ f.domain := by
  simp only [live, Set.mem_ofPred_eq, slotMap_iff]
  constructor
  · exact fun ⟨_, _, h⟩ => h
  · intro h
    obtain ⟨j, hit, hj⟩ := f.domain_subset h
    exact ⟨⟨j, hj⟩, hit, h⟩

theorem image_live (f : x ⟶ y) : (fun i : Slot x => i.val) '' live f = f.domain :=
  Set.ext fun i => ⟨by rintro ⟨j, hj, rfl⟩; exact (mem_live f _).mp hj,
    fun h => ⟨⟨i, f.sub h⟩, (mem_live f _).mpr h, rfl⟩⟩

theorem active_iff (f : x ⟶ y) : Active f ↔ f.domain = x.subset :=
  ⟨fun h => Set.Subset.antisymm f.sub (fun _ hi => (mem_live f ⟨_, hi⟩).mp (h _)),
    fun h i => (mem_live f i).mpr (h.symm ▸ i.2)⟩

def proj (x : SlotSubset s) (T : Set (s.Cell x.base)) (h : T ⊆ x.subset) :
    x ⟶ ⟨x.base, T⟩ where
  base := 𝟙 _
  domain := T
  sub := h
  domain_subset := by dsimp; rw [s.preimage_id]
  markedCompl := by dsimp; rw [s.preimage_id]; exact Set.subset_union_left

inductive Proj (x : SlotSubset s) : {y : SlotSubset s} → (x ⟶ y) → Prop
  | mk (T : Set (s.Cell x.base)) (h : T ⊆ x.subset) : Proj x (x.proj T h)

section
variable (x) (T : Set (s.Cell x.base)) (h : T ⊆ x.subset)

theorem proj_comp_base (g : (⟨x.base, T⟩ : SlotSubset s) ⟶ y) :
    (x.proj T h ≫ g).base = g.base := id_comp _

theorem proj_comp_domain (g : (⟨x.base, T⟩ : SlotSubset s) ⟶ y) :
    (x.proj T h ≫ g).domain = g.domain := by
  change T ∩ s.preimage (𝟙 _) g.domain = g.domain
  rw [s.preimage_id]
  exact Set.inter_eq_self_of_subset_right g.sub

theorem slotMap_proj_iff (i : Slot x) (j : Slot (⟨x.base, T⟩ : SlotSubset s)) :
    slotMap (x.proj T h) i = some j ↔ i.val = j.val := by
  rw [slotMap_iff]
  change s.hit (𝟙 _) _ _ ∧ i.val ∈ T ↔ _
  rw [s.hit_id, and_iff_left_iff_imp]
  exact fun e => e.symm ▸ j.2

end

instance : HasProjections (SlotSubset s) where
  Projects x _ := Proj x
  proj_mult := {
    id_mem x := Proj.mk x.subset Set.Subset.rfl
    comp_mem := by
      rintro x _ _ _ _ ⟨T, h⟩ ⟨V, k⟩
      have e : x.proj T h ≫ proj _ V k = x.proj V (Set.Subset.trans k h) :=
        Hom.ext (proj_comp_base ..) (proj_comp_domain ..)
      rw [e]
      exact Proj.mk _ _ }
  proj_inert := by
    rintro x _ _ ⟨T, h⟩ j
    exact ⟨⟨j.val, h j.2⟩, (slotMap_proj_iff ..).mpr rfl,
      fun _ e => Subtype.ext ((slotMap_proj_iff x T h _ j).mp e)⟩
  proj_exists := by
    intro x L
    have h : (fun i : Slot x => i.val) '' L ⊆ x.subset := by rintro _ ⟨i,_,rfl⟩; exact i.2
    exact ⟨_, _, Proj.mk _ h, Set.ext fun i =>
      (mem_live _ i).trans ⟨fun ⟨k, hk, e⟩ => (Subtype.ext e : k = i) ▸ hk,
        fun hi => ⟨i, hi, rfl⟩⟩⟩
  proj_unique := by
    rintro x _ _ _ _ ⟨T, h⟩ ⟨V, k⟩ e
    have : T = V := by
      change (x.proj T h).domain = (x.proj V k).domain
      rw [← image_live, ← image_live, e]
    cases this
    exact ⟨rfl, comp_id _⟩
  proj_epi := by
    rintro x _ _ ⟨T, h⟩
    constructor
    intro z f g e
    apply Hom.ext
    · simpa only [proj_comp_base] using congrArg Hom.base e
    · simpa only [proj_comp_domain] using congrArg Hom.domain e

  factor {x y} f := by
    exact ⟨⟨x.base, f.domain⟩, _, ⟨f.base, f.domain, Set.Subset.rfl, f.domain_subset,
          f.markedCompl⟩, Proj.mk _ f.sub,
      (active_iff _).mpr rfl, Hom.ext (proj_comp_base ..) (proj_comp_domain ..)⟩

theorem projects_proj (x : SlotSubset s) (T : Set (s.Cell x.base)) (h : T ⊆ x.subset) :
    Projects (x.proj T h) := Proj.mk T h

theorem blank_iff (x : SlotSubset s) : IsEmpty (Slot x) ↔ x.subset = ∅ := by
  constructor
  · exact fun h => Set.eq_empty_iff_forall_notMem.mpr fun i hi => h.false ⟨i, hi⟩
  · intro h
    exact ⟨fun i => Set.eq_empty_iff_forall_notMem.mp h _ i.2⟩

def forget (s : MarkedSlots J) : SlotSubset s ⥤ J where
  obj := base
  map := Hom.base

variable {x y : ActiveCat (SlotSubset s)}

theorem activeCat_ext {f g : x ⟶ y} (e : f.underlying.base = g.underlying.base) : f = g :=
  ActiveCat.Hom.ext (Hom.ext e (by rw [(active_iff _).mp f.active, (active_iff _).mp g.active]))

theorem activeCat_domainSubset (f : x ⟶ y) :
    x.underlying.subset ⊆ s.preimage f.underlying.base y.underlying.subset := by
  rw [← (active_iff _).mp f.active]
  exact f.underlying.domain_subset

theorem activeCat_markedCompl (f : x ⟶ y) :
    s.preimage f.underlying.base y.underlying.subset ⊆ x.underlying.subset ∪
      s.mark x.underlying.base := by
  rw [← (active_iff _).mp f.active]
  exact f.underlying.markedCompl

def active (f : x.underlying.base ⟶ y.underlying.base)
    (spent : x.underlying.subset ⊆ s.preimage f y.underlying.subset)
    (hMarked : s.preimage f y.underlying.subset ⊆ x.underlying.subset ∪ s.mark x.underlying.base) : x ⟶
      y :=
  ⟨⟨f, x.underlying.subset, Set.Subset.rfl, spent, hMarked⟩, (active_iff _).mpr rfl⟩

def exactActive (f : x.underlying.base ⟶ y.underlying.base)
    (spent : s.preimage f y.underlying.subset = x.underlying.subset) : x ⟶ y :=
  active f spent.ge (spent.le.trans Set.subset_union_left)

end SlotSubset

namespace MarkedSlots
open SlotSubset
variable (s : MarkedSlots J) (q : A ⥤ J)

def send : SlotSubset (s.pull q) ⥤ SlotSubset s where
  obj x := ⟨q.obj x.base, x.subset⟩
  map f := ⟨q.map f.base, f.domain, f.sub, f.domain_subset, f.markedCompl⟩
  map_id _ := Hom.ext (q.map_id _) rfl
  map_comp _ _ := Hom.ext (q.map_comp ..) rfl

theorem send_proj (x : SlotSubset (s.pull q)) (T) (h) :
    (s.send q).map (x.proj T h) = ((s.send q).obj x).proj T h :=
  Hom.ext (q.map_id _) rfl

theorem preservesSlots_send : PreservesSlots (s.send q) := by
  refine PreservesSlots.of_slotMap _ (fun x => Equiv.refl _) (fun f i j => ?_) ?_
  · rw [slotMap_iff, slotMap_iff]
    rfl
  · rintro x _ _ ⟨T, h⟩
    rw [send_proj]
    exact projects_proj _ _ _

end MarkedSlots

end

end OAI.CategoryTheory.DG
