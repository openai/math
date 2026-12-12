import OAI.Geometry.Skein.WeightedTangle.PortAction.Insertion

/-!
Objects are site contexts with signed weights on their pins. Arrows encode compatible forests.
-/

namespace OAI.CategoryTheory.StrictBar

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory Category
open DG OAI.Geometry.Skein.WeightedTangle.PortAction
  OAI.Geometry.Skein.WeightedTangle.PortAction.StrandGrammar
  OAI.Geometry.Skein.WeightedTangle.PortAction.PortShape

universe u v w t

variable {I : Type u} [Category.{v} I]
  {C : I → Type w} [∀ i, SubstitutionSystem.{t} (C i)] [∀ i, StrandGrammar (C i)]
  [IndexedSubstitution C] [StrandGrammar.FunctorialWiring C]

open DG.SubstitutionSystem

abbrev portShape (x : TotalContext C) (i : Slot x) : PortShape :=
  shape (x.fiber.color i)

variable {x y z : TotalContext C}

abbrev forest (f : x ⟶ y) (j : Slot y) : Wiring (Slot x) :=
  wiring (x := ((IndexedSubstitution.indexedCat C).act f.base).obj x.fiber) (f.fiber.term j)

omit [StrandGrammar.FunctorialWiring C] in
lemma forest_slotMap (f : x ⟶ y) (i : Slot x) (j : Slot y) :
    i ∈ (forest f j).used ↔ slotMap f i = some j := by
  rw [forest, support]
  exact (TermContext.slotMap_some_iff f.fiber ..).symm

lemma forest_valid (f : x ⟶ y) (j : Slot y) :
    (forest f j).Valid (portShape x) (portShape y j) := by
  have e : (portShape x) =
      (fun i => shape (IndexedSubstitution.carry f.base (x.fiber.color i))) :=
    funext fun i => (FunctorialWiring.shape_carry f.base _).symm
  rw [e]
  have := valid (f.fiber.term j)
  exact this

omit [Category.{v} I] [IndexedSubstitution C] [StrandGrammar.FunctorialWiring C] in
lemma cast_forest {i : I} {n : ℕ} {c d : Fin n → C i}
    {Y : TermContext (C i)} (e : (⟨n, c⟩ : TermContext (C i)) = ⟨n, d⟩)
    (f : ((⟨n, d⟩ : TermContext (C i)) ⟶ Y)) (j) :
    wiring ((Grothendieck.castSrc e f).term j) = wiring (f.term j) := by
  obtain rfl : c = d := by injection e
  rfl

lemma forest_comp (f : x ⟶ y) (g : y ⟶ z) (k : Slot z) :
    forest (f ≫ g) k = (forest g k).sub (forest f) := by
  let r {i j : I} (h : i ⟶ j) := (IndexedSubstitution.indexedCat C).act h
  let e : (r (f.base ≫ g.base)).obj x.fiber =
      (r g.base).obj ((r f.base).obj x.fiber) := by unfold r; simp
  have t := cast_forest (C := C) e ((r g.base).map f.fiber ≫ g.fiber) k
  refine t.trans ?_
  · rw [TermContext.term_comp, wiring_sub]
    refine congrArg (forest g k).sub (funext fun j => ?_)
    exact FunctorialWiring.wiring_carry g.base (f.fiber.term j)

abbrev fiberIncl (C : I → Type w) [∀ i, SubstitutionSystem.{t} (C i)] [IndexedSubstitution C] :=
  Grothendieck.fiberInclusion (IndexedSubstitution.indexedCat C)

omit [StrandGrammar.FunctorialWiring C] in
lemma forest_fiberIncl {i : I} {X Y : TermContext (C i)} (f : X ⟶ Y) (j) :
    forest ((fiberIncl C i).map f) j = wiring (f.term j) := by
  let e : (((IndexedSubstitution.indexedCat C).act (𝟙 i)).obj X) = X := by simp
  have := cast_forest (C := C) e f j
  exact this

omit [StrandGrammar.FunctorialWiring C] in
lemma forest_proj {f : x ⟶ y} (hf : Projects f) {i j} (h : slotMap f i = some j) :
    portShape x i = portShape y j ∧ forest f j = Wiring.var (portShape x) i := by
  rcases hf with ⟨_, r, hr⟩
  rw [Grothendieck.slotMap_fiberInclusion] at h
  have e : i = r j :=
    Set.mem_singleton_iff.mp (by simpa using (TermContext.slotMap_some_iff ..).mp h)
  subst i
  exact ⟨rfl, (forest_fiberIncl ..).trans (wiring_var ..)⟩

omit [StrandGrammar.FunctorialWiring C] [∀ i, StrandGrammar (C i)] in
lemma slotMap_move {T : I ⥤ I} (s : IndexedSubstitution.Map C C T) (f : x ⟶ y) (i : Slot x) :
    slotMap (s.totalMap.map f) i = slotMap f i :=
  (s.strictOnSlots.slotMaps f i).trans (congrFun Option.map_id _)

omit [StrandGrammar.FunctorialWiring C] in
lemma forest_flip {T : I ⥤ I} (s : IndexedSubstitution.Map C C T) (hs : PreservesWiring true s)
    (f : x ⟶ y) (j : Slot y) :
    forest (s.totalMap.map f) j = (forest f j).mirror := by
  have t := cast_forest (C := C) (s.change.agree f.base x.fiber)
    ((s.change.fiberMap _).map f.fiber) j
  exact t.trans (hs.wiring_send (f.fiber.term j))

omit [StrandGrammar.FunctorialWiring C] in
lemma portShape_flip {T : I ⥤ I} (s : IndexedSubstitution.Map C C T) (hs : PreservesWiring true s)
    (x : TotalContext C) (i : Slot x) :
    portShape (s.totalMap.obj x) i = (portShape x i).mirror :=
  hs.shape_send (x.fiber.color i)

abbrev SitesOnly (x : TotalContext C) := ∀ i, portShape x i ≠ strand

abbrev StrandsOnly (x : TotalContext C) := ∀ i, portShape x i = strand

omit [StrandGrammar.FunctorialWiring C] in
lemma SitesOnly.proj (h : SitesOnly x) {f : x ⟶ y} (hf : Projects f) : SitesOnly y := by
  intro j
  obtain ⟨i, e, -⟩ := HasProjections.proj_inert hf j
  rw [← (forest_proj hf e).1]
  exact h i

end

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory Category
open DG OAI.Geometry.Skein.WeightedTangle.PortAction
  OAI.Geometry.Skein.WeightedTangle.PortAction.StrandGrammar
  OAI.Geometry.Skein.WeightedTangle.PortAction.PortShape

universe u v w t

variable {I : Type u} [Category.{v} I]
  {C : I → Type w} [∀ i, SubstitutionSystem.{t} (C i)] [∀ i, StrandGrammar (C i)]
  [IndexedSubstitution C] [StrandGrammar.FunctorialWiring C]

variable (C) in
/-- Weight tails are arbitrary. -/
structure WeightedSites (mobile : Bool) where
  context : TotalContext C
  site : SitesOnly context
  weight : Slot context → ℕ → ℝ

namespace WeightedSites

variable {m : Bool} {x y z : WeightedSites C m}

structure Scales (x y : WeightedSites C m) (f : x.context ⟶ y.context) (k : ℝˣ) : Prop where
  root {j n a} (ha : a ∈ (forest f j).root n) :
    y.weight j n = (k : ℝ) * x.weight a.slot a.num
  pairedAt {j l} (hl : l ∈ (forest f j).joinsInputs) {a b} (ha : a ∈ l) (hb : b ∈ l) :
    x.weight a.slot a.num = x.weight b.slot b.num

abbrev Strict (x y : WeightedSites C m) (f : x.context ⟶ y.context) : Prop :=
  ∀ ⦃i j⦄, slotMap f i = some j → x.weight i = y.weight j

variable {f : x.context ⟶ y.context} {g : y.context ⟶ z.context} {k v : ℝˣ}

lemma Scales.comp (h : Scales x y f k) (h' : Scales y z g v) :
    Scales x z (f ≫ g) (v * k) where
  root ha := by
    rw [forest_comp] at ha
    obtain ⟨c, hc, e⟩ := List.mem_flatMap.mp ha
    rw [h'.root hc, h.root e, Units.val_mul, mul_assoc]
  pairedAt hl _ _ ha hb := by
    rw [forest_comp] at hl
    rcases hl with ⟨l,hl,rfl⟩ | ⟨i,-,hi⟩
    · obtain ⟨c, hc, e⟩ := List.mem_flatMap.mp ha
      obtain ⟨d, hd, t⟩ := List.mem_flatMap.mp hb
      exact mul_left_cancel₀ k.ne_zero
        ((h.root e).symm.trans ((h'.pairedAt hl hc hd).trans (h.root t)))
    · exact h.pairedAt hi ha hb

lemma pin_unwind (x y : WeightedSites C m) (f : x.context ⟶ y.context) {i n}
    (hn : n < (portShape y.context i).count) :
    ∃ a, a ∈ (forest f i).root n := by
  obtain ⟨a, h, -⟩ :=
    ((forest_valid f i).bit ((forest f i).root_line n)).mp ⟨y.site _, hn, rfl⟩
  exact ⟨_, h⟩

lemma Scales.cancel (h : Scales x y f k) (h' : Scales x z (f ≫ g) (v * k)) :
    Scales y z g v where
  root {j n a} ha := by
    obtain ⟨c, hc⟩ :=
      pin_unwind x y f ((forest_valid g j).validPort ((forest g j).root_line n) ha).2
    rw [h.root hc, ← mul_assoc]
    exact h'.root (by rw [forest_comp]; exact List.mem_flatMap.mpr ⟨_, ha, hc⟩)
  pairedAt {j l} hl _ _ ha hb := by
    obtain ⟨c, hc⟩ :=
      pin_unwind x y f ((forest_valid g j).validPort (Wiring.joinsInputs_line hl) ha).2
    obtain ⟨d, hd⟩ :=
      pin_unwind x y f ((forest_valid g j).validPort (Wiring.joinsInputs_line hl) hb).2
    rw [h.root hc, h.root hd]
    have p : Wiring.expand (forest f) l ∈ (forest (f ≫ g) j).joinsInputs := by
      rw [forest_comp]; exact Or.inl ⟨_, hl, rfl⟩
    rw [h'.pairedAt p (List.mem_flatMap.mpr ⟨_, ha, hc⟩)
      (List.mem_flatMap.mpr ⟨_, hb, hd⟩)]

section
omit [StrandGrammar.FunctorialWiring C]

lemma Scales.of_proj (hf : Projects f)
    (s : ∀ ⦃i j⦄, slotMap f i = some j →
          ∀ n, y.weight j n = (k : ℝ) * x.weight i n) :
    Scales x y f k where
  root {j n a} ha := by
    obtain ⟨i, e, -⟩ := HasProjections.proj_inert hf j
    rw [(forest_proj hf e).2] at ha
    obtain rfl : a = ⟨i, n⟩ := by
      simp only [Wiring.var] at ha; split_ifs at ha
      · simpa using ha
      · cases ha
    exact s e n
  pairedAt {j l} hl := by
    obtain ⟨i, e, -⟩ := HasProjections.proj_inert hf j
    rw [(forest_proj hf e).2] at hl
    cases hl

lemma Strict.scales (h : Strict x y f) (hf : Projects f) :
    Scales x y f 1 :=
  .of_proj hf (fun _ _ e _ => by rw [h e]; simp)

lemma strict_id : Strict x x (𝟙 x.context) := by
  intro i j e
  rw [slotMap_id, Option.some.injEq] at e
  rw [e]

lemma Strict.comp (h : Strict x y f) (h' : Strict y z g) :
    Strict x z (f ≫ g) := by
  intro i l e
  rw [slotMap_comp, Option.bind_eq_some_iff] at e
  obtain ⟨j, hj, hl⟩ := e
  exact (h hj).trans (h' hl)

end

structure Mor (x y : WeightedSites C m) where
  context : x.context ⟶ y.context
  law : ∃ k : ℝˣ, (m = false → k = 1) ∧ Scales x y context k

omit [StrandGrammar.FunctorialWiring C] in
lemma mor_ext {p q : Mor x y} (e : p.context = q.context) : p = q := by
  cases p; cases q; cases e; rfl

def Mor.make (h : Scales x y f 1) : Mor x y := ⟨f, 1, fun _ => rfl, h⟩

instance : Category (WeightedSites C m) where
  Hom := Mor
  id x := Mor.make (strict_id.scales (Projects.id_mem x.context))
  comp p q := ⟨p.context ≫ q.context, by
    obtain ⟨k, hk, h⟩ := p.law
    obtain ⟨v, hv, h'⟩ := q.law
    exact ⟨v*k,fun hm => by rw [hk hm,hv hm,mul_one], h.comp h'⟩⟩
  id_comp _ := mor_ext (id_comp _)
  comp_id _ := mor_ext (comp_id _)
  assoc _ _ _ := mor_ext (assoc ..)

abbrev make (h : Scales x y f 1) : x ⟶ y := Mor.make h

lemma arrow_ext {p q : x ⟶ y} (e : p.context = q.context) : p = q := mor_ext e

lemma context_comp (p : x ⟶ y) (q : y ⟶ z) : (p ≫ q).context = p.context ≫ q.context := rfl

abbrev Carries (p : x ⟶ y) := Scales x y p.context

private def restrict (x : WeightedSites C m) {a : TotalContext C} {p : x.context ⟶ a}
    (h : Projects p) : WeightedSites C m :=
  ⟨a, x.site.proj h, fun j => x.weight (HasProjections.proj_inert h j).exists.choose⟩

omit [StrandGrammar.FunctorialWiring C] in
private lemma strict_restrict (x : WeightedSites C m) {a : TotalContext C} {p : x.context ⟶ a}
    (h : Projects p) : Strict x (restrict x h) p :=
  fun _ j e => congrArg x.weight
    ((HasProjections.proj_inert h j).unique e (HasProjections.proj_inert h j).exists.choose_spec)

instance : HasProjections (WeightedSites C m) where
  Slot x := Slot x.context
  slotMap p := slotMap p.context
  slotMap_id i := slotMap_id i
  slotMap_comp p q := slotMap_comp p.context q.context
  Projects x y p := Projects p.context ∧ Strict x y p.context
  proj_mult := {
    id_mem := fun x => ⟨Projects.id_mem x.context, strict_id⟩
    comp_mem := fun _ _ h g => ⟨Projects.comp_mem _ _ h.1 g.1, h.2.comp g.2⟩
  }
  proj_inert h := HasProjections.proj_inert h.1

  proj_exists x s := by
    obtain ⟨a, p, h, e⟩ := HasProjections.proj_exists x.context s
    exact ⟨_, make ((strict_restrict x h).scales h), ⟨h, strict_restrict x h⟩, e⟩
  proj_unique := by
    rintro x ⟨a, _, s⟩ ⟨b, _, t⟩ p q h g e
    obtain ⟨eq, l⟩ := HasProjections.proj_unique h.1 g.1 e
    obtain rfl : a = b := eq
    rw [eqToHom_refl, comp_id] at l
    obtain rfl : s = t := by
      funext j
      obtain ⟨i, hi, -⟩ := HasProjections.proj_inert h.1 j
      exact (h.2 hi).symm.trans (g.2 (by rw [← l]; exact hi))
    exact ⟨rfl, (comp_id _).trans (arrow_ext l)⟩
  proj_epi h := by
    have := HasProjections.proj_epi h.1
    exact ⟨fun _ _ e => arrow_ext ((cancel_epi _).mp (congrArg Mor.context e))⟩
  factor {x y} p := by
    obtain ⟨a, r, g, h, b, e⟩ := HasProjections.factor p.context
    obtain ⟨k, hk, hp⟩ := p.law
    have s := (strict_restrict x h).scales h
    exact ⟨_, make s, ⟨g, k, hk, s.cancel (by rw [e, mul_one]; exact hp)⟩,
      ⟨h, strict_restrict x h⟩, b, arrow_ext e⟩

lemma carries_proj {p : x ⟶ y} (hp : Projects p) : Carries p 1 := hp.2.scales hp.1

variable (C) (m)

def forget : WeightedSites C m ⥤ TotalContext C where
  obj x := x.context
  map p := p.context

lemma forget_trim : StrictOnSlots (forget C m) where
  slots _ := rfl
  slotMaps p i := (congrFun Option.map_id (slotMap p i)).symm
  proj h := h.1

instance : (forget C m).Faithful where map_injective e := arrow_ext e

variable {C} {m}

lemma carries_false {a b : WeightedSites C false} (p : a ⟶ b) : Carries p 1 := by
  obtain ⟨k, hk, h⟩ := p.law
  rwa [hk rfl] at h

variable (C)

def splice : WeightedSites C false ⥤ WeightedSites C true where
  obj a := ⟨a.context, a.site, a.weight⟩
  map p := make (f := p.context) ⟨(carries_false p).root, (carries_false p).pairedAt⟩

lemma splice_trim : StrictOnSlots (splice C) where
  slots _ := rfl
  slotMaps p i := (congrFun Option.map_id (slotMap p i)).symm
  proj h := h

variable {C}

lemma carries_splice {a b : WeightedSites C false} (p : a ⟶ b) :
    Carries ((splice C).map p) 1 :=
  ⟨(carries_false p).root, (carries_false p).pairedAt⟩

abbrev rescale (r : ℝ) (x : WeightedSites C m) : WeightedSites C m :=
  { x with weight i n := r * x.weight i n }

omit [StrandGrammar.FunctorialWiring C] in
lemma Scales.rescale (r : ℝ) (h : Scales x y f k) :
    Scales (rescale r x) (rescale r y) f k where
  root ha := (congrArg (r * ·) (h.root ha)).trans (mul_left_comm ..)
  pairedAt hl _ _ ha hb := congrArg (r * ·) (h.pairedAt hl ha hb)

variable (C) (m)

def scaledMap (r : ℝ) : WeightedSites C m ⥤ WeightedSites C m where
  obj := rescale r
  map p := ⟨p.context, by
    obtain ⟨k, hk, h⟩ := p.law
    exact ⟨k, hk, h.rescale r⟩⟩

lemma scaledMap_trim (r : ℝ) : StrictOnSlots (scaledMap C m r) where
  slots _ := rfl
  slotMaps p i := (congrFun Option.map_id (slotMap p i)).symm
  proj h := ⟨h.1, fun _ _ e => congrArg (fun w n => r * w n) (h.2 e)⟩

variable {C} {m}

omit [StrandGrammar.FunctorialWiring C] in
lemma scales_rescale (r : ℝˣ) (x : WeightedSites C m) :
    Scales x (rescale r x) (𝟙 x.context) r :=
  .of_proj (Projects.id_mem _) (fun _ _ e => by
    rw [slotMap_id, Option.some.injEq] at e; cases e; intro; rfl)

variable (C)

def liftTo (r : ℝˣ) : 𝟭 (WeightedSites C true) ⟶ scaledMap C true r where
  app a := ⟨𝟙 _, r, by simp, scales_rescale r a⟩
  naturality _ _ _ := arrow_ext ((comp_id _).trans (id_comp _).symm)

variable {C}

lemma liftTo_active (r : ℝˣ) (a : WeightedSites C true) : Active ((liftTo C r).app a) :=
  Active.id a.context

lemma liftTo_carries (r : ℝˣ) (a : WeightedSites C true) : Carries ((liftTo C r).app a) r :=
  scales_rescale r a

section Reflection
variable {T : I ⥤ I} (s : IndexedSubstitution.Map C C T) (hs : PreservesWiring true s)

abbrev backwards (x : WeightedSites C m) : WeightedSites C m where
  context := s.totalMap.obj x.context
  site i := by
    rw [portShape_flip s hs]
    exact fun e => x.site i (mirror_strand_iff.mp e)
  weight := x.weight

omit [StrandGrammar.FunctorialWiring C] in
lemma Scales.back (h : Scales x y f k) :
    Scales (backwards s hs x) (backwards s hs y) (s.totalMap.map f) k where
  root ha := by
    rw [forest_flip s hs] at ha
    exact h.root (List.mem_reverse.mp ha)
  pairedAt hl _ _ ha hb := by
    rw [forest_flip s hs] at hl
    obtain ⟨_, hl, rfl⟩ := hl
    exact h.pairedAt hl (List.mem_reverse.mp ha) (List.mem_reverse.mp hb)

/-- Reflection leaves weights fixed. -/
def mirrorIndex : WeightedSites C m ⥤ WeightedSites C m where
  obj := backwards s hs
  map p := ⟨s.totalMap.map p.context, by
    obtain ⟨k, hk, h⟩ := p.law
    exact ⟨k, hk, h.back s hs⟩⟩
  map_id x := arrow_ext (s.totalMap.map_id x.context)
  map_comp p q := arrow_ext (s.totalMap.map_comp p.context q.context)

lemma mirrorIndex_trim : StrictOnSlots (mirrorIndex (m := m) s hs) where
  slots _ := rfl
  slotMaps p i := (slotMap_move s p.context i).trans (congrFun Option.map_id _).symm
  proj {_ _ p} h := ⟨s.strictOnSlots.proj h.1,
    fun i _ e => h.2 ((slotMap_move s p.context i).symm.trans e)⟩

end Reflection

def Portless (x : WeightedSites C m) : Prop :=
  ∀ i, (portShape x.context i).count = 0

def signed (x : WeightedSites C m) (a : InputPort (Slot x)) : ℝ :=
  if (portShape x.context a.slot).outgoing a.num then x.weight a.slot a.num else -x.weight a.slot
    a.num

end WeightedSites

end

end OAI.CategoryTheory.StrictBar
