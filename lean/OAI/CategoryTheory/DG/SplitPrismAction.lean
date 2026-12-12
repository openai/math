import OAI.CategoryTheory.DG.CocartesianTransport
import OAI.CategoryTheory.DG.SplitRestriction

/-!
Interval actions on diagram shapes induce natural transformations between restrictions of split
diagrams.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor

universe v u

universe v' v'' v₁ u' u'' u₁

open _root_.CategoryTheory.Prod

section
variable {J : Type u} [Category.{v} J] [HasProjections J]
  {I : Type u'} [Category.{v'} I]

namespace ProductIndex

scoped instance : HasSlots (J × I) where
  Slot x := Slot x.1
  slotMap f := slotMap f.1
  slotMap_id s := slotMap_id s
  slotMap_comp f g s := slotMap_comp f.1 g.1 s

/-- Projection, holding second component still. -/
inductive Proj : {x y : J × I} → (x ⟶ y) → Prop
| pair {x y : J} {p : x ⟶ y} (i : I) (hp : Projects p) :
    Proj (p ×ₘ 𝟙 i)

scoped instance : HasProjections (J × I) where
  Projects _ _ := Proj
  proj_mult := {
    id_mem x := Proj.pair x.2 (proj_id x.1)
    comp_mem := by
      rintro _ _ _ _ _ ⟨i, hp⟩ ⟨_, hq⟩
      rw [prod_comp]
      simp only [comp_id]
      exact Proj.pair i (proj_comp hp hq) }
  proj_inert := by
    rintro _ _ _ ⟨i, hp⟩
    exact HasProjections.proj_inert hp
  proj_exists x s := by
    obtain ⟨y, p, hp, e⟩ := HasProjections.proj_exists x.1 s
    exact ⟨_, p ×ₘ 𝟙 x.2, Proj.pair x.2 hp, e⟩
  proj_unique := by
    rintro _ _ _ _ _ ⟨i, hp⟩ ⟨_, hq⟩ e
    obtain ⟨rfl, h⟩ := HasProjections.proj_unique hp hq e
    simp only [eqToHom_refl, comp_id] at h
    cases h
    exact ⟨rfl, comp_id _⟩

  proj_epi := by
    rintro _ _ _ ⟨i, hp⟩
    have := HasProjections.proj_epi hp
    constructor
    intro z f g e
    rw [prod_comp, prod_comp, mkHom_eq, cancel_epi, cancel_epi] at e
    exact Prod.hom_ext e.1 e.2
  factor {x y} f := by
    obtain ⟨z, p, a, hp, ha, e⟩ := HasProjections.factor f.1
    exact ⟨(z, x.2), p ×ₘ 𝟙 x.2, a ×ₘ f.2, Proj.pair _ hp, ha,
      Prod.hom_ext e (id_comp _)⟩

lemma pair_projects {x y : J} {p : x ⟶ y} (i : I) (hp : Projects p) :
    Projects (p ×ₘ 𝟙 i) :=
  Proj.pair i hp

lemma first_projects {x y : J × I} {p : x ⟶ y} (hp : Projects p) : Projects p.1 := by
  obtain ⟨_, h⟩ := hp
  exact h

lemma second_eq {x y : J × I} {p : x ⟶ y} (hp : Projects p) : x.2 = y.2 := by
  cases hp; rfl

lemma strictOnSlots_fst : StrictOnSlots (fst J I) where
  slots _ := rfl
  slotMaps f s := (congrFun Option.map_id (slotMap f.1 s)).symm
  proj := first_projects

lemma strictOnSlots_sectL (i : I) : StrictOnSlots (sectL J i) where
  slots _ := rfl
  slotMaps f s := (congrFun Option.map_id (slotMap f s)).symm
  proj := pair_projects i

lemma preservesSlots_fst : PreservesSlots (fst J I) := strictOnSlots_fst.preservesSlots

lemma preservesSlots_sectL (i : I) : PreservesSlots (sectL J i) :=
  (strictOnSlots_sectL i).preservesSlots

lemma first_cuts {x y z : J × I} {p : x ⟶ y} {q : x ⟶ z} (c : Cuts p q) :
    Cuts p.1 q.1 := preservesSlots_fst.cuts c

lemma pair_cuts {x y z : J} {p : x ⟶ y} {q : x ⟶ z} (i : I) (c : Cuts p q) :
    Cuts (p ×ₘ 𝟙 i) (q ×ₘ 𝟙 i) := (preservesSlots_sectL i).cuts c

def pack : ActiveCat J × I ⥤ ActiveCat (J × I) where
  obj x := ⟨x.1.underlying, x.2⟩
  map f := ⟨f.1.underlying ×ₘ f.2, f.1.active⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def unpack : ActiveCat (J × I) ⥤ ActiveCat J × I where
  obj x := (⟨x.underlying.1⟩, x.underlying.2)
  map f := ⟨⟨f.underlying.1, f.active⟩, f.underlying.2⟩
  map_id _ := rfl
  map_comp _ _ := rfl

end ProductIndex

open ProductIndex

variable {K : Type u''} [Category.{v''} K] [HasProjections K]
  {L : Type u₁} [Category.{v₁} L] {F : J ⥤ K}

namespace PreservesCuts

universe v₂ u₂
variable {G : J ⥤ K}
  (C : Type u₂) [Category.{v₂} C] [MonoidalCategory C] [SymmetricCategory C]

def activeCatNat (h : PreservesCuts F) (k : PreservesCuts G) (τ : F ⟶ G)
    (a : ∀ j, Active (τ.app j)) :
    h.activeCat ⟶ k.activeCat where
  app x := ⟨_, a x.underlying⟩
  naturality _ _ f := ActiveCat.Hom.ext (τ.naturality f.underlying)

/-- Natural transformation of pullbacks. -/
def pullNat (h : PreservesCuts F) (k : PreservesCuts G) (τ : F ⟶ G)
    (a : ∀ j, Active (τ.app j)) :
    h.pull C ⟶ k.pull C where
  app X := {
    app j := X.map (a j)
    natural {x y f} hf := (whiskerRight (h.activeCatNat k τ a) X.activeCat).naturality
      (show (⟨x⟩ : ActiveCat J) ⟶ ⟨y⟩ from ⟨f, hf⟩)
    unit _ := X.unit_natural _ _ _
    split c := X.natural (h.cuts c) (k.cuts c) _ _ _
      (τ.naturality _).symm (τ.naturality _).symm }
  naturality _ _ f := SplitDiagram.Hom.ext (funext (fun j => (f.natural (a j)).symm))

end PreservesCuts

end

section
variable {J : Type u} [Category.{v} J] [HasSlots J]

lemma Active.iso {x y : J} (f : x ⟶ y) [IsIso f] : Active f := by
  intro s
  have e := live_comp_le f (inv f)
  rw [IsIso.hom_inv_id, live_id] at e
  exact e (Set.mem_univ s)

namespace ActiveCat

def embed (J : Type u) [Category.{v} J] [HasSlots J] : ActiveCat J ⥤ J where
  obj x := x.underlying
  map f := f.underlying

def ofIso {x y : ActiveCat J} (e : x.underlying ≅ y.underlying) : x ≅ y where
  hom := ⟨e.hom, Active.iso _⟩
  inv := ⟨e.inv, Active.iso _⟩
  hom_inv_id := ActiveCat.Hom.ext (Iso.hom_inv_id _)
  inv_hom_id := ActiveCat.Hom.ext (Iso.inv_hom_id _)

lemma embed_iso_iff {x y : ActiveCat J} (f : x ⟶ y) :
    IsIso f.underlying ↔ IsIso f :=
  ⟨fun _ => (ofIso (x := x) (y := y) (asIso f.underlying)).isIso_hom,
    fun _ => inferInstanceAs (IsIso ((embed J).map f))⟩

def liftIso {I : Type u'} [Category.{v'} I] (F G : I ⥤ ActiveCat J)
    (e : F ⋙ embed J ≅ G ⋙ embed J) : F ≅ G :=
  NatIso.ofComponents (fun i => ofIso (e.app i))
    (fun f => ActiveCat.Hom.ext (e.hom.naturality f))

end ActiveCat
end

open ProductIndex

structure SplitPrismAction (J : Type) [SmallCategory J]
    [HasProjections J] extends PrismAction J where
  real : toPrismAction.CompatibleJoin
  preservesCuts : PreservesCuts action
  active : ∀ z, Active (insertion.app z)

namespace SplitPrismAction

variable {J K : Type} [SmallCategory J] [SmallCategory K]
  [HasProjections J] [HasProjections K]

/-- Induced `PrismAction` on envelope. -/
def activeCat (o : SplitPrismAction J) : PrismAction (ActiveCat J) where
  action := pack ⋙ o.preservesCuts.activeCat
  insertion := whiskerLeft pack (preservesSlots_fst.toPreservesCuts.activeCatNat o.preservesCuts o.insertion o.active)

lemma commutes_embed (o : SplitPrismAction J) :
    o.activeCat.Commutes o.toPrismAction (ActiveCat.embed J) :=
  ⟨Iso.refl _, fun _ _ => comp_id _⟩

lemma real_activeCat (o : SplitPrismAction J) : o.activeCat.CompatibleJoin := by
  intro j
  obtain ⟨e, he⟩ := o.real j.underlying
  exact ⟨ActiveCat.liftIso _ _ e, fun p q =>
    ⟨ActiveCat.Hom.ext (he p q).1, ActiveCat.Hom.ext (he p q).2⟩⟩

lemma commutes_activeCat {o : SplitPrismAction J} {n : SplitPrismAction K} {F : J ⥤ K}
    (c : o.toPrismAction.Commutes n.toPrismAction F) (h : PreservesCuts F) :
    o.activeCat.Commutes n.activeCat h.activeCat := by
  obtain ⟨e, he⟩ := c
  exact ⟨ActiveCat.liftIso _ _ (isoWhiskerLeft ((ActiveCat.embed J).prod (𝟭 _)) e),
    fun j p => ActiveCat.Hom.ext (he j.underlying p)⟩

def constant (J : Type) [SmallCategory J] [HasProjections J] : SplitPrismAction J where
  toPrismAction := PrismAction.trivialAction J
  real := PrismAction.compatibleJoin_trivialAction _
  preservesCuts := preservesSlots_fst.toPreservesCuts
  active _ := Active.id _

end SplitPrismAction

namespace Grothendieck

section

variable {I : Type} [SmallCategory I] {B : I → Type} [∀ i, SmallCategory (B i)]
  (s : IndexedCat B) (m : PrismAction I)

lemma liftPrismAction_fiberInclusion {i} {x y : B i} (f : x ⟶ y) (p : Topology.Prismᵒᵖ) :
    (liftPrismAction s m).action.map ((fiberInclusion s i).map f ×ₘ 𝟙 p) =
      (fiberInclusion s _).map ((s.act (m.ray i p)).map f) := by
  apply (lift_cocart s (m.ray i p) x).ext
  · exact ((liftPrismAction s m).ray_nat ((fiberInclusion s i).map f) (𝟙 p)).symm.trans
      (lift_nat s (m.ray i p) f)
  · exact m.action.map_id (i, p)

variable [∀ i, HasProjections (B i)] [s.StrictTransport]

lemma slotMap_lift {i j} (f : i ⟶ j) (x : B i) (k : Slot x) :
    slotMap (lift s f x) k = some (cast ((strictTransport s f).slots x) k) := slotMap_id _

lemma active_lift {i j} (f : i ⟶ j) (x : B i) : Active (lift s f x) :=
  fun _ => ⟨_, slotMap_lift ..⟩

lemma strictOnSlots_liftPrismAction : StrictOnSlots (liftPrismAction s m).action where
  slots x := (strictTransport s (m.ray x.1.base x.2)).slots x.1.fiber
  slotMaps {x y} f k := by
    let a := m.ray x.1.base x.2
    let b := m.ray y.1.base y.2
    have e :
        lift s a x.1.fiber ≫ (liftPrismAction s m).action.map f =
          f.1 ≫ lift s b y.1.fiber :=
      ((liftPrismAction s m).insertion.naturality f).symm
    have h := congrArg (fun g : x.1 ⟶ _ => slotMap g k) e
    dsimp only at h
    erw [slotMap_comp, slotMap_lift, slotMap_comp] at h
    refine h.trans ?_
    change (slotMap f.1 k).bind (slotMap (lift s b y.1.fiber)) =
      (slotMap f.1 k).map (cast ((strictTransport s b).slots y.1.fiber))
    cases slotMap f.1 k with
    | none => rfl
    | some => exact slotMap_lift ..
  proj := by
    rintro _ _ _ ⟨p, f, hf⟩
    rw [liftPrismAction_fiberInclusion]
    exact Proj.mk _ ((strictTransport _ _).proj hf)

def liftSplitPrismAction (h : m.CompatibleJoin) : SplitPrismAction (Grothendieck s) where
  toPrismAction := liftPrismAction s m
  real := (preservesLift_liftPrismAction _ _).compatibleJoin h
  preservesCuts := (strictOnSlots_liftPrismAction _ _).preservesSlots.toPreservesCuts
  active _ := active_lift _ _ _

end

variable {B : Topology.Prismᵒᵖ → Type} [∀ i, SmallCategory (B i)] [∀ i, HasProjections (B i)]
  (s : IndexedCat B) [s.StrictTransport]

def splitPrismAction : SplitPrismAction (Grothendieck s) where
  toPrismAction := prismAction s
  real := real_prismAction s
  preservesCuts := (strictOnSlots_liftPrismAction _ _).preservesSlots.toPreservesCuts
  active _ := active_lift _ _ _

end Grothendieck

section

lemma PreservesCuts.activeCat_congr {I : Type u} [Category.{v} I] [HasProjections I]
    {J : Type u'} [Category.{v'} J] [HasProjections J]
    {F G : I ⥤ J} (h : PreservesCuts F) (k : PreservesCuts G) (e : F = G) :
    h.activeCat = k.activeCat := by
  subst G; rfl

open Grothendieck

variable {I J : Type} [SmallCategory I] [SmallCategory J]
  {B : I → Type} [∀ i, SmallCategory (B i)] [∀ i, HasProjections (B i)]
  {D : J → Type} [∀ i, SmallCategory (D i)] [∀ i, HasProjections (D i)]
  (s : IndexedCat B) [s.StrictTransport]

/-- Shift over the same base, retaining only active arrows. -/
def IndexedCat.activeCat : IndexedCat (fun i => ActiveCat (B i)) where
  act f := (strictTransport s f).preservesSlots.toPreservesCuts.activeCat
  id_act i := PreservesCuts.activeCat_congr _ (PreservesCuts.id _) (s.id_act i)
  comp_act f g := PreservesCuts.activeCat_congr _
    ((strictTransport s f).preservesSlots.toPreservesCuts.comp (strictTransport s g).preservesSlots.toPreservesCuts) (s.comp_act f g)

variable {s} {t : IndexedCat D} [t.StrictTransport] {F : I ⥤ J}

def IndexedCat.Change.activeCat (c : s.Change t F) (h : ∀ i, PreservesCuts (c.fiberMap i)) :
    s.activeCat.Change t.activeCat F where
  fiberMap i := (h i).activeCat
  match_act f := PreservesCuts.activeCat_congr
    ((h _).comp (strictTransport t (F.map f)).preservesSlots.toPreservesCuts)
    ((strictTransport s f).preservesSlots.toPreservesCuts.comp (h _))
    (c.match_act f)

lemma ActiveCat.underlying_eqToHom {K : Type u} [Category.{v} K] [HasSlots K]
    {x y : ActiveCat K} (e : x = y) :
    (eqToHom e).underlying = eqToHom (congrArg ActiveCat.underlying e) := by
  subst y; rfl

namespace Grothendieck

lemma active_iff {x y : Grothendieck s} (f : x ⟶ y) :
    Active f ↔ Active f.fiber := by
  constructor
  · intro h k
    obtain ⟨b, rfl⟩ :=
      (Equiv.cast ((strictTransport s f.base).slots x.fiber)).surjective k
    exact h b
  · intro h k
    exact h (cast ((strictTransport s f.base).slots x.fiber) k)

variable (s)

private abbrev activeCatObj (x : Grothendieck s.activeCat) : ActiveCat (Grothendieck s) :=
  ⟨x.base, x.fiber.underlying⟩

def activeToTotal : Grothendieck s.activeCat ⥤ ActiveCat (Grothendieck s) where
  obj := activeCatObj s
  map f := ⟨⟨f.base, f.fiber.underlying⟩, (active_iff _).mpr f.fiber.active⟩
  map_id _ := by
    refine ActiveCat.Hom.ext (Grothendieck.ext rfl ?_)
    simp [ActiveCat.underlying_eqToHom]
  map_comp f g := by
    refine ActiveCat.Hom.ext (Grothendieck.ext rfl ?_)
    simp [ActiveCat.underlying_eqToHom]

    rfl

def totalToActive : ActiveCat (Grothendieck s) ⥤ Grothendieck s.activeCat where
  obj x := ⟨x.underlying.base, ⟨x.underlying.fiber⟩⟩
  map f := ⟨f.underlying.base, ⟨f.underlying.fiber, (active_iff _).mp f.active⟩⟩
  map_id _ := by
    refine Grothendieck.ext rfl (ActiveCat.Hom.ext ?_)
    simp [ActiveCat.underlying_eqToHom]
  map_comp f g := by
    refine Grothendieck.ext rfl (ActiveCat.Hom.ext ?_)
    simp [ActiveCat.underlying_eqToHom]
    rfl

def activeToTotalEquiv : Grothendieck s.activeCat ≌ ActiveCat (Grothendieck s) where
  functor := activeToTotal s
  inverse := totalToActive s
  unitIso := Iso.refl _
  counitIso := Iso.refl _

variable {s}

lemma activeToTotal_change (c : s.Change t F) (h : ∀ i, PreservesCuts (c.fiberMap i))
    (k : PreservesCuts c.totalMap) :
    (c.activeCat h).totalMap ⋙ activeToTotal t = activeToTotal s ⋙ k.activeCat := by
  refine Functor.hext (fun _ => rfl) (fun x y f => heq_of_eq ?_)
  refine ActiveCat.Hom.ext (Grothendieck.ext rfl ?_)
  change ((c.activeCat h).totalMap.map f).fiber.underlying =
    eqToHom _ ≫ (c.totalMap.map (((activeToTotal s).map f).underlying)).fiber
  rw [IndexedCat.Change.totalMap_fiber, IndexedCat.Change.totalMap_fiber]
  simp only [ActiveCat.underlying_comp, ActiveCat.underlying_eqToHom, eqToHom_trans_assoc]
  rfl

variable (s)

abbrev activeCatOut := ActiveCat.embed (Grothendieck s) ⋙ projection s

lemma cocart_activeCatOut {x y : ActiveCat (Grothendieck s)} (f : x ⟶ y) :
    Cocart (activeCatOut s) f ↔ Cocart (projection s.activeCat) ((totalToActive s).map f) := by
  let U := totalToActive s
  let V := activeToTotal s
  constructor
  · intro c
    constructor
    · intro z g a e
      obtain ⟨h, p, q⟩ := c.exists_lift (V.map g) a e
      exact ⟨U.map h, (U.map_comp f h).symm.trans (congrArg U.map p), q⟩
    · intro z h k p q
      have e : V.map h = V.map k := by
        refine c.ext ?_ q
        exact (V.map_comp (U.map f) h).symm.trans
          ((congrArg V.map p).trans (V.map_comp _ _))
      exact congrArg U.map e
  · intro c
    constructor
    · intro z g a e
      obtain ⟨h, p, q⟩ := c.exists_lift (U.map g) a e
      exact ⟨V.map h, (V.map_comp (U.map f) h).symm.trans (congrArg V.map p), q⟩
    · intro z h k p q
      have e : U.map h = U.map k := by
        refine c.ext ?_ q
        exact (U.map_comp f h).symm.trans
          ((congrArg U.map p).trans (U.map_comp _ _))
      exact congrArg V.map e

variable (m : PrismAction I)

lemma preservesLift_lift_activeCat (h : m.CompatibleJoin) :
    (liftSplitPrismAction s m h).activeCat.PreservesLift m (activeCatOut s) where
  commutes :=
    (liftSplitPrismAction s m h).commutes_embed.comp (preservesLift_liftPrismAction _ _).commutes
  cocart x p := (cocart_activeCatOut s _).mpr
    ((preservesLift_liftPrismAction s.activeCat m).cocart ((totalToActive s).obj x) p)

lemma commutes_activeToTotal (h : m.CompatibleJoin) :
    (liftPrismAction s.activeCat m).Commutes (liftSplitPrismAction s m h).activeCat
      (activeToTotal s) :=
  (preservesLift_lift_activeCat s m h).commutes_of
    (preservesLift_liftPrismAction s.activeCat m).commutes
    (fun _ _ => (cocart_activeCatOut s _).mpr (lift_cocart s.activeCat _ _))

lemma commutes_totalToActive (h : m.CompatibleJoin) :
    (liftSplitPrismAction s m h).activeCat.Commutes (liftPrismAction s.activeCat m)
      (totalToActive s) :=
  (preservesLift_liftPrismAction s.activeCat m).commutes_of
    (preservesLift_lift_activeCat s m h).commutes
    (fun x p => (preservesLift_liftPrismAction s.activeCat m).cocart ((totalToActive s).obj x) p)

end Grothendieck

end

namespace Grothendieck

section

variable {I : Type} [SmallCategory I]
  {B : I → Type} [∀ i, SmallCategory (B i)] [∀ i, HasProjections (B i)]
  {C : Type u} [Category.{v} C] [Relative C]
  (s : IndexedCat B) [s.StrictTransport]

def activeCatCocart : MorphismProperty (ActiveCat (Grothendieck s)) :=
  fun _ _ f => Cocart (activeCatOut s) f

lemma activeCatCocart_iff {x y : ActiveCat (Grothendieck s)} (f : x ⟶ y) :
    activeCatCocart s f ↔ IsIso f.underlying.fiber := by
  change Cocart (activeCatOut s) f ↔ _
  rw [cocart_activeCatOut, cocart_iff]
  exact (ActiveCat.embed_iso_iff _).symm

abbrev activeCatLift {i j : I} (f : i ⟶ j) (x : B i) :
    (⟨(fiberInclusion s i).obj x⟩ : ActiveCat (Grothendieck s)) ⟶
      ⟨(fiberInclusion s j).obj ((s.act f).obj x)⟩ :=
  ⟨lift s f x, active_lift s f x⟩

variable {s}

def ActiveLocal (X : ActiveCat (Grothendieck s) ⥤ C) : Prop :=
  ∀ ⦃i j⦄ (f : i ⟶ j) (a : B i), WeakEq (X.map (activeCatLift s f a))

lemma activeLocal_iff (X : ActiveCat (Grothendieck s) ⥤ C) :
    ActiveLocal X ↔ InvertsCocart (activeToTotal s ⋙ X) :=
  ⟨fun h _ _ f a => h f a.underlying, fun h _ _ f a => h f ⟨a⟩⟩

lemma ActiveLocal.cocart {X : ActiveCat (Grothendieck s) ⥤ C} (h : ActiveLocal X)
    {x y : ActiveCat (Grothendieck s)} {f : x ⟶ y} (hf : activeCatCocart s f) : WeakEq (X.map f) :=
  ((activeLocal_iff _).mp h).cocart ((cocart_activeCatOut s f).mp hf)

lemma activeCatLift_mem {i j : I} (f : i ⟶ j) (x : B i) :
    activeCatCocart s (activeCatLift s f x) :=
  (cocart_activeCatOut s _).mpr (lift_cocart s.activeCat f ⟨x⟩)

end

variable {B : Topology.Prismᵒᵖ → Type} [∀ i, SmallCategory (B i)] [∀ i, HasProjections (B i)]
  {C : Type u} [Category.{v} C] [Relative C] (s : IndexedCat B) [s.StrictTransport]

lemma preservesLift_activeCat :
    (splitPrismAction s).activeCat.PreservesLift PrismAction.standardAction (activeCatOut s) :=
  preservesLift_lift_activeCat s _ PrismAction.compatibleJoin_standardAction

lemma activeToTotal_commutes :
    (prismAction s.activeCat).Commutes (splitPrismAction s).activeCat (activeToTotal s) :=
  commutes_activeToTotal s _ PrismAction.compatibleJoin_standardAction

lemma totalToActive_commutes :
    (splitPrismAction s).activeCat.Commutes (prismAction s.activeCat) (totalToActive s) :=
  commutes_totalToActive s _ PrismAction.compatibleJoin_standardAction

lemma isLocal_activeCat (X : ActiveCat (Grothendieck s) ⥤ C) :
    (splitPrismAction s).activeCat.IsLocal X ↔ (prismAction s.activeCat).IsLocal
      (activeToTotal s ⋙ X) :=
  ⟨fun h => h.res (activeToTotal_commutes s), fun h => h.res (totalToActive_commutes s)⟩

variable {s}

lemma ActiveLocal.isLocal {X : ActiveCat (Grothendieck s) ⥤ C} (h : ActiveLocal X) :
    (splitPrismAction s).activeCat.IsLocal X :=
  (isLocal_activeCat s _).mpr ((activeLocal_iff _).mp h).isLocal

lemma GeneratedAtPoint.activeCat (h : GeneratedAtPoint s) : GeneratedAtPoint s.activeCat := by
  intro p a
  obtain ⟨b, f, ⟨e⟩⟩ := h p a.underlying
  exact ⟨⟨b⟩, f, ⟨ActiveCat.ofIso e⟩⟩

lemma GeneratedAtPoint.activeLocal (h : GeneratedAtPoint s) {X : ActiveCat (Grothendieck s) ⥤ C}
    (hx : (splitPrismAction s).activeCat.IsLocal X) : ActiveLocal X :=
  (activeLocal_iff _).mpr (h.activeCat.invertsCocart ((isLocal_activeCat s _).mp hx))

end Grothendieck

end

end OAI.CategoryTheory.DG
