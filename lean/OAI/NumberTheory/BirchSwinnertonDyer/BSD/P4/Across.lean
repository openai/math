module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cross
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.Compare
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ray

/-!
# Operators across matched slots

* `Across F F' X Y r` is simply a `Cross` after applying `F`, `F'`.
* To induce a map on quotients, not every corner is needed. Relation
  `Corners r ps qs x y` for slots by cuts `ps`, `qs` asks that `r`
  holds at the top and each single source lowering admits a corresponding
  target lowering.
* `Across.Γ` takes global sections of a matched chart operation,
  even when working after an exact coefficient change.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open CategoryTheory CategoryTheory.Limits SharedCat P3

section

variable {T U : Type*} [Preorder T] [Preorder U]
  {C C' D : Type*} [Category* C] [Category* C'] [Category* D]

structure Across (F : C ⥤ D) (F' : C' ⥤ D) (X : T ⥤ C) (Y : U ⥤ C') (r : T → U → Prop) where
  app (x : T) (y : U) (h : r x y) : F.obj (X.obj x) ⟶ F'.obj (Y.obj y)
  naturality {x x' : T} {y y' : U} (a : x ≤ x') (b : y ≤ y') (h : r x y) (h' : r x' y') :
    F.map (X.map (homOfLE a)) ≫ app x' y' h' = app x y h ≫ F'.map (Y.map (homOfLE b))

namespace Across

/-- Special case of equal tests. -/
abbrev One (F : C ⥤ D) (X : T ⥤ C) (Y : U ⥤ C) (r : T → U → Prop) :=
  Across F F X Y r

variable {F : C ⥤ D} {F' : C' ⥤ D} {X : T ⥤ C} {Y : U ⥤ C'} {r : T → U → Prop}

attribute [reassoc] naturality

@[ext]
theorem ext {f g : Across F F' X Y r} (h : ∀ x y h, f.app x y h = g.app x y h) : f = g := by
  cases f
  cases g
  congr
  exact funext fun x => funext fun y => funext <| h x y


@[simps] def toCross (f : Across F F' X Y r) : Cross (X ⋙ F) (Y ⋙ F') r :=
  ⟨f.app, f.naturality⟩

@[simps] def ofCross (f : Cross (X ⋙ F) (Y ⋙ F') r) : Across F F' X Y r :=
  ⟨f.app, f.naturality⟩

@[reassoc]
lemma pre (f : Across F F' X Y r) {x x' : T} {y : U} (a : x ≤ x') (h : r x y) (h' : r x' y) :
    F.map (X.map (homOfLE a)) ≫ f.app x' y h' = f.app x y h :=
  f.toCross.pre _ _ _

@[reassoc]
lemma post (f : Across F F' X Y r) {x : T} {y y' : U} (b : y ≤ y') (h : r x y) (h' : r x y') :
    f.app x y h ≫ F'.map (Y.map (homOfLE b)) = f.app x y' h' :=
  f.toCross.post _ _ _

@[simps]
def restrict (f : Across F F' X Y r) {r' : T → U → Prop} (h : ∀ x y, r' x y → r x y) :
    Across F F' X Y r' where
  app x y e := f.app x y (h x y e)
  naturality a b _ _ := f.naturality a b _ _

@[simps]
def map {E : Type*} [Category* E] (f : Across F F' X Y r) (G : D ⥤ E) :
    Across (F ⋙ G) (F' ⋙ G) X Y r where
  app x y e := G.map (f.app x y e)
  naturality a b h h' := by
    simpa only [Functor.map_comp] using! congrArg (fun k => G.map k) (f.naturality a b h h')

end Across
end

section Corners

variable {T U : Type*} [AddCommGroup T] [AddCommGroup U] [Preorder T] [Preorder U]

structure Corners (r : T → U → Prop) (ps : List (Cut T)) (qs : List (Cut U))
    (x : T) (y : U) : Prop where
  top : r x y
  side : ∀ p ∈ ps, ∃ q ∈ qs, r (x - p) (y - q)

namespace Corners

variable {r : T → U → Prop} {ps : List (Cut T)} {qs : List (Cut U)}
  {x : T} {y : U} {p : Cut T} {q : Cut U}

lemma nil (h : r x y) : Corners r [] qs x y := ⟨h, by simp⟩

@[simp] lemma nil_iff : Corners r [] qs x y ↔ r x y := ⟨top, nil⟩

lemma single (h : r x y) (h' : r (x - p) (y - q)) :
    Corners r [p] [q] x y := ⟨h, by simpa⟩

lemma bot (h : Corners r [p] [q] x y) : r (x - p) (y - q) := by simpa using h.side

@[simp] lemma single_iff : Corners r [p] [q] x y ↔ r x y ∧ r (x - p) (y - q) :=
  ⟨fun h => ⟨h.top, h.bot⟩, fun h => single h.1 h.2⟩

lemma mono (h : Corners r ps qs x y) {s : T → U → Prop} (hle : ∀ x y, r x y → s x y) :
    Corners s ps qs x y :=
  ⟨hle _ _ h.top, fun p hp => by
    obtain ⟨q, hq, e⟩ := h.side p hp
    exact ⟨q, hq, hle _ _ e⟩⟩

lemma add {x' : T} {y' : U} {s : T → U → Prop} (h : Corners r ps qs x y)
    (hadd : ∀ x y, r x y → s (x + x') (y + y')) : Corners s ps qs (x + x') (y + y') :=
  ⟨hadd _ _ h.top, fun p hp => by
    obtain ⟨q, hq, e⟩ := h.side p hp
    refine ⟨q, hq, ?_⟩
    simpa only [sub_add_eq_add_sub] using hadd _ _ e⟩

lemma append {ps' qs'} (h : Corners r ps qs x y) (h' : Corners r ps' qs' x y) :
    Corners r (ps ++ ps') (qs ++ qs') x y :=
  ⟨h.top, fun p hp => by
    rcases List.mem_append.mp hp with hp|hp
    · obtain ⟨q, hq, e⟩ := h.side p hp
      exact ⟨q, List.mem_append_left _ hq, e⟩
    · obtain ⟨q, hq, e⟩ := h'.side p hp
      exact ⟨q, List.mem_append_right _ hq, e⟩⟩

end Corners

namespace Across
open QSlot

variable [IsOrderedAddMonoid T] [IsOrderedAddMonoid U]
  {C C' D : Type*} [Category* C] [Category* C'] [Category* D]
  [HasZeroMorphisms C] [HasZeroMorphisms C'] [HasZeroMorphisms D] [HasCokernels C] [HasCokernels C']
  {F : C ⥤ D} {F' : C' ⥤ D} {X : T ⥤ C} {Y : U ⥤ C'} {r : T → U → Prop}


variable [F.PreservesZeroMorphisms] [F'.PreservesZeroMorphisms]
  [∀ {X Y : C} (f : X ⟶ Y), PreservesColimit (parallelPair f 0) F]

theorem qslot_existsApp (f : Across F F' X Y r) (ps : List (Cut T)) (qs : List (Cut U))
    (x y) (h : Corners r ps qs x y) :
    ∃ k, F.map ((π X ps).app x) ≫ k = f.app x y h.top ≫ F'.map ((π Y qs).app y) := by
  refine (isQuotient_whiskerRight_π F X ps x).factors _ ?_
  intro p hp
  obtain ⟨q,hq,rflr⟩ := h.side p hp
  change F.map (X.map _) ≫ f.app _ _ _ ≫ F'.map _ = 0
  rw [f.naturality_assoc _ (sub_le_self _ q.2) rflr h.top, ← F'.map_comp,
      π_kills Y qs y q hq, F'.map_zero, comp_zero]

variable (f : Across F F' X Y r) (ps : List (Cut T)) (qs : List (Cut U))

def qslotApp (x : T) (y : U) (h : Corners r ps qs x y) :
    F.obj ((QSlot X ps).obj x) ⟶ F'.obj ((QSlot Y qs).obj y) :=
  (f.qslot_existsApp ps qs x y h).choose

@[reassoc]
lemma π_qslotApp (x y h) : F.map ((π X ps).app x) ≫ f.qslotApp ps qs x y h =
    f.app x y h.top ≫ F'.map ((π Y qs).app y) :=
  (f.qslot_existsApp ps qs x y h).choose_spec

/-- Pass to slots for matched corners. -/
def qslot : Across F F' (QSlot X ps) (QSlot Y qs) (Corners r ps qs) where
  app := f.qslotApp ps qs
  naturality {x x' y y'} a b h h' := by
    have := epi_map_π_app F X ps x
    rw [← cancel_epi (F.map ((π X ps).app x)), ← F.map_comp_assoc,
      ← (π X ps).naturality, F.map_comp_assoc, π_qslotApp, π_qslotApp_assoc,
      f.naturality_assoc a b h.top h'.top, ← F'.map_comp, (π Y qs).naturality, F'.map_comp]

@[reassoc]
lemma π_qslot (x y h) : F.map ((π X ps).app x) ≫ (f.qslot ps qs).app x y h =
    f.app x y h.top ≫ F'.map ((π Y qs).app y) :=
  f.π_qslotApp ps qs x y h

set_option backward.isDefEq.respectTransparency false in
lemma qslot_nil (x y h) : (f.qslot [] []).app x y h = f.app x y h.top := by
  simpa only [π_nil, NatTrans.id_app, F.map_id, F'.map_id, Category.id_comp, Category.comp_id] using!
    f.π_qslot [] [] x y h

@[reassoc]
lemma qslot_res (ps' qs') (hX hY) (x y h h') :
    (f.qslot ps qs).app x y h ≫ F'.map ((res Y qs qs' hY).app y) =
    F.map ((res X ps ps' hX).app x) ≫ (f.qslot ps' qs').app x y h' := by
  have := epi_map_π_app F X ps x
  rw [← cancel_epi (F.map ((π X ps).app x)), π_qslot_assoc, ← F'.map_comp, π_res_app,
    ← F.map_comp_assoc, π_res_app, π_qslot]

end Across
end Corners

namespace Across
open P2

/-- Applying a coefficient functor to chart diagrams. -/
abbrev charts (I : Type*) {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) :
    (Chart I ⥤ C) ⥤ (Chart I ⥤ D) :=
  (Functor.whiskeringRight _ _ _).obj F

set_option backward.isDefEq.respectTransparency false

variable {I : Type*} {C C' D : Type*} [Category* C] [Category* C'] [Category* D]
  (F : C ⥤ D) (F' : C' ⥤ D)
  [HasLimitsOfShape (Chart I) C]
  [HasLimitsOfShape (Chart I) C'] [PreservesLimitsOfShape (Chart I) F']

section

variable {X Y : Chart I ⥤ C}

@[reassoc] lemma sec_π (α : X ⟶ Y) (i) :
    (sections I C).map α ≫ limit.π _ i = limit.π _ i ≫ α.app i := by
  apply limMap_π

lemma map_sec_hom_ext [PreservesLimitsOfShape (Chart I) F]
    {A : D} {a b : A ⟶ F.obj ((sections I C).obj X)}
    (h : ∀ i, a ≫ F.map (limit.π _ i) = b ≫ F.map (limit.π _ i)) : a = b :=
  (isLimitOfPreserves F (limit.isLimit X)).hom_ext h

section
variable {Y' : Chart I ⥤ C'}

/-- Induced map on sections (sections taken in `C` and `C'`). -/
def onSections (α : (charts I F).obj X ⟶ (charts I F').obj Y') :
    F.obj ((sections I C).obj X) ⟶ F'.obj ((sections I C').obj Y') :=
  (isLimitOfPreserves F' (limit.isLimit Y')).lift
    ⟨_, (F.mapCone (limit.cone X)).π ≫ α⟩

@[reassoc]
lemma onSections_π (α : (charts I F).obj X ⟶ (charts I F').obj Y') (i) :
    onSections F F' α ≫ F'.map (limit.π _ i) =
      F.map (limit.π _ i) ≫ α.app i :=
  (isLimitOfPreserves F' (limit.isLimit Y')).fac _ i

variable {C'' : Type*} [Category* C''] (F'' : C'' ⥤ D)
    [HasLimitsOfShape (Chart I) C''] [PreservesLimitsOfShape (Chart I) F'']
    {Z' : Chart I ⥤ C''}

lemma onSections_comp (α : (charts I F).obj X ⟶ (charts I F').obj Y')
    (β : (charts I F').obj Y' ⟶ (charts I F'').obj Z') :
    onSections F F'' (α ≫ β) = onSections F F' α ≫ onSections F' F'' β := by
  apply map_sec_hom_ext
  intro i
  rw [Category.assoc, onSections_π, NatTrans.comp_app, onSections_π, onSections_π_assoc]

end

lemma onSections_map [PreservesLimitsOfShape (Chart I) F] (α : X ⟶ Y) :
    onSections F F ((charts I F).map α) = F.map ((sections I C).map α) := by
  apply map_sec_hom_ext
  intro i
  rw [onSections_π, ← F.map_comp, sec_π, F.map_comp]
  rfl

/-- Transfer intertwining to sections. -/
lemma onSections_square {W Z : Chart I ⥤ C'} (α : X ⟶ Y) (β : W ⟶ Z)
    (f : (charts I F).obj Y ⟶ (charts I F').obj Z)
    (g : (charts I F).obj X ⟶ (charts I F').obj W)
    (e : (charts I F).map α ≫ f = g ≫ (charts I F').map β) :
    F.map ((sections I C).map α) ≫ onSections F F' f =
      onSections F F' g ≫ F'.map ((sections I C').map β) := by
  apply map_sec_hom_ext
  intro i
  rw [Category.assoc, onSections_π, Category.assoc, ← F'.map_comp, sec_π,
    F'.map_comp, onSections_π_assoc, ← F.map_comp_assoc, sec_π, F.map_comp_assoc]
  exact congrArg (F.map (limit.π X i) ≫ ·) (NatTrans.congr_app e i)

end

variable {F F'} {T U : Type*} [Preorder T] [Preorder U]
    {X : Sh I T C} {Y : Sh I U C'} {r : T → U → Prop}

/-- Induced matched operation on sections. -/
def Γ (f : Across (charts I F) (charts I F') X Y r) : Across F F' (P2.Γ X) (P2.Γ Y) r where
  app x y h := onSections F F' (f.app x y h)
  naturality a b h h' := onSections_square F F' _ _ _ _ (f.naturality a b h h')

@[reassoc]
lemma Γ_π (f : Across (charts I F) (charts I F') X Y r) (x y h i) :
    f.Γ.app x y h ≫ F'.map (limit.π (Y.obj y) i) =
    F.map (limit.π (X.obj x) i) ≫ (f.app x y h).app i :=
  onSections_π _ _ _ _

section

variable [AddCommGroup T] [AddCommGroup U] [IsOrderedAddMonoid T] [IsOrderedAddMonoid U]
  [Preadditive C] [Preadditive C'] [Preadditive D] [HasFiniteColimits C] [HasFiniteColimits C']
  [F.Additive] [F'.Additive] [PreservesFiniteColimits F]
variable (f : Across (charts I F) (charts I F') X Y r)

variable (ps : List (Cut T)) (qs : List (Cut U))

@[reassoc]
lemma π_qslot_Γ (x y h) :
    F.map ((Γmap (QSlot.π X ps)).app x) ≫ (f.qslot ps qs).Γ.app x y h =
    f.Γ.app x y h.top ≫ F'.map ((Γmap (QSlot.π Y qs)).app y) :=
  onSections_square F F' _ _ _ _ (f.π_qslot ps qs x y h)

lemma qslot_nil_Γ (x y h) :
    (f.qslot [] []).Γ.app x y h = f.Γ.app x y h.top :=
  congrArg (onSections F F') (f.qslot_nil x y h)

@[reassoc]
lemma res_qslot_Γ (ps' qs') (hX hY) (x y h h') :
    F.map ((Γmap (QSlot.res X ps ps' hX)).app x) ≫ (f.qslot ps' qs').Γ.app x y h' =
    (f.qslot ps qs).Γ.app x y h ≫ F'.map ((Γmap (QSlot.res Y qs qs' hY)).app y) :=
  onSections_square F F' _ _ _ _ (f.qslot_res ps qs ps' qs' hX hY x y h h').symm

end
end Across

namespace Across

variable {ι : Type*} {T U : Type*} [Preorder T] [Preorder U]
  {C C' D : Type*} [Category* C] [Category* C'] [Category* D]
  {F : C ⥤ D} {F' : C' ⥤ D} {X : T ⥤ C} {Y : U ⥤ C'} {r : T → U → Prop}

instance [Preadditive D] : AddCommGroup (Across F F' X Y r) :=
  Equiv.addCommGroup
    (⟨toCross, ofCross, fun _ => rfl, fun _ => rfl⟩ : Across F F' X Y r ≃ Cross _ _ _)

variable [Preadditive D]

def evalAdd (x : T) (y : U) (h : r x y) :
    Across F F' X Y r →+ (F.obj (X.obj x) ⟶ F'.obj (Y.obj y)) where
  toFun f := f.app x y h
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp]
lemma zero_app (x y h) : (0 : Across F F' X Y r).app x y h = 0 := rfl

@[simp]
lemma add_app (f g : Across F F' X Y r) (x y h) :
    (f + g).app x y h = f.app x y h + g.app x y h := rfl

@[simp]
lemma sum_app (s : Finset ι) (f : ι → Across F F' X Y r) (x y h) :
    (∑ i ∈ s, f i).app x y h = ∑ i ∈ s, (f i).app x y h := map_sum (evalAdd x y h) f s

open QSlot


section
variable [AddCommGroup T] [AddCommGroup U] [IsOrderedAddMonoid T] [IsOrderedAddMonoid U]
  [HasZeroMorphisms C] [HasZeroMorphisms C'] [HasCokernels C] [HasCokernels C']
  [F.PreservesZeroMorphisms] [F'.PreservesZeroMorphisms]
  [∀ {X Y : C} (f : X ⟶ Y), PreservesColimit (parallelPair f 0) F]
  (ps : List (Cut T)) (qs : List (Cut U))

theorem qslot_sum (s : Finset ι) (f : ι → Across F F' X Y r) :
    (∑ i ∈ s, f i).qslot ps qs = ∑ i ∈ s, (f i).qslot ps qs := by
  ext x y h
  have := epi_map_π_app F X ps x
  rw [← cancel_epi (F.map ((π X ps).app x)), π_qslot, sum_app, sum_app,
    Preadditive.sum_comp, Preadditive.comp_sum]
  simp only [π_qslot]

theorem qslot_restrict (f : Across F F' X Y r) {r' : T → U → Prop} (hr : ∀ x y, r' x y → r x y) :
    (f.restrict hr).qslot ps qs = (f.qslot ps qs).restrict (fun _ _ h => h.mono hr) := by
  ext x y h
  have := epi_map_π_app F X ps x
  rw [← cancel_epi (F.map ((π X ps).app x)), restrict_app, π_qslot, π_qslot, restrict_app]

end

open P2

variable {I : Type*} [HasLimitsOfShape (Chart I) C]
  [HasLimitsOfShape (Chart I) C'] [PreservesLimitsOfShape (Chart I) F']

set_option backward.isDefEq.respectTransparency false

theorem onSections_zero (Z : Chart I ⥤ C) (W : Chart I ⥤ C') :
    onSections F F' (0 : (charts I F).obj Z ⟶ (charts I F').obj W) = 0 :=
  map_sec_hom_ext F' fun i => by rw [zero_comp, onSections_π]; simp

theorem onSections_sum {Z : Chart I ⥤ C} {W : Chart I ⥤ C'} (s : Finset ι)
    (f : ι → ((charts I F).obj Z ⟶ (charts I F').obj W)) :
    onSections F F' (∑ i ∈ s, f i) = ∑ i ∈ s, onSections F F' (f i) := by
  apply map_sec_hom_ext F'
  intro c
  rw [Preadditive.sum_comp, onSections_π]
  simp [onSections_π, Preadditive.comp_sum]

theorem Γ_sum {X : Sh I T C} {Y : Sh I U C'} (s : Finset ι)
    (f : ι → Across (charts I F) (charts I F') X Y r) :
    (∑ i ∈ s, f i).Γ = ∑ i ∈ s, (f i).Γ := by
  ext
  rw [sum_app]
  change onSections F F' ((∑ i ∈ s, f i).app _ _ _) = _
  rw [sum_app, onSections_sum]
  rfl

end Across
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
