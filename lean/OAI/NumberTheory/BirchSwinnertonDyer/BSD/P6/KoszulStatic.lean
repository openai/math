module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Koszul.Run
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Redepth

/-!
# Static coefficients

Tame arrows act statically on redepthed lists. For singleton this action
can also be identified at a fixed speed without speed loss.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6
open _root_.CategoryTheory CategoryTheory Depth P3.Vol

namespace RList

variable {C : Type*} [Category C] [Preadditive C] [CostCat C]
  {W W' W'' : C}


/-- Static action of a tame coefficient on a list. -/
def coefficient (X : RList) (a : W ⟶ W') (ha : Tame a) : X.ent W ⟶ X.ent W' :=
  ⟨Mat.diag (fun _ => Formal.const a), by
    apply DBound.isPropagator (k := Label.basic) (p := 0)
    exact DWt.diag (.const ..) (.const ..) (by simp)
      (of_eweight ((IsEntire.const ha).eWeight _))⟩

variable (X : RList) (a : W ⟶ W') (ha : Tame a)

@[simp] theorem coefficient_self (i) :
    X.coefficient a ha i i = Formal.const a :=
  Mat.diag_self _ _

@[simp] theorem coefficient_ne {i j} (h : i ≠ j) :
    X.coefficient a ha i j = 0 :=
  Mat.diag_ne _ h

theorem coefficient_id :
    X.coefficient (𝟙 W) (.id _) = 𝟙 _ := rfl

theorem comp_coefficient {Y : RList} (f : Y.ent W'' ⟶ X.ent W) (i j) :
    (f ≫ X.coefficient a ha) i j = f i j ≫ Formal.const a :=
  Mat.comp_diag_apply _ _ _ _

theorem coefficient_comp {Y : RList} (g : X.ent W' ⟶ Y.ent W'') (i j) :
    (X.coefficient a ha ≫ g) i j = Formal.const a ≫ g i j :=
  Mat.diag_comp_apply _ _ _ _

theorem coefficient_comp_coefficient (b : W' ⟶ W'') (hb : Tame b) :
    X.coefficient a ha ≫ X.coefficient b hb = X.coefficient _ (ha.comp hb) := by
  ext i j : 2
  rw [comp_coefficient]
  by_cases h : i = j
  · subst j; rw [coefficient_self, coefficient_self, Formal.const_comp]
  · simp [h]

variable [HasTower C]

theorem at_coefficient [Linear ℝ C]
    (p : X → ℝ) (b : (X.seq W).tower ⟶ (X.seq W').tower) (hb : Tame b)
    (hπ : ∀ x, b ≫ (X.seq W').tπ x = (X.seq W).tπ x ≫ a) :
    RA.At (X.coefficient a ha) p p (Entire.const hb) := by
  refine Emits.of_pick id (fun _ _ h => coefficient_ne _ _ _ h.symm) ?_
  intro y
  rw [id_eq, coefficient_self, DSeq.rProj, DSeq.rProj, Linear.comp_smul, Linear.smul_comp]
  change _ • (Formal.const b ≫ Formal.const _) = _ • (Formal.const _ ≫ Formal.const _)
  rw [← Formal.const_comp, ← Formal.const_comp, hπ]

section Singleton
variable [TowerCost C]

theorem tameIn (W : C) : Tame ((seq 1 W).tι ()) :=
  Tame.of_ocost_zero ((seq 1 W).ocost_tι ())

theorem tameOut (W : C) : Tame ((seq 1 W).tπ ()) :=
  Tame.of_ocost_zero ((seq 1 W).ocost_tπ ())

/-- The tower of a singleton list. -/
def floorOne (W : C) : Entire.of W ≅ floor 1 W where
  hom := Entire.const (tameIn W)
  inv := Entire.const (tameOut W)
  hom_inv_id := by
    ext : 1
    change Formal.const _ ≫ Formal.const _ = Formal.const (𝟙 W)
    rw [← Formal.const_comp, DSeq.tι_tπ]
  inv_hom_id := by
    ext : 1
    change Formal.const _ ≫ Formal.const _ = Formal.const (𝟙 _)
    rw [← Formal.const_comp]
    congr 1
    apply DSeq.tower_ext
    rintro ⟨⟩
    rw [Category.assoc, DSeq.tι_tπ, Category.comp_id, Category.id_comp]

theorem at_floorOne [Linear ℝ C] :
    RA.At (coefficient 1 a ha) 0 0
      ((floorOne W).inv ≫ Entire.const ha ≫ (floorOne W').hom) := by
  rw [show (floorOne W).inv = Entire.const (tameOut W) from rfl,
    show (floorOne W').hom = Entire.const (tameIn W') from rfl,
    ← Entire.const_comp, ← Entire.const_comp]
  apply at_coefficient
  rintro ⟨⟩
  rw [Category.assoc, Category.assoc, DSeq.tι_tπ, Category.comp_id]

variable [Linear ℝ C] [CostLinear ℝ C] {D : Type*} [Category D]
  [Limits.HasColimitsOfShape Speed D] (F : Entire C ⥤ D)

/-- Growth-module of a singleton list. -/
def startOne (W : C) :
    F.obj (Entire.of W) ≅ (growth F).obj (ent 1 W) :=
  F.mapIso (floorOne W) ≪≫ asIso (start F 1 W)

theorem startOne_hom (W : C) :
    (startOne F W).hom = F.map (floorOne W).hom ≫ start F 1 W := rfl

theorem startOne_nat :
    (startOne F W).hom ≫ (growth F).map (coefficient 1 a ha) =
      F.map (Entire.const ha) ≫ (startOne F W').hom := by
  rw [startOne_hom, Category.assoc, start_naturality F (at_floorOne a ha),
    ← Category.assoc, ← F.map_comp, Iso.hom_inv_id_assoc, F.map_comp,
    Category.assoc, startOne_hom]

/-- Scalar input column of the floor operator. -/
def column {X : RList} (f : RM W 1 X) : Entire.of W ⟶ X.floor W :=
  (floorOne W).hom ≫ f.operator

theorem startOne_column {X : RList} {f : RM W 1 X} (hf : f.Works) :
    (startOne F W).hom ≫ (growth F).map f.place =
      F.map (column f) ≫ start F X W := by
  rw [startOne_hom, Category.assoc, hf.start_naturality, column, F.map_comp, Category.assoc]

end Singleton
end RList

section
variable {C : Type*} [Category C] [Preadditive C] [CostCat C]
    [Linear ℝ C] [CostLinear ℝ C] {W W' : C}

theorem RM.Inter.place {a : W ⟶ W'} {X Y : RList} {f : RM W X Y} {g : RM W' X Y}
    (h : Inter a f g) (ha : Tame a) :
    f.place ≫ Y.coefficient a ha = X.coefficient a ha ≫ g.place := by
  ext i j : 2
  rw [RList.comp_coefficient, RList.coefficient_comp]
  exact iff.mp h i j

theorem RM.place_diag (a : End W) (ha : Tame a) (X : RList) :
    (diag X a ha).place = X.coefficient a ha := by
  ext i j : 2
  classical
  rw [place_apply, diag_apply]
  by_cases h : i = j
  · subst j; rw [_root_.ite_eq_left rfl, RList.coefficient_self]; rfl
  · rw [_root_.ite_eq_right h, RList.coefficient_ne _ _ _ h]

def RM.placeAdd {X Y : RList} : RM W X Y →+ (X.ent W ⟶ Y.ent W) :=
  ⟨⟨RM.place, RM.place_zero⟩, RM.place_add⟩
end

namespace Koszul

variable {P : Probe} [P.Saturated] {C : Type*} [Category C] [Abelian C]
    (F : EntCat (Ban ℝ P) ⥤ C) [F.Additive]

/-- Realize via redepthing. -/
def run : Run P C where
  obj W X := F.obj (X.ent W)
  act := F.mapAddHom.comp RM.placeAdd
  one := congrArg F.map RM.place_one |>.trans (F.map_id _)
  mul f g := congrArg F.map (RM.place_mul g f) |>.trans (F.map_comp _ _)
  sta X a ha := F.map (X.coefficient a ha)
  inter := by
    intro W W' X Y a ha f g h
    have e := congrArg F.map (h.place ha)
    rw [F.map_comp, F.map_comp] at e
    exact e
  sta_id := congrArg F.map (RList.coefficient_id _) |>.trans (F.map_id _)
  sta_comp _ _ _ _ := by rw [← F.map_comp, RList.coefficient_comp_coefficient]

variable {W : Ban ℝ P} {X Y : RList}

theorem run_act (f : RM W X Y) :
    (run F).act f = F.map f.place := rfl

theorem run_act_diag (a : End W) (ha : Tame a) (X : RList) :
    (run F).act (RM.diag X a ha) = (run F).sta X a ha := by
  rw [run_act, RM.place_diag]; rfl

end Koszul

/-! ### Comparing pivots -/
namespace Koszul

open Limits SharedCat FM

section
variable {C : Type*} [Category C] [Abelian C] {X Y : C}
    (a : X ⟶ Y) (b : Y ⟶ X)

theorem miss_inter :
    miss (a ≫ b) ≫ a = a ≫ miss (b ≫ a) := by
  simp [miss, Preadditive.comp_sub, Preadditive.sub_comp]

def switchCoker : cokernel (miss (a ≫ b)) ⟶ cokernel (miss (b ≫ a)) :=
  cokernel.map _ _ a a (miss_inter a b)

theorem switch_twice :
    switchCoker a b ≫ switchCoker b a = 𝟙 _ := by
  rw [← cancel_epi (cokernel.π _), Category.comp_id,
    ← Category.assoc, switchCoker, cokernel.map, cokernel.π_desc,
    Category.assoc, switchCoker, cokernel.map, cokernel.π_desc, ← Category.assoc]
  have h := cokernel.condition (miss (a ≫ b))
  rw [show miss (a ≫ b) = 𝟙 _ - a ≫ b from rfl,
    Preadditive.sub_comp, Category.id_comp] at h
  exact (sub_eq_zero.mp h).symm

def switchIso : cokernel (miss (a ≫ b)) ≅ cokernel (miss (b ≫ a)) :=
  ⟨_, _, switch_twice _ _, switch_twice _ _⟩

theorem mono_switch (h : Mono (miss (a ≫ b))) : Mono (miss (b ≫ a)) := by
  apply Preadditive.mono_of_cancel_zero
  intro Z g hg
  have hb : g ≫ b = 0 := by
    rw [← cancel_mono (miss (a ≫ b)), Category.assoc, ← miss_inter,
      ← Category.assoc, hg, zero_comp, zero_comp]
  rwa [miss, Preadditive.comp_sub, Category.comp_id, ← Category.assoc, hb, zero_comp,
    sub_zero] at hg

theorem solve_switch (z : El X) :
    (∃ y, ap (miss (a ≫ b)) y = z) ↔
      (∃ y, ap (miss (b ≫ a)) y = ap a z) := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨ap a y, by rw [← ap_comp, ← ap_comp, miss_inter]⟩
  · rintro ⟨y, e⟩
    refine ⟨z + ap b y, ?_⟩
    rw [map_add, ← ap_comp b, ← miss_inter, ap_comp, e]
    simp [miss]

end

variable {C : Type*} [Category C] [Preadditive C] [CostCat C]
    [Linear ℝ C] [CostLinear ℝ C] [HasTower C] [TowerCost C]
    {D : Type*} [Category D] [Abelian D] [HasColimitsOfShape Speed D]
    (F : Entire C ⥤ D) [F.Additive]
    {W : C} {X : RList} {f : RM W X X}

/-- On 1−rapid, the floor and growth realizations have the same defect. -/
theorem growth_mono (hf : f.Rapid) (h : Mono (F.map (𝟙 _ - f.operator))) :
    Mono (miss ((growth F).map f.place)) := by
  rw [← hf.back_start]
  apply mono_switch
  rw [hf.start_back]
  rwa [F.map_sub, F.map_id] at h

theorem growth_coker (hf : f.Rapid) :
    Nonempty (cokernel (miss ((growth F).map f.place)) ≅
      cokernel (F.map (𝟙 _ - f.operator))) := by
  rw [F.map_sub, F.map_id, ← hf.start_back, ← hf.back_start]
  exact ⟨switchIso _ _⟩

/-- Solving the detector equation can equivalently be tested on the floor
or in the growth union. -/
theorem growth_solve {h : RM W 1 X} (hf : f.Rapid) (hh : h.Works)
    (z : El (F.obj (Entire.of W))) :
    (∃ y, ap (F.map (𝟙 _ - f.operator)) y = ap (F.map (RList.column h)) z) ↔
      (∃ y, ap (miss ((growth F).map f.place)) y =
        ap ((growth F).map h.place) (ap (RList.startOne F W).hom z)) := by
  simp only [← ap_comp, RList.startOne_column F hh]
  rw [F.map_sub, F.map_id, ← hf.start_back, ← hf.back_start]
  simp only [ap_comp]
  exact solve_switch _ _ _

end Koszul
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6
