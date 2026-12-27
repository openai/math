module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SliceSat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Zoom

/-!
# Gluing through the leg-grading

Window operators on a legged diagram are equivalent to window operators
on the plain slices, respecting promotion. We only need reconstruction,
reflection and some basic properties.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits Function
open BSD.P2 BSD.P3.Patch BSD.SharedCat
open scoped BSD.SharedCat.Cut

namespace BSD.P4.LegTwist

variable {I P S L : Type}
  [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P]
  [AddCommGroup S] [PartialOrder S] [SeamFlip S] [IsOrderedAddMonoid S]
  [AddCommGroup L] [PartialOrder L] [IsOrderedAddMonoid L]

abbrev simplex : TMap (Twist I P S) (LegTwist I P S L) := TMap.ofHom plain

open QSlot

section

variable {D : Type*} [Category* D]
variable (F : (LegTwist I P S L) ⥤ D)
variable {l m : I → L}

theorem reg_of_sheet (a : Cut (Twist I P S)) (h : ∀ l, Reg (sheet F l) a) :
    Reg F (simplex.cut a) := by
  intro x
  have e : x - (simplex.cut a).val = slice x.leg (x.twist - a.val) :=
    ((slice x.leg).sub x.twist a).symm
  unfold QSlot.inc
  suffices ∀ y, y = slice x.leg (x.twist - a.val) → ∀ g : y ⟶ x, Mono (F.map g) from this _ e _
  rintro _ rfl _
  exact h x.leg x.twist

variable [Abelian D]

theorem reg_slot_of_sheet (a : Cut (Twist I P S)) (ps)
    (h : ∀ l, Reg (QSlot (sheet F l) ps) a) :
    Reg (QSlot F (ps.map simplex.cut)) (simplex.cut a) :=
  reg_of_sheet _ _ fun l => (h l).of_iso (QSlot.reindex F ps (slice l))

abbrev slotSheet (ps : List (Cut (Twist I P S))) (l : I → L) :
    QSlot (sheet F l) ps ≅ sheet (QSlot F (ps.map simplex.cut)) l :=
  QSlot.reindex F ps (slice l)

@[reassoc] theorem π_slotSheet (ps : List (Cut (Twist I P S))) (l) :
    π _ _ ≫ (slotSheet F ps l).hom =
      sheetMap l (π F (ps.map simplex.cut)) :=
  π_reindex_hom ..

@[reassoc] theorem promote_slotSheet (ps : List (Cut (Twist I P S))) (h : l ≤ m) :
    (slotSheet F ps l).hom ≫ promote _ h =
      map ps (promote F h) ≫ (slotSheet F ps m).hom := by
  rw [← cancel_epi (π _ ps), π_slotSheet_assoc, π_map_assoc, π_slotSheet, promote_sheetMap]

variable (ps : List (Cut (Twist I P S)))

abbrev slotPull (l : I → L) :
    End (QSlot F (ps.map simplex.cut)) →+* End (QSlot (sheet F l) ps) :=
  QSlot.pull (slice l) F ps


@[reassoc] theorem slotPull_hom (f) (l) :
    slotPull F ps l f ≫ (slotSheet F ps l).hom =
      (slotSheet F ps l).hom ≫ sheetMap l f :=
  QSlot.pull_hom ..

theorem slotPull_ext {f g} (h : ∀ l, slotPull F ps l f = slotPull F ps l g) : f = g :=
  sheetMap_ext fun l => by
    rw [← cancel_epi (slotSheet F ps l).hom, ← slotPull_hom, ← slotPull_hom, h]

theorem exists_slot_pull (f : ∀ l, End (QSlot (sheet F l) ps))
    (hf : ∀ {l m} (h : l ≤ m),
      map ps (promote F h) ≫ f m = f l ≫ map ps (promote F h)) :
    ∃ g, ∀ l, slotPull F ps l g = f l := by
  let j l := (slotSheet F ps l).inv ≫ f l ≫ (slotSheet F ps l).hom
  have hj {l m} (h : l ≤ m) :
      promote _ h ≫ j m = j l ≫ promote _ h := by
    unfold j
    rw [← cancel_epi (slotSheet F ps l).hom, promote_slotSheet_assoc,
      Iso.hom_inv_id_assoc, ← Category.assoc, hf]
    simp [promote_slotSheet]
  refine ⟨ofSheetMap j hj, fun l => ?_⟩
  erw [← cancel_mono (slotSheet F ps l).hom, slotPull_hom, sheetMap_of]
  simp [j]


abbrev towerPull (l : I → L) :
    TowerEnd F (ps.map simplex.cut) →+* TowerEnd (sheet F l) ps :=
  TowerEnd.pull (slice l) F ps

/-- Checking equality on mapped levels. -/
private theorem slot_ext_alt {qs}
    {f g : TowerEnd F qs} (e : ps.map simplex.cut = qs)
    (h : ∀ n h', TowerEnd.slot ((level ps n).map simplex.cut) h' f =
      TowerEnd.slot _ h' g) : f = g := by
  subst qs
  apply TowerEnd.ext
  intro n
  specialize h n
  rw [map_level] at h
  exact h _

theorem live_mapped (n) :
    Live F (ps.map simplex.cut) ((level ps n).map simplex.cut) := by
  rw [map_level]
  exact .level F _ _

theorem towerPull_level (f l n) :
    TowerEnd.atLevel n (towerPull F ps l f) =
      slotPull F _ l (TowerEnd.slot _ (live_mapped F ps n) f) :=
  TowerEnd.atLevel_pull ..

theorem towerPull_ext {f g} (h : ∀ l, towerPull F ps l f = towerPull F ps l g) :
    f = g := by
  refine slot_ext_alt F ps rfl (fun n _ => slotPull_ext F _ fun l => ?_)
  rw [← towerPull_level, ← towerPull_level, h]


private theorem altLevels {qs} (rs : ℕ → _) (e : rs = level qs)
    (f : ∀ n, End (QSlot F (rs n)))
    (h : ∀ n m, n ≤ m → ∀ h', descend h' (f m) = f n) :
    ∃ g : TowerEnd F qs, ∀ n h', TowerEnd.slot (rs n) h' g = f n := by
  subst rs
  exact ⟨TowerEnd.ofLevels f (fun n m p => h n m p _),
    fun n _ => TowerEnd.atLevel_ofLevels f _ n⟩

theorem exists_tower_pull (f : ∀ l, TowerEnd (sheet F l) ps)
    (hf : ∀ n {l m} (h : l ≤ m),
      map _ (promote F h) ≫ TowerEnd.atLevel n (f m) =
        TowerEnd.atLevel n (f l) ≫ map _ (promote F h)) :
    ∃ g, ∀ l, towerPull F ps l g = f l := by
  choose u hu using fun n => exists_slot_pull F (level ps n)
    (fun l => TowerEnd.atLevel n (f l)) (hf n)
  have h n m (p : n ≤ m) (h') : descend h' (u m) = u n := by
    refine slotPull_ext F _ fun l => ?_
    rw [show slotPull F _ l (descend h' (u m)) =
        descend (.level _ _ p) (slotPull F _ l (u m)) from
        (descend_pull (slice l) h' (u m)).symm, hu, hu]
    exact TowerEnd.descend_slot ..
  obtain ⟨g,hg⟩ := altLevels F _ (funext (map_level simplex ps)) u h
  exact ⟨g,fun l => TowerEnd.ext (fun n => by rw [towerPull_level, hg, hu])⟩

theorem comm_of_sheet (qs) {f g}
    (h : ∀ l, TowerEnd.Comm (towerPull F ps l f) (towerPull F qs l g)) :
    TowerEnd.Comm f g := by
  rw [TowerEnd.comm_iff_append]
  refine slot_ext_alt F (ps ++ qs) List.map_append (fun n h' => ?_)
  let r := level (ps ++ qs) n
  let rs := r.map (simplex (L := L)).cut
  have hp : Live F (ps.map simplex.cut) rs :=
    h'.subset (List.subset_append_left ..)
  have hq : Live F (qs.map simplex.cut) rs :=
    h'.subset (List.subset_append_right ..)
  rw [map_mul, map_mul]
  change Commute (TowerEnd.slot rs hp f) (TowerEnd.slot rs hq g)
  refine slotPull_ext F r fun l => ?_
  rw [map_mul, map_mul]
  have e := h l r (hp.reindex (slice l)) (hq.reindex (slice l))
  unfold towerPull at e
  erw [TowerEnd.slot_pull (slice l) _ hp, TowerEnd.slot_pull (slice l) _ hq] at e
  exact e

end

variable {C : Type} [Preorder C]
variable {Q : Type*} [Category* Q] [Preadditive Q]
variable (F : LegTwist I P S L ⥤ C ⥤ Obj Q)
variable (a b : Cut (Twist I P S))

open Space

theorem zoomComp_sheet_bijective (r : Obj Q ⥤ AddCommGrpCat) :
    Bijective (fun x l => zoomComp F r (slice l) (a := a) (b := simplex.cut a) rfl x) :=
  zoomComp_bijective _ _ _ _
    ⟨fun _ _ e => Prod.ext (congrArg leg e) (congrArg twist e),
      fun x => ⟨(x.leg,x.twist),rfl⟩⟩

private theorem range_pi {X I' : Type*} {Y : I' → Type*}
    (p : ∀ i, X → Y i) (hp : Bijective (fun x i => p i x))
    (f : X → X) (g : ∀ i, Y i → Y i) (h : ∀ i x, p i (f x) = g i (p i x)) (x) :
    x ∈ Set.range f ↔ ∀ i, p i x ∈ Set.range (g i) := by
  constructor
  · rintro ⟨y,rfl⟩ i
    exact ⟨_, (h i y).symm⟩
  · intro hx
    choose z hz using hx
    obtain ⟨y,rfl⟩ := hp.2 z
    exact ⟨_,hp.1 (funext (fun i => (h i y).trans (hz i)))⟩

theorem duration_of_sheet (f : TowerEnd F [simplex.cut a])
    (hi : ∀ l, Reg (sheet F l) a)
    (hb : ∃ n : ℕ, b ≤ n • a)
    (h : ∀ l, LevelDuration (towerPull F [a] l f) b) :
    LevelDuration f (simplex.cut b) := by
  obtain ⟨n,hn⟩ := hb
  have hr := reg_of_sheet F a hi
  have hb : (simplex (L := L)).cut b ≤ n • (simplex (L := L)).cut a := by
    rw [← map_nsmul]
    exact simplex.cut.monotone' hn
  rw [levelDuration_iff_testTower f hr ⟨n,hb⟩]
  intro t
  let r := Obj.eval t
  have inj := injective_shift_mono hb (injective_shift_nsmul (injective_shift_compAt
    (injective_test_shift F r _ hr)) n)
  have hall l := testTower_duration r (hi l) ⟨n,hn⟩ (h l)
  let p l := zoomComp F r (slice l) (a := a) (b := simplex.cut a) rfl
  have hp := zoomComp_sheet_bijective F a r
  let X := (test F r).compAt (simplex.cut a)
  let Y l := (test (sheet F l) r).compAt a
  have hg l x : p l (testTower F r _ f x) =
      testTower _ r _ (towerPull F [a] l f) (p l x) :=
    zoomComp_tower F r (slice l) (a := a) f x
  have hs l x : p l (X.shift (simplex.cut b) x) = (Y l).shift b (p l x) :=
    zoomComp_shift r (slice l) (a := a) rfl b x
  refine Map.hasDuration_of_image ((towerAction F r _).degree f) inj ?_ ?_
  · refine (injective_iff_map_eq_zero _).mpr fun x hx => inj (hp.1 (funext (fun l => ?_)))
    change p l (X.shift _ x) = p l (X.shift _ 0)
    rw [hs,_root_.map_zero,_root_.map_zero]
    apply ((hall l).kernel _).mp
    rw [← hg, hx, _root_.map_zero]
  · ext x
    rw [range_pi (Y := fun l => Y l) (fun l => p l) hp _
        (fun l => testTower _ r _ (towerPull F [a] l f)) hg,
        range_pi (Y := fun l => Y l) (fun l => p l) hp _ (fun l => (Y l).shift b) hs]
    exact forall_congr' fun l => Set.ext_iff.mp (hall l).image _


variable (N : Net I (Twist I P S))

private theorem exists_op (ps) {A : Type*} [Ring A]
    (f : ∀ l, A →+* TowerEnd (sheet F l) ps)
    (hf : ∀ x n {l m} (h : l ≤ m),
      map _ (promote F h) ≫ TowerEnd.atLevel n (f m x) =
        TowerEnd.atLevel n (f l x) ≫ map _ (promote F h)) :
    ∃ g : A →+* TowerEnd F (ps.map simplex.cut), ∀ x l, towerPull F ps l (g x) = f l x := by
  choose g hg using fun x => exists_tower_pull F ps (fun l => f l x) (hf x)
  exact ⟨{ toFun := g
           map_zero' := towerPull_ext F ps fun l => by simp [hg]
           map_one' := towerPull_ext F ps fun l => by simp [hg]
           map_add' := fun _ _ => towerPull_ext F ps fun l => by simp [hg]
           map_mul' := fun _ _ => towerPull_ext F ps fun l => by simp [hg] }, hg⟩

abbrev skySlice (s : Skylight (N.push simplex) F) (l : I → L) :
    Skylight N (sheet F l) :=
  Skylight.pull (slice l) N s

theorem exists_sky (s : ∀ l, Skylight N (sheet F l))
    (hp : ∀ {l m} (h : l ≤ m), (s l).Respects (s m) (Sat.ofNat (promote F h))) :
    ∃ t, ∀ l, skySlice F N t l = s l := by
  choose op hop using fun i => exists_op F [N.c i] (fun l => (s l).op i)
    (fun x n _ _ h => by
      have e := hp h i n x
      rw [Sat.ofNat_qslot] at e
      conv_lhs => lhs; rw [← Sat.nat_ofNat (map _ (promote F h))]
      conv_rhs => rhs; rw [← Sat.nat_ofNat (map _ (promote F h))]
      exact congrArg Sat.nat e.symm)

  let t : Skylight (N.push simplex) F :=
    { op := op
      dur := fun i => duration_of_sheet F (N.c i) (N.c i) _ (fun l => (s l).reg i)
        ⟨1,by simp⟩ (fun l => by erw [hop]; exact (s l).dur i)
      joint := fun i j x y => comm_of_sheet F [N.c i] [N.c j] fun l => by
        erw [hop,hop]
        exact (s l).joint i j x y
      box := fun i js h k => by
        rw [← Net.map_box]
        exact reg_slot_of_sheet F _ _ (fun l => (s l).box i js h k) }
  exact ⟨t, fun l => Skylight.ext (funext fun i => RingHom.ext fun x => hop i x l)⟩


variable (G : LegTwist I P S L ⥤ C ⥤ Obj Q)

private theorem zoom_sheetMap (f : F ⟶ G) (l)
    (r : Obj Q ⥤ AddCommGrpCat) (x) :
    zoomComp G r (slice l) (a := a) (b := simplex.cut a) rfl
      ((testMap (Sat.ofNat f) r).compAt _ x) =
    (testMap (Sat.ofNat (sheetMap l f)) r).compAt _
      (zoomComp F r (slice l) rfl x) :=
  zoomComp_map r (slice l) rfl _ rfl _ _
    (fun t => by rw [add_zero,add_zero]) (fun _ => rfl) x

theorem respects_of_sheet (f : F ⟶ G)
    {s : Skylight (N.push simplex) F} {t : Skylight (N.push simplex) G}
    (h : ∀ l, (skySlice F N s l).Respects (skySlice G N t l)
      (Sat.ofNat (sheetMap l f))) :
    s.Respects t (Sat.ofNat f) := by
  rw [Skylight.respects_iff_eval]
  intro r i z x
  refine (zoomComp_sheet_bijective G (N.c i) (Obj.eval r)).1 (funext fun l => ?_)
  let e := Obj.eval r
  let M := (testMap (Sat.ofNat (sheetMap l f)) e).compAt (N.c i)
  let Y := (((skySlice G N t l).eval r).w i).act z
  let v := zoomComp F e (slice l) (a := N.c i) (b := simplex.cut _) rfl x
  exact (zoom_sheetMap F (N.c i) G f l e (((s.eval r).w i).act z x)).trans <|
    (congrArg M (zoomComp_act e (slice l) N s i z x)).trans <|
    ((h l).test e i z v).trans <|
    (congrArg Y (zoom_sheetMap F (N.c i) G f l e x).symm).trans
      (zoomComp_act e (slice l) N t i z _).symm

variable {D : Type*} [Category* D]

attribute [local instance 2000] Preorder.smallCategory

/-- Uses `Preorder.smallCategory` on the source. -/
def layers (F : LegTwist I P S L ⥤ D) : (I → L) ⥤ Twist I P S ⥤ D where
  obj := sheet F
  map g := promote F g.le
  map_id _ := promote_id _
  map_comp _ _ := (promote_comp ..).symm

theorem layers_surjective :
    Surjective (layers : (LegTwist I P S L ⥤ D) → _) := by
  intro M
  let X : LegTwist I P S L ⥤ D :=
    { obj := fun x => (M.obj x.leg).obj x.twist
      map := fun {x y} g => (M.obj x.leg).map (homOfLE g.le.1) ≫
        (M.map (homOfLE g.le.2)).app y.twist
      map_id := fun x => by
        change (M.obj x.leg).map (𝟙 _) ≫ (M.map (𝟙 _)).app _ = _
        simp
      map_comp := fun g h => by
        rw [Category.assoc, ← NatTrans.naturality_assoc,
          ← Category.assoc, ← CategoryTheory.Functor.map_comp,
          ← NatTrans.comp_app, ← CategoryTheory.Functor.map_comp]
        rfl }
  have ob l : (layers X).obj l = M.obj l :=
    CategoryTheory.Functor.hext (fun _ => rfl) fun x y g => heq_of_eq (by
      change (M.obj l).map g ≫ (M.map (𝟙 _)).app y = _
      simp)
  refine ⟨X, CategoryTheory.Functor.ext ob (fun l m g => NatTrans.ext (funext (fun x => ?_)))⟩
  simp only [NatTrans.comp_app, eqToHom_app]
  change (M.obj l).map (𝟙 _) ≫ (M.map g).app x =
    𝟙 _ ≫ (M.map g).app x ≫ 𝟙 _
  simp

end BSD.P4.LegTwist

end OAI.NumberTheory.BirchSwinnertonDyer
