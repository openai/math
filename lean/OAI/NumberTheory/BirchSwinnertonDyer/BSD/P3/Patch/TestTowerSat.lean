module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.CompSlot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TowerSat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.TestObj

/-!
# Tower maps versus window maps
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.SharedCat _root_.CategoryTheory CategoryTheory CategoryTheory.Limits Function
open scoped BSD.SharedCat.Cut

namespace BSD.P3.Patch

universe u v w z
open Space
variable {C : Type} [Preorder C]
variable {T : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {I : Type}
open QSlot

variable {d e : T} {a : Cut T} {ps qs : List (Cut T)}

section
variable {D : Type*} [Category* D] [Abelian D]
variable {F G H : T ⥤ C ⥤ D}
variable (f : TowerSat F G [a] d)
variable (r : D ⥤ AddCommGrpCat.{u})

theorem test_res_towerSlot (p q)
    (hp : Restr F ps qs) (hq : Restr G ps qs) (x) :
    testNat (QSlot.res G _ _ hq) r (testMap (f.slot p q) r x) =
      testMap (f.slot (p.res hp) (q.res hq)) r (testNat (QSlot.res F _ _ hp) r x) := by
  have e : (f.slot p q).append (QSlot.res G _ _ hq) =
      (f.slot (p.res hp) (q.res hq)).prepend (QSlot.res F _ _ hp) :=
    Sat.ext fun _ _ _ => (f.res_slot p q hp hq ..).symm
  rw [← Map.comp_apply, ← testMap_append, e, testMap_prepend]; rfl

variable [PreservesFiniteLimits r] [PreservesFiniteColimits r]

def testTowerSat :
    Map ((test F r).compAt a) ((test G r).compAt a) :=
  levLift (fun n => (testMap (f.slot (live_at F a n) (live_at G a n)) r).comp (levπ F r a n))
    (by
      intro m n h x
      unfold levRes levπ
      rw [Map.comp_apply, Map.comp_apply, test_res_towerSlot _ _ _ _ (restr_at F a h), res_winπ _ _ _ (live_at F a m)])


theorem degree_testTowerSat : (testTowerSat f r).Degree d :=
  degree_levLift _ _ fun _ => (degree_testMap ..).comp_zero (isSlot_winπ ..).degree

theorem levπ_testTowerSat (n x) :
    levπ G r a n (testTowerSat f r x) =
      testMap (f.slot (live_at F a n) (live_at G a n)) r (levπ F r a n x) :=
  levπ_lift ..

theorem winπ_testTowerSat (p : Live F [a] ps) (q : Live G [a] ps) (x) :
    winπ G r q (testTowerSat f r x) = testMap (f.slot p q) r (winπ F r p x) := by
  obtain ⟨n,hp,hq⟩ := p.exists_common_level q
  change Restr F [n • a] _ at hp
  change Restr G [n • a] _ at hq
  rw [← res_winπ _ _ (live_at G a n) _ hq, ← levπ, levπ_testTowerSat,
    test_res_towerSlot f r _ _ hp, levπ, res_winπ _ _ _ p]

variable {r} in
theorem testTowerSat_LE {s : D ⥤ AddCommGrpCat.{u}}
    [PreservesFiniteLimits s] [PreservesFiniteColimits s] (h : r ⟶ s) (x) :
    testTowerSat f s ((testLE F h).compAt a x) =
      (testLE G h).compAt a (testTowerSat f r x) :=
  lev_ext fun n => by
    rw [levπ_testTowerSat]
    unfold levπ
    rw [winπ_LE, winπ_LE, winπ_testTowerSat _ _ (live_at F a n), testMap_le]

theorem testTowerSat_ofSat (g : Sat F G d) :
    testTowerSat (TowerSat.ofSat [a] g) r = (testMap g r).compAt a := by
  ext x
  exact lev_ext fun n => (levπ_testTowerSat ..).trans (winπ_map ..).symm


theorem testTowerSat_comp (g : TowerSat G H [a] e) :
    testTowerSat (f.comp g) r = (testTowerSat g r).comp (testTowerSat f r) :=
  Map.ext fun x => lev_ext fun n => by
    rw [levπ_testTowerSat, Map.comp_apply, levπ_testTowerSat, levπ_testTowerSat,
      TowerSat.slot_comp f g _ (live_at G a n), testMap_comp, Map.comp_apply]

theorem testTowerSat_id :
    testTowerSat (TowerSat.id F [a]) r = Map.id _ :=
  Map.ext fun x => lev_ext fun n => by
    rw [levπ_testTowerSat, TowerSat.slot_id, testMap_id]; rfl

theorem testTowerSat_relax (h : d ≤ e) :
    testTowerSat (f.relax h) r =
      (((test G r).compAt a).shift (Cut.ofLE h)).comp (testTowerSat f r) :=
  Map.ext fun x => lev_ext fun n => by
    rw [levπ_testTowerSat, TowerSat.slot_relax, testMap_relax, Map.comp_apply, Map.comp_apply,
      Map.map_shift, levπ_testTowerSat]

variable [r.Additive]

theorem testTowerSat_ofEnd (g : TowerEnd F [a]) :
    testTowerSat (TowerSat.ofEnd g) r = testTower F r a g :=
  Map.ext fun _ => lev_ext fun _ => (levπ_testTowerSat ..).trans (winπ_testTower ..).symm

def testTowerSatAdd : TowerSat F G [a] d →+
    Map ((test F r).compAt a) ((test G r).compAt a) where
  toFun f := testTowerSat f r
  map_zero' := Map.ext fun x => lev_ext fun n => by simp [levπ_testTowerSat]
  map_add' f g := Map.ext fun x => lev_ext fun n => by simp [levπ_testTowerSat, testMap_add]

end


open BSD.P2
variable {P : Type*} [Category* P] [Preadditive P]
variable {F G : T ⥤ C ⥤ Obj P}

theorem testTowerSat_ext {f g : TowerSat F G [a] d}
    (h : ∀ r, testTowerSat f (Obj.eval r) = testTowerSat g (Obj.eval r)) : f = g := by
  refine TowerSat.slot_injective ?_
  funext ps p q
  refine testMap_ext fun r => Map.ext fun x => ?_
  obtain ⟨x,rfl⟩ := (isSlot_winπ F (Obj.eval r) p).surjective x
  rw [← winπ_testTowerSat, ← winπ_testTowerSat, h]

/-- A family of window maps, homogeneous and natural in evaluations. -/
structure WinDegree (f : ∀ r, Map ((test F (Obj.eval r)).compAt a)
    ((test G (Obj.eval r)).compAt a)) (d : T) : Prop where
  degree (r) : (f r).Degree d
  natural {r s} (h : r ⟶ s) (x) :
    f s ((testLE F (evalMap h)).compAt a x) = (testLE G (evalMap h)).compAt a (f r x)

theorem winDegree_testTowerSat (f : TowerSat F G [a] d) :
    WinDegree (fun r => testTowerSat f (Obj.eval r)) d :=
  ⟨fun _ => degree_testTowerSat .., fun _ _ => testTowerSat_LE ..⟩

variable (f : ∀ r, Map ((test F (Obj.eval r)).compAt a)
    ((test G (Obj.eval r)).compAt a)) (hf : WinDegree f d)

include hf


theorem exists_testTowerSat :
    ∃ g : TowerSat F G [a] d, ∀ r, testTowerSat g (Obj.eval r) = f r := by
  have lift {ps} (p : Live F [a] ps) (q : Live G [a] ps) :
      ∃ t : Sat (QSlot F ps) (QSlot G ps) d, ∀ r x,
        testMap t (Obj.eval r) (winπ F _ p x) = winπ G _ q (f r x) := by
    let g (r) := (isSlot_winπ F (Obj.eval r) p).desc ((winπ G _ q).comp (f r)) fun b hb x => by
      rw [Map.map_shift, (isSlot_winπ G (Obj.eval r) q).shift hb]
      rfl
    have hg r x : g r (winπ F _ p x) = winπ G _ q (f r x) := IsSlot.desc_apply ..
    have hd : TestDegree g d := by
      constructor
      · exact fun r => IsSlot.degree_desc _ ((isSlot_winπ ..).degree.zero_comp (hf.degree r)) _
      · intro r s h x
        obtain ⟨x,rfl⟩ := (isSlot_winπ F (Obj.eval r) p).surjective x
        rw [← winπ_LE, hg, hg, hf.natural, winπ_LE]
    exact ⟨ofTestMap g hd, fun r x => by rw [testMap_ofTestMap, hg]⟩
  choose t ht using @lift
  have desc {ps qs} (p q) (hp : Restr F ps qs) (hq : Restr G ps qs) :
      (t p q).descend hp hq = t (p.res hp) (q.res hq) := by
    suffices he : (t p q).append (QSlot.res G _ _ hq) =
        (t (p.res hp) (q.res hq)).prepend (QSlot.res F _ _ hp) from
      (Sat.descend_eq_iff ..).mpr fun x y h => congrArg (fun k => k.app x y h) he.symm
    refine testMap_ext fun r => Map.ext fun x => ?_
    obtain ⟨x,rfl⟩ := (isSlot_winπ F (Obj.eval r) p).surjective x
    rw [testMap_append, testMap_prepend, Map.comp_apply, Map.comp_apply,
      ht, res_winπ _ _ _ (p.res hp), ht, res_winπ _ _ _ (q.res hq)]
  refine ⟨⟨t,@desc⟩, fun r => Map.ext fun x => lev_ext fun n => ?_⟩
  exact (levπ_testTowerSat ..).trans (ht ..)

def ofTestTowerSat : TowerSat F G [a] d :=
  (exists_testTowerSat f hf).choose

@[simp] theorem testTowerSat_ofTestTowerSat (r) :
    testTowerSat (ofTestTowerSat f hf) (Obj.eval r) = f r :=
  (exists_testTowerSat f hf).choose_spec r

end BSD.P3.Patch

end OAI.NumberTheory.BirchSwinnertonDyer
