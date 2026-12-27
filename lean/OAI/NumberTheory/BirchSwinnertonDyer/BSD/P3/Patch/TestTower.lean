module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.TestObj
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.TestWindow

/-!
# Recovery of tower operators from universal tests
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.P2 BSD.SharedCat _root_.CategoryTheory CategoryTheory CategoryTheory.Limits Function

namespace BSD.P3.Patch

variable {C : Type} [Preorder C]
variable {T : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {P : Type*} [Category* P] [Preadditive P]
variable {F G : T ⥤ C ⥤ Obj P}
variable {d : T} {a b : Cut T} {ps qs : List (Cut T)}
open Space

theorem testTower_ext {f g : TowerEnd F [a]}
    (h : ∀ r, testTower F (Obj.eval r) a f = testTower F (Obj.eval r) a g) : f = g :=
  TowerEnd.slot_ext fun _ _ => testNat_ext fun r => by
    rw [← eval_testTower, ← eval_testTower, h]

theorem comm_iff_testTower (f : TowerEnd F [a]) (g : TowerEnd F [b]) :
    TowerEnd.Comm f g ↔ ∀ r, WComm (testTower F (Obj.eval r) a f) (testTower F (Obj.eval r) b g) := by
  refine ⟨fun h _ => testTower_comm _ _ h, fun h ps ha hb => testNat_ext fun r => ?_⟩
  obtain ⟨n,hn⟩ := ha a (by simp)
  obtain ⟨m,hm⟩ := hb b (by simp)
  change testNat (_ ≫ _) _ = testNat (_ ≫ _) _
  rw [testNat_comp, testNat_comp, ← eval_testTower, ← eval_testTower]
  exact ((h r).eval _ (test_shift_zero _ _ _ hn) (test_shift_zero _ _ _ hm)).eq


/-- A homogeneous natural test window operator. -/
structure TestWDegree (f : ∀ r, (test F (Obj.eval r)).WOp a) (d : T) : Prop where
  degree (r) : (f r).Degree d
  natural {r s} (h : r ⟶ s) (x) :
    f s ((testLE F (evalMap h)).compAt a x) = (testLE F (evalMap h)).compAt a (f r x)

theorem testWDegree_tower (f : TowerEnd F [a]) :
    TestWDegree (fun r => testTower F (Obj.eval r) a f) 0 :=
  ⟨fun _ => degree_testTower .., fun _ _ => testTower_le ..⟩

namespace TestWDegree
variable {f : ∀ r, (test F (Obj.eval r)).WOp a} (hf : TestWDegree f d)
include hf

theorem eval (hp : QSlot.Live F [a] ps) :
    TestDegree (fun r => (test_isSlot F (Obj.eval r) ps).eval (testSlot_complete _ _ hp) (f r)) d where
  degree r := IsSlot.degree_eval _ _ (hf.degree r)
  natural h x := (IsSlot.eval_nat _ _ _ _ (testLE F (evalMap h)) _
    (fun _ => (testNat_le ..).symm) _ _ (fun y => (hf.natural h y).symm) x).symm

def sat (hp : QSlot.Live F [a] ps) : Sat (QSlot F ps) (QSlot F ps) d :=
  ofTestMap _ (hf.eval hp)

@[simp] theorem testMap_sat (hp : QSlot.Live F [a] ps) (r) :
    testMap (hf.sat hp) (Obj.eval r) =
      (test_isSlot F (Obj.eval r) ps).eval (testSlot_complete _ _ hp) (f r) :=
  testMap_ofTestMap ..


theorem sat_res (hp : QSlot.Live F [a] ps) (h : QSlot.Restr F ps qs) :
    (hf.sat hp).append (QSlot.res F ps qs h) =
      (hf.sat (hp.res h)).prepend (QSlot.res F ps qs h) := by
  refine testMap_ext fun r => ?_
  rw [testMap_append, testMap_prepend, testMap_sat, testMap_sat]
  ext x
  rw [Map.comp_apply, Map.comp_apply]
  exact IsSlot.eval_factor _ _ _ _ _ (fun y => by rw [← Map.comp_apply, ← testNat_comp, QSlot.π_res]) _ x

end TestWDegree

/-- Extract a tower endomorphism. -/
def ofTestTower (f : ∀ r, (test F (Obj.eval r)).WOp a) (hf : TestWDegree f 0) :
    TowerEnd F [a] :=
  TowerEnd.mk (fun _ hp => (hf.sat hp).nat) fun _ _ hp _ h => congrArg Sat.nat (hf.sat_res hp h)

theorem slot_ofTestTower (f : ∀ r, (test F (Obj.eval r)).WOp a) (hf : TestWDegree f 0)
    (hp : QSlot.Live F [a] ps) :
    TowerEnd.slot ps hp (ofTestTower f hf) = (hf.sat hp).nat := rfl

@[simp] theorem testTower_ofTestTower (f : ∀ r, (test F (Obj.eval r)).WOp a)
    (hf : TestWDegree f 0) (r) : testTower F (Obj.eval r) a (ofTestTower f hf) = f r := by
  refine opEv_ext fun n => ?_
  let hp : QSlot.Live F [a] [n • a] := .level F [a] n
  rw [opEv_testTower, ← IsSlot.eval_π]
  ext x
  apply (bijective_testSlot _ _ _).1
  rw [testSlot_end, TowerEnd.atLevel]

  change testNat ((hf.sat hp).nat) _ _ = _
  rw [testNat_nat, TestWDegree.testMap_sat]
  symm
  exact IsSlot.eval_factor _ _ _ _ _ (testSlot_π _ _ _) _ _

section
variable {R S : Type*} [Semiring R] [Semiring S]
variable {ρ σ : R →+* TowerEnd F [a]}

theorem testWAct_ext (h : ∀ r, testWAct ρ (Obj.eval r) = testWAct σ (Obj.eval r)) :
    ρ = σ :=
  RingHom.ext fun x => testTower_ext fun r => congrArg (fun w => w.act x) (h r)

variable (w : ∀ r, WAct (test F (Obj.eval r)) a R)
variable (hw : ∀ {r s} (h : r ⟶ s), (w r).Respects (w s) (testLE F (evalMap h)))

include hw in
theorem testWDegree_wAct (x) : TestWDegree (fun r => (w r).act x) 0 :=
  ⟨fun r => (w r).degree x, fun h y => (hw h x y).symm⟩

/-- Extract a tower action. -/
def ofTestWAct : R →+* TowerEnd F [a] where
  toFun x := ofTestTower _ (testWDegree_wAct w hw x)
  map_add' _ _ := testTower_ext (by simp)
  map_zero' := testTower_ext (by simp)
  map_one' := testTower_ext (by simp)
  map_mul' _ _ := testTower_ext (by simp)

@[simp] theorem testTower_ofTestWAct (r x) :
    testTower F (Obj.eval r) a (ofTestWAct w hw x) = (w r).act x :=
  testTower_ofTestTower ..

@[simp] theorem testWAct_ofTestWAct (r) :
    testWAct (ofTestWAct w hw) (Obj.eval r) = w r :=
  WAct.ext fun x => testTower_ofTestWAct w hw r x


variable (ρ)

theorem joint_iff_testWAct (τ : S →+* TowerEnd F [b]) :
    (∀ x y, TowerEnd.Comm (ρ x) (τ y)) ↔
      ∀ r, (testWAct ρ (Obj.eval r)).Joint (testWAct τ (Obj.eval r)) :=
  ⟨fun h _ => testWAct_joint _ _ _ h, fun h x y =>
    (comm_iff_testTower ..).mpr fun r => h r x y⟩

theorem respects_iff_testWAct (τ : R →+* TowerEnd G [a]) (f : Sat F G d) :
    (∀ ps hp hq x,
      (f.qslot ps).prepend (TowerEnd.slot ps hp (ρ x)) =
        (f.qslot ps).append (TowerEnd.slot ps hq (τ x))) ↔
      ∀ r, (testWAct ρ (Obj.eval r)).Respects (testWAct τ (Obj.eval r)) (testMap f (Obj.eval r)) := by
  constructor
  · intro h r
    apply testWAct_respects
    intro n x
    exact h [n • a] (.level F [a] n) (.level G [a] n) x
  · intro h ps hp hq x
    refine testMap_ext fun r => ?_
    rw [testMap_prepend, testMap_append, ← eval_testTower, ← eval_testTower]
    ext y
    rw [Map.comp_apply, Map.comp_apply]
    exact IsSlot.eval_nat _ _ _ _ _ _ (testMap_qslot _ _ _) _ _ (h r x) y

end
end BSD.P3.Patch

end OAI.NumberTheory.BirchSwinnertonDyer
