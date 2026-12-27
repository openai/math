module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.TestExact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Space.WindowAction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TowerEndBasic

/-!
# The total-space test of tower operators
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.SharedCat _root_.CategoryTheory CategoryTheory CategoryTheory.Limits Function

namespace BSD.P3.Patch

universe u
variable {C : Type} [Preorder C]
variable {T : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {D : Type*} [Category* D] [Abelian D]
variable {F G : T ⥤ C ⥤ D}
variable {d : T} {a b : Cut T} {ps : List (Cut T)}

open Space

section
abbrev towerLevel (n : ℕ) (f : TowerEnd F [a]) : QSlot F [n • a] ⟶ QSlot F [n • a] :=
  TowerEnd.atLevel n f

variable (F) (r : D ⥤ AddCommGrpCat.{u}) [PreservesFiniteLimits r] [PreservesFiniteColimits r] [r.Additive]

/-- Test an endomorphism on a slot. -/
def testSlotEnd (ps) : End (QSlot F ps) →+* Map ((test F r).slot ps) ((test F r).slot ps) where
  toFun f := (untestSlot F r ps).comp ((testNat f r).comp (testSlot F r ps))
  map_zero' := by ext; erw [testNat_zero r]; simp
  map_add' _ _ := by ext; erw [testNat_add]; simp
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp [testNat_comp]

theorem degree_testSlotEnd (ps f) : (testSlotEnd F r ps f).Degree 0 := by
  simpa [testSlotEnd] using (degree_untestSlot F r ps).comp ((degree_testNat f r).comp (degree_testSlot F r ps))

theorem testSlot_end (ps f x) :
    testSlot F r ps (testSlotEnd F r ps f x) = testNat f r (testSlot F r ps x) :=
  test_untestSlot ..

theorem testSlotEnd_descend {ps qs} (h : Refines qs ps) (h') (f x) :
    testSlotEnd F r qs (QSlot.descend h' f) ((test F r).res h x) =
      (test F r).res h (testSlotEnd F r ps f x) := by
  apply (bijective_testSlot F r qs).1
  rw [testSlot_end, testSlot_res _ _ _ h', testSlot_res _ _ _ h', testSlot_end,
    ← Map.comp_apply, ← testNat_comp, QSlot.res_descend, testNat_comp, Map.comp_apply]

def towerAction (a : Cut T) : WAct (test F r) a (TowerEnd F [a]) :=
  WAct.of (fun n => (testSlotEnd F r [n • a]).comp (TowerEnd.atLevel n))
    (fun _ _ => degree_testSlotEnd ..) (by
      intro m n h f x
      have he := testSlotEnd_descend F r (.nsmul a h) (QSlot.Restr.level F [a] h)
        (TowerEnd.atLevel n f) x
      erw [TowerEnd.descend_slot] at he
      exact he.symm)

@[simp] theorem towerAction_atN (a n f) :
    (towerAction F r a).atN n f = testSlotEnd F r [n • a] (TowerEnd.atLevel n f) := by
  rw [towerAction, WAct.of_atN]; rfl

/-- Tower operators as window operators at a test. -/
def testTower (a) : TowerEnd F [a] →+* (test F r).WOp a := (towerAction F r a).act

theorem degree_testTower (a f) : (testTower F r a f).Degree 0 :=
  (towerAction F r a).degree _


theorem opEv_testTower (a f n) :
    (test F r).opEv a n (testTower F r a f) =
      testSlotEnd F r [n • a] (TowerEnd.atLevel n f) :=
  towerAction_atN ..

omit [PreservesFiniteColimits r] [r.Additive] in
theorem testSlot_complete (hp : QSlot.Live F [a] ps) :
    (test (QSlot F ps) r).Complete a := by
  obtain ⟨n,hn⟩ := hp a (by simp)
  exact complete_of_killed (test_shift_zero _ r _ hn)

theorem eval_testTower (hp : QSlot.Live F [a] ps) (f) :
    (test_isSlot F r ps).eval (testSlot_complete F r hp) (testTower F r a f) =
      testNat (TowerEnd.slot ps hp f) r := by
  obtain ⟨n,hn⟩ := hp.exists_level
  change QSlot.Restr F [n • a] ps at hn
  have he (x) : testNat (QSlot.res F _ _ hn) r (testSlot F r _ ((test F r).π _ x)) =
      testNat (QSlot.π F ps) r x := by
    rw [testSlot_π, ← Map.comp_apply, ← testNat_comp, QSlot.π_res]
  have hi := ((test F r).isSlot_π [n • a]).eval_factor (test_isSlot F r ps)
    ((test F r).complete_slot a n) (testSlot_complete F r hp)
    ((testNat (QSlot.res F _ _ hn) r).comp (testSlot F r _)) he (testTower F r a f)
  ext y
  obtain ⟨x,rfl⟩ := (test_isSlot F r ps).surjective y
  simp only [Map.comp_apply, IsSlot.eval_π, opEv_testTower, testSlot_end] at hi
  rw [← he, ← hi, ← Map.comp_apply, ← testNat_comp]
  erw [← TowerEnd.res_slot f _ _ (QSlot.Live.level F [a] n) hn, testNat_comp, Map.comp_apply]


theorem eval_π_testTower (hp : QSlot.Live F [a] ps) (hc) (f) :
    ((test F r).isSlot_π ps).eval hc (testTower F r a f) =
      testSlotEnd F r ps (TowerEnd.slot ps hp f) := by
  ext x
  apply (bijective_testSlot F r ps).1
  rw [testSlot_end, ← eval_testTower]
  exact IsSlot.eval_factor _ _ _ _ (testSlot F r ps) (testSlot_π F r ps) _ _

theorem testTower_comm {f g} (h : TowerEnd.Comm f g) :
    WComm (testTower F r a f) (testTower F r b g) := by
  intro n m
  dsimp only
  have ha : QSlot.Live F [a] [n • a, m • b] :=
    .single ⟨n,QSlot.killed F (by simp)⟩
  have hb : QSlot.Live F [b] [n • a, m • b] :=
    .single ⟨m,QSlot.killed F (by simp)⟩
  rw [eval_π_testTower _ _ ha, eval_π_testTower _ _ hb]
  exact (h _ ha hb).map _

variable {r} in
theorem testTower_le {s : D ⥤ AddCommGrpCat.{u}} [PreservesFiniteLimits s]
    [PreservesFiniteColimits s] [s.Additive] (h : r ⟶ s) (f x) :
    testTower F s a f ((testLE F h).compAt a x) =
      (testLE F h).compAt a (testTower F r a f x) := by
  apply comp_ext
  intro n
  rw [← opEv_ev, Map.ev_compAt, Map.ev_compAt, ← opEv_ev, opEv_testTower, opEv_testTower]
  apply (bijective_testSlot F s _).1
  rw [testSlot_end, ← testLE_testSlot, ← testLE_testSlot, testSlot_end, testNat_le]


theorem testTower_ofEnd (a) (f : End F) :
    testTower F r a (TowerEnd.ofEnd [a] f) = (testNat f r).compAt a := by
  ext x
  apply comp_ext
  intro n
  rw [← opEv_ev, Map.ev_compAt, opEv_testTower]
  apply (bijective_testSlot F r _).1
  rw [testSlot_end, TowerEnd.atLevel, TowerEnd.slot_ofEnd]
  exact testNat_testSlot ..

end

section
variable {R S : Type*} [Semiring R] [Semiring S]
variable (ρ : R →+* TowerEnd F [a]) (r : D ⥤ AddCommGrpCat.{u})
variable [PreservesFiniteLimits r] [PreservesFiniteColimits r] [r.Additive]

/-- The test of a tower action as a window action. -/
def testWAct : WAct (test F r) a R := (towerAction F r a).comp ρ

theorem testWAct_act (x) : (testWAct ρ r).act x = testTower F r a (ρ x) := rfl

theorem testWAct_atN (n x) :
    (testWAct ρ r).atN n x = testSlotEnd F r [n • a] (towerLevel n (ρ x)) :=
  towerAction_atN ..

theorem testWAct_atSlot (hp : QSlot.Live F [a] ps) (x) :
    (testWAct ρ r).atSlot (test_isSlot F r ps) (testSlot_complete F r hp) x =
      testNat (TowerEnd.slot ps hp (ρ x)) r :=
  eval_testTower ..

theorem testWAct_joint (σ : S →+* TowerEnd F [b])
    (h : ∀ x y, TowerEnd.Comm (ρ x) (σ y)) :
    (testWAct ρ r).Joint (testWAct σ r) :=
  fun x y => testTower_comm F r (h x y)


variable {r} in
theorem testWAct_le {s : D ⥤ AddCommGrpCat.{u}} [PreservesFiniteLimits s]
    [PreservesFiniteColimits s] [s.Additive] (h : r ⟶ s) :
    (testWAct ρ r).Respects (testWAct ρ s) (testLE F h) :=
  fun x y => (testTower_le F h (ρ x) y).symm

theorem testWAct_comp (φ : S →+* R) :
    testWAct (ρ.comp φ) r = (testWAct ρ r).comp φ := rfl

variable (σ : R →+* TowerEnd G [a])

theorem testWAct_respects_iff (f : Sat F G d) :
    (testWAct ρ r).Respects (testWAct σ r) (testMap f r) ↔ ∀ n x,
      testMap ((f.qslot [n • a]).prepend (towerLevel n (ρ x))) r =
      testMap ((f.qslot [n • a]).append (towerLevel n (σ x))) r := by
  simp only [WAct.respects_iff, testMap_prepend, testMap_append, testWAct_atN]
  constructor
  · intro h n x
    ext y
    obtain ⟨y,rfl⟩ := (bijective_testSlot F r _).2 y
    rw [Map.comp_apply, Map.comp_apply, ← testSlot_end, testMap_testSlot, h, testSlot_end,
      testMap_testSlot]
  · intro h n x y
    apply (bijective_testSlot G r _).1
    rw [← testMap_testSlot, testSlot_end, testSlot_end, ← testMap_testSlot]
    exact Map.congr_fun (h n x) _

theorem testWAct_respects (f : Sat F G d) (h : ∀ n x,
    (f.qslot [n • a]).prepend (towerLevel n (ρ x)) =
      (f.qslot [n • a]).append (towerLevel n (σ x))) :
    (testWAct ρ r).Respects (testWAct σ r) (testMap f r) :=
  (testWAct_respects_iff ..).mpr fun _ _ => by rw [h]

end
end BSD.P3.Patch

end OAI.NumberTheory.BirchSwinnertonDyer
