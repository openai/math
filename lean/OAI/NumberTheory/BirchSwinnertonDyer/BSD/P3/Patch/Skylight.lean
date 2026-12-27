module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.TestTower
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Space.Model

/-! # Window structures on sheaves and tests -/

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
variable {d : T} {a b : Cut T}

section

variable {D : Type*} [Category* D]
variable {F G : T ⥤ C ⥤ D}

lemma bijective_testMap (f : Sat F G d) (r : D ⥤ AddCommGrpCat)
    (h : IsIso f.asNat) : Bijective (testMap f r) := by
  constructor
  · apply (injective_testMap_iff _ _).mpr
    rintro t _ rfl i
    change Mono (r.map ((f.asNat.app t).app i))
    infer_instance
  · apply (surjective_testMap_iff _ _).mpr
    rintro t _ rfl i
    change Epi (r.map ((f.asNat.app t).app i))
    infer_instance

/-- Shift times a homogeneous unit. -/
def NatDuration (f : F ⟶ F) (b : Cut T) : Prop :=
  ∃ g : Sat F F (-b.val), IsIso g.asNat ∧ (g.relax (neg_nonpos.mpr b.2)).nat = f

theorem NatDuration.testNat {f : F ⟶ F} (h : NatDuration f b) (r : D ⥤ AddCommGrpCat) :
    (Patch.testNat f r).HasDuration b := by
  obtain ⟨g, hg, rfl⟩ := h
  refine ⟨_, bijective_testMap g r hg, degree_testMap _ _, ?_⟩
  rw [testNat_nat, testMap_relax,
    show Cut.ofLE (neg_nonpos.mpr b.2) = b from Subtype.ext (by simp)]
  rfl

variable [Abelian D]

/-- Exact duration at each finite level. -/
def LevelDuration (f : TowerEnd F [a]) (b : Cut T) : Prop :=
  ∀ n, NatDuration (towerLevel n f) b

/-- A window structure on a sheaf, at every axis of a net. -/
@[ext] structure Skylight (N : Net I T) (F : T ⥤ C ⥤ D) where
  op (i : I) : N.P.A →+* TowerEnd F [N.c i]
  dur (i) : LevelDuration (op i N.P.z) (N.c i)
  joint (i j x y) : TowerEnd.Comm (op i x) (op j y)
  box (i : I) (L : List I) : (i :: L).Nodup →
    ∀ k, QSlot.Reg (QSlot F (N.box L k)) (N.c i)

variable {N : Net I T}

theorem Skylight.reg (s : Skylight N F) (i) : QSlot.Reg F (N.c i) :=
  s.box i [] (by simp) 0

/-- Compatibility with operators, tested at the ordinary level slots. -/
def Skylight.Respects (s : Skylight N F) (t : Skylight N G) (f : Sat F G d) : Prop :=
  ∀ i n x, (f.qslot [n • N.c i]).prepend (towerLevel n (s.op i x)) =
    (f.qslot [n • N.c i]).append (towerLevel n (t.op i x))

variable (r : D ⥤ AddCommGrpCat.{u}) [PreservesFiniteLimits r] [PreservesFiniteColimits r] [r.Additive]

theorem testSlotEnd_duration {ps} {f : End (QSlot F ps)} (h : NatDuration f b) :
    (testSlotEnd F r ps f).HasDuration b := by
  have hs := Map.Stable.of_bijective (degree_untestSlot F r ps) (bijective_untestSlot ..)
  rw [show testSlotEnd F r ps f = hs.op (testNat f r) by
    ext x
    apply (bijective_testSlot _ _ _).1
    obtain ⟨x, rfl⟩ := hs.surjective x
    rw [testSlot_end, Map.Stable.op_apply, test_untestSlot, test_untestSlot]]
  exact (h.testNat r).op hs

theorem testTower_duration {f : TowerEnd F [a]} (hi : QSlot.Reg F a)
    (hle : ∃ n : ℕ, b ≤ n • a) (h : LevelDuration f b) :
    (testTower F r a f).HasDuration b := by
  obtain ⟨n, hn⟩ := hle
  have hh : ((towerAction F r a).atN (n+1) f).HasDuration b := by
    rw [towerAction_atN]
    exact testSlotEnd_duration r (h _)
  exact WAct.duration_test (w := towerAction F r a) (injective_test_shift _ _ _ hi)
    (show a + b ≤ (n+1) • a by rw [succ_nsmul']; gcongr) (fun y => (hh.kernel y).mp) hh.image

theorem testWAct_duration {R : Type*} [Semiring R] (ρ : R →+* TowerEnd F [a]) {x}
    (hi : QSlot.Reg F a) (hle : ∃ n : ℕ, b ≤ n • a) (h : LevelDuration (ρ x) b) :
    (testWAct ρ r).Duration x b :=
  testTower_duration r hi hle h

end

namespace Skylight

variable {D : Type*} [Category* D] [Abelian D] {F G : T ⥤ C ⥤ D} {N : Net I T}
variable (s : Skylight N F) (r : D ⥤ AddCommGrpCat.{u})
variable [PreservesFiniteLimits r] [PreservesFiniteColimits r] [r.Additive]

/-- At every exact test this gives a window structure on the total space. -/
def test : Win N (Patch.test F r) where
  w i := testWAct (s.op i) r
  dur i := testWAct_duration r _ (s.reg i) ⟨1, by simp⟩ (s.dur i)
  joint i j := testWAct_joint _ r _ (s.joint i j)
  box i L h k :=
    (testSlot F r _).injective_shift (bijective_testSlot ..).1
      (injective_test_shift _ _ _ (s.box i L h k))

theorem test_w (i) : (s.test r).w i = testWAct (s.op i) r := rfl

variable {r} in
theorem respects_testLE {r' : D ⥤ AddCommGrpCat.{u}} [PreservesFiniteLimits r']
    [PreservesFiniteColimits r'] [r'.Additive] (h : r ⟶ r') :
    (s.test r).Respects (s.test r') (testLE F h) :=
  fun i => testWAct_le (s.op i) h

variable {s} in
theorem Respects.test {t : Skylight N G} {f : Sat F G d} (h : s.Respects t f) :
    (s.test r).Respects (t.test r) (testMap f r) :=
  fun i => testWAct_respects _ r _ _ (h i)

end Skylight

open BSD.P2

variable {P : Type*} [Category* P] [Preadditive P] {N : Net I T}
variable {F G : T ⥤ C ⥤ Obj P}

theorem isIso_iff_testMap (f : Sat F G d) :
    IsIso f.asNat ↔ ∀ r, Bijective (testMap f (Obj.eval r)) := by
  refine ⟨fun h _ => bijective_testMap _ _ h, fun h => ?_⟩
  have : Mono f.asNat := (NatTrans.mono_iff_mono_app _).mpr fun t =>
    (NatTrans.mono_iff_mono_app _).mpr fun i => (mono_iff_eval _).mpr fun r =>
      (injective_testMap_iff ..).mp (h r).1 t _ rfl i
  have : Epi f.asNat := (NatTrans.epi_iff_epi_app _).mpr fun t =>
    (NatTrans.epi_iff_epi_app _).mpr fun i => (epi_iff_eval _).mpr fun r =>
      (surjective_testMap_iff ..).mp (h r).2 t _ rfl i
  exact isIso_of_mono_of_epi _

theorem slot_duration_of_testTower {f : TowerEnd F [a]} (hi : QSlot.Reg F a)
    (hle : ∃ n : ℕ, b ≤ n • a)
    (h : ∀ r, (testTower F (Obj.eval r) a f).HasDuration b)
    {ps} (hp : QSlot.Live F [a] ps) :
    NatDuration (TowerEnd.slot ps hp f) b := by
  obtain ⟨n, hn⟩ := hle
  choose g gb gd ge using h
  have hd : TestWDegree g (-b.val) := by
    refine ⟨gd, ?_⟩
    intro r s k x
    apply injective_shift_mono hn (injective_shift_nsmul (injective_shift_compAt
      (injective_test_shift F (Obj.eval s) a hi)) n)
    rw [← ((testLE F (evalMap k)).compAt a).map_shift,
      ← Map.mul_apply, ← Map.mul_apply, ← ge, ← ge, testTower_le]
  refine ⟨hd.sat hp, (isIso_iff_testMap _).mpr (fun r => ?_), testNat_ext (fun r => ?_)⟩
  · rw [TestWDegree.testMap_sat]
    exact (Map.isUnit_iff _).mp (((Map.isUnit_iff _).mpr (gb r)).map _)
  · rw [testNat_nat, testMap_relax, TestWDegree.testMap_sat, ← eval_testTower, ge,
      map_mul, IsSlot.eval_shift, show Cut.ofLE (neg_nonpos.mpr b.2) = b from Subtype.ext (by simp)]
    rfl

theorem levelDuration_iff_testTower (f : TowerEnd F [a]) (hi : QSlot.Reg F a)
    (hle : ∃ n : ℕ, b ≤ n • a) :
    LevelDuration f b ↔ ∀ r, (testTower F (Obj.eval r) a f).HasDuration b :=
  ⟨fun h _ => testTower_duration _ hi hle h,
   fun h n => slot_duration_of_testTower hi hle h (.level F [a] n)⟩

namespace Skylight

variable (s : Skylight N F)

/-- Universal evaluation tests. -/
abbrev eval (r : TestAb P) := s.test (Obj.eval r)

theorem duration_iff_eval (i) (x) (hle : ∃ n : ℕ, b ≤ n • N.c i) :
    LevelDuration (s.op i x) b ↔ ∀ r, ((s.eval r).w i).Duration x b :=
  levelDuration_iff_testTower _ (s.reg i) hle

variable {s}

theorem eval_ext {t : Skylight N F} (h : ∀ r, s.eval r = t.eval r) : s = t :=
  Skylight.ext (funext fun i => testWAct_ext fun r => congrArg (fun u => u.w i) (h r))

theorem respects_iff_eval (s : Skylight N F) (t : Skylight N G) (f : Sat F G d) :
    s.Respects t f ↔
      ∀ r, (s.eval r).Respects (t.eval r) (testMap f (Obj.eval r)) :=
  ⟨fun h _ => h.test _, fun h i n x =>
    (respects_iff_testWAct ..).mpr (fun r => h r i)
      _ (.level F [N.c i] n) (.level G [N.c i] n) x⟩

theorem Respects.slot {t : Skylight N G} {f : Sat F G d} (h : s.Respects t f)
    (i) {ps} (hp : QSlot.Live F [N.c i] ps) (hq : QSlot.Live G [N.c i] ps) (x) :
    (f.qslot ps).prepend (TowerEnd.slot ps hp (s.op i x)) =
      (f.qslot ps).append (TowerEnd.slot ps hq (t.op i x)) :=
  (respects_iff_testWAct ..).mpr (fun _ => h.test _ i) ps hp hq x

variable (u : ∀ r, Win N (Patch.test F (Obj.eval r)))
variable (hu : ∀ {r t} (h : r ⟶ t), (u r).Respects (u t) (testLE F (evalMap h)))

/-- Recover from windows at the universal tests. -/
def ofEval : Skylight N F where
  op i := ofTestWAct (fun r => (u r).w i) (fun h => hu h i)
  dur i := by
    have hi : QSlot.Reg F (N.c i) := (reg_iff_test ..).mpr fun r => (u r).box.one i
    apply (levelDuration_iff_testTower _ hi ⟨1, by simp⟩).mpr
    intro r
    rw [testTower_ofTestWAct]
    exact (u r).dur i
  joint i j := (joint_iff_testWAct ..).mpr fun r => by
    rw [testWAct_ofTestWAct, testWAct_ofTestWAct]
    exact (u r).joint i j
  box i L h k := (reg_iff_test ..).mpr fun r =>
    (untestSlot _ _ _).injective_shift (bijective_untestSlot ..).1 ((u r).box i L h k)

@[simp] theorem eval_ofEval (r) : (ofEval u hu).eval r = u r :=
  Win.ext (funext fun i => testWAct_ofTestWAct _ (fun h => hu h i) r)

end Skylight
end BSD.P3.Patch

end OAI.NumberTheory.BirchSwinnertonDyer
