module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Skylight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Unit

/-!
# Excursion

A coherent homogeneous lift in the exact duration assertion of
`slot_duration_of_testTower`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits Function

namespace BSD.P3.Patch
open BSD.P2 SharedCat Space
open scoped SharedCat.Cut

variable {C : Type} [Preorder C]
variable {T : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {P : Type*} [Category* P] [Preadditive P]
variable {F : T ⥤ C ⥤ Obj P} {a b : Cut T}

structure Excursion (f : TowerEnd F [a]) (b : Cut T) where
  out {ps} (hp : QSlot.Live F [a] ps) : Sat (QSlot F ps) (QSlot F ps) (-b.val)
  inv {ps} (hp : QSlot.Live F [a] ps) : (out hp).IsInvertible
  res {ps qs} (hp : QSlot.Live F [a] ps) (r : QSlot.Restr F ps qs) :
    (out hp).append (QSlot.res _ _ _ r) =
      (out (hp.res r)).prepend (QSlot.res _ _ _ r)
  exact {ps} (hp : QSlot.Live F [a] ps) :
    ((out hp).relax (neg_nonpos.mpr b.2)).nat = TowerEnd.slot ps hp f

variable {f : TowerEnd F [a]}

-- Same proof as `slot_duration_of_testTower` in `Skylight`; here we need
-- to remember the lift out of that proof.
lemma LevelDuration.excursion (hf : LevelDuration f b) (hi : QSlot.Reg F a)
    (hle : ∃ n : ℕ, b ≤ n • a) : Nonempty (Excursion f b) := by
  have h (r) := testTower_duration (Obj.eval r) hi hle hf
  obtain ⟨n, hn⟩ := hle
  choose g gb gd ge using h
  have hd : TestWDegree g (-b.val) := by
    refine ⟨gd, ?_⟩
    intro r s k x
    apply injective_shift_mono hn (injective_shift_nsmul (injective_shift_compAt
      (injective_test_shift F (Obj.eval s) a hi)) n)
    rw [← ((testLE F (evalMap k)).compAt a).map_shift,
      ← Map.mul_apply, ← Map.mul_apply, ← ge, ← ge, testTower_le]
  exact ⟨{
    out := hd.sat
    res := hd.sat_res
    inv hp := (isIso_iff_testMap _).mpr fun r => by
      rw [TestWDegree.testMap_sat]
      exact (Map.isUnit_iff _).mp (((Map.isUnit_iff _).mpr (gb r)).map _)
    exact hp := testNat_ext fun r => by
      rw [testNat_nat, testMap_relax, TestWDegree.testMap_sat, ← eval_testTower, ge,
        map_mul, IsSlot.eval_shift, show Cut.ofLE (neg_nonpos.mpr b.2) = b from Subtype.ext (by simp)]
      rfl
  }⟩

namespace Excursion
variable (e : Excursion f b) {ps qs : List (Cut T)}
variable (hp : QSlot.Live F [a] ps) (r : QSlot.Restr F ps qs)

lemma out_res (x y h) :
    (QSlot.res _ _ _ r).app x ≫ (e.out (hp.res r)).app x y h =
      (e.out hp).app x y h ≫ (QSlot.res _ _ _ r).app y :=
  congrArg (fun j => j.app x y h) (e.res hp r).symm

abbrev back : Sat (QSlot F ps) (QSlot F ps) (- -b.val) :=
  (e.inv hp).inverse

lemma back_res (x y h) :
    (QSlot.res _ _ _ r).app x ≫ (e.back (hp.res r)).app x y h =
      (e.back hp).app x y h ≫ (QSlot.res _ _ _ r).app y := by
  have := (e.inv (hp.res r)).app₀ y
  unfold back
  rw [← cancel_mono ((e.out (hp.res r)).app y _ le_rfl),
    Category.assoc, Sat.IsInvertible.inverse_app, Category.assoc,
    e.out_res hp, Sat.IsInvertible.inverse_app_assoc, NatTrans.naturality]

end Excursion

end BSD.P3.Patch

end OAI.NumberTheory.BirchSwinnertonDyer
