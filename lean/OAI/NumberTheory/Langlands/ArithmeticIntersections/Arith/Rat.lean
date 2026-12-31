module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Domain
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RatAbel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleTI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap

/-! # Maps on rational categories -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac
variable {R S : Arith}

namespace AddMap

variable (m : AddMap R S)

/-- Image of a rational bundle. Definitionally the same bundle
and acts on generic arrows by `m.g`. -/
@[instance_reducible] def ratAF : AF R.RatCat S.RatCat where
  obj A := (m.bundle A).inRat
  map f := (m.rat (Bundle.rat_arrow f)).arrow
  map_aid A := rat_faithful (m.g.map_aid (R.ratClass.gen A))
  map_seq f g := rat_faithful (m.g.map_seq (R.ratClass.gen.map f) (R.ratClass.gen.map g))
  map_add f g := rat_faithful (m.g.map_add (R.ratClass.gen.map f) (R.ratClass.gen.map g))

theorem exact_ratAF : m.ratAF.Exact :=
  fun _ _ _ _ _ h => (rat_short ..).mpr (m.exactG (rat_exact h))

theorem rat_fiber (X : R.C) :
    (S.ratBundle (m.c X)).Rat (m.bundle (R.ratBundle X)) (m.fiber.app X).hom := by
  have h := (m.bundle (R.ratBundle X)).rat_mapIn (m.c.map (R.tors X).proj)
  erw [m.bundle_mapIn, mapIn_ratBundle, AF.map_aid, Mor.seq_aid] at h
  exact h

def ratFiber : AI (m.c.seq S.toRat) (R.toRat.seq m.ratAF) where
  app X := (m.rat_fiber X).iso
  natural f := rat_faithful (m.fiber.natural f)

end AddMap

namespace TMap

variable (m : TMap R S)

theorem rat_mul (A B : R.Bundle) :
    ((m.bundle A).tensor (m.bundle B)).Rat (m.bundle (A.tensor B))
      (m.tg.mul A.gen B.gen).hom := by
  rw [← m.mul_hom]; exact Bundle.rat_map ..

theorem rat_unit : S.unit.Rat (m.bundle R.unit) m.tg.unit.hom := by
  rw [← m.unit_hom]; exact Bundle.rat_map ..

@[instance_reducible] def ratT : TFun R.RatCat S.RatCat where
  toAF := m.ratAF
  mul A B := (m.rat_mul A B).iso
  unit := m.rat_unit.iso
  mul_nat f g := rat_faithful (m.tg.mul_nat (R.ratClass.gen.map f) (R.ratClass.gen.map g))
  assoc A B C := rat_faithful (m.tg.assoc
    (R.ratClass.gen A) (R.ratClass.gen B) (R.ratClass.gen C))
  braid A B := rat_faithful (m.tg.braid (R.ratClass.gen A) (R.ratClass.gen B))
  lunit A := rat_faithful (m.tg.lunit (R.ratClass.gen A))
  runit A := rat_faithful (m.tg.runit (R.ratClass.gen A))

def ratFiberTI : TI (m.cT.seq S.toRatT) (R.toRatT.seq m.ratT) where
  toAI := m.ratFiber
  mul X Y := rat_faithful (m.fiberTI.mul X Y)
  unit := rat_faithful m.fiberTI.unit

def bundleRatTI : TI (m.bundleT.seq S.ratClass.inclT) (R.ratClass.inclT.seq m.ratT) where
  app _ := .refl _
  natural f := rat_faithful (m.bundleGenTI.natural f)
  mul X Y := rat_faithful (m.bundleGenTI.mul X Y)
  unit := rat_faithful m.bundleGenTI.unit

end TMap

namespace Map

theorem rat_scales (m : Map R S) : m.ratAF.Scales 1 :=
  ⟨m.exact_ratAF, fun X => by rw [one_mul]; exact m.rank_eq (R.ratClass.gen X), zero_le_one⟩

theorem CutExact.full_rat {m : Map R S} (h : m.CutExact) (hg : m.g.Full) : m.ratAF.Full := by
  intro A B f
  have q := Bundle.rat_arrow f
  obtain ⟨g,r⟩ := hg (S.ratClass.gen.map f)
  rw [← r] at q
  exact ⟨((h.rat_iff A B g).mp q).arrow, rat_faithful r⟩

end Map
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
