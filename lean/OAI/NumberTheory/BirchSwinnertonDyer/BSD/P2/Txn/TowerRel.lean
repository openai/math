module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TowerEndDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TowerEnd.Tower
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Txn.Rel

/-! # Transactions and tower operations
Tower operations act on *all* live slots. Transactions between matrix
sheaves also compare the slots (when regular). We say they relate two
tower operations when on any two regular live slots, a comparison descended
from that transaction intertwines the operations. This predicate will be
checked using just the canonical comparisons at the levels.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Txn
open SharedCat TowerEnd QSlot

variable {I J : Type*} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
variable {X : Sh I T C} {Y : Sh J U D} {τ : TMap T U} {F : C ⥤ D}

variable {ps : List (Cut T)} {qs : List (Cut U)}

/-- A transaction relates two tower operations. -/
def TowerRel (S : Txn F τ X Y) (a : TowerEnd X ps) (b : TowerEnd Y qs) : Prop :=
  ∀ ⦃us : List (Cut T)⦄ ⦃vs : List (Cut U)⦄,
    Regular X us → Regular Y vs →
    ∀ (hu : Live X ps us) (hv : Live Y qs vs)
      {R : Txn F τ (QSlot X us) (QSlot Y vs)},
      S.NatRel R (π X us) (π Y vs) →
      R.NatRel R (slot us hu a) (slot vs hv b)

namespace TowerRel

variable {S : Txn F τ X Y} {a c : TowerEnd X ps} {b d : TowerEnd Y qs}

lemma restrict {us vs} (h : S.TowerRel a b)
    (hu : ∀ rs, Live X us rs → Live X ps rs) (hv : ∀ rs, Live Y vs rs → Live Y qs rs) :
    S.TowerRel (restrict hu a) (restrict hv b) :=
  fun _ _ rx ry lx ly => h rx ry (hu _ lx) (hv _ ly)

lemma widen {us vs} (h : S.TowerRel a b) (hu : ps ⊆ us) (hv : qs ⊆ vs) :
    S.TowerRel (widen hu a) (widen hv b) :=
  h.restrict _ _

private lemma iff :
    S.TowerRel a b ↔
    ∀ ⦃us : List (Cut T)⦄ ⦃vs : List (Cut U)⦄,
      Regular X us → Regular Y vs →
      ∀ (hu : Live X ps us) (hv : Live Y qs vs)
        {R : Txn F τ (QSlot X us) (QSlot Y vs)},
        S.NatRel R (π X us) (π Y vs) →
        ∀ t, F.map (End.coeHom (gamma us hu t a)) ≫ (R.app t).hom =
          (R.app t).hom ≫ End.coeHom (gamma vs hv (τ t) b) := Iff.rfl

attribute [-simp] End.one_def End.mul_def

lemma one (S : Txn F τ X Y) (ps : List (Cut T)) (qs : List (Cut U)) :
    S.TowerRel (1 : TowerEnd X ps) (1 : TowerEnd Y qs) := by
  simp [iff]

lemma mul (h : S.TowerRel a b) (h' : S.TowerRel c d) :
    S.TowerRel (a*c) (b*d) := by
  rw [iff] at *
  intro us vs rx ry lx ly R e t
  simp only [map_mul, End.coeHom_mul]
  rw [F.map_comp_assoc, h rx ry lx ly e, ←Category.assoc, h' rx ry lx ly e, Category.assoc]

variable [F.Additive]

lemma zero (S : Txn F τ X Y) (ps : List (Cut T)) (qs : List (Cut U)) :
    S.TowerRel (0 : TowerEnd X ps) (0 : TowerEnd Y qs) := by
  simp [iff]

lemma add (h : S.TowerRel a b) (h' : S.TowerRel c d) :
    S.TowerRel (a+c) (b+d) := by
  rw [iff] at *
  intro us vs rx ry lx ly R e t
  simp [h rx ry lx ly e, h' rx ry lx ly e]

lemma neg (h : S.TowerRel a b) :
    S.TowerRel (-a) (-b) := by
  rw [iff] at *
  intro us vs rx ry lx ly R e t
  simp [h rx ry lx ly e]

lemma sub (h : S.TowerRel a b) (h' : S.TowerRel c d) :
    S.TowerRel (a-c) (b-d) := by simpa only [sub_eq_add_neg] using h.add h'.neg

end TowerRel

def towerRing (S : Txn F τ X Y) [F.Additive] (ps : List (Cut T)) (qs : List (Cut U)) :
    Subring (TowerEnd X ps × TowerEnd Y qs) where
  carrier := {x | S.TowerRel x.1 x.2}
  zero_mem' := .zero ..
  one_mem' := .one ..
  add_mem' := TowerRel.add
  neg_mem' := TowerRel.neg
  mul_mem' := TowerRel.mul

end BSD.P2.Txn

end OAI.NumberTheory.BirchSwinnertonDyer
