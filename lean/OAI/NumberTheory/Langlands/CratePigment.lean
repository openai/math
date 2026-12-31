module

public import OAI.NumberTheory.Langlands.Courier

/-!
# Recore multiplicative comparison
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands
open scoped Ac

namespace LatticeModifications.Graded.Hom

variable {N M : Ac.{0}} [Tensor N] [Tensor M] {G : Type} [AddCommGroup G]
variable {R S T : Graded N G}

def moveAlong (F : TFun N M) (u : R.Hom S) :
    (R.moveAlong F).Hom (S.moveAlong F) where
  app g := F.map (u.app g)
  unit := by
    change (_ ≫ₐ F.map R.unit.hom) ≫ₐ _ = _ ≫ₐ _
    erw [Mor.seq_assoc, ← AF.map_seq, u.unit]
    rfl
  mul e := by
    change (_ ≫ₐ _) ≫ₐ _ = _ ≫ₐ _ ≫ₐ _
    erw [Mor.seq_assoc, ← AF.map_seq, u.mul, AF.map_seq,
      ← Mor.seq_assoc, ← F.mul_nat, Mor.seq_assoc]
    rfl

open ArithmeticShtukas.Yard

def descend (u : R.Hom S) (v : R.Hom T)
    (i : ∀ g, Mor (S.v g) (T.v g)) (s : ∀ g, Mor (S.v g) (R.v g))
    (split : ∀ g, s g ≫ₐ u.app g = aid _)
    (square : ∀ g, u.app g ≫ₐ i g = v.app g) : S.Hom T where
  app := i
  unit := by rw [← u.unit, Mor.seq_assoc, square, v.unit]
  mul {g h k} e := by
    have d : s g ⊗ₐ s h ≫ₐ u.app g ⊗ₐ u.app h = aid _ := by
      rw [tMap_seq_tMap, split, split, tMap_aid]
    apply viaSection d
    rw [← Mor.seq_assoc, ← u.mul, Mor.seq_assoc, square, v.mul,
      ← Mor.seq_assoc, tMap_seq_tMap, square, square]

def ascend (u : S.Hom T) (v : R.Hom T)
    (i : ∀ g, Mor (R.v g) (S.v g)) (p : ∀ g, Mor (T.v g) (S.v g))
    (split : ∀ g, u.app g ≫ₐ p g = aid _)
    (square : ∀ g, i g ≫ₐ u.app g = v.app g) : R.Hom S where
  app := i
  unit := viaRetraction (split _) (by rw [Mor.seq_assoc, square, v.unit, u.unit])
  mul e := viaRetraction (split _) (by
    rw [Mor.seq_assoc, square, v.mul, Mor.seq_assoc, u.mul,
      ← Mor.seq_assoc, tMap_seq_tMap, square, square])

end LatticeModifications.Graded.Hom

namespace ArithmeticShtukas.Yard

open LatticeModifications
variable [Wires.ExtensionKit.{0,0}]

namespace Passage
variable (q : Passage) (R : Graded q.N PIT.Grade) {g h k : PIT.Grade}

abbrev δ := R.moveAlong q.F

lemma F_unit_hom : q.F.map R.unit.hom = (q.δ R).unit.hom := by
  symm
  change q.F.unit.hom ≫ₐ _ = _
  erw [F_unit, Mor.aid_seq]
  rfl

lemma F_mul_hom (e : g + h = k) : q.F.map (R.mul e) = (q.δ R).mul e := by
  symm
  change (q.F.mul _ _).hom ≫ₐ _ = _
  erw [F_mul, Mor.aid_seq]

end Passage

def Station.baseMap (q : Station) : (q.δ q.base).Hom q.base' where
  app g := aid _
  unit := (Mor.seq_aid _).trans ((q.F_unit_hom q.base).symm.trans q.F_base_unit)
  mul e := (Mor.seq_aid _).trans <|
    ((q.F_mul_hom q.base e).symm.trans (q.F_base_mul e)).trans (by erw [tMap_aid, Mor.aid_seq])

namespace Courier

variable (q : Courier)

def pigmentMap : (q.δ q.left.A).Hom q.right.A :=
  (q.left.π.moveAlong q.F).descend (q.baseMap.trans q.right.π)
    (fun g => (q.pigment g).hom) (fun g => q.F.map (q.left.σ g))
    (fun g => mapSection q.F.toAF (q.left.σπ g))
    (fun g => (q.F_π g).trans (Mor.aid_seq _).symm)

def gearMap : (q.δ q.R).Hom q.R' :=
  q.right.i.ascend ((q.left.i.moveAlong q.F).trans q.pigmentMap)
    (fun g => (q.gear g).hom) q.right.ρ q.right.iρ (fun g => (q.F_i g).symm)

lemma gear_unit :
    q.F.map q.R.unit.hom ≫ₐ (q.gear 0).hom = q.R'.unit.hom :=
  (congrArg (fun f => f ≫ₐ _) (q.F_unit_hom q.R)).trans q.gearMap.unit

lemma gear_mul {g h k : PIT.Grade} (e : g + h = k) :
    q.F.map (q.R.mul e) ≫ₐ (q.gear k).hom =
      (q.gear g).hom ⊗ₐ (q.gear h).hom ≫ₐ q.R'.mul e :=
  (congrArg (fun f => f ≫ₐ _) (q.F_mul_hom q.R e)).trans (q.gearMap.mul e)

end Courier
end ArithmeticShtukas.Yard
end OAI.NumberTheory.Langlands
