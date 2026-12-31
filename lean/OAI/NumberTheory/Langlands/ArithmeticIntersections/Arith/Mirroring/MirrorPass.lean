module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Mirroring.MirrorLimit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.MirrorFrame
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalDegree

/-!
# Conjugation of bridges
-/

@[expose] public section

noncomputable section

open scoped OAI.NumberTheory.Langlands.Ac

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Mirroring

variable {I : Type} {U : UFrame I} {R R' : I → Arith} {S S' : Arith}
variable (p : Passage U R S) (r : ∀ i, Reversal (R' i) (R i))
variable {T' L' : Arith} {t : Reversal p.T T'} {l : Reversal p.L L'}
  {a : Map T' L'} {m : Map T' S'} {s : Reversal S S'}
  (c : Conjugation t l p.s.toTMap a.toTMap)
  (d : Conjugation t s p.outMap.toTMap m.toTMap)

open MirrorFrame

/-- A conjugated passage, with chosen reversals and conjugations. -/
@[implicit_reducible]
def revPass : Passage U R' S' :=
  (revLimit p.core r c).passAlong m (d.strong_iff.mp p.strong) (rev_reg s p.reg)

/-- Bundle version of the conjugation. -/
def outTI : TI (p.outMap.bundleT.op.seq s.mirrorB) (t.mirrorB.seq m.bundleT) where
  app X := isoObj (d.bundle X.unop)
  natural {X Y} f := d.bundle_natural Y.unop X.unop f.unop
  unit := by
    have h := d.bundle_unit
    rw [← Mor.seq_assoc] at h
    exact h
  mul X Y := by
    have h := d.bundle_mul X.unop Y.unop
    rw [← Mor.seq_assoc] at h
    exact h

def square : Square p (revPass p r c d) r s :=
  let F := send p (revPass p r c d) r
  ((outTI p d).symm.pre (F.seq p.core.b.op)).copyEnds (TFun.seq_assoc ..).symm
    ((TFun.seq_assoc ..).symm.trans
      (congrArg (TFun.seq · s.mirrorB) (TFun.seq_assoc F p.core.b.op p.outMap.bundleT.op)))

variable {A : ∀ i, (R i).Bundle} {B : S.Bundle}
  (b : Bridge p A B)
  (A' : ∀ i, (R' i).Bundle)
  (e : ∀ i, IsoA (A i).obj ((r i).bundle (A' i)).obj)

theorem right_hom :
    let h := subject b A' e
    (mate (square p r c d) b A' e).right.hom =
      (d.app h.mid.gen).inv ≫ₐ s.g.map h.right.inv := by
  intro h
  unfold Bridge.right
  rw [Bundle.mapIso_hom, mate_iso]
  change (m.bundle (t.bundle h.mid)).map (s.bundle B)
    ((d.bundle h.mid).inv ≫ₐ s.map B (p.outMap.bundle h.mid) h.iso.inv) = _
  rw [Bundle.map_seq _ (s.bundle (p.outMap.bundle h.mid)), d.map_bundle_inv, s.map_map]
  rfl

theorem right_cut (Z : (subject b A' e).mid.Cut) :
    let h := subject b A' e
    (mate (square p r c d) b A' e).right.hom.push (m.g.sub (t.cut Z)) =
      s.cut (h.right.hom.push (p.outMap.g.sub Z)) := by
  intro h
  erw [right_hom, ← turned_sub d h.mid Z, turned]
  let i := d.app h.mid.gen
  let j := s.g.iso h.right.symm
  rw [s.cut_push]
  change (i.inv ≫ₐ j.hom).push (i.hom.push _) = j.inv.pull _
  rw [← Mor.seq_push, show i.hom ≫ₐ i.inv ≫ₐ j.hom = j.hom from by simp, j.push_eq_pull]

theorem mate_cut (X : ∀ i, (A' i).Cut) (Y : B.Cut) :
    (mate (square p r c d) b A' e).Cut X (s.cut Y) ↔
      b.Cut (fun i =>
        ((A i).map ((r i).bundle (A' i)) (e i).hom).pull ((r i).cut (X i))) Y := by
  rw [← subject_cut]
  let h := subject b A' e
  let v := mate (square p r c d) b A' e
  have sur : Function.Surjective (t.cut : h.mid.Cut → v.mid.Cut) := t.cut_surjective
  change (∃ Z : v.mid.Cut,
    a.g.sub Z = (revData p.core r c).wideCut v.ui X ∧
    v.right.hom.push (m.g.sub Z) = s.cut Y) ↔ _
  erw [rev_wide, sur.exists]
  apply exists_congr
  intro Z
  change (a.g.sub (t.cut Z) =
    turned c h.mid (p.core.wideCut h.ui (fun i => (r i).cut (X i))) ∧
    v.right.hom.push (m.g.sub (t.cut Z)) = s.cut Y) ↔ _
  erw [← turned_sub c h.mid Z, right_cut]
  exact and_congr (turned_bijective c h.mid).injective.eq_iff s.cut_injective.eq_iff

/-- The conjugated passage mirrors its source. -/
def mirror : p.Mirror (revPass p r c d) r s where
  mate := mate (square p r c d)
  mor b b' A' C' e f := mor (square p r c d) b A' e b' C' f
  unit := MirrorFrame.unit (square p r c d)
  tensor b b' A' C' e f := tensor (square p r c d) b A' e b' C' f
  cut b A' e := mate_cut p r c d b A' e

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Mirroring
