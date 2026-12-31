module

public import OAI.NumberTheory.Langlands.BaseDual
public import OAI.NumberTheory.Langlands.Base.Transport
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ConjugationPlace
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Conjugation.ConjugationStrong
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects.ReversalShift
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalBundle

/-!
# The dual base; compatibility with scaling and maps
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Base

open ArithmeticIntersections Arith
open scoped Ac

variable {A B A' B' : Base} {r : Reversal A.R A'.R} {s : Reversal B.R B'.R}

theorem Dual.scalar_rev (h : A.Dual A' r) (x) :
    r.unitBundle.hom ≫ₐ r.map A.R.unit A.R.unit (A.scalar x) ≫ₐ r.unitBundle.inv =
      A'.scalar x := by
  apply A'.R.unit.map_injective A'.R.unit
  rw [Bundle.map_seq _ (r.bundle A.R.unit), Bundle.map_seq _ (r.bundle A.R.unit),
    r.map_unitBundle_hom, r.map_map, r.map_unitBundle_inv]
  exact h.scalar x

section

variable (A) {S : Arith} (r : Reversal A.R S)

@[instance_reducible] def reverseBase : Base where
  R := S
  place F v := r.place (A.place F v)
  scalar x := r.unitBundle.hom ≫ₐ r.map A.R.unit A.R.unit (A.scalar x) ≫ₐ r.unitBundle.inv

theorem dual_reverseBase : A.Dual (A.reverseBase r) r where
  place F v := r.reflects _
  scalar x := by
    change _ = S.unit.map S.unit
      (r.unitBundle.hom ≫ₐ r.map _ _ (A.scalar x) ≫ₐ r.unitBundle.inv)
    rw [Bundle.map_seq _ (r.bundle A.R.unit), Bundle.map_seq _ (r.bundle A.R.unit),
      r.map_unitBundle_hom, r.map_map, r.map_unitBundle_inv]
    rfl

end

private theorem under {R S : Arith} {r : Reversal R S} {v w v' w'}
    (hv : r.Reflects v v') (hw : r.Reflects w w') (h : v.Under w) :
    v'.Under w' := by
  intro t ht
  have iz (w : R.Place) : w.path (-t) + w.path t = (0 : R.UnitForm) := by
    exact (w.path_add _ _).symm.trans (by rw [neg_add_cancel]; exact w.path_zero)
  rw [← hv.path_eq (neg_add_cancel _), ← hw.path_eq (neg_add_cancel _)]
  apply r.scalar_antitone
  calc
    _ = (w.path (-t) : R.UnitForm) + v.path t + v.path (-t) := by
      rw [add_assoc, add_comm (v.path t), iz, add_zero]
    _ ≤ w.path (-t) + w.path t + v.path (-t) :=
      add_le_add (add_le_add le_rfl (h t ht)) le_rfl
    _ = _ := by rw [iz, zero_add]

theorem Dual.regular (h : A.Dual A' r) (ha : A.Regular) : A'.Regular where
  coprime F _ _ ne := (h.place _ _).coprime (h.place _ _) (ha.coprime F ne)
  under e v := under (h.place _ _) (h.place _ _) (ha.under e v)
  weight F v := (h.place _ _).weight.trans (ha.weight F v)

theorem Dual.scale (h : A.Dual A' r) (t) : (A.scale t).Dual (A'.scale t) (r.scale t) where
  place F v := (h.place F v).scale t
  scalar := h.scalar

theorem Dual.scalar_square (h : A.Dual A' r) (x) :
    A'.scalar x ≫ₐ r.unitBundle.hom =
      r.unitBundle.hom ≫ₐ r.map A.R.unit A.R.unit (A.scalar x) := by
  rw [← h.scalar_rev]
  simp

theorem Preserves.conjugate {m : Map A.R B.R} {n : Map A'.R B'.R}
    (hp : A.Preserves B m) (h : A.Dual A' r) (k : B.Dual B' s)
    (c : Conjugation r s m.toTMap n.toTMap) : A'.Preserves B' n where
  place F v := by rw [← (h.place _ _).place_eq, ← c.place, hp.place, (k.place _ _).place_eq]
  scalar x := by
    have sq : m.c.map (A.scalar x) ≫ₐ m.tc.unit.inv =
        m.tc.unit.inv ≫ₐ B.scalar x := by
      rw [← hp.scalar]
      simp
    apply n.tc.unit.hom_monic.cancel.mp
    simp only [Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid]
    apply (n.c.iso r.unitBundle).hom_monic.cancel.mp
    rw [AF.iso_hom, Mor.seq_assoc, Mor.seq_assoc, ← AF.map_seq, h.scalar_square,
      AF.map_seq, ← Mor.seq_assoc, ← c.bundle_unit,
      Mor.seq_assoc, Mor.seq_assoc, ← c.bundle_natural,
      ← Mor.seq_assoc (B'.scalar x), k.scalar_square,
      ← Mor.seq_assoc (s.map (m.bundle A.R.unit) B.R.unit m.tc.unit.inv), ← s.map_seq, sq, s.map_seq _ B.R.unit,
      Mor.seq_assoc, Mor.seq_assoc]

end OAI.NumberTheory.Langlands.Base
