module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionBasic
public import OAI.NumberTheory.Langlands.TensorTransformations
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleCat
import OAI.NumberTheory.Langlands.AF.SubquotDense.DensityAT

/-!
# Extending tensor comparisons from bundles
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Trim

open scoped Ac

variable {R T L : Arith}

lemma cov (X : R.C) : ∃ (A : R.Bundle) (p : Mor A.obj X), p.Epic := by
  obtain ⟨B,p,h,hp⟩ := R.cover' X
  have : IsBundle B := ⟨h⟩
  exact ⟨.of B,p,hp⟩

lemma d_obj (R : Arith) : R.obj.SubquotDense := by
  intro X
  obtain ⟨B,p,hp⟩ := cov X
  exact ⟨B.inB, B.obj, _, p, (IsoA.refl _).hom_monic, hp⟩

variable {D : Ac} [Abel D] {F G : AF R.C D}

lemma extend_ai (f : F.Exact) (g : G.Exact)
    (i : ∀ A : R.Bundle, IsoA (F A.obj) (G A.obj))
    (nat : ∀ (A B : R.Bundle) (p : Mor A.obj B.obj),
      F.map p ≫ₐ (i B).hom = (i A).hom ≫ₐ G.map p) :
    ∃ e : AI F G, ∀ A : R.Bundle, e.app A.obj = i A := by
  let k : AI (R.obj.seq F) (R.obj.seq G) := ⟨i, fun {A B} => nat A B⟩
  have hk {A : R.Bundle} (S : Sb A.obj) : (i A).hom.push (F.sub S) = G.sub S := by
    obtain ⟨B,p,hp⟩ := cov S.obj
    rw [← S.range_incl, ← hp.range_seq, f.sub_range, g.sub_range,
      ← Mor.range_seq, nat B A, (i B).hom_epic.range_seq]
  exact (d_obj R).exists_ai f g k hk

/-- Extend tensor comparison from bundles along an arithmetic category. -/
public theorem extend_ti [Tensor D] {F G : TFun R.C D} (f : F.Exact) (g : G.Exact)
    (i : ∀ A : R.Bundle, IsoA (F A.obj) (G A.obj))
    (nat : ∀ (A B : R.Bundle) (p : Mor A.obj B.obj),
      F.map p ≫ₐ (i B).hom = (i A).hom ≫ₐ G.map p)
    (mul : ∀ A B : R.Bundle,
      (F.mul A.obj B.obj).hom ≫ₐ (i (A.tensor B)).hom =
        (i A).hom ⊗ₐ (i B).hom ≫ₐ (G.mul A.obj B.obj).hom)
    (unit : F.unit.hom ≫ₐ (i R.unit).hom = G.unit.hom) :
    ∃ e : TI F G, ∀ A : R.Bundle, e.app A.obj = i A := by
  obtain ⟨e, he⟩ := extend_ai f g i nat
  rw [← he] at unit
  refine ⟨⟨⟨e, ?_⟩, unit⟩, he⟩
  intro X Y
  obtain ⟨A,p,hp⟩ := cov X
  obtain ⟨B,q,hq⟩ := cov Y
  have h : (F.map p ⊗ₐ F.map q).Epic := by
    rw [← Mor.seq_aid (F.map p ⊗ₐ F.map q), ← (F.mul X Y).hom_inv, ← Mor.seq_assoc, F.mul_nat]
    refine ((IsoA.hom_epic _).seq (f.map_epic ?_)).seq (IsoA.inv_epic _)
    rw [← wr_seq_wl]
    exact ((R.rightExact_right _).map_epic hp).seq ((R.rightExact_left _).map_epic hq)
  have k : (F.mul A.obj B.obj).hom ≫ₐ (e.app (A.obj ⊗ₒ B.obj)).hom =
      (e.app A.obj).hom ⊗ₐ (e.app B.obj).hom ≫ₐ (G.mul A.obj B.obj).hom := by
    have := mul A B
    rw [← he, ← he, ← he] at this
    exact this
  apply h.cancel.mp
  rw [← Mor.seq_assoc, F.mul_nat, Mor.seq_assoc, e.natural, ← Mor.seq_assoc, k,
    Mor.seq_assoc, ← G.mul_nat, ← Mor.seq_assoc, tMap_seq_tMap,
    ← e.natural, ← e.natural, tMap_seq, Mor.seq_assoc]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Trim
