module

public import OAI.NumberTheory.Langlands.ED.Family
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithNeutral
import OAI.NumberTheory.Langlands.SbFactor

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ED.Physical

open ArithmeticIntersections
open scoped ComplexConjugate

open scoped Ac

variable {R : Arith} {s : Scalar R}

def Mild (X : R.B) : Prop := Arith.Bundle.Neutral (R := R) X

lemma Mild.seq {X Y Z : R.B} (hx : Mild X) (hz : Mild Z)
    {i : Mor X Y} {p : Mor Y Z} (t : s.target.short i p) :
    Mild Y :=
  Arith.Bundle.neutral_iff.mpr
    ((Arith.Bundle.neutral_iff.mp hx).extn (Arith.Bundle.neutral_iff.mp hz) t)

private lemma ret {X Y : R.C} (h : Arith.NeutralObj Y) (i : Mor X Y) (p : Mor Y X)
    (r : i ≫ₐ p = aid X) : Arith.NeutralObj X := by
  have m : i.Monic := Mor.Monic.of_seq (g := p) (r.symm ▸ (Mor.IsIso.aid X).monic)
  have g : p.Epic := Mor.Epic.of_seq (f := i) (r.symm ▸ (Mor.IsIso.aid X).epic)
  apply h.of_monic m
  rw [← R.deg_range_of_monic m, ← g.range_seq i]
  exact (h.range h (p ≫ₐ i)).deg

lemma Mild.ret {X Y : R.B} (h : Mild Y) (i : Mor X Y) (p : Mor Y X) (r : i ≫ₐ p = aid X) :
    Mild X :=
  Arith.Bundle.neutral_iff.mpr (Physical.ret (Arith.Bundle.neutral_iff.mp h)
    (R.obj.map i) (R.obj.map p) (by rw [← AF.map_seq,r,AF.map_aid]; rfl))

lemma Mild.of_iso {X Y : R.B} (h : Mild Y) (e : IsoA X Y) : Mild X :=
  h.ret e.hom e.inv e.hom_inv

variable [Division] {d : Type} [Fintype d] {D : Set (Width d)}

lemma mild_done [PencilExtension.{0}] (v : s.Valid) (hd : IsDomain D)
    {A} (ha : IsPencil s.target (completed D) A) (h : ∀ W ∈ D, Mild (A W)) :
    ∀ W ∈ completed D, Mild (A W) := by
  have n : A.Natural A (completed D) (fun _ => aid _) := by
    exact .aid
  refine PencilExtension.arrow v.effective hd ha ha n
    (fun {X} {_} _ => Mild X) ⟨?_,?_⟩ h
  · intro _ _ _ _ _ _ i _ p _ r _ _ _ m
    exact m.ret i p r
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ t _ _ _ m k
    exact m.seq k t

end OAI.NumberTheory.Langlands.ED.Physical
