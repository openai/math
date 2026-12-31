module

import OAI.NumberTheory.Langlands.AFExact
public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Film.Chart
public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.IsoThrough
public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Shot.ShotTensor
import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Film.Approach

/-!
# Extending the projection formula with one horizontal argument fixed
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cohom

open scoped Ac Topology ENNReal
open CategoryTheory.Langlands.Arrow CategoryTheory.Langlands.Prolongation Filter

namespace Film

namespace Chart

open CategoryTheory.Langlands

open Page Shot ArithmeticIntersections Arith

variable [Serre.Available.{0}]
  {H : Ac.{0}} [Abel H] [Measured H] [Tensor H] [TensorMeasured H]
  {R : Arith}
  {i : TFun H R.C} {t : CohomTape H} {k : Film i t}
    {d : Anchor} {r : Page} {w : ℝ} (C : k.Chart d r w)

abbrev Turn (A : H) :=
  AI (C.F.seq (tRight (inc H A))) ((tRight (i A)).seq C.F)

def Turns {A : H} (b : C.Turn A) : Prop :=
  ∀ X, ((C.shot X).tensor (const A)).Pose (C.shot (X ⊗ₒ A))
    ((b.app (i X)).hom ≫ₐ C.F.map (i.mul X A).hom) (fun _ => (tAssoc ..).hom)

private def bend (A : H) :
    AI (i.toAF.seq ((tRight (i A)).seq C.F)) ((tRight A).seq (i.toAF.seq C.F)) where
  app X := C.F.iso (i.mul X A)
  natural {X Y} f := by
    change C.F.map (i.map f ▷ₐ i A) ≫ₐ C.F.map _ =
      C.F.map (i.mul X A).hom ≫ₐ C.F.map (i.map (f ▷ₐ A))
    rw [← C.F.map_seq, i.mul_nat_right,C.F.map_seq]

theorem turn_exists [k.Ready] (A : H) : ∃ b : C.Turn A, C.Turns b := by
  choose f hf using fun X : H => pose_exists
    (x := (C.shot X).tensor (const A)) (y := C.shot (X ⊗ₒ A))
    (f' := fun _ => (tAssoc ..).hom) (by
      intro n
      let m := k.roll d w n r
      change (tAssoc ..).hom ≫ₐ m ▷ₐ (X ⊗ₒ A) =
        ((m ▷ₐ X) ▷ₐ A) ≫ₐ (tAssoc ..).hom
      simpa using (tAssoc_nat m (aid X) (aid A)).symm)
  obtain ⟨b,hb⟩ := k.through (C.exact.seq (tRight_exact (inc H A)))
    ((k.right_exact A).seq C.exact) (C.bend A) f
    (fun X => (hf X).isIso fun _ => (tAssoc ..).hom_isIso)
    (fun {X Y} g =>
      (((C.pose g).tensor (const A).id).seq (hf Y)).eq
        ((hf X).seq (C.pose (g ▷ₐ A))) (fun n => tAssoc_nat _ _ _))
    (by
      intro X S
      rw [C.exact.seq_sub,(k.right_exact A).seq_sub]
      change _ = (C.F.map (i.mul X A).hom).push _
      rw [← C.exact.sub_push]
      exact k.approach (fun z => (tAssoc _ _ _).hom.push ((tRight A).sub (k.mask z S)))
        ((k.hit S).tensor A) (C.shot _).iso (((C.veil S).right (const A)).push (hf X)) (C.veil _))
  refine ⟨b,fun X => ?_⟩
  have h : (b.app (i X)).hom ≫ₐ C.F.map (i.mul X A).hom = f X := hb X
  exact h.symm ▸ hf X

end Chart
end Film
end OAI.NumberTheory.Langlands.FundamentalCurve.Cohom
