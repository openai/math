module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchEval
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Arch.SnapTensor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Generated

/-! Evaluation and external Kronecker product. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Arch
open CategoryTheory Log SharedCat

variable {P : Probe} [P.Saturated] {𝕜 : Type} [RCLike 𝕜] {W : Ban 𝕜 P}
variable {I J : Type} (A : Arch W I) (B : Arch W J)

lemma illuminates_of_generated {r : J → I} (F : A.exact.Cat ⥤ B.exact.Cat)
    (h : ∀ j, Generated (F ⋙ B.eval j) (A.eval (r j))) :
    A.Illuminates B r F := by
  intro j X T f g fg
  obtain ⟨ι,hι,s,t,z⟩ := Generated.iff_forall.mp (h j)
  change (F ⋙ B.eval j).obj X ⟶ T at f g
  rw [← Category.id_comp f, ← Category.id_comp g, ← z X]
  rw [Preadditive.sum_comp, Preadditive.sum_comp]
  simp_rw [Category.assoc, fg]

/-- Evaluation into supported raw matrices. -/
abbrev glanceOver (i : I) : A.exact.Cat ⥤ RawOver (A.S i) :=
  RawOver.liftFunctor (A.glance i) (fun f => f.good.mem i)

lemma eval_glanceOver (i : I) :
    A.eval i = A.glanceOver i ⋙ RawOver.forget (A.S i) ⋙ Ban.evalEnd W := rfl

variable {A} {s t : I → Subring (End W)}
namespace Pair
variable (h : A.Pair s t)

lemma generated_right (Y : (A.withS t).exact.Cat) (i : I) :
    Generated (h.e.right Y ⋙ A.eval i) ((A.withS s).eval i) :=
  ((RawOver.generated_right (h i).left (h i).kron (((A.withS t).glanceOver i).obj Y)).whiskerLeft
    ((A.withS s).glanceOver i)).whiskerRight (RawOver.forget _ ⋙ Ban.evalEnd W)

lemma generated_left (X : (A.withS s).exact.Cat) (i : I) :
    Generated (h.e.left X ⋙ A.eval i) ((A.withS t).eval i) :=
  ((RawOver.generated_left (h i).right (h i).kron (((A.withS s).glanceOver i).obj X)).whiskerLeft
    ((A.withS t).glanceOver i)).whiskerRight (RawOver.forget _ ⋙ Ban.evalEnd W)

lemma illuminates_right (Y : (A.withS t).exact.Cat) :
    (A.withS s).Illuminates A id (h.e.right Y) :=
  illuminates_of_generated _ _ _ (h.generated_right _)

lemma illuminates_left (X : (A.withS s).exact.Cat) :
    (A.withS t).Illuminates A id (h.e.left X) :=
  illuminates_of_generated _ _ _ (h.generated_left _)

end Pair
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Arch
