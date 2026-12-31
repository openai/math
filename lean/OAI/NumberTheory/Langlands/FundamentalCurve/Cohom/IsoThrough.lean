module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Film
public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Shot
import OAI.NumberTheory.Langlands.AF.SubquotDense.DensityAT
public import OAI.NumberTheory.Langlands.ATBasic

/-!
# Testing and extending natural transformations
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cohom

open scoped Ac Topology ENNReal
open CategoryTheory.Langlands.Arrow CategoryTheory.Langlands.Prolongation Filter

namespace Film

open ArithmeticIntersections Arith

variable
  {H : Ac.{0}} [Abel H] [Measured H] [Tensor H] [TensorMeasured H]
  {R : Arith}
  {i : TFun H R.C} {t : CohomTape H} (k : Film i t)

variable {D : Ac.{0}} [Abel D] {F G : AF R.C D}

include k in
theorem test (a b : AT F G) (hf : F.Exact) (hg : G.Exact)
    (h : ∀ X, a.app (i X) = b.app (i X)) (Y) :
    a.app Y = b.app Y :=
  congrArg (AT.app · Y) (k.dense.at_ext hf hg h)

include k in
theorem through {U : AF H D}
    (hf : F.Exact) (hg : G.Exact) (e : AI (i.toAF.seq G) U)
    (f : ∀ X : H, Mor (F (i X)) (U X)) (hiso : ∀ X, (f X).IsIso)
    (nat : ∀ {X Y} (a : Mor X Y), F.map (i.map a) ≫ₐ f Y = f X ≫ₐ U.map a)
    (cuts : ∀ {X} (S : Sb (i X)), (f X).push (F.sub S) = (e.app X).hom.push (G.sub S)) :
    ∃ b : AI F G, ∀ X, (b.app (i X)).hom ≫ₐ (e.app X).hom = f X := by
  let g : AI (i.toAF.seq F) U := AT.iso ⟨f,nat⟩ hiso
  have h {X} (S : Sb (i X)) :
      ((g.trans e.symm).app X).hom.push (F.sub S) = G.sub S := by
    change (f X ≫ₐ (e.app X).inv).push _ = _
    rw [Mor.seq_push,cuts,← Mor.seq_push]
    simp
  obtain ⟨b,hb⟩ := k.dense.exists_ai hf hg _ h
  exact ⟨b,fun X => by rw [hb]; change (f X ≫ₐ _) ≫ₐ _ = _; simp⟩

end Film

namespace Shot

open CategoryTheory.Langlands

universe u
variable [Serre.Available.{u}]
    {H : Ac.{u}} [Abel H] [Measured H]
    {W X Y Z : Prolongation H}
    {w : Shot W} {x : Shot X} {y : Shot Y} {z : Shot Z}
    {f : Mor X Y} {f' : ∀ n, Mor (x.atN n) (y.atN n)}
    {S : Sb X} {S' : ∀ n, Sb (x.atN n)}

theorem Pose.isIso (h : x.Pose y f f') (he : ∀ n, (f' n).IsIso) : f.IsIso := by
  obtain ⟨u,h1,h2⟩ := h
  have hu : u.IsIso := SeqA.shape.iso_iff.mpr fun n => (h1 n).symm ▸ he n
  have : f = x.iso.inv ≫ₐ (Q H).map u ≫ₐ y.iso.hom := by simp [h2]
  rw [this]
  exact x.iso.inv_isIso.seq (((Q H).map_isIso hu).seq y.iso.hom_isIso)

end Shot

end OAI.NumberTheory.Langlands.FundamentalCurve.Cohom
