module
public import OAI.NumberTheory.Langlands.FormalPreservation
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LocalComplete
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Trimmed
public import OAI.NumberTheory.Langlands.OfCategory
public import OAI.NumberTheory.Langlands.TensorTransformations

public import OAI.NumberTheory.Langlands.TensorDense
public import OAI.NumberTheory.Langlands.DensityExtension
import OAI.NumberTheory.Langlands.DensityLength
import OAI.NumberTheory.Langlands.Length.LengthPrecomp
import OAI.NumberTheory.Langlands.Length.LengthBasic

import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
# The global-to-local specialization theorem

Input to the tensor extension machinery.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
open scoped Ac

variable {R : Arith} [Complete R] [SlopeTensor R] [GenericKit.{0}]
variable (v : R.Place) [v.Central]

/-- Bundle realization in the generic fiber of a local place. -/
@[implicit_reducible] def Place.intoFG : TFun R.B (FG v.Tors) :=
  v.formalT.seq (Langlands.genT v.Tors)

namespace Specialization

open CategoryTheory.Langlands

variable {v} (s : Specialization v)

/-- Global specialization as a tensor functor. It is exact and preserves rank,
hence is faithful; on bundle cuts, reduction on each window
agrees with the given window specialization `s`. -/
structure Global where
  F : TFun R.G (FG v.Tors)
  scales : F.Scales 1
  iso : TI (R.genT.seq F) v.intoFG
  specializes (A : R.Bundle) (X : A.Cut) (d : ℝ) :
    genRed d ((iso.app A.inB).hom.push (F.sub X)) = s.spT A X d

omit [R.Complete] [GenericKit] in
theorem pass : (STFun.id v.Tors).LocalTensor where
  toLocalExact := AF.LocalExact.of_map_tau (.id _) (fun _ _ => rfl)
  unital := ⟨IsoA.refl _⟩

omit [R.Complete] [GenericKit] [R.SlopeTensor] [v.Central] in
theorem pass_scales : (STFun.id v.Tors).Scales 1 :=
  ⟨.id _, fun _ => (one_mul _).symm, zero_le_one⟩

variable [s.Good]

/-- Generic specialization of cuts. -/
def here (A : R.Bundle) (X : A.Cut) : Sb (v.intoFG A.inB) :=
  s.spGen pass.toLocalExact A X

theorem red_here (A : R.Bundle) (X : A.Cut) (d : ℝ) :
    genRed d (s.here A X) = s.spT A X d :=
  (s.genRed_spGen pass.toLocalExact A X d).trans (s.spT A X d).range_incl

theorem mul_here (A B : R.Bundle) :
    (v.intoFG.mul A.inB B.inB).hom =
      ((genTarget (v := v) pass).mul A.inB B.inB).hom := by
  let f := (v.formalT.mul A.inB B.inB).hom
  change aid _ ≫ₐ (Langlands.gen v.Tors).map f = aid _ ≫ₐ (Langlands.gen v.Tors).map (aid _ ≫ₐ f)
  rw [Mor.aid_seq f]

theorem rank_here : s.SpGenRank pass.toLocalExact :=
  s.spGenRank_scales _ pass_scales

theorem tensor_here (A B : R.Bundle) (X : A.Cut) (Y : B.Cut) :
    (v.intoFG.mul A.inB B.inB).hom.push ((s.here A X).tensor (s.here B Y)) =
      s.here (A.tensor B) (X.tensor Y) := by
  rw [mul_here]
  exact s.spGen_tensor_eq pass s.rank_here A B X Y

variable [R.IsDense] [R.Excess]

theorem ga (A B : R.Bundle) (f : Mor A.obj B.obj) (X : A.Cut) (Y : B.Cut) :
    s.GapAt pass.toLocalExact A B f X Y := s.gapAt_scales _ _ _ _ _ _ pass_scales

set_option backward.isDefEq.respectTransparency.types false in
@[implicit_reducible] def hereHom : R.gen.pp.Hom v.intoFG.pp where
  app {A} X := s.here A X
  app_top {A} := s.spGen_top _ _
  app_bot {A} := s.spGen_bot _ _
  app_map {A B} f X := by
    have k := (s.ga A B (R.obj.map f) X ⊥).plus s.rank_here
    rw [spGen_bot,sup_bot_eq,sup_bot_eq] at k
    exact k
  app_pre {A B} f Y := by
    have k := (s.ga A B (R.obj.map f) ⊤ Y).minus s.rank_here
    rw [spGen_top,top_inf_eq,top_inf_eq] at k
    exact k
  app_sup {A} X Y := by
    have k := (s.ga A A (aid _) X Y).plus s.rank_here
    rw [Bundle.map_aid,toGen,v.formalMap_aid,AF.map_aid,AF.map_aid,Mor.aid_push,Mor.aid_push] at k
    exact k
  app_inf {A} X Y := by
    have k := (s.ga A A (aid _) X Y).minus s.rank_here
    rw [Bundle.map_aid,toGen,v.formalMap_aid,AF.map_aid,AF.map_aid,Mor.aid_pull,Mor.aid_pull] at k
    exact k



theorem here_cyl (Y : R.B) {X : R.B} (p : Sb (R.gen X)) :
    s.hereHom (R.genT.cylSb Y p) = v.intoFG.cylSb Y (s.hereHom p) := by
  unfold TFun.cylSb
  erw [← Sb.tensor_top,← Sb.tensor_top]
  have h := s.tensor_here X Y p ⊤
  have k : s.here Y ⊤ = ⊤ := s.hereHom.app_top
  rw [k] at h
  erw [show (R.genT.mul X Y).hom = aid _ from rfl,Mor.aid_push]
  exact h.symm

/-- Global specialization (calculus:global), at a central place. -/
theorem exists_global [TensorExtension.{0}] [HasDenseExtensions.{0}] [Trimmed R] :
    Nonempty s.Global := by
  have d := Trimmed.subquotDense_gen R
  obtain ⟨H,hH,i,hi⟩ := d.exists_extension s.hereHom
  have hs : H.Scales 1 := by
    have he : (len _).precomp hH = len R.G := by
      refine d.length_ext fun {X} p => ?_
      rw [Length.precomp_sb, ← (len _).sb_push_monic (i.app X).hom_monic, hi]
      exact s.rank_here _ p
    exact AF.scales_one_iff.mpr ⟨hH, fun X => congrArg (fun l : Length R.G ℝ => l X) he⟩
  obtain ⟨m,hm,hu⟩ := TensorExtension.monoidal R.genT v.intoFG d hH i (by
    intro Y X p
    rw [hi, hi]
    exact s.here_cyl Y p)
  let j : TI (R.genT.seq m.promote) v.intoFG :=
    ⟨⟨i, fun X Y => by rw [← hm]; exact Mor.seq_assoc ..⟩,
      by rw [← hu]; exact Mor.seq_assoc ..⟩
  refine ⟨m.promote, hs,j, ?_⟩
  intro A p w
  change genRed w ((i.app A.inB).hom.push (H.sub p)) = _
  rw [hi]
  exact s.red_here A p w

end Specialization
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
