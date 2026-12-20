module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.StatementComparison.Base


@[expose] public section
noncomputable section

open CategoryTheory Limits _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.StatementComparison
open OAI.ArithmeticGeometry.FunctionField

open MonoidalCategory CartesianMonoidalCategory MonObj

variable {k : Type} [Field k] {A D : AGp (Sp k)}

private theorem trivial_iff (X : SchFT k) (L : X.X.Pic) :
    AlgTrivial picard (PicCore.over X) L ↔ PicCore.AlgTrivial X L := by

  have eq (T : SchFT k) (s : PicCore.star k ⟶ T) :
      (PicCore.slice X s).hom =
        (lift (𝟙 (PicCore.over X)) (toUnit _ ≫ PicCore.toOver s)).left := by
    apply pullback.hom_ext (f := (PicCore.over X).hom) (g := (PicCore.over T).hom)
    · erw [Over.lift_left, pullback.lift_fst]
      exact congrArg SFT.Hom.hom (SFT.pair_fst (𝟙 X) (X.toBase ≫ s))
    · erw [Over.lift_left, pullback.lift_snd]
      exact congrArg SFT.Hom.hom (SFT.pair_snd (𝟙 X) (X.toBase ≫ s))
  unfold PicCore.AlgTrivial
  simp only [eq]
  constructor
  · rintro ⟨T,sep,ft,qc,c,F,s,t,h⟩
    have : IsSFT T.hom := ⟨⟩
    exact ⟨⟨_,T.hom⟩,c,F,⟨s.left,s.w⟩,⟨t.left,t.w⟩,h⟩
  · rintro ⟨T,c,F,s,t,h⟩
    have e : IsSFT (PicCore.over T).hom := T.sft
    exact ⟨PicCore.over T,inferInstance,inferInstance,inferInstance,c,F,
      PicCore.toOver s,PicCore.toOver t,h⟩

variable (hA : A.AbVar) (hD : D.AbVar)
variable {S T : Over (Sp k)}


private theorem family_iff (L : PicCore.Lines A.alg T) :
    Family0 picard (av hA) L ↔ PicCore.Based A.alg A.zeroHom L ∧ PicCore.Neutral A.alg L :=
  and_congr Iff.rfl ⟨fun e _ _ _ i t =>
    (trivial_iff (A.alg.baseChange i) (PicCore.specializeLine A.alg t L)).mp (e _ i t), fun e _ _ _ i t =>
    (trivial_iff (A.alg.baseChange i) (PicCore.specializeLine A.alg t L)).mpr (e i t)⟩


theorem dual_iff (L : A.Bi D) :
    Dual picard (av hA) (av hD) L ↔ A.IsDual D L := by
  constructor
  · rintro ⟨z,u,m⟩
    obtain ⟨b,n⟩ := (family_iff (T := D.over) hA L).mp z
    exact ⟨hA,hD,⟨n,b,fun F n b => u _ F ((family_iff hA F).mpr ⟨b,n⟩),m⟩⟩
  · rintro ⟨_,_,⟨n,b,u,m⟩⟩
    refine ⟨(family_iff (T := D.over) hA L).mpr ⟨b,n⟩, fun T F z => ?_, m⟩
    obtain ⟨b',n'⟩ := (family_iff (T := T) hA F).mp z
    exact u F n' b'

end OAI.AlgebraicGeometry.FunctionFieldBSD.StatementComparison
