module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Existence
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Neutral
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FinitePoints
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Impl.SpecialImpl

/-!
# Special fibers and Tamagawa numbers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open CategoryTheory Filter

namespace GS

theorem dim_neutral {K : Type} [Field K] (G : GS K) [G.IsSmooth] [G.FiniteType] :
    G.neutral.dim = G.dim := by
  exact Neron.Impl.dim_neutral G

end GS

namespace AV

variable {F : Type} [NontriviallyNormedField F] [LocalFld F] (A : AV F)

theorem dim_special : A.special.dim = A.toGS.dim := by
  exact Neron.Impl.dim_special A

lemma dim_special_neutral : A.special.neutral.dim = A.toGS.dim :=
  (A.special.dim_neutral).trans A.dim_special

theorem card_special :
    Nat.card (A.special.pts (LocalRes F)) =
    A.localTamagawa * Nat.card (A.special.neutral.pts (LocalRes F)) := by
  let f := algebraMap (LocalRes F) (LocalRes F)
  have h := A.special.neutralι_injective f
  refine ((A.special.neutralι.app f).range.index_mul_card).symm.trans ?_
  exact congrArg (_ * ·) (Nat.card_congr (AddMonoidHom.ofInjective h).symm.toEquiv)

theorem localTamagawa_pos : 0 < A.localTamagawa := by
  unfold localTamagawa
  have := A.special.neutralι_finite_quotient (algebraMap (LocalRes F) (LocalRes F))
  exact Nat.card_pos

namespace Good

variable {A}

lemma isIso_neutralι (h : A.Good) : IsIso A.special.neutralι := by
  have := h.isAV
  infer_instance

lemma localTamagawa_eq_one (h : A.Good) : A.localTamagawa = 1 := by
  have := h.isIso_neutralι
  let f := algebraMap (LocalRes F) (LocalRes F)
  change (A.special.neutralι.app f).range.index = 1
  exact AddSubgroup.index_eq_one.mpr <| AddMonoidHom.range_eq_top.mpr <|
    (GS.isoPt (asIso A.special.neutralι) f).surjective

end Good

variable {K : Type} [Field K] [NumberField K] [Places K] (B : AV K)

theorem eventually_goodAt : ∀ᶠ v in cofinite, B.GoodAt v := by
  exact Neron.Impl.eventually_goodAt B

theorem tamagawa_pos (v : FPlace K) : 0 < B.tamagawa v :=
  (B.locAV v).localTamagawa_pos

theorem GoodAt.good {B} {v : FPlace K} (h : GoodAt B v) : (B.locAV v).Good :=
  h

theorem GoodAt.tamagawa_eq_one {B} {v : FPlace K} (h : GoodAt B v) : B.tamagawa v = 1 :=
  h.good.localTamagawa_eq_one

theorem eventually_tamagawa_eq_one : ∀ᶠ v in cofinite, B.tamagawa v = 1 :=
  B.eventually_goodAt.mono (fun _ => GoodAt.tamagawa_eq_one)

theorem finite_mulSupport_tamagawa : (Function.mulSupport B.tamagawa).Finite :=
  B.eventually_tamagawa_eq_one

end AV
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
