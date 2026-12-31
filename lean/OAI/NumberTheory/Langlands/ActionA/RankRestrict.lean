module

public import OAI.NumberTheory.Langlands.ActionA.Measured
public import OAI.NumberTheory.Langlands.ActionA.ModuleRestrict
public import OAI.NumberTheory.Langlands.TFun.ArrowCofinal
import OAI.NumberTheory.Langlands.ModuleRank
import OAI.CategoryTheory.Langlands.ArrowRank
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-!
# Rank multiplicativity is tested on stably covering arrows
-/

public section

namespace OAI.NumberTheory.Langlands.ActionA

open CategoryTheory.Langlands

open scoped Ac

variable {A K C D : Ac}
  [Tensor A] [Abel A] [Measured A]
  [Tensor K] [Abel K] [Measured K]
  [Abel D] [Measured D]

/-- Multiplicative rank formula, for a possibly non-exact diagram. -/
@[expose]
def RankFormula (S : ActionA C A) (F : AF C D) : Prop :=
  ∀ ⦃X Y : C⦄ ⦃a b : A⦄ (f : Mor X Y) (g : Mor a b),
    (len D).rk (F.map (S.map f g)) = (len D).rk (F.map f) * (len A).rk g

theorem rankFormula_id [Abel C] [Measured C] {S : ActionA C A} :
    S.RankFormula (AF.id C) ↔ S.IsMeasured :=
  isMeasured_iff_rk.symm

private theorem square (F : AF C D) {X Y X' Y' : C} {u : Mor X Y} {v : Mor X' Y'}
    (e : IsoA X X') (d : IsoA Y Y') (h : u ≫ₐ d.hom = e.hom ≫ₐ v) :
    (len D).rk (F.map u) = (len D).rk (F.map v) := by
  have hm : (F.map d.hom).Monic := (F.iso d).hom_monic
  have he : (F.map e.hom).Epic := (F.iso e).hom_epic
  rw [← (len D).rk_seq_monic _ hm, ← F.map_seq, h, F.map_seq, (len D).rk_epic_seq he]

variable {S : ActionA C K} {F : AF C D} {j : TFun A K}

theorem RankFormula.restrict (h : S.RankFormula F) (hj : j.toAF.Scales 1) :
    (S.restrict j).RankFormula F :=
  fun _ _ _ _ f g => (h f (j.map g)).trans (by rw [hj.rk_eq])

theorem RankFormula.of_restrict [TensorMeasured K] (h : (S.restrict j).RankFormula F)
    (hj : j.ArrowCofinal) : S.RankFormula F := by
  intro X Y a b f g
  obtain ⟨c, a', b', hc, g', e, d, he⟩ := hj.cofinal g
  have hg : (len K).rk g = (len A).rk g' := by
    have r : (len K).rk (g ▷ₐ j c) = (len K).rk (j.map g') :=
      square (AF.id K) e d he
    rwa [rk_tensor_map, Length.rk_aid, hj.scales.len_eq, hc, mul_one, hj.scales.rk_eq] at r
  rw [hg, ← h f g']
  have r : (len D).rk (F.map (S.map (S.map f g) (j.map (aid c)))) =
      (len D).rk (F.map (S.map f g)) :=
    (h (S.map f g) (aid c)).trans (by rw [Length.rk_aid, hc, mul_one])
  rw [← r, j.map_aid, square F _ _ (S.assoc_nat f g (aid (j c)))]
  exact square F (S.iso (.refl X) e) (S.iso (.refl Y) d)
    (by
      change S.map f _ ≫ₐ S.map (aid Y) d.hom = S.map (aid X) e.hom ≫ₐ S.map f (j.map g')
      rw [← S.map_seq, ← S.map_seq, Mor.seq_aid, Mor.aid_seq, he])

variable [Abel C] [Measured C]

theorem IsMeasured.restrict (h : S.IsMeasured) (hj : j.toAF.Scales 1) :
    (S.restrict j).IsMeasured :=
  rankFormula_id.mp ((rankFormula_id.mpr h).restrict hj)

theorem IsMeasured.of_restrict [TensorMeasured K] (h : (S.restrict j).IsMeasured)
    (hj : j.ArrowCofinal) : S.IsMeasured :=
  rankFormula_id.mp ((rankFormula_id.mpr h).of_restrict hj)

end OAI.NumberTheory.Langlands.ActionA
