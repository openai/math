module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LinearPair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Polarization
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.BiPrimitive
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EllDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CurveDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PanelLink
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.CrossPolarImpl


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open CategoryTheory BSD.Common

variable {K : Type} [Field K]

theorem exists_cross_pairing [CharZero K] (E : EC K)
    (L : LineBundle E.space) (d : L.degree = 1) :
    ∃ P : Biext E.toGS E.toGS, P.line.cl = E.crossCls L.cl ∧
      IsIso P.linear ∧ AV.IsPolarization P.linear ∧
      Nonempty ((E.poincare.diagonal P.linear).Iso (L * L.pull (-𝟙 E.toGS).space)) := by
  exact exists_cross_pairing_impl E L d

theorem origin_class (E : EC K) :
    ∃ (L : LineBundle E.space) (s : L.Section), s ≠ 0 ∧ s.app (0 : E.pts K) = 0 ∧
      L.degree = 1 ∧
      ∀ (M : LineBundle E.space) (t : M.Section), t ≠ 0 → t.app (0 : E.pts K) = 0 →
        M.degree = 1 → M.cl = L.cl := by
  exact origin_class_impl E

structure Seal (E : EC K) (P : Biext E.toGS E.toGS) : Prop where
  symmetric : P.IsAdjoint P.flip (𝟙 _) (𝟙 _)
  dual : P.IsDuality
  polar : AV.IsPolarization (-P.linear)
  cl (L : LineBundle E.space) (s : L.Section) (hs : s ≠ 0) (h : s.app (0 : E.pts K) = 0)
    (d : L.degree = 1) : P.line.cl = - E.crossCls L.cl

theorem exists_seal [CharZero K] (E : EC K) : ∃ P, Seal E P := by
  obtain ⟨L,_,_,_,d,h⟩ := origin_class E
  obtain ⟨Q,e,iso,pol,_⟩ := exists_cross_pairing E L d
  obtain ⟨P,f⟩ := Biext.linear_surjective _ _ (-Q.linear)
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · rw [Biext.isAdjoint_id_iff, Biext.linear_flip, f, AV.tHom_neg,
        (AV.tHom_eq_iff ..).mpr pol.symmetric]
  · rw [Biext.isDuality_iff, f]
    exact ⟨-inv Q.linear, by simp, by simp⟩
  · rw [f, neg_neg]
    exact pol
  · intro M t ht ht0 dM
    rw [h M t ht ht0 dM, ← e]
    have adj : P.IsAdjoint Q (-𝟙 _) (𝟙 _) := by simp [Biext.isAdjoint_iff_linear, f]
    exact (Biext.isAdjoint_iff.mp adj).trans
      (Q.biPrimitive.1.neg_pull (GS.Var.fst _ _) (GS.Var.snd _ _))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
