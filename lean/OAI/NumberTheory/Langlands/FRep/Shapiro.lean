module

public import OAI.NumberTheory.Langlands.FRep.Frobenius
public import OAI.NumberTheory.Langlands.FRep.GeoInductionDefs
public import OAI.NumberTheory.Langlands.FRep.Chi
public import OAI.NumberTheory.Langlands.FRep.Tower
public import OAI.NumberTheory.Langlands.FRep.GlobalRestrict
public import OAI.NumberTheory.Langlands.GlobalMap

/-!
# Shapiro in degree one

Including the Selmer conditions, via corestriction in the tower.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FRep

open Topology

section

variable {k G H : Type} [Field k] [TopologicalSpace k] [IsTopologicalRing k]
    [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    (X : FRep k H) (i : H →* G) [i.range.FiniteIndex]

def indH1Eval (hi : Continuous i) : (X.ind i).H1 →ₗ[k] X.H1 :=
  (X.indCounit i).pushH1 ∘ₗ (X.ind i).resH1 i hi

lemma indH1Eval_injective (hi : Continuous i) : Function.Injective (X.indH1Eval i hi) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z
  induction z using H1.inductionOn with
  | mk c =>
    intro h
    obtain ⟨x,hx⟩ := (mkH1_eq_zero _).mp h
    change ∀ a, X.indEval i 1 (c (i a)) = X.ρ a x - x at hx
    let y : X.ind i := indMk (fun g => X.indEval i 1 (c g) + x) (by
      intro a g
      rw [c.map_mul, map_add, hx, indEval_ρ, map_add, one_mul, ← indEval_mul, mul_one]
      abel)
    refine (mkH1_eq_zero _).mpr ⟨y, fun g => ind_ext fun t => ?_⟩
    simp [y, c.map_mul]

variable [IsTopologicalGroup G] (hi : IsOpenEmbedding i)

lemma indH1Eval_cor_unit (z) :
    X.indH1Eval i hi.continuous ((X.ind i).corH1 i hi ((X.indUnit hi.injective).pushH1 z)) =
      z := by
  induction z using H1.inductionOn with
  | mk c =>
    rw [Hom.pushH1_mkH1, corH1_mkH1, indH1Eval, LinearMap.comp_apply,
      resH1_mkH1, Hom.pushH1_mkH1, mkH1_eq_mkH1]
    let := Fintype.ofFinite (G ⧸ i.range)
    let r : G ⧸ i.range := ↑(1 : G)
    have hmem (q : G ⧸ i.range) : q.out ∈ i.range ↔ q = r := by
      have e : (1:G)⁻¹ * q.out ∈ i.range ↔ r = ↑q.out := QuotientGroup.eq.symm
      rw [inv_one, one_mul, QuotientGroup.out_eq'] at e
      exact e.trans eq_comm
    obtain ⟨b,hb⟩ := (hmem r).mpr rfl
    refine ⟨c b, fun a => ?_⟩
    have ha : i a • r = r := by
      exact (QuotientGroup.eq.mpr (show (1:G)⁻¹ * (i a * 1) ∈ i.range from
        ⟨a, by simp⟩)).symm
    change X.indEval i 1 (corZ1 _ _ hi _ (i a)) - c a = _
    rw [corZ1_apply, finsum_eq_sum_of_fintype, map_sum, Fintype.sum_eq_single r]
    · rw [corTerm, Hom.pushZ1_apply, indEval_ρ, one_mul, ha, ← hb, indEval_unit_apply]
      have e : b * step i (i a) r = a * b := by
        apply hi.injective
        rw [map_mul, map_mul, hb, step_spec, ha, mul_inv_cancel_left]
      apply sub_eq_sub_iff_add_eq_add.mpr
      rw [add_comm, ← c.map_mul, e, c.map_mul, add_comm]
    · intro q hq
      rw [corTerm, Hom.pushZ1_apply, indEval_ρ, one_mul, indEval_unit_of_notMem]
      exact fun hm => hq (smul_left_cancel (i a) (((hmem _).mp hm).trans ha.symm))

def shapiro : (X.ind i).H1 ≃ₗ[k] X.H1 :=
  LinearEquiv.ofLinearMap (X.indH1Eval i hi.continuous)
    ((X.ind i).corH1 i hi ∘ₗ (X.indUnit hi.injective).pushH1)
    (LinearMap.ext (indH1Eval_cor_unit X i hi))
    (LinearMap.ext fun _ => X.indH1Eval_injective i hi.continuous
      (indH1Eval_cor_unit X i hi _))

end

variable [PeriodRings]
    {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    (p : ℕ) [Fact p.Prime]
    {E : Type} [Field E] [TopologicalSpace E] [IsTopologicalRing E] [Algebra ℚ_[p] E]
    (X : FRep E (AbsGal K)) (T : Finset (FinPlace F)) (i : ClosureHom F K)

open FinPlace

/-- Shapiro in degree one, with Selmer conditions. The map is evaluation
on the identity coset. -/
def selmerShapiro :
    ↥((X.galInd i).selmerOver p T) ≃ₗ[E] X.selmerOver p (above i.base T) :=
  let hi := i.isOpenEmbedding_galMap i.finite
  let e := X.shapiro i.galMap.toMonoidHom hi
  { toFun := fun z => ⟨e z, selmerOver_functorial p _ (X.indCounit _)
      (((X.galInd i).galResH1_mem_selmerOver p T i _).mpr z.2)⟩
    invFun := fun z => ⟨e.symm z, (X.galInd i).galCorH1_mem_selmerOver p T i
      (selmerOver_functorial p _ (X.indUnit hi.injective) z.2)⟩
    map_add' := fun _ _ => Subtype.ext (map_add e _ _)
    map_smul' := fun _ _ => Subtype.ext (map_smul e _ _)
    left_inv := fun _ => Subtype.ext (e.left_inv _)
    right_inv := fun _ => Subtype.ext (e.right_inv _) }

lemma selmerShapiro_apply (z) :
    (X.selmerShapiro p T i z).1 =
      (X.indCounit _).pushH1 ((X.galInd i).galResH1 i z) := rfl

variable {p} (Y : FRep (QpBar p) (AbsGal K))

lemma hSelmer_galInd : (Y.galInd i).hSelmer T = Y.hSelmer (above i.base T) :=
  (Y.selmerShapiro p T i).finrank_eq

lemma hSelmer_galInd_empty : (Y.galInd i).hSelmer ∅ = Y.hSelmer ∅ := by
  rw [hSelmer_galInd, above_empty]

end OAI.NumberTheory.Langlands.FRep
