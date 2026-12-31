module

public import OAI.NumberTheory.Langlands.SelmerGeometric
public import OAI.NumberTheory.Langlands.PeriodRegular
public import OAI.NumberTheory.Langlands.FRep.BaseChange
public import OAI.NumberTheory.Langlands.FRep.LocBasic

import OAI.NumberTheory.Langlands.PeriodBaseChange
import OAI.NumberTheory.Langlands.FRep.IsContinuous.FiniteCocyclesBaire
import OAI.NumberTheory.Langlands.FRep.SelmerScalar
import OAI.NumberTheory.Langlands.FRep.GlobalBasic

/-!
# Comparing to finite coefficient formulations

See P9 art:geom, art:selmer. Our definitions work directly over
the algebraic closure, but are equivalent to definitions via any
finite coefficient model.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FRep

open ArithmeticGeometry.Langlands

section Basis

variable {k E G B : Type} [Field k] [Field E] [Field B] [Group G]
  [Algebra k E] [Algebra k B]
  (V : FRep E G) (σ : Representation k G B)

/-- The usual formulation over BdR: basis of the tensor (here
`PT`), over B itself via the B factor, consisting of invariants. -/
def HasInvariantBasis : Prop :=
  letI := PT.rightModule k E V B
  ∃ (I : Type) (b : Module.Basis I B (PT k E V B)), ∀ i, b i ∈ V.periods σ

lemma admissible_iff_hasInvariantBasis : V.Admissible σ ↔ V.HasInvariantBasis σ := by
  let := PT.rightModule k E V B
  constructor
  · intro h
    have hs : ⊤ ≤ Submodule.span B (V.periods σ : Set (PT k E V B)) := by
      suffices ∀ x, x ∈ Submodule.span B (V.periods σ : Set (PT k E V B)) from fun x _ => this x
      intro x
      induction x using h.induction with
      | period a y hy => exact Submodule.smul_mem _ a (Submodule.subset_span hy)
      | add _ _ i j => exact Submodule.add_mem _ i j
    exact ⟨_, Module.Basis.ofSpan hs, fun i => Module.Basis.ofSpan_subset hs ⟨i,rfl⟩⟩
  · rintro ⟨I,b,hb⟩
    apply admissible_iff.mpr
    intro x
    have hx : x ∈ Submodule.span B (Set.range b) := by rw [b.span_eq]; exact True.intro
    induction hx using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨i,rfl⟩ := hx
      exact mem_periodSpan (hb i)
    | add _ _ _ _ i j => exact Submodule.add_mem _ i j
    | zero => exact Submodule.zero_mem _
    | smul a _ _ i => exact periodSpan_rmul a i

end Basis

variable [PeriodRings] {p : ℕ} [Fact p.Prime]
    {F : Type} [Field F] [NumberField F]

/-- Compare our geometricity to the criterion using a model, as in
P9 art:geom. Assumes continuity of X throughout. -/
lemma geometric_via_model
    {E : Type} [Field E] [Algebra ℚ_[p] E]
    [Algebra E (QpBar p)] [IsScalarTower ℚ_[p] E (QpBar p)]
    {X : FRep (QpBar p) (AbsGal F)} (hc : X.IsContinuous)
    {V : FRep E (AbsGal F)} (e : (V.baseChange (QpBar p)).Iso X) :
    X.Geometric ↔ V.FinitelyRamified ∧ ∀ (v : FinPlace F)
      (h : (resChar v.Comp).val = p),
        (V.loc v).HasInvariantBasis (BdR.rep (pGal v.Comp p h)) := by
  have hr : X.FinitelyRamified ↔ V.FinitelyRamified := by
    rw [← e.finitelyRamified_iff, finitelyRamified_baseChange_iff]
  have hd (v : FinPlace F) (h : (resChar v.Comp).val = p) :
      (X.loc v).DRAdmissible (pGal v.Comp p h) ↔
      (V.loc v).HasInvariantBasis (BdR.rep (pGal v.Comp p h)) := by
    let e' : ((V.loc v).baseChange (QpBar p)).Iso (X.loc v) := e.loc v
    rw [DRAdmissible, ← e'.admissible_iff, admissible_baseChange_iff,
      admissible_iff_hasInvariantBasis]
  refine ⟨fun hX => ⟨hr.mp hX.finitelyRamified, fun v h =>
    (hd v h).mp ((hX.loc v).dRAdmissible h)⟩, fun hv =>
      ⟨hc, hr.mpr hv.1, fun v => ⟨hc.loc v, fun h => (hd v h).mpr (hv.2 v h)⟩⟩⟩

section Cohomology

open scoped TensorProduct

variable {E : Type} [NontriviallyNormedField E] [NormedAlgebra E (QpBar p)]
  {G : Type} [Group G] [TopologicalSpace G]
  {X : FRep (QpBar p) G} {V : FRep E G}
  (e : (V.baseChange (QpBar p)).Equiv X)

def modelH1 : QpBar p ⊗[E] V.H1 →ₗ[QpBar p] X.H1 :=
  e.congrH1.toLinearMap ∘ₗ V.baseChangeH1 (QpBar p)

variable [NormedAlgebra ℚ_[p] E] [IsScalarTower ℚ_[p] E (QpBar p)]

omit [PeriodRings] in
lemma bijective_modelH1 [FiniteDimensional ℚ_[p] E] [CompactSpace G] [IsTopologicalGroup G]
    (hc : V.IsContinuous) : Function.Bijective (modelH1 e) := by
  have : CompleteSpace E := FiniteDimensional.complete ℚ_[p] E
  have : IsAlgClosure E (QpBar p) :=
    ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ_[p]) _⟩
  have : CharZero E := (algebraMap E (QpBar p)).charZero
  have : IsUltrametricDist E :=
    ⟨fun x y z => by
      let f := algebraMap E (QpBar p)
      have hf : Isometry f := isometry_algebraMap E (QpBar p)
      simpa only [hf.dist_eq] using IsUltrametricDist.dist_triangle_max (f x) (f y) (f z)⟩
  have hf := hc.finiteCocycles (QpBar p)
  suffices Function.Bijective (V.baseChangeH1 (QpBar p)) from e.congrH1.bijective.comp this
  rw [show ⇑(V.baseChangeH1 (QpBar p)) = _ from (funext hf.equivH1_apply).symm]
  exact hf.equivH1.bijective

/-- Under `bijective_modelH1`, the local condition is the scalar
extension of the one on any finite continuous model. -/
lemma modelH1_mem_local
    {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    {X : FRep (QpBar p) (AbsGal K)} {V : FRep E (AbsGal K)}
    (e : (V.baseChange (QpBar p)).Equiv X) (b : BK) (z) :
    modelH1 e z ∈ X.localCondition p b ↔
      z ∈ (V.localCondition p b).baseChange (QpBar p) :=
  ((localCondition_functorial p b).congr_mem_iff e _).trans
    (V.baseChangePair_localCondition p (QpBar p) b z)

/-- Under `bijective_modelH1`, the Selmer group is the scalar
extension of the one on any finite continuous model. -/
lemma modelH1_mem_selmer
    {X : FRep (QpBar p) (AbsGal F)} {V : FRep E (AbsGal F)}
    (e : (V.baseChange (QpBar p)).Equiv X) (T) (z) :
    modelH1 e z ∈ X.selmer T ↔ z ∈ (V.selmerOver p T).baseChange (QpBar p) :=
  ((selmer_functorial T).congr_mem_iff e _).trans (V.baseChangePair_selmerOver p (QpBar p) T z)

end Cohomology

/-- Geometric extensions satisfying the finite condition outside T.
Cf. classification in `Extension`, `Z1.mkH1_mem_geomExt`.
No good-off premise or model needed here. -/
lemma Z1.mkH1_mem_selmer_iff [BK.Geo] {X : FRep (QpBar p) (AbsGal F)}
    (c : X.Z1) (hX : X.Geometric) (T) :
    X.mkH1 c ∈ X.selmer T ↔ c.extension.Geometric ∧ ∀ v ∉ T,
      X.locH1 v (X.mkH1 c) ∈ (X.loc v).localCondition p .f := by
  constructor
  · intro h
    refine ⟨(c.mkH1_mem_geomExt hX).mp (X.selmer_le_geomExt T h), fun v hv => ?_⟩
    simpa only [BK.gOn_notMem hv] using (X.mem_selmer T _).mp h v
  · rintro ⟨hc,hf⟩
    rw [mem_selmer]
    intro v
    by_cases hv : v ∈ T
    · rw [BK.gOn_mem hv, c.loc_mem_local_g v hX]
      exact hc.loc v
    · rw [BK.gOn_notMem hv]
      exact hf v hv

end OAI.NumberTheory.Langlands.FRep
