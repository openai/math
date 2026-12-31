module

import OAI.NumberTheory.Langlands.FRep.FRepSimple
import OAI.NumberTheory.Langlands.FRep.RootsClass
import Mathlib.LinearAlgebra.Dual.Lemmas
import OAI.NumberTheory.Langlands.RootsBasic
public import OAI.NumberTheory.Langlands.ModelGlobal
public import OAI.NumberTheory.Langlands.FRep.ModelArithmetic
public import OAI.NumberTheory.Langlands.GaloisReciprocity.CompanionsTransfer
public import OAI.NumberTheory.Langlands.GeoWeightsPurity
public import OAI.NumberTheory.Langlands.WeightMonodromy.WeightMonodromy
public import OAI.NumberTheory.Langlands.WeightMonodromy.ComparisonStatement
public import OAI.NumberTheory.Langlands.LAG.SimpleEigenAPI
public import OAI.NumberTheory.Langlands.PNT.PNTDensity
import OAI.NumberTheory.Langlands.FRep.IsContinuous.StableBasis
import OAI.NumberTheory.Langlands.FRep.GeomBasic

/-!
# Inputs from P7 for companions
-/

public section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open _root_.Filter WeightMonodromy WeilDegree


variable [PeriodRings] [LocalWDData]
  {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  {X : FRep (QpBar p) (AbsGal F)} {j : AlgClosure ℚ →+* QpBar p}


omit [PeriodRings] [LocalWDData] in
private theorem lift_alg {k : Type} [Field k] [CharZero k] (j : AlgClosure ℚ →+* k)
    (x : k) (hx : IsAlgebraic ℚ x) : x ∈ j.range := by
  let := j.toAlgebra
  obtain ⟨f,hf,h⟩ := hx.tower_top (AlgClosure ℚ)
  apply (IsAlgClosed.splits f).mem_range_of_isRoot hf
  rw [Polynomial.IsRoot, Polynomial.eval_map]
  exact h

theorem rootsCM [GlobalWeightMonodromy] (h : X.Geometric) : X.RootsCM j := by
  intro v g x hx
  obtain ⟨w, hw⟩ := (_root_.OAI.NumberTheory.Langlands.WeightMonodromy.GlobalWeightMonodromy.atPlace h v).weights g x hx
  obtain ⟨z,rfl⟩ := lift_alg j x hw.1
  rw [hasAllNorm_map_iff] at hw
  refine ⟨z, mem_maximalCM_of_norm_sq hw.1
    ((v.q : ℚ) ^ (deg g * w)) ?_, rfl⟩
  intro σ
  rw [(hw.map σ).norm, ← Real.rpow_mul_natCast (by positivity)]
  push_cast
  rw [← Real.rpow_intCast]
  push_cast
  ring_nf

theorem arithmeticInput [GlobalWeightMonodromy] [GeoWeightPurity] [LocalWDTheory] [GeoAPI] :
    ArithmeticInput where
  properties h :=
    ⟨GeoWeightPurity.simple_weight h, fun _ => (rootsCM h).algebraic h⟩


private theorem eventually_traceField [GlobalWeightMonodromy] [ExactLocalCompatibility]
    (a : FRep.TraceMember F) (h : a.X.Geometric) :
    ∀ᶠ E in cmFilter (AlgClosure ℚ), a.X.WDField a.ι E := by
  obtain ⟨E, fin, c⟩ := ExactLocalCompatibility.main a h
  apply (rootsCM h).eventually_field (E := E)
  apply FRep.WDField.of_model
  intro v
  obtain ⟨M,hM⟩ := c.model v
  exact ⟨M, hM c.self⟩

private theorem eventually_wdField [GlobalWeightMonodromy] [ExactLocalCompatibility]
    (h : X.Geometric) (s : X.Semisimple) :
    ∀ᶠ E in cmFilter (AlgClosure ℚ), X.WDField j E :=
  eventually_traceField
    { p := p, X := X, ι := j, ok := ⟨h.isContinuous, h.finitelyRamified, s⟩ } h

theorem polynomialFields [GlobalWeightMonodromy] [ExactLocalCompatibility] [LocalWDTheory] :
    PolynomialFields where
  test h s _ := (eventually_wdField h s).mono fun _ e => e.over h

omit [PeriodRings] [LocalWDData] in
theorem stableBases : StableBases where
  stable V h n e := by
    subst n
    exact h.exists_stable_basis (Module.finBasis _ _)


open Topology

omit [PeriodRings] [LocalWDData] in
private theorem strong {k G : Type} [Field k] [Group G] [TopologicalSpace G]
    {X : FRep k G} (s : X.Simple) (conn : X.CoeffUnique Set.univ)
    (H : Subgroup G) (h : IsOpen (H : Set G)) (_ : H.FiniteIndex) :
    (X.comp H.subtype).Simple := by
  refine (X.simple_comp_iff_of_sub ?_).mpr s
  intro S
  let W : Submodule k X := S.toSubmodule
  refine ⟨⟨W, ?_⟩, rfl⟩
  intro g x hx
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W _).mp
  intro l hl
  exact conn (X.coeff_mem x l) (x := 1) (y := g)
    (mem_of_superset (h.mem_nhds H.one_mem) (fun y hy =>
      (Submodule.mem_dualAnnihilator l).mp hl _
        (S.apply_mem_toSubmodule ⟨y, hy⟩ hx)))
    (Set.mem_univ _)

variable [LAG.SimpleEigenAPI] [PNT.FrobeniusDensity]


private theorem place_root [GlobalWeightMonodromy] [LocalWDTheory] (h : X.Geometric)
    (s : X.Simple) (conn : X.CoeffUnique Set.univ) (n : ℕ) :
    ∃ v : FinPlace F, X.Good v ∧ n < v.p.val ∧ ∃ z ∈ maximalCM (AlgClosure ℚ),
      (X.charpoly v.aFrob).rootMultiplicity (j z) = 1 := by
  classical
  obtain ⟨g, hg⟩ := LAG.SimpleEigenAPI.exists_simple X h.isContinuous (strong s conn) 1
  have ho := LAG.SimpleEigenAPI.isOpen_simple X h.isContinuous 1
  let S := {v : FinPlace F | X.Good v ∧ n < v.p.val}
  have hS : S ∈ degreeOne F := by
    apply eventually_degreeOne_iff.mpr
    filter_upwards [h.eventually_good, FinPlace.tendsto_q_cofinite.eventually (eventually_gt_atTop n)]
      with v hv hn hq
    exact ⟨hv, hq ▸ hn⟩
  obtain ⟨_, ⟨a,ha⟩, v, hv, u, rfl⟩ :=
    (PNT.FrobeniusDensity.dense_arithmetic hS).inter_open_nonempty _ ho ⟨g, hg⟩
  rw [pow_one, FRep.Class.roots_cl, X.roots_conj] at ha
  have hm : a ∈ X.aFrobRoots v :=
    Multiset.count_pos.mp (ha.symm ▸ Nat.one_pos)
  obtain ⟨z,hz,rfl⟩ := (rootsCM (j := j) h).good h hv.1 a hm
  exact ⟨v,hv.1,hv.2,z,hz, by rw [← Polynomial.count_roots]; exact ha⟩


theorem fieldEnlargement [GlobalWeightMonodromy] [LocalWDTheory] [ExactLocalCompatibility]
    [CompanionsCompatibility] : FieldEnlargement where
  test {F _ _ p _ X} h ss j := by
    have traces : ∀ᶠ E in cmFilter (AlgClosure ℚ), X.WeakTraces j E :=
      (eventually_wdField h ss).mono fun _ f =>
        h.eventually_good.mono fun _ hv => f.trace_good h hv
    by_cases hs : X.Simple ∧ X.CoeffUnique Set.univ
    swap
    · exact traces.mono fun _ t => ⟨t, fun a b => (hs ⟨a,b⟩).elim⟩
    obtain ⟨v,hv,_,a,ha,ma⟩ := place_root (j := j) h hs.1 hs.2 0
    obtain ⟨w,hw,ne,b,hb,mb⟩ := place_root (j := j) h hs.1 hs.2 v.p.val
    filter_upwards [traces, cmFilter_eventually_mem ha, cmFilter_eventually_mem hb]
      with E t ae be
    refine ⟨t, ?_⟩
    intro _ _ q _ Y k c
    obtain ⟨ι,κ,agree⟩ := comparisons j k
    by_cases hq : v.p.val = q
    · obtain ⟨g,hg⟩ := c.transfer_simple agree hw (ne.ne'.trans_eq hq) mb
      exact ⟨g,⟨b,be⟩,hg⟩
    obtain ⟨g,hg⟩ := c.transfer_simple agree hv hq ma
    exact ⟨g,⟨a,ae⟩,hg⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity

namespace OAI.NumberTheory.Langlands.FRep

open GaloisReciprocity

/-- Reformulation of the HT conclusion at an arbitrary complex embedding. -/
theorem Companions.Compatible.ht_embedding [PeriodRings] [LocalWDData]
    {F : Type} [Field F] [NumberField F] {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    {X : FRep (QpBar p) (AbsGal F)} {Y : FRep (QpBar q) (AbsGal F)}
    {j : AlgClosure ℚ →+* QpBar p} {k : AlgClosure ℚ →+* QpBar q}
    (h : Companions.Compatible X j Y k)
    {ι : QpBar p ≃+* ℂ} {κ : QpBar q ≃+* ℂ} (a : ∀ z, ι (j z) = κ (k z))
    (η : F →+* ℂ) :
    X.ht (ι.symm.toRingHom.comp η) = Y.ht (κ.symm.toRingHom.comp η) := by
  let e := ι.toRingHom.comp j
  have ex (x : F) : η x ∈ e.range :=
    lift_alg e _ ((Algebra.IsAlgebraic.isAlgebraic x).algHom η.toRatAlgHom)
  choose z hz using ex
  let τ : F →+* AlgClosure ℚ :=
    { toFun := z
      map_one' := e.injective (by rw [hz, map_one, map_one])
      map_zero' := e.injective (by rw [hz, map_zero, map_zero])
      map_add' := fun x y => e.injective (by rw [map_add, hz, hz, hz, map_add])
      map_mul' := fun x y => e.injective (by rw [map_mul, hz, hz, hz, map_mul]) }

  have u : ι.symm.toRingHom.comp η = j.comp τ := by
    ext x
    change ι.symm (η x) = j (z x)
    rw [← hz x]
    exact ι.symm_apply_apply _
  have v : κ.symm.toRingHom.comp η = k.comp τ := by
    ext x
    change κ.symm (η x) = k (z x)
    apply κ.injective
    rw [κ.apply_symm_apply, ← a]
    exact (hz x).symm
  rw [u, v]
  exact h.ht τ

end OAI.NumberTheory.Langlands.FRep
