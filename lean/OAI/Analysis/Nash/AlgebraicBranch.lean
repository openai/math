module

public import OAI.Analysis.Nash.Operations
public import OAI.Analysis.Nash.AlgebraicGerms
public import OAI.NumberTheory.Transcendence.Geo.SA.QE
import OAI.NumberTheory.Transcendence.Geo.SA.TopologyStep
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Algebraic branches of complex analytic germs

A least-degree polynomial equation has a simple root on a dense germ.
Over a small neighborhood, the graph over the simple-root locus is
semialgebraic because it is clopen in the semialgebraic root space.
Taking its closure includes points where the root is singular.
-/

public noncomputable section

namespace OAI.Analysis.Nash

open OAI.NumberTheory.Transcendence
open Filter Set Topology Geo

namespace IsAlgGerm

variable {ι : Type*}

open MvPolynomial

/-- Evaluate the distinguished variable after specializing the other variables. -/
lemma eval₂_option {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    (x : ι → S) (y : S) (p : MvPolynomial (Option ι) R) :
    (optionEquivLeft _ _ p).eval₂ (aeval x).toRingHom y =
      aeval (fun i => i.elim y x) p := by
  have :
      (Polynomial.eval₂RingHom (aeval x).toRingHom y).comp
        (optionEquivLeft R ι).toAlgHom.toRingHom =
      (aeval (fun i => i.elim y x)).toRingHom := by
    ext
    · simp
    · rename_i i
      cases i <;> simp
  exact DFunLike.congr_fun this p

variable [Fintype ι] {x : ι → ℂ} {f : (ι → ℂ) → ℂ}

private lemma uniqueness {p : MvPolynomial ι ℚ}
    (h : ∀ᶠ y in 𝓝 x, aeval y p = 0) : p = 0 := by
  obtain ⟨r, hr, he⟩ := Metric.eventually_nhds_iff.mp h
  apply MvPolynomial.map_injective _ (algebraMap ℚ ℂ).injective
  refine MvPolynomial.funext_set (fun i => Metric.ball (x i) r)
    (fun i => infinite_of_mem_nhds _ (Metric.ball_mem_nhds _ hr)) fun y hy => ?_
  rw [eval_map, map_zero, map_zero]
  exact he ((dist_pi_lt_iff hr).mpr fun i => hy i (mem_univ _))

/-- An equation as a univariate polynomial, simple at points
arbitrarily near the center. -/
lemma exists_polynomial_frequently_simple (hf : IsAlgGerm x f) :
    ∃ p : Polynomial (MvPolynomial ι ℚ), p ≠ 0 ∧
      (∀ᶠ y in 𝓝 x, p.eval₂ (aeval y).toRingHom (f y) = 0) ∧
      ∃ᶠ y in 𝓝 x, (Polynomial.derivative p).eval₂ (aeval y).toRingHom (f y) ≠ 0 := by
  let S := {p : Polynomial (MvPolynomial ι ℚ) |
    p ≠ 0 ∧ ∀ᶠ y in 𝓝 x, p.eval₂ (aeval y).toRingHom (f y) = 0}
  have sne : S.Nonempty := by
    obtain ⟨q, hq, he⟩ := hf.2
    exact ⟨optionEquivLeft _ _ q, by simpa using hq, by simp_rw [eval₂_option]; exact he⟩
  obtain ⟨p, ⟨hp, he⟩, hmin⟩ := (measure Polynomial.natDegree).wf.has_min S sne
  have hpos : p.natDegree ≠ 0 := by
    intro h
    have hpC := Polynomial.eq_C_of_natDegree_eq_zero h
    rw [hpC] at hp he
    simp_rw [Polynomial.eval₂_C] at he
    have hz : p.coeff 0 = 0 := uniqueness he
    exact hp (by rw [hz, map_zero])
  refine ⟨p, hp, he, fun hn => ?_⟩
  exact hmin (Polynomial.derivative p)
    ⟨mt Polynomial.derivative_eq_zero.mp hpos, hn.mono fun _ => not_not.mp⟩
    (Polynomial.natDegree_derivative_lt hpos)

end IsAlgGerm

private lemma semialgebraic_of_isClopen_of_hasSemialgebraicCover [SATopology] (k : Set ℝ) {X : Type}
    [TopologicalSpace X] [SACoord X] [SASpace k X] {s : Set X} (hs : IsClopen s) :
    SA k (fun x => x ∈ s) := by
  obtain ⟨n, U, h⟩ := SATopology.exists_good_cover k X
  have : SA k (fun x => ∃ i : {i // U i ⊆ s}, x ∈ U i) := .exists_finite fun i => h.sa i
  refine this.congr' fun x => ⟨fun ⟨i, hi⟩ => i.property hi, fun hx => ?_⟩
  obtain ⟨i, hi⟩ := h.cover x
  have := (h.contractible i ⟨x, hi⟩).space
  have pc : IsPreconnected (U i) := isPreconnected_iff_preconnectedSpace.mpr inferInstance
  exact ⟨⟨i, pc.subset_isClopen hs ⟨x, hi, hx⟩⟩, hi⟩

/-- Clopen subsets of a semialgebraic space are semialgebraic. -/
lemma semialgebraic_of_isClopen [SA.QE] (k : Set ℝ) {X : Type*}
    [TopologicalSpace X] [SACoord X] [SASpace k X] {s : Set X} (hs : IsClopen s) :
    SA k (fun x => x ∈ s) := by
  have := SATopology.assemblyStep
  obtain ⟨n, f, sf, ef⟩ := SASpace.exists_embedding k X
  have := SASpace.subtype sf.range
  let e := ef.toHomeomorph
  have se : SA k e := SA.subtype_iff.mpr sf
  simpa using (semialgebraic_of_isClopen_of_hasSemialgebraicCover k (hs.preimage e.symm.continuous)).comp se

namespace IsAlgGerm
open MvPolynomial
variable {ι : Type*} [Fintype ι]
local notation "R" => Polynomial (MvPolynomial ι ℚ)

/-- Evaluate a polynomial in its distinguished variable after specializing its other variables. -/
@[expose] def polynomialValue (p : R) (x : ι → ℂ) (z : ℂ) : ℂ :=
  p.eval₂ (aeval x).toRingHom z

omit [Fintype ι] in
lemma polynomialValue_eq_aeval (p : R) (x : ι → ℂ) (z : ℂ) :
    polynomialValue p x z =
      aeval (fun i => i.elim z x) ((optionEquivLeft _ _).symm p) := by
  rw [← eval₂_option, AlgEquiv.apply_symm_apply]; rfl

private lemma analyticAt_polynomialValue (p : R) (u : (ι → ℂ) × ℂ) :
    AnalyticAt ℂ (fun v => polynomialValue p v.1 v.2) u := by
  simp_rw [polynomialValue_eq_aeval]
  apply AnalyticAt.aeval_mvPolynomial
  rintro (_ | i)
  · exact analyticAt_snd
  · exact (NashAt.eval i).analyticAt.comp analyticAt_fst

omit [Fintype ι] in
private lemma polynomialValue_semialgebraic (p : R) :
    SA ∅ (fun v : (ι → ℂ) × ℂ => polynomialValue p v.1 v.2) := by
  simp_rw [polynomialValue_eq_aeval]
  have he : SA ∅ (fun x : (ι → ℂ) × ℂ => fun i : Option ι => i.elim x.2 x.1) := by
    apply SA.pi
    rintro (_ | i)
    · exact SA.self.snd
    · exact SA.self.fst.app i
  sadef

private lemma continuous_polynomialValue (p : R) {X : Type*} [TopologicalSpace X]
    {x : X → ι → ℂ} {a : X → ℂ} (hx : Continuous x) (ha : Continuous a) :
    Continuous (fun t => polynomialValue p (x t) (a t)) :=
  (continuous_iff_continuousAt.mpr fun u => (analyticAt_polynomialValue p u).continuousAt).comp
    (hx.prodMk ha)

open Polynomial in
/-- A continuous divided difference for two root coordinates equals the
specialized derivative where the coordinates agree. -/
lemma exists_continuous_dividedDifference {X : Type*} [TopologicalSpace X]
    {x : X → ι → ℂ} {a b : X → ℂ}
    (hx : Continuous x) (ha : Continuous a) (hb : Continuous b) (p : R) :
    ∃ d : X → ℂ, Continuous d ∧
      (∀ t, polynomialValue p (x t) (a t) - polynomialValue p (x t) (b t) = (a t - b t) * d t) ∧
      (∀ t, a t = b t → d t = polynomialValue (derivative p) (x t) (b t)) := by
  induction p using Polynomial.induction_on with
  | C => exact ⟨_, continuous_const (y := 0), by simp [polynomialValue]⟩
  | add p q ih jh =>
    obtain ⟨d, cd, fd, ed⟩ := ih
    obtain ⟨e, ce, fe, ee⟩ := jh
    refine ⟨(fun t => d t + e t), cd.add ce, fun t => ?_, fun t h => ?_⟩
    · simp only [polynomialValue, Polynomial.eval₂_add]
      unfold polynomialValue at fd fe
      linear_combination fd t + fe t
    · simp only [ed t h, ee t h]
      simp [polynomialValue]
  | monomial n c ih =>
    rw [pow_succ, ← mul_assoc]
    generalize Polynomial.C c * Polynomial.X ^ n = p at ih ⊢
    obtain ⟨d, cd, fd, ed⟩ := ih
    refine ⟨(fun t => d t * a t + polynomialValue p (x t) (b t)),
      (cd.mul ha).add (continuous_polynomialValue p hx hb), fun t => ?_, fun t h => ?_⟩
    · simp only [polynomialValue, Polynomial.eval₂_mul, Polynomial.eval₂_X]
      unfold polynomialValue at fd
      linear_combination a t * fd t
    · simp only [ed t h, h]
      simp [polynomialValue, derivative_mul]

private lemma isClopen_eq_of_simpleRoots {X : Type*} [TopologicalSpace X]
    {x : X → ι → ℂ} {a b : X → ℂ}
    (hx : Continuous x) (ha : Continuous a) (hb : Continuous b)
    (p : R)
    (ea : ∀ t, polynomialValue p (x t) (a t) = 0)
    (eb : ∀ t, polynomialValue p (x t) (b t) = 0)
    (simplicity : ∀ t, polynomialValue (Polynomial.derivative p) (x t) (b t) ≠ 0) :
    IsClopen {t | a t = b t} := by
  obtain ⟨d, cd, fd, ed⟩ := exists_continuous_dividedDifference hx ha hb p
  refine ⟨isClosed_eq ha hb, ?_⟩
  have eq : {t | a t = b t} = {t | d t ≠ 0} := by
    ext t
    simp only [mem_ofPred_eq]
    constructor
    · intro h
      rw [ed t h]
      exact simplicity t
    · intro h
      have ht := fd t
      rw [ea, eb, sub_self] at ht
      exact sub_eq_zero.mp ((mul_eq_zero.mp ht.symm).resolve_right h)
  rw [eq]
  exact isOpen_ne_fun cd continuous_const

variable [SA.QE] {f : (ι → ℂ) → ℂ} {U : Set (ι → ℂ)}

private lemma semialgebraic_simpleRootGraph (sU : SA ∅ (fun y => y ∈ U)) (cf : ContinuousOn f U)
    (p : R) (e : ∀ y ∈ U, polynomialValue p y (f y) = 0) :
    SA ∅ (fun t : (ι → ℂ) × ℂ =>
      t.1 ∈ U ∧ f t.1 = t.2 ∧ polynomialValue (Polynomial.derivative p) t.1 t.2 ≠ 0) := by
  let P (t : (ι → ℂ) × ℂ) :=
    t.1 ∈ U ∧ polynomialValue p t.1 t.2 = 0 ∧ polynomialValue (Polynomial.derivative p) t.1 t.2 ≠ 0
  have sP : SA ∅ P :=
    (sU.comp SA.self.fst).and
      (((polynomialValue_semialgebraic p).eq .zero).and ((polynomialValue_semialgebraic _).eq .zero).not)
  have := SASpace.subtype sP
  have cx : Continuous (fun t : Subtype P => t.val.1) := by fun_prop
  have ca : Continuous (fun t : Subtype P => f t.val.1) :=
    cf.comp_continuous cx (fun t => t.property.1)
  have cb : Continuous (fun t : Subtype P => t.val.2) := by fun_prop
  have cl := isClopen_eq_of_simpleRoots cx ca cb p
    (fun t => e _ t.property.1) (fun t => t.property.2.1) (fun t => t.property.2.2)
  obtain ⟨q, sq, eq⟩ := (semialgebraic_of_isClopen ∅ cl).extend_pred
  refine (sP.and sq).congr' fun t => ?_
  have eq' (ht : P t) : f t.1 = t.2 ↔ q t := eq ⟨t, ht⟩
  refine ⟨fun ⟨ht, hq⟩ => ⟨ht.1, (eq' ht).mpr hq, ht.2.2⟩, ?_⟩
  rintro ⟨hu, he, hd⟩
  have ht : P t := ⟨hu, by rw [← he]; exact e _ hu, hd⟩
  exact ⟨ht, (eq' ht).mp he⟩

lemma nashAt {x : ι → ℂ} (hf : IsAlgGerm x f) : NashAt x f := by
  obtain ⟨p, -, ef, ns⟩ := hf.exists_polynomial_frequently_simple
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp (hf.1.eventually_analyticAt.and ef)
  have ball := Metric.ball_mem_nhds x hr
  obtain ⟨U, hx, hU, oU, sU⟩ := SA.exists_open ∅ ball
  have an : AnalyticOnNhd ℂ f (Metric.ball x r) := fun _ hy => (h hy).1
  let d := polynomialValue (Polynomial.derivative p)
  have ds : AnalyticOnNhd ℂ (fun y => d y (f y)) (Metric.ball x r) :=
    fun y hy => (analyticAt_polynomialValue _ _).comp (analyticAt_id.prod (an y hy))
  let G := {t : (ι → ℂ) × ℂ | t.1 ∈ U ∧ f t.1 = t.2 ∧ d t.1 t.2 ≠ 0}
  have sG : SA ∅ (fun t => t ∈ G) :=
    semialgebraic_simpleRootGraph sU (an.continuousOn.mono hU) p (fun _ hy => (h (hU hy)).2)
  refine NashAt.of_graph hf.1 (fun y z => (y, z) ∈ closure G) ?_ ?_
  · simp only [Metric.mem_closure_iff]
    sadef
  filter_upwards [oU.mem_nhds hx] with y hy z
  have cf := (an _ (hU hy)).continuousAt
  rw [mem_closure_iff_frequently]
  constructor
  · intro hG
    have fst : Tendsto Prod.fst (𝓝 (y, z)) (𝓝 y) := continuousAt_fst
    have snd : Tendsto Prod.snd (𝓝 (y, z)) (𝓝 z) := continuousAt_snd
    exact tendsto_nhds_unique_of_frequently_eq
      (cf.tendsto.comp fst) snd (hG.mono fun _ hg => hg.2.1)
  · rintro rfl
    refine Frequently.filter_mono ?_ (continuousAt_id.prodMk cf)
    rw [frequently_map]
    have ny : ∃ᶠ w in 𝓝 y, d w (f w) ≠ 0 := by
      intro eq
      have eqOn := ds.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball x r).isPreconnected (hU hy)
        (eq.mono fun _ hw => not_not.mp hw)
      exact ns ((eventually_mem_set.mpr ball).mono fun _ hw => not_not.mpr (eqOn hw))
    exact (ny.and_eventually (oU.mem_nhds hy)).mono fun _ hw => ⟨hw.2, rfl, hw.1⟩

end IsAlgGerm

end OAI.Analysis.Nash
