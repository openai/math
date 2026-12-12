module

public import OAI.Analysis.Nash.Theory
public import OAI.NumberTheory.Transcendence.Geo.SA.QE
import OAI.Analysis.Nash.PolynomialRelations
import OAI.Analysis.Nash.ClosestRoot
import OAI.Analysis.Nash.GaloisCompatibility
import OAI.NumberTheory.Transcendence.Fields.Option
import OAI.NumberTheory.Transcendence.Fields.Kaehler
import OAI.NumberTheory.Transcendence.Shared.FieldDerivation
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Algebra.Algebra.Hom.Rat
import OAI.NumberTheory.Transcendence.Eff.QE

/-!
# Algebraicity and parametrization of complex Nash germs

A rational polynomial equation controls Nash germs at algebraically independent tuples. Its
roots give algebraicity and equivariance near the identity automorphism. The analytic
implicit function theorem lifts algebraic values to Nash germs. These lifts give uniqueness
and a chain rule for field derivations. Passing to an independent subtuple gives the
corresponding results for arbitrary tuples.
-/

namespace OAI.Analysis.Nash

open OAI.NumberTheory.Transcendence OAI.Analysis Filter Set Function Topology IntermediateField MvPolynomial

namespace ComplexGerms

variable {ι : Type} {x : ι → ℂ} {z : ℂ}

private theorem relation_iff (hx : AlgebraicIndependent ℚ x) :
    z ∈ aclQ x ↔ ∃ p : MvPolynomial (Option ι) ℚ, p ≠ 0 ∧
      aeval (fun i => i.elim z x) p = 0 := by
  have : z ∈ aclQ x ↔ ¬ AlgebraicIndependent ℚ (fun i : Option ι => i.elim z x) := by
    rw [mem_acl, ai_option_iff, and_iff_right hx, Transcendental, not_not]
  rw [this, algebraicIndependent_iff]
  push Not
  exact exists_congr fun _ => and_comm

private theorem finite_zeros (hx : AlgebraicIndependent ℚ x)
    {p : MvPolynomial (Option ι) ℚ} (hp : p ≠ 0) :
    {z | aeval (fun i => i.elim z x) p = 0}.Finite := by
  let := (aeval (R := ℚ) x).toRingHom.toAlgebra
  let q := optionEquivLeft ℚ ι p
  have hq : q ≠ 0 := by simpa [q] using hp
  have : FaithfulSMul (MvPolynomial ι ℚ) ℂ :=
    (faithfulSMul_iff_algebraMap_injective ..).mpr hx
  refine (q.rootSet_finite ℂ).subset (fun z hz => ?_)
  exact (Polynomial.mem_rootSet_of_ne hq).mpr
    ((IsAlgGerm.eval₂_option x z p).trans hz)

variable [Geo.SA.QE] [Fintype ι] {f g : (ι → ℂ) → ℂ}

private theorem mem_aclQ_of_algebraicIndependent
    (hx : AlgebraicIndependent ℚ x) (hf : NashAt x f) :
    f x ∈ aclQ x :=
  let ⟨_, hp, he⟩ := hf.isAlgGerm.2
  (relation_iff hx).mpr ⟨_, hp, he.self_of_nhds⟩

private theorem eventually_galois_compatible_of_algebraicIndependent
    (hx : AlgebraicIndependent ℚ x) (hf : NashAt x f) :
    ∀ᶠ (σ : ℂ ≃+* ℂ) in galNear (aclQ x), f (σ ∘ x) = σ (f x) := by
  obtain ⟨p, hp, he⟩ := hf.isAlgGerm.2
  have ht := tendsto_galNear_aclQ x
  have sep : ∀ᶠ (σ : ℂ ≃+* ℂ) in galNear (aclQ x),
      ∀ z ∈ {z | aeval (fun i => i.elim z x) p = 0}, f (σ ∘ x) = σ z → f x = z := by
    refine (eventually_all_finite (finite_zeros hx hp)).mpr fun z hz => ?_
    have hm := (relation_iff hx).mpr ⟨p, hp, hz⟩
    by_contra! h
    obtain ⟨_, _, hne⟩ := h.exists
    exact hne (tendsto_nhds_unique_of_frequently_eq (hf.continuousAt.tendsto.comp ht)
      (tendsto_galNear_apply hm) (h.mono fun _ h => h.1))
  filter_upwards [sep, ht.eventually he] with σ hs h
  let z := σ.symm (f (σ ∘ x))
  have ez : f (σ ∘ x) = σ z := (σ.apply_symm_apply _).symm
  refine ez.trans (congrArg σ (hs z ?_ ez).symm)
  have e := comp_aeval_apply (fun i => i.elim (f (σ ∘ x)) (σ ∘ x))
    σ.symm.toRingHom.toRatAlgHom p
  rw [h, map_zero] at e
  convert e.symm using 3
  funext i
  cases i
  · rfl
  exact (σ.symm_apply_apply _).symm

private theorem eventuallyEq_of_eq_at_algebraicIndependent (hx : AlgebraicIndependent ℚ x)
    (hf : NashAt x f) (hg : NashAt x g) (he : f x = g x) :
    f =ᶠ[𝓝 x] g := by
  have c := hf.sub hg
  have e := eventually_galois_compatible_of_algebraicIndependent hx c
  simp_rw [he, sub_self, map_zero] at e
  have h := eq_const_of_countable_galNear hx (c.eventually.mono fun _ => NashAt.continuousAt)
    (countable_singleton 0) e
  simpa only [he, sub_self, EventuallyEq, sub_eq_zero] using h

private theorem exists_nash_of_mem_aclQ_of_algebraicIndependent
    (hx : AlgebraicIndependent ℚ x) (hz : z ∈ aclQ x) :
    ∃ f : (ι → ℂ) → ℂ, NashAt x f ∧ f x = z := by
  let := (aeval (R := ℚ) x).toRingHom.toAlgebra
  obtain ⟨p, hp, he⟩ := (relation_iff hx).mp hz
  obtain ⟨q, ⟨hq, hqz⟩, hmin⟩ := (measure Polynomial.natDegree).wf.has_min
    {q : Polynomial (MvPolynomial ι ℚ) | q ≠ 0 ∧ Polynomial.aeval z q = 0}
    ⟨optionEquivLeft ℚ ι p, by simpa using hp, (IsAlgGerm.eval₂_option x z p).trans he⟩
  have hd := Polynomial.natDegree_pos_of_aeval_root hq hqz (algebraicIndependent_iff.mp hx)
  have hder : Polynomial.aeval z q.derivative ≠ 0 := fun h =>
    hmin _ ⟨Polynomial.derivative_ne_zero.mpr hd.ne', h⟩
      (Polynomial.natDegree_derivative_lt hd.ne')
  obtain ⟨r, rfl⟩ := (optionEquivLeft ℚ ι).surjective q
  let F (v : (ι → ℂ) × ℂ) := aeval (fun i => i.elim v.2 v.1) r
  have hF : AnalyticAt ℂ F (x, z) := by
    refine AnalyticAt.aeval_mvPolynomial ?_ r
    rintro (_ | i)
    · exact analyticAt_snd
    exact (NashAt.eval i).analyticAt.comp analyticAt_fst
  have val t : F (x, t) = Polynomial.aeval t (optionEquivLeft _ _ r) :=
    (IsAlgGerm.eval₂_option x t r).symm
  obtain ⟨ha, he, h, -⟩ := ClosestRoot.analytic_implicit_scalar (a := fun _ => z) hF
    continuousAt_const ((val z).trans hqz) (by
      rw [funext val]
      exact Polynomial.hasDerivAt_aeval ..) hder
  exact ⟨_, IsAlgGerm.nashAt ⟨ha, r, by simpa using hq, h⟩, he⟩

/-- At an independent tuple, directional derivatives of representative
Nash germs define a derivation. -/
private theorem derivation_apply_of_algebraicIndependent (hx : AlgebraicIndependent ℚ x) (hf : NashAt x f)
    (D : Derivation ℚ ℂ ℂ) :
    D (f x) = fderiv ℂ f x (D ∘ x) := by
  choose g hg eg using fun z : aclQ x => exists_nash_of_mem_aclQ_of_algebraicIndependent hx z.property
  let δ (z : aclQ x) := fderiv ℂ (g z) x (D ∘ x)
  have val {z : aclQ x} {f : (ι → ℂ) → ℂ} (hf : NashAt x f) (he : f x = z) :
      δ z = fderiv ℂ f x (D ∘ x) := by
    unfold δ
    rw [(eventuallyEq_of_eq_at_algebraicIndependent hx (hg z) hf ((eg z).trans he.symm)).fderiv_eq]
  let d₀ : aclQ x →+ ℂ :=
    { toFun := δ
      map_zero' := (val .zero rfl).trans (by simp)
      map_add' := fun z w => by
        rw [val ((hg z).add (hg w)) (by rw [eg, eg]; rfl),
          fderiv_fun_add (hg z).differentiableAt (hg w).differentiableAt]
        rfl }
  let d : Derivation ℚ (aclQ x) ℂ :=
    { d₀ with
      map_smul' := map_rat_smul d₀
      map_one_eq_zero' := (val .one rfl).trans (by simp)
      leibniz' := fun z w => by
        change δ _ = _
        rw [val ((hg z).mul (hg w)) (by rw [eg, eg]; rfl),
          fderiv_fun_mul (hg z).differentiableAt (hg w).differentiableAt, eg, eg]
        rfl }
  obtain ⟨D', he⟩ := Fields.extend_derivation (E := ℂ) d
  have eqn {f : (ι → ℂ) → ℂ} (hf : NashAt x f) :
      D' (f x) = fderiv ℂ f x (D ∘ x) :=
    (DFunLike.congr_fun he ⟨f x, mem_aclQ_of_algebraicIndependent hx hf⟩).trans (val hf rfl)
  refine Eq.trans (FieldDerivation.deriv_eq_of_isAlgebraic_adjoin
    (mem_acl.mp (mem_aclQ_of_algebraicIndependent hx hf)) ?_) (eqn hf)
  rintro _ ⟨i, rfl⟩
  rw [eqn (NashAt.eval i), (hasFDerivAt_apply i x).fderiv]
  rfl

/-! ## Arbitrary tuples -/

private theorem exists_nash_of_mem_aclQ (hz : z ∈ aclQ x) :
    ∃ f : (ι → ℂ) → ℂ, NashAt x f ∧ f x = z := by
  obtain ⟨_, p, _, hi, he⟩ := exists_subtuple_ai_fin x
  obtain ⟨f, hf, h⟩ := exists_nash_of_mem_aclQ_of_algebraicIndependent hi (he.symm ▸ hz)
  exact ⟨_, hf.comp_of_eq (NashAt.pi fun i => NashAt.eval (p i)) rfl, h⟩

variable {κ : Type} [Fintype κ]

private theorem exists_nash_interpolation (y : κ → ℂ) (h : ∀ j, y j ∈ aclQ x)
    {n} (p : Fin n → κ) (hp : Injective p) (q : Fin n → ι) (he : ∀ i, y (p i) = x (q i)) :
    ∃ g : (ι → ℂ) → κ → ℂ, NashAt x g ∧ g x = y ∧ ∀ w i, g w (p i) = w (q i) := by
  have ex j : ∃ f : (ι → ℂ) → ℂ, NashAt x f ∧ f x = y j ∧
      ∀ w i, p i = j → f w = w (q i) := by
    by_cases hj : j ∈ range p
    · obtain ⟨i, rfl⟩ := hj
      exact ⟨_, NashAt.eval (q i), (he i).symm, fun w _ e => by rw [hp e]⟩
    obtain ⟨f, hf, e⟩ := exists_nash_of_mem_aclQ (h j)
    exact ⟨_, hf, e, fun _ _ e => (hj ⟨_, e⟩).elim⟩
  choose f hf e e' using ex
  exact ⟨_, NashAt.pi hf, funext e, fun w i => e' _ w i rfl⟩

private theorem mem_aclQ_and_galois_and_derivation (hf : NashAt x f) :
    f x ∈ aclQ x ∧
      (∀ᶠ (σ : ℂ ≃+* ℂ) in galNear (aclQ x), f (σ ∘ x) = σ (f x)) ∧
      ∀ D : Derivation ℚ ℂ ℂ, D (f x) = fderiv ℂ f x (D ∘ x) := by
  obtain ⟨n, p, hp, hi, he⟩ := exists_subtuple_ai_fin x
  obtain ⟨g, hg, eg, -⟩ :=
    exists_nash_interpolation x (fun i => he.symm ▸ apply_mem_aclQ x i) p hp id (fun _ => rfl)
  generalize x ∘ p = y at hi he hg eg
  subst x
  rw [← he]
  refine ⟨mem_aclQ_of_algebraicIndependent hi (hf.comp hg), ?_, fun D => ?_⟩
  · filter_upwards [eventually_galois_compatible_of_algebraicIndependent hi (hf.comp hg), eventually_all.mpr
      (fun i => eventually_galois_compatible_of_algebraicIndependent hi (hg.apply i))] with σ h h'
    rwa [← show g (σ ∘ y) = σ ∘ g y from funext h']
  · have h : D ∘ g y = fderiv ℂ g y (D ∘ y) := by
      funext i
      erw [comp_apply, derivation_apply_of_algebraicIndependent hi (hg.apply i) D,
        ((hasFDerivAt_apply i _).comp y hg.differentiableAt.hasFDerivAt).fderiv]
      rfl
    rw [h, derivation_apply_of_algebraicIndependent hi (hf.comp hg) D,
      fderiv_fun_comp y hf.differentiableAt hg.differentiableAt]
    rfl

open Metric in
private theorem nashAt_of_eventually_mem_aclQ_at_algebraicIndependent (hf : AnalyticAt ℂ f x)
    (h : ∀ᶠ y in 𝓝 x, AlgebraicIndependent ℚ y → f y ∈ aclQ y) :
    NashAt x f := by
  obtain ⟨r, hr, he⟩ := Metric.eventually_nhds_iff.mp (h.and hf.eventually_analyticAt)
  have ha (i : Option ι) : AnalyticOnNhd ℂ (fun y => i.elim (f y) y) (ball x r) := by
    cases i
    · exact fun y hy => (he hy).2
    exact fun _ _ => (NashAt.eval _).analyticAt
  have gen := eventually_generic_residual ℚ isOpen_ball (convex_ball ..).isPreconnected ha
  obtain ⟨y, ⟨hg, hi⟩, hy⟩ := (dense_of_mem_residual
    (gen.and (eventually_algebraicIndependent_residual ℚ ℂ ι))).exists_dist_lt x hr
  rw [dist_comm] at hy
  obtain ⟨p, hp, e⟩ := (relation_iff hi).mp ((he hy).1 hi)
  exact IsAlgGerm.nashAt ⟨hf, p, hp,
    mem_of_superset (ball_mem_nhds x hr) (fun z => hg hy p e z)⟩

end ComplexGerms

open ComplexGerms

public theorem NashTheory.of_quantifierElimination [Geo.SA.QE] : NashTheory where
  mem_aclQ hf := (mem_aclQ_and_galois_and_derivation hf).1
  nashAt_of_mem_aclQ hf h :=
    nashAt_of_eventually_mem_aclQ_at_algebraicIndependent hf (h.mono fun _ hy _ => hy)
  nashAt_of_mem_aclQ_ai := nashAt_of_eventually_mem_aclQ_at_algebraicIndependent
  exists_nash_of_mem := exists_nash_of_mem_aclQ
  eventuallyEq_of_eq hf hg hi := eventuallyEq_of_eq_at_algebraicIndependent hi hf hg
  eventually_galNear hf := (mem_aclQ_and_galois_and_derivation hf).2.1
  derivation_apply hf := (mem_aclQ_and_galois_and_derivation hf).2.2
  exists_nash y := by
    obtain ⟨n, p, hp, hi, he⟩ := exists_subtuple_ai_fin y
    exact ⟨n, p, hp, hi,
      exists_nash_interpolation y (fun i => he.symm ▸ apply_mem_aclQ y i) p hp id (fun _ => rfl)⟩
  exists_extend_nash {_ _} _ _ {x} hx y := by
    obtain ⟨n, p, hp, hi, he⟩ := exists_subtuple_ai_sum hx y
    refine ⟨n, p, hp, hi, exists_nash_interpolation y (fun i => ?_) p hp Sum.inr (fun _ => rfl)⟩
    rw [he]
    exact apply_mem_aclQ (Sum.elim x y) (.inr i)

/-- The theory of complex Nash germs, using quantifier elimination for
semialgebraic sets. -/
public theorem NashTheory.holds : NashTheory :=
  @NashTheory.of_quantifierElimination (@Effective.DNF.assemblyStepQE Effective.EffQE.assemblyStep)

end OAI.Analysis.Nash
