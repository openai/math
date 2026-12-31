module

public import OAI.MeasureTheory.Langlands.PeriodicIntegration
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Fourier uniqueness on a period

We state it with hypotheses on a family of test functions closed under
multiplication and conjugation and separating cosets.
-/

@[expose] public section
namespace OAI.MeasureTheory.Langlands

open _root_.MeasureTheory Filter
open scoped ComplexConjugate

/-- Density by the Stone-Weierstrass theorem. Compare
`Mathlib.Analysis.Fourier.AddCircle`, `span_fourier_closure_eq_top`. -/
theorem stone_dense {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (S : Set C(X, ℂ)) (ho : 1 ∈ S) (hm : ∀ f ∈ S, ∀ g ∈ S, f * g ∈ S)
    (hs : ∀ f ∈ S, star f ∈ S) (he : ∀ x y, x ≠ y → ∃ f ∈ S, f x ≠ f y) :
    Dense (Submodule.span ℂ S : Set C(X, ℂ)) := by
  let A : StarSubalgebra ℂ C(X, ℂ) :=
    { Algebra.adjoin ℂ S with
      star_mem' := by
        change Algebra.adjoin ℂ S ≤ star (Algebra.adjoin ℂ S)
        exact Algebra.adjoin_le (fun f hf => Algebra.subset_adjoin (hs f hf)) }
  have e : A.toSubalgebra.toSubmodule = Submodule.span ℂ S := by
    apply Algebra.adjoin_eq_span_of_subset
    refine Set.Subset.trans ?_ Submodule.subset_span
    intro x hx
    exact Submonoid.closure_induction (fun _ => id) ho
      (fun f g _ _ hf hg => hm f hf g hg) hx
  rw [← e]
  intro x
  change x ∈ A.topologicalClosure
  rw [ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints]
  · trivial
  · intro x y hxy
    obtain ⟨f,hf,hne⟩ := he x y hxy
    exact ⟨_, ⟨f,Algebra.subset_adjoin hf,rfl⟩, hne⟩

namespace IsPeriod

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] {Γ : Subgroup G} {μ : Measure G}

theorem definite (h : IsPeriod Γ μ) {f : G → ℂ} (hc : Continuous f)
    (hp : LeftPeriodic Γ f) (hz : ∫ x, f x * conj (f x) ∂μ = 0) :
    ∀ x, f x = 0 := by
  have := h.prob
  let g x := f x * conj (f x)
  have hgc : Continuous g := hc.mul hc.star
  have hgp : LeftPeriodic Γ g := fun γ hγ x => congrArg (fun z => z * conj z) (hp γ hγ x)
  have ae (y : G) : ∀ᵐ x ∂μ, f (x * y) = 0 := by
    have hi : Integrable (fun x => g (x*y)) μ :=
      h.integrable (hgc.comp (continuous_id.mul continuous_const)) (hgp.mul_right y)
    have hz' : ∫ x, (g (x*y)).re ∂μ = 0 := by
      refine (integral_re hi).trans ?_
      rw [h.invariant hgc hgp]
      simp [g, hz]
    have hn : 0 ≤ fun x => (g (x*y)).re := fun x => by simp [g, Complex.mul_conj, Complex.normSq_nonneg]
    filter_upwards [(integral_eq_zero_iff_of_nonneg hn hi.re).mp hz'] with x hx
    simpa [g, Complex.mul_conj] using hx
  intro z
  by_contra hne
  obtain ⟨K,hK,hr⟩ := h.reps
  let U (y : G) : Set G := {x | f (x*y) ≠ 0}
  have ho y : IsOpen (U y) :=
    isOpen_ne_fun (hc.comp (continuous_id.mul continuous_const)) continuous_const
  have hU : K ⊆ ⋃ y, U y := fun x _ => Set.mem_iUnion.mpr ⟨x⁻¹*z,by simpa [U]⟩
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover U ho hU
  obtain ⟨x,hx⟩ := ((eventually_all_finset s).mpr (fun y _ => ae y)).exists
  obtain ⟨γ,hγ,hx'⟩ := hr x
  obtain ⟨y,hy,hne'⟩ := Set.mem_iUnion₂.mp (hs hx')
  apply hne'
  rw [mul_assoc, hp γ hγ, hx y hy]

theorem fourier_zero (h : IsPeriod Γ μ)
    {ι : Type*} (χ : ι → G → ℂ)
    (hc : ∀ i, Continuous (χ i)) (hp : ∀ i, LeftPeriodic Γ (χ i))
    (ho : ∃ i, ∀ x, χ i x = 1)
    (hm : ∀ i j, ∃ k, ∀ x, χ k x = χ i x * χ j x)
    (hs : ∀ i, ∃ j, ∀ x, χ j x = conj (χ i x))
    (he : ∀ x y, (∀ i, χ i x = χ i y) → x * y⁻¹ ∈ Γ)
    {f : G → ℂ} (hf : Continuous f) (hf' : LeftPeriodic Γ f)
    (hz : ∀ i, ∫ x, f x * χ i x ∂μ = 0) :
    ∀ x, f x = 0 := by
  -- Work on the compact space of cosets.
  let q (x : G) : G ⧸ Γ := ↑(x⁻¹)
  have hq : Topology.IsQuotientMap q :=
    (QuotientGroup.isQuotientMap_mk Γ).comp (Homeomorph.inv G).isQuotientMap
  have qe {x y} : q x = q y ↔ x * y⁻¹ ∈ Γ := by unfold q; rw [QuotientGroup.eq, inv_inv]
  have qp : LeftPeriodic Γ q := fun γ hγ x => qe.mpr (by simpa)
  have : CompactSpace (G ⧸ Γ) := by
    obtain ⟨K,hK,hr⟩ := h.reps
    have heq : q '' K = Set.univ := by
      refine Set.eq_univ_of_forall fun y => ?_
      obtain ⟨x,rfl⟩ := hq.surjective y
      obtain ⟨γ,hγ,hx⟩ := hr x
      exact ⟨_,hx,qp γ hγ x⟩
    exact ⟨heq ▸ hK.image hq.continuous⟩
  have lift {g : G → ℂ} (hg : Continuous g) (hg' : LeftPeriodic Γ g) :
      ∃ φ : C(G ⧸ Γ, ℂ), ∀ x, φ (q x) = g x := by
    have through : Function.FactorsThrough g q := by
      intro x y e
      simpa using hg' _ (qe.mp e) y
    let φ := Function.extend q g 0
    have eq : φ ∘ q = g := funext (through.extend_apply 0)
    exact ⟨⟨φ,hq.continuous_iff.mpr (eq.symm ▸ hg)⟩, through.extend_apply 0⟩
  let S : Set C(G ⧸ Γ, ℂ) := {φ | ∃ i, ∀ x, φ (q x) = χ i x}
  have dense : Dense (Submodule.span ℂ S : Set C(G ⧸ Γ, ℂ)) := by
    apply stone_dense
    · obtain ⟨i,hi⟩ := ho
      exact ⟨i,fun x => (hi x).symm⟩
    · rintro φ ⟨i,e⟩ ψ ⟨j,e'⟩
      obtain ⟨k,hk⟩ := hm i j
      exact ⟨k,fun x => by simp [e,e',hk]⟩
    · rintro φ ⟨i,e⟩
      obtain ⟨j,hj⟩ := hs i
      exact ⟨j,fun x => by simp [e,hj]⟩
    · intro x y hxy
      obtain ⟨x,rfl⟩ := hq.surjective x
      obtain ⟨y,rfl⟩ := hq.surjective y
      obtain ⟨i,hi⟩ := not_forall.mp (mt (he x y) (mt qe.mpr hxy))
      obtain ⟨φ,hφ⟩ := lift (hc i) (hp i)
      exact ⟨φ,⟨i,hφ⟩,by rwa [hφ,hφ]⟩
  -- Vanishing of integrals extends.
  let P (φ : C(G ⧸ Γ, ℂ)) (x : G) := f x * φ (q x)
  have hP φ : LeftPeriodic Γ (P φ) := by
    intro γ hγ x
    unfold P
    rw [hf' γ hγ,qp γ hγ]
  have hi φ : Integrable (P φ) μ :=
    h.integrable (hf.mul (φ.continuous.comp hq.continuous)) (hP φ)
  have cont : Continuous (fun φ => ∫ x, P φ x ∂μ) :=
    h.continuous ((hf.comp continuous_snd).mul
      (continuous_fst.eval (hq.continuous.comp continuous_snd))) hP
  have all (φ) : ∫ x, P φ x ∂μ = 0 := by
    refine closure_minimal ?_ (isClosed_eq cont continuous_const) (dense φ)
    intro ψ hψ
    change ∫ x, P ψ x ∂μ = 0
    induction hψ using Submodule.span_induction with
    | mem ψ hm =>
      obtain ⟨i,hψ⟩ := hm
      simp only [P,hψ,hz]
    | zero => simp [P]
    | add a b _ _ ha hb =>
      have e : ∀ x, P (a+b) x = P a x + P b x := by simp [P,mul_add]
      simp only [e, integral_add (hi a) (hi b), ha,hb,add_zero]
    | smul r a _ ha =>
      have e : ∀ x, P (r • a) x = r * P a x := by simp [P,mul_left_comm]
      simp only [e, integral_const_mul,ha,mul_zero]
  apply h.definite hf hf'
  obtain ⟨g,hg⟩ := lift hf hf'
  simpa [P,hg] using all (star g)

end IsPeriod
end OAI.MeasureTheory.Langlands
