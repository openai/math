module

public import OAI.AlgebraicGeometry.Resolution.Simultaneous.OrbitCutoff.Tensor
public import OAI.AlgebraicGeometry.Resolution.Simultaneous.FormalMotion.Cutoff
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# Realizing a window by algebraic power series

For each letter slot we adjoin one variable. Algebraicity of the motion ensures
that the resulting series is algebraic over the polynomial ring in that variable.
Thus the length of the window bounds the transcendence degree of the algebra
through which we detect all word coefficients.
-/

open OAI.RingTheory

namespace OAI.AlgebraicGeometry.Resolution.Simultaneous.OrbitCutoff

open FormalMotion

noncomputable section
universe u

open PowerSeries
open scoped Polynomial
open TensorProduct

variable {k K ι R : Type u} [Field k] [Field K] [Algebra k K] {A : Subalgebra k K}
  [CommRing R] [IsDomain R] [Algebra k R] [Algebra K R] [IsScalarTower k K R]

/-- Polynomial subring. -/
private def polynomials (R : Type u) [CommRing R] : Subalgebra R R⟦X⟧ :=
  (Polynomial.coeToPowerSeries.algHom R).range

/-- Ring of algebraic series. -/
private def algebraic (R : Type u) [CommRing R] [IsDomain R] :
    Subalgebra (polynomials R) R⟦X⟧ :=
  Subalgebra.algebraicClosure _ _

private lemma trdeg_algebraic :
    Algebra.trdeg K (algebraic R) ≤ Algebra.trdeg K R + 1 := by
  have : FaithfulSMul (polynomials R) (algebraic R) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr fun _ _ h =>
      Subtype.ext (congrArg (algebraic R).val h)
  have : Algebra.IsAlgebraic (polynomials R) (algebraic R) := by
    unfold algebraic
    infer_instance
  rw [← trdeg_add_eq K (polynomials R), trdeg_eq_zero (R := ↥(polynomials R)), add_zero]
  refine le_trans (b := Algebra.trdeg K R[X]) ?_ ?_
  · exact trdeg_le_of_surjective
      ((Polynomial.coeToPowerSeries.algHom (R := R) R).rangeRestrict.restrictScalars K)
      (AlgHom.rangeRestrict_surjective _)
  · rw [← trdeg_add_eq K R, Polynomial.trdeg_of_isDomain]

/-- Evaluate the new letter with coefficients interpreted by the old realization `ρ`. -/
private def step (ρ : K →ₐ[k] R) (s : FormalMotion A) : K →ₐ[k] R⟦X⟧ :=
  (mapAlgHom ρ).comp s.series

omit [Algebra K R] [IsScalarTower k K R] in
private lemma step_mem (ρ : K →ₐ[k] R) (s : FormalMotion A) (hs : s.IsAlgebraic) (x : K) :
    step ρ s x ∈ algebraic R := by
  let B := Algebra.adjoin k {x : K | ∃ N, ∀ j > N, s.taylor j x = 0}
  let P := (polynomials R).restrictScalars k
  -- The letter sends generators, hence all of B, into the polynomial ring.
  have maps : B ≤ P.comap (step ρ s) := by
    apply Algebra.adjoin_le_iff.mpr
    rintro y ⟨N, hN⟩
    refine ⟨trunc (N+1) (step ρ s y), ?_⟩
    ext n
    simp [coeff_trunc]
    intro hn
    simp [step, mapAlgHom_apply, ← FormalMotion.taylor_apply, hN n (by omega)]
  -- Algebraicity persists by injectivity on B.
  let f : B →ₐ[k] polynomials R :=
    ((step ρ s).comp B.val).codRestrict P fun y => maps y.property
  have hx : _root_.IsAlgebraic B x := hs.isAlgebraic x
  exact hx.ringHom_of_comp_eq f (step ρ s)
    (fun _ _ h => Subtype.ext ((step ρ s).injective (congrArg P.val h))) rfl

private def nextRealization (ρ : K →ₐ[k] R) (s : FormalMotion A) (hs : s.IsAlgebraic) :
    K →ₐ[k] algebraic R :=
  (step ρ s).codRestrict ((algebraic R).restrictScalars k) (step_mem ρ s hs)

variable (A) in
/-- Evaluate a tensor by interpreting the right factor according to `ρ`. -/
private def evalTensor (ρ : K →ₐ[k] R) : RelativeTensor A →ₐ[K] R :=
  Algebra.TensorProduct.lift (Algebra.ofId K R) (ρ.comp A.val) (fun _ _ => .all _ _)

omit [IsDomain R] in
private lemma evalTensor_tmul (ρ : K →ₐ[k] R) (a : K) (b : A) :
    evalTensor A ρ (a ⊗ₜ[k] b) = algebraMap K R a * ρ b := by
  rw [evalTensor, Algebra.TensorProduct.lift_tmul]
  rfl

private lemma evalTensor_coeff (ρ : K →ₐ[k] R) (σ : ι → FormalMotion A) (i : ι)
    (h : (σ i).IsAlgebraic) (j : ℕ) (t : RelativeTensor A) :
    PowerSeries.coeff j (evalTensor A (R := algebraic R) (nextRealization ρ (σ i) h) t).val =
      evalTensor A ρ (taylorRight σ (.single i j) t) := by
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => simp [ha, hb]
  | tmul a b =>
    rw [taylorRight_tmul_single, evalTensor_tmul, evalTensor_tmul]
    have hc : (algebraMap K (algebraic R) a).val = C (algebraMap K R a) :=
      (IsScalarTower.algebraMap_apply K (algebraic R) R⟦X⟧ a).symm.trans
        PowerSeries.algebraMap_apply
    change PowerSeries.coeff j ((algebraMap K (algebraic R) a).val * step ρ (σ i) b) =
      algebraMap K R a * ρ ((σ i).taylor j b)
    rw [hc]
    simp [step, mapAlgHom_apply, FormalMotion.taylor_apply]

private lemma realize (σ : ι → FormalMotion A) (hp : ∀ i, (σ i).IsAlgebraic) (W : List ι) :
    ∃ (R : Type u) (_ : CommRing R) (_ : IsDomain R)
      (_ : Algebra k R) (_ : Algebra K R) (_ : IsScalarTower k K R) (ρ : K →ₐ[k] R),
      Algebra.trdeg K R ≤ W.length ∧
        ∀ t, evalTensor A ρ t = 0 → ∀ w, FitsWindow W w → coeff σ w t = 0 := by
  induction W with
  | nil =>
    refine ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      AlgHom.id k K, by simp [trdeg_eq_zero], ?_⟩
    intro t ht w hw
    cases hw
    rw [coeff_nil]
    exact ht
  | cons i W ih =>
    obtain ⟨S, _, _, _, _, _, ρ, htd, h⟩ := ih
    refine ⟨algebraic S, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      nextRealization ρ (σ i) (hp _), ?_, ?_⟩
    · rw [List.length_cons, Nat.cast_add, Nat.cast_one]
      exact trdeg_algebraic.trans (add_le_add htd le_rfl)
    · intro t ht w hw
      cases hw with
      | post hw i j =>
        rw [Word.post, coeff_append]
        apply h _ _ _ hw
        rw [← evalTensor_coeff ρ σ i (hp _), ht]
        exact map_zero _

/-- All coefficients in `W` vanish on the kernel of a homomorphism to a
`K`-algebra of transcendence degree at most `W.length`. -/
public theorem exists_window_realization (σ : ι → FormalMotion A)
    (hp : ∀ i, (σ i).IsAlgebraic) (W : List ι) :
    ∃ (R : Type u) (_ : CommRing R) (_ : Algebra K R) (ψ : RelativeTensor A →ₐ[K] R),
      Algebra.trdeg K R ≤ W.length ∧ (∀ t, ψ t = 0 → ∀ w, FitsWindow W w → coeff σ w t = 0) := by
  obtain ⟨R, _, _, _, _, _, ρ, htd, h⟩ := realize σ hp W
  exact ⟨R, _, _, evalTensor A ρ, htd, h⟩

end

end OAI.AlgebraicGeometry.Resolution.Simultaneous.OrbitCutoff
