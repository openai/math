module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobTotal

/-!
# Square-summable envelopes

`SqEnvelope u A`: a simple ℓ² bookkeeping API parallel to
`SumBd`. See `Products.Conv` for Cauchy–Schwarz applied repeatedly to
multilinear Fourier convolution, and `Products.Analysis` for its
use to sum dyadic decompositions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

@[expose] public section
noncomputable section

/-- A nonnegative square-summable envelope, with a bound. -/
structure SqEnvelope {ι : Type*} (u : ι → ℝ) (A : ℝ) : Prop where
  nonneg : 0 ≤ A
  ge (i : ι) : 0 ≤ u i
  bound (t : Finset ι) : ∑ i ∈ t, u i ^ 2 ≤ A ^ 2

namespace SqEnvelope

section

variable {ι κ : Type*} {u v : ι → ℝ} {A B : ℝ}

theorem each (hu : SqEnvelope u A) (i : ι) : u i ≤ A :=
  le_of_sq_le_sq (by simpa using hu.bound {i}) hu.nonneg

theorem mono (hu : SqEnvelope u A) (h : A ≤ B) : SqEnvelope u B :=
  ⟨hu.nonneg.trans h, hu.ge, fun t =>
    (hu.bound t).trans (pow_le_pow_left₀ hu.nonneg h _)⟩

theorem major (hu : SqEnvelope u A) (hv : ∀ i, 0 ≤ v i) (h : ∀ i, v i ≤ u i) :
    SqEnvelope v A :=
  ⟨hu.nonneg, hv, fun t =>
    le_trans (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (hv i) (h i) _) (hu.bound t)⟩

theorem summable (hu : SqEnvelope u A) : Summable fun i => u i ^ 2 :=
  summable_of_sum_le (fun _ => sq_nonneg _) hu.bound

theorem tsum (hu : SqEnvelope u A) : ∑' i, u i ^ 2 ≤ A ^ 2 :=
  hu.summable.tsum_le_of_sum_le hu.bound

theorem of_summable (hu : ∀ i, 0 ≤ u i) (h : Summable fun i => u i ^ 2) :
    SqEnvelope u (√(∑' i, u i ^ 2)) := by
  refine ⟨Real.sqrt_nonneg _, hu, fun t => ?_⟩
  rw [Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)]
  exact h.sum_le_tsum _ (fun _ _ => sq_nonneg _)

theorem sum_mul (hu : SqEnvelope u A) (hv : SqEnvelope v B) (t : Finset ι) :
    ∑ i ∈ t, u i * v i ≤ A * B := by
  apply le_of_sq_le_sq _ (mul_nonneg hu.nonneg hv.nonneg)
  rw [mul_pow]
  exact (t.sum_mul_sq_le_sq_mul_sq u v).trans
    (mul_le_mul (hu.bound t) (hv.bound t)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))

theorem sumBd_mul (hu : SqEnvelope u A) (hv : SqEnvelope v B) :
    SumBd (fun i => u i * v i) (A * B) := by
  intro t
  simpa only [Real.norm_of_nonneg (mul_nonneg (hu.ge _) (hv.ge _))] using hu.sum_mul hv t

theorem comp (hu : SqEnvelope u A) {p : κ → ι} (hp : Function.Injective p) :
    SqEnvelope (fun i => u (p i)) A := by
  classical
  exact ⟨hu.nonneg, fun _ => hu.ge _, fun t => by
    simpa only [Finset.sum_image hp.injOn] using hu.bound (t.image p)⟩

theorem bind (hu : SqEnvelope u A) {w : ι × κ → ℝ}
    (hw : ∀ i, SqEnvelope (fun j => w (i, j)) (u i)) : SqEnvelope w A := by
  classical
  refine ⟨hu.nonneg, fun p => (hw p.1).ge p.2, fun t => ?_⟩
  apply (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_product
    (fun _ _ _ => sq_nonneg _)).trans
  rw [Finset.sum_product]
  exact (Finset.sum_le_sum fun i _ => (hw i).bound _).trans (hu.bound _)

theorem const_mul (hu : SqEnvelope u A) (hB : 0 ≤ B) :
    SqEnvelope (fun i => B * u i) (B * A) := by
  refine ⟨mul_nonneg hB hu.nonneg, fun _ => mul_nonneg hB (hu.ge _), fun t => ?_⟩
  simp only [mul_pow, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hu.bound t) (sq_nonneg _)

theorem mul_const (hu : SqEnvelope u A) (hB : 0 ≤ B) :
    SqEnvelope (fun i => u i * B) (A * B) := by
  simpa only [mul_comm B] using hu.const_mul hB

theorem prod (hu : SqEnvelope u A) {w : κ → ℝ} (hw : SqEnvelope w B) :
    SqEnvelope (fun p : ι × κ => u p.1 * w p.2) (A * B) :=
  (hu.mul_const hw.nonneg).bind fun i => hw.const_mul (hu.ge i)

theorem zero : SqEnvelope (fun _ : ι => (0 : ℝ)) 0 :=
  ⟨le_rfl, fun _ => le_rfl, fun _ => by simp⟩

theorem add (hu : SqEnvelope u A) (hv : SqEnvelope v B) :
    SqEnvelope (fun i => u i + v i) (A + B) := by
  refine ⟨add_nonneg hu.nonneg hv.nonneg, fun _ => add_nonneg (hu.ge _) (hv.ge _), fun t => ?_⟩
  simp only [add_sq, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  exact add_le_add (add_le_add (hu.bound t)
    (mul_le_mul_of_nonneg_left (hu.sum_mul hv t) zero_le_two)) (hv.bound t)

theorem sum {w : κ → ι → ℝ} {a : κ → ℝ} (t : Finset κ)
    (hw : ∀ i ∈ t, SqEnvelope (w i) (a i)) :
    SqEnvelope (fun j => ∑ i ∈ t, w i j) (∑ i ∈ t, a i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero (ι := ι))
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hw i (Finset.mem_insert_self ..)).add
      (ih fun j hj => hw j (Finset.mem_insert_of_mem hj))

end

variable {ι κ : Type*} {w : ι × κ → ℝ} {A : ℝ}

/-- Converse of `bind`. -/
theorem unbind (hw : SqEnvelope w A) :
    ∃ u, SqEnvelope u A ∧ ∀ i, SqEnvelope (fun j => w (i, j)) (u i) := by
  have hr (i : ι) : SqEnvelope (fun j => w (i, j)) A :=
    hw.comp (p := fun j => (i, j)) (fun _ _ h => (Prod.mk.inj h).2)
  let q (i : ι) := ∑' j, w (i, j) ^ 2
  refine ⟨fun i => √(q i), ⟨hw.nonneg, fun _ => Real.sqrt_nonneg _, fun s => ?_⟩,
    fun i => of_summable (hr i).ge (hr i).summable⟩
  have hq (i : ι) : 0 ≤ q i := tsum_nonneg fun _ => sq_nonneg _
  simp_rw [Real.sq_sqrt (hq _)]
  calc
    _ ≤ ∑' i, q i := hw.summable.prod.sum_le_tsum s (fun i _ => hq i)
    _ = ∑' p, w p ^ 2 := hw.summable.tsum_prod.symm
    _ ≤ _ := hw.tsum

/-- Exchange rows and columns of nested envelopes. -/
theorem swap {u : ι → ℝ} (hu : SqEnvelope u A) (f : ι → κ → ℝ)
    (hf : ∀ i, SqEnvelope (f i) (u i)) :
    ∃ v, SqEnvelope v A ∧ ∀ j, SqEnvelope (fun i => f i j) (v j) :=
  ((hu.bind (w := Function.uncurry f) hf).comp Prod.swap_injective).unbind

end SqEnvelope

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
