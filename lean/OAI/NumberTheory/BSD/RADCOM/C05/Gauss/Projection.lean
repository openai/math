module

public import OAI.NumberTheory.BSD.RADCOM.C05.Gauss.Rotation

/-!
# Replacing a unit projection by an independent Gaussian
-/

noncomputable section
open MeasureTheory Filter
open scoped BigOperators ENNReal NNReal RealInnerProductSpace
open Topology
open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.BSD.RADCOM.Gauss

namespace OAI.NumberTheory.BSD.RADCOM.Gauss
public section

variable {ι : Type*} [Fintype ι]

section

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

@[expose] def replaceProj (p : ι → ℝ) (x : ι → E) (z : E) : ι → E :=
  fun i ↦ x i + p i • (z - ∑ j, p j • x j)

theorem mix_replaceProj {p : ι → ℝ} (hp : p ⬝ᵥ p = 1) (x : ι → E) (z : E) :
    ∑ i, p i • replaceProj p x z i = z := by
  unfold replaceProj
  simp only [smul_add, Finset.sum_add_distrib, smul_smul, ← Finset.sum_smul]
  rw [show ∑ i, p i * p i = 1 from hp, one_smul]; abel

private def along (p : ι → ℝ) : E →ₗ[ℝ] (ι → E) where
  toFun z := fun i ↦ p i • z
  map_add' := by intros; ext; simp [smul_add]
  map_smul' := by intros; ext; simp only [Pi.smul_apply, RingHom.id_apply]; module

private def replaceLin (p : ι → ℝ) : (ι → E) × E →ₗ[ℝ] (ι → E) where
  toFun x := replaceProj p x.1 x.2
  map_add' := by
    intros; ext; simp only [replaceProj, Prod.fst_add, Prod.snd_add, Pi.add_apply,
      smul_add, Finset.sum_add_distrib]; module
  map_smul' a x := by
    ext; simp only [replaceProj, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, RingHom.id_apply,
      smul_comm _ a, ← Finset.smul_sum]; module

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Std E] [Centered (gauss E)]

private theorem cov_coord (p : ι → ℝ) (A B : E →ₗ[ℝ] ℝ) (i : ι) :
    avg (gauss (ι → E)) (fun x ↦ B (x i) * A (∑ j, p j • x j)) =
      avg (gauss E) (fun z ↦ B (p i • z) * A z) := by
  classical
  have h := mix_cov (Pi.single i 1) p B A
  simpa [Pi.single_apply, dotProduct, ite_smul, mul_assoc, avg_const_mul] using h

private theorem cov_along (p : ι → ℝ) (A : E →ₗ[ℝ] ℝ) (L : (ι → E) →ₗ[ℝ] ℝ) :
    avg (gauss (ι → E)) (fun x ↦ L x * A (∑ j, p j • x j)) =
      avg (gauss E) (fun z ↦ L (along p z) * A z) := by
  classical
  let B (i) := L.comp (LinearMap.single ℝ (fun _ : ι ↦ E) i)
  have h (x) : L x = ∑ i, B i (x i) := by
    simp [B, ← map_sum]
    congr; ext; simp [Pi.single_apply]
  simp only [h, Finset.sum_mul, avg_sum]
  exact Finset.sum_congr rfl fun i _ ↦ cov_coord p A (B i) i

theorem preserving_replaceProj {p : ι → ℝ} (hp : p ⬝ᵥ p = 1) :
    MeasurePreserving (fun x ↦ replaceProj p x.1 x.2)
      (gauss ((ι → E) × E)) (gauss (ι → E)) := by
  refine preserving (replaceLin (E := E) p) ?_; intro L
  change avg (gauss ((ι → E) × E)) (fun x ↦ (L.comp (replaceLin p)) x ^ 2) = _
  let A := L.comp (along p)
  have h (x z) : (L.comp (replaceLin p)) (x,z) = L x + A (z - ∑ j, p j • x j) :=
    map_add L x _
  have h1 (x) : (L.comp (replaceLin p)) (x,0)^2 =
      L x ^ 2 + A (∑ j, p j • x j)^2 - 2 * (L x * A (∑ j, p j • x j)) := by
    rw [h, zero_sub, map_neg]; ring
  have h2 (z) : (L.comp (replaceLin p)) (0,z)^2 = A z ^ 2 := by rw [h]; simp
  rw [prod_variance, avg_congr h1, avg_congr h2, avg_sub, avg_add, avg_const_mul,
    mix_variance p A, cov_along p A L, hp]
  simp only [show (fun z ↦ L (along p z) * A z) = (fun z ↦ A z ^ 2) by simp [A,sq],
    Real.sqrt_one, one_smul]
  ring

end
end OAI.NumberTheory.BSD.RADCOM.Gauss
