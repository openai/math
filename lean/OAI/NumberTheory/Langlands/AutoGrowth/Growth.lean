module

public import OAI.NumberTheory.Langlands.AutRealization
import OAI.NumberTheory.Langlands.HilbRep.Basic
import OAI.NumberTheory.Langlands.HilbRep.ASmoothBasic
import OAI.NumberTheory.Langlands.AdelicHeight
import OAI.NumberTheory.Langlands.MGL.OpSize
import OAI.NumberTheory.Langlands.LieUnits
import Mathlib.Analysis.Matrix.Normed
import OAI.NumberTheory.Langlands.LocalFieldReal

/-!
# Growth of translates of Sobolev functionals
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.AutoGrowth

open Langlands

open _root_.MeasureTheory Filter Topology
open Langlands.MGL


open Langlands.LieAlg
attribute [local instance 100] LieRing.ofAssociativeRing

/-- Ad-bound via an injection into a finite dimensional algebra. -/
lemma ad_bound {H A : Type} [Group H] [TopologicalSpace H] [IsMatrixLie H]
    [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
    (f : H →ₜ* Aˣ) (hf : Function.Injective f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ g : H, ∀ X, ‖Ad g X‖ ≤
      B * ‖(f g).val‖ * ‖(f g⁻¹).val‖ * ‖X‖ := by
  let L : LieAlg H →ₗ[ℝ] A := (equivUnits A).toLinearEquiv.toLinearMap.comp
    (LieAlg.map f).toLinearMap
  obtain ⟨c, -, h⟩ := L.injective_iff_antilipschitz.mp
    ((equivUnits A).injective.comp (LieAlg.map_injective f hf))
  let T := L.toContinuousLinearMap
  refine ⟨c * ‖T‖, by positivity, fun g X => ?_⟩
  have he : L (Ad g X) = (f g).val * T X * (f g⁻¹).val := by
    change equivUnits A (LieAlg.map f (Ad g X)) = _
    rw [map_Ad, equivUnits_Ad, map_inv]
    rfl

  calc
    _ ≤ c * ‖L (Ad g X)‖ := h.le_mul_norm (map_zero L) _
    _ ≤ c * (‖(f g).val‖ * (‖T‖ * ‖X‖) * ‖(f g⁻¹).val‖) := by
      rw [he]
      refine mul_le_mul_of_nonneg_left ((norm_mul_le ..).trans ?_) c.coe_nonneg
      gcongr
      exact (norm_mul_le ..).trans (mul_le_mul_of_nonneg_left (T.le_opNorm X) (norm_nonneg _))
    _ = _ := by ring

section Pi

variable {ι : Type} {A : ι → Type} [Fintype ι]
    [∀ i, NormedRing (A i)] [∀ i, NormedAlgebra ℝ (A i)] [∀ i, FiniteDimensional ℝ (A i)]
    [IsMatrixLie (∀ i, (A i)ˣ)]

lemma ad_pi : ∃ B : ℝ, 0 ≤ B ∧ ∀ (g : ∀ i, (A i)ˣ) (r : ℝ), 0 ≤ r →
    (∀ i, ‖(g i).val‖ ≤ r) → (∀ i, ‖((g⁻¹) i).val‖ ≤ r) →
    ∀ X, ‖Ad g X‖ ≤ B * r * r * ‖X‖ := by
  have ce (i : ι) : Continuous (fun x : ∀ i, (A i)ˣ => x i) := continuous_apply _
  let f : (∀ i, (A i)ˣ) →ₜ* (∀ i, A i)ˣ := {
    MulEquiv.piUnits.symm.toMonoidHom with
    continuous_toFun := Units.continuous_iff.mpr
      ⟨continuous_pi fun i => Units.continuous_val.comp (ce i),
       continuous_pi fun i => Units.continuous_val.comp (ce i).inv⟩ }

  obtain ⟨B, hB, h⟩ := ad_bound f MulEquiv.piUnits.symm.injective
  refine ⟨B, hB, fun g r hr hg hg' X => (h g X).trans ?_⟩
  gcongr
  · exact (pi_norm_le_iff_of_nonneg hr).mpr hg
  · exact (pi_norm_le_iff_of_nonneg hr).mpr hg'

end Pi

open _root_.NumberField
open scoped Matrix.Norms.Operator

lemma local_bound {n : ℕ} {K : Type} [NontriviallyNormedField K] [LocalFld K]
    (g : MGL n K) : ‖g.val‖ ≤ n * groupSize g := by
  rw [Matrix.linfty_opNorm_def]
  have hi (i : Fin n) : ∑ j, ‖g.val i j‖ ≤ n * groupSize g := by
    calc
      _ ≤ ∑ _ : Fin n, groupSize g := Finset.sum_le_sum (fun j _ => entry_le_groupSize _ _ _)
      _ = _ := by simp
  let C : NNReal := ⟨_, mul_nonneg (Nat.cast_nonneg n) (groupSize_pos g).le⟩
  change _ ≤ (C : ℝ)
  rw [NNReal.coe_le_coe]
  refine Finset.sup_le fun i _ => ?_
  rw [← NNReal.coe_le_coe, NNReal.coe_sum]
  exact hi i

variable (n : ℕ) (F : Type) [Field F] [NumberField F]

local notation "G" => MGL n (Adele F)

public lemma ad_height : ∃ B : ℝ, 1 ≤ B ∧ ∀ (g : G) X,
    ‖Ad (arch g) X‖ ≤ B * height g ^ 2 * ‖X‖ := by
  let (v : InfinitePlace F) := archAlgebra v.Comp
  have (v : InfinitePlace F) : FiniteDimensional ℝ v.Comp :=
    .of_locallyCompactSpace ℝ
  obtain ⟨c, hc, h⟩ := @ad_pi _ (fun v : InfinitePlace F => Matrix (Fin n) (Fin n) v.Comp)
    _ _ _ _ (inferInstanceAs (IsMatrixLie (ArchGL n F)))
  refine ⟨max 1 (c * n ^ 2), le_max_left .., fun g X => ?_⟩
  have hm (g : G) (v : InfinitePlace F) :
      ‖(arch g v).val‖ ≤ n * height g :=
    (local_bound _).trans
      (mul_le_mul_of_nonneg_left (groupSize_le_height g v.toPlace) (Nat.cast_nonneg _))
  have := height_pos g
  calc
    _ ≤ c * (n * height g) * (n * height g) * ‖X‖ :=
      h (arch g) _ (by positivity) (hm g) (by simpa using hm g⁻¹) X
    _ = c * n ^ 2 * height g ^ 2 * ‖X‖ := by ring
    _ ≤ _ := by gcongr; exact le_max_right ..

@[expose] public def PolyLevel : Prop :=
  ∃ (d : ℕ) (B : ℝ), 0 < B ∧ ∀ (g : G) (m : ℕ), 0 < m →
    ∃ m' : ℕ, 0 < m' ∧ (m' : ℝ) ≤ B * height g ^ d * m ∧
      ∀ k ∈ levelK n F m', g⁻¹ * k * g ∈ levelK n F m

public theorem prove (hp : ∀ n F [Field F] [NumberField F] [NeZero n], PolyLevel n F) :
    HaveAutoGrowth := by
  constructor
  intro n F _ _ _ d
  obtain ⟨e, a, ha, h⟩ := hp n F
  obtain ⟨b, hb, had⟩ := ad_height n F
  have hb' : 0 < b := by positivity
  refine ⟨e * d + 2 * d, a ^ d * b ^ d, by positivity, ?_⟩
  intro π hu C hC ℓ hl g m hm v hv
  obtain ⟨m', hm', hmle, hk⟩ := h g m hm
  have hg := one_le_height g
  have hs := π.aSemi_aρ_le d g v
    (one_le_mul_of_one_le_of_one_le hb (one_le_pow₀ (n := 2) hg))
    (by simpa using had g⁻¹)
  have hv' := apply_nonneg (π.aSemi d) v
  calc
    _ ≤ _ := hl m' hm' _ (π.aρ_mem hk hv)
    _ ≤ C * (a * height g ^ e * m) ^ d *
        (‖π.ρ g‖ * (b * height g ^ 2) ^ d * π.aSemi d v) := by
      have := apply_nonneg (π.aSemi d) (π.aρ g v)
      gcongr

    _ ≤ C * (a * height g ^ e * m) ^ d *
        (1 * (b * height g ^ 2) ^ d * π.aSemi d v) := by
      gcongr
      exact hu.opNorm_le g
    _ = _ := by rw [pow_add, pow_mul, pow_mul]; ring

end OAI.NumberTheory.Langlands.AutoGrowth
