module

public import OAI.NumberTheory.Langlands.BZ.ParabolicBasic
public import OAI.NumberTheory.Langlands.MGL.LocalDefs
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import OAI.NumberTheory.Langlands.Blocks.Iwahori
import OAI.NumberTheory.Langlands.CongruenceBlocks
import OAI.NumberTheory.Langlands.MGL.BasicLemmas
import OAI.NumberTheory.Langlands.ParabolicLemmas
public import OAI.NumberTheory.Langlands.SmRep.AvgDefs
import OAI.NumberTheory.Langlands.SmRep.Unitary
import OAI.NumberTheory.Langlands.SmRep.AvgBasic
import OAI.NumberTheory.Langlands.SmRep.Dual

/-!
# Coefficients on a Jacquet ray

Each Jacquet eigenvalue is realized, up to modulus, as a genuine
exponential coefficient on the positive ray. In particular we get
a bound in the admissible unitarizable case.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

open Topology.Langlands

open MGL
variable {K : Type} [NontriviallyNormedField K] {n : ℕ}

section Ray
variable (a b : ℕ) (h : a + b = n)

/-- Scalar in the left factor. -/
def scalarLeft : Kˣ →* MGL a K × MGL b K :=
  (scalar (Fin a)).prod 1

lemma scalarLeft_apply (y : Kˣ) :
    scalarLeft a b y = (scalar (Fin a) y, 1) := rfl

/-- Two-block fundamental diagonal ray. -/
def ray : Kˣ →* MGL n K :=
  (block₂ a b h).comp (scalarLeft a b)

lemma ray_apply (y : Kˣ) :
    ray a b h y = block₂ a b h (scalarLeft a b y) := rfl

lemma ray_eq_diag (y : Kˣ) :
    ray a b h y = diag (fun i => if (Blocks.bin a b h).idx i then 1 else y) := by
  rw [ray_apply, scalarLeft_apply, block₂_apply,
    (Blocks.bin a b h).diag_eq_block]
  congr 1
  funext k
  cases k
  · rw [pairEquiv_false]
    simp [Function.comp_def, diag_const]
  · rw [pairEquiv_true]
    simp [Function.comp_def, diag_const]

variable [LocalFld K]

lemma deltaHalf_scalarLeft (y : Kˣ) :
    deltaHalf (scalarLeft a b y) =
      LocalChar.normPow K (b / 2 : ℂ) y ^ a := by
  rw [scalarLeft_apply, deltaHalf_apply]
  simp only [Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin, map_pow,
    map_one, mul_one]

lemma norm_deltaHalf_scalarLeft (y : Kˣ) :
    ‖(deltaHalf (scalarLeft a b y) : ℂ)‖ =
      (modulus K y : ℝ) ^ ((a : ℝ) * b / 2) := by
  rw [deltaHalf_scalarLeft, Units.val_pow_eq_pow_val, norm_pow, LocalChar.norm_normPow]
  rw [show (a : ℝ) * b / 2 = (b / 2 : ℂ).re * a by simp; ring,
    Real.rpow_mul_natCast (LocalChar.modulus_pos K y).le]

variable [IsUltrametricDist K]

lemma ray_contract_lower {m : ℕ} {y : Kˣ} (hy : ‖(y : K)‖ ≤ 1) {p : MGL n K}
    (hp : p ∈ (Blocks.bin a b h).lower K) (hm : p ∈ congrK n K m) :
    (ray a b h y)⁻¹ * p * ray a b h y ∈ congrK n K m := by
  set d : Fin n → Kˣ := fun i => if (Blocks.bin a b h).idx i then 1 else y
  suffices H : diag d⁻¹ * p * (diag d⁻¹)⁻¹ ∈ congrK n K m by
    simpa only [ray_eq_diag, map_inv, inv_inv] using H
  apply (Blocks.bin a b h).contract_lower hp hm
  intro i j hij
  simp only [Pi.inv_apply, Units.val_inv_eq_inv_val, norm_inv]
  rw [← one_div, ← one_div]
  exact one_div_le_one_div_of_le (norm_pos_iff.mpr (d j).ne_zero) (by
    dsimp [d]; revert hij
    cases (Blocks.bin a b h).idx i <;> cases (Blocks.bin a b h).idx j <;> simp [hy])

end Ray

section

variable [LocalFld K] [IsUltrametricDist K] (a b : ℕ) (h : a + b = n) (π : SmRep (MGL n K))

/-- Projecting a positive translate to a congruence level does not
affect the Jacquet projection of a vector fixed at that level. -/
lemma jacquetProj_avg_ray {m : ℕ} (hm : 0 < m) {v : π}
    (hv : v ∈ π.fixed (congrK n K m)) {y : Kˣ} (hy : ‖(y : K)‖ ≤ 1) :
    jacquetProj a b h π (π.avg (congrK n K m) (π.ρ (ray a b h y) v)) =
    jacquetProj a b h π (π.ρ (ray a b h y) v) := by
  apply π.test_avg (isCompact_congrK ..)
  intro k hk
  obtain ⟨u, p, _, hp, rfl⟩ := (Blocks.bin a b h).iwahori_unipotent_mul_lower hm hk
  have he : p.val * ray a b h y =
      ray a b h y * ((ray a b h y)⁻¹ * p.val * ray a b h y) := by
    rw [← mul_assoc, mul_inv_cancel_left]
  rw [π.ρ_mul, jacquetProj_unipotent _ _ _ _ u.property, ← π.ρ_mul, he, π.ρ_mul,
    hv _ (ray_contract_lower _ _ _ hy p.property hp)]

lemma exists_coeff_ray (w : jacquet a b h π)
    (L : Module.Dual ℂ (jacquet a b h π)) :
    ∃ (l : π.dual) (v : π), ∀ y : Kˣ, ‖(y : K)‖ ≤ 1 →
      π.eval l (π.ρ (ray a b h y) v) =
        (deltaHalf (scalarLeft a b y) : ℂ) *
          L ((jacquet a b h π).ρ (scalarLeft a b y) w) := by
  obtain ⟨v, rfl⟩ := jacquetProj_surjective a b h π w
  obtain ⟨m, hm, hv⟩ := exists_congrK_subset (π.smooth v)
  have hc : IsCO (congrK n K m) := ⟨isCompact_congrK .., isOpen_congrK ..⟩
  refine ⟨π.smoothDualAvg hc (L.comp (jacquetProj a b h π)), v, fun y hy => ?_⟩
  rw [SmRep.eval_smoothDualAvg, LinearMap.comp_apply,
    jacquetProj_avg_ray _ _ _ _ hm (fun _ hk => hv hk) hy,
    ray_apply, jacquetProj_block, map_smul, smul_eq_mul]

lemma exists_coeff_eigenvalue (y : Kˣ) (hy : ‖(y : K)‖ ≤ 1) {z : ℂ}
    (hz : Module.End.HasEigenvalue ((jacquet a b h π).ρ (scalarLeft a b y)) z) :
    ∃ (l : π.dual) (v : π), ∀ i : ℕ,
      π.eval l (π.ρ ((ray a b h y) ^ i) v) =
        ((deltaHalf (scalarLeft a b y) : ℂ) * z) ^ i := by
  obtain ⟨w, hw⟩ := hz.exists_hasEigenvector
  obtain ⟨L, hL⟩ := Module.Projective.exists_dual_eq_one ℂ hw.2
  obtain ⟨l, v, hv⟩ := exists_coeff_ray a b h π w L
  refine ⟨l, v, fun i => ?_⟩
  have hyi : ‖((y ^ i : Kˣ) : K)‖ ≤ 1 := by
    rw [Units.val_pow_eq_pow_val, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hy
  have hpow (j : ℕ) : (jacquet a b h π).ρ (scalarLeft a b y ^ j) w = z ^ j • w := by
    induction j with
    | zero => rw [pow_zero, pow_zero, one_smul, SmRep.ρ_one]
    | succ j ih =>
      rw [pow_succ', SmRep.ρ_mul, ih, map_smul, hw.apply_eq_smul, ← mul_smul, pow_succ]
  rw [← map_pow, hv _ hyi, map_pow, map_pow, Units.val_pow_eq_pow_val, hpow,
    map_smul, hL, smul_eq_mul, mul_one, mul_pow]

end

lemma _root_.OAI.NumberTheory.Langlands.SmRep.Unitarizable.exists_bound_eval
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    {π : SmRep G} (hu : π.Unitarizable) (ha : π.Admissible) (l : π.dual) (v : π) :
    ∃ C : ℝ, ∀ g : G, ‖π.eval l (π.ρ g v)‖ ≤ C := by
  obtain ⟨c, hc⟩ := hu
  obtain ⟨x, rfl⟩ := ((SmRep.positive_innerHom c hc).bijective ha).2 l
  refine ⟨Real.sqrt (RCLike.re (c.inner (π.unbar x) (π.unbar x))) *
    Real.sqrt (RCLike.re (c.inner v v)), fun g => ?_⟩
  let : PreInnerProductSpace.Core ℂ π := c.toCore
  have h := InnerProductSpace.Core.norm_inner_le_norm (𝕜 := ℂ) (π.unbar x) (π.ρ g v)
  rw [InnerProductSpace.Core.norm_eq_sqrt_re_inner, InnerProductSpace.Core.norm_eq_sqrt_re_inner,
    hc] at h
  exact h

variable [LocalFld K] [IsUltrametricDist K] (a b : ℕ) (h : a + b = n) {π : SmRep (MGL n K)}

lemma eigenvalue_bound_unitary (hu : π.Unitarizable) (ha : π.Admissible)
    {y : Kˣ} (hy : ‖(y : K)‖ ≤ 1) {z : ℂ}
    (hz : Module.End.HasEigenvalue ((jacquet a b h π).ρ (scalarLeft a b y)) z) :
    ‖z‖ ≤ (modulus K y : ℝ) ^ (- ((a : ℝ) * b / 2)) := by
  rw [Real.rpow_neg (LocalChar.modulus_pos K y).le, ← norm_deltaHalf_scalarLeft]
  let d : ℂ := deltaHalf (scalarLeft a b y)
  have hd : 0 < ‖d‖ := norm_pos_iff.mpr (Units.ne_zero _)
  rw [← one_div, le_div_iff₀ hd, mul_comm, ← norm_mul]
  obtain ⟨l, v, hv⟩ := exists_coeff_eigenvalue a b h π y hy hz
  obtain ⟨C, hC⟩ := hu.exists_bound_eval ha l v
  by_contra! hi
  obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt C hi
  rw [← norm_pow, ← hv] at hi
  exact (hC _).not_gt hi

end OAI.NumberTheory.Langlands.BZ
