module

public import OAI.NumberTheory.Langlands.Arch.Bridge
public import OAI.NumberTheory.Langlands.Arch.Shell
public import OAI.NumberTheory.Langlands.Blocks.ParInd
import OAI.NumberTheory.Langlands.Arch.Bridge.Double
import OAI.NumberTheory.Langlands.Arch.Pivot.Shell
import OAI.NumberTheory.Langlands.Arch.Spherical.Induce
import OAI.RepresentationTheory.Langlands.CellClosure
import OAI.LieTheory.Langlands.FiniteDMClosure
import OAI.NumberTheory.Langlands.HilbRep.Basic
import OAI.NumberTheory.Langlands.Continuity
import OAI.NumberTheory.Langlands.TensorRep
import OAI.NumberTheory.Langlands.Unimodular
import OAI.NumberTheory.Langlands.ModularCharacter

/-!
# Shell integrability of smooth coefficients

Apply the sharp K-average bound already used for Whittaker decay.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Arch

open LieTheory.Langlands RepresentationTheory.Langlands

open MGL _root_.MeasureTheory
open scoped InnerProductSpace

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] {n : ℕ}
  [MeasurableSpace K] [BorelSpace K] {π σ : HilbRep (MGL n K)} {c : ℝ}

/-- Transfer along an isometric isomorphism. -/
public lemma AvgCoeff.iso (h : π.IsIso σ) (b : AvgCoeff c σ) : AvgCoeff c π := by
  obtain ⟨C, hC, H⟩ := b
  obtain ⟨e, he⟩ := h
  refine ⟨C, hC, fun a L v => ?_⟩
  let M := L.comp e.symm.toLinearIsometry.toContinuousLinearMap
  have m : ‖M‖ ≤ ‖L‖ := M.opNorm_le_bound (norm_nonneg _) fun w => by
    simpa [M] using L.le_opNorm (e.symm w)
  have eq (g) : M (σ.ρ g (e v)) = L (π.ρ g v) := by rw [← he]; simp [M]
  have i := H a M (e v)
  simp only [eq, e.norm_map] at i
  refine i.trans ?_
  have := majorant_pos c a
  gcongr

variable [IsArch K]

open Spherical in
public lemma avgCoeff_parInd {ι : Type} [Fintype ι] [LinearOrder ι] (s : Blocks n ι)
    (ρ : ∀ i, HilbRep (MGL (s.size i) K)) (hu : ∀ i, (ρ i).Unitary)
    (hr : ∀ i, ShellRegular (localHaar _ K) (ρ i)) (hc : 0 < c) :
    AvgCoeff c (s.parInd ρ) := by
  have := hasArchCell
  have h : Controlled s 0 (HilbRep.tensor ρ) := by
    constructor
    · exact fun _ _ => HilbRep.unitary_tensor ρ hu _ _
    · intro u l a p _ w v
      rw [Real.rpow_zero, one_mul]
      exact shell_avg _ ρ hr w v
  obtain ⟨C, hC, H⟩ := Xi_estimate (n := n) (K := K) hc
  refine ⟨2 * C, by positivity, fun a L v => (induced s h a L v).trans ?_⟩
  rw [Real.rpow_zero, mul_one, mul_assoc (2:ℝ) C]
  gcongr
  exact H a

open Bridge
open scoped ComplexConjugate

private lemma good_inner (h : AvgCoeff c π) (hu : π.Unitary) (w : π.Smooth) :
    Good c (innerSL ℂ w.val) := by
  have := finiteDM.{0}
  obtain ⟨r, β, xs, kernel, ex⟩ := expand (π := π)
  let α (i) (g) := conj (β i g⁻¹)
  have cont i : Continuous (α i) := ((kernel i).1.comp continuous_inv).star
  have supp i : HasCompactSupport (α i) :=
    ((kernel i).2.comp_homeomorph (Homeomorph.inv _)).comp_left (map_zero (starRingEnd ℂ))
  choose f hf eq using fun i =>
    smoothed h (cont i) (supp i) (innerSL ℂ (π.dρs (xs i) w).val)
  have := Unimodular.inv (localHaar n K)
  have sum (v : π) : innerSL ℂ w.val v = ∑ i, f i v := by
    change ⟪w.val, v⟫_ℂ = _
    rw [← inner_conj_symm]
    change conj (innerSL ℂ v w.val) = _
    rw [ex, map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← integral_conj, ← integral_inv_eq_self, eq]
    refine integral_congr_ae (.of_forall fun g => ?_)
    simp only [innerSL_apply_apply, map_mul, inner_conj_symm, hu.inner_left, inv_inv, α]
  intro H hc
  simp only [sum]
  exact Bound.sum _ (fun i => hf i H hc)

/-- From sharp averaged decay to L^{2+} on shells. -/
public lemma coeff_integrable_of_avg (h : ∀ c > 0, AvgCoeff c π) (hu : π.Unitary)
    (v w : π.Smooth) {p : ℝ} (hp : 2 < p) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun g => ‖⟪π.ρ g v.val, w.val⟫_ℂ‖ ^ p)
      {g | ‖(det g).val‖ ∈ Set.Ioc r 1} (localHaar n K) := by
  refine Pivot.integral_shell (fun g => ⟪π.ρ g v.val, w.val⟫_ℂ) ?_ ?_ hp hr
  · exact (π.continuous_ρ_apply continuous_id continuous_const).inner continuous_const
  intro ε he H hH
  obtain ⟨d, l, C, hC, est⟩ := good_inner (h ε he) hu w H hH
  have cont : Continuous (fun k : maxK n K => π.semi l (π.sρ k.val v)) :=
    ((π.continuous_semi l).comp (π.continuous_sρ v)).comp continuous_subtype_val
  obtain ⟨B, hB⟩ := (isCompact_range cont).bddAbove
  refine ⟨C * |B|, by positivity, fun g m a ha k => ?_⟩
  have rr : ratios a = 1 := by
    refine le_antisymm ((ratios_le_iff _ _).mpr ⟨le_rfl, fun i j hij => ?_⟩) (one_le_ratios _)
    rw [map_div]
    exact (div_le_one (uvol_pos _)).mpr (ha (by omega))
  have b := est ⟨g, m⟩ a (π.sρ k.val v)
  rw [rr, one_pow, mul_one] at b
  rw [π.ρ_mul, norm_inner_symm, mul_right_comm C]
  exact b.trans (mul_le_mul_of_nonneg_left ((hB ⟨k, rfl⟩).trans (le_abs_self _))
    (mul_nonneg hC (majorant_pos _ _).le))

end OAI.NumberTheory.Langlands.Arch
