module

public import OAI.NumberTheory.Langlands.Arch.Bridge
public import OAI.NumberTheory.Langlands.Arch.ModerateGrowth.Growth
import OAI.NumberTheory.Langlands.Arch.Decay.DecayLemmas
import OAI.NumberTheory.Langlands.HilbRep.Basic
import OAI.NumberTheory.Langlands.HilbRep.SmoothAction
import OAI.NumberTheory.Langlands.MGL.Weights

/-!
# Decay from an operator norm bound
-/

namespace OAI.NumberTheory.Langlands.Arch

open MeasureTheory.Langlands

open MGL _root_.MeasureTheory

variable {n : ℕ} {K : Type} [NontriviallyNormedField K] [LocalFld K]

private lemma pow_le {d : ℕ} {c : ℝ} (hc : d + (n : ℝ) ≤ c) (a : Fin n → Kˣ) :
    diagWeight a ^ d ≤ majorant c a := by
  have := diagWeight_pos a
  calc
    _ ≤ Real.sqrt (borelDelta a) * diagWeight a ^ n * diagWeight a ^ d :=
      le_mul_of_one_le_left (by positivity) (one_le_sqrt_mul _)
    _ ≤ _ := by
      rw [mul_assoc, ← pow_add, add_comm n d, ← Real.rpow_natCast, Nat.cast_add]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (one_le_diagWeight a) hc)
        (Real.sqrt_nonneg _)

private lemma sandwich (x y : maxK n K) (a : Fin n → Kˣ) :
    localHeight (x.val * diag a * y.val) ≤ ((n : ℝ)+1)^2 * diagWeight a := by
  refine (localHeight_mul_le ..).trans ?_
  rw [localHeight_maxK, mul_one, sq, mul_assoc]
  gcongr
  refine (localHeight_mul_le ..).trans ?_
  rw [localHeight_maxK, one_mul]
  exact mul_le_mul_of_nonneg_left (localHeight_diag_le a) (by positivity)

variable [IsArch K]

private lemma by_op [WhBridge] (π : HilbRep (MGL n K)) (d : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (bd : ∀ g, ‖π.ρ g‖ ≤ C * localHeight g ^ d) : WhDecay (d + (n : ℝ)) π := by
  borelize K
  apply WhBridge.decay
  intro c hc
  let A := ((n : ℝ)+1)^2
  have hA : 0 ≤ A := sq_nonneg _
  refine ⟨C * A ^ d, by positivity, fun a ℓ v => ?_⟩
  let B := C * A ^ d * majorant c a * ‖ℓ‖ * ‖v‖
  have hb (x y : maxK n K) : ‖ℓ (π.ρ (x.val * diag a * y.val) v)‖ ≤ B := by
    have h : ‖π.ρ (x.val * diag a * y.val)‖ ≤ C * A ^ d * majorant c a := by
      refine (bd _).trans ?_
      rw [mul_assoc C]
      gcongr
      refine (pow_le_pow_left₀ (localHeight_nonneg _) (sandwich x y a) d).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le hc.le a) (by positivity)
    unfold B
    rw [mul_assoc _ ‖ℓ‖, mul_left_comm _ ‖ℓ‖]
    exact (ℓ.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((π.ρ _).le_of_opNorm_le h v)
      (norm_nonneg _))
  calc
    _ ≤ ∫ _k : maxK n K × maxK n K, B ∂haarProb _ :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
        (integrable_const _) (Filter.Eventually.of_forall fun _ => hb _ _)
    _ = _ := by simp [B]

public theorem crudeWh_of_bridge [ModerateGrowth] [WhBridge] : CrudeWh where
  decay π := by
    obtain ⟨d,C,hC,bd⟩ := ModerateGrowth.op π
    exact ⟨_, by positivity, by_op π d hC bd⟩
  unitary π h := by
    simpa using by_op π 0 zero_le_one (fun g => by simpa using h.opNorm_le g)
  continuous {K} _ _ _ {_ π _ _} h := by
    induction h using Submodule.span_induction with
    | mem _ hw =>
      obtain ⟨T,-,v,rfl⟩ := hw
      exact T.continuous.comp (π.continuous_sρ v)
    | zero => exact continuous_const
    | add _ _ _ _ hx hy => exact hx.add hy
    | smul _ _ _ hx => exact continuous_const.smul hx
  tilde := Decay.tilde

end OAI.NumberTheory.Langlands.Arch
