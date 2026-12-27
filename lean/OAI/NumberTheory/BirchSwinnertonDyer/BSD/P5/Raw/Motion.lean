module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Raw.ClockWeights
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Raw.ClockHand
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher.Wave

/-!
# Convergence to the rank-r projector
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Raw
open Common P6.Higher Module Filter TensorProduct
open Weight (Fr)
open scoped Topology _root_.Matrix

open scoped _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Raw.Dyadic

private theorem bound {z : ℂ} {f : ℕ → ℂ} (h : Tone z f) {r : ℝ} (hr : ‖z‖ < r) :
    ∃ C : ℝ, ∀ n, ‖f n‖ ≤ C * r^n := by
  refine inductionTone (P := fun f => ∃ C : ℝ, ∀ n, ‖f n‖ ≤ C * r^n) h ⟨0, by simp⟩ ?_
  · intro f _ ih
    have : 0 ≤ r := (norm_nonneg _).trans hr.le
    obtain ⟨D, hD⟩ := ih
    let C := max ‖f 0‖ (D / (r - ‖z‖))
    refine ⟨C, fun n => ?_⟩
    induction n with
    | zero => simp [C]
    | succ n ih =>
      have e : D ≤ C * (r - ‖z‖) :=
        (div_le_iff₀ (sub_pos.mpr hr)).mp (le_max_right _ _)
      calc
        ‖f (n+1)‖ ≤ ‖f (n+1) - z * f n‖ + ‖z * f n‖ := norm_le_norm_sub_add _ _
        _ ≤ C * (r - ‖z‖) * r^n + ‖z‖ * (C * r^n) := by
          rw [norm_mul]
          exact add_le_add ((hD n).trans (by gcongr)) (by gcongr)
        _ = _ := by ring

private theorem decays {f : ℕ → ℂ} (h : Wave (fun z => ‖z‖ < 1) f) :
    Tendsto f atTop (𝓝 0) := by
  induction h with
  | zero => exact tendsto_const_nhds
  | add _ _ h k => simpa using h.add k
  | tone _ hz hf =>
    obtain ⟨r, hr, h1⟩ := exists_between hz
    obtain ⟨C, hC⟩ := bound hf hr
    apply squeeze_zero_norm hC
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ((norm_nonneg _).trans hr.le) h1).const_mul C

private theorem bij {X : Type} [AddCommGroup X] [Module ℂ X] (f : End ℂ X)
    (h : ∀ z ∈ spectrum ℂ f, 1 < ‖z‖) : Function.Bijective ⇑(f - 1) := by
  have : 1 ∉ spectrum ℂ f := fun h1 => by simpa using h 1 h1
  have hu : IsUnit (1 - f) := by simpa [spectrum.mem_iff] using this
  exact (End.isUnit_iff _).mp (by simpa using hu.neg)

namespace Good

variable {A : AV ℚ} [A.BlochSetup] {fr : Fr}

public theorem bijectiveV (h : Good A fr) :
    Function.Bijective ⇑(ρV A fr.g - 1) := by
  apply bij
  intro z hz
  rw [h.eigV z hz]
  simpa using Real.sqrt_lt_sqrt zero_le_one
    (show (1 : ℝ) < fr.q by exact_mod_cast fr.one_lt_q)

public theorem bijectiveW (h : Good A fr) :
    Function.Bijective ⇑(ρW A fr.g - 1) :=
  bij _ h.eigW

/-- An x-fixed splitting of the marked quotient for good x. -/
public theorem exists_fixed (h : Good A fr) :
    ∃ s : Slot A →ₗ[ℂ] U A, (∀ x, slot A (s x) = x) ∧
      ∀ x, ρU A fr.g (s x) = s x := by
  let K := (ρU A fr.g - 1).ker
  have hs : Function.Surjective ((slot A).comp K.subtype) := by
    rintro x
    obtain ⟨u, rfl⟩ := slot_surjective A x
    obtain ⟨w, e⟩ := (into_slot A (ρU A fr.g u - u)).mp (by rw [map_sub, slot_rhoU, sub_self])
    obtain ⟨v, rfl⟩ := h.bijectiveW.surjective w
    change into A (ρW A fr.g v - v) = _ at e
    rw [map_sub, into_rhoW] at e
    refine ⟨⟨u - into A v, ?_⟩, ?_⟩
    · change ρU A fr.g (u - _) - (u - into A v) = 0
      rw [map_sub, sub_sub_sub_comm, e, sub_self]
    · change slot A (u - _) = _
      rw [map_sub, slot_into, sub_zero]
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective _ (LinearMap.range_eq_top.mpr hs)
  exact ⟨K.subtype.comp s, LinearMap.congr_fun hs, fun x => sub_eq_zero.mp (s x).property⟩

private theorem decay (h : Good A fr) (w : W A) (e : W A →ₗ[ℂ] ℂ) :
    Tendsto (fun n : ℕ => e (ρW A (fr.g ^ n)⁻¹ w)) atTop (𝓝 0) := by
  simp_rw [← inv_pow, map_pow]
  apply decays
  have hi := ((End.isUnit_iff _).mp ((Group.isUnit fr.g⁻¹).map (ρW A))).injective
  refine (wave_pow hi e w).mono (fun z hz hv => ?_)
  have he := inv_spectrum hv.mem_spectrum
  rw [inv_inv] at he
  have h' := h.eigW _ he
  simpa [norm_inv, one_lt_inv₀ (norm_pos_iff.mpr hz)] using h'

/-- Under inverse Frobenius powers, the representation matrices
approach a rank-r projector, factoring through the slot quotient. -/
public theorem motion (h : Good A fr) :
    ∃ s : Slot A →ₗ[ℂ] U A, (∀ x, slot A (s x) = x) ∧
      ∀ (u : U A) (e : U A →ₗ[ℂ] ℂ),
      Tendsto (fun n : ℕ => e (ρU A (fr.g ^ n)⁻¹ u)) atTop (𝓝 (e (s (slot A u)))) := by
  obtain ⟨s, hs, hx⟩ := h.exists_fixed
  refine ⟨s, hs, fun u e => ?_⟩
  obtain ⟨w, hw⟩ := (into_slot A (u - s (slot A u))).mp (by rw [map_sub, hs, sub_self])
  have f (n : ℕ) (x) : ρU A (fr.g ^ n)⁻¹ (s x) = s x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, mul_inv_rev, map_mul, End.mul_apply, ih]
      calc
        _ = ρU A fr.g⁻¹ (ρU A fr.g (s x)) := by rw [hx]
        _ = s x := by rw [← End.mul_apply, ← map_mul]; simp
  rw [← tendsto_sub_nhds_zero_iff]
  apply (decay h w (e.comp (into A))).congr'
  exact Eventually.of_forall fun n => by
    dsimp only
    rw [LinearMap.comp_apply, into_rhoW, hw, map_sub, f, map_sub]

end Good

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Raw
