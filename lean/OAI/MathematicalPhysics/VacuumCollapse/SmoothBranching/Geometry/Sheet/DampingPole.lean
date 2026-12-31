module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.PoleAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping.Defs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping.Transfer
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.HorizonBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Sharp frequency damping from pole rates

On an I arena all trapped rays are sheet rays; the pole laws bound the
backwards multiplier with rates between the source and sink rates.
Thus `Freq` holds at every rate greater than the sink rate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet

noncomputable section
open scoped RealArith
set_option autoImplicit false

open Bichar Damping Damping.Chamber Set Real
open scoped Topology FastInstances

variable {h : Sheet} {g : Met} {P : ℝ} {a : ℕ} {src sink : ℝ → V 3} {κ k : ℝ} {b : V 2}

private lemma log_bound {m : ℝ → ℝ} {w U L : ℝ}
    (hc : Continuous m) (hp : ∀ t, 0 < m t)
    (hu : ∀ t, U ≤ t → exp (-(w*t)) * m t ≤ 1)
    (hl : ∀ t, L ≤ t → exp (-(w*t)) * (m t)⁻¹ ≤ 1) :
    ∃ C : ℝ, ∀ t, 1 ≤ t → |log (m t)| ≤ C + w * t := by
  have : Continuous fun t => |log (m t)| - w*t :=
    (hc.log (fun t => (hp t).ne')).abs.sub (continuous_const.mul continuous_id')
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := 1) (b := max U L)).bddAbove_image
    this.continuousOn
  refine ⟨max 0 B, fun t ht => ?_⟩
  rcases le_total t (max U L) with ht'|ht'
  · exact sub_le_iff_le_add.mp
      ((hB (mem_image_of_mem _ ⟨ht, ht'⟩)).trans (le_max_right ..))
  refine le_trans ?_ (le_add_of_nonneg_left (le_max_left ..))
  have aux (x : ℝ) (hx : 0 < x) (h : exp (-(w*t)) * x ≤ 1) : log x ≤ w*t := by
    rw [exp_neg, inv_mul_le_iff₀ (exp_pos _), mul_one] at h
    exact (log_le_iff_le_exp hx).mpr h
  rw [abs_le, neg_le, ← log_inv]
  exact ⟨aux _ (inv_pos.mpr (hp _)) (hl _ (le_trans (le_max_right ..) ht')),
    aux _ (hp _) (hu _ (le_trans (le_max_left ..) ht'))⟩

public theorem Pole.freq_of_only [PoleAPI] {ν : ℝ} {K : Set (V 3)}
    (hp : h.Pole g P a src sink κ b k) (hν : k < ν)
    (hK : IsCompact K) (hg : ∀ z, sp z ∈ K → Regular g z)
    (ho : h.Only g {z | sp z ∈ K}) :
    Freq ν g K := by
  have hκ : 0 < κ := hp.numbers.valid.κ_pos
  have hk : 0 < k := lt_trans (by positivity) hp.numbers.k_lo
  rw [freq_iff_rate]
  apply rate_of_test hK hg hp.periodic.pos hp.periodic.metric (hk.trans hν)
  intro s e he
  obtain ⟨x, hx, rfl⟩ : ∃ x, rad x = 1 ∧ e = h.phase s x := by
    have hd := ho s e (fun t => (he t).through)
    rw [normed_eq (he s).unit, defect, sub_eq_zero] at hd
    exact ⟨_, rad_angle e.1, by rw [phase, ← hd, recoverPhase]⟩
  obtain ⟨w, hw, hw'⟩ := exists_between hν
  have hl := PoleAPI.laws hp
  obtain ⟨U, hU⟩ := hl.decay_mult (r := -w)
    ((neg_neg_of_pos (hk.trans hw)).trans hκ) 1 zero_lt_one
  obtain ⟨L, hL⟩ := hl.decay_mult_inv hw 1 zero_lt_one
  refine (log_bound (m := fun d => h.m g s x (s-d)) (w := w)
    (U := U) (L := L) ?_ (fun _ => (he _).lives.mult_pos) ?_ ?_).elim
    fun C hC => ⟨w, hw', C, fun d hd => charge_le.mpr ⟨hC d hd, by simp⟩⟩
  · rw [continuous_iff_continuousAt]
    exact fun d => (he _).lives.mult_cd1.continuousAt.comp
      (f := fun t => (s, h.phase s x, s-t))
      (continuousAt_const.prodMk
        (continuousAt_const.prodMk (continuousAt_const.sub continuousAt_id)))
  · intro d hd
    simpa [exponential] using hU s x (s-d) hx (by simpa)
  · intro d hd
    simpa [exponential] using hL s x (s-d) hx (by simpa)

public theorem PoleNumbers.sink_lt {S : ℝ} (hn : PoleNumbers a κ b k)
    (hS : 20000 ≤ S) (hplan : |κ⁻¹ + 1/2 - (S - 0.2)| < S⁻¹) : k < 1.0001/S := by
  have hs : 0 < S := by rarith [hS]
  have hκ : 0 < κ := hn.valid.κ_pos
  have h1 : S - 1 < κ⁻¹ := by
    have : S⁻¹ ≤ (20000:ℝ)⁻¹ := by simpa using one_div_le_one_div_of_le (by norm_num) hS
    rw [show (0.2:ℝ) = 1/5 by norm_num] at hplan
    rarith [this, (abs_lt.mp hplan).1]
  have h2 : (S-1)*κ < 1 := (lt_div_iff₀ hκ).mp (by simpa)
  have h3 : κ < 6/100000 := by rarith [h2, hS * hκ]
  have hk := hn.k_hi
  rw [show (0.02:ℝ) = 1/50 by norm_num] at hk
  rw [lt_div_iff₀ hs]
  calc
    _ < (1 + 1/50*κ) * (S*κ) := by rarith [hk * hs]
    _ ≤ (1 + 2/1000000) * (1 + 6/100000) :=
      mul_le_mul (by rarith [h3]) (by rarith [h2, h3]) (by positivity) (by positivity)
    _ < _ := by norm_num

public theorem Pole.freq_i [PoleAPI] {S : ℝ} (hp : h.Pole g P a src sink κ b k)
    (ha : h.Arena g P 0.138 κ) (hS : 20000 ≤ S)
    (hplan : |κ⁻¹ + 1/2 - (S - 0.2)| < S⁻¹) :
    Freq (1.0001/S) g coreI := by
  apply hp.freq_of_only (hp.numbers.sink_lt hS hplan) isCompact_coreI
  · exact fun z hz => ha.setting.setup.reg z ⟨mem_univ _, rad_nonneg _, hz⟩
  · exact fun s e he => ha.only s e (fun t => (he t).mono (fun z hz => ⟨rad_nonneg _, hz⟩))

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet
