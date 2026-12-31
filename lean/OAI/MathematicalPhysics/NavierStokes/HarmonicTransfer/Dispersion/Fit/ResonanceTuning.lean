module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Dispersion.Fit.Chord
import Mathlib.Topology.MetricSpace.Ultra.Pi
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.DirectionalJets
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Target pitch

In the local TX variable u, on an oriented spinning line, the
pitch target is a high power of a quadratic times the wing times
a leading coefficient. We use a common wing; normalization of
the binding profile is encoded through the leading coefficient.
The target agrees with the nominal unit-gain, single-note pitch
to within the symmetry-breaking scale.
-/

@[expose] public noncomputable section
open OAI.Analysis.AsymptoticField.CauchyTransform
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Dispersion.Fit

open Analysis.AsymptoticField Label Set Classical

section

variable [Scale]

abbrev defect : ℝ := ‖FrequencyGraph.breaker‖

lemma defect_lt : defect < 1 := FrequencyGraph.norm_breaker_lt
lemma defect_pos : 0 < defect := by tfast
lemma defect_ge : ‖D‖⁻¹ ^ 2 ≤ defect := by tfast

variable [Capacity]

def oriented (i : trios.Idx) : 𝓒 :=
  if i.2 = 0 then trios.diag i else star (trios.diag i)

lemma oriented_error (i) :
    ‖oriented i - (fixed (factor i) : 𝓡) • (-cI)‖ ≤ defect := by
  rw [oriented, FrequencyGraph.diag, factor]
  split
  · rw [show fixed (2 : ℝ) = (2 : 𝓡) from map_ofNat fixedHom 2,
      Algebra.smul_def, map_ofNat, mul_neg, sub_self, norm_zero]
    exact defect_pos.le
  · rw [fixed_one, one_smul]
    split
    · rw [star_sub, star_cI, star_ofReal, sub_right_comm,
        sub_self, zero_sub, norm_neg, norm_algebraMap']
    · rw [star_add, star_cI, star_ofReal, add_sub_cancel_left, norm_algebraMap']

variable [Degree]

def lead (i : trios.Idx) : 𝓒 :=
  (heightAt i)⁻¹ • oriented i

lemma lead_error (i) : ‖lead i - weight i • leading‖ ≤ defect := by
  have he : weight i * total = (heightAt i)⁻¹ * fixed (factor i) := by
    rw [weight, heightAt, fixed_inv, fixed_mul, inv_div,
      mul_comm (fixed _), ← div_div, div_mul_cancel₀]
    · rw [div_eq_mul_inv, mul_comm]
    exact ne_of_unit (norm_fixed (left_ne_zero_of_mul (fs_pos i).ne'))
  rw [lead, leading, ← mul_smul, he, mul_smul, ← smul_sub, norm_smul, norm_inv,
    norm_heightAt, inv_one, one_mul]
  exact oriented_error i

lemma norm_lead (i) : ‖lead i‖ = 1 := by
  refine um_eq ?_ ((lead_error i).trans_lt defect_lt)
  rw [norm_smul, norm_weight, norm_leading, one_mul]

def soft (i : trios.Idx) := quad (C/X * radius i)

lemma soft_pos (i u) : 0 < soft i u :=
  quad_pos (mul_pos (by tfast) (radius_pos _)) _

lemma norm_soft (i u) : ‖soft i u‖ = max ‖C/X‖ ‖u‖ ^ orderN := by
  rw [soft, norm_quad, norm_mul, norm_radius, mul_one]

lemma jet_soft (i) {u} (hu : ‖u‖ ≤ 1) : JetBound unitBall (soft i) u 1 :=
  (jet_quad (by trop [norm_radius i]) hu).mono (one_pow _).le

lemma soft_le (i) {u} (hu : ‖u‖ ≤ 1) : ‖soft i u‖ ≤ 1 := (jet_soft i hu).norm

lemma soft_error (i) {u} (hu : ‖u‖ ≤ 1) : ‖soft i u - u^orderN‖ ≤ defect := by
  have h : ‖C/X * radius i‖ ≤ defect := by rw [norm_mul, norm_radius]; tfast
  exact (quad_error (h.trans defect_lt.le) hu).trans h

lemma soft_scale (i q) : soft i (C*q) = delta * quad (radius i) (X*q) := by
  rw [← Degree.ratio, ← orderN, ← quad_mul, ← mul_assoc, div_mul_cancel₀ _ (by tfast)]; rfl

variable [Palette]

/-- At the oriented label, in its slot's coordinates. -/
def target (i : trios.Idx) (u : 𝓡) : 𝓒 :=
  soft i u • (lead i * wing u)

lemma regular_target (i) : Regular (target i) :=
  (regular_quad _).smul ((RegularOn.const _).mul regular_wing)

lemma jet_target (i) {u} (hu : u ∈ unitBall) : JetBound unitBall (target i) u 1 :=
  ((jet_soft i hu).smul ((JetBound.const _).mul (jet_wing _))).mono (by simp [norm_lead])

lemma target_norm (i) {u} (hu : ‖u‖ ≤ 1) : ‖target i u‖ = ‖soft i u‖ := by
  rw [target, norm_smul, norm_mul, norm_lead, norm_wing hu]; simp

lemma target_error (i) {u} (hu : ‖u‖ ≤ 1) :
    ‖target i u - weight i • (1 + densityResponse (bump home) u)‖ ≤ defect := by
  have hp : ‖u^orderN‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hu
  rw [target, expansion, smul_comm (weight i), ← smul_mul_assoc (weight i),
      ← sub_add_sub_cancel _ (u^orderN • (lead i * wing u)),
      ← sub_smul, ← smul_sub, ← sub_mul]
  trop [soft_error i hu, hp, wing_le u, norm_lead i, lead_error i, defect_pos]

lemma target_im (i) {u} (hu : ‖u‖ < 1) :
    ‖cim (target i u)‖ = ‖soft i u‖ := by
  have hi : ‖cim (weight i • leading)‖ = 1 := by
    rw [leading, cim.map_smul, cim.map_smul, cim.map_neg, cim_cI, norm_smul, norm_smul,
        norm_neg, norm_one, norm_weight, norm_total, one_mul, one_mul]
  have he : ‖lead i * wing u - weight i • leading‖ < 1 := by
    rw [← sub_add_sub_cancel _ (lead i), ← mul_sub_one]
    trop [wing_close hu.le, hu, norm_lead i, lead_error i, defect_lt]
  have hn := (norm_cim_le _).trans_lt he
  rw [cim.map_sub] at hn
  rw [target, cim.map_smul, norm_smul, um_eq hi hn, mul_one]

omit [Palette] in
lemma profile_soft (i q) :
    profile i q * soft i (C*q) = delta * heightAt i := by
  rw [profile, soft_scale, mul_left_comm, div_mul_cancel₀]
  exact (quad_pos (radius_pos _) _).ne'

lemma profile_target (i q) :
    profile i q • target i (C*q) = delta • (oriented i * wing (C*q)) := by
  rw [target, ← mul_smul, profile_soft, lead, ← smul_mul_assoc,
      ← mul_smul, mul_assoc, mul_inv_cancel₀ (ne_of_unit (norm_heightAt _)), mul_one, smul_mul_assoc]

end

/-!
## Tuning fixed point

At each oriented spinner, the normalized pitch minus normalized target (the `miss`)
has a simple leading part. It is the change in the single-note
response, with its jet change directly set by the adjustment
parameters. What remains is Lipschitz with a small constant,
in values and thus by interpolation also in jets. Set all
jets through order N of the miss to zero by a contraction.
Taylor then gives an error small even in relative terms.
-/

variable [Scale]

lemma ball_open : IsOpen unitBall := um_box_isOpen one_pos

lemma ball_zero : (0 : 𝓡) ∈ unitBall := norm_zero.trans_le zero_le_one

variable [Capacity]

def probe (i : trios.Yoke) (u : 𝓡) := k (entry i) + C⁻¹ * u

lemma probe_maps (i : trios.Yoke) : MapsTo (probe i) unitBall (band (entry i)) :=
  fun u hu => band_k_add.mpr (zone_margin (mem_zone.mpr (by
    rw [mul_inv_cancel_left₀ (by tfast)]; exact hu)))

lemma probe_arg (i u) : C * (probe i u - k (entry i)) = u := by
  rw [probe, add_sub_cancel_left, mul_inv_cancel_left₀ (by tfast)]

lemma probe_at (i ξ) : probe i (C * (ξ - k (entry i))) = ξ := by
  rw [probe, inv_mul_cancel_left₀ (by tfast), add_sub_cancel]

variable [Degree] [Palette]

def base : Setting := fun _ => home

def Near (σ : Setting) := ‖σ - base‖ ≤ defect

variable {σ τ : Setting} {u : 𝓡}

omit [Palette] in section

lemma Near.close (h : Near σ) (i) : ‖σ i - home‖ ≤ defect :=
  (norm_le_pi_norm (σ - base) i).trans h

lemma Near.tap (h : Near σ) (i) : ‖σ i‖ ≤ 1 :=
  um_transfer home_le (h.close i) defect_lt.le

lemma Near.norm (h : Near σ) : ‖σ‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).mpr h.tap

end

/-- Pitch defect at an oriented entry, normalized to the single-band scale. -/
def miss (σ : Setting) (i : trios.Yoke) (u : 𝓡) :=
  (weight i)⁻¹ • (pitch σ (entry i) (probe i u) - target i u)

structure Tuned (σ : Setting) : Prop where
  near : Near σ
  fit (i : trios.Yoke) {u : 𝓡} (hu : ‖u‖ ≤ 1) :
    ‖miss σ i u‖ ≤ ‖u‖ ^ (orderN + 1) * defect

lemma Tuned.close (h : Tuned σ) (i) : ‖σ i - home‖ < 1 :=
  (h.near.close i).trans_lt defect_lt

lemma Tuned.norm (h : Tuned σ) : ‖σ‖ ≤ 1 := h.near.norm

lemma reg_miss (hσ : Near σ) (i) : RegularOn (miss σ i) unitBall :=
  (RegularOn.const _).smul
    (((reg_pitch hσ.norm (entryK i)).comp ((RegularOn.const _).add ((RegularOn.const _).mul .id))
      (probe_maps i)).sub ((regular_target i).mono (subset_univ _)))

lemma jet_miss (hσ : Near σ) (i) (hu : u ∈ unitBall) : JetBound unitBall (miss σ i) u defect := by
  refine (reg_miss hσ i).interp ball_open Subset.rfl (JetThick.box _).step (B := 1) ?_ ?_ _ hu
  · intro v hv
    refine (JetBound.const_of (by rw [norm_inv, norm_weight, inv_one])).smul_one_left
      (.sub_same ?_ (jet_target i hv))
    exact (jet_pitch hσ.norm (entryK i) (probe_maps i hv)).comp_affine_one _ _ fun w hw =>
      mem_zone.mpr (by rw [mul_inv_cancel_left₀ (by tfast)]; exact hw)
  · intro v hv
    rw [miss, norm_smul, norm_inv, norm_weight, inv_one, one_mul]
    have hp := pitch_entry hσ.norm (entryK i) (probe_maps i hv) rfl
    rw [probe_arg] at hp
    refine um_trans (hp.trans defect_ge) (um_trans' ?_ (target_error i hv))
    rw [← smul_sub, add_sub_add_left_eq_sub]
    exact um_smul_left (norm_weight _).le ((tx_sub (hσ.tap i) home_le v).trans (hσ.close i))

lemma miss_lip (hσ : Near σ) (hτ : Near τ) (i) (hu : u ∈ unitBall) :
    ‖(miss σ i u - miss τ i u) - (densityResponse (bump (σ i)) u -
      densityResponse (bump (τ i)) u)‖ ≤ defect * ‖σ - τ‖ := by
  have hp := pitch_entry_sub hσ.norm hτ.norm i (probe_maps i hu)
  rw [probe_arg] at hp
  rw [miss, miss, ← smul_sub, sub_sub_sub_cancel_right, ← one_mul ‖_‖, ← norm_weight i, ← norm_smul,
    smul_sub, smul_inv_smul₀ (ne_of_unit (norm_weight _))]
  exact hp.trans (mul_le_mul_of_nonneg_right defect_ge (norm_nonneg _))

/-! ## Interpolation and the next setting -/

section
omit [Capacity] [Degree] [Palette]

def djet (f : 𝓡 → 𝓒) (k : ℕ) := cds univ (List.replicate k 1) f 0

variable {f g : 𝓡 → 𝓒}

lemma djet_sub (hf : RegularOn f unitBall) (hg : RegularOn g unitBall) (k) :
    djet (fun u => f u - g u) k = djet f k - djet g k :=
  (hf.regAt (ball_open.mem_nhds ball_zero)).cdr.cds_sub
    (hg.regAt (ball_open.mem_nhds ball_zero)).cdr _

private lemma djet_le {B F : ℝ} (hf : RegularOn f unitBall)
    (hj : ∀ u ∈ unitBall, JetBound unitBall f u B)
    (hs : ∀ u ∈ unitBall, ‖f u‖ ≤ F) (k) : ‖djet f k‖ ≤ F :=
  (hf.interp ball_open Subset.rfl
    (JetThick.box _).step hj hs _ ball_zero).bound_replicate norm_one.le k

end

/-- Newton with identity as approximate Jacobian. -/
def retune (σ : Setting) : Setting := fun i k => σ i k - djet (miss σ i) k

lemma retune_map (hσ : Near σ) : Near (retune σ) := by
  refine um_trans ?_ hσ
  refine (pi_norm_le_iff_of_nonneg defect_pos.le).mpr fun i =>
    (pi_norm_le_iff_of_nonneg defect_pos.le).mpr fun k => ?_
  rw [Pi.sub_apply, Pi.sub_apply, retune, sub_right_comm, sub_self, zero_sub, norm_neg]
  exact (jet_miss hσ i ball_zero).bound_replicate norm_one.le _

lemma retune_lip (hσ : Near σ) (hτ : Near τ) :
    ‖retune σ - retune τ‖ ≤ defect * ‖σ - τ‖ := by
  have hn := mul_nonneg defect_pos.le (norm_nonneg (σ - τ))
  refine (pi_norm_le_iff_of_nonneg hn).mpr fun i =>
    (pi_norm_le_iff_of_nonneg hn).mpr fun k => ?_
  have h := pin.small (hσ.tap i)
  have h' := pin.small (hτ.tap i)
  have ha := (regular_densityResponse h.rtest).mono (subset_univ unitBall)
  have hb := (regular_densityResponse h'.rtest).mono (subset_univ unitBall)
  have e {p} (hp : ‖p‖ ≤ 1) : p k = djet (densityResponse (bump p)) k := (pin.response hp k).symm
  rw [Pi.sub_apply, Pi.sub_apply, retune, retune, sub_sub_sub_comm, norm_sub_rev,
    e (hσ.tap i), e (hτ.tap i), ← djet_sub ha hb, ← djet_sub (reg_miss hσ i) (reg_miss hτ i),
    ← djet_sub ((reg_miss hσ i).sub (reg_miss hτ i)) (ha.sub hb)]
  exact djet_le (((reg_miss hσ i).sub (reg_miss hτ i)).sub (ha.sub hb))
    (fun v hv => ((jet_miss hσ i hv).sub (jet_miss hτ i hv)).sub
      ((h.jetNorm_densityResponse v).sub (h'.jetNorm_densityResponse v)))
        (fun _ => miss_lip hσ hτ i) _

lemma tuned : ∃ σ : Setting, Tuned σ := by
  have hc : IsClosed {σ | Near σ} := isClosed_le
    (continuous_id.sub continuous_const).norm continuous_const
  have hb : Near base := by rw [Near, sub_self, norm_zero]; exact defect_pos.le
  obtain ⟨σ, hσ, he, -⟩ := exists_fix_norm hc.isComplete hb (f := retune)
    (fun _ => retune_map) defect_lt (fun _ hσ _ => retune_lip hσ)
  refine ⟨σ, hσ, ?_⟩
  intro i u hu
  have dz (k : Fin (orderN + 1)) : djet (miss σ i) k = 0 :=
    sub_eq_self.mp (congrArg (fun p : Setting => p i k) he)
  have seg (s) (hs : s ∈ uIcc 0 u) : (0 : 𝓡) + s • (1 : 𝓡) ∈ unitBall := by
    rw [zero_add, smul_eq_mul, mul_one]
    exact (col_between_max hs).trans (max_le ball_zero hu)
  have h := (reg_miss hσ i).taylor_le_open ball_open (orderN + 1) seg
    (fun s hs => (jet_miss hσ i (seg s hs)).bound_replicate norm_one.le _)
  rw [zero_add, smul_eq_mul, mul_one, Finset.sum_eq_zero _, sub_zero] at h
  · exact h
  · intro k hk
    have hk' : djet (miss σ i) k = 0 := dz ⟨k, Finset.mem_range.mp hk⟩
    change _ • djet _ k = _
    rw [hk', smul_zero]

end OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Dispersion.Fit
