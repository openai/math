module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Sharp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ThinPulse
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tint
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Forte
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pulse
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ProfileBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Saturation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Frequency

/-!
# Boxes are sharp

A pulse and a full box each form one echo. At active width,
the slot comparison is an isomorphism on reduction: other-prime
radices give comparison with arbitrarily large width, where the loss
tends to zero. This also witnesses sharpness, which then extends
to all widths.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter MeasureTheory
open scoped Topology Classical

namespace BSD.P2

namespace FreqBox

variable (B : FreqBox) (t : Tint)

private def full (F : Level) : Profile := ∑ g, B.pulse F g

/-- Box profile in any tint. -/
def chorus : Profile := match t with
  | .all => B.full Classical.ofNonempty
  | .single F g => B.pulse F g

@[simp] lemma chorus_single (F : Level) (g : F.G) : B.chorus (.single F g) = B.pulse F g := by
  exact rfl

lemma chorus_apply (z) :
    B.chorus t z = if z.t ∈ Set.Ioo B.x B.y ∧ z.g ∈ t.colors then B.h else 0 := by
  cases t with
  | all =>
    have ha (F) : B.full F z = if z.t ∈ Set.Ioo B.x B.y then B.h else 0 := by
      simp [full, Profile.sum_apply, pulse_apply, ite_and]
    simp [chorus, ha, Tint.colors]
  | single F g => simp [pulse_apply, Tint.colors]

lemma chorus_nonneg : 0 ≤ B.chorus t := by
  intro z
  rw [chorus_apply]
  split
  · exact B.pos.le
  · exact le_rfl

private lemma ae_t_ne (a) : ∀ᵐ z : TimeAxis ∂volume, z.t ≠ a := by
  have h : MeasurePreserving (TimeType.t : TimeAxis → ℝ) :=
    measurePreserving_fst.comp TimeType.measurePreserving_homeo
  exact h.quasiMeasurePreserving.ae (volume.ae_ne a)

lemma chorus_ae :
    B.chorus t =ᵐ[volume] (fun z => B.pole t (.inr z)) := by
  filter_upwards [ae_t_ne B.x] with z hz
  rw [chorus_apply, pole_inr]
  exact if_congr (by simp [band, hz.symm.le_iff_lt]) rfl rfl

private lemma full_mass (F : Level) : (B.full F).mu = B.μ ∧ (B.full F).nu = B.ν := by
  have hF : (F.degree : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr F.degree_pos.ne'
  simp [full, mu_pulse, nu_pulse, ← Nat.card_eq_fintype_card, F.card_G,
    mul_div_cancel₀ _ hF]

lemma mu_chorus : (B.chorus t).mu = B.μ / t.deg := by
  cases t with
  | all => simp [chorus, (B.full_mass _).1, Tint.deg]
  | single F g => exact B.mu_pulse F g

lemma nu_chorus : (B.chorus t).nu = B.ν / t.deg := by
  cases t with
  | all => simp [chorus, (B.full_mass _).2, Tint.deg]
  | single F g => exact B.nu_pulse F g

lemma mu_chorus_le : (B.chorus t).mu ≤ B.μ := by
  rw [mu_chorus, ← width_pole]
  exact B.width_pole_le_μ _

private lemma chorus_small :
    ∃ x, ∀ᵐ z ∂volume, B.chorus t z ≠ 0 → z.t ∈ Set.Icc x (x + 0.54) := by
  refine ⟨B.x, Eventually.of_forall fun z hz => ?_⟩
  rw [chorus_apply] at hz
  split at hz
  · next h => exact ⟨h.1.1.le, h.1.2.le.trans (by linarith [B.len_le])⟩
  · contradiction

private lemma chorus_covers (p : Profile) {x : ℝ}
    (h : ∀ᵐ z ∂volume, p z ≠ 0 → z.t ∈ Set.Icc x (x + 0.54)) :
    ∃ B : FreqBox, p ≤ᵐ[volume] B.chorus .all := by
  obtain ⟨c,hc⟩ := p.bounded
  let B : FreqBox := ⟨x,x+0.54, |c|+1, by linarith, by linarith, by positivity⟩
  refine ⟨B, ?_⟩
  filter_upwards [h, ae_t_ne x, ae_t_ne (x+0.54)] with z hz l r
  by_cases e : p z = 0
  · exact e.trans_le (B.chorus_nonneg .all z)
  rw [chorus_apply, _root_.ite_eq_left]
  · exact (le_abs_self _).trans ((hc z).trans ((le_abs_self c).trans (le_add_of_nonneg_right zero_le_one)))
  · exact ⟨⟨l.symm.lt_of_le (hz e).1, r.lt_of_le (hz e).2⟩, Set.mem_univ _⟩

end FreqBox

namespace Tape

open H

variable {A : Arith} [Shifts A] (T : Tape A) [T.Good]
variable (B : FreqBox) (t : Tint)
variable {w v : ℝ} {r q : Nat.Primes}

omit [Shifts A] [T.Good] in
lemma kernel_chorus [T.Base] (w) : T.kernel w (B.chorus t) = T.cut w (B.pole t) :=
  T.kernel_eq_cut w (B.chorus_nonneg t) (B.pole_nonneg t) (B.isAnchor_pole t) (B.chorus_ae t)

lemma spoken_chorus : T.Spoken (B.chorus t) where
  nonneg := B.chorus_nonneg t
  rational w := by rw [T.kernel_chorus]; exact T.rational_cut _ (B.pole_nonneg t)
  limit := by
    simp only [T.kernel_chorus, B.nu_chorus]
    exact T.asymptote_box t B
  small := B.chorus_small t

private lemma defect_face (ne : r ≠ q) (act : B.Active r w) (h : w ≤ v) (D) :
    (A.shiftP r D).defect
      (faceMap (T.radix q w v) (T.kernel w (B.chorus t)) (T.kernel v (B.chorus t))) = 0 := by
  rw [T.kernel_chorus, T.kernel_chorus]
  exact T.defect_radial_away t ne act h D

variable [H.Good A]

private lemma defect_toSlot (act : B.Active r w) (D) :
    (A.shiftP r D).defect (T.toSlot w (B.chorus t)) = 0 := by
  have hp := (T.spoken_chorus B t).toEcho
  obtain ⟨q,ne⟩ := exists_ne r
  refine le_antisymm (ge_of_tendsto hp.tendsto_loss_toSlot ?_) (Depth.defect_nonneg ..)
  filter_upwards [eventually_ge_atTop w] with v h
  refine le_trans (Depth.defect_le_comp _ _ (T.slotRadix q w v _)) ?_
  rw [hp.toSlot_slotRadix q h]
  refine (Depth.defect_comp_bound ..).trans ?_
  rw [T.defect_face B t ne.symm act h, zero_add]
  have := hp.iso_generic_toSlot (((B.mu_chorus_le t).trans act.μ_lt.le).trans h)
  have := (hp.rational v).bundle_face
  exact Depth.defect_le ..

lemma iso_red_toSlot_chorus (act : B.Active r w) {d : Depth A} {D} (hd : d ≤ A.shiftP r D) :
    IsIso (d.redMap (T.toSlot w (B.chorus t))) := by
  have hp := (T.spoken_chorus B t).toEcho
  have hm := (hp.mass_face ((B.mu_chorus_le t).trans act.μ_lt.le)).trans (hp.mass_slot w).symm
  have := (hp.rational w).bundle_face
  exact d.iso_of_defect_nonpos _ hm ((Depth.defect_mono _ hm hd).trans_eq (T.defect_toSlot B t act D))

private lemma defect_away (ne : r ≠ q) (act : B.Active r w) (h : w ≤ v) (D) :
    (A.shiftP r D).defect (T.slotRadix q w v (B.chorus t)) ≤ 0 := by
  have hp := (T.spoken_chorus B t).toEcho
  have := (hp.rational w).bundle_face
  refine le_trans (Depth.defect_slide _ (hp.toSlot_slotRadix q h)
    ((hp.mass_face ((B.mu_chorus_le t).trans act.μ_lt.le)).trans (hp.mass_slot w).symm)
    ((hp.mass_slot w).trans (hp.mass_slot v).symm)) ?_
  rw [T.defect_face B t ne act h, T.defect_toSlot B t (act.mono h), zero_add]

private lemma captures_active (act : B.Active r w) (h : w ≤ v) (ε : ℝ) (he : 0 < ε) :
    ∃ D, (v-w) * (B.chorus t).nu ≤
      (A.shiftP r D).defect (T.slotRadix r w v (B.chorus t)) + ε := by
  have hp := (T.spoken_chorus B t).toEcho
  obtain ⟨D,hD⟩ := T.defect_radial_covers t act h ε he
  rw [B.nu_chorus]
  refine ⟨D, hD.trans (add_le_add ?_ le_rfl)⟩
  have hf := (A.shiftP r D).defect_le_comp
    (faceMap (T.radix r w v) (T.kernel w (B.chorus t)) _) (T.toSlot v (B.chorus t))
  rw [← hp.toSlot_slotRadix r h] at hf
  replace hf := hf.trans (Depth.defect_comp_bound ..)
  rw [T.defect_toSlot B t act, zero_add, T.kernel_chorus, T.kernel_chorus] at hf
  exact hf

lemma sharp_chorus : T.Sharp (B.chorus t) := by
  have hp := (T.spoken_chorus B t).toEcho
  refine ⟨hp, ?_⟩
  intro r w v h ε he
  -- Extend the interval to an active target, then slide the whole
  -- interval to start there. Both moves preserve the direction of
  -- inequality needed for capture.
  let u := max v (B.h * logPeriod r)
  have k : v ≤ u := le_max_left ..
  have act : B.Active r u := le_max_right ..
  have l : u ≤ u + (u-w) := le_add_of_nonneg_right (sub_nonneg.mpr (h.trans k))
  obtain ⟨D,a⟩ := T.captures_active B t act l ε he
  obtain ⟨q,ne⟩ := exists_ne r
  have b := hp.defect_move (A.shiftP r D) r q (h.trans k) l (show u-w = u+(u-w)-u by ring)
  rw [← hp.slotRadix_comp r h k] at b
  replace b := b.trans (add_le_add (Depth.defect_comp_bound ..) (T.defect_away B t ne.symm act l D))
  exact ⟨D, by
    linarith only [a, b, hp.defect_slotRadix_le (A.shiftP r D) r k, hp.deg_slot_ge w,
      hp.deg_slot act.pos.le]⟩

lemma Spoken.sharp {T : Tape A} [T.Good] {p} (hp : T.Spoken p) : T.Sharp p := by
  obtain ⟨_,h⟩ := hp.small
  obtain ⟨B, le⟩ := FreqBox.chorus_covers p h
  exact (T.sharp_chorus B .all).restrict hp.toEcho le

lemma degree_slot_chorus_le (w) :
    deg (T.slot w (B.chorus t)) ≤ B.bound t T.rates w := by
  rw [(T.sharp_chorus B t).degree]
  refine le_of_tendsto ((T.sharp_chorus B t).tendsto.const_add _) ?_
  filter_upwards [eventually_ge_atTop B.μ] with v hv
  rw [T.kernel_chorus, B.nu_chorus]
  have hc := T.cost_bound B t hv
  unfold FreqBox.bound at *
  linarith only [hc]

lemma degree_slot_single_le (F : Level) (g : F.G) (w) :
    deg (T.slot w (B.pulse F g)) ≤
      (B.pulse F g).nu * (w + T.rates (some F) * B.h * B.len⁻¹) := by
  rw [B.nu_pulse]
  exact T.degree_slot_chorus_le B (.single F g) w

end Tape
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
