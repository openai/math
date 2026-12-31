module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.InverseSweeps.SweepConstruction
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Envelopes
import OAI.Analysis.NormEstimates.Absorption
import Mathlib.Tactic.LinearCombination


open OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.InverseSweeps

open Analysis.AsymptoticField Set Filter Topology HarmonicTransfer.Frame TrigonometricField
open scoped FastPack

variable [Scale] {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] {b : Tile X}
variable {f g : TrigonometricField b} {x : X}
variable [Frame X] {w : Width} {i : Label} {p d : TrigonometricField b}

/-! ## Coefficient bounds on the speed -/

lemma Flat.tSlow (h : Flat p) (w) : TSlow w 0 p :=
  tSlow_zero.mpr (.of_pd_eq_zero (fun _ _ => w.tRate_pos.le) h.dt)

lemma Flat.zSlow (h : Flat p) (w) : ZSlow w 0 p :=
  zSlow_zero.mpr (.of_pd_eq_zero (fun _ _ => (eRate_pos ..).le) h.dz)

namespace OK
variable (h : OK p d)
include h

lemma real_d : star d = d := by
  have h' := h.drift.real
  rw [star_sub, h.real] at h'
  exact sub_left_inj.mp h'

lemma norm_le (hx : x ∈ b.dom) : ‖p x‖ ≤ ‖d x‖ := by
  have h' := h.drift.nonneg x hx
  rw [TrigonometricField.sub_apply, map_sub] at h'
  rw [← norm_cre_eq h.real, ← norm_cre_eq h.real_d]
  exact norm_mono (h.nonneg x hx) (sub_nonneg.mp h')

lemma le_norm (hx : x ∈ b.dom) : ‖U‖ ≤ ‖d x‖ :=
  (h.lower x hx).trans (h.norm_le hx)

lemma small_d {v : X} (hv : v ∈ b.cap) : ‖pd v d‖ < (‖emissionTimescale‖ * ‖K‖)⁻¹ := by
  rw [← sub_add_cancel d p, map_add]
  trop [h.drift.small v hv, h.small v hv]

lemma exterior (hx : x ∈ b.dom) (hz : ‖B‖ < ‖z x‖) : d =ᶠ[𝓝 x] p := by
  filter_upwards [b.isOpen.mem_nhds hx, z.continuous.norm.continuousAt.eventually
    (lt_mem_nhds hz)]
  exact fun y hy hz => sub_eq_zero.mp (h.drift.support y hy hz)

lemma dt_late (hx : x ∈ b.dom) (ht : ¬Era (t x)) : dt d =ᶠ[𝓝 x] (0 : TrigonometricField b) := by
  filter_upwards [b.isOpen.mem_nhds hx,
    (isClosed_era.isOpen_compl.preimage t.continuous).mem_nhds ht] with y hy hy'
  simpa only [map_sub, h.dt, sub_zero, TrigonometricField.zero_apply] using h.drift.dt_plate y hy hy'

variable [Panel b]

lemma dt_rate (hx : x ∈ b.dom) :
    RateAt et ‖sig‖ (dt d) x (‖U‖ * ‖kd‖ * ‖emissionTimescale‖⁻¹) := by
  have h' := (h.drift.t.rateAt (Panel.rate_emissionTimescale le_rfl) hx).pd
  rw [map_sub, h.dt, sub_zero] at h'
  exact h'.mono (by trop []) (by trop []) (by trop [h.drift.bound])

lemma dz_rate (hx : x ∈ b.dom) :
    RateAt ez ‖eraR‖ (dz d) x (‖U‖ * ‖kd‖ * ‖L‖⁻¹) := by
  have h' := (h.drift.zL.rateAt (Panel.rate_z (by trop [])) hx).pd
  rw [map_sub, h.dz, sub_zero] at h'
  exact h'.mono (by trop []) (by trop []) (by trop [h.drift.bound])

lemma t_rate (w : Width) (hx : x ∈ b.dom) : RateAt et w.tRate d x ‖d x‖ :=
  rateAt_step le_rfl <| (h.dt_rate hx).mono (norm_nonneg _) w.sig_le_tRate
    (by trop [h.le_norm hx, w.sig_le_tRate])

lemma z_rate (w) (hx : x ∈ b.dom) : RateAt ez (eRate w (t x) (z x)) d x ‖d x‖ := by
  rcases le_or_gt ‖z x‖ ‖B‖ with hz | hz
  · rw [eRate_eq w _ hz]
    have he := eraRate_lower w (t x)
    exact rateAt_step le_rfl <| (h.dz_rate hx).mono (norm_nonneg _) he
      (by trop [h.le_norm hx, he])
  · have he := h.exterior hx hz
    rw [he.eq_of_nhds]
    exact RateAt.congr hx hx he (.of_pd_eq_zero (eRate_pos ..).le h.dz)

lemma tSlow (w) : TSlow w 0 d :=
  tSlow_zero.mpr ⟨‖d‖, fun _ hx =>
    (h.t_rate w hx).mono_amp w.tRate_pos.le (norm_apply_le ..)⟩

lemma zSlow (w) : ZSlow w 0 d :=
  zSlow_zero.mpr ⟨‖d‖, fun _ hx =>
    (h.z_rate w hx).mono_amp (eRate_pos ..).le (norm_apply_le ..)⟩

end OK

/-! ## Carrier frequency bounds -/

/-- Lower bound on the carrier denominator. -/
def gap (w : Width) (i : Label) := max (‖w.κ i‖ * ‖U‖) ‖Label.ω i‖

lemma gap_high (w : Width) (hi : ¬i.low) : ‖w.κ i‖ ≤ gap w i := by
  rw [w.norm_κ_eq hi, ← Label.norm_ω_eq_norm_k hi]
  exact le_max_right ..

lemma tRate_lt (hi : w.κ i ≠ 0) : w.tRate < gap w i := by
  by_cases hl : i.low
  · refine lt_of_lt_of_le ?_ (le_max_left ..)
    cases w with
    | narrow =>
      rw [Width.tRate_narrow]
      trop [Width.one_le_norm_κ hi]
    | wide => exact (hi (Width.κ_wide_low hl)).elim
  · exact (w.tRate_lt_one.trans (Width.one_lt_norm_κ w hl)).trans_le (gap_high w hl)

lemma gap_pos (hi : w.κ i ≠ 0) : 0 < gap w i := w.tRate_pos.trans (tRate_lt hi)

/-! ## Denominator and reciprocal -/

def den (w : Width) (i : Label) (d : TrigonometricField b) :=
  (cI * w.κ i) • d - const (cI * Label.ω i)

def invDen (w : Width) (i : Label) (d : TrigonometricField b) :=
  Ring.inverse (den w i d)

lemma norm_i_mul (a : 𝓡) : ‖cI * a‖ = ‖a‖ := by
  rw [norm_mul, norm_cI, one_mul, norm_algebraMap']

omit [Frame X] in
lemma norm_den (w i) (d : TrigonometricField b) (x : X) :
    ‖den w i d x‖ = ‖↑(w.κ i) * d x - Label.ω i‖ := by
  rw [den, TrigonometricField.sub_apply,
    TrigonometricField.smul_apply, smul_eq_mul, const_apply, mul_assoc,
    ← mul_sub, norm_mul, norm_cI, one_mul]

namespace OK
variable (h : OK p d)
include h

lemma detuned (w : Width) (hx : x ∈ b.dom) (i : Label) :
    max (‖w.κ i‖ * ‖d x‖) ‖Label.ω i‖ ≤ ‖den w i d x‖ := by
  -- d differs from p by an infinitesimal.
  have hj := h.drift.bound
  have hi : ‖cre ((d - p) x)‖ < 1 :=
    ((norm_cre_le _).trans ((d - p).norm_apply_le x)).trans_lt (hj.trans_lt (by trop []))
  have hd : cre (d x) ∉ Icc (9 / 10) (21 / 10) := by
    have hb : |cre ((d - p) x)| < 3 / 20 := col_abs_lt (by norm_num) (by trop [hi])
    rw [TrigonometricField.sub_apply, map_sub, abs_lt] at hb
    intro he
    apply h.away x hx
    constructor
    · linear_combination he.1 + hb.2
    · linear_combination he.2 + hb.1
  rw [norm_den, ← ofReal_cre_apply h.real_d, ← map_mul, ← map_sub,
    norm_algebraMap', norm_algebraMap']
  apply ge_of_eq
  cases w with
  | narrow => exact Label.detuned hd i
  | wide =>
    rw [Width.κ_wide, ← Width.k_clean]
    exact Label.detuned hd (Label.ofTL (Label.tl i))

lemma gap_le (w i) (x : X) (hx : x ∈ b.dom) : gap w i ≤ ‖den w i d x‖ := by
  unfold gap
  trop [h.detuned w hx i, h.le_norm hx]

variable (hi : w.κ i ≠ 0)
include hi

lemma unit : IsUnit (den w i d) := by
  refine isUnit_of_pd (gap_pos hi) (h.gap_le w i) ?_
  intro v hv
  rw [den, map_sub, pd_const, sub_zero, map_smul, norm_smul, norm_i_mul, gap]
  trop [h.small_d hv]

lemma cancel : den w i d * invDen w i d = 1 :=
  Ring.mul_inverse_cancel _ (h.unit hi)

lemma norm_inv : ‖invDen w i d‖ ≤ (gap w i)⁻¹ :=
  norm_inverse_le (h.unit hi) (gap_pos hi) (h.gap_le w i)

/-- Crucial compensation: even when its norm is huge, d is still
offset by the reciprocal. -/
lemma coupling (hx : x ∈ b.dom) : ‖invDen w i d x‖ * ‖d x‖ ≤ ‖w.κ i‖⁻¹ := by
  rw [invDen, inverse_apply (h.unit hi)]
  trop [h.detuned w hx i, Width.one_le_norm_κ hi]

lemma inv_rate (hx : x ∈ b.dom) {v : X} {r : ℝ} (hr : 0 < r)
    (hd : RateAt v r d x ‖d x‖) :
    RateAt v r (invDen w i d) x ‖invDen w i d‖ := by
  refine RateAt.mono_amp ?_ hr.le (norm_apply_le _ x)
  apply RateAt.inverse _ (h.unit hi) hx hr
  have hgap := h.detuned w hx i
  refine RateAt.sub ((hd.smul _).mono_amp hr.le ?_)
    ((RateAt.const hr.le _).mono_amp hr.le ?_)
  all_goals rw [norm_i_mul]
  · exact (le_max_left ..).trans hgap
  · exact (le_max_right ..).trans hgap

variable [Panel b]

lemma inv_tSlow : TSlow w 0 (invDen w i d) :=
  tSlow_zero.mpr ⟨_, fun _ hx => h.inv_rate hi hx w.tRate_pos (h.t_rate w hx)⟩

lemma inv_zSlow : ZSlow w 0 (invDen w i d) :=
  zSlow_zero.mpr ⟨_, fun _ hx => h.inv_rate hi hx (eRate_pos ..) (h.z_rate w hx)⟩

end OK

/-! ## Sweep on one coefficient with nonzero carrier -/

/-- Single label version of simultaneous `Macro` and `Silent`. -/
structure Band (w : Width) (i : Label) (f : TrigonometricField b) : Prop where
  t : TSlow w i f
  z : ZSlow w i f
  pre : f.Silent
  core : ZeroOn {x | ‖B‖ < ‖Frame.z x‖ * ‖w.κ i‖} f

lemma all_band {f : Packet b} : (∀ i, Band w i (f i)) ↔ f.Macro w ∧ f.Silent := by
  constructor
  · intro h
    refine ⟨⟨fun i => (h i).t, fun i => (h i).z, ?_⟩, fun i => (h i).pre⟩
    intro i x hx hn
    exact le_of_not_gt fun hz => hn ((h i).core _ hx hz)
  · rintro ⟨hf, hs⟩ i
    refine ⟨hf.t i, hf.z i, hs i, fun x hx hz => ?_⟩
    by_contra hn
    exact hz.not_ge (hf.core i _ hx hn)

namespace Band

lemma zero : Band w i (0 : TrigonometricField b) := ⟨.zero, .zero, .zero, fun _ _ _ => rfl⟩

lemma add (hf : Band w i f) (hg : Band w i g) : Band w i (f + g) :=
  ⟨hf.t.add hg.t, hf.z.add hg.z, hf.pre.add hg.pre, hf.core.add hg.core⟩

lemma sub (hf : Band w i f) (hg : Band w i g) : Band w i (f - g) :=
  ⟨hf.t.sub hg.t, hf.z.sub hg.z, hf.pre.sub hg.pre, hf.core.sub hg.core⟩

variable [Panel b]

lemma mul (hf : Band w i f) (ht : TSlow w 0 g) (hz : ZSlow w 0 g) : Band w i (g * f) := by
  refine ⟨?_, ?_, hf.pre.mul_left g, hf.core.mul_left g⟩
  · simpa only [zero_add] using ht.mul hf.t
  · simpa only [zero_add] using hz.mul hf.z

lemma pd (hf : Band w i f) (v : X) : Band w i (pd v f) := by
  refine ⟨hf.t.pd v, hf.z.pd v, hf.pre.pd v, hf.core.pd ?_ v⟩
  exact isOpen_lt continuous_const (Frame.z.continuous.norm.mul continuous_const)

end Band

variable [Panel b]

lemma closed_band : IsClosed {f : TrigonometricField b | Band w i f} := by
  have e (f : TrigonometricField b) : Band w i f ↔ TSlow w i f ∧ ZSlow w i f ∧ f.Silent ∧
      ZeroOn {x | ‖B‖ < ‖z x‖ * ‖w.κ i‖} f :=
    ⟨fun h => ⟨h.t, h.z, h.pre, h.core⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩
  simp only [e, ofPred_and]
  exact (isClosed_tSlow ..).inter ((isClosed_zSlow ..).inter
    (isClosed_silent.inter (isClosed_zeroOn _)))

/-- Residual after premultiplying the equation by the reciprocal. -/
def residual (w i) (d g : TrigonometricField b) := invDen w i d * adv d g - g

/-- Contraction factor: costs of temporal and axial envelope derivatives,
relative to the carrier denominator. -/
def factor (w : Width) (i : Label) :=
  max (w.tRate / gap w i) (w.zMax / ‖w.κ i‖)

lemma factor_lt (hi : w.κ i ≠ 0) : factor w i < 1 := by
  unfold factor
  trop [w.tRate_pos, tRate_lt hi, w.zMax_pos, Width.zMax_lt_norm_κ hi]

namespace OK
variable (h : OK p d) (hi : w.κ i ≠ 0)
include h hi

lemma residual_band (hg : Band w i g) : Band w i (residual w i d g) := by
  have ha : Band w i (adv d g) :=
    (hg.pd et).add ((hg.pd ez).mul (h.tSlow w) (h.zSlow w))
  exact (ha.mul (h.inv_tSlow hi) (h.inv_zSlow hi)).sub hg

omit [Panel b] in
lemma residual_eq (g : TrigonometricField b) :
    residual w i d g = invDen w i d * (dt g + (cI * Label.ω i) • g) +
      (invDen w i d * d) * (dz g - (cI * w.κ i) • g) := by
  have hc (c : 𝓒) : const c * g = c • g := (Algebra.smul_def c g).symm
  have he : adv d g - den w i d * g = dt g + (cI * Label.ω i) • g +
      d * (dz g - (cI * w.κ i) • g) := by
    rw [adv_eq, den, sub_mul, hc, mul_sub, mul_smul_comm, smul_mul_assoc]
    abel
  rw [mul_assoc, ← mul_add, ← he, mul_sub, ← mul_assoc,
    mul_comm _ (den ..), h.cancel hi, one_mul]
  rfl

variable {M : ℝ}

/-- Both residual contraction and axial Lipschitz bound, localized to a time ball
of the right rate: envelope derivative bounds reprice by interpolation. -/
lemma residual_local (hg : Band w i g)
    {s : 𝓡} (hb : ∀ y ∈ b.dom, ‖t y - s‖ < w.tRate⁻¹ → ‖g y‖ ≤ M)
    (hx : x ∈ b.dom) (ht : ‖t x - s‖ < w.tRate⁻¹) :
    ‖residual w i d g x‖ ≤ factor w i * M ∧ ‖dz g x‖ ≤ ‖w.κ i‖ * M := by
  have hb₀ := hb x hx ht
  have hz := hg.z.dz_sub hx fun _ _ => hb _ (Panel.setZ_dom hx) (by simpa using ht)
  have hh := hg.t.dt_add hx fun r hr hr' => hb _ (Panel.setT_dom hx hr') (by
    rw [t_setT, ← sub_add_sub_cancel r (t x) s]
    trop [hr, ht, w.tRate_pos])
  have hzr := hz.trans (mul_le_mul_of_nonneg_right (zRate_le ..) ((norm_nonneg _).trans hb₀))
  constructor
  · rw [factor, h.residual_eq hi g, TrigonometricField.add_apply,
      TrigonometricField.mul_apply, TrigonometricField.mul_apply,
      TrigonometricField.mul_apply]
    trop [(norm_apply_le _ x).trans (h.norm_inv hi),
      h.coupling hi hx, hzr, hh, hb₀,
      w.tRate_pos, w.zMax_pos, gap_pos hi]
  · rw [TrigonometricField.sub_apply, TrigonometricField.smul_apply] at hzr
    rw [← sub_add_cancel (dz g x) ((cI * w.κ i) • g x)]
    trop [hzr, hb₀, w.zMax_pos, Width.zMax_lt_norm_κ hi, norm_i_mul (w.κ i)]

omit h hi [Panel b] in
private lemma self_near (x : X) : ‖t x - t x‖ < w.tRate⁻¹ := by
  rw [sub_self, norm_zero]
  exact inv_pos.mpr w.tRate_pos

lemma residual_norm (hg : Band w i g) : ‖residual w i d g‖ ≤ factor w i * ‖g‖ :=
  TrigonometricField.norm_le fun _ hx =>
    (h.residual_local hi hg (fun _ _ _ => norm_apply_le ..) hx (self_near _)).1

/-- Sweep preserves the entire oscillatory class, including exact support. -/
lemma fld_band (hf : Band w i f) : Band w i (fld d f) := by
  let a := invDen w i d * f
  have ha : Band w i a := hf.mul (h.inv_tSlow hi) (h.inv_zSlow hi)
  obtain ⟨g, hg, he⟩ := solve closed_band Band.zero (factor_lt hi)
    (fun g (_ : Band w i g) => a - residual w i d g)
    (fun _ hg => ha.sub (h.residual_band hi hg))
    (fun g hg k hk => by
      rw [sub_sub_sub_cancel_left, norm_sub_rev]
      have hn := h.residual_norm hi (hg.sub hk)
      rwa [residual, map_sub, mul_sub, sub_sub_sub_comm] at hn)
  -- Fixed point solves the original equation; now raw uniqueness.
  suffices adv d g = f from (h.solves.eq_of hg.pre.still this) ▸ hg
  rw [residual, ← sub_add] at he
  have hr : a = invDen w i d * adv d g :=
    sub_eq_zero.mp (add_right_cancel (he.symm.trans (zero_add g).symm))
  have hm := congrArg (den w i d * ·) hr.symm
  change _ * (_ * _) = _ * (_ * f) at hm
  rwa [← mul_assoc, ← mul_assoc, h.cancel hi, one_mul, one_mul] at hm

lemma fld_local (hf : Band w i f) (hx : x ∈ b.dom)
    (hb : ∀ y ∈ b.dom, ‖t y - t x‖ < w.tRate⁻¹ → ‖(invDen w i d * f) y‖ ≤ M / ‖w.κ i‖) :
    ‖fld d f x‖ ≤ M ∧ ‖dz (fld d f) x‖ ≤ M := by
  let g := fld d f
  have hg : Band w i g := h.fld_band hi hf
  have hn := Width.one_le_norm_κ hi
  have hx' := self_near (w := w) x
  let a := M / ‖w.κ i‖
  have ha : 0 ≤ a := (norm_nonneg _).trans (hb x hx hx')
  have he : g = invDen w i d * f - residual w i d g := by
    have : adv d g = f := h.solves.adv_apply hf.pre.still
    rw [residual, this, sub_sub_cancel]

  -- Absorb the strictly contracting residual, working on the time ball.
  let P r := ∀ y ∈ b.dom, ‖t y - t x‖ < w.tRate⁻¹ → ‖g y‖ ≤ r
  have hp : AbsorptionTest P := .all fun _ => .all fun _ => .all fun _ => .bound _
  have loc : P a := by
    refine hp.absorb_max ha (factor_lt hi) ⟨‖g‖, fun _ _ _ => norm_apply_le ..⟩ ?_
    intro r _ hr y hy ht
    rw [he, TrigonometricField.sub_apply]
    exact (um_sub_max ..).trans (max_le_max (hb y hy ht)
      (h.residual_local hi hg hr hy ht).1)
  have ha' : ‖w.κ i‖ * a = M := mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hi)
  rw [← ha']
  exact ⟨(loc x hx hx').trans (le_mul_of_one_le_left ha hn),
    (h.residual_local hi hg loc hx hx').2⟩

/-- Local bound (on a time ball), at the price of dividing by the
stationary speed; in particular, no wake in this mode. -/
lemma carrier_local (hf : Band w i f) (hx : x ∈ b.dom)
    (hb : ∀ y ∈ b.dom, ‖t y - t x‖ < w.tRate⁻¹ → ‖f y‖ ≤ M) :
    ‖(p * fld d f) x‖ ≤ M ∧ ‖(p * dz (fld d f)) x‖ ≤ M := by
  have he : adv d p = 0 := by rw [adv_eq, h.dt, h.dz, mul_zero, add_zero]
  have hfp := hf.mul (h.toFlat.tSlow w) (h.toFlat.zSlow w)
  have hz : p * dz (fld d f) = dz (p * fld d f) := by
    rw [pd_mul, h.dz, zero_mul, zero_add]
  rw [hz, ← h.solves.mul he hf.pre.still]
  apply h.fld_local hi hfp hx
  intro y hy ht
  rw [TrigonometricField.mul_apply, TrigonometricField.mul_apply]
  trop [h.coupling hi hy, h.norm_le hy, hb y hy ht]

lemma fld_carrier (hf : Band w i f) :
    ‖p * fld d f‖ ≤ ‖f‖ ∧ ‖p * dz (fld d f)‖ ≤ ‖f‖ := by
  rw [TrigonometricField.norm_le_iff, TrigonometricField.norm_le_iff]
  simp only [← forall_and]
  exact fun _ hx => h.carrier_local hi hf hx fun _ _ _ => norm_apply_le ..

omit hi in
lemma fld_high (hf : Band w i f) (hl : ¬i.low) :
    ‖fld d f‖ ≤ ‖f‖ ∧ ‖dz (fld d f)‖ ≤ ‖f‖ := by
  have hk := Width.one_lt_norm_κ w hl
  have hi := norm_pos_iff.mp (zero_lt_one.trans hk)
  rw [TrigonometricField.norm_le_iff, TrigonometricField.norm_le_iff]
  simp only [← forall_and]
  intro x hx
  apply h.fld_local hi hf hx
  intro y _ _
  rw [TrigonometricField.mul_apply]
  trop [(norm_apply_le _ y).trans (h.norm_inv hi), norm_apply_le f y, hk, gap_high w hl]

end OK

end HarmonicTransfer.InverseSweeps

end

end OAI.MathematicalPhysics.NavierStokes
