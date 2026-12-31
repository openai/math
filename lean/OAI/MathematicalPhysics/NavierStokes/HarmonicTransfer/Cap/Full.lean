module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Cap.Kiln.Poured
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Cap.Engraved
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Rectification.PrescribingKWaveAmplitudes
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.EstimatePropagation.Rules
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.HorizontalRegularityOfLowPackets

/-! # Engraving the full cap

We finish the construction by implementing the chosen stencil with the
partner mechanism and checking the bookkeeping. We work in the following
order:
* Common amplitudes and the gap.
* Intensity account and assignment of beat amplitudes on slots.
* Placement on the actual lines and resulting pattern.
* Full steps: verification of realization and vanishing jet.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.StandardScale
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Cap.Kiln
open Analysis.AsymptoticField Set Rectification
open scoped FastPack

/-! ## Cap amplitude framework

Time modulation, the gap, and the passage from explicit functions
with jet estimates to fields of the required rates.
-/

section

abbrev coin (b : ℝ) := Real.exp (b * Ex.g)

variable [Scale] {a : 𝓡}

def windowT := {v : 𝓡 | ‖v‖ ≤ ‖sig‖⁻¹}
def window := windowT ×ˢ {v : 𝓡 | ‖v‖ ≤ ‖rho‖⁻¹}

theorem time_cap : timeTile.cap ⊆ windowT :=
  fun _ hv => (Time.mem_cap.mp hv).trans (by tfast)

theorem slab_cap : slab.cap ⊆ window :=
  fun _ hv => ⟨time_cap hv.1, le_trans (show _ ≤ ‖K‖⁻¹ from hv.2) (by tfast)⟩

variable (x : 𝓡 × 𝓡) (t : 𝓡)

private theorem window_id : PositiveOrderJetBound window (fun w => w) x window :=
  PositiveOrderJetBound.id ⟨show ‖(0 : 𝓡)‖ ≤ _ by tfast, show ‖(0 : 𝓡)‖ ≤ _ by tfast⟩ (Subset.refl _)

theorem window_t : PositiveOrderJetBound window Prod.fst x windowT :=
  (window_id x).fst

theorem window_z : PositiveOrderJetBound window Prod.snd x {v | ‖v‖ ≤ ‖W‖} :=
  (window_id x).snd.mono (fun _ hv => le_trans (show _ ≤ ‖rho‖⁻¹ from hv) (by tfast))

section
variable [Modulation]

theorem dash_pos : 0 < dash t := Modulation.pos _
theorem dash_low : coin (-0.005) ≤ ‖dash t‖ := Modulation.lower _
theorem dash_high : ‖dash t‖ ≤ 1 := (Modulation.jet _).norm

theorem dash_regular : Regular dash :=
  Modulation.reg.after ((RegularOn.const _).mul RegularOn.id)

theorem dash_rel : JetBound windowT dash t ‖dash t‖ := by
  have h : JetBound {v | ‖v‖ ≤ ‖J‖ * ‖sig‖⁻¹} dash t 1 := by
    refine (Modulation.jet _).comp_linear (x := t)
      (emissionTimescale⁻¹ • ContinuousLinearMap.id 𝓡 𝓡) ?_
    intro v hv
    change ‖emissionTimescale⁻¹ * v‖ ≤ _
    rw [mem_ofPred_eq] at hv
    spend2 [hv]
  exact (h.map.narrow (by tfast) (by tfast) ((dash_low t).trans' (by tfast))).cjet le_rfl

theorem dash_jet : JetBound windowT dash t 1 :=
  (dash_rel t).mono (dash_high t)

theorem spun_regular (a : 𝓡) : Regular (spun a) :=
  (((RegularOn.const _).mul ((RegularOn.const _).mul RegularOn.id)).wave).mul
    (((RegularOn.const _).mul (dash_regular.csqrt fun _ _ => dash_pos _)).ofReal)

theorem spun_jet (ha : ‖a‖ ≤ 1) : JetBound windowT (spun a) t (coin 0.9) := by
  have root : JetBound windowT (fun y => csqrt (dash y)) t 1 :=
    ((dash_rel t).csqrt (dash_pos _) le_rfl).mono
      (by rw [norm_csqrt (dash_pos _).le]; simpa using Real.sqrt_le_sqrt (dash_high t))
  have w : JetBound windowT (fun y => wave (-ν * (emissionTimescale⁻¹ * y))) t 1 := by
    refine (cjet_wave _).comp_linear (x := t)
      (-ν • emissionTimescale⁻¹ • ContinuousLinearMap.id 𝓡 𝓡) ?_
    intro v hv
    change ‖v‖ ≤ ‖sig‖⁻¹ at hv
    change ‖-ν * (emissionTimescale⁻¹ * v)‖ ≤ 1
    spend2 [hv]
  exact (w.mul (((JetBound.const _).mul root).ofReal)).mono (by
    rw [one_mul, mul_one, rotaryScale]
    spend2 [ha])

end

theorem add_small {b c : 𝓡} (hb : 0 < b) (hc : ‖c‖ < ‖b‖) :
    0 < b + c ∧ ‖b + c‖ = ‖b‖ := by
  exact ⟨neg_lt_iff_pos_add.mp (col_lt hb.le (by simpa)), um_add_eq_left hc⟩

section

structure Ready (f : (𝓡 × 𝓡) → 𝓒) : Prop where
  reg : Regular f
  jet x : JetBound window f x (coin 0.8)
  short x : ‖W‖ < ‖x.2‖ → f x = 0

variable {f : (𝓡 × 𝓡) → 𝓒}

namespace Ready

theorem zero : Ready (fun _ => 0) where
  reg := RegularOn.const _
  jet _ := (JetBound.const _).mono (by rw [norm_zero]; exact (Real.exp_pos _).le)
  short _ _ := rfl

def field (h : Ready f) : TrigonometricField slab :=
  .of f ⟨h.reg.mono (subset_univ _), _, fun y _ => (h.jet y).mono_set slab_cap⟩

theorem apply (h : Ready f) {x} (hx : x ∈ slab.dom) :
    h.field x = f x := TrigonometricField.of_apply _ _ hx

private theorem jet' (h : Ready f) : ∀ y ∈ slab.dom, JetBound window h.field y (coin 0.8) := by
  intro y hy
  refine (h.jet y).congr ?_
  filter_upwards [slab.isOpen.mem_nhds hy] with z hz
  exact h.apply hz

theorem size (h : Ready f) : ‖h.field‖ ≤ coin 0.8 :=
  TrigonometricField.norm_le fun y hy => (h.jet' y hy).norm

theorem rateT (h : Ready f) : h.field.Rate Frame.et (fun _ => ‖sig‖) := by
  refine ⟨_, fun y hy => TrigonometricField.rateAt_of_jet hy (by tfast) (h.jet' y hy) fun s hs => ?_⟩
  simpa [window, windowT, Frame.et, Prod.smul_mk, Real.exp_nonneg] using hs

theorem rateZ (h : Ready f) : h.field.Rate Frame.ez (fun _ => ‖rho‖) := by
  refine ⟨_, fun y hy => TrigonometricField.rateAt_of_jet hy (by tfast) (h.jet' y hy) fun s hs => ?_⟩
  simpa [window, windowT, Frame.ez, Prod.smul_mk, Real.exp_nonneg] using hs

end Ready
end

/-! ### Gap -/

variable [Modulation]

def budget (t : 𝓡) := ‖dash t‖ * ‖outer‖

theorem budget_low : coin 1.005 ≤ budget t :=
  (mul_le_mul_of_nonneg_right (dash_low t) (norm_nonneg outer)).trans' (by tfast)

theorem budget_high : budget t ≤ ‖outer‖ :=
  mul_le_of_le_one_left (norm_nonneg _) (dash_high t)

variable [Capacity]

def bridge (t : 𝓡) := 2 * dash t * outer + 2 * basic

theorem bridge_regular : Regular bridge :=
  (((RegularOn.const _).mul dash_regular).mul (RegularOn.const _)).add (RegularOn.const _)

theorem bridge_jet : JetBound windowT bridge t ‖outer‖ :=
  ((((JetBound.const _).mul (dash_jet t)).mul (JetBound.const _)).add (JetBound.const _)).mono
    (max_le (by tfast) (by spend2 [norm_basic]))

theorem bridge_pos :
    0 < bridge t ∧ ‖bridge t‖ = budget t := by
  have e : ‖2 * dash t * outer‖ = budget t := by simp [budget]
  rw [← e]
  refine add_small (mul_pos (mul_pos (by norm_num) (dash_pos _)) (cpowN_pos _)) ?_
  rw [e]
  exact lt_of_lt_of_le (by spend2 [norm_basic]) (budget_low t)

def gap : TrigonometricField timeTile :=
  .of (fun y => bridge y) ⟨bridge_regular.ofReal.mono (subset_univ _), _,
    fun y _ => (bridge_jet y).ofReal.mono_set time_cap⟩

theorem gap_apply {t} (ht : t ∈ timeTile.dom) : gap t = (bridge t : 𝓒) :=
  TrigonometricField.of_apply _ _ ht

theorem gap_jet (ht : t ∈ timeTile.dom) : JetBound windowT gap t ‖outer‖ := by
  refine (bridge_jet t).ofReal.congr ?_
  filter_upwards [timeTile.isOpen.mem_nhds ht] using fun _ hy => gap_apply hy

theorem gap_size : ‖gap‖ ≤ ‖outer‖ :=
  TrigonometricField.norm_le fun y hy => (gap_jet y hy).norm

theorem gap_rate : Slow .narrow gap :=
  ⟨_, fun y hy => TrigonometricField.rateAt_of_jet hy (by tfast) (gap_jet y hy)
    (fun s hs => by simpa [windowT] using hs)⟩

theorem gap_real : star gap = gap := by
  ext t ht
  rw [TrigonometricField.star_apply, gap_apply ht, star_ofReal]

end

/-! ## Cap beat amplitudes and their intensity account

Here we specify the desired beat coefficients (before taper
and startup). Energy here refers to the partner self contribution
they produce. With two slots canceling out in the linear
terms we tune this energy to target.
-/

section

/-- Slots used in the construction.
Main slots: rotary and fast cosines. Fill slots: the two sides. -/
abbrev Main (r : ℕ) := Option (Fin r)
abbrev Slot (r : ℕ) := Main r ⊕ Bool

/-! ### Energy target -/

section
variable [Scale] [Modulation] (r : ℕ) (x : 𝓡 × 𝓡)

def desired := dash x.1 * base * (roof + lake r x.2)

theorem desired_regular : Regular (desired r) :=
  ((dash_regular.after RegularOn.id.fst).mul (RegularOn.const _)).mul
    ((RegularOn.const _).add ((regular_lake r).after RegularOn.id.snd))

theorem desired_jet : JetBound window (desired r) x (budget x.1) :=
  ((((dash_rel _).comp (window_t x)).mul (JetBound.const _)).mul
    ((JetBound.const _).add ((lake_jet r _).comp (window_z x)))).mono
    (by rw [max_eq_left room_strict.le, mul_assoc, roof_mul, budget])

theorem desired_pos : 0 < desired r x ∧ ‖desired r x‖ = budget x.1 := by
  obtain ⟨p, n⟩ := add_small roof_pos ((lake_jet r x.2).norm.trans_lt room_strict)
  refine ⟨mul_pos (mul_pos (dash_pos _) base_pos) p, ?_⟩
  rw [desired, norm_mul, n, norm_mul, mul_assoc, roof_mul, budget]

end

variable [Scale] {r : ℕ} {x : 𝓡 × 𝓡} {k a : 𝓡}

/-! ### Beat to partner -/

section
variable [Capacity]

def exchange (i : trios.Idx) := (beatWeight i * carrierAmp)⁻¹

def price (i : trios.Idx) := beatWeight i * exchange i ^ 2

def energy (i : trios.Idx) (c : 𝓒) := price i * cre (c * star c)

theorem rate_pos (i) : 0 < beatWeight i := by
  refine lt_of_le_of_ne (by unfold beatWeight; positivity) ?_
  intro e
  have := norm_beatWeight i
  rw [← e, norm_zero] at this
  exact zero_ne_one this

theorem exchange_pos (i) : 0 < exchange i :=
  inv_pos.mpr (mul_pos (rate_pos i) (cpowN_pos _))

theorem price_pos (i) : 0 < price i :=
  mul_pos (rate_pos i) (pow_pos (exchange_pos i) _)

theorem exchange_norm (i) : ‖exchange i‖ = coin (-0.5) := by
  rw [exchange, norm_inv, norm_mul, norm_beatWeight]
  tfast

theorem price_norm (i) : ‖price i‖ = coin (-1) := by
  rw [price, norm_mul, norm_pow, norm_beatWeight, exchange_norm]
  tfast

/-- Partner amplitude from a desired beat coefficient. -/
def spendOn (i : trios.Idx) (c : 𝓒) (z : 𝓡) : 𝓒 :=
  exchange i * star (c * cut z)

theorem cross (i) (c : 𝓒) (z : 𝓡) :
    (beatWeight i * carrierAmp) • star (spendOn i c z) = c * cut z := by
  have h := (mul_pos (rate_pos i) (cpowN_pos (Ex.g / 2))).ne'
  rw [spendOn, star_mul', star_ofReal, star_star,
    Algebra.smul_def, ← mul_assoc, ← map_mul,
    exchange, mul_inv_cancel₀ h, map_one, one_mul]

theorem intensity (i) (c : 𝓒) (z : 𝓡) :
    beatWeight i • (spendOn i c z * star (spendOn i c z)) =
      (↑(energy i c * cut z ^ 2) : 𝓒) := by
  have h : star (c * star c) = c * star c := by simp [star_mul]
  simp [spendOn, energy, price, Algebra.smul_def, ofReal_cre h]
  ring

theorem ready (i) {f : (𝓡 × 𝓡) → 𝓒} (hr : Regular f)
    (hj : ∀ x, JetBound window f x (coin 1.1)) :
    Ready (fun x => spendOn i (f x) x.2) where
  reg := (RegularOn.const _).mul (hr.mul ((regular_cut.after RegularOn.id.snd).ofReal)).star
  jet x :=
    (((JetBound.const _).ofReal).mul
      ((hj x).mul (((cut_jet _).comp (window_z x)).ofReal)).star).mono
      (by rw [exchange_norm]; tfast)
  short x h := by simp [spendOn, cut_exterior h]

theorem energy_real (i) (c : 𝓡) : energy i c = price i * c ^ 2 := by
  rw [energy, star_ofReal, ← map_mul, cre_ofReal, sq]

end

/-! ### Scheduling -/

variable [Modulation]

def fastCoeff (j : Fin r) (t : 𝓡) : 𝓡 :=
  (note j * 2⁻¹ * base) * dash t

def coeff (k a : 𝓡) : Main r → (𝓡 × 𝓡) → 𝓒
  | none => fun x => pulseCoeff (r + 1) k * spun a x.1
  | some j => fun x => fastCoeff j x.1

theorem coeff_regular (k a : 𝓡) (j : Main r) : Regular (coeff k a j) := by
  cases j
  · exact (RegularOn.const _).mul ((spun_regular a).after RegularOn.id.fst)
  · exact ((RegularOn.const _).mul (dash_regular.after RegularOn.id.fst)).ofReal

theorem coeff_jet (h : Tune r k a) (j : Main r) (x) :
    JetBound window (coeff k a j) x (coin 0.9) := by
  cases j
  · exact ((JetBound.const _).mul ((spun_jet _ h.unit).comp (window_t x))).mono
      (by rw [pulseCoeff_norm _ h.k_norm, one_mul])
  · exact (((JetBound.const _).mul ((dash_jet _).comp (window_t x))).ofReal).mono
      (by rw [mul_one]; spend2 [note_norm])

variable [Capacity] (loc : Slot r → trios.Idx)

def joint := price (loc (.inr true)) + price (loc (.inr false))

def spent (k a : 𝓡) (x : 𝓡 × 𝓡) :=
  ∑ j : Main r, energy (loc (.inl j)) (coeff k a j x)

def remain (k a : 𝓡) (x : 𝓡 × 𝓡) := desired r x - spent loc k a x

def payout (k a : 𝓡) (x : 𝓡 × 𝓡) :=
  csqrt ((joint loc)⁻¹ * remain loc k a x)

omit [Modulation] in
theorem joint_pos : 0 < joint loc := add_pos (price_pos _) (price_pos _)

omit [Modulation] in
theorem joint_norm : ‖joint loc‖ = coin (-1) := by
  rw [joint, norm_add_of_nonneg (price_pos _).le (price_pos _).le, price_norm, price_norm, max_self]

theorem spent_regular (k a) : Regular (spent loc k a) :=
  RegularOn.sum fun j _ => (RegularOn.const _).mul
    ((coeff_regular k a j).mul (coeff_regular k a j).star).cre

variable (h : Tune r k a)
include h

theorem spent_jet (x) : JetBound window (spent loc k a) x (coin 0.8) :=
  JetBound.sum (Real.exp_pos _).le fun j _ =>
    ((JetBound.const _).mul ((coeff_jet h j x).mul (coeff_jet h j x).star).cre).mono
      (by rw [price_norm]; tfast)

theorem remain_jet (x) :
    JetBound window (remain loc k a) x (budget x.1) :=
  ((desired_jet _ _).sub (spent_jet loc h x)).mono
    (max_le le_rfl ((budget_low x.1).trans' (by tfast)))

theorem remain_pos (x) :
    0 < remain loc k a x ∧ ‖remain loc k a x‖ = budget x.1 := by
  obtain ⟨p, n⟩ := desired_pos r x
  rw [remain, sub_eq_add_neg, ← n]
  refine add_small p ?_
  rw [norm_neg, n]
  exact (spent_jet loc h x).norm.trans_lt (lt_of_lt_of_le (by tfast) (budget_low _))

private theorem root_pos (x) : 0 < (joint loc)⁻¹ * remain loc k a x :=
  mul_pos (inv_pos.mpr (joint_pos loc)) (remain_pos loc h x).1

theorem payout_sq (x) :
    joint loc * payout loc k a x ^ 2 = remain loc k a x := by
  rw [payout, sq_csqrt (root_pos loc h x).le, mul_inv_cancel_left₀ (joint_pos loc).ne']

theorem payout_regular : Regular (payout loc k a) :=
  ((RegularOn.const _).mul ((desired_regular _).sub (spent_regular _ _ _))).csqrt
    fun _ _ => root_pos loc h _

theorem payout_jet (x) : JetBound window (payout loc k a) x (coin 1.1) := by
  have p := root_pos loc h x
  refine (((JetBound.const _).mul (remain_jet loc h x)).csqrt p
    (by rw [norm_mul, (remain_pos loc h x).2])).mono ?_
  rw [norm_csqrt p.le, norm_mul, (remain_pos loc h x).2]
  exact (Real.sqrt_le_iff).mpr ⟨(Real.exp_pos _).le,
    (mul_le_mul_of_nonneg_left (budget_high x.1) (norm_nonneg _)).trans
      (by rw [norm_inv, joint_norm]; tfast)⟩

omit h

def grant (k a : 𝓡) : Slot r → (𝓡 × 𝓡) → 𝓒
  | .inl j => coeff k a j
  | .inr true => fun x => payout loc k a x
  | .inr false => fun x => (-payout loc k a x : 𝓡)

include h

theorem grant_ready (j : Slot r) :
    Ready (fun x => spendOn (loc j) (grant loc k a j x) x.2) := by
  rcases j with j | (_ | _)
  · exact ready _ (coeff_regular _ _ j) (fun x => (coeff_jet h j x).mono (by tfast))
  · exact ready _ (payout_regular loc h).neg.ofReal (fun x => (payout_jet loc h x).neg.ofReal)
  · exact ready _ (payout_regular loc h).ofReal (fun x => (payout_jet loc h x).ofReal)

theorem grant_bill (x) :
    ∑ j : Slot r, energy (loc j) (grant loc k a j x) = desired r x := by
  rw [Fintype.sum_sum_type, Fintype.sum_bool, grant, grant,
    energy_real, energy_real, neg_sq, ← add_mul]
  change spent loc k a x + joint loc * _ = _
  rw [payout_sq loc h, remain, add_sub_cancel]

end

/-! ## Assembling the cap pattern

The slot map from the amplitude construction is instantiated
using the extra lines of Capacity. Main slots give the rotary
and fast cosine frequencies; the fill slots have the same
beat frequency so their linear contributions cancel.
-/

section

/-! ### Allocating lines -/

section
variable {r : ℕ}

def pitch : Slot r → ℕ
  | .inl none => 0
  | .inl (some j) => j.val
  | .inr _ => r

def mode : Slot r → ℕ
  | .inl none => r + 1 + 1
  | _ => 0

def leaf : Slot r → Fin 3
  | .inr false => 2
  | _ => 1

variable [Capacity] (hr : r + 1 ≤ Capacity.extra)
include hr

theorem limits (j : Slot r) :
    mode j < Capacity.extra + 2 ∧ pitch j < Capacity.extra + 1 := by
  rcases j with (_ | j) | b <;> simp only [mode, pitch] <;> omega

def probe (j : Slot r) : Probe Capacity.extra :=
  (⟨mode j, (limits hr j).1⟩, ⟨pitch j, (limits hr j).2⟩)

def site (j : Slot r) : trios.Idx :=
  ((.inr (probe hr j), false), leaf j)

theorem site_inj : Function.Injective (site hr) := by
  intro i j e
  have p : probe hr i = probe hr j :=
    Sum.inr.inj (congrArg (fun x => x.1.1) e)
  have m : mode i = mode j := congrArg (fun x => x.1.val) p
  have k : pitch i = pitch j := congrArg (fun x => x.2.val) p
  have l : leaf i = leaf j := congrArg Prod.snd e
  clear e p
  rcases i with (_ | i) | b <;> rcases j with (_ | j) | c
  all_goals simp [mode, pitch, leaf] at *
  all_goals try omega
  cases b <;> cases c <;> simp at *

theorem site_leaf (j : Slot r) : (site hr j).2 ≠ 0 := by
  change leaf j ≠ 0
  unfold leaf
  split <;> decide

theorem site_mode (j : Slot r) : Label.m (beat (site hr j)) = mode j := by
  change (mode j : ℤ) - 0 = _
  rw [sub_zero]

theorem site_k [Scale] (j : Slot r) :
    Label.k (beat (site hr j)) = fixed (pitch j + 1 + Real.sqrt 2 * mode j) := by
  rw [(beat_low _).k_eq]
  congr 1
  change ((0 - -(pitch j + 1) : ℚ) : ℝ) + Real.sqrt 2 * Label.m (beat (site hr j)) = _
  rw [site_mode, zero_sub, neg_neg]
  push_cast
  rfl

end

variable [Scale]

def tenor (r : ℕ) := fixed (1 + Real.sqrt 2 * ((r + 1 + 1 : ℕ) : ℝ))

theorem tenor_tune (r : ℕ) :
    ∃ a, Tune r (tenor r) a := by
  refine tune r (Arch.fixed_left _) ?_
  rw [← fixed_one, tenor, fixed_le]
  exact le_add_of_nonneg_right (by positivity)

/-! ### Backdrop -/

variable [Capacity] {r : ℕ}

structure Design (r : ℕ) where
  room : r + 1 ≤ Capacity.extra
  a : 𝓡
  ok : Tune r (tenor r) a

namespace Design
variable (d : Design r)

def loc := site d.room

variable [Modulation]

def amplitude := grant d.loc (tenor r) d.a

def item (j : Slot r) : TrigonometricField slab :=
  (grant_ready d.loc d.ok j).field

theorem item_apply (j) {x} (hx : x ∈ slab.dom) :
    d.item j x = spendOn (d.loc j) (d.amplitude j x) x.2 :=
  Ready.apply _ hx

def aux : trios.Idx → TrigonometricField slab :=
  Function.extend d.loc d.item (fun _ => 0)

theorem here (j : Slot r) : d.aux (d.loc j) = d.item j :=
  (site_inj d.room).extend_apply _ _ _

theorem away {i} (hi : i ∉ range d.loc) : d.aux i = 0 :=
  Function.extend_apply' _ _ _ hi

theorem good (i) : ∃ f, ∃ h : Ready f, d.aux i = h.field := by
  by_cases hi : i ∈ range d.loc
  · obtain ⟨j, rfl⟩ := hi
    exact ⟨_, _, d.here j⟩
  · refine ⟨_, Ready.zero, ?_⟩
    rw [d.away hi]
    ext x hx
    rw [Ready.apply _ hx, TrigonometricField.zero_apply]

@[implicit_reducible] def backdrop : Backdrop where
  aux := d.aux
  aux_root i hi := d.away (by rintro ⟨j, rfl⟩; exact site_leaf _ j hi)
  aux_short i x hx h := by
    obtain ⟨f, hf, e⟩ := d.good i
    rw [e, hf.apply hx, hf.short _ h]
  aux_size i := by obtain ⟨_, h, e⟩ := d.good i; rw [e]; exact h.size
  aux_rateT i := by obtain ⟨_, h, e⟩ := d.good i; rw [e]; exact h.rateT
  aux_rateZ i := by obtain ⟨_, h, e⟩ := d.good i; rw [e]; exact h.rateZ
  gap := gap
  gap_size := gap_size.trans (by tfast)
  gap_slow := gap_rate
  gap_real := gap_real

/-! ### Partner self -/

variable {x : 𝓡 × 𝓡}

private theorem self (hx : x ∈ slab.dom) :
    partnerSelf d.aux x = (↑(desired r x * cut x.2 ^ 2) : 𝓒) := by
  rw [← grant_bill d.loc d.ok, Finset.sum_mul, map_sum, partnerSelf, TrigonometricField.sum_apply]
  symm
  refine Fintype.sum_of_injective d.loc (site_inj d.room) _ _ (fun i hi => ?_) (fun j => ?_)
  · rw [d.away hi, zero_mul, smul_zero, TrigonometricField.zero_apply]
  · rw [TrigonometricField.smul_apply, TrigonometricField.mul_apply,
      TrigonometricField.star_apply, d.here, d.item_apply _ hx, intensity]
    rfl

def offset : TrigonometricField slab :=
  basic • 1 + partnerSelf d.aux - (2⁻¹ : 𝓡) • TrigonometricField.fst gap

private theorem offset_eval (hx : x ∈ slab.dom) :
    d.offset x = ↑(dash x.1 * base * ((roof + lake r x.2) * cut x.2 ^ 2 - roof)) := by
  rw [offset, TrigonometricField.sub_apply, TrigonometricField.add_apply,
    d.self hx, TrigonometricField.smul_apply, TrigonometricField.one_apply,
    TrigonometricField.smul_apply, TrigonometricField.fst_apply _ hx, gap_apply hx.1,
    Algebra.smul_def, mul_one, Algebra.smul_def, ← map_mul, ← map_add, ← map_sub]
  congr 1
  rw [desired, bridge, show outer = base * roof from (mul_div_cancel₀ _ base_pos.ne').symm]
  ring

/-! ### Linear terms -/

def run (j : Slot r) : Skt :=
  tone (beat (d.loc j)) ((beatWeight (d.loc j) * carrierAmp) • star (d.item j))

theorem run_mode (j : Slot r) : InMode (mode j) (d.run j) :=
  On.tone (site_mode d.room j) _

private theorem linear_eq : linear d.aux = ∑ j, both (d.run j) := by
  symm
  refine Fintype.sum_of_injective d.loc (site_inj d.room) _ _ (fun i hi => ?_) (fun j => ?_)
  · rw [d.away hi, star_zero, tone_zero, both_zero, smul_zero]
  · rw [d.here, run, tone_smul, both_smul]

omit [Capacity] [Modulation] in
private theorem total_tone (hx : x ∈ slab.dom)
    (l : Label) (hl : Label.low l) (f : TrigonometricField slab) :
    Pack.total (tone l f) x = wave (Label.k l * x.2) * f x := by
  conv_lhs =>
    rw [tone, Pack.total_single, ← tone_self, tone_apply _ _ hx, hl.ω_eq,
      neg_zero, zero_mul, zero_add]

private theorem total_run (j : Slot r) (hx : x ∈ slab.dom) :
    Pack.total (d.run j) x =
      wave (fixed (pitch j + 1 + Real.sqrt 2 * mode j) * x.2) *
        (d.amplitude j x * cut x.2) := by
  rw [run, total_tone hx _ (beat_low _), TrigonometricField.smul_apply, TrigonometricField.star_apply,
    d.item_apply _ hx, cross, loc, site_k]

def thread (j : Fin r) : Skt := both (d.run (.inl (some j)))

def seam : Skt := both (d.run (.inr true) + d.run (.inr false))

def sheet : Skt := dc d.offset + (∑ j, d.thread j) + d.seam

private theorem total_seam (hx : x ∈ slab.dom) : Pack.total d.seam x = 0 := by
  rw [seam, both, Pack.total_add, TrigonometricField.add_apply,
    Pack.total_star, TrigonometricField.star_apply,
    Pack.total_add, TrigonometricField.add_apply, d.total_run _ hx, d.total_run _ hx]
  simp [pitch, mode, amplitude, grant]

private theorem total_thread (hx : x ∈ slab.dom) (j : Fin r) :
    Pack.total (d.thread j) x =
      (↑(dash x.1 * base * (note j * ccos (Mix.freq j * x.2)) * cut x.2) : 𝓒) := by
  rw [thread, both, Pack.total_add, TrigonometricField.add_apply,
    Pack.total_star, TrigonometricField.star_apply,
    d.total_run _ hx, amplitude, grant, coeff, ← map_mul]
  have wk : fixed ((pitch (.inl (some j))) + 1 + Real.sqrt 2 * mode (.inl (some j))) =
      Mix.freq j := by
    simp [pitch, mode, Mix.freq, fixed_add]
  rw [wk]
  apply cext
  · rw [map_add, cre_star, cre_mul, cre_ofReal, cim_ofReal, cre_ofReal, ccos, fastCoeff]
    ring
  · rw [map_add, cim_star, add_neg_cancel, cim_ofReal]

private theorem total_sheet (hx : x ∈ slab.dom) :
    Pack.total d.sheet x = ↑(dash x.1 * base * flush r x.2) := by
  have sum : Pack.total (∑ j, d.thread j) = ∑ j, Pack.total (d.thread j) :=
    map_sum (Pack.totalL 𝓒) _ _
  rw [sheet, Pack.total_add, TrigonometricField.add_apply, d.total_seam hx, add_zero,
    Pack.total_add, TrigonometricField.add_apply, dc, Pack.total_single, d.offset_eval hx,
    sum, TrigonometricField.sum_apply]
  simp only [d.total_thread hx, ← map_sum, ← Finset.sum_mul, ← Finset.mul_sum, ← map_add]
  congr 1
  rw [flush, riff]
  ring

private theorem split :
    letI := d.backdrop
    centerpiece = d.sheet + both (d.run (.inl none)) := by
  let := d.backdrop
  show centerpiece = _
  rw [centerpiece, background, variation, show Backdrop.aux = d.aux from rfl,
    show Backdrop.gap = gap from rfl,
    sheet, offset, dc_sub, dc_add, dc_smul, dc_smul, dc_one,
    seam, both_add, d.linear_eq, Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_option]
  simp only [thread]
  abel

theorem mosaic :
    letI := d.backdrop
    Stencil r (tenor r) d.a centerpiece := by
  let := d.backdrop
  refine ⟨d.sheet, d.run (.inl none), ?_, ?_, d.split,
    fun x hx => ⟨d.total_sheet hx, ?_⟩⟩
  · have h {p : Skt} (hp : InMode 0 p) : InMode 0 (both p) :=
      On.both hp fun i hi => by rw [map_neg, hi, neg_zero]
    exact On.add
      ((On.dc (p := fun i => Label.m i = 0) (map_zero _) _).add
        (On.sum _ fun j _ => h (d.run_mode (.inl (some j)))))
      (h (On.add (d.run_mode (.inr true)) (d.run_mode (.inr false))))
  · simpa [Rotor.mode, mode] using d.run_mode (.inl none)
  · have k : fixed ((pitch (.inl (none : Main r))) + 1 +
        Real.sqrt 2 * mode (.inl (none : Main r))) = tenor r := by
      simp [pitch, mode, tenor]
    rw [d.total_run _ hx, k, amplitude, grant, coeff, pulse]
    ring

end Design

end

end HarmonicTransfer.Cap.Kiln

/-! ## Full cap steps -/

namespace HarmonicTransfer.Cap
open Analysis.AsymptoticField Set Filter Topology Bore
open scoped FastPack

section
variable [Scale]

open ContinuousLinearMap in
private theorem vanish [Modulation] {n} (c : Crown n) (b s : 𝓡) (v : AsymptoticVector3 → CV)
    (e : ∀ x ∈ bore, v x = cVec (b • c.velocity s x))
    (vs : List AsymptoticVector3) (hv : vs.length < n) :
    cds univ vs v 0 = 0 := by
  let L : AsymptoticVector3 →L[𝓡] CV := .pi fun i => cOfRealCLM.comp (b • ContinuousLinearMap.proj i)
  have nb := op_bore.mem_nhds zero_in_bore
  have h : v =ᶠ[𝓝 0] (fun x => L (c.velocity s x)) :=
    eventually_of_mem nb fun _ hx => e _ hx
  rw [cds_congr_nhds h vs, ((c.reg_velocity s).regAt nb).cdr.cds_clm,
    c.zero_velocity s vs hv, map_zero]

end

section

wvariable PlatformLaw Engraved Capacity.PortLaw

private theorem read_zero (t : 𝓡) (ht : t ∈ timeTile.dom) (l : ObsKey degree) :
    readProbe l (Packet.gz Rectification.pattern) t = 0 := by
  rw [← PlatformLaw.read_combine Rectification.pattern_macro.gz ht l]
  let v := Vel (Packet.gz Rectification.pattern)
  have vr : star v = v := by
    unfold v
    rw [← PlatformLaw.vel_star, ← Packet.gz_star, Rectification.pattern_real]
  have real (p : BX) : combine v p = cVec (combR v p) := by
    refine (cVec_re_of_star ?_).symm
    funext i
    rw [Pi.star_apply, ← Kiln.combine_star, vr]
  let s := t / emissionTimescale
  have st : emissionTimescale * s = t := mul_div_cancel₀ t (cpowN_pos _).ne'
  have hs : s ∈ slow := by show emissionTimescale * s ∈ timeTile.dom; rwa [st]
  have e := Engraved.realize s hs
  rw [st] at e
  have eqn : ∀ x ∈ bore, combine v (t, x) =
      cVec ((cre (Time.alpha t)) ^ 2 • Ornament.crown.velocity s x) := by
    intro x hx
    rw [real, ← e x hx]
  rw [observe, vanish Ornament.crown _ s _ eqn]
  · rfl
  rw [List.length_map]
  refine l.length_word_le.trans_lt ?_
  rw [Capacity.PortLaw.degree_eq]
  unfold Ex.port Ex.cap Params.K
  omega

end

theorem clear_step :
    WStep (PlatformLaw Rectification.BiasLaw Engraved Capacity.PortLaw)
      (: NoShade) := by
  filter_upwards with p
  intros
  constructor
  intro l
  rw [Rectification.BiasLaw.formula]
  ext t ht
  rw [TrigonometricField.smul_apply, read_zero t ht, smul_zero, TrigonometricField.zero_apply]

private theorem cast_velocity [Scale] [Modulation] {r s} (c : Crown r) (e : r = s) :
    (e ▸ c : Crown s).velocity = c.velocity := by
  subst s
  rfl

open Kiln

theorem full_step :
    WStep (Capacity.PortLaw PlatformLaw PhysicalExtension.Laws Modulation)
      (Ornament Backdrop : Engraved) := by
  filter_upwards with p
  intros
  obtain ⟨r, e⟩ : ∃ r, r + 1 = Ex.cap :=
    ⟨Ex.cap - 1, by unfold Ex.cap Params.K; omega⟩
  obtain ⟨a, h⟩ := tenor_tune r
  let d : Design r := ⟨e.le.trans Capacity.PortLaw.extra_ge, a, h⟩
  let b := d.backdrop
  have hd := divergence r h.k_norm
  let c := poured h hd
  let o : Ornament := ⟨e ▸ c⟩
  refine ⟨o, b, ?_, ?_, ?_, ?_, gap_size⟩
  · intro s hs x hx
    rw [show Ornament.crown.velocity = _ from cast_velocity c e]
    exact (Stencil.realize d.mosaic h hd hs hx)
  · intro s hs
    rw [show Backdrop.gap = gap from rfl, gap_apply hs, cre_ofReal, bridge,
      dash, inv_mul_cancel_left₀ (cpowN_pos _).ne']
  · intro t ht
    rw [show Backdrop.gap = gap from rfl, gap_apply ht, cre_ofReal]
    exact (bridge_pos t).1
  · intro t ht
    rw [show Backdrop.gap = gap from rfl, gap_apply ht, cre_ofReal, (bridge_pos t).2]
    exact budget_low _

end HarmonicTransfer.Cap

end

end OAI.MathematicalPhysics.NavierStokes
