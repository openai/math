module

public import OAI.Analysis.AsymptoticField.VectorOps
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Vertical.Sound.LoadingRRStabilityTest
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Vertical.Wrapper.PrincipalInversion
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Relay.Vessel
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.KPhaseEstimates
public import OAI.Analysis.AsymptoticField.PlanarIsometry.Basic


open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.Vertical.Sound

open Analysis.AsymptoticField Set PressureFeedback FinalInsertion Master Relay Wrapper Principal
open Matrix
open Real (exp)
open scoped FastCol Matrix Matrix.Norms.Elementwise Principal.Fast ShearAmplifier.Estimates

section

variable {i : Index} {j : Fin 17}

lemma real_iff : level i = j.val + 2 ↔ i ≠ probe ∧ slot i = j := by
  by_cases h : i = probe
  · simp [h, level_probe]
  · simp [real_level h, h, Fin.ext_iff]

lemma level_lead (j : Fin 17) : level (lead j) = j.val + 2 :=
  real_iff.mpr ⟨lead_ne j, slot_lead j⟩

lemma lead_only (ne : j ≠ 1) (h : level i = j.val + 2) : i = lead j :=
  (Master.sparse ne (real_iff.mp h).2).resolve_right (real_iff.mp h).1

lemma level_zero : level i = 0 ↔ i = probe := by
  simp [level]

lemma level_ne_one (i) : level i ≠ 1 := by
  unfold level; split <;> omega

lemma level_three : level i = 3 ↔ slot i = 1 :=
  (real_iff (j := 1)).trans ⟨And.right, fun hs =>
    ⟨fun eq => (by decide : slot probe ≠ 1) (eq ▸ hs), hs⟩⟩

lemma level_final : level i = 18 ↔ i = 17 := by
  change level i = (16 : Fin 17).val + 2 ↔ _
  rw [real_iff (j := 16), slot_eq_last]
  refine ⟨fun ⟨h, a⟩ => a.resolve_right h, ?_⟩
  rintro rfl; decide

end

/-! ## Ray setup -/

variable [Scale]

/-- Data which fix all the rates. -/
structure RateParameters where
  e : Ship
  x : AsymptoticVector3
  m : 𝓡
  ξ : 𝓡

namespace RateParameters

variable [p : Params] (r : RateParameters)

section

/-- Horizontal direction. -/
def dir := r.e.reed.axis (r.x 2)

/-- Vertical slope (in wavelength units). -/
def slope (i : Index) := r.e.reed.slope i (r.x 2)

/-- Phase derivative in label coordinates. -/
def grad (i : Index) := r.e.reed.grad i r.x

/-- Slope adjustment. -/
def scale (j : Fin 17) :=
  if j ≠ 1 ∧ j ≠ 16 ∧ ‖r.slope (lead j)‖ = ‖ShearAmplifier.α⁻¹‖ then r.slope (lead j) else 1

/-- Adjusted wavelength. -/
def span (j : Fin 17) := ell j.castSucc / r.scale j

abbrev lastFreq := ‖Master.pitch probe‖⁻¹

abbrev cost := ShearAmplifier.cap 811.88

/-- Encounter choice as in Wrapper; with normalized wavelengths.

Level convention (see Trip): level zero passive (probe treated
in carrier, not lattice); level 1 dummy; then one level per
real slot through level 18. We use "slot" to indicate a real slot (indexed from 0) or, in a
phrase like "leaf slot", to indicate what the principal packet uses
(index by level; the leaf level could be 1, and there's no probe in
the last slot).

Frequency ν prices the vertical twist frequency and (if probe mode
nonzero) also the last slot frequency. This simple choice works both
ways: nonzero probe will here force last-slot encounter, and by
horizontal frequency gaps any total physical frequency tested at
the encounter can afford this price (see `charge`). -/
def route : Route where
  n := 19
  ℓ q := r.span (index 15 q)
  ν := if r.m = 0 then ‖r.ξ‖ else max lastFreq ‖r.ξ‖
  E := ShearAmplifier.cap 811.9

/-- Normalized vertical shift. -/
def ρ := r.route.ℓ r.route.b * r.ξ

/-- Threshold for using the moderate (vs large shift) estimate. -/
def threshold (q : ℕ) :=
  if q = 18 then ShearAmplifier.cap 796.75 else exp (Expo.κ * 1.1)

/-- We might use the gauge.

In this regime need symbol rates elevated enough to exponentiate a
phase. But only through the leaf: the phase will be independent of
faster angles. We can use high rates on slower slots with no penalty
in active-slot lattice tests. And on the leaf itself, with no probe
and excluding level 3, the lattice is 1-parameter (or empty), safe
with larger windows. -/
structure Warm : Prop where
  ne : r.route.b ≠ 3
  probe : r.m = 0
  low : ‖r.ρ‖ ≤ threshold r.route.b

/-- Use elevated rate. -/
def Widen (q : ℕ) := q < r.route.b ∨ q = r.route.b ∧ r.Warm

open Classical in
/-- Maximal angular derivative cost for symbols in the algebra. -/
def rate (q : ℕ) :=
  if r.Widen q then ShearAmplifier.cap 811.85 else
  if q = 18 then ShearAmplifier.cap 796.5 else exp horiz

open Classical in
/-- Window for testing lattice frequencies (wider than rate). -/
def width (q : ℕ) :=
  if r.Widen q then ShearAmplifier.cap 811.86 else
  if q = 18 then ShearAmplifier.cap 796.9 else ShearAmplifier.cap 800

/-- Carrier shift of the ray. -/
def ζ := r.ξ • asymptoticUnitVec 2 + (2 * cpi * r.m) • r.grad probe

/-- Adjusted wave in packet units. -/
def k (i : Index) := r.span (slot i) • r.grad i

/-- Lane conditions and admissible frequencies on a lane. -/
structure Issued : Prop where
  reed : r.e.reed.Ready
  radius : ‖r.x‖ ≤ ShearAmplifier.cap 800
  lane (i) : Master.pitch i • r.grad i = r.e.reed.normal i (r.x 2)
  int : r.m ∈ cInt
  mode : ‖r.m‖ ≤ ‖ShearAmplifier.sp 1.28‖
  ne : r.m = 0 → r.ξ ≠ 0

/-! ## Basic properties and slot routing -/

lemma ell_slot (j : Fin 17) : r.route.ℓ (j.val + 2) = r.span j :=
  congrArg r.span (index_node (m := 15) j)

lemma ell_last : r.route.ℓ 18 = Master.pitch probe := by
  refine (r.ell_slot 16).trans ?_
  simp only [span, scale, ne_eq, not_true_eq_false, false_and, and_false, ↓reduceIte, div_one]
  rfl

lemma last_omega : r.route.ω 18 = lastFreq := by
  rw [Route.ω, r.ell_last]

lemma carrier_freq : ‖r.ξ‖ ≤ r.route.ν := by
  simp [route]; split <;> simp

lemma probe_freq (h : r.m ≠ 0) : lastFreq ≤ r.route.ν := by
  simp [route, h]

lemma normal {i} (h : i ≠ probe) : r.k i = r.route.ℓ (level i) • r.grad i := by
  rw [real_level h, ell_slot, k]

variable [Separated p]
attribute [local trop_rule] Phrase.norm_ell

lemma rates : Rates r.rate where
  one _ := by unfold rate; split_ifs <;> tfast
  high i := by
    by_cases hi : level i = 18
    · rw [rate, hi]
      have eq : Deck.angleRate i = p.B 796.5 := by rw [level_final.mp hi]; rfl
      rw [eq, ite_eq_left rfl]
      split <;> tfast
    rw [rate, ite_eq_right hi]
    unfold Deck.angleRate
    split_ifs <;> tfast

lemma widths (q) : r.width q ∈ Ioc (r.rate q) cost := by
  unfold width rate; split_ifs <;> constructor <;> tfast

omit [Separated p] in
lemma width_slot {i q} (wide : ¬r.Widen q) (here : level i = q) :
    r.width q ≤ ceiling i := by
  subst q
  have np : i ≠ probe := fun e =>
    wide (.inl ((level_zero.mpr e).symm ▸ r.route.leaf))
  rw [width, ite_eq_right wide, ceiling]
  have : 17 ≤ i ↔ level i = 18 := by
    rw [level_final]
    unfold Index probe at *
    omega
  simp only [this]
  exact le_rfl

lemma scale_size (j) : 1 ≤ ‖r.scale j‖ ∧ ‖r.scale j‖ ≤ ShearAmplifier.cap 801 := by
  rw [scale]
  split
  next h => rw [h.2.2]; constructor <;> tfast
  rw [norm_one]; constructor <;> tfast

lemma scale_ne (j) : r.scale j ≠ 0 :=
  norm_pos_iff.mp (one_pos.trans_le (r.scale_size j).1)

/-- `scale` = change of units from inherited to normalized
wavelength. Bridges packet frequency convention with symbol
frequency convention. -/
lemma pay (i) : r.scale (slot i) • r.k i = Master.pitch i • r.grad i := by
  rw [k, span, smul_smul, mul_div_cancel₀ _ (r.scale_ne _)]

lemma span_ne (j) : r.span j ≠ 0 :=
  div_ne_zero (Phrase.ell_pos _).ne' (r.scale_ne j)

lemma carrier_price : ShearAmplifier.cap 812 ≤ lastFreq := by
  trop [lin% Phrase.toll_low (slot probe).castSucc]

lemma costly (q) : ShearAmplifier.cap 812 ≤ r.route.ω q := by
  change _ ≤ ‖r.span (index 15 q)‖⁻¹
  unfold span
  trop [r.scale_size (index 15 q), lin% Phrase.toll_low (index 15 q).castSucc]

omit [Separated p] in
private lemma real_slot {q} (h : q ∈ r.route.real) : ∃ j : Fin 17, q = j.val + 2 :=
  (slot_cases (m := 16) (q := q) ((Nat.le_succ 1).trans h.1) h.2).resolve_left
    (by have := h.1; omega)

/-- On this special ray (used in unlocking the weak two-angle slot),
leaf is dummy so all real slots are fast. -/
lemma dummy (m : r.m = 0) (ξ : r.ξ = 1) : r.route.b = 1 := by
  rcases r.route.leaf.eq_or_lt with eq | lt
  · exact eq.symm
  have bound := r.route.slow lt
  have : r.route.ν = 1 := by simp [route, m, ξ]
  rw [this, one_mul] at bound
  exact False.elim <| not_lt.mpr ((r.costly _).trans bound)
    (by change ShearAmplifier.cap 811.9 ^ 24 < _; tfast)

namespace Issued

variable {r} (h : r.Issued)
include h

lemma ok : r.route.OK where
  start := by change 1 < 19; decide
  wave _ _ := r.span_ne _
  ν_pos := by
    by_cases z : r.m = 0
    · exact (norm_pos_iff.mpr (h.ne z)).trans_le r.carrier_freq
    · exact ((Real.exp_pos _).trans_le carrier_price).trans_le (r.probe_freq z)
  room := by change 1 < ShearAmplifier.cap 811.9; tfast
  pitch q hq u hu lt := by
    obtain ⟨i, rfl⟩ := r.real_slot hq
    obtain ⟨j, rfl⟩ := r.real_slot hu
    have ij : i.castSucc < j.castSucc := Fin.lt_def.mpr (Nat.lt_of_add_lt_add_right lt)
    rw [Route.ω, Route.ω, r.ell_slot, r.ell_slot, span, span]
    change _ * ShearAmplifier.cap 811.9 ^ 100 ≤ _
    trop [lin% Phrase.toll_lt ij, r.scale_size i, r.scale_size j]

/-- Nonzero probe forces last-slot encounter. -/
lemma terminal (m : r.m ≠ 0) : r.route.b = 18 := by
  have end' : r.route.b < 19 := h.ok.end_lt
  by_contra ne
  have fast := Route.fast (d := r.route) (q := 18)
    ⟨by omega, by change 18 < 19; decide⟩
  rw [r.last_omega] at fast
  trop [r.probe_freq m, fast, h.ok.basic]

/-- Any angular price (1/wavelength, excluding probe if
mode zero) survives in the packet price to the right of that
level or on it. This allows the errors specified by `Sound.Mist`
in the frozen packet. -/
lemma mist {q} (hq : q ∈ r.route.active) (i) (hi : level i ≤ q)
    (mode : i ≠ probe ∨ r.m ≠ 0) :
    0 < ‖Master.pitch i‖ ∧
    ‖Master.pitch i‖⁻¹ ≤ r.route.freq q * r.route.E ^ 25 := by
  refine ⟨norm_pos_iff.mpr (Phrase.ell_pos _).ne', ?_⟩
  let j := slot i
  have here : j.val + 2 ≤ q := by
    rcases mode with n | m
    · exact (real_level n ▸ hi)
    · exact le_trans (by omega) (h.terminal m ▸ hq.1 : 18 ≤ q)
  -- In paying this frequency, we may have changed slot frequencies
  -- by scaling, but in this direction that costs nothing.
  apply le_trans (b := r.route.ω (j.val + 2))
  · rw [Route.ω, r.ell_slot, span]
    trop [r.scale_size j]
  have low : 2 ≤ j.val + 2 := Nat.le_add_left ..
  rcases here.eq_or_lt with rfl | lt
  · trop [h.ok.high hq low, h.ok.low hq, h.ok.basic]
  · trop [h.ok.slower hq ⟨low, lt.trans hq.2⟩ lt, h.ok.low hq, h.ok.basic]

lemma grad (i) : ‖r.grad i‖ ≤ ShearAmplifier.cap 801 / ‖Master.pitch i‖ :=
  (Phrase.grad_jet h.reed i h.radius).norm

lemma mode_ceiling : ‖r.m‖ ≤ ceiling probe :=
  h.mode.trans (by change _ ≤ ShearAmplifier.cap 796.9; tfast)

lemma k (i) : ‖r.k i‖ ≤ r.route.E := by
  rw [RateParameters.k, span]
  change _ ≤ ShearAmplifier.cap 811.9
  trop [h.grad i, r.scale_size (slot i)]

attribute [local trop_rule] norm_asymptoticUnitVec

lemma shift : ‖r.ζ‖ ≤ r.route.ν * r.route.E := by
  change ‖_ + _‖ ≤ _ * ShearAmplifier.cap 811.9
  by_cases m : r.m = 0
  · rw [m, mul_zero, zero_smul, add_zero]
    trop [r.carrier_freq]
  · trop [r.probe_freq m, h.mode, r.carrier_freq, h.grad probe]

omit [Separated p] in
lemma unit : ‖r.dir‖ = 1 := h.reed.axis_norm _

end Issued
end

/-! ## Lattice bound, K ray

Build principal chart frequencies of a ray; verify its lattice
nonresonance (see Wrapper.Route, `Chart.Ready`). `charge` is the
key estimate, `Issued.ready` the conclusion.

The horizontal component alone pays each angular contribution,
including the probe. The slot frequency (carrier frequency
on leaf) is thereby paid, taking into account that the angular terms
pay themselves so can't cancel the vertical frequency cheaply. We
can use an extra-wide angular window on a single-angle slot with
zero probe mode.

Also record slope geometry for the last shear tilt and columns tilt.
-/

/-- Vertical component included at the leaf. -/
def lift (q : ℕ) := if q = r.route.b then r.ξ else 0

/-- Augment a slot frequency with the probe mode. -/
def full (a : Relay.Ang) := a + Pi.single probe r.m

/-- Physical frequency in a slot; the extra probe contribution
is zero except at the leaf. -/
def wavevector (q : ℕ) (a : Relay.Ang) :=
  r.lift q • asymptoticUnitVec 2 + (2 * cpi) • r.e.reed.combo (r.full a) r.x

/-- Lattice test for the principal chart. Faster than leaf:
nonzero lattice frequency (also probe absent). On leaf include
zero; include shift in forming wave vector. -/
structure Test (q : ℕ) (a : Relay.Ang) : Prop extends r.Issued where
  here : q ∈ r.route.active
  integers : ∀ i, a i ∈ cInt
  bound : ‖a‖ ≤ r.width q
  slot (i) : level i ≠ q → a i = 0
  active : q = r.route.b ∨ a ≠ 0

omit [Params] in
lemma full_other {i} (a) (ne : i ≠ probe) : r.full a i = a i := by
  simp [full, ne]

namespace Test

variable {r} {q : ℕ} {a : Relay.Ang} (h : r.Test q a)
include h

lemma real {i} (hi : level i = q) : i ≠ probe := by
  rintro rfl
  exact (show 0 < q from r.route.leaf.trans h.here.1).ne (level_probe.symm.trans hi)

lemma no_probe : a probe = 0 :=
  h.slot _ (fun hi => h.real hi rfl)

lemma probe_mode : r.full a probe = r.m := by simp [full, h.no_probe]

lemma full_int (i) : r.full a i ∈ cInt := by
  by_cases e : i = probe
  · rw [e, h.probe_mode]; exact h.int
  · rw [full_other r _ e]; exact h.integers i

lemma only (w : r.Warm) {i} (hi : r.full a i ≠ 0) : level i = q := by
  by_cases e : i = probe
  · rw [e, h.probe_mode] at hi
    exact (hi w.probe).elim
  rw [full_other r _ e] at hi
  exact not_not.mp fun ne => hi (h.slot _ ne)

variable [Separated p]

/-- Test the sum at this slot (including probe). No cancellation,
even horizontally: each angle's contribution is paid. For regular
widths use master frequency gaps. In the special wide window the
slot has at most one nonzero component: don't need frequency gaps. -/
lemma pair (i) :
    ‖r.full a i * freq i‖ ≤ ‖r.full a ⬝ᵥ freq‖ := by
  by_cases wide : r.Widen q
  swap
  · refine Phrase.pair _ h.full_int (fun j => ?_) i
    by_cases e : j = probe
    · rw [e, h.probe_mode]
      exact h.mode_ceiling
    rw [full_other r _ e]
    by_cases here : level j = q
    · exact ((norm_le_pi_norm ..).trans h.bound).trans (r.width_slot wide here)
    rw [h.slot _ here, norm_zero]
    unfold ceiling; split <;> exact Real.exp_nonneg _
  by_cases hi : r.full a i = 0
  · rw [hi, zero_mul, norm_zero]; exact norm_nonneg _
  -- Wide: at most one nonzero component (including probe).
  obtain ⟨leaf, w⟩ := wide.resolve_left (not_lt.mpr h.here.1)
  have here := h.only w hi
  have eq := here.symm.trans (real_level (h.real here))
  have ne : Master.slot i ≠ 1 :=
    fun e => w.ne (by rw [← leaf, eq, e]; rfl)
  rw [dotProduct, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  intro j _ diff
  refine mul_eq_zero.mpr (.inl ?_)
  by_contra hj
  exact diff ((lead_only ne ((h.only w hj).trans eq)).trans (lead_only ne (here.trans eq)).symm)

omit [Separated p] in
lemma horizontal : ‖r.full a ⬝ᵥ freq‖ ≤ ‖r.wavevector q a‖ := by
  refine le_trans ?_ (norm_hor_le _)
  rw [wavevector, map_add, map_smul, hor_asymptoticUnitVec_two,
    smul_zero, zero_add, map_smul, Phrase.combo_h]
  change _ ≤ ‖_ • _ • r.dir‖
  trop [h.unit]

attribute [local trop_rule] Phrase.norm_freq Phrase.norm_ell

lemma term (i) :
    ‖r.full a i‖ / ‖Master.pitch i‖ ≤ ShearAmplifier.cap 801 * ‖r.wavevector q a‖ := by
  trop [h.pair i, Phrase.gamma_lo i, h.horizontal]

lemma angular :
    ‖r.e.reed.combo (r.full a) r.x‖ ≤ ShearAmplifier.cap 802 * ‖r.wavevector q a‖ := by
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro i _
  change ‖_ • r.grad i‖ ≤ _
  trop [h.grad i, h.term i]

lemma vertical :
    ‖r.lift q‖ ≤ ShearAmplifier.cap 802 * ‖r.wavevector q a‖ := by
  have v : ‖r.lift q‖ =
      ‖r.wavevector q a - (2 * cpi) • r.e.reed.combo (r.full a) r.x‖ := by
    rw [wavevector, add_sub_cancel_right, norm_smul, norm_asymptoticUnitVec, mul_one]
  rw [v]
  trop [h.angular]

/-- Lower bound against all slot harmonics in the test: on leaf
even the carrier frequency ν is paid; faster, as required,
every nontrivial mode pays the slot frequency. -/
lemma charge :
    r.route.freq q ≤ ‖r.wavevector q a‖ * r.route.E := by
  change _ ≤ _ * ShearAmplifier.cap 811.9
  rw [Route.freq]
  split
  next leaf =>
    -- The vertical frequency's price pays the zero-probe case. Otherwise
    -- we must also pay the last slot, using the angular term for probe.
    have v := h.vertical
    rw [lift, ite_eq_left leaf] at v
    have vert : ‖r.ξ‖ ≤ ‖r.wavevector q a‖ * ShearAmplifier.cap 811.9 := by trop [v]
    change (if r.m = 0 then ‖r.ξ‖ else max lastFreq ‖r.ξ‖) ≤ _
    split
    · exact vert
    next nz =>
      refine max_le ?_ vert
      have term := h.term probe
      rw [h.probe_mode] at term
      trop [term, one_le_norm_int h.int nz]
  next fast =>
    obtain ⟨i, nz⟩ : ∃ i, a i ≠ 0 :=
      not_forall.mp fun z => h.active.resolve_left fast (funext z)
    have np : i ≠ probe := fun e => nz (e ▸ h.no_probe)
    have lev : level i = q := not_not.mp fun e => nz (h.slot i e)
    have term := h.term i
    rw [full_other r _ np] at term
    have ell : r.route.ℓ q = r.span (Master.slot i) := by
      rw [← lev, real_level np, ell_slot]
    rw [Route.ω, ell, span]
    trop [term, one_le_norm_int (h.integers i) nz, r.scale_size (Master.slot i)]

lemma zero_fast (fast : q ≠ r.route.b) : r.m = 0 := by
  by_contra ne
  have fin := h.terminal ne
  have le := h.here.1
  have lt : q < 19 := h.here.2
  omega

lemma wave :
    r.wavevector q a = (if q = r.route.b then r.ζ else 0) +
      ∑ i, (2 * cpi * a i) • r.grad i := by
  rw [wavevector]
  have e : r.e.reed.combo (r.full a) r.x =
      (∑ i, a i • r.grad i) + r.m • r.grad probe := by
    simp only [Reed.combo, full, RateParameters.grad, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single_of_mem probe (Finset.mem_univ _), Pi.single_eq_same]
    exact fun i _ ne => by rw [Pi.single_eq_of_ne ne, zero_smul]
  rw [e, smul_add, smul_smul, Finset.smul_sum]
  simp only [smul_smul]
  rw [add_comm (∑ _ : Index, _), ← add_assoc, lift]
  split
  · rfl
  next fast =>
    rw [h.zero_fast fast, mul_zero, zero_smul, zero_smul, add_zero]

/-- In adjusted slot units, physical frequency (including
vertical and probe shifts on the leaf) agrees with slot
lattice frequency plus shift. -/
lemma scaled :
    r.route.ℓ q • r.wavevector q a =
    (if q = r.route.b then r.route.ℓ q • r.ζ else 0) +
      ∑ i ∈ Finset.univ.filter (fun i => level i = q), (2 * cpi * a i) • r.k i := by
  rw [h.wave, smul_add, smul_ite, smul_zero, Finset.smul_sum, Finset.sum_filter]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  split
  next e =>
    rw [r.normal (h.real e), e, smul_comm]
  next ne =>
    rw [h.slot _ ne, mul_zero, zero_smul, smul_zero]

end Test

/-! ## Chart for any terrain at these rates -/

open Realm

variable {g : Deck} {d : Trip g} (R : Realm g.span Index)

section
omit [Params]

def constant (v : AsymptoticVector3) : Vec R.A :=
  fun i => algebraMap 𝓒 R.A (cVec v i)

variable {R}

lemma ve_constant (v : AsymptoticVector3) (t θ) :
    R.ve t θ (constant R v) = cVec v := by
  funext; simp [constant]

lemma fixed {v : AsymptoticVector3} {C} (h : ‖v‖ ≤ C) :
    Fixed (constant R v) ∧ ‖constant R v‖ ≤ C := by
  constructor
  · exact {
      real _ _ := by rw [ve_constant, star_cVec]
      free i x θ η _ := congrFun ((ve_constant v x θ).trans (ve_constant v x η).symm) i
      tube := by intros; rw [ve_constant, ve_constant] }
  · apply vec_norm_le ((norm_nonneg _).trans h)
    simpa only [ve_constant, norm_cVec] using fun _ _ => h

end

/-- Principal chart; carrier includes probe, angle packet treats
the probe coordinate passively. -/
def chart : Chart R where
  toRoute := r.route
  ζ := constant R r.ζ
  k i := constant R (r.k i)
  C := cost
  width := r.width

abbrev packet := (r.chart R).p

lemma ve_k (t θ i) : R.ve t θ ((r.packet R).k i) = cVec (r.k i) :=
  ve_constant ..

/-- Shift in each slot's frequency units. -/
def shift (q) := if q = r.route.b then r.route.ℓ q • r.ζ else 0

lemma ve_xi (q t θ) :
    R.ve t θ ((r.packet R).ξ q) = cVec (r.shift q) := by
  change R.ve _ _ (if q = r.route.b then _ else 0) = _
  unfold shift
  split
  · change R.ve _ _ (_ • constant _ _) = _
    rw [map_smul, ve_constant, map_smulₛₗ]
    rfl
  · rw [map_zero, map_zero]

lemma normal_k {i} (ne : i ≠ probe) (t θ) :
    R.ve t θ ((r.packet R).k i) =
      r.route.length (level i) • cVec (r.e.reed.grad i r.x) := by
  rw [ve_k, r.normal ne, map_smulₛₗ]; rfl

variable {r R} [Separated p]

/-- Principal slot frequency vector agrees with that computation.
Realm level convention as in Trip. -/
lemma mode_eq {q a} (h : r.Test q a) (tr : Terrain d r.rate R) (t θ) :
    R.ve t θ ((r.packet R).freqVec q a) = cVec (r.route.ℓ q • r.wavevector q a) := by
  have slot : R.slot q = Finset.univ.filter (fun i => level i = q) := by
    rw [Realm.slot, tr.lev]
  rw [Packet.freqVec, map_add, map_sum, r.ve_xi, h.scaled, map_add, map_sum, slot]
  simp only [map_smul, r.ve_k, map_smulₛₗ]
  rfl

/-- Chart is ready for use: including nonresonance (lower bound
powered by `Test.charge`) and reciprocal membership (constant
across time and angles here). -/
theorem Issued.ready (h : r.Issued) (tr : Terrain d r.rate R) : (r.chart R).Ready where
  toOK := h.ok
  end_eq := tr.n
  short := by change 19 ≤ 1000; decide
  angles := by rw [Fintype.card_fin]; decide
  dummy i := by rw [tr.lev]; exact level_ne_one i
  price := by change 1 < cost; tfast
  fee := by change cost ^ 1000000000 ≤ ShearAmplifier.cap 811.9; tfast
  width q := by rw [tr.rate]; exact r.widths q
  carrier := fixed h.shift
  waves i := fixed (h.k i)
  modes {q a} hq ha := by
    have test : r.Test q a :=
      ⟨h, hq, ha.integer, ha.bound, tr.lev ▸ ha.here, ha.active⟩
    constructor
    · intro t θ
      change r.route.freq q * ‖r.route.ℓ q‖ / r.route.E ≤ ‖R.ve _ _ ((r.packet R).freqVec q a)‖
      rw [mode_eq test tr, norm_cVec, norm_smul]
      trop [test.charge, h.ok.room]
    · change Packet.Reciprocal ((r.packet R).freqVec q a ⬝ᵥ (r.packet R).freqVec q a)
      simp only [Packet.Reciprocal, eval_dotProduct, mode_eq test tr]
      exact R.alg.algebraMap_mem _

/-! ## Slope tests -/

/-- Axis perpendicular to all slopes. -/
def transverse (r : RateParameters) := inj2 (O2.spin2 r.dir)

/-- Price of late submotions. -/
abbrev wind := ShearAmplifier.cap 725

omit [Scale] in
lemma threshold_cost (q : ℕ) : threshold q ≤ ShearAmplifier.cap 801 := by
  rw [threshold]; split <;> tfast

lemma rate_large (r : RateParameters) (large : threshold r.route.b < ‖r.ρ‖) :
    wind ^ 100 * r.rate r.route.b ≤ ‖r.ρ‖ := by
  have narrow : ¬r.Widen r.route.b :=
    fun w => not_le.mpr large (w.resolve_left (lt_irrefl _)).2.low
  refine le_trans ?_ large.le
  rw [rate, ite_eq_right narrow, threshold]
  split <;> tfast

omit [Separated p] in
lemma vertical (z : r.m = 0) : r.shift r.route.b = r.ρ • asymptoticUnitVec 2 := by
  rw [shift, ite_eq_left rfl, ζ, z, mul_zero, zero_smul, add_zero, smul_smul, ρ]

namespace Issued

variable (h : r.Issued)
include h

section

omit [Separated p]

lemma transverse_ne : r.transverse ≠ 0 := by
  rw [← norm_pos_iff, transverse, norm_inj2, O2.norm_spin2, h.unit]
  exact one_pos

lemma orthogonal (i) : r.transverse ⬝ᵥ r.grad i = 0 := by
  have orth : O2.spin2 r.dir ⬝ᵥ r.dir = 0 := by
    simp [Fin.sum_univ_two, dotProduct, mul_comm]
  refine (mul_eq_zero.mp (show Master.pitch i * _ = 0 from ?_)).resolve_left (Phrase.ell_pos _).ne'
  rw [← smul_eq_mul, ← dotProduct_smul, h.lane, transverse, inj2_apply, Reed.normal,
    dotProduct_mk3, zero_mul, add_zero, dotProduct_smul, ← dir, orth, smul_zero]

lemma orthogonal_shift (q) : r.transverse ⬝ᵥ r.shift q = 0 := by
  unfold RateParameters.shift; split
  · rw [ζ, dotProduct_smul, dotProduct_add, dotProduct_smul, dotProduct_smul, h.orthogonal,
      smul_zero, add_zero, asymptoticUnitVec_two, transverse, inj2_apply, dotProduct_mk3]
    simp
  · exact dotProduct_zero _

/-- `k` of the final shear for any routing of slots. -/
lemma last : r.k (lead 16) = Vertical.wave r.dir := by
  rw [r.normal (lead_ne _), level_lead]
  change r.route.ℓ 18 • r.grad 17 = _
  rw [ell_last, show Master.pitch probe = Master.pitch 17 from rfl, h.lane]; rfl

/-- In particular at a last-slot encounter with nonzero probe
we have a horizontal contribution to the shift; `twist` is exactly
the shift argument in the one-dimensional ticket. -/
lemma final_shift (eq : r.route.b = 18) :
    r.shift r.route.b = twist r.dir r.m r.ρ := by
  rw [RateParameters.shift, ite_eq_left rfl, ζ, smul_add,
    smul_smul, ← ρ, smul_asymptoticUnitVec_two, eq, ell_last,
    smul_comm, h.lane]
  change _ + _ • mk3 (ShearAmplifier.probe • r.dir) 0 = _
  rw [← mk3_smul, smul_smul, ← mk3_add, zero_add, mul_zero, add_zero, twist, ShearAmplifier.mu]
  rw [mul_comm (2 * cpi), mul_assoc]

end

/-- If a nonfinal strong classification occurs at any angles
at the slot, slope adjustment has normalized the final component
of this single-angle slot's wave vector to 1, and its tilt is
tiny. -/
lemma clocked {j L θ} {pnl : Panel} (hc : pnl.Clocked j L θ r.slope) :
    r.k (lead j) 2 = 1 ∧ ‖r.k (lead j) - asymptoticUnitVec 2‖ ≤ ‖ShearAmplifier.α‖ := by
  have pitch := hc.pitch _ (slot_lead j)
  have scale : r.scale j = r.slope (lead j) :=
    ite_eq_left ⟨hc.single.1, hc.single.2, pitch⟩
  have eq := (r.pay (lead j)).trans (h.lane _)
  rw [slot_lead] at eq
  rw [← inv_smul_smul₀ (r.scale_ne j) (r.k _), eq]
  change ((r.scale j)⁻¹ • mk3 (Master.gamma (lead j) • r.dir) (r.slope (lead j))) 2 = 1 ∧ _
  change _ ∧ ‖(r.scale j)⁻¹ • mk3 (Master.gamma (lead j) • r.dir)
    (r.slope (lead j)) - asymptoticUnitVec 2‖ ≤ _
  rw [← scale, ← mk3_smul, inv_mul_cancel₀ (r.scale_ne j)]
  refine ⟨rfl, ?_⟩
  rw [asymptoticUnitVec_two, ← mk3_sub, sub_zero, sub_self, norm_mk3, norm_zero]
  rw [← scale] at pitch
  exact max_le (by trop [h.unit, pitch, Phrase.gamma_hi (lead j)]) (norm_nonneg _)

end Issued
end RateParameters

end PressureFeedback.Vertical.Sound

end

end OAI.MathematicalPhysics.NavierStokes
