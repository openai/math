module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Loom.Angle
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.AxialMasksAndPhaseIssue

/-!
# KH recipe

Paper III §§RL.o5, RM.s. Continuing Angle, here we put the
aperture layout in service.

* Pre-final seeds, dose and keeper checks.
* Stamping for geometry through each license.
* Writing antenna plus actuator input, clearance, window over **all**
  earlier KH angles (including brushes); prescription at cues.

Step `shutters`.

-/

open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.ShearAmplifier.Loom

open Analysis.AsymptoticField Set
open scoped FastCol
open KernelSynthesis LocalProgram PressureLaw Sharp Cadence
open Apt (slot_strict slot_tick slot_low of_slot)
open BufferedCylinder (Day Hall)

/-!
## Seeds

The through-angle aperture recipe, before the final writing slot.
Calculate each dose with the through-sheet multiplier.
-/

namespace Angle

variable [Scale]

open Weave ApertureScript
open NonlinearStack (Banner)

abbrev span : 𝓡 := 1 / 8

lemma span_mem : (span : 𝓡) ∈ Ioc 0 (1 / 8) := ⟨by norm_num [span], le_rfl⟩

lemma span_norm : ‖(span : 𝓡)‖ = 1 := by
  rw [span, norm_div, norm_one, norm_ofNat_col, div_one]

lemma wave : Pattern 1 (swell span) 1 := by
  simpa only [span_norm] using swell_pattern span_mem

lemma pulse_plate {u} (h : stripelet u ≠ 0) : pulse span u = 1 :=
  pulse_one span_mem ((blink_lt slit_mem.1 (by decide) h).le.trans (by norm_num [span, slit]))

lemma pulseWave : Pattern 1 (pulse span) 1 := by
  simpa only [span_norm] using pulse_pattern span_mem

variable [Weave]

abbrev taper (j : Fin 14) := veil j.castSucc 3

def seed (j : Fin 14) (z : Stop) :=
  -(taper j z * dose j z.1) * swell span (z.2 (dial j))

def factor (j : Fin 14) (z : Stop) :=
  taper j z * pulse span (z.2 (dial j))

/-- The recipe used by the KH builders. -/
local instance recipe : Apt.Recipe where
  voice := seed
  lit i := veil i 1
  buffer i := veil i 0
  peak z := peak z.1
  axis z := axis z.1
  lens z := lens z.1
  offset := veil 14 3
  pair := veil 14 4
  aura := veil 14 5
  halo := veil 14 6

variable {j : Fin 14} {z : Stop}

lemma factor_one (h : taper j z = 1) (g : stripelet (z.2 (dial j)) ≠ 0) :
    factor j z = 1 := by rw [factor, h, pulse_plate g, one_mul]

lemma seed_high (h : seed j z ≠ 0) : High j.castSucc 3 z :=
  high (left_ne_zero_of_mul (neg_ne_zero.mp (left_ne_zero_of_mul h)))

lemma veil_prefix {x θ η} {i} (h : ∀ k, FinalInsertion.Master.slot k < slot i → θ k = η k) (r) :
    veil i r (x, θ) = veil i r (x, η) :=
  congrArg (shade (bar i r)) (sheet_prefix h)

lemma seed_line (j z t) :
    seed j (z + t • Banner.e (dial j)) =
      -(taper j z * dose j z.1) * swell span (z.2 (dial j) + t) := by
  simp only [seed, Banner.e, Prod.smul_mk, smul_zero]
  rcases z with ⟨x, θ⟩
  rw [Prod.mk_add_mk, add_zero]
  have same (k) (hk : FinalInsertion.Master.slot k < slot j.castSucc) :
      (θ + t • (Pi.single (dial j) 1 : Sharp.Ang)) k = θ k := by
    have : k ≠ dial j := by rintro rfl; exact hk.ne (slot_tick _)
    simp [Pi.single_eq_of_ne this]
  rw [taper, veil_prefix same]
  simp

variable [Params]

section
variable [FinalInsertion.Room] [FinalInsertion.Stage] [FinalInsertion.Gates]

lemma seed_early (j) : (FinalInsertion.flag false).Early (slot j.castSucc).succ (seed j) := by
  intro x _ θ η h
  have g (k) (hk : FinalInsertion.Master.slot k ≤ slot j.castSucc) :=
    h k (Fin.castSucc_lt_succ_iff.mpr hk)
  simp only [seed, taper, veil_prefix (fun k hk => g k hk.le), g (dial j) (slot_tick _).le]

lemma seed_mean (j z) : (FinalInsertion.flag false).avg (slot j.castSucc) (seed j) z = 0 := by
  have angles : (FinalInsertion.flag false).angles (slot j.castSucc) = {dial j} := by
    ext k
    simp only [Banner.angles, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    exact Apt.slot_single j
  rw [Banner.avg, angles, Finset.toList_singleton]
  simp only [List.foldr, Banner.avgOne, seed_line]
  have ni := wave.reg.ni
  change intervalIntegral 0 1 (fun t => -(taper j z * dose j z.1) • swell span (z.2 (dial j) + t)) = 0
  rw [intervalIntegral_smul (ni.after (by fun_prop)), intervalIntegral_shift_period ni wave.period,
    swell_zero_mean span_mem, smul_zero]

end

variable [Measured]

lemma Related.seed {x θ η} (h : Related x θ η) (j) :
    seed j (x, θ) = seed j (x, η) := by
  change -(_ * dose j x) * swell span (θ (dial j)) =
    -(_ * dose j x) * swell span (η (dial j))
  rw [← show taper j (x, θ) = taper j (x, η) from h.veil j.castSucc 3]
  by_cases g : taper j (x, θ) = 0
  · rw [g]
    simp
  rw [show θ (dial j) = η (dial j) from h _ (.inl ((high g).down (by decide)))]

lemma factor_price (hj : Dry j.castSucc) : Cloth loomWidth (factor j) 1 :=
  (veil_dry hj _).mul_one (pattern_cloth pulseWave j)

variable [HarmonicTransfer.FarApart]

lemma seed_price (j) : Cloth threadWidth (seed j) (spn 1.062) :=
  ((veil_cloth _ _).one_mul (Cloth.label (Measured.dose j)).thin).neg.mul_one
    (pattern_cloth wave j)

lemma factor_norm (j z) : ‖factor j z‖ ≤ 1 :=
  ((veil_cloth _ _).mul_one (pattern_cloth pulseWave j)).norm _

lemma seed_dose (j) :
    Apt.dose j z = factor j z * dose j z.1 := by
  let d := Banner.e (dial j)
  have h := hasDerivAt_dirDerivWithin_line
    ((seed_price j).tab.reg.regAt (x := z) Filter.univ_mem).diff d
  have b := HasDerivAt.comp_const_add (z.2 (dial j)) 0 (deriv_swell span_mem _)
  simp only [d, seed_line] at h
  change -dirDerivWithin _ _ (seed j) z = _
  rw [h.unique (b.const_mul _), add_zero, factor]
  rw [neg_mul, neg_neg, mul_right_comm]

end Angle

/-!
## Recipe masks and keeping laws
-/

namespace Angle
-- Work under common stage hypotheses.

variable [Scale] [Params]
variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [Act]
  [Encore] [Material.Farm] [LaunchLabels.Address]
variable [FinalInsertion.Room] [FinalInsertion.Stage] [FinalInsertion.Gates]
variable [GridOK] [HarmonicTransfer.FarApart] [FinalInsertion.Location]
variable [FinalInsertion.Marker] [Weave] [Measured]

attribute [local instance] recipe

variable [FinalInsertion.RibbonQ] [FinalInsertion.RibbonK] [FinalInsertion.BandLaw] [Latched]
variable [Territorial] [FinalInsertion.Zoned]

variable {i : I} {r : Fin 8} {z : Stop}

omit [BufferedCylinder.Day] [Hall] [Cadence.Act] [Encore] [LaunchLabels.Address]
  [FinalInsertion.Room] [FinalInsertion.Stage] [FinalInsertion.Gates]
  [GridOK] [FarApart] [FinalInsertion.Location] [FinalInsertion.RibbonQ]
  [FinalInsertion.RibbonK] [FinalInsertion.BandLaw] [Latched] [FinalInsertion.Zoned] in
lemma High.occupy (h : High i r z) : z.1 ∈ yard 7.2 ∩ FinalInsertion.litPort 0.9 :=
  Territorial.occupancy _ h.beam_ne

omit [GridOK] [FarApart] [FinalInsertion.RibbonQ]
  [FinalInsertion.RibbonK] [FinalInsertion.BandLaw] [Latched] in
lemma High.core (h : High i r z) : z.1 ∈ (FinalInsertion.flag false).core := by
  have k := FinalInsertion.Zoned.a_inner (Or.inl h.occupy.2)
  exact FinalInsertion.Location.core.symm.subset ⟨⟨h.occupy.1, k.1⟩, k.2⟩

omit [BufferedCylinder.Day] [Hall] [Cadence.Act] [Encore] [LaunchLabels.Address]
  [GridOK] [FarApart] [FinalInsertion.Location] [FinalInsertion.Zoned] in
lemma mandate : FinalInsertion.PortMandate := by
  constructor
  intro j hj z _ a ha h
  obtain ⟨i, rfl⟩ := of_slot hj
  exact (active.mp (show Apt.Active i z from ⟨a, ha, h⟩)).occupy

lemma mask (i r) : Apt.Mask i (veil i r) where
  nice := (veil_cloth i r).nice
  gated := fun _ hz _ _ ha => (gate_related hz ha).veil i r
  early := fun _ _ _ _ h => veil_prefix (fun k hk => h k hk) _
  compact := fun _ _ g => by_contra fun h => g (high h).core
  value := fun _ _ => shade_range _ _

lemma pair (r) : Apt.Mask 14 (veil 14 r) ∧ Apt.Slow (veil 14 r) 1 :=
  ⟨mask _ r, (veil_dry dry_last r).slow (by tfast)⟩

lemma voice (j) : (FinalInsertion.flag false).Voice (slot j.castSucc) (seed j) where
  toNice := (seed_price j).nice
  compact := fun _ _ g => by_contra fun h => g (seed_high h).core
  gated := fun _ hz _ _ ha => (gate_related hz ha).seed j
  early := seed_early j
  mean := fun z _ => seed_mean j z

omit [FinalInsertion.Marker] [Weave] [Measured] [FinalInsertion.RibbonQ] [FinalInsertion.RibbonK]
  [FinalInsertion.BandLaw] [Latched] [Territorial] [FinalInsertion.Zoned] in
lemma label {f : AsymptoticVector3 → 𝓡} {c d : ℝ} (hf : Tab slowBox f c)
    (h : ‖tick‖ * c ≤ d / cap 759) :
    Apt.Before 14 (fun z => f z.1) ∧ Apt.Slow (fun z => f z.1) d :=
  ⟨⟨(Cloth.label hf).thin.nice, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩,
    (Cloth.label hf).slow h⟩

lemma keeper : Apt.Keeper where
  voices := voice
  bound j z _ := ((seed_price j).norm z).trans (by tfast)
  zero_shift i z _ := zero_shift i z
  solo _ _ h _ := solo h
  probe _ _ h _ := probe h
  lights _ := mask _ _
  buffers _ := mask _ _
  lights_active _ _ _ h := (active.mp h).full (by decide)
  nested _ _ _ h := (high h).full (by decide)
  port _ _ _ h := (high h).occupy.2
  peaks := label Measured.peak (by tfast)
  axes := label Measured.axis (by tfast)
  lenses := label Measured.lens (by tfast)
  focus_ok _ _ h _ hy :=
    Territorial.focus _ (high h).beam _ (close_nearby (lease_close hy))
  offsets := pair _
  pairs := pair _
  halos := mask _ _
  auras := mask _ _
  offset_active _ _ h := active.mpr ((high h).down (by decide))
  offset_full _ _ h := (high h).full (by decide)
  pair_full _ _ h _ hy := (high h).through dry_last (by decide) (lease_close hy)
  aura_full _ _ h := (high h).full (by decide)
  halo_full _ _ h := (live.mp h).full (by decide)

end Angle

/-!
## Checking the shots

On a pressure station, a license pulls the label stamp issued
by the weave. Earlier held stages, even at nearby positions,
give exactly their plate doses; the slants are as issued.
The current stage is allowed its angle waveform and taper.
-/

namespace Angle
-- Work under common stage hypotheses.

variable [Scale] [Params]
variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [Act]
  [Encore] [Material.Farm] [LaunchLabels.Address]
variable [FinalInsertion.Room] [FinalInsertion.Stage] [FinalInsertion.Gates]

variable [FinalInsertion.Location] [FinalInsertion.StationLaw]

variable [HarmonicTransfer.FarApart]
variable [FinalInsertion.Marker] [Weave] [Measured]

attribute [local instance] recipe

open Weave
variable {z q : Stop} {i : I}

variable {σ : Stop → 𝓡}

omit [BufferedCylinder.Day] [Hall] [Cadence.Act] [Encore] [Material.Farm]
    [LaunchLabels.Address] [FinalInsertion.Room] [FinalInsertion.Stage] [FinalInsertion.Gates]
    [FinalInsertion.Location] [FinalInsertion.StationLaw] in
lemma dose_eq (j) :
    (roll σ z).dose j.castSucc = factor j z * dose j z.1 := by
  rw [roll_cast]
  exact seed_dose j

omit [BufferedCylinder.Day] [Hall] [Cadence.Act] [Encore] [Material.Farm]
    [LaunchLabels.Address] [FinalInsertion.Room] [FinalInsertion.Stage] [FinalInsertion.Gates]
    [FinalInsertion.Location] [FinalInsertion.StationLaw] in
lemma dose_bound (j) :
    ‖(roll σ z).dose j.castSucc‖ ≤ ‖dose j z.1‖ := by
  rw [dose_eq, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (factor_norm _ _)

omit [Hall] [Encore] [Material.Farm] [FinalInsertion.Location] [FinalInsertion.StationLaw] in
lemma ordinary [FinalInsertion.MarkerLaw] (B : Budget σ) (hz : z ∈ (FinalInsertion.flag false).S) :
    (roll σ z).Ordinary where
  slope _ := (FinalInsertion.MarkerLaw.tilt_jet _ _).norm
  dose i := by
    induction i using Fin.lastCases with
    | last =>
      rw [Address.dose, Fin.lastCases_last]
      exact (B z hz).1
    | cast i => exact (dose_bound i).trans ((Measured.dose i).jet_norm trivial)
  brush j := (dose_bound _).trans (Measured.brush j _)

omit [BufferedCylinder.Day] [Hall] [Cadence.Act] [Encore] [Material.Farm]
    [LaunchLabels.Address] [FinalInsertion.Room] [FinalInsertion.Stage] [FinalInsertion.Gates]
    [FinalInsertion.Location] [FinalInsertion.StationLaw] in
lemma paid (hq : Close z q)
    (p : Part) (hp : p.holds) :
    ‖(roll σ q).dose p.place - (roll σ z).dose p.place‖ ≤ kp (-0.9) := by
  have price := (factor_price (dry hp)).one_mul (Cloth.label (Measured.dose p.index))
  rw [Part.place, dose_eq, dose_eq]
  exact (price.diff hq).trans (by tfast)

omit [BufferedCylinder.Day] [Hall] [Cadence.Act] [Encore] [Material.Farm]
    [LaunchLabels.Address] [FinalInsertion.Room] [FinalInsertion.Stage] [FinalInsertion.Gates]
    [FinalInsertion.Location] [FinalInsertion.StationLaw] [FarApart] [Measured] in
lemma slope (h : ∀ j, slant j q.1 = slant j z.1) (e i) :
    (roll σ q).k e i = (roll σ z).k e i := by
  induction i using Fin.lastCases with
  | last => exact Eq.trans (Address.k_last ..) (Address.k_last ..).symm
  | cast j =>
    rw [Address.k_cast, Address.k_cast]
    exact congrArg (mk3 e) (h j)

omit [BufferedCylinder.Day] [Hall] [Cadence.Act] [Encore] [Material.Farm]
    [LaunchLabels.Address] [FinalInsertion.Room] [FinalInsertion.Stage] [FinalInsertion.Gates]
    [FinalInsertion.Location] [FinalInsertion.StationLaw] in
lemma plate (hi : High i 0 z) (hq : Close z q)
    {s : Stamp} (h : s.Plate 14 q.1 (issuance q.1)) :
    s.Plate i q.1 (roll σ q) where
  slope p _ := h.slope p (Fin.le_last _)
  fill p hp g := by
    obtain ⟨t, r⟩ := hi.plate (prior_member.mpr ⟨hp, g⟩) hq
    change Apt.dose _ _ = _
    rw [seed_dose, factor_one t r, one_mul]
    exact h.fill p (Fin.castSucc_lt_last _) g

variable [FinalInsertion.MarkerLaw] [WindingPlacement.Interlude]
  [FinalInsertion.InsertionBounds] [Screen] [Threaded]

lemma sign : Cheque where
  ordinary B _ _ hz := ordinary B (Sharp.site hz)
  check σ j z hx i g := by
    have hi : High i 0 z := (high g).license
    obtain ⟨s, good, f, open_, n⟩ := Threaded.marked j _ hx hi.beam
    refine ⟨s, ⟨good, ?_, fun _ hq => plate hi hq (n _ (close_nearby hq)).1,
      fun _ hq => slope (n _ (close_nearby hq)).2 _ _, ?_, ?_⟩, f⟩
    · rintro b rfl
      exact open_ b hi.brush
    · rintro p rfl hp q hq
      exact paid hq p (by cases p <;> cases hp <;> rfl)
    · rintro rfl
      have dryKick : Dry Part.kick.place := dry rfl
      refine ⟨factor Part.kick.index, fun q hq =>
        ⟨?_, factor_norm _ _, ((factor_price dryKick).diff hq).trans (by tfast)⟩⟩
      have d : dose Part.kick.index q.1 = (s.lens.kick q.1).dose :=
        (n _ (close_nearby hq)).1.fill Part.kick (Fin.castSucc_lt_last _) rfl
      rw [Part.place, dose_eq, d]

end Angle

/-!
## Writing window and antenna

Every writing amplitude uses the same angular window. At cues,
this window writes on a full realized script with exact mark.
Away from cues an amplitude may still exist (the plus wave);
even there it is only used in the live aperture.

-/

namespace Angle
-- Work under common stage hypotheses.

open ApertureScript Weave Freight NonlinearStack

attribute [local instance] recipe

variable [Scale]

abbrev spark := bulb slit 0

lemma pattern : ApertureScript.Pattern 1 spark 1 := by
  simpa only [slit_norm, inv_one] using bulb_pattern slit_mem (show 0 ≤ 64 by decide)

def window (θ : FinalInsertion.Ang) := ∏ j, spark (θ (dial j))

local instance radiator : Radiator where
  window := window

variable {θ η : FinalInsertion.Ang}

lemma pass (h : window θ ≠ 0) (j) : stripelet (θ (dial j)) = 1 := by
  have hj := Finset.prod_ne_zero_iff.mp h j (Finset.mem_univ _)
  refine (fold_blink _ _ 1).higher Nat.zero_lt_one le_rfl ?_
  intro a
  exact hj (by simp only [spark, bulb, a, zero_div])

lemma same (h : ∀ j, θ (dial j) = η (dial j)) : window θ = window η :=
  Finset.prod_congr rfl fun j _ => congrArg spark (h j)

lemma window_price {D} : Cloth D (fun z => window z.2) 1 :=
  .product fun j => pattern_cloth pattern j

lemma window_ni : NearlyInternal window :=
  (window_price (D := univ)).tab.reg.ni.after (f := fun x => (0, x))
    ((NearlyInternalOn.const 0).prod .id)

lemma normalized :
    Masks.avg Finset.univ.toList (fun θ => (window θ) ^ 2) 0 = 1 := by
  simp only [window, ← Finset.prod_pow]
  have inj : Function.Injective dial := by
    intro j k h
    simp [dial, Apt.tick, Fin.ext_iff] at h
    exact Fin.ext h
  exact Masks.avg_pulse _ dial inj (pattern.reg.pow 2).ni
    (fun x => congrArg (· ^ 2) (pattern.period x)) (bulb_mass slit_mem (by decide))

variable [Params]
variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [Act]
  [Encore] [Material.Farm] [LaunchLabels.Address]
variable [FinalInsertion.Room] [FinalInsertion.Stage] [FinalInsertion.Gates]
variable [GridOK] [HarmonicTransfer.FarApart] [FinalInsertion.Location]
variable [FinalInsertion.Marker] [Weave] [Measured]
variable [FinalInsertion.RibbonQ] [FinalInsertion.RibbonK] [FinalInsertion.BandLaw] [Latched]

/-! ### Live writing -/

def write (f : AsymptoticVector3 → 𝓡) (z : Stop) := f z.1 * window z.2

variable {x : AsymptoticVector3}

omit [BufferedCylinder.Day] [Hall] [Cadence.Act] [Encore] [Material.Farm]
  [LaunchLabels.Address] [FinalInsertion.Room] [FinalInsertion.Stage] [FinalInsertion.Gates]
  [GridOK] [FarApart] [FinalInsertion.Location] [FinalInsertion.Marker]
  [FinalInsertion.RibbonQ] [FinalInsertion.RibbonK] [FinalInsertion.BandLaw] [Latched] in
lemma related_win (h : Related x θ η) (c : 0.9 ≤ clearance x)
    (w : window θ ≠ 0) : window θ = window η :=
  same fun j => h j.castSucc (.inl ((all_high (z := (x, θ)) c (pass w) _).down (by decide)))

omit [BufferedCylinder.Day] [Hall] [Cadence.Act] [Encore] [Material.Farm]
  [LaunchLabels.Address] [FinalInsertion.Room] [FinalInsertion.Stage] [FinalInsertion.Gates]
  [GridOK] [FarApart] [FinalInsertion.Location] [FinalInsertion.Marker]
  [FinalInsertion.RibbonQ] [FinalInsertion.RibbonK] [FinalInsertion.BandLaw] [Latched] in
lemma related_write (h : Related x θ η) {f : AsymptoticVector3 → 𝓡}
    (c : f x ≠ 0 → 0.9 ≤ clearance x) :
    f x * window θ = f x * window η := by
  by_cases k : f x = 0
  · simp [k]
  apply congrArg (f x * ·)
  by_cases w : window θ = 0
  · by_cases v : window η = 0
    · exact w.trans v.symm
    exact (related_win h.symm (c k) v).symm
  exact related_win h (c k) w

omit [FinalInsertion.Marker] in
lemma plays {f : AsymptoticVector3 → 𝓡} {c d : ℝ}
    (price : Cloth threadWidth (fun z => f z.1) c) (h : c ≤ cap 802.5 * d)
    (p : ∀ x, f x ≠ 0 → 0.9 ≤ clearance x) : Apt.Plays (write f) d where
  nice := (price.mul_one window_price).nice
  gated := fun _ hz _ _ ha => related_write (gate_related hz ha) (p _)
  early := by
    intro x _ θ η h
    exact congrArg (f x * ·) (same fun j => h _
      (Fin.castSucc_lt_castSucc_iff.mpr ((slot_tick _).trans_lt
        (slot_strict (Fin.castSucc_lt_last j)))))
  bound z _ := ((price.mul_one window_price).norm z).trans h
  live z _ k := live.mpr (all_high (p _ (left_ne_zero_of_mul k))
    (pass (right_ne_zero_of_mul k)) _)

variable [Switch] [Switch.OK] [Freight] [Charged]

open Switch

def input (β : Ports.Line) (x) := total fun k => pin k x * signal β k

def head (x) := shade 0.9 (clearance x)

local instance antenna : Apt.Antenna where
  plus := write head
  minus := write fee
  drive β := write (input β)

omit [BufferedCylinder.Day] [Hall] [Cadence.Act] [Encore] [Material.Farm]
  [LaunchLabels.Address] [FinalInsertion.Room] [FinalInsertion.Stage] [FinalInsertion.Gates]
  [GridOK] [FarApart] [FinalInsertion.Location] [FinalInsertion.Marker] [Measured]
  [FinalInsertion.RibbonQ] [FinalInsertion.RibbonK] [FinalInsertion.BandLaw] [Latched] [OK] in
lemma paid_clear (h : fee x ≠ 0 ∨ ∃ k, pin k x ≠ 0) : 0.9 ≤ clearance x := by
  rw [bright_clear (Charged.permission _ h)]
  norm_num

variable {β γ : Ports.Line}

omit [BufferedCylinder.Day] [Hall] [Cadence.Act] [Encore] [Material.Farm] [LaunchLabels.Address]
  [FinalInsertion.Room] [FinalInsertion.Stage] [FinalInsertion.Gates] [GridOK] [FarApart]
  [FinalInsertion.Location] [FinalInsertion.Marker] [Weave] [Measured] [FinalInsertion.RibbonQ]
  [FinalInsertion.RibbonK] [FinalInsertion.BandLaw] [Latched] [OK] [Charged] in
lemma input_zero (h : ∀ k, pin k x = 0) : input β x = 0 := by
  simp [input, h, total_zero]

omit [FinalInsertion.Marker] in
lemma plays_input {d} (h : Play β d) : Apt.Plays (write (input β)) d := by
  have p := Charged.pin.mul (.varies (OK.varies h.reg.ni) (OK.play h))
  refine plays (.label (p.tab_total isOpen_univ)) ?_ ?_
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right OK.indexed (Real.exp_pos _).le).trans (by tfast))
      h.nonneg
  · intro x hx
    refine paid_clear (.inr ?_)
    by_contra! hz
    exact hx (input_zero hz)

section

omit [BufferedCylinder.Day] [Hall] [Cadence.Act] [Encore] [Material.Farm] [LaunchLabels.Address] [FinalInsertion.Room] [FinalInsertion.Stage] [FinalInsertion.Gates] [GridOK] [FarApart] [FinalInsertion.Location] [FinalInsertion.Marker] [Measured] [FinalInsertion.RibbonQ] [FinalInsertion.RibbonK] [FinalInsertion.BandLaw] [Latched]

lemma input_varies (h : NearlyInternal β) (x) : Varies (fun k => pin k x * signal β k) :=
  (Charged.pin.store.varies trivial).mul (OK.varies h)

lemma input_add (h : NearlyInternal β) (k : NearlyInternal γ)
    (x) : input (β + γ) x = input β x + input γ x := by
  simp only [input, OK.add h k, Pi.add_apply, mul_add]
  exact total_add (input_varies h x) (input_varies k x)

lemma input_smul (h : NearlyInternal β) (c : 𝓡) (x) : input (c • β) x = c * input β x := by
  simp only [input, OK.smul c h, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c]
  exact total_smul (input_varies h x) c

lemma input_ni {X : Type} {X₀ : ℕ → Type} [Model X X₀] {β : X → Ports.Line}
    (h : NearlyInternal (Function.uncurry β)) :
    NearlyInternal (fun p : X × AsymptoticVector3 => input (β p.1) p.2) := by
  unfold NearlyInternal input total StepCount.sum
  apply NearlyInternalOn.isum
  exact (Charged.pin.store.idx.ni.comp (NearlyInternalOn.id.snd.prod NearlyInternalOn.id.fst.snd)
    (fun _ hp => ⟨hp.2, trivial⟩)).mul
      ((OK.ni h).comp (NearlyInternalOn.id.fst.fst.prod NearlyInternalOn.id.snd)
        (fun _ hp => ⟨trivial, hp.2⟩))

end

omit [FinalInsertion.Marker] in
lemma loud : Apt.Loud where
  plus := plays (clearance_cloth.shading _) (by tfast) (fun _ h => (shade_lt h).le)
  minus := plays (.label Charged.fee) (by tfast) (fun _ h => paid_clear (.inl h))
  drive := plays_input
  drive_add h k z _ := by
    change input _ z.1 * window z.2 = input _ _ * _ + input _ _ * _
    rw [input_add h k, add_mul]
  drive_smul c _ h z _ := by
    change input _ z.1 * window z.2 = c * (input _ _ * _)
    rw [input_smul h, mul_assoc]
  drive_ni h :=
    ((input_ni h).after (NearlyInternalOn.id.fst.prod NearlyInternalOn.id.snd.fst)).mul
      (window_ni.after NearlyInternalOn.id.snd.snd)

/-! ### Cues -/

variable [Kit] [Releases] [Stripe] [Loaded]
variable [FinalInsertion.StationLaw]

open Stripe Releases
variable {i : Port} {j : CueNo}

omit [GridOK] [OK] [Charged] in
lemma script (c : Cue i j x) (w : window θ ≠ 0) : Realized i j (x, θ) := by
  obtain ⟨b, s, f, _⟩ := Loaded.cue c
  have g : 0.9 ≤ clearance x := by rw [bright_clear b]; norm_num
  have h := all_high (z := (x, θ)) g (pass w)
  have hz : (x, θ) ∈ (FinalInsertion.flag false).S := Sharp.site c.1
  refine ⟨hz, c.1, live.mpr (h _),
    Eq.trans ?_ s, f⟩
  funext k
  refine Prod.ext rfl ?_
  change Apt.dose _ _ = _
  rw [seed_dose, factor_one ((h _).full (by decide))
    ((pass w _).trans_ne one_ne_zero), one_mul]
  rfl

omit [FinalInsertion.StationLaw] [Hall] [Encore] [FinalInsertion.Room] [FinalInsertion.Stage]
    [FinalInsertion.Gates] [GridOK] [FarApart] [FinalInsertion.Location] [Measured]
    [FinalInsertion.RibbonQ] [FinalInsertion.RibbonK] [FinalInsertion.BandLaw] [Latched] in
lemma input_cue (h : NearlyInternal β) (c : Cue i j x) :
    input β x = mark j (x 2) * total (fun k => (book i).pin j k x * signal β k) := by
  have nz : mark j (x 2) ≠ 0 := c.2.1
  have e (k) : (book i).pin j k x * signal β k =
      (mark j (x 2))⁻¹ • (pin k x * signal β k) := by
    rw [(Loaded.cue c).2.2.2.2, smul_eq_mul, mul_assoc, inv_mul_cancel_left₀ nz]
  simp only [e]
  rw [total_smul (input_varies h x), smul_eq_mul, mul_inv_cancel_left₀ nz, input]

variable [Territorial] [FinalInsertion.Zoned]

omit [GridOK] in
lemma radiant : Radiant where
  ni := window_ni
  line h := same (fun j => h _ (dial_small j))
  normalized := normalized
  lane c := by
    obtain ⟨a, b⟩ := Territorial.occupancy _ ((Loaded.cue c).1.1.trans_ne one_ne_zero)
    exact FinalInsertion.Zoned.inset ⟨a, Or.inl b⟩
  script c _ := script c
  amps {i j x} c θ := by
    have b := Loaded.cue c
    have g : head x = 1 := shade_ge (by rw [bright_clear b.1]; norm_num)
    refine ⟨?_, congrArg (· * window θ) b.2.2.2.1,
      fun _ h => congrArg (· * window θ) (input_cue h c)⟩
    change head x * window θ = window θ
    rw [g, one_mul]
  idle {x} hx θ :=
    ⟨mul_eq_zero_of_left (Loaded.idle hx).1 _, fun _ =>
      mul_eq_zero_of_left (input_zero (Loaded.idle hx).2) _⟩

end Angle

open Angle

public theorem shutters :
    WStep (HarmonicTransfer.FarApart GridOK Measured Territorial Threaded Charged Loaded Switch.OK
      Latched FinalInsertion.Strung FinalInsertion.MarkerLaw FinalInsertion.Zoned
        FinalInsertion.StationLaw FinalInsertion.BandLaw FinalInsertion.Location)
      (FinalInsertion.PortMandate Apt.Recipe Cheque Apt.Keeper
        Apt.Antenna Apt.Loud Radiator : Radiant) := by
  filter_upwards
  intros
  exact ⟨mandate, recipe, sign, keeper, antenna, loud, radiator, radiant⟩

end PressureFeedback.ShearAmplifier.Loom

end

end OAI.MathematicalPhysics.NavierStokes
