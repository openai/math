module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Loom.Commission
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Loom.Seat
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Loom.Placard
import OAI.Analysis.AsymptoticField.JetScale
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ApertureScript.Pattern

/-!
# Placing the marker and the weave

Illuminated lots and pressure-reporting fields on labels.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.ShearAmplifier.Loom

open Analysis.AsymptoticField Set
open scoped FastCol
open KernelSynthesis LocalProgram PressureLaw Sharp Cadence
open BufferedCylinder (Day Hall)
open scoped Matrix Matrix.Norms.Elementwise

/-!
## Pulse striping

Per-port pressure programs (Roll) are assigned periodic illumination
markers in the vertical label coordinate (Paper III §RM.s1).
The mean-zero correction has a small primitive.

Here we construct all markers common to all ports; they only need to be
disjoint between different branch numbers. The follow-up stage locates
these markers in the port islands.
-/

section
open ApertureScript (mark bulb blink Pattern)
section
variable [Scale]

/-- Small primitive of a unit-mass pulse minus one, after phase scaling. -/
lemma primitive {f : 𝓡 → 𝓡} {w A} (p : Pattern w f A) (h : intervalIntegral 0 1 f = 1)
    (hA : 1 ≤ A) (a : 𝓡) {b : 𝓡} (hb : b ≠ 0) :
    ∃ g : 𝓡 → 𝓡, Regular g ∧ (∀ t, ‖g t‖ ≤ ‖b‖⁻¹ * A) ∧
      ∀ t, dirDerivWithin univ 1 g t = f (a + b * t) - 1 := by
  have m : intervalIntegral 0 1 (fun t => f t - 1) = 0 := by
    rw [intervalIntegral_sub (p.reg.ni.mono (subset_univ _)) (.const _), h, intervalIntegral_const]
    simp
  let g z := intervalIntegral 0 z (fun t => f t - 1)
  have reg := p.reg.sub (.const 1)
  have v := norm_intervalIntegral_unit_period reg.ni (p.period.comp (· - 1)) m
    (fun t => show _ ≤ A by trop [(p.jet t).norm, hA])
  have r := regular_intervalIntegral_right reg 0
  have d := hasDerivAt_intervalIntegral reg.ni 0
  refine ⟨fun t => b⁻¹ * g (a + b * t), (RegularOn.const _).mul (r.after (by fun_prop)), ?_, ?_⟩
  · intro t
    rw [norm_mul, norm_inv]
    exact mul_le_mul_of_nonneg_left (v _) (by positivity)
  intro t
  have deriv := ((d _).comp t (((hasDerivAt_id' _).const_mul b).const_add a)).const_mul b⁻¹
  rw [mul_one, mul_comm _ b, inv_mul_cancel_left₀ hb] at deriv
  rw [dirDerivWithin, fderivWithin_univ]
  exact deriv.deriv

variable [p : Params] [Switch] [Kit]

/-- Gap between stripes. -/
abbrev n := (Index.count CueNo).last

lemma nz : 0 ≤ n := (Index.count CueNo).last_mem.2.1
abbrev width := ApertureScript.gap n

lemma width_mem : width ∈ Ioc 0 (1 / 8) := ApertureScript.gap_mem nz

abbrev freq := cpowN (p.B 804)
def phase (j : CueNo) (z) := -mark n (Index.encode j) + freq * z

lemma phase_store : Store univ phase := by
  exact ((ApertureScript.regular_mark _).after
    (Varies.encode.reg.comp RegularOn.id.fst (fun _ hp => hp.1))).neg.add
    ((RegularOn.const _).mul RegularOn.id.snd)

variable [HarmonicTransfer.FarApart]
variable (hs : ‖Index.size CueNo‖ ≤ cap 801.2)
include hs

lemma width_bound : ‖width‖⁻¹ ≤ cap 801.2 := by
  rw [width, ApertureScript.norm_gap nz, inv_inv]
  exact max_le ((norm_mono nz (sub_one_lt _).le).trans hs) (by tfast)

lemma bill_pattern {f A} (hf : Pattern ‖width‖ f A) :
    Bill (Box.jet univ warp) (fun j z => f (phase j z)) A := by
  have store : Store univ (fun j z => f (phase j z)) := hf.reg.after phase_store.joint
  refine ⟨store, fun j => Tab.of_jet (store.slice j)
    ((norm_nonneg _).trans (hf.jet 0).norm) fun z _ =>
      JetBound.comp_affine_one _ _ (hf.jet _) ?_⟩
  intro v hv
  change ‖freq * v‖ ≤ _
  trop [show ‖v‖ ≤ _ from hv, width_bound hs, norm_pos_iff.mpr width_mem.1.ne']

lemma mark_pattern :
    Pattern ‖width‖ (fun z => bulb width 0 z ^ 2) (cap 802) := by
  have h := ApertureScript.bulb_pattern width_mem (Nat.zero_le _)
  refine ⟨fun x => by rw [h.period], h.reg.pow _, fun x => ((h.jet x).pow _).mono ?_⟩
  exact (pow_le_pow_left₀ (by positivity) (width_bound hs) _).trans (by tfast)

omit hs in
abbrev cloth : Stripe where
  mark j z := bulb width 0 (phase j z) ^ 2
  guard j z := blink width 1 (phase j z)

lemma paid : letI : Stripe := cloth; Striped := by
  let : Stripe := cloth
  refine ⟨hs.trans (by tfast), bill_pattern hs (mark_pattern hs),
    bill_pattern hs (ApertureScript.blink_pattern width_mem (by decide)),
    ?_, fun _ _ => (ApertureScript.fold_blink _ _ _).bound _ le_rfl, ?_, ?_⟩
  · intro j
    obtain ⟨g, r, v, d⟩ := primitive (mark_pattern hs)
      (ApertureScript.bulb_mass width_mem (Nat.zero_le _))
      (by tfast) (-mark n (Index.encode j)) (b := freq) (cpowN_pos _).ne'
    exact ⟨g, r, fun _ => (v _).trans (by tfast), d⟩
  · intro j z h
    refine (ApertureScript.fold_blink width
      (phase j z) _).higher Nat.zero_lt_one le_rfl fun he => h ?_
    change bulb _ _ _ ^ _ = 0
    rw [bulb, he, zero_div]
    simp
  · intro j k z hj hk
    have m {i} (h : Stripe.guard i z ≠ 0) :
        |cbar 1 (freq * z - mark n (Index.encode i))| < width := by
      rw [sub_eq_add_neg, add_comm]
      exact ApertureScript.blink_lt width_mem.1 (s := 1) (by decide) h
    exact Index.inj (ApertureScript.same_mark (Index.mem j) (Index.mem k) (m hj) (m hk))

end

public theorem stripe :
    WStep (HarmonicTransfer.FarApart Planned)
      (Stripe : Striped) := by
  filter_upwards
  intros
  exact ⟨cloth, paid (Planned.ok 0).size⟩
end

/-!
## Issuing the vertical marker

Focus/time interpolation has to leave through-motion room.
Use a fallback early appointment off-license. On port illumined
regions all assignments are exact and through small vertical shifts
the focus is a plateau. On Q islands there is also a plateau:
constant default.

-/

namespace Glow
-- Work under common stage hypotheses.

variable [Scale] [p : Params]
variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [Act] [Encore]
  [Material.Farm] [LaunchLabels.Address] [WindingPlacement.Interlude]
variable [FinalInsertion.InsertionBounds] [Screen]
variable [Switch] [Kit] [Releases]
variable [FinalInsertion.Collars] [Stripe]
variable [HarmonicTransfer.FarApart] [BufferedCylinder.Dates]
  [GridOK] [FinalInsertion.StationLaw] [Striped] [Notice]

abbrev band := Box.jet univ warp

omit [BufferedCylinder.Day] [Hall] [Cadence.Act] [Encore] [Material.Farm]
  [LaunchLabels.Address] [WindingPlacement.Interlude] [FinalInsertion.InsertionBounds]
  [Screen] [Switch] [Kit] [Releases] [FinalInsertion.Collars] [Stripe] [FarApart]
  [BufferedCylinder.Dates] [GridOK] [FinalInsertion.StationLaw] [Striped] [Notice] in
lemma region : DiscRegion 𝓡 univ warp := by
  refine ⟨?_, fun _ _ _ _ _ _ => trivial⟩
  have e : warp = Metric.closedBall 0 (cap 807)⁻¹ :=
    Set.ext fun _ => mem_closedBall_zero_iff.symm
  rw [e]
  exact Metric.closedBall_mem_nhds _ (inv_pos.mpr (Real.exp_pos _))

def pad (i) := (FinalInsertion.StationLaw.exists_pad (station i)).choose

omit [Hall] [Encore] [WindingPlacement.Interlude] [FinalInsertion.InsertionBounds] [Screen] [Switch] [Kit]
  [Releases] [FinalInsertion.Collars] [Stripe] [BufferedCylinder.Dates] [GridOK] [Striped] [Notice] in
lemma pad_tab (i) : Tab band (pad i) 1 := by
  obtain ⟨hr, hj, -⟩ := (FinalInsertion.StationLaw.exists_pad (station i)).choose_spec
  refine .of_jet hr zero_le_one fun z _ => (hj z).mono_set ?_
  exact fun _ hv => le_trans hv (by tfast : (cap 807)⁻¹ ≤ Real.exp (-p.B 800))

def ticket (i j z) := pad i z * Stripe.guard j z

def site (i j z) := ticket i j z ≠ 0

omit [Hall] [Encore] [WindingPlacement.Interlude] [FinalInsertion.InsertionBounds] [Screen] [Releases]
  [FinalInsertion.Collars] [FarApart] [BufferedCylinder.Dates] [GridOK] [Striped] [Notice] in
lemma island {i j} {x : AsymptoticVector3} (hx : site i j (x 2)) : x ∈ (station i).island :=
  (FinalInsertion.StationLaw.exists_pad (station i)).choose_spec.2.2.2.2 x (left_ne_zero_of_mul hx)

omit [Hall] [Encore] [WindingPlacement.Interlude] [FinalInsertion.InsertionBounds] [Screen] [Releases]
  [FinalInsertion.Collars] [FarApart] [BufferedCylinder.Dates] [GridOK] [Notice] in
lemma sites : Sites site := by
  intro z i j i' j' h h'
  have e := FinalInsertion.StationLaw.unique (island (x := mk3 0 z) h) (island h')
  exact ⟨FinalInsertion.Station.port.inj e, Striped.apart
    (right_ne_zero_of_mul h) (right_ne_zero_of_mul h')⟩

omit [Hall] [Encore] [WindingPlacement.Interlude] [FinalInsertion.InsertionBounds] [Screen]
  [Releases] [FinalInsertion.Collars] [BufferedCylinder.Dates] [GridOK] [Notice] in
lemma price (i) : Bill band (ticket i) 1 :=
  bill_mask (.const (pad_tab i)) Striped.guard

def bulb (i j z) := shade 0.5 (ticket i j z)

def place (f : Port → CueNo → 𝓡) (i j z) :=
  shade 0.2 (ticket i j z) * f i j

omit [Hall] [Encore] [WindingPlacement.Interlude] [FinalInsertion.InsertionBounds] [Screen] [Releases]
  [FinalInsertion.Collars] [FarApart] [BufferedCylinder.Dates] [GridOK] [Striped] [Notice] in
lemma bulb_site : Local site bulb :=
  fun _ _ _ h => (lt_trans (by positivity) (shade_lt h)).ne'

omit [Hall] [Encore] [WindingPlacement.Interlude] [FinalInsertion.InsertionBounds] [Screen] [Releases]
  [FinalInsertion.Collars] [FarApart] [BufferedCylinder.Dates] [GridOK] [Striped] [Notice] in
lemma placed (f) : Local site (place f) :=
  fun _ _ _ h => (lt_trans (by positivity) (shade_lt (left_ne_zero_of_mul h))).ne'

omit [Hall] [Encore] [WindingPlacement.Interlude] [FinalInsertion.InsertionBounds] [Screen]
  [Releases] [FinalInsertion.Collars] [BufferedCylinder.Dates] [GridOK] [Notice] in
lemma post {f : Port → CueNo → 𝓡} {A} (hf : ∀ i, Varies (f i)) (hb : ∀ i j, ‖f i j‖ ≤ A) :
    Tab band (shown (place f)) A :=
  sites.tab region (placed _) fun i =>
    bill_mask (bill_shade (price i) _) (.varies (hf i) (hb i))

def back := Function.invFun (fun k : Fin 14 => slot k.castSucc)

omit [Scale] p [BufferedCylinder.Day] [Hall] [Cadence.Act] [Encore] [Material.Farm]
  [LaunchLabels.Address] [WindingPlacement.Interlude] [FinalInsertion.InsertionBounds]
  [Screen] [Switch] [Kit] [Releases] [FinalInsertion.Collars] [Stripe] [FarApart]
  [BufferedCylinder.Dates] [GridOK] [FinalInsertion.StationLaw] [Striped] [Notice] in
lemma slot_back (k : Fin 14) : back (slot k.castSucc) = k := by
  refine Function.leftInverse_invFun (fun i j h => Fin.ext ?_) k
  exact Nat.add_right_cancel (congrArg Fin.val h)

def offset (i j) := whenDue i j - hand 16

def lamp := shown bulb
def focus z := hand 16 + shown (place offset) z
def slope k := shown (place (ad (back k)))

omit [Hall] [Encore] [WindingPlacement.Interlude] [FinalInsertion.InsertionBounds] [Screen]
  [Releases] [FinalInsertion.Collars] [BufferedCylinder.Dates] [GridOK] [Notice] in
lemma lamp_fee : Tab band lamp 1 :=
  sites.tab region bulb_site fun i => bill_shade (price i) _

section

omit [BufferedCylinder.Dates] [GridOK]

lemma slope_fee (k) : Tab band (slope k) (kp 1.642) :=
  post (Notice.slope _) (Notice.bound _)

lemma focus_fee : Tab band focus 1 := by
  have h : ‖hand 16‖ ≤ 1 := span_small (span_focus base_time)
  have o : Tab band (shown (place offset)) 1 :=
    post (fun i => (Notice.schedule i).sub (.const _)) fun i j => by
      rw [offset, sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le
        (span_small (span_focus (Notice.timing i j))) (by rwa [norm_neg]))
  exact ((Tab.const _).add o).mono (max_le h le_rfl)

lemma derivative (z) : ‖dirDerivWithin univ 1 focus z‖ ≤ Real.exp (p.B 810.2) :=
  ((focus_fee.jet_cjet (x := z) trivial).dirDerivWithin_of_ball_subset
    (inv_pos.mpr (Real.exp_pos (p.B 807)))
    (fun _ h => mem_closedBall_zero_iff.mp h) 1).norm.trans (by tfast)

end

omit [FarApart] [BufferedCylinder.Dates] [GridOK] in
lemma timing (z) : focus z ∈ focusRange := by
  refine sites.test (x := z) (q := fun u => hand 16 + u ∈ focusRange) (placed offset)
    (by rw [add_zero]; exact base_time) ?_
  intro i j _
  have h := Notice.timing i j
  have hp := shade_range 0.2 (ticket i j z)
  have ho : 0 ≤ offset i j := sub_nonneg.mpr h.1
  refine ⟨le_add_of_nonneg_right (mul_nonneg hp.1 ho), le_trans ?_ h.2⟩
  exact (add_le_add (le_refl (hand 16)) (mul_le_of_le_one_left ho hp.2)).trans_eq
    (add_sub_cancel ..)

/-! ## Posting and plateaus -/

omit [Hall] [Encore] [WindingPlacement.Interlude] [FinalInsertion.InsertionBounds] [Screen]
  [FinalInsertion.Collars] [FarApart] [BufferedCylinder.Dates] [GridOK] [Notice] in
lemma assigned {i j z} (h : 0.3 ≤ ticket i j z) :
    focus z = whenDue i j ∧ ∀ k : Fin 14, slope (slot k.castSucc) z = ad k i j := by
  have hs : site i j z := (lt_of_lt_of_le (by positivity) h).ne'
  have e (f) : shown (place f) z = f i j := by
    rw [sites.eqn (placed _) hs, place, shade_ge, one_mul]
    exact le_trans (by norm_num) h
  refine ⟨?_, fun k => by rw [slope, e, slot_back]⟩
  rw [focus, e, offset, add_sub_cancel]

omit [Hall] [Encore] [WindingPlacement.Interlude] [FinalInsertion.InsertionBounds] [Screen] [Releases]
  [FinalInsertion.Collars] [FarApart] [BufferedCylinder.Dates] [GridOK] [Striped] [Notice] in
lemma placed_bright {x : AsymptoticVector3} (h : lamp (x 2) ≠ 0) :
    ∃ i j, x ∈ (station i).island ∧ 0.5 ≤ ticket i j (x 2) :=
  let ⟨i, j, hn⟩ := shown_nonzero h
  ⟨i, j, island (bulb_site i j _ hn), (shade_lt hn).le⟩

omit [Hall] [Encore] [WindingPlacement.Interlude] [FinalInsertion.InsertionBounds] [Screen]
  [FinalInsertion.Collars] [BufferedCylinder.Dates] [GridOK] [Notice] in
lemma lit_flat {x : AsymptoticVector3} (h : lamp (x 2) ≠ 0) {z}
    (hz : ‖z - x 2‖ ≤ Real.exp (-p.B 810.8)) :
    focus z = focus (x 2) := by
  obtain ⟨i, j, -, ht⟩ := placed_bright h
  let s := PressureLaw.gap 809
  have hs : ‖s‖ < 1 := by dsimp only [s]; tfast
  have g := ((price i).tab j).jet_diff region (Set.mem_univ (x 2)) z s
    (cpowN_pos _).ne' hs (by
      change ‖s⁻¹ • _‖ ≤ _
      rw [norm_smul]
      exact (mul_le_mul_of_nonneg_left hz (norm_nonneg _)).trans (by dsimp only [s]; tfast))
  rw [mul_one] at g
  have hi : 0.3 ≤ ticket i j z := by
    linarith only [lose (g.trans_lt hs), ht]
  exact (assigned hi).1.trans (assigned (le_trans (by norm_num) ht)).1.symm

omit [Hall] [Encore] [WindingPlacement.Interlude] [FinalInsertion.InsertionBounds] [Screen]
  [FinalInsertion.Collars] [FarApart] [BufferedCylinder.Dates] [GridOK] [Striped] [Notice] in
lemma other {x : AsymptoticVector3} (hx : x ∈ FinalInsertion.Qpatch 0.04) :
    focus (x 2) = hand 16 := by
  obtain ⟨s, hq, hx⟩ := hx
  rw [focus, shown_zero, add_zero]
  intro i j
  by_contra h
  have he : s = station i := FinalInsertion.StationLaw.arc_unique hx
    (FinalInsertion.StationLaw.mono _ (by norm_num) (island (placed _ i j _ h)))
  subst s
  contradiction

omit [Hall] [Encore] [WindingPlacement.Interlude] [FinalInsertion.InsertionBounds] [Screen]
  [FinalInsertion.Collars] [BufferedCylinder.Dates] [GridOK] [Striped] [Notice] in
lemma other_flat {x : AsymptoticVector3} (hx : x ∈ FinalInsertion.Qpatch 0.04) {z}
    (hz : ‖z - x 2‖ ≤ Real.exp (-p.B 810.8)) :
    focus z = focus (x 2) := by
  rw [other hx]
  obtain ⟨s, hq, hx⟩ := hx
  exact other (x := mk3 0 z) ⟨s, hq, FinalInsertion.StationLaw.stable _ _ (hz.trans_lt (by tfast)) hx⟩

omit [BufferedCylinder.Day] [Hall] [Cadence.Act] [Encore] [Material.Farm]
  [LaunchLabels.Address] [WindingPlacement.Interlude] [FinalInsertion.InsertionBounds]
  [Screen] [Switch] [Kit] [Releases] [FinalInsertion.Collars] [Stripe]
  [BufferedCylinder.Dates] [GridOK] [FinalInsertion.StationLaw] [Striped] [Notice] in
lemma slow : {v | ‖v‖ ≤ Real.exp (-p.B 810.2)} ⊆ warp :=
  fun _ h => le_trans h (by tfast : Real.exp (-p.B 810.2) ≤ (cap 807)⁻¹)

abbrev issue : FinalInsertion.Marker := ⟨lamp, focus, slope⟩

omit [BufferedCylinder.Dates] [GridOK] in
lemma law : letI := issue; FinalInsertion.MarkerLaw := by
  let := issue
  exact {
    lamp_regular := lamp_fee.reg
    lamp_jet _ := (lamp_fee.jet_cjet trivial).mono_set slow
    base h := let ⟨i, _, g, _⟩ := placed_bright h; ⟨i, g⟩
    focus_regular := focus_fee.reg
    deriv := derivative
    plateau h _ hz := h.elim (fun l => lit_flat l hz) (fun r => other_flat r hz)
    low z := focus_low (timing z)
    tilt_regular j := (slope_fee j).reg
    tilt_jet j _ := ((slope_fee j).jet_cjet trivial).mono_set slow }

lemma markerTiming : letI := issue; MarkerTiming := by
  let := issue
  exact ⟨fun z => focus_pre (timing z), fun z => focus_post (timing z), gateB_short⟩

omit [Hall] [Encore] [WindingPlacement.Interlude] [FinalInsertion.InsertionBounds] [Screen]
  [FinalInsertion.Collars] [FarApart] [BufferedCylinder.Dates] [GridOK] [Notice] in
lemma lit : letI := issue; Lit := by
  let := issue
  constructor
  intro i j x hx hg
  have ht : 0.9 ≤ ticket i j (x 2) := by
    rwa [ticket, pad, (FinalInsertion.StationLaw.exists_pad
      (station i)).choose_spec.2.2.2.1 _ hx, one_mul]
  refine ⟨?_, assigned (le_trans (by norm_num) ht)⟩
  have hs : site i j (x 2) := (lt_of_lt_of_le (by positivity) ht).ne'
  change shown bulb (x 2) = 1
  rw [sites.eqn bulb_site hs]
  exact shade_ge (le_trans (by norm_num) ht)

end Glow

public theorem glow :
    WStep (HarmonicTransfer.FarApart BufferedCylinder.Dates
      GridOK FinalInsertion.StationLaw Striped Notice)
      (FinalInsertion.Marker FinalInsertion.MarkerLaw MarkerTiming : Lit) := by
  filter_upwards
  intros
  exact ⟨Glow.issue, Glow.law, Glow.markerTiming, Glow.lit⟩


open Stripe
namespace Wrap
-- Work under common stage hypotheses.

variable [Scale] [p : Params]
variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [Act] [Encore]
  [Material.Farm] [LaunchLabels.Address] [WindingPlacement.Interlude]
variable [FinalInsertion.InsertionBounds] [Screen]
variable [Switch] [Kit] [Releases]
variable [FinalInsertion.Collars]

open Releases

variable [FinalInsertion.Marker] [Stripe]
variable [HarmonicTransfer.FarApart] [FinalInsertion.StationLaw]
  [FinalInsertion.CollarLaw] [Striped] [Lit] [Notice] [Commissioned]

/-- Site = lot × stripe. -/
def site (i j x) := x ∈ (station i).U ∧ Stripe.guard j (x 2) ≠ 0

omit [Hall] [Encore] [WindingPlacement.Interlude] [FinalInsertion.InsertionBounds]
  [Screen] [Releases] [FinalInsertion.Collars] [FinalInsertion.Marker]
  [FarApart] [FinalInsertion.CollarLaw] [Lit] [Notice] [Commissioned] in
lemma sites : Sites site :=
  fun _ _ _ _ _ h h' => ⟨FinalInsertion.Station.port_unique h.1 h'.1, Striped.apart h.2 h'.2⟩

def pad (i j) (x : AsymptoticVector3) := Taper.taper (station i) x * shade 0.7 (Stripe.guard j (x 2))

/-- A placer-padded wave. -/
def term (f : Port → CueNo → AsymptoticVector3 → 𝓡) (i j x) := pad i j x * f i j x

def place (f : Port → CueNo → AsymptoticVector3 → 𝓡) := shown (term f)

variable {i : Port} {j : CueNo} {x : AsymptoticVector3}

omit [Hall] [Encore] [WindingPlacement.Interlude] [FinalInsertion.InsertionBounds] [Screen]
  [Releases] [FinalInsertion.Marker] [FarApart] [Striped] [Lit] [Notice] [Commissioned] in
lemma pad_site (h : pad i j x ≠ 0) : site i j x :=
  ⟨by_contra fun hx => left_ne_zero_of_mul h (Taper.off hx),
   (lt_trans (by positivity) (shade_lt (right_ne_zero_of_mul h))).ne'⟩

omit [BufferedCylinder.Day] [Hall] [Cadence.Act] [Encore] [Material.Farm]
  [LaunchLabels.Address] [WindingPlacement.Interlude] [FinalInsertion.InsertionBounds]
  [Screen] [Releases] [FinalInsertion.Marker] [FarApart] [FinalInsertion.StationLaw]
  [FinalInsertion.CollarLaw] [Striped] [Lit] [Notice] [Commissioned] in
lemma pad_range (i j x) : pad i j x ∈ level :=
  level_mul (shade_range ..) (shade_range ..)

omit [Hall] [Encore] [WindingPlacement.Interlude] [FinalInsertion.InsertionBounds] [Screen]
  [Releases] [FinalInsertion.Marker] [FarApart] [Striped] [Lit] [Notice] [Commissioned] in
lemma term_site (f) : Local site (term f) :=
  fun _ _ _ h => pad_site (left_ne_zero_of_mul h)

omit [Hall] [Encore] [WindingPlacement.Interlude] [FinalInsertion.InsertionBounds] [Screen]
  [Releases] [FinalInsertion.Marker] [FarApart] [Lit] [Notice] [Commissioned] in
lemma spot (h : site i j x) (hp : pad i j x = 1) (f) : place f x = f i j x := by
  rw [place, sites.eqn (term_site f) h, term, hp, one_mul]

omit [Hall] [Encore] [WindingPlacement.Interlude] [FinalInsertion.InsertionBounds] [Screen]
  [Releases] [FinalInsertion.Marker] [FarApart] [Lit] [Notice] [Commissioned] in
lemma range {f} (hf : ∀ i j, ∀ x ∈ (station i).U, f i j x ∈ level) (x) :
    place f x ∈ level :=
  sites.test (term_site f) level_zero fun _ _ h => level_mul (pad_range ..) (hf _ _ _ h.1)

/-! ## Extension and price -/

abbrev vertical : AsymptoticVector3 →L[𝓡] 𝓡 := ContinuousLinearMap.proj 2

omit [BufferedCylinder.Day] [Hall] [Cadence.Act] [Encore] [Material.Farm]
  [LaunchLabels.Address] [WindingPlacement.Interlude] [FinalInsertion.InsertionBounds]
  [Screen] [Releases] [FinalInsertion.Collars] [FinalInsertion.Marker] [FarApart]
  [FinalInsertion.StationLaw] [FinalInsertion.CollarLaw] [Lit] [Notice] [Commissioned] in
lemma guard_fee : Bill slowBox (fun j x => Stripe.guard j (x 2)) 1 :=
  Striped.guard.jet_comp_linear vertical (mapsTo_univ ..) fun _ hv => hv.2

abbrev pinned (i : Port) := Box.jet (station i).U loomWidth
abbrev finePin (i : Port) := Box.jet (station i).U threadWidth

omit [Hall] [Encore] [WindingPlacement.Interlude] [FinalInsertion.InsertionBounds] [Screen]
  [Switch] [Kit] [Releases] [FinalInsertion.Collars] [FinalInsertion.Marker] [Stripe]
  [FinalInsertion.StationLaw] [FinalInsertion.CollarLaw] [Striped] [Lit] [Notice] [Commissioned] in
lemma trim (i) : (stand i).Gives (pinned i) :=
  .jet Subset.rfl (steps_subset le_rfl (by tfast))

omit [Hall] [Encore] [WindingPlacement.Interlude] [FinalInsertion.InsertionBounds] [Screen]
  [Switch] [Kit] [Releases] [FinalInsertion.Collars] [FinalInsertion.Marker] [Stripe]
  [FinalInsertion.StationLaw] [FinalInsertion.CollarLaw] [Striped] [Lit] [Notice] [Commissioned] in
lemma trimFine (i) : (detail i).Gives (finePin i) :=
  .jet Subset.rfl (steps_subset le_rfl (by tfast))

omit [Hall] [Encore] [WindingPlacement.Interlude] [FinalInsertion.InsertionBounds] [Screen]
  [Releases] [FinalInsertion.Collars] [FinalInsertion.Marker] [FarApart]
  [FinalInsertion.StationLaw] [FinalInsertion.CollarLaw] [Lit] [Notice] [Commissioned] in
lemma mark_fee (i) : Bill (finePin i) (fun j x => mark j (x 2)) (cap 802) :=
  Striped.mark.jet_comp_linear vertical (mapsTo_univ ..) fun _ hv => hv.2

variable {A : ℝ} {D : Set AsymptoticVector3}

section

omit [Hall] [Encore] [WindingPlacement.Interlude] [FinalInsertion.InsertionBounds] [Screen] [Releases] [FinalInsertion.Marker] [Lit] [Notice] [Commissioned]

/-- Pad extension to the whole workspace, for bills with a branch field. -/
lemma extend {ι : Type} [Index ι] {g : ι → AsymptoticVector3 → 𝓡}
    (hg : Bill (Box.jet (station i).U D) g A)
    (hd : D ⊆ loomWidth) {u : ι → CueNo} (hu : Change u) :
    Bill (Box.jet univ D) (fun k x => pad i (u k) x * g k x) A := by
  simp_rw [pad, mul_assoc]
  exact Taper.spatial (hd.trans (steps_subset (by tfast) (by tfast)))
    (bill_mask (((bill_shade guard_fee _).pull hu).restrict (.jet (subset_univ _) hd)) hg)

lemma slow {f} (h : ∀ i, Bill (pinned i) (f i) A) :
    Tab slowBox (place f) A :=
  sites.tab loom_region (term_site f) fun i => extend (h i) Subset.rfl Change.id

lemma slow_trim {f} (h : ∀ i, Bill (stand i) (f i) A) :
    Tab slowBox (place f) A :=
  slow fun i => (h i).restrict (trim i)

lemma fine {f} (h : ∀ i, Bill (finePin i) (f i) A) :
    Tab thinBox (place f) A :=
  sites.tab thread_region (term_site f) fun i => extend (h i) thread_loom Change.id

lemma series {κ : Type} [Index κ] {f : Port → CueNo → κ → AsymptoticVector3 → 𝓡}
    (h : ∀ i, Bill (finePin i) (Function.uncurry (f i)) A) :
    Bill thinBox (fun k => place (fun i j => f i j k)) A :=
  sites.bill thread_region
    (f := fun i j k => term (fun i j => f i j k) i j)
    (fun _ => term_site _) fun i => extend (h i) thread_loom Change.id.fst

end

/-! ## Construction -/

def ray (i j) (x : AsymptoticVector3) := shade 0.9 (Stripe.guard j (x 2)) * bin i j x

local instance weave : Weave where
  beam := place ray
  soft k := place fun i j => (book i).weak j k
  dose k := place fun i j x => (shots i j x k).dose
  peak := place fun i j x => (aim i j x).r
  axis := place fun i j x => (aim i j x).D
  lens := place fun i j x => (aim i j x).L

local instance freight : Freight where
  fee := place fun i j x => mark j (x 2) * (book i).coeff j x
  pin k := place fun i j x => mark j (x 2) * (book i).pin j k x

open Weave Freight

omit [FinalInsertion.Marker] [FinalInsertion.StationLaw]
  [FinalInsertion.CollarLaw] [Lit] [Commissioned] in
lemma ray_fee (i) : Bill (pinned i) (ray i) 1 :=
  bill_mask ((bill_shade guard_fee 0.9).restrict (.jet (subset_univ _) Subset.rfl))
    ((Notice.mask i).restrict (trim i))

omit [FinalInsertion.Marker] [FarApart] [Lit] [Notice] in
lemma brush (k x) : ‖dose (Part.brush k).index x‖ ≤ (cap 800.99)⁻¹ := by
  refine sites.test (q := fun u => ‖u‖ ≤ _) (term_site _) ?_ ?_
  · rw [norm_zero]; unfold cap; positivity
  intro i j h
  have b := (Commissioned.ordinary i j _ h.1).brush k
  simp only [run, Part.place, Address.dose_cast] at b
  have p : ‖pad i j x‖ ≤ 1 :=
    (norm_mono (pad_range i j x).1 (pad_range i j x).2).trans_eq (by simp)
  rw [term, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) p).trans b

omit [FinalInsertion.Marker] [Lit] in
lemma measured : Measured where
  beam_range :=
    range (f := ray) (fun i j x hx => level_mul (shade_range ..) (Notice.range i j x hx))
  soft_range k := range (fun i j => Notice.soft_range i j k)
  brush := brush
  beam := slow ray_fee
  soft k := fine fun i => (Notice.soft i k).restrict (trimFine i)
  dose k := slow_trim (Notice.dose k)
  peak := slow_trim Notice.peak
  axis := slow_trim Notice.axis
  lens := slow_trim Notice.lens

omit [FinalInsertion.Marker] [Lit] [Commissioned] in
lemma freight_fee : Tab thinBox fee (cap 802.1) :=
  (fine fun i => (mark_fee i).mul ((Notice.freight i).restrict (trimFine i))).mono (by tfast)

omit [FinalInsertion.Marker] [Lit] [Commissioned] in
lemma pin_fee : Bill thinBox pin (cap 802.1) :=
  (series (f := fun i j k x => mark j (x 2) * (book i).pin j k x)
    (fun i => ((mark_fee i).pull Change.id.fst).mul
      ((Notice.pin i).restrict (trimFine i)))).mono (by tfast)

/-! ## Beam positions -/

/-- Authorized location. -/
structure Here (i j x) : Prop where
  lot : x ∈ (station i).U
  guard : 0.9 ≤ Stripe.guard j (x 2)
  bin : bin i j x ≠ 0

omit [Hall] [Encore] [WindingPlacement.Interlude] [FinalInsertion.InsertionBounds] [Screen]
  [FinalInsertion.Marker] [FarApart] [Striped] [Lit] [Notice] [Commissioned] in
lemma ray_here (h : term ray i j x ≠ 0) : Here i j x :=
  have h' : ray i j x ≠ 0 := right_ne_zero_of_mul h
  ⟨(term_site _ i j x h).1, (shade_lt (left_ne_zero_of_mul h')).le, right_ne_zero_of_mul h'⟩

omit [FinalInsertion.Marker] [Lit] [Commissioned] in
lemma nearby (hx : 0.01 ≤ beam x) :
    ∃ i j, Here i j x ∧ ∀ y, Nearby x y → Here i j y := by
  obtain ⟨i, j, h⟩ := shown_nonzero (f := term ray) (lt_of_lt_of_le (by positivity) hx).ne'
  have tx : 0.001 ≤ term ray i j x :=
    (le_trans (by norm_num) hx).trans_eq (sites.eqn (term_site ray) (term_site ray i j x h))
  exact ⟨i, j, ray_here h, fun y hy =>
    ray_here (persists tx (hy.diff ((extend (ray_fee i) Subset.rfl Change.id).tab j)))⟩

namespace Here
variable (h : Here i j x)
include h

omit [Hall] [Encore] [WindingPlacement.Interlude] [FinalInsertion.InsertionBounds] [Screen]
  [FinalInsertion.Collars] [FinalInsertion.Marker] [FarApart] [FinalInsertion.StationLaw]
  [FinalInsertion.CollarLaw] [Striped] [Lit] [Notice] [Commissioned] in
lemma meets : site i j x := ⟨h.lot, (lt_of_lt_of_le (by positivity) h.guard).ne'⟩

omit [FinalInsertion.Marker] [FarApart] [FinalInsertion.StationLaw]
  [FinalInsertion.CollarLaw] [Striped] [Lit] [Commissioned] in
lemma collar : 0.4 ≤ (station i).collar x :=
  Notice.collar i j x h.lot h.bin

omit [FinalInsertion.Marker] [FarApart] [FinalInsertion.StationLaw] [Striped] [Lit] [Commissioned] in
lemma patch : x ∈ yard 7.2 ∩ (station i).patch 0.02 :=
  FinalInsertion.CollarLaw.support _ (lt_of_lt_of_le (by positivity) h.collar).ne'

omit [FinalInsertion.Marker] [FarApart] [FinalInsertion.StationLaw]
  [FinalInsertion.CollarLaw] [Striped] [Lit] [Commissioned] in
lemma pad_one : pad i j x = 1 :=
  (congrArg₂ (· * ·)
    (Taper.keep (le_trans (by norm_num) h.collar))
    (shade_ge (le_trans (by norm_num) h.guard))).trans (one_mul _)

omit [FinalInsertion.Marker] [FarApart] [Lit] [Commissioned] in
lemma post (f) : place f x = f i j x := spot h.meets h.pad_one f

omit [FarApart] [FinalInsertion.StationLaw] [Striped] [Commissioned] in
lemma occupancy : x ∈ yard 7.2 ∩ FinalInsertion.litPort 0.9 :=
  ⟨h.patch.1, Or.inl (le_trans (by norm_num) (Lit.core i j h.patch.2 h.guard).1.ge)⟩

omit [FarApart] [FinalInsertion.StationLaw] [Striped] [Commissioned] in
lemma slant_eq (k) : slant k x = ad k i j :=
  (Lit.core i j h.patch.2 h.guard).2.2 k

section

omit [FarApart] [Commissioned]

lemma on_target : target x = (stamp i j).lens.focus x := by
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · exact (Lit.core i j h.patch.2 h.guard).2.1.trans (Notice.exact_time i j x h.lot)
  · exact h.post fun i j x => (aim i j x).r
  · exact h.post fun i j x => (aim i j x).D
  · exact h.post fun i j x => (aim i j x).L

lemma issued : (issuance x).1 = shots i j x := by
  funext k
  exact Prod.ext ((h.slant_eq k).trans (Notice.exact_ad k i j x h.lot h.bin))
    (h.post fun i j x => (shots i j x k).dose)

lemma plate : (stamp i j).Plate 14 x (issuance x) :=
  let e : issuance x = run i j x := Prod.ext h.issued rfl
  e.symm ▸ run_plate i j x

end

omit [FinalInsertion.Marker] [FarApart] [Lit] [Commissioned] in
lemma soft_eq (k) : soft k x = (book i).weak j k x :=
  h.post fun i j => (book i).weak j k

omit [FinalInsertion.Marker] [FarApart] [Lit] [Commissioned] in
lemma permission (k) (hs : soft k x ≠ 0) : (stamp i j).Open (scene i) k x :=
  Notice.permission i j k x h.lot (by rwa [← h.soft_eq k])

end Here

omit [Commissioned] in
lemma territorial : Territorial where
  occupancy x hx :=
    let ⟨_, _, h⟩ := shown_nonzero (f := term ray) hx
    (ray_here h).occupancy
  focus x hx y hy := by
    obtain ⟨i, j, -, h⟩ := nearby hx
    rw [(h y hy).on_target]
    exact Notice.focus i j y (h y hy).lot

lemma threaded : Threaded where
  marked i x hx hb := by
    obtain ⟨i', j, h, h'⟩ := nearby hb
    obtain rfl := FinalInsertion.Station.port_unique hx h.lot
    exact ⟨stamp i j, Commissioned.good i j, h.on_target, h.permission,
      fun y hy => ⟨(h' y hy).plate,
        fun k => ((h' y hy).slant_eq k).trans (h.slant_eq k).symm⟩⟩

/-! ## Delivery at cues -/

omit [FinalInsertion.Marker] [FarApart] [Lit] [Commissioned] in
lemma full_cue (c : Cue i j x) : Here i j x ∧ Bright x := by
  obtain ⟨hx, m, u⟩ := c
  obtain ⟨b, w⟩ := Notice.active i j x hx u
  have g := Striped.full j _ m
  have h : Here i j x := ⟨hx, by rw [g]; norm_num, by rw [b]; exact one_ne_zero⟩
  refine ⟨h, (h.post ray).trans ?_, fun k => (h.soft_eq k).trans (w k)⟩
  rw [ray, g, shade_ge (by norm_num), b, one_mul]

omit [Hall] [Encore] [WindingPlacement.Interlude] [FinalInsertion.InsertionBounds] [Screen]
  [FinalInsertion.Marker] [FarApart] [Striped] [Lit] [Notice] [Commissioned] in
lemma has_cue (active : fee x ≠ 0 ∨ ∃ k, pin k x ≠ 0) : ∃ i j, Cue i j x := by
  rcases active with hf | ⟨k, hk⟩
  · obtain ⟨i, j, h⟩ := shown_nonzero
      (f := term (fun i j x => mark j (x 2) * (book i).coeff j x)) hf
    obtain ⟨m, u⟩ := mul_ne_zero_iff.mp (right_ne_zero_of_mul h)
    exact ⟨i, j, (term_site _ i j x h).1, m, .inl u⟩
  · obtain ⟨i, j, h⟩ := shown_nonzero
      (f := term (fun i j x => mark j (x 2) * (book i).pin j k x)) hk
    obtain ⟨m, u⟩ := mul_ne_zero_iff.mp (right_ne_zero_of_mul h)
    exact ⟨i, j, (term_site _ i j x h).1, m, .inr ⟨k, u⟩⟩

omit [FarApart] [Commissioned] in
lemma loaded : Loaded where
  cue c :=
    let ⟨h, b⟩ := full_cue c
    ⟨b, h.issued, h.on_target, h.post _, fun _ => h.post _⟩
  idle hw := ⟨by_contra fun hf => hw (has_cue (.inl hf)), fun k =>
    by_contra fun hp => hw (has_cue (.inr ⟨k, hp⟩))⟩

omit [FinalInsertion.Marker] [Lit] [Commissioned] in
lemma charged : Charged where
  fee := freight_fee
  pin := pin_fee
  permission _ h :=
    let ⟨_, _, c⟩ := has_cue h
    (full_cue c).2

end Wrap

public theorem light :
    WStep (HarmonicTransfer.FarApart FinalInsertion.StationLaw
      FinalInsertion.CollarLaw Striped Lit Notice Commissioned)
      (Weave Measured Territorial Threaded Freight Charged : Loaded) := by
  filter_upwards
  intros
  exact ⟨Wrap.weave, Wrap.measured, Wrap.territorial, Wrap.threaded, Wrap.freight, Wrap.charged,
    Wrap.loaded⟩

end PressureFeedback.ShearAmplifier.Loom

end

end OAI.MathematicalPhysics.NavierStokes
