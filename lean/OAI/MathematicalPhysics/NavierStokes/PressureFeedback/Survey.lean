module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LocalProgram.Office
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LocalProgram.PressureInputsAndLowPassSignal
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.PressureEstimateForMarkedLaw
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.ContractForSmoothChannelStability
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.MixedJetCalculus
public import OAI.Analysis.Harmonic.SolidHarmonic.Frame
public import OAI.Analysis.Harmonic.SolidHarmonic.Moments
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Prices
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Pairing
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.Accounting
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Reader
import OAI.Analysis.AsymptoticField.CIWidth
import OAI.Analysis.AsymptoticField.Tropical.NormRules


open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative
open OAI.Analysis.AsymptoticField.SpatialIntegral OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.LocalProgram

open Analysis.AsymptoticField PressureLaw
open Set hiding center
open scoped FastCol FastVJet Quick Matrix Matrix.Norms.Elementwise
open Ports HarmonicTransfer Slot

/-! ## The requests -/

/-- The observation is at one port. -/
inductive Side
  | inward
  | outward

variable [Scale] [Params]

def Side.span : Side → Set 𝓡
  | .inward => cavity
  | .outward => PressureLaw.span

/-- Read on velocity in slot units; return the corresponding jet.
For `inward`, the jet is in child units (as for `β` and, unlike
§N1.2's convention, our singular input jet). -/
def Side.read : Side → 𝓡 → (AsymptoticVector3 → AsymptoticVector3) → Jet
  | .inward => Repinning.receive
  | .outward => fun _ => Repinning.send

/-- Physical profile to test an emission from compact momentum. -/
def Side.test : Side → 𝓡 → Jet → AsymptoticVector3 → AsymptoticVector3
  | .inward => fun t k => singFieldR t ((Nscl ^ 2 * rStar ^ 3)⁻¹ • k)
  | .outward => fun _ k => regField (Rc⁻¹ ^ 3 • k)

/-- Cavity taper; as a function of `rise`, full from 1 − a. -/
def flap (a t : 𝓡) := cstep (rise t + a)

/-- Incidence of regular + singular fields, with a guard on
the singular part to allow arbitrary continuation before the input span. -/
def supply (h j : Line) (t : 𝓡) :=
  regField (h t) + flap 1 t • singFieldR t (j t)

section
variable [Clock]

/-- One specified contest. A clean input (`h`, `j`, actuator `β`,
price `d`, mass fee `m`), one port and time of observation, one scalar
jet probe. -/
structure Request where
  h : Line
  j : Line
  β : Line
  d : ℝ
  m : ℝ
  side : Side
  atTime : 𝓡
  k : Jet
  clean : Clean Clock.parcel h j β d m
  time : atTime ∈ side.span
  unit : ‖k‖ ≤ 1

namespace Request
variable (R : Request)

/-- Target trace in cavity. -/
def wish (t) := R.β t - lp R.h t

def profile : AsymptoticVector3 → AsymptoticVector3 := R.side.test R.atTime R.k

def target : Jet :=
  match R.side with
  | .inward => R.wish R.atTime
  | .outward => 0

def tolerance : ℝ :=
  match R.side with
  | .inward => rent R.atTime R.d
  | .outward => cost 552 * R.m ⊔ rent R.atTime R.d

/-- Contest with signal rule `f`. -/
def ask {σ : Type} (f : Line → σ → 𝓡) : Contest σ where
  size := R.d
  signal := f R.β
  instant := R.atTime
  target := VJet.cform R.k R.target
  tol := R.tolerance

/-- Sending and receiving ends in geometry `g`. -/
def team (g : Vie) : Team where
  Q p := supply R.h R.j p.1 (g.Y p)
  probe x := g.density (R.atTime, x) • R.profile (g.Y (R.atTime, x))

end Request

variable [Switch] [Program] [Office]

/-- The program is eligible (Exit's `Stage.Case`) for *all* requests on
the cleared side. -/
class Licensed : Prop where
  valid [Relay.Helm] [Floor] (R : Request) :
    front.Case Office.cleared Program.panel (R.ask Switch.signal) (R.team sky)

end

/-! ## Physical test fields

We use the clearance condition `Space`: unit ball, and clearance of the child
center during exposure. Thus an inward observation is only allowed during exposure.
-/

/-- Access to a port at `t`. -/
def Side.Allowed (a : Side) (t : 𝓡) : Prop :=
  a = .inward → t ∈ exposure

theorem Side.subset (a : Side) : a.span ⊆ PressureLaw.span := by
  cases a
  · exact cavity_span
  · exact subset_rfl

theorem Side.allowed {a : Side} {t} (ht : t ∈ a.span) : a.Allowed t := by
  rintro rfl
  exact cavity_exposure ht

theorem Request.instant [Clock] (R : Request) : R.atTime ∈ span :=
  R.side.subset R.time

theorem Space.ne {t y} (hy : Space t y) (ht : t ∈ exposure) :
    y ≠ Slot.center t :=
  sub_ne_zero.mp (norm_pos_iff.mp (lt_of_lt_of_le (norm_pos_iff.mpr rStar_pos.ne')
    (hy.room ht)))

/-- Test field with spatial estimates on the clearance region.
Used in two ways:

* as incident, so needing the harmonic-gradient property too;
* as probe, using moment duality.

Both are made of a regular and/or a singular harmonic jet.
-/
structure Glass (t : 𝓡) (f : AsymptoticVector3 → AsymptoticVector3) (B : ℝ) : Prop where
  nonneg : 0 ≤ B
  reg : RegularOn f {y | Space t y}
  jet : ∀ ⦃y⦄, Space t y → JetBound {v | ‖v‖ ≤ portWidth} f y B
  pot : ∀ ⦃y⦄, Space t y → Pot f y

namespace Glass

variable {t : 𝓡} {f g : AsymptoticVector3 → AsymptoticVector3} {A B : ℝ}

theorem mono (h : Glass t f A) (le : A ≤ B) : Glass t f B :=
  ⟨h.nonneg.trans le, h.reg, fun _ hy => (h.jet hy).mono le, h.pot⟩

theorem add (h : Glass t f A) (k : Glass t g B) : Glass t (f + g) (A ⊔ B) :=
  ⟨h.nonneg.trans le_sup_left, h.reg.add k.reg,
    fun _ hy => (h.jet hy).add (k.jet hy), fun _ hy => (h.pot hy).add (k.pot hy)⟩

variable [FarApart] [VJet.ColFunctions]

theorem regular (h : Jet) : Glass t (regField h) ‖h‖ where
  nonneg := norm_nonneg h
  reg := reg_spread Rc (.const h) RegularOn.id
  pot _ _ := pot_spread ..
  jet _ hy := jet_spread (JetBound.const _) (JetBound.id
    (hy.unit.trans (by trop)) (fun _ hv => le_trans hv (by trop)))

theorem singular {j : Jet} (ht : t ∈ exposure ∨ j = 0) :
    Glass t (singFieldR t j) (‖Nscl‖ * ‖j‖) := by
  have nn : 0 ≤ ‖Nscl‖ * ‖j‖ := by trop
  rcases ht with hx | rfl
  · have w : 0 ≤ portWidth := by trop
    exact ⟨nn,
      reg_singFieldR (.const j) (.const t) RegularOn.id (fun _ hy => Space.ne hy hx),
      fun _ hy => jet_singFieldR (JetBound.const _) ((PositiveOrderJetBound.id_box _ w).toOffset w)
        ((CJetOffset.const _).mono w) (hy.room hx),
      fun _ hy => pot_singFieldR (.inl (hy.ne hx))⟩
  rw [singFieldR_zero]
  exact ⟨nn, .const _, fun _ _ => .zero nn, fun _ _ => Pot.const _⟩

end Glass

/-! ## Input

Workspace design needs the incident throughout the pressure interval,
but regularity even beyond.
-/

namespace Clean

variable {q : Path} {h j β : Line} {d m : ℝ} (c : Clean q h j β d m) {t : 𝓡}
include c

theorem off (ht : t ∈ span) : t ∈ exposure ∨ j t = 0 := by
  rcases le_total t 1 with h' | h'
  · exact .inr (c.jzero t ht h')
  exact .inl (cavity_exposure ⟨h', ht.2⟩)

variable [VJet.ColFunctions]

theorem supply_eq (ht : t ∈ span) :
    supply h j t = regField (h t) + singFieldR t (j t) := by
  rw [supply]
  rcases le_total t 1 with h' | h'
  · rw [c.jzero t ht h', singFieldR_zero, smul_zero]
  rw [flap, cstep_one_of_one_le, one_smul]
  exact le_add_of_nonneg_left (cavity_rise ⟨h', ht.2⟩)

theorem supply_onset : supply h j start = 0 := by
  rw [c.supply_eq start_span, c.onset, c.jzero _ start_span start_lt_one.le,
    regField_zero, singFieldR_zero, add_zero]

variable [FarApart]

theorem glass (ht : t ∈ span) :
    Glass t (supply h j t) (‖h t‖ ⊔ ‖Nscl‖ * ‖j t‖) := by
  rw [c.supply_eq ht]
  exact (Glass.regular _).add (Glass.singular (c.off ht))

omit [VJet.ColFunctions] in
theorem peak_size (ht : t ∈ span) :
    ‖h t‖ ⊔ ‖Nscl‖ * ‖j t‖ ≤ peak 1 * d := by
  trop [c.actuator.nonneg, c.regular.bound t ht, c.singular.bound t ht]

end Clean

section
variable {a : 𝓡} {f : Event → AsymptoticVector3}

/-- Use a template only for rise past −a. -/
def wrap (a : 𝓡) (f : Event → AsymptoticVector3) (x : Event) := flap a x.1 • f x

theorem gone {x : Event} (h : rise x.1 ≤ -a) : wrap a f x = 0 := by
  rw [wrap, flap, cstep_zero_of_nonpos (by linarith), zero_smul]

/-- The tapered template is regular even though the template may originally
be valid only during exposure. Glue across an overlap in the safety zone. -/
theorem reg_wrap (ha : a ≤ 6) {S : Set Event} (hS : IsOpen S)
    (hf : RegularOn f (S ∩ {x | -10 < rise x.1})) :
    RegularOn (wrap a f) S := by
  have rz : RegularOn (fun x => rise x.1) S := regular_rise.after RegularOn.id.fst
  refine regularOn_split hS.uniqueDiffOn rz.ni rz.continuousOn (by linarith : -10 < -a)
    ((RegularOn.const 0).congr (fun _ hx => gone hx.2.le)) ?_
  exact ((rz.mono inter_subset_left).add (.const a)).cstep.smul hf

variable [FarApart]

/-- Joint regularity follows by the guard. Where still at risk of hitting
the pole, the guarded singular contribution vanishes. -/
theorem regular_supply [VJet.ColFunctions] {S : Set Event} (hS : IsOpen S)
    (hs : ∀ x ∈ S, x.1 ∈ hours)
    {Y : Places} (hy : RegularOn Y S) (hY : ∀ x ∈ S, Space x.1 (Y x))
    {h j : Line} (hh : Regular h) (hj : Regular j) :
    RegularOn (fun x => supply h j x.1 (Y x)) S := by
  refine (reg_spread Rc (hh.after RegularOn.id.fst) hy).add
    (reg_wrap (a := 1) (f := fun x => singFieldR x.1 (j x.1) (Y x)) (by norm_num) hS ?_)
  exact reg_singFieldR (hj.after RegularOn.id.fst) RegularOn.id.fst (hy.mono inter_subset_left)
    (fun x hx => (hY x hx.1).ne (rise_exposure (hs x hx.1) (le_of_lt hx.2)))
end

omit [Params] in
theorem _root_.OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Slot.Pot.jac
    {f s O x} (ho : OpenRep O) (hs : Shot.OK s O) (hx : x ∈ O)
    (hf : Pot f (s.Y x)) : STF (s.jac (f ∘ s.Y) x) := by
  rw [← hs.jacAt hx, (hs.toIsChange ho).jacAt_comp hx hf.reg]
  exact ⟨(axial_eq_zero _).mp (by rw [← ccurl_eq_axial, hf.curl]),
    (trace_jacobianWithin ..).trans hf.div⟩

/-! ## Observation -/

theorem Request.probe_glass [Clock] [FarApart] [VJet.ColFunctions] (R : Request) :
    Glass R.atTime R.profile (cost 250) := by
  unfold profile
  cases e : R.side with
  | outward => exact (Glass.regular _).mono (by trop [R.unit])
  | inward => exact (Glass.singular (.inl (Side.allowed R.time e))).mono (by trop [R.unit])

namespace Side

open Repinning

variable {t : 𝓡} {a : Side}

lemma cform_smul (c : 𝓡) (k j : Jet) :
    VJet.cform (c • k) j = c * VJet.cform k j := by
  rw [map_smul, smul_apply, smul_eq_mul]

variable [FarApart]

/-- Port readout did not sense the workspace interior. -/
theorem read_eq [HarmFrame] (ht : a.Allowed t) {u v : AsymptoticVector3 → AsymptoticVector3}
    (h : ∀ y, ¬ Space t y → u y = v y) :
    a.read t u = a.read t v := by
  cases a with
  | outward =>
    apply send_congr
    rintro _ ⟨x, hx, rfl⟩
    refine h _ fun hs => ?_
    exact radius_far.not_ge ((norm_sendAt hx).symm.trans_le hs.unit)
  | inward =>
    apply receive_congr
    rintro _ ⟨x, hx, rfl⟩
    refine h _ fun hs => ?_
    have r := hs.room (ht rfl)
    rw [← receive_clear hx r, sub_self, norm_zero] at r
    exact (norm_pos_iff.mpr rStar_pos.ne').not_ge r

variable [HarmCol] [HarmMomentTheory]

/-- Port readout is a moment test, with signs and scales as in `Side.test`. -/
theorem cform_read (ht : a.Allowed t) {m : AsymptoticVector3 → AsymptoticVector3} (hm : Regular m)
    (hb : BoundedSupport m) (h : ∀ y, m y ≠ 0 → Space t y) (k : Jet) :
    VJet.cform k (a.read t (NearlyInternal.cLeray m)) =
        spaceIntegral (fun y => a.test t k y ⬝ᵥ m y) := by
  cases a with
  | inward =>
    rw [test, ping_cform hm hb (fun y hy => (h y hy).room (ht rfl)),
      cform_smul, mul_inv_cancel_left₀ (mul_pos (pow_pos Nscl_pos _) (pow_pos rStar_pos _)).ne']
    rfl
  | outward =>
    have hp : 0 < radius := div_pos Rc_pos (cpowN_pos _)
    have hm0 (y) (hy : m y ≠ 0) : ‖y - 0‖ < ‖radius‖ := by
      simpa only [sub_zero] using (h y hy).unit.trans_lt radius_far
    have w := VJet.cout_form hm hp Rc_pos hm0 (Rc⁻¹ ^ 3 • k)
    simp only [zero_add, sub_zero, cform_smul] at w
    exact mul_left_cancel₀ (pow_ne_zero _ (inv_ne_zero Rc_pos.ne')) w

end Side

/-- Observation is clear of the workspace. -/
structure Clear (v : Venue) (g : Vie) (t : 𝓡) : Prop where
  venue : v.OK
  shot : (g.shot t).OK v.b.Ω
  space : ∀ x ∈ v.b.Ω, Space t ((g.shot t).Y x)

namespace Clear

variable {v : Venue} {g : Vie} {t : 𝓡}

theorem image (c : Clear v g t) {y} (hy : y ∈ (g.shot t).Y '' v.b.Ω) : Space t y := by
  obtain ⟨x, hx, rfl⟩ := hy
  exact c.space x hx

theorem pull (c : Clear v g t) {f : AsymptoticVector3 → AsymptoticVector3}
    (h : RegularOn f {y | Space t y}) :
    RegularOn (f ∘ (g.shot t).Y) v.b.Ω :=
  h.comp c.shot.regY c.space

variable [Clock] {R : Request} (c : Clear v g R.atTime) {m : AsymptoticVector3 → AsymptoticVector3}
include c

variable [FarApart]

theorem test [VJet.ColFunctions] (hm : Source v.b.Ω m) :
    Spool.test v (R.team g) m =
      spaceIntegral (fun y => R.profile y ⬝ᵥ (g.shot R.atTime).push v.b.Ω m y) := by
  refine Eq.trans ?_ ((c.shot.pairing c.venue.board.openΩ).dot (f := R.profile) hm
    (c.pull R.probe_glass.reg))
  simp only [Spool.test, Request.team, smul_dotProduct]
  rfl

variable [HarmCol] [HarmMomentTheory]

/-- The label probe extracts exactly the emission test. -/
theorem score (hm : Source v.b.Ω m) :
    Spool.test v (R.team g) m =
      VJet.cform R.k (R.side.read R.atTime ((g.shot R.atTime).output v.b.Ω m)) := by
  have ho := c.venue.board.openΩ
  exact (c.test hm).trans (Side.cform_read (Side.allowed R.time) (c.shot.regular_push ho hm)
    (c.shot.bounded_push ho hm)
    (fun _ h => c.image (Classical.byContradiction fun hn => h (Shot.OK.push_off _ hn))) _).symm

variable [HarmFrame]

/-- Thus the probe reports on exterior velocity. -/
theorem reporter :
    (g.shot R.atTime).Reports v.b.Ω (R.team g).probe := by
  intro m n hm hn he
  refine (c.score hm).trans (Eq.trans ?_ (c.score hn).symm)
  exact congrArg _ (Side.read_eq (Side.allowed R.time) fun _ hy => he fun hx => hy (c.image hx))

end Clear

/-! ## Windows

Transport spatial estimates to smooth and cleared geometries.
The physical fields (glass) tolerate a fixed portWidth. A pane
certifies that a narrower label direction incurs no extra cost on
composition with position; for probes, it also handles the density
factor. We need three such windows.
-/

open Office

section
variable [FarApart]

theorem Space.add {t y} (hy : Space t y) {z : AsymptoticVector3} (hz : ‖z‖ ≤ portWidth) :
    Space t (y + z) where
  unit := um_add hy.unit (hz.trans (by trop))
  room h := by
    have r := hy.room h
    rwa [add_sub_right_comm, um_add_eq_left ((hz.trans_lt (by trop)).trans_le r)]

variable [Office] [Compare]

omit [FarApart] in
theorem venue_ok : venue.OK := Compare.matchup.day.venue

omit [FarApart] in
theorem span_on : span ⊆ hoursOn := span_wide.trans venue_ok.wide

/-- Ordinary, horizontal-comparison, and pose widths. -/
abbrev lush (_ : AsymptoticVector3) := ball (cost 548)
abbrev flat (_ : AsymptoticVector3) := width
abbrev strips := (venue.pose bandwidth Stage.budget (fun _ => ∅)).thin

variable {t : 𝓡} {g : Vie} {P : AsymptoticVector3 → Set AsymptoticVector3}

abbrev paneBox (P : AsymptoticVector3 → Set AsymptoticVector3) :
    Box AsymptoticVector3 := ⟨Ω, univ, P, ∅, 0⟩

/-- A priced spatial chart. -/
structure Pane (t : 𝓡) (g : Vie) (P : AsymptoticVector3 → Set AsymptoticVector3) :
    Prop extends Clear venue g t where
  y : ∀ x ∈ Ω, CJetOffset (P x) (g.shot t).Y x portWidth
  density : Tab (paneBox P) (g.shot t).density (cost 545)

omit [FarApart] in
theorem smooth_clear (ht : t ∈ hoursOn) : Clear venue smooth t :=
  ⟨venue_ok, Compare.matchup.day.vie.shot ht, fun x hx => Compare.smooth_space (t, x) ⟨ht, hx⟩⟩

omit [FarApart] in
theorem sky_clear (ht : t ∈ hoursOn) : Clear venue sky t :=
  ⟨venue_ok, Compare.matchup.clear.vie.shot ht, fun x hx => Compare.clears (t, x) ⟨ht, hx⟩⟩

namespace Pane

theorem make {d : Drum} (c : ∀ {t}, t ∈ hoursOn → Clear venue g t)
    (rate : g.Rate (d.box venue.b) (cost 545)) (ht : t ∈ span) (hs : t ∈ d.span)
    (w : ∀ x v, v ∈ P x → ∀ c : 𝓡, ‖c‖ ≤ cost 545 / portWidth → c • v ∈ d.thin x) :
    Pane t g P := by
  have hu := span_on ht
  have i x : P x ⊆ d.thin x := fun v hv => by simpa using w x v hv 1 (by trop)
  -- Spend exactly this factor of spare spatial scale.
  obtain ⟨zoom, pos, eq⟩ := exists_col_pos (show 0 < cost 545 / portWidth by trop)
  exact ⟨c hu,
    fun x hx => (((rate.Y.slice hu hs).cjet hx trivial).toOffset.shrink
      pos.ne' (i x) (fun v hv => w x v hv zoom eq.le)).mono (by trop),
    (rate.density.slice hu hs).restrict ⟨subset_rfl, subset_rfl, i, .inr (.inl rfl)⟩⟩

theorem smooth_lush (ht : t ∈ span) : Pane t smooth lush := by
  refine make smooth_clear Compare.matchup.day.rate ht (span_wide ht) (fun _ v hv c hc => ?_)
  change ‖_‖ ≤ _ at hv ⊢
  trop

theorem sky_flat (ht : t ∈ span) : Pane t sky flat := by
  refine make sky_clear Compare.matchup.clear.rate ht (span_wide ht) (fun _ v hv c hc => ?_)
  exact .inl ⟨Horizontal.smul hv.1 _, by trop [hv.2, hc]⟩

theorem sky_strips (ht : t ∈ span) : Pane t sky strips := by
  refine make sky_clear Compare.matchup.clear.rate ht (span_wide ht) (fun _ v hv c hc => ?_)
  rcases hv with hh | ⟨hx, hv⟩
  · exact .inl ⟨Horizontal.smul hh.1 _, by trop [hh.2, hc]⟩
  · refine .inr ⟨hx, ?_⟩
    change ‖_‖ ≤ _ at hv ⊢
    trop

theorem smooth_flat (ht : t ∈ span) : Pane t smooth flat := by
  refine make smooth_clear Compare.matchup.day.rate ht (span_wide ht) (fun _ v hv c hc => ?_)
  change ‖_‖ ≤ _
  trop [hv.2, hc]

end Pane

namespace Glass

variable {f : AsymptoticVector3 → AsymptoticVector3} {B : ℝ}

omit [FarApart] [Compare] in
theorem tab (hf : Glass t f B) (hs : Pane t g P) :
    Tab (paneBox P) (f ∘ (g.shot t).Y) B :=
  .of_cjet rfl (hs.pull hf.reg) hf.nonneg
    (fun _ hx _ => (hf.jet (hs.space _ hx)).comp_offset (hs.y _ hx))

open Metric

omit [Compare] [Office] in
theorem lip (hf : Glass t f B) {x y} (h : Space t x) (small : ‖y - x‖ ≤ portWidth) :
    ‖f y - f x‖ ≤ ‖y - x‖ * (B / portWidth) := by
  have pos : 0 < portWidth := by trop
  have o : IsOpen {x | Space t x} := by
    refine Metric.isOpen_iff.mpr fun x hx => ⟨_, pos, fun y hy => ?_⟩
    rw [← add_sub_cancel x y]
    exact Space.add hx (((dist_eq_norm y x).symm.trans_lt hy).le)
  refine hf.reg.lip_of_cjet o (fun a ha => h.add ?_) pos
    (fun _ hz => (hf.jet hz).mono_set (fun _ hv => mem_closedBall_zero_iff.mp hv))
  trop [small, norm_mono ha.1 ha.2]

/-- Smooth and cleared readings are close even to all horizontal
orders. Mean value for zeroth order, sharp interpolation on labels. -/
theorem close (hf : Glass t f B) (ht : t ∈ span) :
    Tab (paneBox flat) (f ∘ (sky.shot t).Y - f ∘ (smooth.shot t).Y)
      (fine ^ 2 * (B / portWidth)) := by
  have h := Pane.smooth_flat ht
  have a := (hf.tab (Pane.sky_flat ht)).sub (hf.tab h)
  refine .of_cjet rfl a.reg (by trop [hf.nonneg]) fun _ hx _ =>
    a.reg.interp venue_ok.board.openΩ.isOpen subset_rfl (venue_ok.jetThick subset_rfl).step
      (fun _ hx => a.cjet hx trivial) (fun x hx => ?_) _ hx
  have d := (Compare.y.slice (span_on ht) (span_wide ht)).norm hx trivial
  exact (hf.lip (h.space _ hx) (d.trans (by trop))).trans
    (mul_le_mul_of_nonneg_right d (by trop [hf.nonneg]))

end Glass

/-! ## Matching -/

namespace Request

variable [Clock] [VJet.ColFunctions] (R : Request)

theorem smooth_reg : RegularOn (R.team smooth).Q venue.b.dom :=
  regular_supply venue_ok.board.isOpen (fun _ hx => Compare.hours hx.1)
    Compare.matchup.day.vie.regY Compare.smooth_space R.clean.regular.reg R.clean.singular.reg

theorem sky_reg : RegularOn (R.team sky).Q venue.b.dom :=
  regular_supply venue_ok.board.isOpen (fun _ hx => Compare.hours hx.1)
    Compare.matchup.clear.vie.regY Compare.clears R.clean.regular.reg R.clean.singular.reg

theorem smooth_harmonic (x) (hx : x ∈ venue.b.slab span) :
    STF (smooth.jac (R.team smooth).Q x) :=
  Slot.Pot.jac (s := smooth.shot x.1) (f := supply R.h R.j x.1) (x := x.2)
    venue_ok.board.openΩ (Compare.matchup.day.vie.shot (span_on hx.1)) hx.2
    ((R.clean.glass hx.1).pot (Compare.smooth_space x ⟨span_on hx.1, hx.2⟩))

omit [Compare] in
theorem probe (hp : Pane R.atTime g P) :
    Tab (paneBox P) (R.team g).probe (cost 548) :=
  (hp.density.smul (R.probe_glass.tab hp)).mono (by trop)

theorem smooth_probe :
    Tab (Box.jet Ω (ball (cost 548))) (R.team smooth).probe (cost 548) :=
  R.probe (Pane.smooth_lush R.instant)

theorem probe_close :
    Tab (Box.jet Ω width) ((R.team sky).probe - (R.team smooth).probe) fine := by
  let f (g : Vie) := R.profile ∘ (g.shot R.atTime).Y
  let d (g : Vie) := (g.shot R.atTime).density
  have hd : Tab (paneBox flat) (d sky - d smooth) (fine ^ 2) :=
    Compare.density.slice (span_on R.instant) (span_wide R.instant)
  rw [show (R.team sky).probe - (R.team smooth).probe =
        (fun x => (d sky - d smooth) x • f sky x + d smooth x • (f sky - f smooth) x) by
    funext x
    simp only [Pi.sub_apply, sub_smul, smul_sub, sub_add_sub_cancel]
    rfl]
  exact ((hd.smul (R.probe_glass.tab (Pane.sky_flat R.instant))).add
    ((Pane.smooth_flat R.instant).density.smul (R.probe_glass.close R.instant))).mono
      (by trop)

theorem smooth_slice (ht : t ∈ span) :
    Tab (Box.jet Ω (ball (cost 548))) (slice (R.team smooth).Q t)
      (‖R.h t‖ ⊔ ‖Nscl‖ * ‖R.j t‖) :=
  (R.clean.glass ht).tab (Pane.smooth_lush ht)

/-- Day-to-clearing transfer prices. -/
theorem match_ok {σ : Type} (f : Line → σ → 𝓡) :
    (R.ask f).Match venue (R.team smooth) (R.team sky) := by
  have hd := R.clean.actuator.nonneg
  refine ⟨R.smooth_probe, ?_, R.probe_close, ?_, ?_⟩
  · exact Tab.of_slice venue_ok.board R.smooth_reg
      (show 0 ≤ peak 1 * R.d by trop) (fun _ _ => rfl) (fun t ht _ =>
        (R.smooth_slice ht).mono (R.clean.peak_size ht))
  · exact Tab.of_slice venue_ok.board (R.sky_reg.sub R.smooth_reg)
      (show 0 ≤ fine * R.d by trop) (fun _ _ => rfl) (fun t ht _ =>
        ((R.clean.glass ht).close ht).mono
          (show _ ≤ fine * R.d by trop [hd, R.clean.peak_size ht]))
  · intro t ht ha
    obtain ⟨hy, hz⟩ := R.clean.tag t ht ha
    exact ((R.clean.glass ht).tab (Pane.sky_flat ht)).mono (show _ ≤ cost 548 * R.d by trop)

variable [Relay.Helm] [Floor]

theorem sky_probe : Tab ((front.pose span).spatial Ω) (R.team sky).probe Stage.budget :=
  (R.probe (Pane.sky_strips R.instant)).mono (by trop)

theorem sky_incident :
    Tab ((front.pose span).box venue.b) (R.team sky).Q (Stage.budget * R.d) := by
  have hd := R.clean.actuator.nonneg
  exact Tab.of_slice venue_ok.board R.sky_reg (by trop) (fun _ _ => rfl)
    (fun _ ht _ => ((R.clean.glass ht).tab (Pane.sky_strips ht)).mono
      ((R.clean.peak_size ht).trans (by trop)))

end Request

end

/-! ## Time primitive of the input

We need the time primitive of the incident in labels (so the physical
sample points move through the interval). Jets of the incident may be expensive
instantaneously. But we can exploit the positive time majorants on
the incoming harmonic coefficients: the spatial price for
`Request.smooth_slice` is just the max of their sizes (with
unit-conversion factors).
The resulting bounds are especially good for short intervals and/or for
small-total-charge singular inputs.
-/

open Spool

variable {d m : ℝ} {u v : 𝓡 → 𝓡} {h j : Line}

theorem Cover.initial (cu : Cover start finish h d m u)
    {t} (ht : t ∈ span) : ‖intervalIntegral start t u‖ ≤ m :=
  (cu.ni.norm_intervalIntegral_segment cu.nonneg le_rfl ht.1 ht.2).trans cu.total

theorem Cover.by_pair [FarApart]
    (cu : Cover start finish h d m u) (cv : Cover start finish j d m v)
    {s t} (hs : s ∈ span) (ht : t ∈ span)
    {f : 𝓡 → AsymptoticVector3} (hf : NearlyInternalOn f (uIcc s t))
    (bound : ∀ r ∈ span, ‖f r‖ ≤ ‖h r‖ ⊔ ‖Nscl‖ * ‖j r‖) :
    ‖intervalIntegral s t f‖ ≤ ‖Nscl‖ * (‖intervalIntegral s t u‖ ⊔ ‖intervalIntegral s t v‖) := by
  have w := ordConnected_Icc.uIcc_subset hs ht
  have a := cu.ni.mono w
  have b := cv.ni.mono w
  refine (norm_intervalIntegral_le_norm_intervalIntegral hf (a.add b)
    (fun _ hr => add_nonneg (cu.nonneg _ (w hr)) (cv.nonneg _ (w hr)))
    (norm_nonneg Nscl) ?_).trans ?_
  swap
  · rw [intervalIntegral_add a b]
    exact mul_le_mul_of_nonneg_left (IsUltrametricDist.norm_add_le_max ..) (norm_nonneg _)
  intro r hr
  have nu := cu.nonneg _ (w hr)
  have nv := cv.nonneg _ (w hr)
  trop [bound r (w hr), norm_mono nu (le_add_of_nonneg_right nv),
    norm_mono nv (le_add_of_nonneg_left nu), cu.major r (w hr), cv.major r (w hr)]

theorem Clean.tone {q β} (c : Clean q h j β d m) : Tone start finish h d m := by
  rcases c.price.eq_or_lt with rfl | hl
  · exact c.regular
  rw [(c.solo hl).1]
  exact .zero c.actuator.nonneg c.floor

variable [Office] [FarApart]

/-- The space-width tab includes the plain program rates. -/
theorem plain_tab {f A} (hf : Tab (spaceOld venue) f A) (k : ℕ) :
    Tab ((plain k).spatial Ω) (f : AsymptoticVector3 → AsymptoticVector3) A := by
  have g : plan.Gives (plain k) := Drum.Gives.design_plain (by trop)
  exact hf.restrict g.spatial

variable [Compare]

namespace Request

variable [Clock] (R : Request)

variable [VJet.ColFunctions]

theorem plain_interval
    (cu : Cover start finish R.h R.d R.m u)
    (cv : Cover start finish R.j R.d R.m v)
    {s t} (hs : s ∈ span) (ht : t ∈ span) :
    Tab ((plain 4).spatial Ω) (interval s t (R.team smooth).Q)
      (‖Nscl‖ * (‖intervalIntegral s t u‖ ⊔ ‖intervalIntegral s t v‖)) := by
  have board := venue_ok.board
  have qr := R.smooth_reg
  have us := span_on hs
  have ut := span_on ht
  have reg := reg_interval board qr us ut
  refine plain_tab (.of_cjet rfl reg (by trop) (fun x hx _ => ?_)) _
  refine ⟨reg.regAt (board.openΩ.isOpen.mem_nhds hx), fun vs hv => ?_⟩
  rw [cds_interval board qr us ut hx]
  exact cu.by_pair cv hs ht
    ((reg_column (reg_cds_slice board qr vs) hx).ni.mono (board.interval.uIcc_subset us ut))
    (fun _ hr => ((R.smooth_slice hr).cjet hx trivial).bound vs hv)

theorem integral (t) (ht : t ∈ span) :
    Tab ((plain 4).spatial Ω) (interval start t (R.team smooth).Q) (cost 548 * R.m) := by
  obtain ⟨_, cu⟩ := R.clean.tone.cover
  obtain ⟨_, cv⟩ := R.clean.singular.cover
  exact (R.plain_interval cu cv start_span ht).mono
    (by trop [cu.initial ht, cv.initial ht, R.clean.floor])

theorem small (s) (hs : s ∈ span) (t) (ht : t ∈ span) (n : ‖t - s‖ ≤ ‖mesh‖) :
    Tab ((plain 4).spatial Ω) (interval s t (R.team smooth).Q) ((cost 608)⁻¹ * R.d) := by
  obtain ⟨_, cu⟩ := R.clean.tone.cover
  obtain ⟨_, cv⟩ := R.clean.singular.cover
  exact (R.plain_interval cu cv hs ht).mono
    (by trop [cu.mass s hs t ht, cv.mass s hs t ht, n, R.clean.actuator.nonneg])

end Request

end PressureFeedback.LocalProgram

end

end OAI.MathematicalPhysics.NavierStokes
