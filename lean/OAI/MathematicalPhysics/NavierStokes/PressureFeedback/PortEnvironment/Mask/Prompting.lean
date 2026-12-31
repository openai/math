module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PortEnvironment.Mask.BeaconDress
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PortEnvironment.Spring
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PortEnvironment.Port
import OAI.Analysis.AsymptoticField.Length
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.DepthNormalization
import OAI.Analysis.AsymptoticField.MatrixJet
import OAI.Analysis.AsymptoticField.PlanarIsometry.Calculus


open OAI.Analysis.AsymptoticField PlanarIsometry
open SeparatedParameters Stress
open OAI.Analysis.Harmonic.SolidHarmonic OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.PortEnvironment.Mask

open Watch (scan scan_region scan_exposed)
open Cadence Analysis.AsymptoticField Ports MovingDomain PressureFeedback Set
open HarmonicTransfer (FarApart)
open BufferedCylinder (Day Hall Signal Appointment Dates PaidOK)
open scoped FastCol Matrix Matrix.Norms.Elementwise
open StressInverse ReferenceMotion Material Moments

variable [Scale] [p : Params]

/-! ## Euclidean normalization estimates (for tilt) -/

namespace Needle

variable {x y : AsymptoticVector3}
omit p

lemma target (x : AsymptoticVector3) : clen x • Raw.dir x = x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · exact smul_inv_smul₀ (clen_pos.mpr hx).ne' x

lemma unit (hx : x ≠ 0) : Raw.dir x ⬝ᵥ Raw.dir x = 1 := by
  have h := clen_pos.mpr hx
  change ((clen x)⁻¹ • x) ⬝ᵥ ((clen x)⁻¹ • x) = 1
  rw [← sq_clen, clen_smul, abs_of_pos (inv_pos.mpr h), inv_mul_cancel₀ h.ne', one_pow]

lemma reg : RegularOn Raw.dir {0}ᶜ :=
  (regularOn_clen.inv fun _ hx => (clen_pos.mpr hx).ne').smul .id

lemma jet (hx : x ≠ 0) :
    JetBound (Metric.closedBall 0 ‖x‖) Raw.dir x 1 := by
  simp only [Metric.closedBall, dist_zero_right]
  exact (((cjet_clen hx).inv (clen_pos.mpr hx).ne' (by simp)).smul
    (JetBound.id le_rfl (fun _ hv => hv))).mono
      (inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)).le

lemma lip : ‖x‖ * ‖Raw.dir y - Raw.dir x‖ ≤ ‖y - x‖ := by
  rw [← norm_clen, ← norm_smul, smul_sub, target]
  apply um_trans' (z := y)
  · have h : clen x • Raw.dir y - y = -(clen y - clen x) • Raw.dir y := by
      rw [neg_sub, sub_smul, target]
    rw [h, norm_smul, norm_neg]
    refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (norm_clen_sub_le ..)
    rcases eq_or_ne y 0 with rfl | hy
    · simp [Raw.dir]
    · exact (jet hy).norm
  · exact (norm_sub_rev ..).le

end Needle

/-! ## Marker geometry -/

section
variable [Farm]

def lookout (L : PortEnvironment.Launch) :=
  {x | ‖Farm.garden.mark x - L.site‖ < 1}

lemma line {L χ} (h : Beacon.Station L.site χ) :
    Function.support χ ⊆ lookout L :=
  fun _ hx => (h.collar hx).2.trans_lt (Real.exp_lt_one_iff.mpr (by norm_num))

omit p in
lemma inset_site (L) : lookout L ⊆ yard 7 ∩ yard L.edge := by
  have : ∃ r : ℝ, fixed r = L.site ∧ r ≤ 7 ∧ r ≤ L.edge := by
    cases L <;> rw [Launch.site] <;>
      exact ⟨_, fixed_ofScientific .., by norm_num, by norm_num [Launch.edge]⟩
  obtain ⟨r, e, a, b⟩ := this
  unfold lookout
  rw [← e]
  exact fun _ hx => ⟨yard_mono a (.inr hx), yard_mono b (.inr hx)⟩

end

/-! ## Pricing at the scan

For ease of paying real first temporal derivatives we first work at a
wider time radius (`cycle`). -/

/-- Price on wider temporal rate for observing the placement. -/
abbrev speed (t : Tier) := t.fee 304 333 536

variable [FarApart]

open Slot

lemma reaching {t} (ht : t ∈ scan) : sharpMargin ≤ reach t :=
  le_trans (by tfast) (Watch.scan_slot ht).2.2

omit [Scale] [FarApart] in
lemma speed_pos (t : Tier) : 0 < speed t := Real.exp_pos _

omit [Scale] in
lemma speed_one (t : Tier) : 1 ≤ speed t := by cases t <;> tfast

def cycle (t : Tier) (P : Set AsymptoticVector3) : Set ST := steps (speed t)⁻¹ ×ˢ P

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  {X₀ : ℕ → Type} [Model X X₀]

lemma pay {t : Tier} {P : Set AsymptoticVector3} {f : ST → X} {q} (z : 0 ∈ P)
    (h : JetBound (cycle t P) f q (speed t)) :
    Paid False (steps (w t q.1) ×ˢ P) (1, 0) f q (base t) := by
  have a : steps (w t q.1) ×ˢ P ⊆ cycle t P := prod_mono
    (fun _ hx => le_trans hx (show tick t ≤ (speed t)⁻¹ by cases t <;> tfast)) Subset.rfl
  refine ⟨(h.mono (by cases t <;> tfast)).mono_set a, ?_, False.elim⟩
  exact ((h.dirDerivWithin_left_one (inv_pos.mpr (speed_pos t)) fun _ hv => ⟨hv, z⟩).mono
    (by cases t <;> tfast)).mono_set a

lemma watch_cycle {t : Tier} {f : ST → X} {s x} (hr : RegularAt f (s, x))
    (hp : JetBound (steps (speed t)⁻¹) (fun u => f (u, x)) s (speed t)) :
    Paid False (steps (w t s) ×ˢ {0}) (1, 0) f (s, x) (base t) :=
  pay (mem_singleton _) (RegularAt.jetNorm_of_comp_const_fderiv (f := fun u => (u, x)) hr _
    (fun u => hasFDerivAt_prodMk_left u x) hp fun v hv =>
      ⟨v.1, hv.1, Prod.ext rfl (Eq.symm hv.2)⟩)

end

lemma receipt {t} (ht : t ∈ scan) : Real.exp (-p.B 301) ≤ rate t := by
  unfold rate
  trop [reaching ht]

lemma rebate {t} (ht : t ∈ scan) {f : Vec} {x}
    (hf : Paid False (steps (rate t) ×ˢ steps width) (1, 0) f (t, x) lightToll) (i : Tier) :
    Paid False (steps (w i t) ×ˢ ringSet i) (1, 0) f (t, x) (base i) := by
  refine pay (norm_zero.trans_le (slot_pos _).le) ?_
  refine (hf.jet.mono (show lightToll ≤ speed i by cases i <;> tfast)).mono_set (prod_mono ?_ ?_)
  · exact fun _ hv => le_trans hv (le_trans (by cases i <;> tfast) (receipt ht))
  · exact fun _ hv => le_trans hv (show slot i ≤ width by cases i <;> tfast)

variable [Farm]

lemma rebate_slow {f : Vec}
    (h : Slow exposure rate (steps width) (yard 8) lightToll f)
    {Ω} (sub : Ω ⊆ yard 8) (i : Tier) :
    Slow scan (w i) (ringSet i) Ω (base i) f where
  reg := h.reg.mono (prod_mono scan_exposed sub)
  paid _ ht _ hx := rebate ht (h.paid _ (scan_exposed ht) _ (sub hx)) i
  space _ ht _ hx j := rebate ht (h.space _ (scan_exposed ht) _ (sub hx) j) i

omit [Farm] in
lemma cost (i : Tier) : Conditions (base i) scan (w i) where
  gt := by cases i <;> tfast
  open_time := scan_region.isOpen
  width _ _ := ⟨(tick_pos _).le, by cases i <;> tfast⟩
  lower := by cases i <;> tfast
  duration _ ht := norm_hours (scan_exposed ht).1

/-! ## Inputs with plate proxy, once an axis is chosen -/

/-- Temporal observation bill, used for time derivatives in calibration. -/
def Sights (i : Tier) (Y : Vec) :=
  ∀ t ∈ scan, ∀ x ∈ yard 8,
    JetBound (steps (speed i)⁻¹) (fun s => Y (s, x)) t (speed i)

namespace Here
open Filter

variable [Return.Baseline] [YardLaws]
variable {d : ProbeBudget} {χ} (h : Here d χ) {t} {x}
include h

lemma time (obs : Sights d.tier d.Y) (ht : t ∈ scan) (hx : x ∈ yard 8) :
    Paid False (steps (w d.tier t) ×ˢ {0}) (1, 0) (patchY d) (t, x) (base d.tier) :=
  watch_cycle (h.patch_reg.regAt (stage_open.isOpen.mem_nhds ⟨ht, hx⟩))
    (obs t ht _ (h.reverse.onto.mapsTo hx))

lemma density_time (ht : t ∈ scan) (hx : x ∈ yard 8) :
    Paid False (steps (w d.tier t) ×ˢ {0}) (1, 0) (density (patchY d)) (t, x) (base d.tier) :=
  watch_cycle (h.patch_reg.regAt (stage_open.isOpen.mem_nhds ⟨ht, hx⟩)).frame.det
    (((JetBound.const _).mono ((h.reverse.det hx).le.trans (speed_one _))).congr
      (eventually_of_mem (scan_region.isOpen.mem_nhds ht) fun _ ht => h.density_eq ht hx))

end Here

section
variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [Plate]

/-- Reference axis, allowing slight tilt (for P). -/
structure Axis (t : Tier) (Y : Vec) (χ : AsymptoticVector3 → 𝓡) (e : Vec) : Prop where
  slow : Slow scan (w t) (ringSet t) (Function.support χ) (base t) e
  unit : ∀ s ∈ scan, ∀ x, χ x ≠ 0 → e (s, x) ⬝ᵥ e (s, x) = 1
  close : ∀ s ∈ scan, ∀ x, χ x ≠ 0 →
    ‖e (s, x) - (Plate.play 0).axis (s, x)‖ ≤ Real.exp (-p.B 339)
  target : Target t Y χ e

lemma showtime [JoinedLayer.Page] [Days] [Plate.Static] : scan ⊆ (LaunchDepth.Track.screen t1) 0 :=
  let hi := Nat.zero_le t1.m
  scan_exposed.trans ((Plate.Static.exposed hi).trans (Days.card hi).common_subset)

variable [Plate.Signals]

omit [FarApart] in
lemma proxy_rate : Slow exposure rate (steps width) (yard 8) lightToll (Plate.y 0) :=
  (Plate.Signals.slow (show (8 : ℝ) < 9 by norm_num)).1

variable [YardLaws]

lemma near {t x y} (ht : t ∈ scan) (hx : x ∈ yard 8)
    (h : ‖y - x‖ ≤ Real.exp (-p.B 303)) :
    ‖Plate.y 0 (t, y) - Plate.y 0 (t, x)‖ ≤ Real.exp (-p.B 302) := by
  have hm := scan_exposed ht
  have pos : 0 < width := inv_pos.mpr (Real.exp_pos _)
  refine ((proxy_rate.reg.holdLeft hm).lip_of_cjet (YardLaws.isClopen 8).isOpen ?_ pos
    (A := lightToll) ?_).trans (by trop [h])
  · exact fun s hs => YardLaws.add hx (by trop [h, norm_mono hs.1 hs.2])
  · exact fun z hz => (proxy_rate.paid _ hm z hz).jet.right fun _ hv =>
      ⟨norm_zero.trans_le ((Real.exp_pos _).le.trans (receipt ht)),
        (by simpa [Metric.closedBall] using hv)⟩

namespace Here

variable [Return.Baseline] {d : ProbeBudget} {χ} (h : Here d χ)
  (close : ∀ q ∈ stage, ‖d.Y q - Plate.y 0 q‖ ≤ Real.exp (-p.B 303))
include h close

lemma near_ref {t x} (ht : t ∈ scan) (hx : x ∈ yard 8) :
    ‖Plate.y 0 (t, x) - patchY d (t, x)‖ ≤ Real.exp (-p.B 301) * ‖rStar‖ := by
  have k := near ht hx (h.reverse.close _ hx)
  rw [norm_sub_rev] at k
  exact um_trans' (k.trans (by tfast))
    ((close (t, Bearing.undo d.psi x) ⟨ht, h.reverse.onto.mapsTo hx⟩).trans (by tfast))

/-- Common calibration patch, once the marker, proxy and axis estimates are supplied. -/
lemma patch (obs : Sights d.tier d.Y) {e} (axis : Axis d.tier d.Y χ e) :
    Patch (base d.tier) scan (w d.tier) (ringSet d.tier)
      χ (patchY d) (Plate.y 0) e where
  toConditions := cost d.tier
  tiny := fun _ hv => le_trans hv (show slot d.tier ≤ _ by cases d.tier <;> tfast)
  zero := (norm_zero).trans_le (slot_pos _).le
  compact := fun _ hx => (YardLaws.size8 (h.yard_support hx)).trans
    (by cases d.tier <;> tfast)
  regular_cut := h.site.choose_spec.reg
  jet_cut x := by
    have a : Beacon.patchCost ≤ base d.tier := by cases d.tier <;> tfast
    refine ((h.site.choose_spec.jets x).mono a).mono_set (fun _ hv => ?_)
    simpa [Metric.closedBall] using le_trans hv (inv_anti₀ (Real.exp_pos _) a)
  reg := h.patch_reg.mono (prod_mono Subset.rfl h.yard_support)
  time _ ht _ hx := h.time obs ht (h.yard_support hx)
  jac _ ht _ hx := h.density_time ht (h.yard_support hx)
  lower_density _ ht _ hx := by
    have u := h.yard_support hx
    rw [h.density_eq ht u]
    exact ⟨h.reverse.pos u, (h.reverse.det u).ge.trans' (by cases d.tier <;> tfast)⟩
  proxy := rebate_slow proxy_rate h.yard_support _
  axis := axis.slow
  unit _ ht _ hx := .inr (axis.unit _ ht _ hx)
  clear _ ht _ hx := h.clear ⟨ht, h.reverse.onto.mapsTo (h.yard_support hx)⟩
  close := ⟨_, by tfast, fun _ ht _ hx => h.near_ref close ht (h.yard_support hx)⟩
  hits := by
    refine ⟨max (Real.exp (-p.B 339)) Beacon.precision, max_lt (by tfast)
      (Real.exp_lt_one_iff.mpr (by norm_num)), fun t ht θ u => ?_⟩
    obtain ⟨x, hχ, hx, a, b⟩ := Plate.Signals.hit h.site.choose_spec t (scan_exposed ht) θ u
    have n := axis.close t ht x (ne_zero_of_eq_one hχ)
    refine ⟨x, hχ, hx.trans (le_max_right ..), ?_, ?_⟩
    · rw [← sub_add_cancel (e (t, x)) ((Plate.play 0).axis (t, x)), add_dotProduct]
      refine um_add ((norm_dotProduct_le ..).trans ?_) (a.trans (le_max_right ..))
      rw [norm_sample, mul_one]
      exact n.trans (le_max_left ..)
    · rw [← sub_add_cancel (e (t, x)) ((Plate.play 0).axis (t, x)), Pi.add_apply]
      exact um_add ((norm_le_pi_norm ..).trans (n.trans (le_max_left ..)))
        (b.trans (le_max_right ..))

end Here

/-- Availability of axes at the stations of a launch. -/
def Aim (L : PortEnvironment.Launch) (Y : Vec) :=
  ∀ χ, Beacon.Station L.site χ → Function.support χ ⊆ yard 8 → ∃ e, Axis L.tier Y χ e

variable [JoinedLayer.Page] [Days] [Plate.Static]

/-- Use the untilted axis (for E, K). -/
lemma stock {L : PortEnvironment.Launch} {Y}
    (ref : L.tier ≠ .K → EqOn Y (Plate.y 0) stage) :
    Aim L Y := fun _ _ hy => ⟨(Plate.play 0).axis, {
  slow := rebate_slow (Plate.Signals.slow (by norm_num)).2 hy _
  unit _ ht _ hx := Plate.Signals.unit _ (showtime ht) _ (yard8_band (hy hx))
  close _ _ _ _ := by rw [sub_self, norm_zero]; exact (Real.exp_pos _).le
  target k t ht x hx := by
    rw [MovingDomain.frame_congr (p := (t, x))
      ((ref k).eventuallyEq_of_mem (stage_open.isOpen.mem_nhds ⟨ht, hy hx⟩))]
    exact ⟨_, (Needle.target _).symm⟩ }⟩

end

section
variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [Encore] [Act] [BufferedCylinder.Signal]
  [BufferedCylinder.Appointment] [GridOK] [BufferedCylinder.Dates] [Calendar]
  [Routes] [BufferedCylinder.PaidOK]

omit [Farm] in
lemma time_slot (L : PortEnvironment.Launch) : scan ⊆ L.noon :=
  scan_exposed.trans L.exposed
end

/-!
## The tilted beacon through Strip

Through the observation rectangle `scan × beard`, use the actual string
axis, rather than the Plate axis. To pay also through spatial first
derivatives we use `Bearing.P.turn` at order one, interpolating to
pay all the jets we need on this patch (the derivative bound input
has no higher-order requirement).
-/

namespace Tilt
open Bearing

abbrev fees := speed Tier.P
abbrev widths := slot Tier.P
abbrev band := cycle Tier.P (ringSet .P)

def wheel (q : ST) := O2.spin q.2

def chord (Y : Vec) (q) := MovingDomain.frame Y q *ᵥ wheel q

def tilt (Y : Vec) (q) := Raw.dir (chord Y q)

abbrev window : Set ST := scan ×ˢ beard

omit p [FarApart] in
lemma yard8 : beard ⊆ yard 8 :=
  fun _ hx => seven ((inset_site .Strip) hx).1

variable {q : StressInverse.ST}

abbrev reachCone (q : StressInverse.ST) := Geo.cone 1 (timeP q.1) widthP

lemma into (hq : q ∈ window) {c : 𝓡} (hc : ‖c‖ ≤ Real.exp (p.B 332)) {v} (hv : v ∈ band) :
    c • v ∈ reachCone q := by
  obtain ⟨t : ‖v.1‖ ≤ fees⁻¹, x : ‖v.2‖ ≤ widths⟩ := hv
  constructor
  · rw [Prod.smul_fst]
    trop [t, hc, reaching hq.1, reach_pos q.1]
  · rw [Prod.smul_snd]
    have e : ‖c • v.2‖ ≤ widthP := by trop [x, hc]
    exact ⟨e, by simpa using (norm_le_pi_norm _ 2).trans e⟩

variable [YardLaws]

omit [FarApart] in
lemma op : IsOpen window :=
  scan_region.isOpen.prod (isOpen_lt
    (((continuousOn_univ.mp YardLaws.bands.marker.reg.ni.continuousOn).sub
      continuous_const).norm) continuous_const)

omit [FarApart] in
lemma wheel_jet (hq : q ∈ window) : JetBound {v | ‖v.2‖ ≤ 1} wheel q fieldCost := by
  refine (((JetBound.id (P := steps fieldCost) (YardLaws.size8 (yard8 hq.2)) (fun _ h => h)).comp_snd
    (fun _ h => le_trans h YardLaws.bands.large)).clm O2.spin).mono ?_
  exact mul_le_of_le_one_left (Real.exp_pos _).le O2.opNorm_spin_le

lemma thick : JetThick window band := by
  refine JetThick.prod ?_ ?_
  · intro t ht v (hv : ‖v‖ ≤ fees⁻¹) s hs
    refine Watch.scan_near ht ?_
    rw [Watch.margin_eq, add_sub_cancel_left]
    trop [hv, hs]
  · intro x (hx : ‖_‖ < 1) v (hv : ‖v‖ ≤ widths) s hs
    refine um_trans_lt ?_ hx
    have m := YardLaws.bands.marker
    apply (m.reg.lip_of_cjet isOpen_univ (by simp) (inv_pos.mpr (Real.exp_pos _))
      (fun z _ => m.jet z)).trans_lt
    rw [add_sub_cancel_left]
    trop [hs, hv]

variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [Plate] [Depth₁] [Plate.Static]

omit [YardLaws] in
lemma depth {t : 𝓡} (ht : t ∈ scan) {i} (hi : i ≤ t1.m) : d₁ i t = 1 :=
  shallow hi (Plate.Static.exposed le_rfl (scan_exposed ht)).2

variable [JoinedLayer.Page] [Days] [Plate.Charges]

omit [YardLaws] in
lemma reference (hq : q ∈ window) : ReferenceMotion.price⁻¹ ≤ ‖chord (Plate.y 0) q‖ := by
  have hz := Plate.Charges.length (Nat.zero_le _) (by norm_num) _ (showtime hq.1) _
    (yard8 hq.2)
  rw [← norm_clen]
  refine (inv_le_comm₀ (Real.exp_pos _) (norm_pos_iff.mpr hz.positive.ne')).mpr ?_
  simpa only [norm_inv, depth hq.1 (Nat.zero_le _), mul_one] using hz.reciprocal.1.norm

variable [Encore] [Act] [BufferedCylinder.Appointment] [LaunchLabels.Address] [Repinning.Base]
variable {Y : Vec} {x} (h : Bearing.P Y x)
attribute [local trop_rule] norm_mulVec_le
include h

lemma facing (hq : q ∈ window) :
    ReferenceMotion.price⁻¹ ≤ ‖chord Y q‖ ∧
    ‖tilt Y q - (Plate.play 0).axis q‖ ≤ Real.exp (-p.B 339) := by
  have r := reference hq
  have e : ‖chord Y q - chord (Plate.y 0) q‖ ≤ Real.exp (-p.B 339.5) := by
    have h₁ : ‖MovingDomain.frame Y q - MovingDomain.frame (Plate.y 0) q‖ ≤ _ :=
      h.facing _ (Watch.tower hq.1) _ hq.2
    rw [chord, chord, ← Matrix.sub_mulVec]
    trop [h₁, (wheel_jet hq).norm]
  have diff := e.trans_lt (lt_of_lt_of_le (by tfast) r)
  refine ⟨r.trans_eq (norm_eq_of_near diff).symm, ?_⟩
  rw [← mul_le_mul_iff_right₀ ((inv_pos.mpr (Real.exp_pos _)).trans_le r)]
  exact Needle.lip.trans (by trop [e, r])

lemma nz (hq : q ∈ window) : chord Y q ≠ 0 :=
  norm_pos_iff.mp ((inv_pos.mpr (Real.exp_pos _)).trans_le (facing h hq).1)

variable [BufferedCylinder.Signal] [GridOK] [BufferedCylinder.Dates]
  [Calendar] [Routes] [BufferedCylinder.PaidOK]

lemma reg : RegularOn (tilt Y) window := by
  have y := h.law.move.reg.mono (show window ⊆ _ from fun _ hq =>
    (Launch.Strip.noon_lot (time_slot .Strip hq.1)).ge (yard8 hq.2))
  have r : RegularOn (chord Y) window :=
    (y.frame op).mulVec (RegularOn.id.snd.clm O2.spin)
  exact Needle.reg.comp r (fun _ hq => nz h hq)

omit [Days] [JoinedLayer.Page] [Plate.Charges] [YardLaws] in
lemma frame_jet (hq : q ∈ window) :
    JetBound (reachCone q) (MovingDomain.frame Y) q priceP := by
  have hero := h.hero q.1 (time_slot .Strip hq.1).1
  rw [depth hq.1 GridOK.star.lt.le] at hero
  rw [← show Geo.fb Y 1 = MovingDomain.frame Y from funext fun _ => Geo.bar_one _]
  exact hero.frame _ (yard8 hq.2)

omit [Days] [JoinedLayer.Page] [Plate.Charges] in
lemma raw (hq : q ∈ window) :
    JetBound (reachCone q) (chord Y) q (priceP * fieldCost) :=
  (frame_jet h hq).mulVec ((wheel_jet hq).mono_set (fun _ hv =>
    hv.2.1.trans (by tfast)))

/-- Shrink to the scan widths; this discounts nonconstant jet terms enough
to compose with normalization even with a small chord. -/
lemma jets (hq : q ∈ window) : JetBound band (tilt Y) q 1 := by
  have u := Needle.jet (nz h hq)
  rw [← um_box_eq] at u
  apply u.comp_offset
  obtain ⟨c, hc, e⟩ := MovingDomain.exists_billet (Real.exp_pos (p.B 332))
  refine ((raw h hq).toOffset.shrink hc ?_ (fun _ => into hq e.le)).mono ?_
  · intro v hv
    simpa using into hq (c := 1) (by tfast) hv
  · rw [e]
    exact le_trans (by tfast) (facing h hq).1

lemma space (hq : q ∈ window) (i) : ‖Geo.dh i (tilt Y) q‖ ≤ fees := by
  have u := Needle.jet (nz h hq)
  unfold tilt
  rw [Geo.dh, u.reg.cdr.dirDerivWithin_comp (raw h hq).reg.cdr (mapsTo_univ ..)]
  refine (u.dirDerivWithin_ball (norm_pos_iff.mpr (nz h hq)) _).norm.trans ?_
  have f := frame_jet h hq
  have g := wheel_jet hq
  have b : ‖dirDerivWithin univ (0, asymptoticUnitVec i) (MovingDomain.frame Y) q‖ ≤ _ :=
    h.turn _ (Watch.tower hq.1) _ hq.2 i
  have c := (g.cd (v := (0, asymptoticUnitVec i)) (norm_asymptoticUnitVec i).le).norm
  have dd := f.reg.cdr.dirDerivWithin_mulVec g.reg.cdr (0, asymptoticUnitVec i)
  change dirDerivWithin _ _ (chord Y) q = _ at dd
  rw [dd]
  trop [f.norm, g.norm, b, c, (facing h hq).1]

/-- Interpolate the `space` pointwise discount to all orders on this thick window. -/
lemma turn (i) : ∀ q ∈ window, JetBound band (Geo.dh i (tilt Y)) q fees := by
  have r : RegularOn (Geo.dh i (tilt Y)) window := (reg h).cds_univ op [_]
  apply r.interp op Subset.rfl thick.step (B := 1 / widths) _ (fun _ hq => space h hq i)
  intro q hq
  refine (jets h hq).dirDerivWithin_of_width _ (slot_pos _) fun c e => ?_
  constructor
  · simpa [steps] using (inv_pos.mpr (speed_pos .P)).le
  · simpa [ringSet, steps, norm_smul, norm_asymptoticUnitVec] using e.le

lemma aim : Aim .Strip Y := by
  intro χ ha _
  have sub := line ha
  have z : (0 : AsymptoticVector3) ∈ ringSet .P :=
    norm_zero.trans_le (slot_pos _).le
  have w : ∀ {t y}, t ∈ scan → χ y ≠ 0 → (t, y) ∈ window :=
    fun ht hx => ⟨ht, sub hx⟩
  exact ⟨tilt Y, {
    unit := fun _ ht _ hx => Needle.unit (nz h (w ht hx))
    close := fun _ ht _ hx => (facing h (w ht hx)).2
    target := fun _ _ ht _ hx => ⟨_, (Needle.target _).symm⟩
    slow := {
      reg := (reg h).mono (prod_mono Subset.rfl sub)
      paid := fun _ ht _ hx => pay z
        ((jets h (w ht hx)).mono (speed_one _))
      space := fun _ ht _ hx i => pay z (turn h i _ ⟨ht, sub hx⟩) } }⟩

end Tilt

/-! ## Arms for all launches -/

open Launch
variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [Encore] [Act]
variable [BufferedCylinder.Signal] [BufferedCylinder.Appointment] [LaunchLabels.Address]
variable [Plate] [Repinning.Base]
variable [GridOK] [BufferedCylinder.Dates] [Calendar] [Routes] [BufferedCylinder.PaidOK]

lemma sights {L : PortEnvironment.Launch} {c : Cargo} {d x} (h : L.Plain c d x) :
    Sights L.tier c.Y := by
  intro t ht x hx
  have hero := h.hero t (time_slot L ht).1
  have n := (zero_lt_one.trans_le (h.gauge.lo t))
  have z := Geo.zero_box n (show 0 ≤ L.scale from (Real.exp_pos _).le)
  have a : (speed L.tier)⁻¹ ≤ L.run t := by
    unfold run
    ratify L.tier [reaching ht]
  exact ((hero.position x hx).left (fun _ hv => ⟨le_trans hv a, z⟩)).mono (by ratify L.tier)

lemma sights_K [WindingPlacement.Interlude] {Y ψ x} (h : Bearing.K Y ψ x) :
    Sights .K Y := by
  intro t ht x hx
  have u := time_slot K ht
  refine (((h.receipt.catchJets t u.1).position x ((K.noon_lot u).ge hx)).mono (by tfast)).mono_set ?_
  exact fun _ hv => le_trans hv (show (speed K.tier)⁻¹ ≤ _ by trop [reaching ht, reach_pos t])

variable [Return.Baseline] [Depth₁] [YardLaws] [Plate.Signals]
variable [HarmCol] [HarmMomentTheory] [BeaconAPI]

lemma prompting {L : PortEnvironment.Launch} {c : Cargo} {x}
    (hw : (L.desk c).World) (hy : L.Berth c.Y x)
    (box : Bearing.Box c.psi) (rev : Bearing.Box (Bearing.undo c.psi))
    (obs : Sights L.tier c.Y) (aim : Aim L c.Y) :
    Loaded L (L.desk c) := by
  intro χ h
  have g : Here (L.desk c) χ :=
    ⟨hw, L.omega c, box, rev, ⟨_, h⟩, fun _ hx => ((inset_site L) (line h hx)).1, fun ht hx =>
      have u := time_slot L ht
      (L.late u.1 (.inl (L.noon_pin u).1.le)).2.ge ((inset_site L) (line h hx)).2⟩
  obtain ⟨e, a⟩ := aim χ h g.yard_support
  refine g.emit (g.patch ?_ obs a) a.target
  intro q hq
  have ht := time_slot L hq.1
  exact (hy.close ((L.noon_lot ht).ge hq.2) ht.2).trans
    (div_le_self (Real.exp_pos _).le (Depth₁.line.one_le (Nat.zero_le _) q.1))

lemma load_plain {L : PortEnvironment.Launch} {c : Cargo} {d x}
    (h : L.Plain c d x) (w : (L.desk c).World) (simple : c.psi = id)
    (aim : Aim L c.Y) :
    Loaded L (L.desk c) :=
  prompting w h.toBerth (simple.symm ▸ Bearing.Box.id_box)
    (simple.symm ▸ Bearing.Box.id_undo) (sights h) aim

variable [JoinedLayer.Page] [Days] [Plate.Static]

public lemma load_P [Plate.Charges] {Y x} (h : Bearing.P Y x) (w : (Strip.desk (cargoP Y)).World) :
    Loaded Strip (Strip.desk (cargoP Y)) :=
  load_plain (plain_P h) w rfl (Tilt.aim h)

public lemma load_E [Plate.Charges] [Plate.OnScreen] [Plate.CurrentLaws]
    {L : PortEnvironment.Launch} (e : L.E) (w : (L.desk cargoE).World) :
    Loaded L (L.desk cargoE) :=
  load_plain e.plain w rfl (stock (fun _ => e.reference.mono (prod_mono (time_slot L) Subset.rfl)))

public lemma load_K [WindingPlacement.Interlude] {Y ψ x s m} (h : Bearing.K Y ψ x)
    (w : (K.desk (cargoK Y ψ s m)).World) :
    Loaded K (K.desk (cargoK Y ψ s m)) :=
  prompting w h.toBerth h.box h.reverse (sights_K h)
    (stock fun k => (k rfl).elim)

end PressureFeedback.PortEnvironment.Mask

end

end OAI.MathematicalPhysics.NavierStokes
