module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Armor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Zinc.Sidewall
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Mount
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.PoleGuarantee
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Compass
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Cistern
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Real.Pi.Bounds
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Ferry
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Wall in the relay: geometry of exposures

We perform the contact tests of `Armor`, including the
response and crossing claims on the way to
`Zinc.WallFunds`. For slopes and wall–wall and bridge–wall
crossings we apply `Compass`.

The main contact analysis is finding and propagating the
aperture edge at an exposure. Start with one scanning
position: valuation, flag, or glimpse. Move the
chart to locate the opening in the base of the query.
It can neither land nor go deep there. Find which edge.
Now move the chart *out* to cover the entire nudge,
both days. We are at the same edge throughout, not losing
track of it (even if there were multiple chart positions,
it's enough to know the readout determines the meridian).
In particular around each such position the sleeve
valuation is determined by this one depth. This makes it
possible to use a derivative to certify entry when testing
a contour within its range. But we may also have to
make tests uniformly in a neighborhood, involving two
years' sleeves: we use the coherence of edges and slopes
throughout a whole spot.

## Reaching the roof

The deep part of the wall (ample aperture) must cover a roof
band assigned to it. Equally important: where it doesn't give
such coverage, on a crown, any wall contact must be quite
specific. We check these facts purely geometrically (it suffices
to use just one copy for coverage).

One has to be careful near the pole: the cut there is a lowered,
rather flat boundary. The wall need only give roof coverage if
*not* in a certain polar corner, and we'll also assume the contact
test escapes this corner.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall

set_option autoImplicit false

set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open scoped KArith

section
open Ultra ZoomCalc

namespace Signs

open Set

/-! ## Height beyond the polar edge

The wall roof easily clears the pole roof, already at
inclinations near 0.30 of the polar scale. -/

section

open Real

variable {p a z : ℝ}

theorem low_real (hp : 0 < p) (sp : p ≤ 1e-16) :
    low p .minus ∈ Icc 0 (0.26*p) := by
  change 0 ≤ 0.25*p+p^18 ∧ _
  exact ⟨by positivity, show 0.25*p+p^18 ≤ _ by
    have k := pow_le_pow_of_le_one hp.le (by karith [sp]) (show 2 ≤ (18:ℕ) from by decide)
    karith [k, hp, sp * hp]⟩

theorem angle (hp : 0 < p) (sp : p ≤ 1e-16) (ha : a ∈ Icc 0 (0.26*p))
    (hz : z ≤ 1 - 0.04*p^2) :
    0.1*p ≤ arccos (min (1-p^3) (max 0.39 (z / cos a))) := by
  have s : p^2 ≤ 1e-16 := by karith [sp*hp, sp]
  have c : 1 - 0.034*p^2 ≤ cos a := by
    refine le_trans ?_ one_sub_sq_div_two_le_cos
    karith [pow_le_pow_left₀ ha.1 ha.2 2, sq_nonneg p]
  have d : 1 - 0.005*p^2 ≤ cos (0.1*p) := by
    refine le_trans ?_ one_sub_sq_div_two_le_cos
    karith

  rw [← arccos_cos (x := 0.1*p) (by positivity) (by karith [sp, pi_gt_three])]
  refine antitone_arccos ((min_le_right ..).trans (max_le (by karith [d, s]) ?_))
  rw [div_le_iff₀ (by karith [c, s])]
  karith [hz, c, d, sq_nonneg p, cos_le_one a * cos_le_one (0.1*p)]

theorem climbs (hp : 0 < p) (sp : p ≤ 1e-16) (ha : a ∈ Icc 0 (0.26*p))
    {t : ℝ} (ht : 0.1*p ≤ t) :
    0.116 + 1e-6 * p ≤ radial p .minus a t := by
  change _ ≤ -1 * sin a + ((0.116 - 0) - -1 * sin a) * cosh t +
    (0.0001 - a / √p) * sinh t
  have sa := sin_nonneg_of_nonneg_of_le_pi ha.1 (by karith [ha.2, sp, pi_gt_three])
  have sq := sqrt_pos.mpr hp
  have b : √p ≤ 1e-8 := (sqrt_le_left (by positivity)).mpr (by karith [sp])
  have v : a / √p ≤ 1e-6 := by
    rw [div_le_iff₀ sq]
    karith [ha.2, b*sq, sq, Real.sq_sqrt hp.le]
  have l := ht.trans (self_le_sinh_iff.mpr (by karith [hp, ht]))
  karith [one_le_cosh t, sa * one_le_cosh t, hp, l, v*l, v*hp]

theorem height_real (hp : 0 < p) (sp : p ≤ 1e-16)
    (hz : z ≤ 1 - 0.04*p^2) :
    0.116 + 1e-6 * p ≤ rooflet p z :=
  le_min (by karith [sp]) (climbs hp sp (low_real hp sp) (angle hp sp (low_real hp sp) hz))

end

section
variable [Grain] [Zoom]
open Zinc

theorem skyReads {z : K} {Z : Hy ℝ} (r : Reads z Z) :
    Reads (roofK Grain.p z) (rooflet Grain.p Z) :=
  roofK_models Grain.pos (Set.mem_univ _) r

open scoped ZoomCalc.Ferry
theorem height (z : K) :
    z < 1 - 0.04*p^2 → 0.116 + 1e-6 * p ≤ roofK Grain.p z := by
  unfold p
  ferry [z] via [skyReads]
  exact fun _ h => height_real Grain.pos (Grain.tiny.trans (by norm_num)) h.le

end

end Signs

end

section
open Ultra ZoomCalc

open Zinc hiding depth
open Silo Roads
open Set
open Hall (radius)
open Room (Pin)
open Room.Zones (ray)
open scoped Light

/-! ## Profile estimates -/

namespace Skylight

variable [Zoom] [Grain]

/-- Roof of the wall. -/
def height (x : K4) := roofK Grain.p (zed x)

section
open scoped ZoomCalc.KGrow

/-! ### Thresholds -/

variable {x : K4}

omit [Grain] in
theorem latitude (hr : 2 ≤ radius x) :
    Zinc.lat x = ray x 3 := by
  rw [Staff.ray_three, Zinc.lat, max_eq_right hr]

theorem high_z [Starlight] (hu : u x ≤ 0.45) : 0.50 ≤ zed x := by
  unfold u at hu
  unfold zed
  wks [hu]

theorem height_high [Starlight] (hu : 0.30 ≤ u x) :
    0.116 + 0.46*ep < height x := by
  have z : zed x < 1 - 0.04*p^2 := by
    have t : 0.09*p^2 ≤ 1 - (ray x 3)^2 := by
      unfold u at hu
      wks [hu]
    rw [← sq_abs (ray x 3), ← zed] at t
    karith [t, sq_nonneg (1 - zed x), sq_pos_of_pos positive_p]
  exact lt_of_lt_of_le (by wks []) (Signs.height _ z)

variable [Peaks]

theorem peak_form (x : K4) : peak x =
    max (max (Peaks.mid.k |Zinc.lat x|) (Peaks.wall.k |Zinc.lat x|)) (0.116 + 0.46*ep) := by
  unfold peak Peaks.peakK ep
  congr 1
  kgrow []

theorem peak_low (x : K4) : 0.116 + 0.46*ep ≤ peak x := by
  rw [peak_form]
  exact le_max_right ..

theorem mid_le (hr : 2 ≤ radius x) :
    Peaks.mid.k |ray x 3| ≤ peak x := by
  rw [peak_form, latitude hr]
  exact le_max_of_le_left (le_max_left ..)

section
variable [Mounts]

theorem height_eq (hr : 2 ≤ radius x) :
    Peaks.wall.k |Zinc.lat x| = height x := by
  rw [latitude hr, Mounts.eq]
  rfl

theorem height_le (hr : 2 ≤ radius x) :
    height x ≤ peak x := by
  rw [peak_form, height_eq hr]
  exact le_max_of_le_left (le_max_right ..)

theorem peak_cases (hr : 2 ≤ radius x) :
    peak x = 0.116 + 0.46*ep ∨ peak x = Peaks.mid.k |Zinc.lat x| ∨ peak x = height x := by
  rw [peak_form, height_eq hr]
  generalize Peaks.mid.k _ = a, height x = b, 0.116 + 0.46*ep = c
  rcases max_choice (max a b) c with h|h
  · right; rw [h]; exact max_choice ..
  exact .inl h

end

variable [Starlight]

theorem cut_low (x : K4) : 0.116 - 0.32*ep ≤ cut x := by
  suffices a : ∀ w : K, 0 ≤ w → 0.116 - 0.32*ep ≤
      (0.116 - 0.32*ep)*(1-w) + (peak x-p^30)*w from
    a _ (le_max_left ..)
  have h : 0.116 - 0.32*ep ≤ peak x - p^30 := by wks [peak_low x]
  intro w hw
  karith [h*hw]

theorem far_cut (hr : 2 ≤ radius x) (hu : 0.45 < u x) :
    cut x = peak x - p^30 := by
  have h : 1 ≤ ((1 - Zinc.lat x^2) / p^2 - 0.39^2) / (0.42^2 - 0.39^2) := by
    rw [latitude hr]
    unfold u at hu
    wks [hu]
  dsimp only [cut, shape]
  rw [min_eq_left h, max_eq_right zero_le_one, sub_self, mul_zero, zero_add, mul_one]
  rfl

end

/-! ### Paying for the low-latitude case -/

variable [Peaks] [Mounts] [Starlight]

/-- If the wall height compares to the peak then we have
cleared the low-latitude belt. -/
theorem pays [Bridge.Mounts] [Podium] {x}
    (hr : 2 ≤ radius x) (h : peak x - 3*p^30 ≤ height x) :
    0.50 ≤ zed x := by
  by_contra! hz
  have b : 0.55 > Bridge.crownYK (ray x 3) := by
    refine lt_of_not_ge fun k => (hz.trans (by norm_num : (0.50:K) < 0.52)).not_ge ?_
    exact Starlight.scene.latitude k
  have d := Podium.hush b.le
  rw [Mounts.eq] at d
  change height x ≤ _ at d
  wks [h, mid_le hr, d, Bridge.toll (ray x 3)]

variable [Request] [Design] [Block]

/-- A broad band including both the crown and the roof band. -/
def Band (h : Hall K) (x : K4) := cut x - 2*p^30 ≤ h.R x

/-- Escapes the corner, as on the wall assignment
or for a contact that doesn't excuse itself via the pole. -/
def ClearTip (h : Hall K) (x : K4) :=
  u x < 0.30 → 0.116 + 0.1*ep ≤ h.R x

/-- Outlook at a point not deep. -/
def Above (h : Hall K) (x : K4) :=
  0.116 + 0.1*ep ≤ h.R x ∧ height x - h.d ^ s 271.7 < h.R x

namespace Band

variable {h : Hall K} {x : K4}

section
omit [Request] [Design] [Block] [Mounts]

theorem floor (b : Band h x) :
    0.116 - 0.33*ep ≤ h.R x := by
  unfold Band at b
  wks [cut_low x, b]

theorem radius_gt (b : Band h x) (hs : 0 < h.s) : 2 ≤ radius x :=
  (by norm_num : (2:K) ≤ 3).trans (Polder.radius_good hs (by wks [b.floor]))

theorem far (b : Band h x) (hs : 0 < h.s) (hu : 0.45 < u x) :
    peak x - 3*p^30 ≤ h.R x := by
  have f := far_cut (b.radius_gt hs) hu
  unfold Band at b
  rw [f] at b
  karith [b]

end

omit [Mounts] in
theorem of_crown (l : Light h) (c : crown h x) : Band h x := by
  unfold Band; unfold crown gamma at c
  wks l [c]

omit [Mounts] [Request] [Design] [Block] in
theorem escrow (b : Band h x)
    (e : u x ≤ 0.30 → |h.R x - 0.116| ≤ 0.47*ep → False) :
    ClearTip h x := by
  intro hu
  by_contra! k
  exact e hu.le (by wks [k, b.floor])

theorem assigned (l : Light h) (o : owner h x = .wall) (r : Zinc.roof h x) :
    Band h x ∧ ClearTip h x ∧ ¬ Above h x := by
  unfold owner at o
  split at o
  · cases o
  next g =>
    have t (hu : u x < 0.30) : 0.116 + 0.46*ep < h.R x :=
      lt_of_not_ge (fun k => g ⟨hu, k⟩)
    refine ⟨r.1, fun hu => by wks [t hu], fun a => ?_⟩
    have hr := radius_gt r.1 l.width.1
    have high : height x < peak x := by karith [a.2, r.2]
    rcases peak_cases hr with j|j|j
    · rcases lt_or_ge (u x) 0.30 with h|h
      · wks l [t h, r.2, j]
      · exact (high.trans_le (j.le.trans (height_high h).le)).false
    · rw [height_eq hr, ite_eq_left ⟨high.trans_le j.le, j⟩] at o
      cases o
    · exact high.ne j.symm

end Band
end Skylight

/-! ## Applying roof geometry -/

open Skylight Polder

variable [Request] [Design] [Forecast] [Block] [Grain] [Zoom] [Factory]

/-- Enough aperture, and still away from landing. -/
def Deep (b : Brochure) (x : Pin) : Prop :=
  ∃ w e z, Clear w (gamma b.hall) 1.13 z ∧ Place b w e z x

namespace Kit

variable [Starlight]
variable {b : Brochure} (k : Kit b) {x : Pin}
include k

theorem resolution : Precise b.hall (b.hall.d ^ s 271.7) := by
  unfold Precise
  wks k.light []

variable [Guidebook]

theorem cover [AxK.Theory] (hr : 0 < Hall.radius x.2)
    (hz : 0.50 ≤ zed x.2)
    (hw : 0.116 + 0.1*ep ≤ b.hall.R x.2)
    (hl : b.hall.R x.2 ≤ height x.2 - b.hall.d ^ s 271.7)
    (border : height x.2 - 3*p^30 ≤ b.hall.R x.2 ∨ u x.2 ≤ 0.45) :
    Deep b x := by
  obtain ⟨z, _, g, t, l, h⟩ := (k.atlas k.resolution .minus (wing x.2) x.1).cover
    rfl (sphere hr b.hall)
    (by rw [Polder.z]; exact hz)
    (by rw [Polder.scale]; exact hw)
    (by rw [Polder.z]; exact hl)
    (by rw [Polder.z, incl]; exact border)
  exact ⟨.minus, _, z, ⟨le_trans (by unfold gamma; wks k.light []) (le_min l h),
    t.trans (by norm_num)⟩,
    k.of_state hr g⟩

variable [AddressBook] [Recipe]

theorem polar_cover [AxK.Theory] (hr : |b.hall.R x.2 - 0.116| ≤ 2*ep)
    (hu : u x.2 ∈ Icc 0.30 0.45) : Deep b x := by
  have u : u x.2 ≤ 0.8 := hu.2.trans (by norm_num)
  obtain ⟨z, hz, g⟩ := k.trench x ⟨by karith [hu.1], u⟩ hr .minus
  have s := Recipe.address.core_sheet (Recipe.address.inset_core hz)
  obtain ⟨a, t, _⟩ := k.align s g u hr
  refine ⟨.minus, _, z, ⟨?_, by wks [t]⟩, g⟩
  rw [gamma, depth, le_min_iff]
  wks k.light [rims .minus, a, hu]

section
variable [Peaks] [Mounts] [Podium] [Bridge.Mounts] [AxK.Theory]

/-- Below the wall height by a margin means deep. -/
theorem reaches (hc : Band b.hall x.2) (hc' : ClearTip b.hall x.2)
    (nd : ¬ Deep b x) :
    Above b.hall x.2 := by
  have hr := hc.radius_gt k.scale.1
  have r : 0 < Hall.radius x.2 := by karith [hr]
  rcases le_or_gt (u x.2) 0.45 with u|u
  · -- Here the band may have a low cutoff; appeal to the trench.
    have high : 0.116 + 0.1*ep ≤ b.hall.R x.2 := by
      by_contra! low
      exact nd (k.polar_cover (by wks [low, hc.floor])
        ⟨le_of_not_gt (fun g => low.not_ge (hc' g)), u⟩)
    exact ⟨high, lt_of_not_ge fun h => nd (k.cover r (high_z u) high h (.inr u))⟩

  · -- Band close to or above peak; if in doubt we are
    -- in range of the wall roof.
    have bdr := hc.far k.scale.1 u
    have high : 0.116 + 0.1*ep ≤ b.hall.R x.2 := by
      wks [bdr, peak_low x.2]
    refine ⟨high, lt_of_not_ge fun h => ?_⟩
    have z := pays hr (bdr.trans (h.trans (sub_le_self _ (pow_nonneg k.light.dpos.le _))))
    exact nd (k.cover r z high h (.inl ((sub_le_sub_right (height_le hr) _).trans bdr)))

/-- Cover on assignment. -/
theorem roof_deep (o : owner b.hall x.2 = .wall) (r : Zinc.roof b.hall x.2) :
    Deep b x := by
  obtain ⟨c, d, f⟩ := Band.assigned k.light o r
  exact Classical.byContradiction fun h => f (k.reaches c d h)

/-- On the crown, for contacts without the polar escape,
where we are not deep. -/
theorem high_crown (h : crown b.hall x.2)
    (e : u x.2 ≤ 0.30 → |b.hall.R x.2 - 0.116| ≤ 0.47*ep → False)
    (nd : ¬ Deep b x) :
    Above b.hall x.2 :=
  let c := Band.of_crown k.light h
  k.reaches c (c.escrow e) nd

end

variable {w : Copy} {e : Bool} {z : Param K}

/-- Which aperture edges can be seen above? -/
theorem above_edge (h : Above b.hall x.2)
    (hz : z ∈ Course.sheet p) (g : Place b w e z x)
    (hw : -(b.hall.d ^ s 239) ≤ depth w (z.1 1)) :
    w = .minus ∧ Edge w true (z.1 1) ∧ 100*ep ≤ z.2 := by
  have a : -(b.hall.d ^ s 239) ≤ z.1 1 - low p w := hw.trans (min_le_left ..)
  have d : low p w - p^100*p^500 ≤ z.1 1 := by wks k.light [a]
  have l : height x.2 - p^29 ≤ b.hall.R x.2 := by wks k.light [h.2]
  obtain ⟨w', m, t⟩ := (k.read k.coarse hz g).face d
    (by rw [Polder.scale]; exact h.1) l
  rw [Polder.scale] at t
  have v : -(p^2) ≤ z.1 1 - low p w := by wks k.light [a]
  exact ⟨w', abs_le.mpr ⟨v, m⟩, t⟩

/-- Limit on the support. -/
theorem upper [Peaks] [Mounts]
    (hz : z ∈ Course.sheet p) (g : Place b w e z x)
    (hw : -gamma b.hall ≤ depth w (z.1 1)) :
    b.hall.R x.2 < peak x.2 + b.hall.d ^ s 271.7 := by
  rcases lt_or_ge (b.hall.R x.2) (0.116 + 0.01*ep) with u|u
  · wks k.light [u, peak_low x.2]
  have a : -(b.hall.d ^ s 272) ≤ z.1 1 - low p w := hw.trans (min_le_left ..)
  have h := (k.read k.resolution hz g).roof
    (by wks k.light [a]) (by rw [Polder.scale]; exact u)
  exact h.trans_le (add_le_add (height_le (k.radius hz g).1) le_rfl)

/-! ## Marking which aperture wins in the trench

If the aperture of a copy would be more open than a
latch by the switching margin, we'd already be deep.
Thus the switch inequalities determine where each copy
can own such a position.
-/

open ZoomCalc.Cart ZoomCalc.BigZ

theorem switch [GenericTheory]
    (hu : u x.2 ≤ 0.8) (hr : |b.hall.R x.2 - 0.116| ≤ 2*ep)
    (hz : z ∈ Course.sheet p) (hx : Place b .plus e z x)
    {t a} (ht : t ∈ Course.sheet p) (hy : Place b .minus a t x) :
    Merlin.Switch p z t (b.hall.R x.2) := by
  have v := (k.touch hz hx ht hy).waist
  rw [k.state_eq hz hx, incl, Polder.scale] at v
  exact v hu hr

theorem winner [GenericTheory] [AxK.Theory] (nd : ¬ Deep b x)
    (hu : u x.2 ≤ 0.39) (hr : |b.hall.R x.2 - 0.116| ≤ ep)
    {l} (g : Latch b w x l e z) :
    (b.hall.R x.2 ≤ 0.116 → w = .plus) ∧
    (0.116 + 0.1*ep ≤ b.hall.R x.2 → w = .minus) := by
  obtain ⟨rfl, u0, _⟩ := k.waist g hu hr
  have gz : |Merlin.gap p w z| ≤ p^600 := g.close
  have u := hu.trans (by norm_num : (0.39:K) ≤ 0.8)
  have r : |b.hall.R x.2 - 0.116| ≤ 2*ep := by wks [hr]
  have also (v : Copy) : ∃ t ∈ Course.sheet p, Place b v (wing x.2) t x ∧
      Merlin.gap p v t < p^21 := by
    obtain ⟨t, d, h⟩ := k.trench x ⟨u0, u⟩ r v
    have s := Recipe.address.core_sheet (Recipe.address.inset_core d)
    obtain ⟨a, l, _⟩ := k.align s h u r
    refine ⟨t, s, h, lt_of_not_ge fun m => nd ⟨v, _, t, ⟨?_, by wks [l]⟩, h⟩⟩
    rw [depth, le_min_iff, gamma]
    exact ⟨le_trans (by wks k.light []) m,
      by wks k.light [a, hu, (rims v).2]⟩
  cases w
  · refine ⟨fun _ => rfl, fun high => False.elim ?_⟩
    obtain ⟨_, s, h, v⟩ := also .minus
    have c := (k.switch u r g.sheet g.place s h).right (by rwa [Polder.scale])
    wks [c, gz, v]
  · refine ⟨fun low => False.elim ?_, fun _ => rfl⟩
    obtain ⟨_, s, h, v⟩ := also .plus
    have c := (k.switch u r s h g.sheet g.place).left (by wks [low])
    wks [c, gz, v]

end Kit
end

section
open Ultra ZoomCalc

open Zinc hiding depth
open Silo Roads
open Set
open Room (Pin)
open scoped Light

/-! ## Measuring an aperture -/

variable [Request] [Design] [Forecast] [Block] [Grain] [Factory]
variable [AddressBook] [PiecerAll] [Zoom]

/-- One year's gear, including the sleeves and readout.
We extract our aperture readings from the tea. The wall can
only be seen (by valuation or flag) at a true position in
one of its charts, and implies bounds on the meridian.
Similarly—with a loss in precision—for a glimpse.

No queries needed for this base analysis.
-/
structure Clad (b : Brochure) : Prop where
  kit : Kit b
  packed : Packed b
  hot (w) : Cup.Hot b w
  widths : width b ∈ Ioc 0 (b.hall.d ^ s 272 / 1000)

-- Uniform hypotheses within blocks of internal calculations.

set_option linter.unusedSectionVars false

theorem sight.bite [Starlight] {z} (hz : sight z) : Cup.bite z :=
  ⟨by wks [hz.1], hz.2⟩

namespace Clad

variable [Starlight]
variable {b : Brochure} (c : Clad b)
include c
variable {w : Copy} {e l : Bool} {z : Param K} {x : Pin}

theorem light : Light b.hall := c.kit.light

theorem angle (hz : sight z) (hx : Place b w e z x) :
    Cup.angle b w x = z.1 1 :=
  (c.hot w).angle_eq hz.bite.mouth hx

theorem lifts (w l) : Lifts (probe Cup.angle b w l) := by
  cases l
  · exact (c.hot w).hi_lifts
  · exact (c.hot w).lo_lifts

section

variable [ArcTheory] [Recipe]

/-- Differentiate the identity in the chart. -/
theorem tangent (hz : sight z) (hx : Place b w e z x) (u) :
    difZ (Cup.angle b w) x (0, vec b w e x.1 z u) = u.1 1 := by
  have h := c.kit.hol_place hz.sheet w e x.1
  have v (y : Pin) : HolAt (Cup.angle b w) y := ⟨_, (c.hot w).angle_width y⟩
  have p : HolAt (fun _ => x.1) z := .const _
  have germ := (c.hot w).germ hz.bite.mouth e x.1
  have t := difZ_congr germ u
  rw [(v _).difZ_comp (p.pair h), p.difZ_pair h, difZ_const, hx, Prod.mk.eta] at t
  refine t.trans ?_
  rw [HolAt.id.fst.difZ_apply, HolAt.id.difZ_fst, difZ_id]

theorem meter : Meter Cup.angle b where
  kit := c.kit
  angle := c.angle
  hol w l x := by
    cases l
    · exact ⟨_, (c.hot w).hi_width x⟩
    · exact ⟨_, (c.hot w).lo_width x⟩
  read {w e z x} hz hx l u := by
    have v : HolAt (Cup.angle b w) x := ⟨_, (c.hot w).angle_width x⟩
    unfold flux probe
    cases l <;> simp only [lip, sigil, Bool.false_eq_true, ↓reduceIte]
    · rw [(HolAt.const _).difZ_sub v, difZ_const, c.tangent hz hx, neg_one_mul, zero_sub]
    · rw [v.difZ_sub (HolAt.const _), difZ_const, c.tangent hz hx, one_mul, sub_zero]

end

/-! ## Reading the sleeve -/

theorem shield {d f : K} (h : f ≤ 30)
    (g : (50+f) * width b ≤ d) :
    f ≤ Cup.symbol b d :=
  le_min h (le_max_of_le_right (le_sub_iff_add_le'.mpr
    ((le_div_iff₀ c.widths.1).mpr g)))

theorem lower (hz : sight z) (hx : Place b w e z x) (t : |z.2| ≤ 1.13)
    {f : K} (h : f ≤ 30)
    (g : (50+f) * width b ≤ depth w (z.1 1)) (W) :
    f ≤ Cup.val b w W x := by
  rw [(c.hot w).sides hz.bite.mouth hx (t.trans (by norm_num))]
  apply c.shield h
  rw [Cup.lo, Cup.hi, c.angle hz hx]
  exact g

theorem core (d : Deep b x) :
    ∃ w, (∀ W, 19 ≤ Cup.val b w W x) ∧
      b.hall.d ^ s 695 + 68 * width b ≤ depth w (Cup.angle b w x) := by
  obtain ⟨w, e, z, ⟨a, t⟩, hx⟩ := d
  unfold gamma at a
  have hz := sight_of (le_trans (by wks c.light []) a) (t.trans (by norm_num))
  refine ⟨w, c.lower hz hx t (by norm_num) (by wks c.light [a, c.widths]), ?_⟩
  rw [c.angle hz hx]
  wks c.light [a, c.widths]

theorem germ [AxK.Theory] (hz : sight z) (hx : Place b w e z x)
    (t : |z.2| ≤ 1.13) (g : Edge w l (z.1 1)) (W) :
    Cup.val b w W =ᶠ[nhdsZ x] fun y => Cup.symbol b (probe Cup.angle b w l y) := by
  have t' := t.trans (by norm_num : (1.13:K) ≤ 1.136)
  cases l
  · exact (c.hot w).hi_germ hz.bite hx t' (by wks [g.high_side]) W
  · exact (c.hot w).lo_germ hz.bite hx t' (by wks [g.low_side]) W

/-! ## Seeing by valuation or glimpse -/

theorem flag (h : flying b w x) :
    ∃ e z, sight z ∧ Place b w e z x ∧ 42 * width b ≤ depth w (z.1 1) := by
  obtain ⟨e, z, hz, hx⟩ := h
  exact ⟨e, z, hz.sight (by wks [c.widths]), hx, hz.1⟩

theorem unshield {d : K} (h : -69 ≤ Cup.symbol b d) :
    -gamma b.hall ≤ d := by
  have j : -19 ≤ d / width b := by
    have m : -69 ≤ d / width b - 50 :=
      (le_max_iff.mp (le_min_iff.mp h).2).resolve_left (by norm_num)
    wks [m]
  rw [le_div_iff₀ c.widths.1] at j
  unfold gamma
  wks c.light [j, c.widths]

theorem see (h : (∃ W, -69 ≤ Cup.val b w W x) ∨ flying b w x) :
    ∃ e z, sight z ∧ Place b w e z x ∧ -gamma b.hall ≤ depth w (z.1 1) := by
  rcases h with ⟨W, h⟩ | h
  · obtain ⟨e, z, hz, hx⟩ := (c.hot w).awake (lt_of_lt_of_le (by norm_num) h)
    rw [(c.hot w).valuation hz.mouth hx, Cup.lo, Cup.hi,
      (c.hot w).angle_eq hz.mouth hx] at h
    have a : -(b.hall.d ^ s 272) ≤ depth w (z.1 1) := (le_min_iff.mp (c.unshield h)).1
    exact ⟨e, z, sight_of (le_trans (by wks c.light []) a) hz.2, hx, a⟩
  · obtain ⟨e, z, hz, hx, a⟩ := c.flag h
    exact ⟨e, z, hz, hx, by unfold gamma; wks c.light [c.widths, a]⟩

theorem first (h : ((∃ W, -69 ≤ Cup.val b w W x) ∨ flying b w x) ∨
      (∃ P, 0 < Cup.eye b w P x)) :
    ∃ e z, sight z ∧ Place b w e z x ∧ -(b.hall.d ^ s 251) ≤ depth w (z.1 1) := by
  rcases h with h | ⟨P, h⟩
  · obtain ⟨e, z, hz, hx, a⟩ := c.see h
    unfold gamma at a
    exact ⟨e, z, hz, hx, by wks c.light [a]⟩
  · obtain ⟨-, -, a, e, z, hz, hx, -⟩ := (c.hot w).bright h
    rw [Cup.lo, (c.hot w).angle_eq hz.mouth hx] at a
    have g : Edge w true (z.1 1) := a.trans (by wks c.light [])
    have j : -(b.hall.d ^ s 251) ≤ depth w (z.1 1) :=
      g.depth_eq.symm ▸ (abs_le.mp a).1
    exact ⟨e, z, sight_of (le_trans (by wks c.light []) j) hz.2, hx, j⟩

theorem settles [Guidebook] [Recipe] [Peaks] [Mounts]
    (h : (∃ W, -69 ≤ Cup.val b w W x) ∨ flying b w x) :
    Settled b.hall w.token x.2 := by
  obtain ⟨e, z, hz, hx, a⟩ := c.see h
  have j := c.packed.site hz.band hx
  exact {
    annulus := by wks [j.white.1]
    off := by wks [j.off]
    top := fun _ => c.kit.upper hz.sheet hx a
    bridge := fun _ => by wks [j.white.1]
  }

end Clad

end

section
open Ultra ZoomCalc

open Zinc hiding depth
open Silo Roads
open Set
open Room (Pin)
open Skylight
open scoped Light

/-! ## Horizons of movement -/

open Hall (spatialPart)
open ZoomCalc.Cart ZoomCalc.BigZ

section
variable [Request] [Design] [Block] [Grain] [Starlight] [Zoom] [GenericTheory]
variable {h : Hall K} {q : Query} {x y : Pin}

-- `Starlight` is for the tactic parameters.

set_option linter.unusedSectionVars false in
theorem nudge_close (l : Light h) (n : x ∈ nudge h q) :
    size (spatialPart (x.2-q.x.2)) ≤ h.d ^ s 255 ∧
    |h.R x.2 - h.R q.x.2| ≤ h.d ^ s 255 := by
  have a : size (spatialPart (x.2-q.x.2)) ≤ size (x.2-q.x.2) :=
    size_vector_le_iff.mpr fun i => abs_apply_le_size (x.2-q.x.2) i.succ
  rcases n with rfl | ⟨-, d⟩ | ⟨-, b⟩
  · refine ⟨a.trans ?_, ?_⟩
    · rw [sub_self, size_zero]; wks l []
    · rw [sub_self, abs_zero]; wks l []
  · refine ⟨by wks l [a, d], ?_⟩
    rw [Hall.R, Hall.R, ← sub_div, sub_sub_sub_cancel_right]
    wks l [Staff.radius_lip x.2 q.x.2, d]
  · exact b

theorem nudge_diameter (l : Light h) (nx : x ∈ nudge h q) (ny : y ∈ nudge h q) :
    size (spatialPart (y.2-x.2)) ≤ h.d ^ s 254 ∧
    |h.R y.2 - h.R x.2| ≤ h.d ^ s 254 := by
  obtain ⟨x₁, x₂⟩ := nudge_close l nx
  obtain ⟨y₁, y₂⟩ := nudge_close l ny
  refine ⟨?_, by wks l [x₂, y₂]⟩
  rw [← sub_sub_sub_cancel_right y.2 x.2 q.x.2]
  change size (spatialPart (y.2-q.x.2) - spatialPart (x.2-q.x.2)) ≤ _
  wks +size l [x₁, y₁]

end

/-! ## Working with a coupon -/

variable [Request] [Design] [Forecast] [Block] [Grain] [Factory]
variable [AddressBook] [PiecerAll] [Zoom] [Peaks] [Iron]

/-- Two years (possibly the same), equipped including the other
layers to the extent needed. This is the setting to check the
wall contact tests.

Note the difference in precision. For navigating an edge we
have `slide`: keeps us in its vicinity, not necessarily within
the depth of the aperture at the exposure. Separately `drift`
gives very precise control for comparing valuations:
it respects even the retreat unit of the first year.
-/
structure Suit (c : Coupon) : Prop extends Backdrop c where
  day (d) : Clad (c.day d)
  hall (d) : (c.day d).hall = c.y.hall
  picks : Picks Cup.angle c
  escrow {q} : Anchor c q → q.rank = 9 → u q.x.2 ≤ 0.30 →
    |c.y.hall.R q.x.2 - 0.116| ≤ 0.47*ep → False
  slide (d d' w) : Cup.Slide (c.day d) (c.day d') w
  solo : c.pair = false → c.day true = c.day false
  shrink : c.pair → High 0 (width c.z / width c.y)
  drift {w e z x} : Cup.bite z → Place c.y w e z x →
    High 0 ((Cup.angle c.z w x - Cup.angle c.y w x) / width c.y)

namespace Suit

-- Common hypotheses in the verification.

set_option linter.unusedSectionVars false
variable [Starlight] [GenericTheory] [Guidebook] [Recipe]
variable [ArcTheory] [AxK.Theory]
variable [Mounts] [Podium] [Bridge.Mounts]

variable {c : Coupon} (f : Suit c)
include f
variable {w : Copy} {q : Query} {d e : Bool} {x y : Pin} {z : Param K}

theorem light : Light c.y.hall := (f.day false).light

theorem move (d') (nx : x ∈ nudge c.y.hall q) (ny : y ∈ nudge c.y.hall q)
    (hz : sight z) (hx : Place (c.day d) w e z x) :
    ∃ t, Cup.mouth t ∧ Place (c.day d') w e t y ∧ Near c.y.hall z t := by
  obtain ⟨a, b⟩ := nudge_diameter f.light nx ny
  obtain ⟨t, m, ht, k⟩ := (f.slide d d' w).step hz.bite hx (by wks f.light []) a
    (by rw [f.hall]; exact b)
  rw [f.hall] at k
  obtain ⟨i, j⟩ := Cup.later_coord_le k
  exact ⟨t, m, ht, Near.symm ⟨by wks f.light [i], by wks f.light [j]⟩⟩

/-! ## Finding the edge -/

theorem short (a : Anchor c q) (r : 8 ≤ q.rank)
    (nx : x ∈ nudge c.y.hall q) (hz : Cup.mouth z)
    (hx : Place (c.day d) w e z x) :
    |z.2| ≤ 1.13 := by
  by_contra! h
  have j := (f.day d).packed.site (band_of_sheet hz.sheet) hx
  rw [f.hall] at j
  obtain ⟨l, u⟩ := j.landing h.le
  exact (f.music.deep x j.white (l.trans (by norm_num)) u).2 q a (by omega) nx

variable (o : Due c q w.token)
include o

theorem shallow : ¬ Deep (c.day q.base) q.x := by
  intro g
  obtain ⟨v, i, h⟩ := (f.day _).core g
  apply o.anchor.void (f.cast.valid v) o.rank
  rw [f.picks.solid]
  exact ⟨i q.wide, fun _ => h⟩

/-- Witness position in the nudge. -/
theorem witness :
    ∃ x ∈ nudge c.y.hall q, ∃ d e z, sight z ∧ Place (c.day d) w e z x ∧
      -(c.y.hall.d ^ s 251) ≤ depth w (z.1 1) := by
  obtain ⟨x, nx, d, h⟩ := o.scan
  refine ⟨x, nx, d, ?_⟩
  rw [← f.hall d]
  apply (f.day d).first
  rcases h with ⟨W, -, i⟩ | ⟨-, P, i⟩ | i
  · exact .inl (.inl ⟨W, i⟩)
  · exact .inr ⟨P, lt_of_lt_of_le (by norm_num) i⟩
  · rw [f.picks.flag] at i
    exact .inl (.inr i)

/-- Find the edge at the base, by naked geometry. -/
theorem base :
    ∃ l e z, sight z ∧ Place (c.day q.base) w e z q.x ∧
      |lip w l (z.1 1)| ≤ c.y.hall.d ^ s 240 ∧
      (Top c.y.hall q → w = .minus ∧ l = true ∧ 100*ep ≤ z.2) := by
  obtain ⟨x, nx, d, e, z, hz, hx, a⟩ := f.witness o
  have n : q.x ∈ nudge c.y.hall q := .inl rfl
  obtain ⟨t, mt, ht, near⟩ := f.move q.base nx n hz hx
  have short := f.short o.anchor o.rank n mt ht
  have b : -(c.y.hall.d ^ s 240) ≤ depth w (t.1 1) := by
    rw [depth, le_min_iff] at a ⊢
    wks f.light [a, near.angle]
  have v : depth w (t.1 1) < c.y.hall.d ^ s 272 := by
    by_contra! deep
    refine f.shallow o ⟨w, e, t, ⟨?_, short⟩, ht⟩
    rw [f.hall]
    exact deep
  obtain ⟨l, edge⟩ := edges (w := w) (a := t.1 1) (by wks f.light [b, v])
  have sn := sight_of (le_trans (by wks f.light []) b) (short.trans (by norm_num))
  refine ⟨l, e, t, sn, ht, by rw [← edge.depth_eq]; wks f.light [b, v], fun top => ?_⟩
  have k := (f.day q.base).kit
  have h := k.high_crown (by rw [f.hall]; exact top.2)
    (by rw [f.hall]; exact f.escrow o.anchor top.1) (f.shallow o)
  obtain ⟨j, g, u⟩ := k.above_edge h sn.sheet ht (by rw [f.hall]; wks f.light [b])
  exact ⟨j, edge.side.symm.trans g.side, u⟩

/-- Broadcast the edge throughout the nudge and thereby
identify it as the one in the plan. -/
theorem spot : Spot Cup.angle c w q := by
  obtain ⟨l, e, z, hz, h, a, high⟩ := f.base o
  have span (d) (x) (n : x ∈ nudge c.y.hall q) :
      (∃ t, sight t ∧ Place (c.day d) w e t x) ∧
      |probe Cup.angle (c.day d) w l x| ≤ c.y.hall.d ^ s 239 ∧
      Edge w l (Cup.angle (c.day d) w x) ∧
      (Top c.y.hall q → 2*ep ≤ (Cup.read (c.day d) w x).2.2) := by
    obtain ⟨t, mt, ht, near⟩ := f.move d (.inl rfl) n hz h
    have short := f.short o.anchor o.rank n mt ht
    have b : |lip w l (t.1 1)| ≤ c.y.hall.d ^ s 239 := by
      have m := near.angle
      rw [← lip_dist w l] at m
      wks f.light [a, m]
    have edge : Edge w l (t.1 1) := b.trans (by wks f.light [])
    have sn : sight t := ⟨by wks [edge.angle], short.trans (by norm_num)⟩
    rw [probe, (f.day d).angle sn ht, ((f.day d).hot w).time_eq mt ht]
    exact ⟨⟨t, sn, ht⟩, b, edge, fun p₀ => by wks f.light [near.time, (high p₀).2.2]⟩
  obtain rfl : sideOf Cup.angle c w q = l :=
    (span false q.x (.inl rfl)).2.2.1.side
  refine {
    small := fun d _ n => (span d _ n).2.1
    top := fun h => ⟨(high h).1, (high h).2.1⟩
    chart := fun d _ n => ⟨e, (span d _ n).1⟩
    range := ?_
  }
  rintro x d j t n sn ht
  obtain ⟨edge, high⟩ := (span d x n).2.2
  rw [((f.day d).hot w).time_eq sn.bite.mouth ht] at high
  rw [probe]
  rw [(f.day d).angle sn ht] at edge ⊢
  exact ⟨by wks [edge.angle], f.short o.anchor o.rank n sn.bite.mouth ht,
    edge.depth_eq.symm, high⟩

/-! ## Answering the contacts -/

omit o in
theorem cost (w : Copy) (q d W) :
    (reply c w.token q).cost c.y.hall d W = fun _ => width (c.day d) := by
  rw [Reply.cost, f.picks.E, f.picks.tag]
  by_cases t : Top c.y.hall q <;> simp [t]

theorem current : Current c w.token q (reply c w.token q) where
  pos d _ _ := by rw [f.picks.E]; exact (f.day d).widths.1
  value d W y _ n := by
    rw [f.picks.D, f.cost]
    obtain ⟨e, z, hz, hy⟩ := (f.spot o).chart d n
    refine (f.day d).germ hz hy ((f.spot o).range n hz hy).2.1 ?_ W
    rw [← (f.day d).angle hz hy]
    exact ((f.spot o).small d n).trans (by wks f.light [])
  depth_lift d := by rw [f.picks.D]; exact ((f.day d).lifts ..).restrict _
  retreat_lift d := by rw [f.picks.E]; exact .const _
  depth d _ _ := by rw [f.picks.D]; exact (f.day d).meter.hol ..
  retreat d _ _ := by rw [f.picks.E]; exact .const _
  shrink {_} p₀ _ := by rw [f.picks.E, f.picks.E]; exact f.shrink p₀
  drift {y} _ n := by
    rw [f.picks.D, f.picks.D, f.picks.E]
    unfold probe
    rw [lip_diff, mul_div_assoc]
    obtain ⟨e, z, hz, hy⟩ := (f.spot o).chart false n
    have g := f.drift hz.bite hy
    unfold sigil
    split
    · rw [one_mul]
      exact g
    · rw [neg_one_mul]
      exact g.neg
  solo k := by
    rw [f.picks.D, f.picks.D, f.picks.E, f.picks.E, f.solo k]
    exact ⟨rfl, rfl⟩

theorem flag (n : x ∈ nudge c.y.hall q)
    (i : (Iron.get c w.token).flag d x) :
    42 * (reply c w.token q).E d x ≤ (reply c w.token q).D d x := by
  rw [f.picks.flag] at i
  obtain ⟨e, z, hz, hx, a⟩ := (f.day d).flag i
  rw [f.picks.E, f.picks.D, ((f.spot o).range n hz hx).2.2.1]
  exact a

omit o

theorem view (a : Anchor c q) (r : 8 ≤ q.rank)
    (n : x ∈ nudge c.y.hall q)
    (hz : Clear w (38 * width (c.day d)) 1.15 z) (hx : Place (c.day d) w e z x) :
    Due c q w.token := by
  have v := f.day d
  have sn := hz.sight (by wks [v.widths])
  refine ⟨f.cast.valid w, r, a, x, n, d, .inl ⟨false, nofun, ?_⟩⟩
  exact v.lower sn hx (f.short a r n sn.bite.mouth hx) (by norm_num)
    (by wks [v.widths, hz.1]) false

theorem located (w : Copy) : Located c w.token := by
  rintro d W x h
  rw [← f.hall d]
  apply (f.day d).settles
  rcases h with i|i
  · exact .inl ⟨W, le_trans (by norm_num) i⟩
  · rw [f.picks.flag] at i
    exact .inr i

theorem roof (a : owner c.y.hall x.2 = .wall) (r : Zinc.roof c.y.hall x.2) :
    OnRoof c x := by
  intro d W
  rw [← f.hall d] at a r
  obtain ⟨w, i, -⟩ := (f.day d).core ((f.day d).kit.roof_deep a r)
  exact ⟨w.token, f.cast.valid w, i W, fun _ => le_rfl⟩

/-! ## Crossing tests via measured slopes -/

theorem signal : Signal Cup.angle c where
  toBackdrop := f.toBackdrop
  meter d := (f.day d).meter
  packed d := (f.day d).packed
  hall := f.hall
  widths d := by rw [← f.hall d]; exact (f.day d).widths
  slide := by
    intro q w d x e z y d' nx hz hx ny
    obtain ⟨t, m, u⟩ := f.move d' nx ny hz hx
    exact ⟨t, m.sheet, u⟩
  picks := f.picks
  spot := f.spot

theorem earns (w : Copy)
    (walk : ∀ k, Step c w.token k → Walks c w.token k) : Earns c w.token where
  value_lifts d W := ((f.day d).hot w).wash.val W
  value_mem d W x := ((f.day d).hot w).val_mem W x
  solid := by
    intro q _ _
    rw [f.picks.solid]
    exact fun h => h.1
  current := f.current
  corner := fun a _ => f.signal.corner a
  high := fun a _ => f.signal.high a
  flag := f.flag
  walk := fun {k} => walk k

theorem register : Register Cup.angle c where
  current := f.current
  spot := f.spot
  hinge d := (f.day d).meter.hinge
  bore := fun a _ r u _ n => f.signal.bore a r u n
  glint := f.signal.glint
  view := f.view
  earns walk hops := {
    slot := by
      intro X h v
      obtain ⟨w, rfl⟩ := f.cast.tokens h v
      exact f.earns w (fun _ h => walk h)
    located := by
      intro X h v
      obtain ⟨w, rfl⟩ := f.cast.tokens h v
      exact f.located w
    pair := f.signal.pair
    roof := f.roof
    hops := hops
  }

theorem wins : markWins c := by
  intro q w o hu hr
  obtain ⟨e, z, h⟩ := f.signal.center o q.base
  rw [← f.hall q.base] at hr ⊢
  exact (f.day q.base).kit.winner (f.shallow o) hu hr h

end Suit
end

/-! ## In the relay assembly -/

section
namespace Outfit

open Ultra ZoomCalc Silo Zinc Roads ZoomCalc.BigZ

variable [Request] [Design] [Forecast] [Block] [Grain] [Peaks] [Factory]
variable [AddressBook] [PiecerAll]

@[instance_reducible, expose] public def iron : WallIron where
  plan c i := Wall.plan Cup.angle c (.ofSlot i)

section
attribute [local instance] iron
variable [Iron] [RimIron] [FlyIron] [ArcIron] [BridgeIron] [MateIron] [PoleIron] [IronCast]

theorem picks [Zoom] (c : Coupon) : Picks Cup.angle c := by
  intro w
  rw [Copy.token, IronCast.wall]
  change Wall.plan _ _ (Copy.ofSlot w.slot) = _
  rw [Copy.ofSlot_slot]

end

variable [T.Ridge] [T.Glide.Loop] [T.Glide.Cap] [Aperture] [Vista] [T.Bridge.Outlook]
variable [Bell] [Geod.RoundTheory] [Margin] [Rider] [Province.Trust] [Credit] [Broker]
variable [Pack] [Pole.Intake] [Teapot]

omit [Peaks] in
theorem clad [AlmanacTables] [Zoom] [Desk] [Calendar]
    {P : Province} {a : Stagebill} (hp : P.OK) (ha : a.OK P) :
    Clad a.b := by
  have t := Teapot.tea hp
  have u := t.firing ha
  exact {
    kit := gears hp ha
    packed := Pack.packed hp ha
    hot := t.hot ha
    widths := ⟨u.wide.pos, u.wide_small⟩
  }

variable [Iron]

section

variable [Armor] [Scorecard] [Pole.Escrow]
variable [RimSide] [FlySide] [ArcSide] [BridgeFunds] [MateFunds]

theorem suit [AlmanacTables] [Zoom] [Desk] [Calendar]
    {P : Province} {e : Ensemble} (hp : P.OK) (he : e.OK P) :
    Suit e.coupon := by
  have t := Teapot.tea hp
  have y := t.firing he.y
  have z := t.firing he.z
  have yhall : e.coupon.y.hall = P.hall := he.y.hall
  have days (d) : e.coupon.day d = (e.day d).b := by cases d <;> rfl
  refine {
    rim := RimSide.position hp he
    fly := FlySide.position hp he
    arc := ArcSide.position hp he
    bridge := BridgeFunds.funds hp he
    mate := MateFunds.funds hp he
    music := Scorecard.music hp he
    cast := Teapot.cast
    day d := by rw [days]; exact clad hp (he.day d)
    hall d := by rw [days, yhall]; exact (he.day d).hall
    picks := Armor.picks _
    escrow := fun a r u => by
      rw [yhall]
      exact Pole.Escrow.clear hp he a r u
    slide d d' w := by
      rw [days, days]
      exact t.slide (he.day d) (he.day d') w
    drift := fun m h => t.drift_ratio he true (d := false) m h
    solo := fun k => by
      change e.pair = false at k
      exact congrArg Stagebill.b (he.solo (by simp [k])).symm
    shrink := fun pair => ?_
  }
  obtain ⟨i, j, -⟩ := he.pair pair
  have lt : e.y.b.slip.fee.wide < e.z.b.slip.fee.wide := by
    have prev : e.z.b.slip.fee.past = e.y.b.slip.fee.wide := by
      rw [he.z.edition.slip, he.y.edition.slip, i, j]
      exact Calendar.past_fee _
    karith [prev, z.past_pos, z.past_wide]
  have h := (z.wide.price.high lt).div y.wide.low
  rw [sub_self] at h
  exact h

end

variable [Starlight] [Guidebook] [Recipe] [GenericTheory] [ArcTheory] [AxK.Theory]

section
attribute [local instance] iron

public theorem armor [RimIron] [FlyIron] [ArcIron] [BridgeIron] [MateIron] [PoleIron]
    [IronCast] : Armor where
  dial := fun hp ha => (clad hp ha).meter.dial
  picks := picks

end

variable [Armor] [Scorecard] [Pole.Escrow]
variable [RimSide] [FlySide] [ArcSide] [BridgeFunds] [MateFunds]

public theorem jacket [Mounts] [Bridge.Mounts] [Podium] : Jacket where
  register := fun hp he => (suit hp he).register
  wins := fun hp he => (suit hp he).wins

end Outfit
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Relay.Wall.Outfit.iron
  SmoothBranching.ADS.Ext.Relay.Wall.Outfit.armor
  SmoothBranching.ADS.Ext.Relay.Wall.Outfit.jacket

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall
