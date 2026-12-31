module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Sun.Yard
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.GliderGem
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.TallChance

/-!
  The glider probes live in chambers, adapted at once to several regimes.

  * Quantize width by aperture (`radial`, `crest`): the tangential window is
    longer in the halo region. Depth only pays the wave radial width.
  * Further partition by facing price (angular mismatch, capped downward on
    the size). A chamber should not only contain discs and be wide in the
    sense of Zoom but allow moving at the glider velocity; this is used to
    estimate transport even at these very different widths. This condition
    is automatic by coasting with glider momentum.
  * Take the final ray test, including its window (Penrose position and
    momentum): this stays in a single chamber, using homogeneity to come
    back to the band. Conversely retained hard support corresponds to the
    narrowest facing chamber; with halo localization we read it out in the
    ray test's own coordinates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Sun

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc T.Glide RoadRates
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom]
open Shell Yard

variable (c : Chance)

/-- Navigation-charts budget in units of the width. -/
def g := geo c.y
theorem cheap : 0 < g c ∧ g c < c.ω * 1e-50 := by unfold g; ezprice [c.y.pos]
abbrev angular := c.ω * (0.4 - 0.80 * κ)
abbrev crest := c.ω * (0.2 + 1.12 * κ)
abbrev radial := c.ω * (0.6 + 0.53 * κ)
abbrev plait := c.ω * (0.4 - 1.1 * κ)
abbrev elbow := c.ω * 0.05
abbrev noon := mon (c.ω * 0.275)
def Core (x : K) := Price (plait c) (x - noon c)
open Classical in def range (x : K) := if Core c x then crest c else radial c

abbrev early := c.ω * 0.271
abbrev late := c.ω * 0.276

theorem range_le (x) : range c x ≤ radial c := by
  unfold range; split
  · price [cheap c]
  · exact le_rfl

theorem crest_le_range (x) : crest c ≤ range c x := by
  unfold range; split
  · exact le_rfl
  · price [cheap c]

theorem g_lt_early : 14*g c < early c := by price [cheap c]
theorem g_lt_crest : 14*g c < crest c := by price [cheap c]
theorem angular_nonneg : 0 ≤ angular c := by price [cheap c]

/-- Station window, spanning the noon scene and overlapping the fan. -/
structure Watch (x : K) : Prop where
  pos : 0 < x
  price : Price (early c) x
  low : Low (late c) x

/-- The pocket cart reader, preserving Cartesian momenta. -/
abbrev view (z : Pt) : Pt := (c.b.pocketChart z.1,z.2)

abbrev looks (z : Pt) :=
  gauge (angular c) (c.b.gCart (view c z).1) z.2 (ghost c.b z.1)

abbrev facing (l : ℝ) (z : Pt) :=
  Faces (angular c) l (c.b.gCart (view c z).1) z.2 (ghost c.b z.1)

/-- Band station phase space, in pocket position and Cartesian momentum. -/
structure Place (z : Pt) : Prop where
  watch : Watch c (z.1 2)
  band : ExactPrice 0 z.2

/-- Two points belong to a single chamber. -/
structure Pair (z v : Pt) : Prop where
  wide : High (range c (z.1 2)) (v.1 - z.1)
  depth : High (radial c) (v.1 2 - z.1 2)
  mom : High (elbow c) (v.2 - z.2)
  level : looks c v = looks c z

def room (z : Pt) := {v | Pair c z v}

variable {c} {x y : K} {z v : Pt}

theorem Core.jump (h : Core c x) (d : High (radial c) (y-x)) : Core c y := by
  exact ((d.price.mono (by price [cheap c])).sub_trans h)

theorem range_eq (d : High (radial c) (y-x)) : range c y = range c x := by
  have e : Core c y ↔ Core c x := ⟨(·.jump d.sub_symm),(·.jump d)⟩
  unfold range; split <;> split <;> grind

theorem Watch.jump' (h : Watch c x) (d : High (late c) (y-x)) : Watch c y := by
  have p := d.abs_lt h.low
  rw [abs_of_pos h.pos] at p
  refine ⟨by linarith only [(abs_lt.mp p).1], ?_, ?_⟩
  · simpa using (d.price.mono (show early c ≤ _ by price [cheap c])).add h.price
  · zprice [d,h.low]

theorem Watch.jump (h : Watch c x) (d : High (radial c) (y-x)) : Watch c y :=
  h.jump' (d.mono (by price [cheap c]))

theorem Pair.refl (c z) : Pair c z z := by
  exact ⟨by simp, by simp, by simp, rfl⟩

theorem Pair.symm (p : Pair c z v) : Pair c v z :=
  ⟨(range_eq p.depth).symm ▸ p.wide.sub_symm,p.depth.sub_symm,p.mom.sub_symm,p.level.symm⟩

theorem Pair.trans {w} (p : Pair c z v) (q : Pair c v w) : Pair c z w :=
  ⟨(show High _ (w.1-v.1) from range_eq p.depth ▸ q.wide).sub_trans p.wide,
    q.depth.sub_trans p.depth,q.mom.sub_trans p.mom,q.level.trans p.level⟩

theorem Pair.room_eq (p : Pair c z v) : room c v = room c z :=
  Set.ext fun _ => ⟨p.trans,p.symm.trans⟩

theorem room_self : z ∈ room c z := .refl ..

theorem Place.move (hz : Place c z) (p : Pair c z v) : Place c v :=
  ⟨hz.watch.jump p.depth,J.Eye.exact_disc hz.band (p.mom.mono (by price [cheap c]))⟩

/-- Annulus input at chance costs. -/
structure Clock (c : Chance) : Prop extends yard : Yard c.b (g c)

namespace Clock

variable (h : Clock c)
include h

theorem site {u : Posn} (hu : Watch c (u 2)) : u ∈ site c.b (g c) :=
  h.yard.site_of_depth (hu.price.high (by price [cheap c]))

variable (hz : Place c z)
include hz
variable [ArcTheory] [Silo.Warden.LowTheory]

theorem faces : facing c (looks c z) z :=
  let hu := h.site hz.watch
  .self (h.yard.healthy (h.yard.site_turf hu)) hz.band.ne_zero (h.yard.normalize hu).1
    (angular_nonneg c)

theorem faces_room (p : Pair c z v) : facing c (looks c z) v :=
  p.level ▸ h.faces (hz.move p)

variable [TransferTheory] [FilterTheory]

theorem disc_room : disc (radial c) z ⊆ room c z := by
  intro v hv
  obtain ⟨du,dp⟩ := high_prod_iff.mp hv
  obtain ⟨s,l⟩ := h.yard.advected (h.site hz.watch)
  have step := disc_anti
    (show looks c z + 14*g c ≤ radial c by price [cheap c,(h.faces hz).bound]) hv
  exact ⟨du.mono (range_le ..),du.apply 2,dp.mono (by price [cheap c]),
    (l.faces_disc hz.band (h.faces hz) v step).gauge_eq⟩

theorem wide_room : WideZ (room c z) :=
  ⟨_,fun _ hp _ hv => Pair.trans hp (h.disc_room (hz.move hp) hv)⟩

/-- Angular gain for the drift of envelopes. -/
theorem envelope_drift {f : Pt → KC} {a b : ℝ}
    (hf : Hol f (room c z)) (pf : ∀ v ∈ room c z, Price a (f v))
    (br : b ≤ a + looks c z - 3*(14*g c) - radial c)
    (bt : b ≤ a - (range c (z.1 2) + 14*g c)) :
    Price b (difZ f z (drift c.b z.1 z.2)) := by
  obtain ⟨s,l⟩ := h.yard.advected (h.site hz.watch)
  have step := (g_lt_crest c).le.trans (crest_le_range c (z.1 2))
  let q := Mirror.surf (c.b.gCart ∘ c.b.pocketChart) (ghost c.b) z.1 z.2
  have m : Set.MapsTo (fun u => (u,q u)) (Advects.rail (range c (z.1 2)) z.1) (room c z) := by
    rintro u ⟨hu,e⟩
    exact ⟨hu,by change High _ (u 2 - _); simp [e],
      (l.surf_high hz.band step hu).mono (by price [cheap c, crest_le_range c (z.1 2)]),
      (l.faces_surf hz.band (h.faces hz) (disc_anti step hu)).gauge_eq⟩
  exact l.price_drift hz.band (h.faces hz).price (hf.mono (h.disc_room hz))
    (fun _ v => pf _ (h.disc_room hz v))
    (hf.comp (Hol.id.pair ((l.surf_hol _).mono (fun _ v => disc_anti step v.1))) m)
    (fun _ v => pf _ (m v)) br bt

end Clock

namespace Clock

variable (h : Clock c) (hz : Place c z)
include h hz

omit h hz in
theorem Pair_small (p : Pair c z v) : v ∈ disc (14*g c) z :=
  high_prod_iff.mpr ⟨p.wide.mono ((g_lt_crest c).le.trans (crest_le_range ..)),
    p.mom.mono (by price [cheap c])⟩

theorem peep {a : K → Pt} (ha : Arc a) (m : Set.MapsTo a delta (room c z)) :
    Peep c.b (g c) 0 (fun t => (a t).1) (fun t => (a t).2) := by
  have p : Pair c z (a 0) := m High.zero
  exact ⟨ha.fst,ha.snd,fun _ ht => (high_prod_iff.mp (Pair_small (p.symm.trans (m ht)))).1,
    h.site (hz.move p).watch,fun _ ht => (hz.move (m ht)).band⟩

theorem view_hol [ArcTheory] : Hol (view c) (room c z) :=
  fun _ ha m => (h.yard.peep_chart (h.peep hz ha m)).pair ha.snd

variable [ArcTheory] [TransferTheory] [FilterTheory] [Silo.Warden.LowTheory]

theorem pilot_hol : Hol (pilot c.b.gCart ∘ view c) (room c z) :=
  fun _ ha m => (h.yard.peep_track (h.peep hz ha m)).energy_arc

variable [ElemTheory]

theorem gain_hol :
    Hol (fun z => glGain c.b (angular c) z.1 z.2) (room c z) :=
  fun _ ha m => h.yard.glGain_peep (h.peep hz ha m)
    (fun _ ht => h.faces_room hz (m ht))

theorem shade_hol :
    Hol (fun z => shade (angular c) (c.b.gCart (view c z).1) z.2
      (ghost c.b z.1)) (room c z) :=
  fun _ ha m =>
    let k := h.peep hz ha m
    let ⟨_,l⟩ := h.yard.peep_mirror k
    arc_clear_gap (h.yard.peep_track k) l (fun _ ht => h.faces_room hz (m ht))

end Clock

/-! ## Emission center -/

structure Dialed (k : Kiosk) : Prop extends Clock k.c where
  good : k.Good 0

open J.Ray
namespace Dialed

variable {k : Kiosk} (h : Dialed k)
local notation "b" => k.c.b
local notation "e" => k.emission

include h

theorem annFee : ExactPrice k.c.annFee (b).a :=
  RoadRates.exact_price h.yard.a.pos.ne'

theorem annFee_bounds : -(g k.c) ≤ k.c.annFee ∧ k.c.annFee ≤ g k.c := by
  zprice [h.annFee,h.yard.a.val,h.yard.a.inv]

theorem slot_core (i : k.Stop) : Core k.c (k.xSlot i) :=
  (h.good.spread i).mono (by price [cheap k.c])

theorem core_of (i : k.Stop) {x : K} (hx : Price (plait k.c) (x - k.xSlot i)) :
    Core k.c x :=
  hx.sub_trans (h.slot_core i)

end Dialed

/-- Symmetric interval for scene calculations. -/
def Here (c : Chance) (x : K) :=
  |x - noon c| ≤ 0.01 * noon c

theorem noon_pos (c) : 0 < noon c := mon_pos _

theorem noon_exact (c) : ExactPrice (c.ω * 0.275) (noon c) := .mon _

theorem Here.lo (h : Here c x) : 0.99 * noon c ≤ x := by
  linarith only [(abs_le.mp h).1]

theorem Here.hi (h : Here c x) : x ≤ 1.01 * noon c := by
  linarith only [(abs_le.mp h).2]

theorem Here.watch (h : Here c x) : Watch c x := by
  have p : 0 < x := (mul_pos (by norm_num) (noon_pos _)).trans_le h.lo
  have s : Price (early c) (1.01 * noon c) := by zprice [cheap c]
  have t : Low (late c) (0.99 * noon c) := by zprice [cheap c]
  exact ⟨p,s.of_le p.le h.hi,fun ⟨q,r,hh⟩ => t ⟨q,r,hh.of_le
    (mul_nonneg (by norm_num) (noon_pos _).le) h.lo⟩⟩

theorem Core.here (h : Core c x) : Here c x :=
  ((Price.high h (show c.ω * 0.275 < _ by price [cheap c])).abs_lt
    (show Low _ (0.01 * noon c) by zprice [])).le.trans_eq
      (abs_of_pos (mul_pos (by norm_num) (noon_pos _)))

namespace Dialed

-- The ray-test reach is a bit wider than the primary halos, and a bit
-- narrower than slot spacing.

abbrev tentFee (c : Chance) := c.ω * (0.4 - 0.96 * κ)
def Tent (k : Kiosk) (i : k.Stop) (x : K) :=
  Price (tentFee k.c) (x - k.xSlot i)

variable {k : Kiosk} (h : Dialed k)
local notation "b" => k.c.b
local notation "e" => k.emission

include h

theorem tent_core (i : k.Stop) (hx : Tent k i x) : Core k.c x :=
  h.core_of i (Price.mono hx (by price [cheap k.c]))

theorem tent_unique {i j : k.Stop} (hi : Tent k i x) (hj : Tent k j x) : i = j :=
  by_contra fun ne => h.good.spacing ne
    (((Price.sub_symm hi).sub_trans hj).high (by price [cheap k.c]))

theorem tent_halo {i : k.Stop} (hx : k.c.Halo (k.xSlot i) x) : Tent k i x :=
  Price.mono hx (by price [cheap k.c,h.annFee_bounds])

theorem halo_core {i : k.Stop} (hx : k.c.Halo (k.xSlot i) x) : Core k.c x :=
  h.tent_core i (h.tent_halo hx)

/-- Depth of the ray contact. -/
abbrev depth (k : Kiosk) (q : Posn) := k.c.b.x (q 2)

/-- Pocket rendering of the ray point. -/
abbrev mount (k : Kiosk) (z : Point) : Pt :=
  (k.c.b.unpocket z.1, setDown k.c.b z.1 z.2)

omit h in
theorem on : (e).On z ↔ Here k.c (depth k z.1) := Iff.rfl

theorem mount_view (z) : view k.c (mount k z) = cart (e).b z := by
  simp only [Function.comp_apply,view,Ann.pocketChart,h.yard.regular.pocket_unpocket]
  rfl

theorem zone {q} (hq : Watch k.c (depth k q)) : q ∈ Yard.zone b (g k.c) := by
  have this : (b).unpocket q ∈ site b (g k.c) := h.site hq
  simpa [site,h.yard.regular.pocket_unpocket] using this

variable [ArcTheory]

theorem roll_mount (hz : Watch k.c (depth k z.1)) :
    roll b z.1 (mount k z).2 = z.2 :=
  h.yard.roll_set (h.zone hz) _

theorem mount_ne (hz : Watch k.c (depth k z.1)) (hn : z.2 ≠ 0) :
    (mount k z).2 ≠ 0 := by
  intro he
  apply hn
  rw [← h.roll_mount hz,he,map_zero]

omit [ArcTheory] in
theorem depth_diff (i : k.Stop) (q) :
    q 2 - k.locus i = (b).a⁻¹ * (depth k q - k.xSlot i) := by
  have hn := h.yard.a.pos.ne'
  simp only [Kiosk.locus,Ann.atDepth,depth,Ann.x]
  field_simp
  ring

variable [Silo.Warden.LowTheory]

/-- Hard support test. -/
theorem support (hn : z.2 ≠ 0) {i}
    (hx : k.c.Halo (k.xSlot i) (depth k z.1))
    (hl : looks k.c (mount k z) = angular k.c) :
    0 < z.2 0 ∧ (e).Close z i := by
  have hw := (h.halo_core hx).here.watch
  obtain ⟨s,hs⟩ := exists_exact (h.mount_ne hw hn)
  have m : Price (angular k.c)
      (mismatch ((b).gCart ((b).chart z.1)) (mount k z).2 (pale b z.1)) := by
    have l : Price (looks k.c (mount k z))
        (mismatch ((b).gCart (view k.c (mount k z)).1) (mount k z).2
          (pale b ((b).pocket ((b).unpocket z.1)))) :=
      gauge_price _ _ _ _
    rw [hl,h.mount_view,h.yard.regular.pocket_unpocket] at l
    exact l
  have s := h.yard.ray_support (h.zone hw) hs m (by price [cheap k.c])
  dsimp only at s
  rw [h.roll_mount hw] at s
  refine ⟨s.1,price_prod_iff.mpr ⟨?_,s.2.mono ?_⟩⟩
  · change Price (k.c.ω * _) (z.1 2 - k.locus i)
    rw [h.depth_diff]
    exact (h.yard.a.inv.mul hx).mono (by price [cheap k.c,h.annFee_bounds])
  · change k.c.ω * _ ≤ _
    price [cheap k.c]

end Dialed

theorem Clock.looks_zoom [ArcTheory] [Silo.Warden.LowTheory] (h : Clock c)
    (hz : Watch c (z.1 2)) {a : K} (ha : 0 < a) :
    looks c (Plate.zoom a z) = looks c z := by
  let m := c.b.gCart (view c z).1
  have hm : Healthy m := h.yard.healthy (h.yard.site_turf (h.site hz))
  change Shell.gauge _ m (a • z.2) _ = Shell.gauge _ m z.2 (ghost c.b z.1)
  apply EReal.coe_injective
  rw [gauge_eq,gauge_eq,mismatch,bearing_smul hm ha]
  rfl

/-! ## Testing probe windows -/

/-- Clock with valid emission placement and window geometry. -/
structure Lens (f : Gateway) : Prop extends Dialed f.toKiosk where
  valid : f.emission.Valid
  flown : f.c.b.Flown (g f.c)
  tested : Glider.LensTest.Tested f

namespace Lens
open scoped ZoomCalc.ZMove
open Dialed

abbrev Key := Emission.Test
abbrev fee (c : Chance) := c.ω * (0.4 - 0.95 * Emission.kappa)
abbrev faint (c : Chance) := c.ω * 0.2001

variable {f : Gateway} (l : Lens f)

local notation "k" => f.toKiosk
local notation "e" => f.emission
local notation "b" => f.c.b
local notation "g₀" => g f.c

/-- State in an emission station's pocket. -/
abbrev eye (f : Gateway) (i : f.Stop) (x : Key) :=
  mount f.toKiosk (f.emission.probe i x)

variable {i : f.Stop} {x y : Key}

include l

theorem eye_tent (i) (hx : x ∈ (e).region) : Tent k i ((eye f i x).1 2) := by
  have p : Price (f.c.ω * (-0.1 - 0.95 * Emission.kappa))
      (f.across i ((eye f i x).1 2)) :=
    (l.tested.depth i hx _).mpr (price_prod_iff.mp hx).1
  have eq (w) : f.across i w * ((b).a * f.c.penScale) = w - f.xSlot i :=
    div_mul_cancel₀ _ (mul_ne_zero l.yard.a.pos.ne' (mon_pos _).ne')
  show Price _ _
  rw [←eq]
  exact (p.mul (l.yard.a.val.mul (.mon _))).mono (by price [cheap f.c])

theorem eye_core (i) (hx : x ∈ (e).region) : Core f.c ((eye f i x).1 2) :=
  l.tent_core i (l.eye_tent i hx)

theorem eye_on (i) (hx : x ∈ (e).region) : (e).On ((e).probe i x) :=
  (l.eye_core i hx).here

theorem eye_watch (i) (hx : x ∈ (e).region) : Watch f.c ((eye f i x).1 2) :=
  (l.eye_core i hx).here.watch

omit l in
theorem key_move (hx : x ∈ (e).region) (d : y ∈ (e).window x) : y ∈ (e).region := by
  have p : High (f.c.ω * 0.1002) ((y.1 2,y.2) - (x.1 2,x.2)) :=
    high_prod_iff.mpr ⟨d.1 2,d.2⟩
  have h : Price (f.c.ω * (-0.1 - 0.95 * Emission.kappa)) (y.1 2, y.2) := by
    simpa using (p.price.mono (by price [cheap f.c])).add
      (show Price (f.c.ω * (-0.1 - 0.95 * Emission.kappa)) _ from hx)
  exact h

/-- Sample scaled to a Price-zero angular offset. -/
def spool (f : Gateway) (i : f.Stop) (x : Key) : Pt :=
  ((f.emission.probe i x).1,(f.emission.scale / mon (fee f.c)) • Fin.cons 0 x.2)

omit l in
theorem eye_sample (i x) :
    (eye f i x).2 = sample b (fee f.c) (spool f i x) := by
  simp only [sample,spool,smul_smul,mul_div_cancel₀ _ (mon_pos _).ne']
  rfl

theorem swatch (i) (hx : x ∈ (e).region) : Yard.Swatch b g₀ (fee f.c) (spool f i x) := by
  refine ⟨l.zone (l.eye_watch i hx),by price [cheap f.c],?_⟩
  have p : Price (f.c.ω * (-0.1 - 0.95 * Emission.kappa)) (Fin.cons 0 x.2 : Mom) := by
    rw [price_pi_iff]; intro j
    cases j using Fin.cases
    · exact Price.zero
    · exact ((price_prod_iff.mp hx).2).apply _
  change Price 0 ((mon (f.c.ω * 0.5) / _) • _)
  zprice [p]

theorem spool_disc (i) (hx : x ∈ (e).region) (d : y ∈ (e).window x) :
    spool f i y ∈ disc (faint f.c) (spool f i x) := by
  refine high_prod_iff.mpr ⟨?_,?_⟩
  · have w : High (f.c.ω * 0.2003)
        ((b).unpocket ((e).probe i y).1 - (b).unpocket ((e).probe i x).1) :=
      (l.tested.step i hx d).1
    have s := l.yard.out_high w
    rw [l.yard.regular.pocket_unpocket,l.yard.regular.pocket_unpocket] at s
    exact s.mono (by price [cheap f.c])
  · have w : High (f.c.ω * 0.1002) (Fin.cons 0 y.2 - Fin.cons 0 x.2 : Mom) := by
      rw [high_pi_iff]; intro j
      cases j using Fin.cases
      · simp
      · exact (show High (f.c.ω * 0.1002) _ from d.2).apply _
    change High _ ((mon (f.c.ω * 0.5) / _) • _ - (mon (f.c.ω * 0.5) / _) • _)
    rw [←smul_sub]
    zprice [w,cheap f.c]

section
variable [ArcTheory]

theorem eye_low (i) (hx : x ∈ (e).region) : Low g₀ (eye f i x).2 := by
  rw [eye_sample]
  exact l.yard.sample_low (l.swatch i hx)

variable [TransferTheory] [FilterTheory]

theorem eye_price (i) (hx : x ∈ (e).region) : Price (-17*g₀) (eye f i x).2 := by
  rw [eye_sample]
  exact l.yard.sample_price (l.swatch i hx)

variable [Silo.Warden.LowTheory]

omit l [TransferTheory] [FilterTheory] [Silo.Warden.LowTheory] [ArcTheory] in
theorem looks_eye (i x) (hp : (b).pocket (eye f i x).1 = (spool f i x).1) :
    looks f.c (eye f i x) =
    Shell.gauge (angular f.c) ((b).gCart ((b).chart (spool f i x).1))
     (sample b (fee f.c) (spool f i x)) (pale b (spool f i x).1) := by
  rw [←eye_sample,←hp]; rfl

theorem window_pair (hx : x ∈ (e).region) (d : y ∈ (e).window x)
    {a : K} (ha : 0 < a) (pa : Price (-g₀) a) :
    Pair f.c (Plate.zoom a (eye f i x)) (Plate.zoom a (eye f i y)) := by
  have sy := l.tested.step i hx d
  have p := l.spool_disc i hx d
  have d₀ : 40*g₀ ≤ faint f.c := by price [cheap f.c]
  refine ⟨sy.1.mono ?_,sy.2.mono (by price [cheap f.c]),?_,?_⟩
  · change range _ ((eye f i x).1 2) ≤ _
    rw [range,ite_eq_left (l.eye_core i hx)]
    price [cheap f.c]
  · change High _ (a • (eye f i y).2 - a • (eye f i x).2)
    rw [eye_sample,eye_sample,←smul_sub]
    exact (pa.smul_high (l.yard.sample_high (l.swatch i hx)
      (by price [cheap f.c]) p)).mono (by price [cheap f.c])

  · rw [l.looks_zoom (l.eye_watch i (key_move hx d)) ha, l.looks_zoom (l.eye_watch i hx) ha,
      looks_eye i y (l.yard.regular.pocket_unpocket _),
      looks_eye i x (l.yard.regular.pocket_unpocket _)]
    apply gauge_eq_of_high
    refine (l.yard.sway_high (l.swatch i hx) d₀ p).mono ((gauge_le ..).trans ?_)
    price [cheap f.c]

end

/-! ### Regularity of the test itself -/

abbrev pre (f : Gateway) (i : f.Stop) (x : Key) :=
  f.c.b.moving (f.locus i) (J.dil f.emission.scale x.1)

theorem near_locus (i) : (b).Near (f.locus i) :=
  let ⟨_,h⟩ := l.valid.gap i
  l.yard.quiet_near h.quiet

theorem pre_dom (i) (hx : x ∈ (e).region) : (f.locus i, pre f i x) ∈ (b).gdom := by
  refine ⟨l.near_locus i,?_⟩
  have p : Price (f.c.ω * (-0.1 - 0.95 * Emission.kappa)) (x.1 2) :=
    (price_prod_iff.mp hx).1
  have h : High g₀ (pre f i x 2) := by
    simp [pre,Spine.moving,Spine.dirY,Spine.dirU,Spine.drift,J.dil,J.dilWeight]
    change High _ (mon (f.c.ω * 0.5) * x.1 2)
    zprice [cheap f.c,p]
  have hn : Low g₀ (b).near := by zprice [l.yard.near.inv,l.yard.near.pos]
  simpa only [abs_of_pos l.yard.near.pos] using h.abs_lt hn

omit l [Request] [Design] [Forecast] in
theorem moving_sub (sp : Spine K) (p) (u v) :
    sp.moving p u - sp.moving p v = sp.moving p (u-v) := by
  simp only [Spine.moving,Pi.sub_apply,sub_smul,Pi.single_sub]
  abel

theorem moving_high (i) {u} (hu : High (g₀ + g₀) u) :
    High g₀ ((b).moving (f.locus i) u) := by
  have s := l.flown.flights (l.near_locus i)
  have ct : Price (-g₀) ((b).ct (f.locus i)) := s.ct_price
  have cz : Price (-g₀) ((b).cz (f.locus i)) := s.cz_price
  have cu : Price (-g₀) ((b).cu (f.locus i)) := s.cu_price
  have τ : Price (-g₀) ((b).τ (f.locus i)) := s.τ_price
  have dz : Price (-g₀) ((b).dz (f.locus i)) := s.dz_price
  have g0 := l.yard.width
  have s (j : Fin 4) {v : Posn} (p : Price (-g₀) v) : High g₀ (u j • v) := by
    simpa using (hu.apply j).smul_price p
  refine (((s _ ?_).add (s _ ?_)).add ?_).add (s _ ?_)
  · unfold Spine.dirY; zprice [ct,cz]
  · unfold Spine.dirU; zprice [cu]
  · rw [high_pi_iff]
    intro j
    rw [Pi.single_apply]; split
    · exact (hu.apply _).mono (le_add_of_nonneg_right g0)
    · exact .zero
  · unfold Spine.drift; zprice [τ,dz,g0]

omit l in
theorem key_axis (d : y ∈ (e).window x) (j) :
    High (f.c.ω * 0.0001) (y.1 j - x.1 j) :=
  (High.mono (d.1 j) (by
    change _ ≤ ![f.c.ω*_,f.c.ω*_,f.c.ω*_,f.c.ω*_] j
    fin_cases j <;> simp <;> price [cheap f.c]))

theorem pre_disc (i) (d : y ∈ (e).window x) : pre f i y ∈ disc g₀ (pre f i x) := by
  unfold pre
  rw [disc,Set.mem_ofPred_eq,moving_sub]
  refine l.moving_high _ (high_pi_iff.mpr fun j => ?_)
  simp only [Pi.sub_apply,J.dil,←mul_sub]
  have w : Price 0 (J.dilWeight (e).scale) := by
    unfold J.dilWeight
    rw [show (e).scale=mon (f.c.ω * 0.5) from rfl]
    zprice [cheap f.c]
  exact ((w.apply j).mul_high (key_axis d j)).mono (by price [cheap f.c])

omit l in
theorem pre_arc (i : f.Stop) {x : K → Key} (hx : Arc x) : Arc (fun t => pre f i (x t)) := by
  unfold pre Spine.moving J.dil
  zmove [hx]

  rw [arc_pi_iff]; intro j; simp only [Pi.single_apply]; split <;> zmove [hx]

theorem probe_arc (i) (hx : x ∈ (e).region) {z : K → Key} (hz : Arc z)
    (m : Set.MapsTo z delta ((e).window x)) : Arc (fun t => ((e).probe i (z t)).1) :=
  l.yard.gauss_reg.hol _ (l.pre_dom i hx) ((Arc.const _).pair (pre_arc i hz))
    (fun _ ht => high_prod_iff.mpr ⟨mem_disc_self,l.pre_disc _ (m ht)⟩)

theorem spool_arc (i) (hx : x ∈ (e).region) {z : K → Key} (hz : Arc z)
    (m : Set.MapsTo z delta ((e).window x)) : Arc (fun t => spool f i (z t)) := by
  refine (l.probe_arc i hx hz m).pair ((Arc.const _).smul ?_)
  rw [arc_pi_iff]; intro j
  cases j using Fin.cases
  · exact .const _
  · exact hz.snd.apply _

theorem eye_hol [ArcTheory] [FilterTheory] [TransferTheory] (i)
    (hx : x ∈ (e).region) : Hol (eye f i) ((e).window x) := by
  intro z hz m
  apply arc_prod_iff.mpr
  refine ⟨Yard.arc_inn (l.probe_arc i hx hz m),?_⟩
  have s := l.yard.sample_hol (fee f.c) (l.swatch i hx).coord
  exact (s (l.spool_arc i hx hz m)
    (fun _ ht => disc_anti (by price [cheap f.c]) (l.spool_disc _ hx (m ht)))).congr
      (fun _ _ => (eye_sample ..).symm)

local notation "S" => (Set.prod (Set.univ : Set f.Stop) f.emission.region)
local notation "p₀" => (fun z : f.Stop × Key => f.locus (Prod.fst z))

theorem locus_lifts : LiftsOn p₀ S :=
  LiftsOn.comp l.valid.lifts LiftsOn.id.fst (fun _ _ => trivial)

theorem pre_lifts : LiftsOn (fun z => pre f z.1 z.2) S := by
  have wide i := l.yard.near_wide (l.near_locus i)
  have w : Set.MapsTo p₀ S (b).pitches := fun _ _ => wide _
  have ne (z : f.Stop × Key) (_ : z ∈ S) : (b).ℓ (p₀ z) ≠ 0 :=
    (lt_trans (by norm_num) (l.yard.ℓ_pos (wide _)).1).ne'
  have hp := l.locus_lifts
  have hℓ := l.yard.ℓ_reg.lifts.comp hp w
  have hτ := l.yard.τ_reg.lifts.comp hp w
  have hz := l.yard.dz_reg.lifts.comp hp w
  have cy := (LiftsOn.const (-(b).orient)).div hℓ ne
  have ct := cy.mul (.const (b).ut)
  have cz := cy.mul ((LiftsOn.const (b).uz).add
    (((LiftsOn.const (-(b).orient)).mul hp).mul (.const (b).vz)))
  have cu := (LiftsOn.const (b).vz).div hℓ ne
  have y : LiftsOn (fun z => (b).dirY (p₀ z)) S := by
    refine LiftsOn.pi fun j => ?_
    fin_cases j
    exact ct
    exact cz
    exact .const _
    exact .const _

  have u : LiftsOn (fun z => (b).dirU (p₀ z)) S := by
    refine LiftsOn.pi fun j => ?_
    fin_cases j
    exact .const _
    exact cu
    exact .const _
    exact .const _
  have d : LiftsOn (fun z => (b).drift (p₀ z)) S := by
    refine LiftsOn.pi fun j => ?_
    fin_cases j
    exact hτ
    exact hz
    exact .const _
    exact .const _
  have a (j) : LiftsOn (fun z => J.dil (e).scale z.2.1 j) S :=
    (LiftsOn.const _).mul (LiftsOn.id.snd.fst.apply _)
  refine ((((a 0).smul y).add ((a 1).smul u)).add ?_).add ((a 3).smul d)
  refine LiftsOn.pi fun j => ?_
  simp only [Pi.single_apply]; split
  exact a 2
  exact .const _

theorem probe_lifts : LiftsOn (fun z => ((e).probe z.1 z.2).1) S :=
  l.yard.gauss_reg.lifts.comp (l.locus_lifts.pair l.pre_lifts)
    (fun _ h => l.pre_dom _ h.2)

theorem spool_lifts : LiftsOn (fun z => spool f z.1 z.2) S := by
  refine l.probe_lifts.pair ((LiftsOn.const _).smul (LiftsOn.pi fun j => ?_))
  cases j using Fin.cases
  · exact .const _
  · exact LiftsOn.id.snd.snd.apply _

variable [ArcTheory] [FilterTheory] [TransferTheory]

theorem eye_lifts : LiftsOn (fun z => eye f z.1 z.2) S := by
  have row := (l.yard.inn_rate Set.univ).lifts.comp l.probe_lifts (fun _ _ => trivial)
  have mom := (l.yard.sample_lifts (fee f.c)).comp l.spool_lifts
    (fun _ h => ⟨(l.swatch _ h.2).coord,trivial⟩)
  exact (row.pair mom).congr (fun _ _ => Prod.ext rfl (eye_sample ..).symm)

omit [ArcTheory] [FilterTheory] [TransferTheory]

omit l in
theorem price_charge (gg : Glider.Geometry f) (j) : Price 0 (f.charge j) := by
  have s : Glider.LocalWord k j.1 (Finsupp.single j 1) :=
    fun _ h => (Finsupp.single_apply_ne_zero.mp h).1 ▸ rfl
  have b₁ : 1 ≤ f.c.m.v 242.1 := by ezprice []
  have h := gg.clear s (by simpa using b₁) (by simp)
  simpa [J.Word.dot] using h.1.1.price

/-- Penroscope phase on the test window. -/
theorem phase_letter (gg : Glider.Geometry f) (j : f.Glider) (hj : j.1 = i)
    (hx : x ∈ (e).region) {z : K → Key} (hz : Arc z)
    (m : Set.MapsTo z delta ((e).window x)) :
    let φ := fun t => (f.g j).phase f.c 0 (eye f i (z t)).1
    Arc φ ∧ ∀ t ∈ delta, Price 0 (φ t - φ 0) := by
  subst i
  obtain ⟨B,T,p,q,h⟩ := l.tested.phase j
  intro φ
  have eq (t) (ht : t ∈ delta) :
      φ t = B * (z t).1 0 + f.charge j * (z t).1 1 + T * (z t).1 3 :=
    h _ (key_move hx (m ht))
  refine ⟨?_,fun t ht => ?_⟩
  · exact (((Arc.const _).mul (hz.fst.apply _)).add
      ((Arc.const _).mul (hz.fst.apply _)) |>.add ((Arc.const _).mul (hz.fst.apply _))).congr
        (fun t ht => (eq t ht).symm)

  · have d {A : K} (a : Price 0 A) (u) :
        Price 0 (A * (z t).1 u - A * (z 0).1 u) := by
      rw [←mul_sub]
      simpa using a.mul (((key_axis (m ht) u).sub_trans
        (key_axis (m High.zero) u).sub_symm).price.mono (show 0 ≤ _ by price [cheap f.c]))
    rw [eq _ ht,eq _ High.zero,add_sub_add_comm,add_sub_add_comm (B * _)]
    exact ((d p _).add (d (price_charge gg _) _)).add (d q _)

theorem phase [ElemTheory] (gg : Glider.Geometry f)
    {ℓ : f.road.r.Label} (hd : ℓ.D = 0) (he : ℓ.E = 0)
    (hg : Glider.LocalWord k i ℓ.G) (hx : x ∈ (e).region) :
    Hol (fun y => KC.phase (f.road.phase ℓ 0 (eye f i y).1)) ((e).window x) := by
  intro z hz m
  simp only [Road.phase,Score.read,hd,he,J.Word.zero_dot,zero_add]
  unfold J.Word.dot Finsupp.sum
  simp only [zsmul_eq_mul]
  have s (j) (hj : j ∈ ℓ.G.support) :=
    l.phase_letter gg j (hg _ (Finsupp.mem_support_iff.mp hj)) hx hz m
  apply Arc.phase
  · exact Arc.sum (fun j hj => (Arc.const _).mul (s j hj).1)
  · intro t ht
    rw [← Finset.sum_sub_distrib]
    refine Price.sum fun j hj => ?_
    rw [←mul_sub]
    simpa only [add_zero] using! (Price.intCast (A := K) (ℓ.G j)).mul ((s j hj).2 t ht)

end Lens

namespace Dialed

/-- A band representative of a ray point in the scene. -/
structure Read (k : Kiosk) (z : Point) (a : K) (v : Pt) : Prop where
  on : k.emission.On z
  place : Place k.c v
  pos : 0 < a
  spec : Plate.zoom a (mount k z) = v

variable {k : Kiosk} {a : K} (h : Dialed k)
local notation "e" => k.emission
local notation "b" => k.c.b

namespace Read
variable (p : Read k z a v)
include p

theorem coord : (b).unpocket z.1 = v.1 := congrArg Prod.fst p.spec

theorem depth_eq : depth k z.1 = v.1 2 := congrFun p.coord 2

theorem here : Here k.c (v.1 2) := p.depth_eq ▸ Dialed.on.mp p.on

include h

theorem chart : cart (e).b (Plate.zoom a z) = view k.c v := by
  rw [←p.spec,←h.mount_view]
  apply congrArg
  exact Prod.ext rfl (map_smul (setDown b z.1) a z.2)

omit h in
theorem on_slide (t s) :
    (e).On (Plate.zoom a (slide t s z.1,z.2)) := by
  change Here k.c ((b).x (z.1 2 + 0))
  rw [add_zero]; exact p.on

omit h in
theorem ne : z.2 ≠ 0 := by
  intro hh
  have m : (mount k z).2 = 0 := by change setDown _ _ z.2 = 0; rw [hh,map_zero]
  apply p.place.band.ne_zero
  rw [←p.spec]
  exact (show a • (mount k z).2 = 0 by rw [m,smul_zero])

variable [ArcTheory]

theorem chart_slide (s : Sky) :
    cart (e).b (Plate.zoom a (slide (s 0) (s 1) z.1,z.2)) =
      J.Eye.yaw s (view k.c v) := by
  rw [←p.chart h]
  exact h.yard.cart_hop (h.zone (Dialed.on.mp p.on).watch) (h.yard.slide_hop s) (a • z.2)

variable [Silo.Warden.LowTheory]

theorem support {i} (halo : k.c.Halo (k.xSlot i) (v.1 2))
    (hl : looks k.c v = angular k.c) :
    0 < z.2 0 ∧ (e).Close z i := by
  apply h.support p.ne (p.depth_eq.symm ▸ halo)
  rw [←p.spec, h.looks_zoom ((Dialed.on.mp p.on).watch) p.pos] at hl
  exact hl

theorem pil_eq :
    pilot (b).gCart (view k.c v) = a * pil (e).b z := by
  have hw := (Dialed.on.mp p.on).watch
  have u := h.site (u := (mount k z).1) hw
  have hh := h.yard.healthy (h.yard.site_turf u)
  rw [pil,←h.mount_view,←p.spec]
  exact hh.root_smul p.pos.le _

end Read

include h in
theorem read [ArcTheory] (hz : (e).On z) (hn : z.2 ≠ 0) :
    ∃ a v, Read k z a v := by
  have hw := (on.mp hz).watch
  obtain ⟨s,hs⟩ := exists_exact (h.mount_ne hw hn)
  refine ⟨mon (-s),_,hz,⟨hw,?_⟩,mon_pos _,rfl⟩
  change ExactPrice 0 (mon (-s) • (mount k z).2)
  zprice [hs]

end Dialed

namespace Lens

open Dialed

variable {f : Gateway} (l : Lens f)
local notation "k" => f.toKiosk
local notation "e" => f.emission

/-- A test window normalized to the band by a single scaling. -/
structure Frame (f : Gateway) (i : f.Stop) (x : Key) (a : K) : Prop where
  region : x ∈ f.emission.region
  band : Place f.c (Plate.zoom a (eye f i x))
  pos : 0 < a

variable {i : f.Stop} {x y : Key} [ArcTheory]

include l

theorem frame (i) (hx : x ∈ (e).region) : ∃ a, Frame f i x a := by
  obtain ⟨s,hs⟩ := exists_exact (l.eye_low i hx).ne_zero
  refine ⟨mon (-s),hx,⟨l.eye_watch i hx,?_⟩,mon_pos _⟩
  change ExactPrice 0 (mon (-s) • (eye f i x).2)
  zprice [hs]

namespace Frame
variable {a : K} (p : Frame f i x a)
include p

theorem price : Price (-(g f.c)) a := by
  have hs : ExactPrice 0 (a • (eye f i x).2) := p.band.band
  zprice [hs,l.eye_low i p.region]

omit [ArcTheory] in
theorem read : Read k ((e).probe i x) a (Plate.zoom a (eye f i x)) :=
  ⟨l.eye_on i p.region,p.band,p.pos,rfl⟩

variable [TransferTheory] [FilterTheory]

theorem low : Low (17*g f.c) a := by
  have hs : ExactPrice 0 (a • (eye f i x).2) := p.band.band
  zprice [hs,l.eye_price i p.region]

theorem hol : Hol (fun y => Plate.zoom a (eye f i y)) ((e).window x) :=
  fun _ hz m =>
    let h := l.eye_hol i p.region hz m
    h.fst.pair ((Arc.const _).smul h.snd)

variable [Silo.Warden.LowTheory]

theorem maps : Set.MapsTo (fun y => Plate.zoom a (eye f i y))
    ((e).window x) (room f.c (Plate.zoom a (eye f i x))) :=
  fun _ d => l.window_pair p.region d p.pos (p.price l)

theorem step (d : y ∈ (e).window x) : Frame f i y a :=
  ⟨key_move p.region d,p.band.move (p.maps l d),p.pos⟩

end Frame

/-- Charted probes on the slit. -/
theorem chart_lifts [FilterTheory] [TransferTheory] :
    LiftsOn (fun z : f.Stop × Key => cart (e).b ((e).probe z.1 z.2))
      (Set.univ ×ˢ (e).region) :=
  let h := l.eye_lifts
  ((l.yard.sight.lifts.comp h.fst
    (fun _ hz => l.site (l.eye_watch _ hz.2))).pair h.snd).congr (fun _ _ => l.mount_view _)

theorem chart_slit (i) (hx : x ∈ (e).region) :
    cart (e).b ((e).probe i x) ∈ Plate.slit := by
  rw [← l.mount_view]; exact (l.eye_low i hx).ne_zero

end Lens

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Sun
