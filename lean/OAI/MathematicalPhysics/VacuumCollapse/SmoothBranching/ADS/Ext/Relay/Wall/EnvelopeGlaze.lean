module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Envelope
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Gears
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.PegRide
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.LauncherTrimmer
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Armor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Voices
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# The charged motion estimates on wall sleeves

For `Wax.WallStamp`, the wall actor must pay a number of pose
charges; see `Range.Seal`, ADS `rattach`. This module deals with
the sleeve side of those payments, using `Teapot`.

We must work at an array of prices tied to which seal we are dealing
with and the current generation. In particular we'll need to be able
to use extra width hypotheses for the nomination, through paths from
the hoist. For charged poses these paths stay in zones entitled to the
extra width, as we'll verify.

The resulting analyticity supports the riding estimates for the
launchers as well as the motion estimates for the sleeves themselves.
For the latter the formulas are straightforward once we know about
the actual pose and particular lip being seen, as provided by the
geometry of the wall's contact strategy.

Also handle sleeve contact and score requirements through the
polar trench. Lastly assemble for `Wax.WallStamp`, `Teapot`,
`TrenchLease` and `TrenchDeed`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KArith

section
namespace Glaze
open scoped KSolve
open Ultra ZoomCalc Silo Stage Set Filter
open Zinc Room Room.Zones Room.CapStage
open Wax (Seal)
open Cup
open scoped Light

section

variable [Request] [Design] [Forecast] [Block] [Grain] [Zoom]

/-- Working through a coupon, keeping the special wide width
for the first two years. -/
structure Week (k : Coupon) : Prop where
  firing d : Firing k.dw (k.day d)
  hall d : (k.day d).hall = k.y.hall
  solo : k.pair = false → ∀ d, k.day d = k.y
  early : k.y.slip.age = 0 → ∀ d, (k.day d).slip.fee.wide ≤ s 275

section
variable [Aperture] [Vista] [Bell] [AlmanacTables] [Desk] [Calendar]

omit [Grain] [Aperture] [Vista] [Bell] [AlmanacTables] in
theorem day (g : Ensemble) (d) : g.coupon.day d = (g.day d).b := by cases d <;> rfl

theorem week [Rider] [Factory] [AddressBook] [PiecerAll] {P : Province}
    (hp : P.OK) (t : Tea P) {g : Ensemble} (hg : g.OK P) : Week g.coupon where
  firing d := day g d ▸ t.firing (hg.day d)
  hall d := day g d ▸ (hg.day d).hall.trans hg.y.hall.symm
  solo h d := by
    change g.pair = false at h
    cases d
    · rfl
    · exact congrArg Stagebill.b (hg.solo (by simp [h])).symm
  early h d := by
    rw [day]
    change g.y.b.slip.age = 0 at h
    rw [hg.y.edition.slip] at h
    have run d : Calendar.Run (g.day d).i :=
      Calendar.today.mono (by rcases (hg.day d).index with q|q <;> omega)
    have e : Calendar.yr g.y.i = 0 := by
      have r : Calendar.Run g.y.i := run false
      rw [Calendar.yr_age r, h]; rfl
    have cases : Calendar.yr (g.day d).i = 0 ∨ Calendar.yr (g.day d).i = 1 := by
      cases d
      · exact Or.inl e
      change Calendar.yr g.z.i = _ ∨ Calendar.yr g.z.i = _
      cases h : g.pair
      · left; rwa [← hg.solo (by simp [h])]
      · right
        have k := hg.pair h
        have r : Calendar.Run g.y.i := run false
        rw [show g.z.i = g.y.i+1 by rw [k.1, k.2.1, zero_add], Calendar.yr_next r.next, e]; rfl
    rw [(hg.day d).edition.slip]
    change Calendar.wide _ ≤ _
    rw [Calendar.fee_wide_mild hp.main (run d).next (by omega)]
    rcases cases with q|q <;> rw [q] <;> norm_num
    eprice []

end

namespace Week
variable {k : Coupon} (h : Week k)
include h

theorem scale : k.dw ∈ Icc 0 1 := by
  rcases (h.firing false).d_cases with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> constructor <;> norm_num

theorem wages (i : Seal) : k.dw * s 270 ≤ i.T k := by
  have n := h.scale.1
  have a : k.dw * s 270 ≤ s 270 :=
    mul_le_of_le_one_left (by eprice []) h.scale.2
  have w : k.dw * s 270 ≤ Wage.wide k.dw := by eprice [n]
  cases i with
  | cap | opening | porch | floor =>
    simp only [Wax.Seal.T]
    exact a.trans (by eprice [])
  | wide | roost => exact w
  | upper => exact le_max_of_le_left w
  | lower =>
    exact le_trans (show k.dw * s 270 ≤ Wage.floorT k.dw by eprice [n]) Wage.Card.lower_floor

theorem budget (i : Seal) : 0 ≤ i.T k :=
  (mul_nonneg h.scale.1 (by eprice [])).trans (h.wages i)

theorem flare (i : Seal) (d) : Low (i.T k) ((k.day d).hall.d ^ s 251) :=
  (h.firing d).flare.low.mono
    ((mul_le_mul_of_nonneg_left (by eprice []) h.scale.1).trans (h.wages i))

theorem currency {i : Seal} {μ} (a : i.earned k μ) (shut : ¬i.exposed) (d) :
    Low (i.T k) (k.day d).slip.width.wide := by
  apply (h.firing d).wide.low.mono
  cases i with
  | cap => exact h.early a.age d
  | opening | porch =>
    exact (h.early a.age d).trans (by simp only [Wax.Seal.T]; eprice [])
  | floor =>
    exact (h.early a.2 d).trans (by simp only [Wax.Seal.T]; eprice [])
  | _ => exact (shut rfl).elim

theorem near {i : Seal} (a : i ≠ .roost) (μ d x y) :
    (i.grid k μ).near x y ↔ pace (k.day d).hall (i.T k) x y := by
  rw [Wax.Seal.grid, ite_eq_right (by simpa using a), h.hall]
  rfl

end Week

/-! ## Paying through prefixes

We extract from path geometry some facts about pose paths:
they stay in the belt and entitled to nominal fees, including the
lower-cap or high-latitude fees obtained if the starting point
is near the cap. We'll use them to pay for all seals.
-/

structure Trip (H : Hall K) (x y : Pt K) : Prop where
  region : belt 0.385 y
  radial : 0.075 ≤ H.R y
  cap : hood p 0.625 x → 2 ≤ |y 3|
  hood : (hood p 0.60 x ∨ hood p 0.615 x) → CapStage.hood p 0.625 y

variable [PiecerAll] [Iron] [Peaks]

theorem Week.fare {k : Coupon} (h : Week k) {i : Seal} {μ x y}
    (a : i.earned k μ) (c : i.charge k x) (r : Trip k.y.hall x.2 y) (d v) :
    Hol (Function.uncurry (k.day d).nom) (disc (i.T k) (v, y)) := by
  cases i with
  | cap | porch =>
    rw [h.solo a.solo d]
    exact (a.hood y (r.cap c.2) v).mono (disc_anti (h.budget _))
  | opening =>
    rw [h.solo a.solo d]
    exact (a.dawn y (by karith [r.radial]) v).mono
      (disc_anti (show T.sVal ≤ Wage.dome by eprice []))
  | floor => exact a.1.polar a.2 d y r.region (r.hood (.inr c.2.2)) v
  | wide => exact a.extra d y r.radial v
  | roost => exact a.1.extra d y r.radial v
  | upper =>
    exact (a.extra d y r.radial v).mono
      (disc_anti (show Wage.wide _ ≤ Wage.upper _ _ from le_max_left ..))
  | lower => exact a.warm d y r.region (r.hood (.inl c.2.2.2)) v

end

/-! ## Converting hood and crown tests -/

section
open scoped ZoomCalc.KGrow

variable [Grain] [Zoom]

variable {x y : Pt K}

theorem inclination (x : Pt K) {a : K} (ha : 0 ≤ a) :
    u x ≤ a ↔ CapStage.lat p x ≤ a^2 := by
  rw [u, CapStage.lat, div_le_iff₀ p_pos, div_le_iff₀ (pow_pos p_pos 2),
    K.sqrt_le_left (mul_nonneg ha p_pos.le), mul_pow]
  rfl

theorem trip {H : Hall K} (radius : |radius y - 3| ≤ 0.27)
    (radial : 0.075 ≤ H.R y)
    (cap : u y ≤ 0.8 → 2 ≤ |y 3|)
    (path : u x ≤ 0.8 → u y ≤ u x + 0.001) :
    Trip H x y where
  region := fun _ h => radius.trans (by kgrow [h])
  radial := radial
  cap h := by
    have g : u x ≤ 0.63 := (inclination _ (by karith)).mpr <| by
      kgrow [h (0.63^2) (by norm_num)]
    exact cap ((path (by karith [g])).trans (by karith [g]))
  hood h := by
    intro s hs
    have g : u x ≤ 0.62 := (inclination _ (by karith)).mpr <| by
      rcases h with h|h <;> kgrow [h (0.62^2) (by norm_num)]
    apply le_trans ((inclination y (by karith : (0:K) ≤ 0.621)).mp
      ((path (by karith [g])).trans (by karith [g])))
    kgrow [hs]

theorem excluded [Request] [Design] [Block] {H : Hall K} (d : Light H)
    (r : |radius x - 3| ≤ 0.27) {e} (north : 1 ≤ unflip e (x 3)) :
    x ∉ Panel.crown H := by
  intro h
  have v : 1 ≤ |x 3| := north.trans (by cases e; exact le_abs_self _; exact neg_le_abs _)
  have m := h.1 2 (by norm_num)
  rw [map_ofNat] at m
  change |(radius x)⁻¹ * x 3| / _ ≤ _ at m
  ksolve (dial := d.small) [m, r, v]

theorem bite_band {z} (h : bite z) : z ∈ band p :=
  ⟨⟨by karith [h.1.1, p_pos], by karith [h.1.2, p_pos]⟩, by karith [h.2]⟩

theorem sight_bite {z} (h : sight z) : bite z :=
  ⟨⟨h.1.1, by karith [h.1.2, p_pos]⟩, h.2⟩

omit [Grain] in
theorem radius_good {x : Pt K} (m : radius x ∈ Icc 2.99 3.01) :
    |radius x - 3| ≤ 0.27 :=
  abs_le.mpr ⟨by karith [m.1], by karith [m.2]⟩

omit [Grain] in
theorem drate_full (f : Pin → K) (x v) :
    Wax.drate f x v = difZ f x (0, v) :=
  difZ_congr_line (.of_forall fun _ => by cases x; simp)

end

/-! ## Geometry at an exposed answer -/

section

variable [Request] [Design] [Forecast] [Block] [Grain] [Zoom]
variable [Peaks] [PiecerAll] [Iron] [Factory] [AddressBook]

/-- Assemble at the chosen angle reader and coupon. -/
structure Visit (k : Coupon) : Prop extends Week k where
  hot d w : Hot (k.day d) w
  kit d : Kit (k.day d)
  wins : markWins k
  packed d : Packed (k.day d)
  dial d : Dial angle (k.day d)
  picks : Picks angle k
  register : Register angle k

namespace Visit
variable {k : Coupon} (h : Visit k) {w : Copy}
include h

theorem region {d e z x} (m : bite z) (q : pose (k.day d) w e z x) :
    |radius x.2 - 3| ≤ 0.27 ∧ x.2 ∉ Panel.crown k.y.hall := by
  have s := (h.packed d).site (bite_band m) q
  exact ⟨radius_good s.radius,
    excluded (h.kit false).light (radius_good s.radius) s.hemisphere⟩

theorem path {d e z x} (m : bite z) (q : pose (k.day d) w e z x) :
    ∀ y ∈ route w z, Trip k.y.hall x.2 (Factory.studio.place (k.day d) w e x.1 y) := by
  intro y r
  have a := h.packed d
  have s := a.site (w := w) (e := e)
    (x := (x.1, Factory.studio.place (k.day d) w e x.1 y))
    (a.paths w (bite_band m) r) rfl
  rw [← h.hall d]
  exact trip (radius_good s.radius) (le_trans (by karith) s.white.1.1) s.cap
    (fun c => (a.prefix_cap (bite_band m) q c y r).2)

theorem paid {i : Seal} {μ d e z x}
    (b : i.earned k μ) (c : i.charge k x)
    (m : bite z) (q : pose (k.day d) w e z x) :
    Cup.paid (k.day d) w (i.T k) e x.1 z :=
  fun y u => h.fare b c (h.path m q y u) d x.1

theorem lid : Wax.Lid k w.token where
  eye P d x j := by
    change 0.3 ≤ eye (k.day d) w P x at j
    obtain ⟨-, rfl, -, _, _, m, q, -⟩ := (h.hot d _).bright (by karith [j] :
      0 < eye (k.day d) w P x)
    exact ⟨(h.region m q).1, fun g => absurd g (by decide)⟩
  pole e := by cases e

theorem high_lip {T d e z x y} (m : bite z) (q : pose (k.day d) w e z x)
    (n : 0 ≤ T) (v : pace (k.day d).hall T x y) (r) :
    High T (probe angle (k.day d) w r y - probe angle (k.day d) w r x) := by
  cases r
  · exact (h.hot d _).high_hi m q n v
  exact (h.hot d _).high_lo m q n v

/-! ## Polishing a slot

For panels, geometric control of posed answers is enough to
give all seal and ride estimates of `Gleam`.
-/

section
variable {i : Seal} {x : Pin}
local notation "F" => reply k w.token (i.query x)

theorem tag (P) : (F).tag = some P ↔ Top k.y.hall (i.query x) ∧ P = .wide := by
  rw [h.picks.tag]
  by_cases u : Top k.y.hall (i.query x) <;> simp [u, eq_comm]

theorem stamps d t : Wax.stamp .wall t (k.day d).slip ((F).E d x) := by
  have b := h.firing d
  rw [h.picks.E]
  exact ⟨b.wide.low, fun _ => b.wide.price.mono (by eprice [b.past_wide, b.past_pos])⟩

variable (a : Due k (i.query x) w.token)
include a

theorem seat d : ∃ e z, bite z ∧ pose (k.day d) w e z x :=
  let ⟨_, _, m, q⟩ := (h.register.spot a).chart d (Or.inl rfl)
  ⟨_, _, sight_bite m, q⟩

theorem not_crown : x.2 ∉ Panel.crown k.y.hall :=
  let ⟨_, _, m, q⟩ := h.seat a false
  (h.region m q).2

theorem ride d {T y} (n : 0 ≤ T) (v : pace (k.day d).hall T x y) :
    High T ((F).D d y - (F).D d x) ∧ High 0 (((F).E d y - (F).E d x)/(F).E d x) := by
  obtain ⟨_, _, m, q⟩ := h.seat a d
  rw [h.picks.D, h.picks.E, sub_self, zero_div]
  exact ⟨h.high_lip m q n v _, .zero⟩

theorem dawn (y : Pin) (e : y.1 = x.1) (u : High (s 295) (y.2-x.2))
    (r : High (s 295) (k.y.hall.R y.2-k.y.hall.R x.2)) :
    High (s 295) ((F).D false y - (F).D false x) ∧
      High 0 (((F).E false y - (F).E false x)/(F).E false x) := by
  have j : High (s 295) (y.1-x.1) := by rw [e]; exact Paint.high_same
  rw [← stride_R] at r
  exact h.ride a false (by eprice []) ⟨j.pair u, r⟩

theorem patch {μ} (b : i.earned k μ) (c : i.charge k x)
    (e : i ≠ .roost) (d) :
    Hol ((F).D d) {y | (i.grid k μ).near x y} ∧
      Hol ((F).E d) {y | (i.grid k μ).near x y} := by
  obtain ⟨_, _, m, q⟩ := h.seat a d
  have g := (h.hot d _).wet m.mouth q (h.budget i) (h.paid b c m q)
  rw [h.picks.D, h.picks.E]
  refine ⟨?_, .const _⟩
  simp only [h.near e μ d]
  intro _ j l
  cases sideOf angle k w (i.query x)
  · exact (Arc.const _).sub (g j l).snd.fst
  exact (g j l).snd.fst.sub (.const _)

theorem upper_seat (u : Top k.y.hall (i.query x)) d :
    ∃ e z, sight z ∧ pose (k.day d) w e z x ∧ z.2 ∈ Icc (2*ep) 1.13 := by
  have s := h.register.spot a
  obtain ⟨e, z, m, q⟩ := s.chart d (Or.inl rfl)
  obtain ⟨_, t, _, l⟩ := s.range (Or.inl rfl) m q
  exact ⟨e, z, m, q, l u, (abs_le.mp t).2⟩

theorem upper_depth (u : Top k.y.hall (i.query x)) d : (F).D d = lo (k.day d) w := by
  rw [h.picks.D, ((h.register.spot a).top u).2]
  rfl

/-- At the top our moving glimpse reports exactly this depth; elsewhere
the assigned panel will not see our eye. -/
theorem depth (u : Top k.y.hall (i.query x)) (P d y) :
    (Wax.glimpse k w.token P d y).depth y.2 = (F).D d y ∧
      (Wax.glimpse k w.token P d y).retreat y.2 = (F).E d y := by
  change (panel (k.day d) w P y.1).depth _ = _ ∧
    (panel (k.day d) w P y.1).retreat _ = _
  rw [h.upper_depth a u, h.picks.E, panel, (h.hot d _).ink]
  exact ⟨rfl, rfl⟩

theorem light {P} (j : (F).tag = some P) (d) (r : |(F).D d x| ≤ k.y.hall.d ^ s 271) :
    eye (k.day d) w P x = 1 := by
  obtain ⟨z, rfl⟩ := (h.tag _).mp j
  obtain rfl := ((h.register.spot a).top z).1
  obtain ⟨_, _, m', q, u, v⟩ := h.upper_seat a z d
  have m := sight_bite m'
  have t := v.trans (show _ ≤ (1.132 : K) by karith)
  have c := h.hot d .minus
  rw [c.eye_eq]
  apply c.fine.bright_core _ (by rwa [c.time_eq m.mouth q]) (by rwa [c.time_eq m.mouth q])
    (c.mark_eq m.mouth q)
  change 2 * |lo (k.day d) .minus x| ≤ (k.day d).hall.d ^ s 251
  rw [← h.upper_depth a z]
  rw [← h.hall d] at r
  ksolve (dial := (h.kit d).light.small) [r]

variable [ArcTheory] [Starlight]

theorem radial (u : Top k.y.hall (i.query x)) d :
    Wax.drate (lo (k.day d) w) x (ray x.2) ≤ -(p^6) / (k.day d).hall.s := by
  obtain ⟨e, z, m, q, t, _⟩ := h.upper_seat a u d
  have k₁ : ep ≤ |z.2| := by wks [t]
  have k₂ : (k.day d).hall.d ^ s 305 ≤ |z.2| := by wks (h.kit d).light [k₁]
  obtain ⟨_, neg, abs⟩ := (h.dial d).turn m q
  rw [drate_full, le_div_iff₀ (h.firing d).spin.pos, mul_comm, ← smul_eq_mul]
  have g : HolAt (lo (k.day d) w) x := ⟨_, (h.hot d w).lo_width x⟩
  rw [← g.difZ_dir_smul, Prod.smul_mk, smul_zero]
  change roll _ (probe angle (k.day d) w true) x ≤ _
  wks [t, neg k₂, abs k₁]

theorem normal (u : Top k.y.hall (i.query x)) (P d j) :
    (Wax.glimpse k w.token P d x).normal x.2 j =
        Wax.drate ((F).D d) x (Pi.single j 1) / Wax.drate ((F).D d) x (ray x.2) ∧
      |(Wax.glimpse k w.token P d x).normal x.2 j - ray x.2 j| ≤ 1 / 10^18 := by
  obtain ⟨_, _, m, q, l, _⟩ := h.upper_seat a u d
  rw [h.upper_depth a u]
  have g : 1 ≤ radius x.2 := by karith [(abs_le.mp (h.region (sight_bite m) q).1).1]
  let f := Wax.drate (lo (k.day d) w) x
  let n := panel (k.day d) w P x.1
  have k₁ : n.normal x.2 j = f (Pi.single j 1) / f (ray x.2) := by
    unfold n
    rw [panel, (h.hot d w).ink]
    change f _ / min (f (Paint.sight x.2)) _ = _
    rw [Paint.sight_eq g]
    exact congrArg (f (Pi.single j 1) / ·) (min_eq_left (h.radial a u d))
  refine ⟨k₁, ?_⟩
  change |n.normal _ _ - _| ≤ _
  rw [k₁]
  unfold f
  rw [drate_full, drate_full]
  exact le_trans ((h.dial d).normal m q (by karith [l, ep_pos]) j) (by karith)

end

theorem seeing {i : Seal} {P x} (j : i.panel = some P) (c : i.charge k x)
    {d y} (e : 0.3 ≤ Wax.eye k w.token P d y) :
    Top k.y.hall (i.query x) ∧ P = .wide := by
  change 0.3 ≤ eye (k.day d) w P y at e
  obtain ⟨_, rfl, -⟩ := (h.hot d _).bright (show 0 < eye (k.day d) w P y by karith [e])
  refine ⟨?_, rfl⟩
  cases i with
  | wide => exact c.2.2
  | roost => exact c.2.2.1
  | _ => cases j

theorem polished [Starlight] [ArcTheory] (w : Copy) (μ) : Wax.Polished k μ w.token where
  lid := h.lid
  gleam i b P j x c a := by
    have n := h.not_crown a
    have r : i ≠ .roost := by rintro rfl; exact n c.2.2.2
    exact {
      crown e := (n e).elim
      stamps d := h.stamps d _
      ride d y e := by
        have v := (h.near r μ d x y).mp e
        obtain ⟨_, _, m, q⟩ := h.seat a d
        obtain ⟨k₁, k₂⟩ := h.ride a d (h.budget i) v
        refine ⟨?_, k₂, (h.hot d _).high_eye m q (h.budget i) v (h.flare i d) P⟩
        have cost : i.cost k μ w.token = i.T k := by
          simp [Wax.Seal.cost, Wax.Seal.grid, r, show w.token.role = .wall from rfl]
          rfl
        rwa [cost]
      patch _ d := h.patch a b c r d
      light e d := h.light a e d
      depth d y _ e :=
        let v := h.seeing j c e
        ⟨(h.tag P).mpr v, h.depth a v.1 P d y⟩
      normal d e := h.normal a (h.seeing j c e).1 P d
      dawn _ _ _ := h.dawn a
    }
  downwind _ e := by cases e

end Visit

/-! ## Riding

Beyond pace, the actor's goal may require another fee at its lip.
Through a charged pose, we must guarantee the equivalence of this
goal with an *intrinsic* relative-fee test that doesn't even use
exposure. Indeed:
* relative fees for both sides are automatic when pacing at a
  non-exposed seal;
* when exposed, the relative fee at the opposite lip comes
  automatically too.

For the latter we use here that riding will be done on active labels,
which can trigger a contact query, ensuring that *one particular*
lip is shallow and answering.
-/

section

def ratio (b : Brochure) (w : Copy) (r : Bool) (x y : Pin) : Prop :=
  High 0 ((probe angle b w r y - probe angle b w r x) /
    (|probe angle b w r x| + b.slip.width.wide))

/-- Relative angular fees. -/
def fees (w : Copy) (s : K) (z z' : Param K) : Prop :=
  High 0 ((z'.1 1-z.1 1) / (|z.1 1-low p w| + s)) ∧
  High 0 ((z'.1 1-z.1 1) / (|high p w-z.1 1| + s))

omit [Iron] [Peaks] in
theorem ratio_eq {b : Brochure} {w : Copy} {e : Bool} {z z' x y}
    (h : Hot b w)
    (m : mouth z) (q : pose b w e z x)
    (m' : mouth z') (q' : pose b w e z' y) :
    (∀ r, ratio b w r x y) ↔ fees w b.slip.width.wide z z' := by
  have neg (t : K) : High 0 (-t) ↔ High 0 t :=
    ⟨fun g => by simpa using g.neg, fun g => g.neg⟩
  simp only [Bool.forall_bool, ratio, probe, lip, Bool.false_eq_true, ↓reduceIte,
    h.angle_eq m q, h.angle_eq m' q', fees]
  rw [sub_sub_sub_cancel_left, sub_sub_sub_cancel_right,
    ← neg_sub (z'.1 1) (z.1 1), neg_div, neg, and_comm]

omit [Factory] [AddressBook] in
theorem test {k : Coupon} {i : Seal} {x : Pin}
    (e : i.exposed) (c : i.charge k x) :
    Anchor k (i.query x) ∧ 8 ≤ (i.query x).rank := by
  cases i with
  | wide | roost | upper | lower => exact ⟨c.2.1, show (8 : ℤ) ≤ 9 by decide⟩
  | _ => cases e

omit [Request] [Design] [Forecast] [Block] [Grain] [PiecerAll] [Iron] [Peaks]
  [Factory] [AddressBook] in
private theorem enough_fee {T} {D w : K} (n : 0 < w) (lo : Low T w ∨ Low T D) :
    Low T (|D| + w) := by
  cases lo with
  | inl h =>
    exact h.of_abs_le ((abs_of_pos n).le.trans
      ((le_add_of_nonneg_left (abs_nonneg _)).trans (le_abs_self _)))
  | inr h =>
    exact h.of_abs_le ((le_add_of_nonneg_right n.le).trans (le_abs_self _))

end

namespace Visit
variable {k : Coupon} {w : Copy} (h : Visit k)
variable {i : Seal} {μ d e z} {x y : Pin}
include h

private theorem automatic (m : bite z) (q : pose (k.day d) w e z x)
    (v : pace (k.day d).hall (i.T k) x y)
    (r) (l : Low (i.T k) (k.day d).slip.width.wide ∨ p^2 ≤ |probe angle (k.day d) w r x|) :
    ratio (k.day d) w r x y := by
  have low : Low (i.T k) (p^2) := by
    apply Low.mono _ (h.budget i)
    simpa using p_low.pow 2
  have k₁ := enough_fee (D := probe angle (k.day d) w r x) (h.firing d).wide.pos
    (l.imp_right (fun a => low.of_abs_le (by rwa [abs_of_nonneg (sq_nonneg _)])))
  simpa only [ratio, sub_self] using (h.high_lip m q (h.budget i) v r).div k₁

variable [Starlight]

theorem away (a : Due k (i.query x) w.token) (d) :
    p^2 ≤ |probe angle (k.day d) w (!(sideOf angle k w (i.query x))) x| := by
  let f r := probe angle (k.day d) w r x
  have e r : f r + f (!r) = 0.75*p := by
    cases r <;> simp [f, probe, lip, lip_span]
  let r := sideOf angle k w (i.query x)
  have b : |f r| ≤ (k.day false).hall.d ^ s 239 :=
    (h.register.spot a).small d (Or.inl rfl)
  change p^2 ≤ |f (!r)|
  wks (h.kit false).light [e r, b]

variable (nr : i ≠ .roost) (b : i.earned k μ)
variable (m : bite z) (q : pose (k.day d) w e z x)
variable (call : i.exposed → Due k (i.query x) w.token)

include nr b m q call

theorem goal (v : pace (k.day d).hall (i.T k) x y) :
    y ∈ i.goal k μ w.token d x ↔ ∀ r, ratio (k.day d) w r x y := by
  simp only [Wax.Seal.goal, mem_ofPred_eq]
  rw [and_iff_right ((h.near nr μ d x y).mpr v)]
  by_cases j : (i.exposed : Prop)
  · rw [h.picks.D, h.picks.E]
    let r := sideOf angle k w (i.query x)
    refine ⟨fun test t => ?_, fun k _ => k r⟩
    have : t = r ∨ t = !r := by cases t <;> cases r <;> decide
    rcases this with rfl|rfl
    · exact test j
    · exact h.automatic m q v _ (Or.inr (h.away (call j) d))
  · exact ⟨fun _ r => h.automatic m q v r (Or.inl (h.currency b j d)), fun _ e => (j e).elim⟩

theorem intrinsic {z'} (v : pace (k.day d).hall (i.T k) x y)
    (t : High (i.T k) (z'-z)) (q' : pose (k.day d) w e z' y) :
    y ∈ i.goal k μ w.token d x ↔ fees w (k.day d).slip.width.wide z z' := by
  rw [h.goal nr b m q call v]
  exact ratio_eq (h.hot d _) m.mouth q (m.high (t.mono (h.budget i))) q'

end Visit

/-- In a haze-zone on a charged pose we have the prices and
intrinsic-fee equivalence to use the launcher's trimmer. -/
theorem Visit.gate [Starlight] {k : Coupon} (h : Visit k)
    {i : Seal} {μ d w e x z} (nr : i ≠ .roost) (b : i.earned k μ) (c : i.charge k x)
    (q : pose (k.day d) w e z x)
    (g : (Factory.studio.rig (k.day d) w e).Zone 44 1.149 z) :
    Cup.paid (k.day d) w (i.T k) e x.1 z ∧
    ∀ y, (i.frame k).pace x y → ∀ z', pose (k.day d) w e z' y → High (i.T k) (z'-z) →
      (y ∈ i.goal k μ w.token d x ↔ fees w (k.day d).slip.width.wide z z') := by
  have ok := (((h.kit d).arm w e).cinch x.1).ok
  have t := g.time.trans (show (1.149 : K) ≤ 1.15 by karith)
  have m : bite z := by
    have a : z.1 1 ∈ Icc (0.25*p) (1.01*p) := ok.lane g.angle (by karith)
    exact ⟨⟨by karith [a.1, p_pos], by karith [a.2, p_pos]⟩, t⟩
  refine ⟨h.paid b c m q, ?_⟩
  intro y v z' q' f
  have v' : pace (k.day d).hall (i.T k) x y := by rw [h.hall]; exact v
  apply h.intrinsic nr b m q _ v' f q'
  intro j
  obtain ⟨a, r⟩ := test j c
  exact h.register.view a r (x := x) (Or.inl rfl)
    ⟨le_min_iff.mpr (ok.inside_mono g.angle (by karith : (38:K) ≤ 44)), t⟩ q

end

end Glaze
end

/-! ## Contacts in the trench

Near the polar pass we must allow a second overlap, with pole. For
the wall side of this, we supply `Pole.Moat`. We use alignment in
the pass and read back our depth data:

* Scores in transition are reporting the low side.
* Outside the transition both lanes are safe: sufficiently far in
  angular radius, neither can face an anchored test in range; too
  close to the pole, neither can answer.
* At the radial ends, tests are steep and point radially in: we
  sweep inwards from one hoist or the other depending on radius,
  and get to use the gap between the hoist and our present position.
-/

section
namespace Glaze
open Ultra ZoomCalc Stage Silo Set ZoomCalc.Cart
open Room (Pin)
open Zinc hiding depth
open Pole Roads
open scoped Light

section

variable [Zoom] [Grain] [Starlight]

/-- Alignment in the pass. -/
structure Aligned (x : V4 K) (z : Param K) : Prop where
  angle : |z.1 1 / p - a x| ≤ 2e-6
  time : |z.2| ≤ 1e5 * ep
  offset : |ep * x 1 - 0.0001*z.2| ≤ 1e-8 * ep

section

variable {x : V4 K} {z : Param K}

theorem Aligned.mouth (h : Aligned x z) (hx : a x ∈ Icc 0.2 0.68) : Cup.mouth z :=
  ⟨by wks [h.angle, hx], by wks [h.time]⟩

theorem Aligned.brief (h : Aligned x z) : |z.2| ≤ 1.137 := by
  wks [h.time]

theorem Aligned.edge (h : Aligned x z) (hx : a x ≤ 0.68) {w}
    (d : |depth w (z.1 1)| ≤ p^2) :
    a x ∈ Icc 0.2 0.265 ∧ Edge w true (z.1 1) := by
  obtain ⟨l, e⟩ := edges d
  cases l
  · exfalso; wks [h.angle, hx, e.high_side]
  exact ⟨by wks [h.angle, e.low_side], e⟩

/-- A winner sweeps away from its hoist: inward in radial coordinate. -/
theorem Aligned.radial (h : Aligned x z) {w δ r}
    (o : Out w δ z r) (l : δ ≤ p^2) (e : Edge w true (z.1 1))
    (n : x 1 ∈ Icc (-0.53) (-0.47) ∧ w = .plus ∨
      x 1 ∈ Icc 0.47 0.53 ∧ w = .minus) :
    r * x 1 < 0 := by
  obtain ⟨⟨a, _⟩, b⟩ := o
  rw [e.launch, dir, ite_eq_left rfl] at b
  have t : |z.2| ≤ 5400 * ep := by rcases n with n|n <;> wks [h.offset, n.1]
  rcases n with ⟨v, rfl⟩ | ⟨v, rfl⟩ <;> simp [Copy.sign] at b <;> wks [a, b, t, l, v]

end

variable [GenericTheory]

theorem unit_try {r : K} (hr : 0.001 ≤ |r|) {m : Param K}
    (h : size (m - (0, r)) ≤ p^100) :
    size (r⁻¹ • m - (0, 1)) ≤ p^80 := by
  have n := abs_pos.mp ((by norm_num : (0:K) < 0.001).trans_le hr)
  rw [show ((0, 1) : Param K) = r⁻¹ • (0, r) by simp [n], ← smul_sub, size_smul, abs_inv]
  wks [hr, h, size_nonneg (m - (0, r))]

theorem from_swoop {t r : K} (hr : 0.001 ≤ |r|) (s : r * t < 0) {j : V4 K}
    (h : Ride.Deck.Swoop p (r⁻¹ • j)) :
    steep j ∧ j 1 * t < 0 ∧ Low 0 (j 1) := by
  have n := abs_pos.mp ((by norm_num : (0:K) < 0.001).trans_le hr)
  rw [← smul_inv_smul₀ n j]
  generalize r⁻¹ • j = i at *
  have b := h.x.1
  rw [Polder.scale] at b
  have g : 0 < i 1 := by wks [b]
  simp only [steep, size_smul, Pi.smul_apply, smul_eq_mul]
  refine ⟨?_, ?_, Cup.p_low.of_abs_le ?_⟩
  · rw [abs_mul, mul_left_comm (2 : K)]
    exact mul_le_mul_of_nonneg_left h.steep (abs_nonneg _)
  · rw [mul_comm r, mul_assoc]
    exact mul_neg_of_pos_of_neg g s
  · rw [abs_mul, abs_of_pos g]
    wks [b, hr]

end

variable [Request] [Design] [Forecast] [Block] [Grain] [Factory] [AddressBook]
variable [Peaks] [PiecerAll] [Iron]

section
variable [Zoom]

/-- At one point of the quay. -/
structure Dock (c : Coupon) (b : Bool) (x : V4 K) (y : Pin) : Prop extends Visit c where
  quay : x ∈ Pole.quay
  pos : y.2 = pierPos c b x

namespace Dock

variable {c : Coupon} {b : Bool} {x : V4 K} {y : Pin}
variable {w : Copy} {d e : Bool} {z : Param K}

section
variable (h : Dock c b x y)
include h

theorem bay d : cape c.y.hall b = Address.cape p (c.day d).hall.s b := by
  rw [h.hall, Envelope.cape]

theorem cart d : y.2 = (Address.cape p (c.day d).hall.s b).cart gloss x :=
  h.pos.trans (by rw [pierPos, h.bay d])

theorem near : |x 1| ≤ 1 :=
  h.quay.1.trans (by norm_num)

variable [AxK.Theory]

theorem info d :
    (c.day d).hall.R y.2 = 0.116 + ep * x 1 ∧
    |u y.2 - a x| ≤ 1e-7 ∧ 0 < unflip b (y.2 3) := by
  obtain ⟨r, l, n⟩ := quay_info (h.kit d).scale ⟨positive_p, small_p⟩ b h.near
    (le_trans h.quay.2 (by norm_num))
  rw [Polder.scale] at r
  rw [h.cart d]
  refine ⟨r, l, ?_⟩
  apply lt_of_lt_of_le (by norm_num : (0:K) < 2.1)
  cases b <;> simpa [bitSign, unflip] using n

theorem north : 0 < unflip b (y.2 3) := (h.info false).2.2

variable [Starlight]

theorem radial d : |(c.day d).hall.R y.2 - 0.116| ≤ ep := by
  rw [(h.info d).1]
  wks [h.near]

variable [Guidebook] [Recipe]

theorem align (m : z ∈ Course.sheet p) (q : Place (c.day d) w e z y) :
    Aligned x z := by
  obtain ⟨r, f, _⟩ := h.info d
  obtain ⟨g, t, l⟩ := (h.kit d).align m q (by wks [f, h.quay.2]) (by wks [h.radial d])
  rw [r, add_sub_cancel_left] at l
  exact ⟨by wks [f, g], t, l⟩

theorem pose (a₀ : 0.2 ≤ a x) (d w) :
    ∃ z ∈ Course.sheet p, Place (c.day d) w b z y := by
  obtain ⟨z, m, q⟩ := (h.kit d).trench y (by wks [(h.info d).2.1, a₀, h.quay.2])
    (by wks [h.radial d]) w
  rw [Polder.wing_eq h.north] at q
  exact ⟨z, Recipe.address.core_sheet (Recipe.address.inset_core m), q⟩

/-- Far enough out angularly, each lane has full clearance. -/
theorem safe (a₀ : 0.27 ≤ a x) (d W w) :
    19 ≤ value c (Copy.token w) d W y ∧
    ∃ z, Clear w (38 * width (c.day d)) 1.15 z ∧ Place (c.day d) w b z y := by
  have a : 0.2 ≤ a x := by karith [a₀]
  obtain ⟨z, m, q⟩ := h.pose a d w
  have g := h.align m q
  have deep : 0.01*p ≤ depth w (z.1 1) :=
    le_min_iff.mpr (by wks [g.angle, rims w, a₀, h.quay.2])
  have n := (h.firing d).wide.pos
  have paid : 70 * (c.day d).slip.width.wide ≤ depth w (z.1 1) :=
    le_trans (by wks (h.kit d).light [(h.firing d).wide_le]) deep
  refine ⟨?_, z, ⟨le_trans ?_ paid, by karith [g.brief]⟩, q⟩
  · change 19 ≤ Cup.val _ _ _ _
    have t := h.hot d w
    have f := g.mouth ⟨a, h.quay.2⟩
    rw [t.sides f q g.brief, Cup.lo, Cup.hi, t.angle_eq f q]
    change 19 ≤ Cup.symbol _ (depth w _)
    unfold Cup.symbol
    apply le_min (by norm_num) (le_max_of_le_right _)
    rw [le_sub_iff_add_le, le_div_iff₀ n]
    karith [paid, n]
  · exact mul_le_mul_of_nonneg_right (by norm_num) n.le

/-! ### Pulling test velocities to the quay

Use `Ride.Deck` for the dominance estimate on normalized
velocities; `Out` and lane geometry to get the sign.
-/

theorem pull [GenericTheory] [ArcTheory] [ElemTheory]
    (m : z ∈ Course.sheet p) (q : Place (c.day d) w e z y)
    {v : Param K} {r : K} (hr : 0.001 ≤ |r|) (hv : size (v - (0, r)) ≤ p^100)
    (s : r * x 1 < 0) :
    let j := difZ ((cape c.y.hall b).cap gloss) y.2 (vec (c.day d) w e y.1 z v)
    steep j ∧ j 1 * x 1 < 0 ∧ Low 0 (j 1) := by
  have k := h.kit d
  have eq : b = e := (Polder.wing_eq h.north).symm.trans (k.hemisphere m q).2
  subst e
  have outer := (cape c.y.hall b).cap_hol y.2 (by cases b <;> exact h.north)
  have inner := k.hol_place m w b y.1
  dsimp only
  apply from_swoop hr s
  unfold vec
  rw [← outer.difZ_dir_smul, ← inner.difZ_dir_smul, ← q, h.bay d]
  have deck : Ride.Deck (c.day d).hall.s p (path (c.day d) w b y.1) w :=
    ⟨⟨k.scale, positive_p, small_p⟩, _, _, k.fit k.fine w b y.1, k.atlas k.fine w b y.1⟩
  apply deck.steep m (deck.meet m (q.trans (h.cart d)) h.near)
    (le_trans h.quay.2 (by norm_num)) _ b (unit_try hr hv)
  rw [Polder.scale]
  wks [(h.align m q).time]

end

variable [AxK.Theory] [Starlight] [Guidebook] [Recipe]

section
variable {q : Query} (h : Dock c b x q.x)
include h

section
variable (a₀ : Due c q w.token)
include a₀

theorem edge (m : sight z) (p₀ : Place (c.day d) w e z q.x) :
    a x ∈ Icc 0.2 0.265 ∧ Edge w true (z.1 1) := by
  apply (h.align m.sheet p₀).edge h.quay.2
  have j := h.register.spot a₀
  rw [← (j.range (Or.inl rfl) m p₀).2.2.1]
  have u := j.small d (x := q.x) (Or.inl rfl)
  rw [← h.hall d] at u
  exact u.trans (by wks (h.kit d).light [])

theorem angle : a x ∈ Icc 0.2 0.265 := by
  obtain ⟨e, z, m, p₀⟩ := (h.register.spot a₀).chart false (x := q.x) (Or.inl rfl)
  exact (h.edge a₀ m p₀).1

variable (n : |x 1| ∈ Icc 0.47 0.53)
include n

theorem end_lane :
    x 1 ∈ Icc (-0.53) (-0.47) ∧ w = .plus ∨
    x 1 ∈ Icc 0.47 0.53 ∧ w = .minus := by
  obtain ⟨r, f, _⟩ := h.info false
  rw [h.hall] at r
  obtain ⟨l, t⟩ := h.wins a₀ (by wks [f, h.angle a₀]) (h.radial false)
  rcases le_total (x 1) 0 with g|g
  · rw [abs_of_nonpos g] at n
    exact Or.inl ⟨by wks [n], l (by wks [g, r])⟩
  rw [abs_of_nonneg g] at n
  exact Or.inr ⟨n, t (by wks [n, r])⟩

theorem inward [GenericTheory] [ArcTheory] [ElemTheory] :
    ∀ τ ∈ (reply c w.token q).test, inward c b q x τ := by
  rw [h.picks.test]
  rintro τ ⟨d, e, z, t, p₀, r, o, v, hv, rfl⟩
  have m := t.sight le_rfl
  have s := (h.align m.sheet p₀).radial o (by unfold leanRoom; wks (h.kit d).light [])
    (h.edge a₀ m p₀).2 (h.end_lane a₀ n)
  obtain ⟨l, g, t⟩ := h.pull m.sheet p₀ o.1.1 hv s
  exact ⟨l, g, fun _ => t⟩

end

theorem anchor (a₀ : Anchor c q) (r : 8 ≤ q.rank) : a x ≤ 0.27 := by
  by_contra! j
  obtain ⟨_, g, i⟩ := (h.safe j.le false false .plus).2
  have k := h.angle (h.register.view a₀ r (Or.inl rfl) g i)
  karith [k.2, j]

end

/-! ### Score report

In the transition region, on the first year, identify the
maximal wall score from the two depths of `Pole.Intake`.
-/

variable [Aperture] [Vista] [Bell] [Rider] [Intake] [Teapot]
variable (h : Dock c b x y) (a₀ : a x ∈ Icc 0.2 0.31)
include h a₀

theorem score_of (m : Bool) :
    value c (Address.copy m).token false false y =
      Cup.symbol c.y (p * (supply c.y b y.1).w m x) := by
  let w := Address.copy m
  obtain ⟨z, l, q⟩ := h.pose a₀.1 false w
  have g := h.align l q
  have f := g.mouth ⟨a₀.1, h.quay.2⟩
  have t := h.hot false w
  change Cup.val (c.day false) w false y = _
  rw [t.val_lo f q g.brief (by wks [g.angle, a₀]), Cup.lo, t.angle_eq f q]
  have j := Recipe.address.transmit ((h.kit false).fitAddr w b y.1) b
  have tx : x ∈ trench := ⟨h.near, by wks [a₀]⟩
  have m₀ : (supply c.y b y.1).w m x = (z.1 1 - low p w)/p := by
    rw [supply, Teapot.intake]
    exact (j.through tx l (q.trans (h.cart false))).depth
  rw [m₀, mul_div_cancel₀ _ positive_p.ne']
  rfl

theorem score :
    IsGreatest
      ((fun X => value c X false false y) '' {X | X.role = .wall ∧ X.Valid})
      (wallScore c.y y.1 b x) := by
  let f m := (supply c.y b y.1).w m x
  let M := max (f false) (f true)
  let g z := Cup.symbol c.y (p*z)
  change IsGreatest _ (g M)
  have mono : Monotone g := fun _ _ e =>
    min_le_min le_rfl (max_le_max le_rfl (sub_le_sub
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left e positive_p.le)
        (h.firing false).wide.pos.le) le_rfl))
  constructor
  · obtain ⟨m, r⟩ : ∃ m, M = f m := (max_choice (f false) (f true)).elim
      (fun j => ⟨false, j⟩) (fun j => ⟨true, j⟩)
    rw [r]
    exact ⟨_, ⟨rfl, Teapot.cast.valid _⟩, h.score_of a₀ m⟩
  rintro _ ⟨X, ⟨r, v⟩, rfl⟩
  obtain ⟨w, rfl⟩ := Teapot.cast.tokens r v
  obtain ⟨m, rfl⟩ : ∃ m, w = Address.copy m := by cases w; exact ⟨false, rfl⟩; exact ⟨true, rfl⟩
  dsimp only
  rw [h.score_of a₀]
  apply mono
  cases m
  · exact le_max_left ..
  exact le_max_right ..

end Dock

end

variable [AxK.Theory] [GenericTheory] [ArcTheory] [ElemTheory]
variable [Aperture] [Vista] [Bell] [Rider] [Intake] [Teapot]
variable [Starlight] [Guidebook] [Recipe]

theorem moat [Zoom] (c : Coupon) (b : Bool)
    (dock : ∀ {x y}, x ∈ quay → y.2 = pierPos c b x → Dock c b x y) : Moat c b where
  buried {x} hx a₀ d W v := by
    have h := dock (y := (v, pierPos c b x)) hx rfl
    exact ⟨_, rfl, Teapot.cast.valid .plus, (h.safe a₀ d W .plus).1⟩
  anchor a₀ r hx e := (dock hx e).anchor a₀ r
  due a₀ r hx e := by
    obtain ⟨w, rfl⟩ := Teapot.cast.tokens r a₀.valid
    exact ((dock hx e).angle a₀).1
  test a₀ r hx e _ n := by
    obtain ⟨w, rfl⟩ := Teapot.cast.tokens r a₀.valid
    exact (dock hx e).inward a₀ n
  score {x} hx a₀ v := (dock (y := (v, pierPos c b x)) hx rfl).score a₀

end Glaze
end

/-! ## Trench routes

For `Envelope.Route` we return through the prefix in trench coordinates.
We stay inside the cap. If starting in the alley, we also stay in the trench
itself through trench-radius 0.4. Use `reach` to watch the coordinates.
-/

section
namespace Envelope
open ZoomCalc Pole Set Cup

variable [Zoom] [Grain]

open Zinc (p)

theorem trailed [AxK.Theory] {h : Hall K} {e} {x u : V4 K}
    (s₀ : h.s ∈ Ioc 0 1) (hx : x ∈ Pole.trench)
    (t : |u 1| ≤ max |x 1| 0.67)
    (r : |a u - a x| ≤ 1e-6) :
    2.1 ≤ |(Address.cape p h.s e).cart gloss u 3| ∧
    (x ∈ alley → u ∈ Pole.trench ∧ a u ≤ 0.4) := by
  have n : |u 1| ≤ 1 := t.trans (max_le hx.1 (by karith))
  have hp : p ∈ Ioc 0 1e-100 := ⟨p_pos, by karith [p_tiny]⟩
  obtain ⟨l, h⟩ := abs_le.mp r
  have j := (quay_info s₀ hp e n (by karith [h, hx.2.2])).2.2
  refine ⟨j.trans (.trans (le_abs_self _) (by cases e <;> simp [bitSign])), fun g => ?_⟩
  have v : a u ≤ 0.4 := by karith [h, g.2.2]
  exact ⟨⟨n, by karith [l, g.2.1], by karith [v]⟩, v⟩

end Envelope
end

/-! ## Assembly -/

section
open ZoomCalc Stage Silo Set

variable [Request] [Design] [Forecast] [Block] [Grain] [Factory] [AddressBook]
variable [Aperture] [Vista] [Bell] [Rider]

namespace Envelope

variable [T.Ridge] [T.Glide.Loop] [T.Glide.Cap] [T.Bridge.Outlook] [Geod.RoundTheory]
variable [Margin] [Credit] [Broker] [Recipe] [Province.Trust] [Pack] [Starlight]
variable [Forecast.Ready]

theorem checked [AlmanacTables] [Zoom] [Desk] [Calendar]
    {P : Province} {s : Stagebill} (hp : P.OK) (hs : s.OK P) :
    Check Calendar.dw s.b where
  f := Cup.firing hp (hp.margin.trans (K.real_strictMono.monotone Credit.small)) hs
  book := Recipe.address
  fit := (gears hp hs).fitAddr
  arm := (gears hp hs).arm
  compare := (launching hp).compare hs hs
  hemisphere m q := ((Pack.packed hp hs).site (to_band m) q).hemisphere
  nom _ _ := (hs.taut.width.hol _).mono (disc_anti hs.width)

variable [GenericTheory] [AxK.Theory]
variable [PiecerAll] [Pole.Intake]

theorem teapot [TransferTheory] [FilterTheory] [Show] [Fit] [Tradition] : Teapot where
  cast := Tradition.cast
  raw r l e := by rw [Tradition.raw]; rfl
  intake b v e := by rw [Tradition.zoom]; rfl
  tea hp := brewed (launching hp) (Fit.eq.trans Tradition.piece) (fun hs => checked hp hs)

/-! ### Trench -/

variable [ArcTheory] [IntegrationTheory] [Guidebook]

omit [AddressBook] [Recipe] [Pack] [Forecast.Ready] [PiecerAll] [Pole.Intake] in
theorem routed [AlmanacTables] [Zoom] [Desk] [Calendar]
    {P : Province} {s : Stagebill} (hp : P.OK) (hs : s.OK P) :
    Route s.b := by
  rintro w e v z x hx hz q ⟨l, t⟩ ⟨hl, ht⟩
  change l = z.1 at hl
  subst l
  have k := gears hp hs
  have trail := reach k.scale ⟨Cup.p_pos, by karith [Cup.p_tiny]⟩
    (k.fit k.fine w e v) (k.atlas k.fine w e v) hz
    hx.1 (le_trans hx.2.2 (by karith)) q
  rw [uIcc_comm] at ht
  obtain ⟨_, u, f, j, r⟩ := trail.follows ht
  have g := trailed (e := e) k.scale hx j r
  dsimp only
  change Factory.studio.place s.b w e _ _ = _ at f
  rw [f]
  exact ⟨g.1, fun h => ⟨u, (g.2 h).1, (g.2 h).2, rfl⟩⟩

theorem leased [Teapot] : TrenchLease where
  supply hp hs := (checked hp hs).supplied (routed hp hs)
  joined hp := joined (launching hp) (fun hs => checked hp hs)

end Envelope

/-! ### Seals -/

namespace Glaze

open Zinc Wax

variable [Peaks] [PiecerAll] [Iron]

section
variable [AlmanacTables] [Zoom] [Desk] [Calendar]

theorem Visit.issues [Starlight] [Trim] [ArcTheory] {P : Province} {g : Ensemble}
    (h : Visit g.coupon) (cast : Factory.studio.cast) (hp : P.OK) (hg : g.OK P) :
    Issues g .wall where
  polish r v := by
    obtain ⟨w, rfl⟩ := cast.tokens r v
    exact h.polished w _
  ride i d a t b c r z u _ e := by
    have nr : i ≠ .roost := by rintro rfl; cases c
    let w := Copy.ofColor a.color
    have eq : token a.role a.color e = w.token := by
      rw [token, r, cast.slot]; rfl
    rw [eq]
    apply Trim.ride hp hg nr (h.budget i) (h.wages i) r z u
    unfold Trimmed
    rw [u.eq, ← day]
    dsimp only
    intro x hx z q m _
    have k := h.gate nr b hx q m
    exact ⟨k.1, fun y v z' q' _ => k.2 y v z' q'⟩

end

variable [Pole.Intake] [Teapot] [Pack] [Armor] [Jacket]
variable [T.Ridge] [T.Glide.Loop] [T.Glide.Cap] [T.Bridge.Outlook] [Geod.RoundTheory]
variable [Margin] [Credit] [Broker] [Province.Trust]

theorem visit [AlmanacTables] [Zoom] [Desk] [Calendar]
    {P : Province} {g : Ensemble} (hp : P.OK) (hg : g.OK P) : Visit g.coupon where
  toWeek := week hp (Teapot.tea hp) hg
  hot d := day g d ▸ (Teapot.tea hp).hot (hg.day d)
  packed d := day g d ▸ Pack.packed hp (hg.day d)
  kit d := day g d ▸ gears hp (hg.day d)
  wins := Jacket.wins hp hg
  dial d := day g d ▸ Armor.dial hp (hg.day d)
  picks := Armor.picks _
  register := Jacket.register hp hg

theorem stamp [Starlight] [Trim] [ArcTheory] : WallStamp where
  issues hp hg := (visit hp hg).issues Teapot.cast hp hg

/-! ### Trench contacts -/

variable [Starlight] [Guidebook] [Recipe] [Pitch]
variable [AxK.Theory] [GenericTheory] [ArcTheory] [ElemTheory]

theorem deed : TrenchDeed where
  moat hp hg b := moat _ b fun hx pos => ⟨visit hp hg, hx, pos⟩
  sounds := Pitch.sounds
  recover := Pitch.recover

end Glaze
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.Wall.Envelope.teapot
  SmoothBranching.ADS.Ext.Relay.Wall.Envelope.leased SmoothBranching.ADS.Ext.Relay.Wall.Glaze.stamp
  SmoothBranching.ADS.Ext.Relay.Wall.Glaze.deed

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall
