module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Light
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Ward
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloBinderPassportRegistry
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.Tracks.Footprints
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Wax.Mint

/-!
# The bid into the wake extension

Provider for `Tenderizer`: upon leaving the axial chamber, offer
the gauge and plate themselves. Given the resulting family has
the gauge and plate control for both the main and side comparators
(`ReadyG`, `Plump`, `FitShell`), we collect, for the ordinary prize
equations, the required earnings and `Offer` to Saga. At once we
supply the incoming wages for the wake including spectral
credentials (the latter directly on the input family).

* `dome` the fee-earning region of the join,
* `collect` the price we earn there,
* `rank_bound`, `upper_le` & `tier_le` why this suffices,
* `Scene.earned`, `Scene.graph` earning here with two comparators,
* `Scene.far_upper` earning further out with Last,
* `Scene.offer`, `Scene.incoming` presenting the bid.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Ten

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section

open T.Glide G Rotate Ultra ZoomCalc
open scoped Matrix

open Stage Silo Join

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell] [T.Glide.Early]
variable [AlmanacTables] [Script] [Zoom] [Desk] [Desk.Compact] [Scenario]

-- Common signature for constructing this bid.

set_option linter.unusedSectionVars false

variable [Relay.Press] [T.Disk.Engine] [Geo.Widget] [Relay.Head] [RSky.Lamp] [Pen.Press] [Pen.Chief]
variable [Relay.Loom] [Cast] [Hand] [NomNext]

open scoped Classical

/-! ## The purse and the dome -/

abbrev year := aheadDay.year
abbrev P := year.P
abbrev shallow (x : K4) := Fuzzy (level x) (0.42 * dial.Odiam)
abbrev dome : Region := {x | Fuzzy (1e-14 * dial.Ldiam) (level x) ∧ Fuzzy (level x) (60 * dial.W)}

/-- What the main and side comparisons can pay us here. -/
def collect (x : K4) :=
  if ap 390 x then (if shallow x then 9.43 * P 1 else 9.43 * P 2) else 9.43 * P 31

abbrev money := Clip.purse

abbrev door := money.door (1e-14 * money.z.dial.Ldiam)

variable {x : K4}

theorem next_dial : money.z.dial = dial := dial_days

theorem dome_iff : x ∈ dome ↔ Plump.dome money x := by rw [Plump.dome, next_dial]; rfl

theorem door_iff : x ∈ door ↔
    Fuzzy (1e-14 * dial.Ldiam) (level x) ∧ Fuzzy (level x) (2 * dial.Ldiam) := by
  rw [door, Purse.door, next_dial]
  rfl

theorem door_dome : door ⊆ dome := fun _ h => by depths [door_iff.mp h]

theorem dome_dom : dome ⊆ domain := fun _ h => by depths [h]

theorem far_or_dome (k : Fuzzy (0.09 * money.z.dial.Ldiam) (level x)) : x ∈ far ∨ x ∈ dome := by
  rw [next_dial] at k
  by_cases h : x ∈ far
  · exact .inl h
  · change ¬Fuzzy (50 * dial.W) (level x) at h
    exact .inr (by depths [k, h])

theorem tier_le : money.tier 0.68 x ≤ collect x := by
  unfold Purse.tier
  change (if money.inAp x then (55 + 0.68) * year.p 0 else (8 + 2 * 0.68) * P 31) ≤ _
  rw [Purse.inAp, next_dial]
  split
  · unfold collect
    split
    · split <;> fare
    · fare
  · rename_i h
    rw [collect, ite_eq_right (excludes h (by norm_num))]
    fare

/-! ## The higher tests

High ranks on the low through-score test are impossible in this aperture,
by acquisition from an annular footprint (or the disk score).
-/
variable [T.Glide.Safe] [Forecast.Ready] [FrontTheory] [Geo.Ward] [Geo.Scallops] [Warden.Entry]

theorem disk (k : x ∈ dome) : 1 ≤ diskScore x := by
  rw [Passport.Tracks.disk_deep (zone_radius (domain_zone (dome_dom k))).2]
  norm_num

theorem water : Geo.Foam layout.ann dial nextTicket.vintage.sound := by
  rw [← dial_days]
  exact Passport.fresh_next.swash.foam

variable {j : Year.Rank}

abbrev LowScan (j : Year.Rank) (x : K4) := ahead.through ((j.val : ℤ) - 1) 0 x ≤ 0.977

theorem rank_bound (k : x ∈ dome) (a : ap 390 x) (l : LowScan j x)
    (r : Geo.Row) (p : r.Present layout.ann) (b : level x ≤ 0.99 * r.diam dial) :
    (j.val : ℤ) ≤ r.tier := by
  by_contra! h
  have w := water.acquire (j := (j.val : ℤ) - 1) (t := 2) p (by omega)
    (by constructor <;> norm_num)
    (show _ ≤ level x from le_trans (b := 0)
      (by rw [neg_mul]; exact neg_nonpos.mpr (by depths [])) (domain_pos (dome_dom k)).le)
    b (admits a (by cases r <;> norm_num [Geo.Row.rung])) false 1 (by norm_num)
  rw [map_one] at w
  apply not_le.mpr (show 0.977 < (1 : K) by norm_num)
  refine le_trans ?_ l
  unfold Brochure.through Ticket.through mergeScore
  split
  · exact w
  · split
    · exact le_max_of_le_left w
    · exact disk k

theorem pennies (i) : 0 ≤ year.p i := mul_nonneg (by fare) (by positivity)

theorem p_mono {i : Year.Rank} (h : j.val ≤ i.val) :
    54.8 * year.p j ≤ 9.43 * P i := by
  have k : year.p j ≤ year.p i := mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num) h) (by fare)
  rw [P, Year.P, mul_comm (year.p i), ← mul_assoc _ (10 ^ 15)]
  exact mul_le_mul (by norm_num) k (pennies j) (by positivity)

theorem upper_le (k : x ∈ dome) (l : LowScan j x) : 54.8 * year.p j ≤ collect x := by
  rw [collect]
  split
  · rename_i a
    split
    · rename_i b
      have w := rank_bound k a l .out (fun e => by cases e)
        (show _ ≤ 0.99 * dial.Odiam by depths [b])
      change _ ≤ 1 at w
      exact p_mono (show _ ≤ 1 from by omega)
    · have w := rank_bound k a l .high (fun e => by cases e)
        (show _ ≤ 0.99 * dial.Hdiam by depths [k])
      change _ ≤ 2 at w
      exact p_mono (show _ ≤ 2 from by omega)
  · exact p_mono (show _ ≤ 31 from Nat.le_of_lt_succ j.isLt)

/-! ## Adjustments of scanner price and cone -/

abbrev cone := layout.Cone
abbrev angle := layout.coneWidth aheadDay.X (-0.02)
abbrev wider := layout.coneWidth aheadDay.X (-0.03)

theorem angle_le_port : angle ≤ money.port 0.68 := by
  change layout.eta + (2 - -0.02) / aheadDay.X ≤ layout.eta + K.real 0.68 / today.X
  have c : K.real (0.68) = (0.68 : K) := by norm_num [map_ofNat]
  rw [c]
  apply add_le_add le_rfl
  change (2 - -0.02) / mon (-aheadDay.x) ≤ 0.68 / mon (-today.x)
  have h : Price aheadDay.x ((2 - -0.02) / mon (-aheadDay.x)) := by zprice []
  have l : Low today.x (0.68 / mon (-today.x)) := by zprice []
  have k := (h.high (by fare)).abs_lt l
  exact (le_abs_self _).trans (k.le.trans (abs_of_pos (div_pos (by norm_num) (mon_pos _))).le)

theorem port_scan {ξ} (u : ξ ⬝ᵥ ξ = 1) (k : cone (money.port 0.68) x ξ) :
    Scan (x, ξ) := ⟨u, 0.68, by norm_num, k⟩

theorem wider_le : angle ≤ wider := by
  have n : 0 ≤ aheadDay.X := (mon_pos _).le
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (by norm_num) n)

abbrev sought := layout.Scan aheadDay.X (-0.02)

theorem wider_scan (k : sought x) : layout.Scan aheadDay.X (-0.03) x :=
  ⟨le_trans (mul_le_mul_of_nonneg_right (by norm_num)
    (div_nonneg (sq_nonneg _) (by norm_num))) k.1,
    fun h => (k.2 h).trans (add_le_add le_rfl
      (div_le_div_of_nonneg_right (by norm_num) (mon_pos _).le))⟩

theorem output_le (j : Year.Rank) : 54.8 * year.p j ≤ year.output j := by
  rw [Year.output]
  split
  · exact mul_le_mul_of_nonneg_right (by norm_num) (pennies j)
  · rw [Year.P, mul_comm (year.p j), ← mul_assoc _ (10 ^ 15)]
    exact mul_le_mul_of_nonneg_right (by norm_num) (pennies j)

theorem pay_top (j : Year.Rank) : 54.8 * year.p j ≤ 9.43 * P 31 :=
  p_mono (show _ ≤ 31 from Nat.le_of_lt_succ j.isLt)

/-! ## The rear of the plate -/

variable {Q : Plate K}

theorem rear_zone (h : x ∈ money.door (-0.001 * money.z.dial.Ldiam)) : x ∈ zone := by
  rw [Purse.door, next_dial] at h
  change Fuzzy (-0.001 * dial.Ldiam) (level x) ∧ Fuzzy (level x) (2 * dial.Ldiam) at h
  rcases h with ⟨a, b⟩
  have c : Fuzzy (-level x) (0.001 * dial.Ldiam) := by
    rw [neg_mul] at a
    simpa using (Fuzzy.neg_iff.mpr a)
  change Fuzzy |level x| _
  rcases abs_choice (level x) with e | e
  · rw [e]; depths [b]
  · rw [e]; depths [c]

theorem keel (q : Stored Q) : money.Keel 0.68 (money.width 75) Q where
  valid := q.valid.mono (show cost ≤ aheadDay.x * c 75 from by fare)
  timeS := q.repeatable.time.1
  timeH := q.repeatable.time.2
  spinS := q.repeatable.spin.1
  spinH := q.repeatable.spin.2
  small z u h := (q.small u (rear_zone h)).mono (show
      aheadDay.x * 0.06 * today.page.K * (1 + 0.68) ≤ wage by fare)

theorem axis (q : Stored Q) : money.Axis money.wall Q := by
  intro z u h
  apply q.axial u
  apply rear_zone
  rw [Purse.box, Purse.wall, next_dial] at h
  rw [Purse.door, next_dial]
  exact ⟨Fuzzy.of_le h.1, Fuzzy.of_le (h.2.trans (by depths []))⟩

/-! ## Admissibility of gauges -/

open Erase

variable [E.Size] [Maker] [Office] [Radios] [Permit] [RawTheory]
variable {g : Sky → MF} {k : K → Sky → MF} {cst : F.Fan.Cast}

abbrev Paves := Plump money Radios.main
abbrev cloth (g : Sky → MF) := Wax.bed g

theorem body (f : Fits g) : Wax.Tangible g where
  symm := f.symm
  beat := f.beat
  shift := f.shift
  real _ := f.real _

abbrev wind (g : Sky → MF) : Wind money.active := ⟨Wax.castSky (cloth g), 0⟩

theorem metric (f : Fits g) : (wind g).metric = g := (body f).turn

abbrev wage75 := aheadDay.x * c 75
abbrev salary := aheadDay.x * aheadDay.page.v 225

theorem cloth_width (f : Fits g) : UniformZ wage75 (Function.uncurry (cloth g)) :=
  Wax.bed_uniform (f.joint.mono (by fare))

theorem rest (f : Fits g) (v) : Call.tint (cloth g v) = g (.rest v) := (body f).rest v

set_option backward.isDefEq.respectTransparency.types false in
theorem close (f : Fits g) (v x) : Price salary (cloth g v x - ground v x) := by
  have h := f.price (.rest v) x
  simp only [Pi.sub_apply, ← rest f, Permit.decoded.venue, Sky.turn_rest, Iso.pull_ident] at h
  rw [← price_cmat_iff, KC.cmat_sub]
  exact h

abbrev pin := 5 - today.X⁻¹
def anchored (g : Sky → MF) : Prop :=
  ∀ v x, pin ≤ Hall.radius x → g (.rest v) x = KC.cmat (Scenario.venue x)

theorem gross (f : Fits g) (a : anchored g) :
    Warden.Gross wage75 layout today.time Scenario.venue pin (cloth g) where
  symm := (body f).bed_symm
  width := cloth_width f
  fake v x h := by
    apply KC.cmat_injective
    exact (congrFun (rest f v) x).trans (a _ _ h)
  time {s t} h v x := by
    have j : group.Jump v (v + s) t 0 := ⟨by rwa [add_sub_cancel_left], by simp⟩
    simpa [Prism.X, Prism.M, Iso.pos_az_shift] using (body f).deck j x
  axial {z} h v x := by
    have j : group.Jump v v 0 z := ⟨by simp [Round.zero], h⟩
    have e : Prism.X 0 z x = AxK.rot z x := turn_zero_eq _
    simpa [e, Prism.M, Iso.azMat_eq_rotM] using (body f).deck j x

theorem primer (f : Fits g) (v) : Primer v (cloth g v) where
  symm := (body f).bed_symm v
  price x := (close f v x).mono (by fare)
  width := ((cloth_width f).freeze v).mono (by fare)

section
variable (p : Paves g k cst)
include p

theorem support {t a} (h : k t a x ≠ g a x) :
    ap 610 x ∧ x ∈ zone ∧ x ∉ far := by
  have l := p.support _ _ _ h
  rw [next_dial] at l
  rcases l with ⟨a, (b : Fuzzy |level x| _), (c : Fuzzy (level x) _)⟩
  exact ⟨a, by depths [b], (show ¬Fuzzy _ _ from by depths [c])⟩

theorem far_eq (t a) (h : x ∈ far) : k t a x = g a x := by
  by_contra n; exact (support p n).2.2 h

theorem side_eq (t a) (h : x ∈ side) : k t a x = g a x := by
  by_contra n; exact h.2 (admits (support p n).1 (by norm_num))

theorem pin_step (a : anchored g) (t) : anchored (k t) := by
  intro v x h
  rw [← a v x h]
  by_contra n
  exact radius_fake.not_ge (h.trans (zone_radius (support p n).2.1).2)
end

/-! ## Coupons

On the dome we use main (up to an aperture) or side; outside it
at larger depths, compare to Last. These are all erasure comparisons
with exact gauge agreement on the comparison domain.
-/

abbrev left : Region := {x | x ∈ dome ∧ ap 550 x}

theorem choose (k : x ∈ dome) : x ∈ left ∨ x ∈ side :=
  if a : ap 550 x then .inl ⟨k, a⟩ else .inr ⟨dome_dom k, excludes a (by norm_num)⟩

theorem left_court (k : x ∈ left) : x ∈ court :=
  ⟨by depths [k.1], k.2⟩

theorem left_main (k : x ∈ left) : Plump.main money x :=
  ⟨dome_iff.mp k.1, by rw [next_dial]; exact k.2⟩

theorem left_price (k : x ∈ left) :
    collect x ≤ reward ∧ collect x ≤ Plump.price money x ∧ collect x ≤ fit x := by
  rw [collect, ite_eq_left (admits k.2 (by norm_num)), Plump.price, next_dial]
  change _ ∧ _ ≤ (if shallow x then 9.5 * P 1 else 9.5 * P 2) ∧
    _ ≤ if shallow x then 9.49 * P 1 else 9.49 * P 2
  split <;> fare

theorem side_price (x) : collect x ≤ rate x ∧ collect x ≤ 0.999 * rate x := by
  rw [collect, rate]
  split
  · split <;> fare
  · fare

abbrev hall := Scope.above layout.ann (1e-14 * dial.Ldiam)

theorem left_coupon (k : x ∈ left) : Coupon x .plain .main hall reward :=
  Coupon.ward (.above (t := .floor) (by constructor <;> depths [])) k.1.1 rfl

theorem side_coupon (k : x ∈ side) : Coupon x .plain .side side (rate x) :=
  Coupon.side_price Coupon.on_domain k rfl rfl

abbrev farPrice := 9.43 * P 31

theorem far_coupon (k : x ∈ far) : Coupon x .plain .paid far farPrice :=
  ⟨_, _, .royal, k, subset_rfl, .above (t := .outer) (by constructor <;> depths []), rfl,
   show farPrice ≤ 100 * P 31 by fare⟩

theorem remote (k : 2 * money.z.dial.Hdiam < level x) : x ∈ far := by
  rw [next_dial] at k
  depths [k]

variable [NomNow] [TrayBed] [Warden.Next] [MixBed] [LastBed] [LastPlate] [Foyer.Seal] [Part] [Lease]
variable [Plate.ShellTheory] [Warden.LowTheory] [Foyer.FrameTheory]
variable [ArcTheory] [Plate.Theory] [T.Fill.Entry] [J.Anchor.Oracle] [J.Trainer.Lease]

abbrev prize (g : Gauge) (v) := Saga.offerPrize (cloth g) v
abbrev bulb (g : Gauge) (v) := (blank v (cloth g v)).H v

theorem lens_transfer (f : Fits g) {q : ℝ} {F} {H} {z}
    (b : Bought z.1 Plate.fullBand q (prize g 0).E (bulb g 0) F H)
    {w r} (l : Lens w r base (fun z => (H z).re)) (hz : z ∈ Plate.band) :
    Price q ((prize g 0).graph z - sound (fun z => (H z).re) z) := by
  change Price _ (((blank 0 (cloth g 0)).prize 0).graph z - _)
  rw [front_read (primer f 0) hz]
  exact (front_lens (primer f 0)).compare l hz b.ham

theorem plain_seat (f : Fits g) (v) :
    Erase.Seat counter v .plain (g (.rest v)) (prize g v).E (bulb g v) := by
  rw [← rest f]
  exact .plain (primer f v)

/-! ## Three comparisons -/

abbrev mainF (g : Gauge) (a : Sky) := Radios.main.serve .full a (g a)
abbrev mainH (g : Gauge) (a : Sky) := Radios.main.light .full a (g a)

abbrev ga := J.Trainer.Lease.now

structure Scene (g : Gauge) (k : K → Gauge) (cst : F.Fan.Cast) (Q : Plate K) : Prop where
  ready : ReadyG ga g
  paves : Paves g k cst
  shell : FitShell g (k 0) Q

namespace Scene
variable (s : Scene g k cst Q)
include s

theorem fits (t) : Fits (k t) := s.paves.fits s.ready.fit t

theorem far_exact (t v) (h : x ∈ far) : k t (.rest v) x = Call.tint (LastBed.g v) x := by
  rw [far_eq s.paves _ _ h]
  exact s.ready.far v _ (by depths [h])

theorem on_left (t v) (h : x ∈ left) :
    Bought x Plate.fullBand reward (prize (k t) v).E (bulb (k t) v)
      (mainF (k t) (.rest v)) (mainH (k t) (.rest v)) :=
  Coupon.buy (plain_seat (s.fits t) v) (.main (eligible (s.fits t) (Sky.rest v)))
    (left_coupon h) (fun _ _ => rfl)

theorem on_side (t v) (h : x ∈ side) :
    Bought x Plate.fullBand (rate x) (prize (k t) v).E (bulb (k t) v)
      (flankVac g (.rest v)) (flankHam g (.rest v)) :=
  Coupon.buy (plain_seat (s.fits t) v) (.side (s.ready.ready (Sky.rest v)))
    (side_coupon h) (fun _ k => side_eq s.paves _ _ k)

theorem on_far (h : x ∈ far) :
    Bought x Plate.fullBand farPrice (prize (k 0) 0).E (bulb (k 0) 0)
      (dividend.E 0) (dividend.H 0) :=
  Coupon.buy (plain_seat (s.fits 0) 0) (.paid .last)
    (far_coupon h) (fun _ h => s.far_exact _ _ h)

theorem earned (t v) (h : x ∈ dome) : Price (collect x) ((prize (k t) v).E x) := by
  rcases choose h with h | h
  · exact (s.on_left t v h).transfer (left_price h).1
      ((s.paves.vacuum t _ x (left_main h)).mono (left_price h).2.1)
  · exact (s.on_side t v h).transfer (side_price x).1
      ((s.ready.vac v x h).mono (side_price x).2)

theorem graph {z} (u : Scan z) (hz : z ∈ Plate.band) (h : z.1 ∈ dome) :
    Price (collect z.1) (Q.target z - (prize (k 0) 0).graph z) := by
  rcases choose h with h | h
  · have b := s.on_left 0 0 h
    rw [Sky.rest_zero] at b
    exact ((s.shell.through (left_court h) u).mono (left_price h).2.2).sub_trans
      ((lens_transfer (s.fits 0) b s.shell.lens hz).mono (left_price h).1).sub_symm
  · have b := s.on_side 0 0 h
    rw [Sky.rest_zero] at b
    exact ((s.shell.aim h u).mono (side_price z.1).1).sub_trans
      ((lens_transfer (s.fits 0) b s.ready.lens hz).mono (side_price z.1).1).sub_symm

theorem earned_fit (h : x ∈ dome) :
    (prize (k 0) 0).Fits layout (money.port 0.68) (collect x) Q x :=
  ⟨s.earned 0 0 h, fun _ u k => s.graph (port_scan u k) (Plate.sphere_subset_band u) h⟩

theorem far_graph {z} (h : z.1 ∈ far) (hz : z ∈ Plate.band) :
    Price farPrice ((prize (k 0) 0).graph z - (dividend.prize 0).graph z) := by
  rw [half_read .last hz]
  exact lens_transfer (s.fits 0) (s.on_far h) ((half_reel .last).lens 0) hz

theorem far_target {z} (h : z.1 ∈ far) (hz : z ∈ Plate.band) :
    Q.target z = (LastPlate.p 0).target z :=
  s.shell.fixed.off s.shell.stored s.shell.prior wide_window window_zone hz (far_out h)

theorem far_upper (h : x ∈ far) : Saga.Upper (prize (k 0) 0) Q x := by
  intro j sc l
  have p := Part.earn.away 0 j x (by rw [dial_days]; exact h)
    (wider_scan sc) (le_trans l (by norm_num))
  have a := p.mono wider_le (output_le j)
  refine (a.change_plate ?_).change_prize ?_ ?_
  · intro ξ u _
    have e := s.far_target (z := (x, ξ)) h (Plate.sphere_subset_band u)
    rewrite [e, sub_self]; exact Price.zero
  · exact (s.on_far h).vac.mono (pay_top j)
  · exact fun ξ u _ => (s.far_graph (z := (x, ξ)) h (Plate.sphere_subset_band u)).mono (pay_top j)

theorem upper (h : Fuzzy (0.09 * money.z.dial.Ldiam) (level x)) :
    Saga.Upper (prize (k 0) 0) Q x := by
  rcases far_or_dome h with a | a
  · exact s.far_upper a
  · exact fun _ _ l => (s.earned_fit a).mono angle_le_port (upper_le a l)

/-! ## The actual bid. No cutoff of this family is needed. -/

theorem bid (t) : Saga.Bid (wind (k t)) Q t (cloth (k t)) where
  gross := gross (s.fits t) (pin_step s.paves s.ready.fake t)
  cast _ _ := rfl
  nom := close (s.fits t)
  last x _ := (close (s.fits t) 0 x).sub_trans (Part.close .last 0 x).sub_symm
  far x _ h := KC.cmat_injective
    ((congrFun (rest (s.fits t) 0) x).trans (s.far_exact _ _ (remote h)))
  vac v _ h := (s.earned t v (door_dome h)).mono tier_le
  fits et _ h := by cases et; exact (s.earned_fit (door_dome h)).mono le_rfl tier_le
  upper et _ h := by cases et; exact s.upper h

theorem offer : Saga.Offer (fun t => wind (k t)) Q where
  bid t := ⟨_, s.bid t⟩
  blank _ := rfl
  keel := keel s.shell.stored
  axis := axis s.shell.stored
  paid z hz := (s.shell.fixed.paid s.shell.stored s.shell.prior z hz).mono
    (show aheadDay.x * c 180 ≤ wage by fare)
  compact := s.shell.fixed.confined (Part.earn.currency.compact 0)
  zone z hz h := (s.shell.fixed z hz (fun k => zone_clear (window_zone k) h)).2
  high z hz h := (s.shell.fixed z hz (fun k => (zone_low (window_zone k)).1.not_ge h)).2
  axial := s.shell.fixed.axisRecord (Part.earn.axial 0) s.shell.stored
  far z hz h := s.shell.fixed z hz (far_out (remote h))

abbrev gaPrice := aheadDay.x * today.page.v 233.38

theorem near (t) (a : Sky) (h : Fuzzy |level x| (10 * dial.Ldiam)) :
    Price gaPrice (k t a x - KC.cmat (ga x)) := by
  refine (show Price gaPrice (k t a x - g a x) from s.paves.close t a x).sub_trans ?_
  have h' : Fuzzy |level (a.turn.pos x)| (10 * dial.Ldiam) := by
    rw [show level (a.turn.pos x) = _ from level_turn (a 0) (a 1) x]
    exact h
  rw [fits_scale s.ready.fit a]
  exact Wax.turn_anchor (by depths [h]) a ((s.ready.near _ _ h').mono (by fare))

theorem filled (t) : (wind (k t)).metric = k t := metric (s.fits t)

theorem incoming : F.Incoming money ga (fun t => wind (k t)) cst where
  blank _ := rfl
  width := by
    simp only [s.filled]
    exact s.paves.uniform.mono (by
      change Plump.width today ≤ wage75; fare)
  close t a X l h := by
    rw [s.filled]
    rw [next_dial] at h
    exact s.near t a (abs_of_nonneg l ▸ (by depths [h]))
  clear := s.paves.clear
  coat i j := by
    simp only [s.filled]
    exact s.paves.coat i j

end Scene

omit [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]
set_option linter.unusedSectionVars true

public theorem tenderizer : Tenderizer where
  tender r p q :=
    let s : Scene _ _ _ _ := ⟨r, p, q⟩
    ⟨_, s.offer, s.incoming⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.Campaign.Ten.tenderizer

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Ten
