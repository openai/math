module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeLeading
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeLogbook
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticePlayed
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveMachineEngineAD
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveLatticeLockSteps

/-!
# Casting cell variations into a station correction

Reflecting proof (ADS, station synthesis).
A factorization trick for assembling the leading solution. It suffices
to solve an array of local cell variation problems coherently in the
unturned frame (`Cast.OK`). Even if they don't yet match up at the scalar
level, we can stitch them into a solution of all but the moment rows
up to a simple scalar error (`Cast.drift`); moreover the masses and
radiation variations are still predicted exactly. This arrangement
works both for the first correction, which matches levels exactly,
and for moment-targeted repair with approximate matching.

We carry out the first correction here (`Cast.address`),
anyway conditional on the forward mapping estimates. Then we prove
a criterion (`Release`) for moment transfers; besides an angular
moment target, it suffices to hit local conditions (including a
frozen scalar budget) while respecting price and slowness. The final
build of the releases comes later.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

open Engine Mem WGeo Lock

section
variable [Request] [Design] [Block] [Loom]

/-! ## Specification -/

/-- Station correction data. -/
structure Cast where
  y : RResid
  D : K
  head : Aux
  /-- Unturned. Primary slot unused. -/
  tail : Site → Aux

variable [Book] [Prime] [Palette] [Script] [Foundry]
variable [Loft] [Vapor] [Through]

namespace Cast

/-- Primary solution. -/
structure Top (y : RResid) (r p : ℝ) (a : Aux) : Prop where
  allowed : Prime.Allowed r a
  price : Price p a
  packet : Prime.stem.pkt a = y.pack 0
  sensor : difZ miss Prime.stem.toBud a.y = y.sensor

/-- Everyday solution in the unturned frame. -/
structure Round (y : RResid) (r p : ℝ) (w : KS2 → K) (i : Site) (a : Aux) : Prop where
  row : i.blend.Row p a
  mobile : (Loft.tray i).Mobile r a.y.lam
  W : a.y.W = w
  packet : i.blend.stem.pkt a = i.unturn (y.pack i)
  stress : i.blend.stem.dLoad a = y.stress i

section
variable (d : Cast)

/-- A system of rows with the desired slowness and width. -/
structure OK (r p : ℝ) : Prop where
  width : r ∈ acres
  cost : p ≤ 0
  rhs : d.y.Regular r 0
  D : Price p d.D
  head : Top d.y r p d.head
  tail {i} : i ≠ 0 → Round d.y r p d.head.y.W i (d.tail i)
  joint : Aux.Joint d.tail {i | i ≠ 0}
  slow : Slow d.tail

/-- Actual cell variations: spin by site azimuth. -/
def w (i : Site) : Aux :=
  if i = 0 then d.head else (d.tail i).turn (Loft.wind i) i.spin

def v : Sh where
  X i := (d.w i).y.X
  nu i := (d.w i).y.nu
  W := d.head.y.W
  lam i := (d.w i).y.lam
  ph i := (d.w i).phase
  t i := (d.w i).geo 1 0
  k i := (d.w i).geo 1 2
  f := d.y.time
  D := d.D

def drift (i : Site) : K :=
  d.D - d.v.dotPot i - (Loft.stem i).due (Sh.H i) (d.w i)

end

variable {p r : ℝ} {d : Cast} {i : Site}

section
omit [Book] [Prime] [Palette] [Script] [Foundry] [Vapor] [Through]

theorem w_zero : d.w 0 = d.head := ite_eq_left rfl

theorem w_tail (hi : i ≠ 0) : d.w i = (d.tail i).turn (Loft.wind i) i.spin := ite_eq_right hi

theorem lam_tail (hi : i ≠ 0) : d.v.lam i = (d.tail i).y.lam := by
  simp only [v, w_tail hi]
  rfl

end

namespace OK

variable (h : d.OK r p)
include h

section
omit [Vapor]

theorem lam_zero : d.v.lam 0 = 0 := by
  simp only [v, w_zero]
  exact h.head.allowed.lam

theorem mobile (i) : (Loft.tray i).Mobile r (d.v.lam i) := by
  rcases eq_or_ne i 0 with rfl | hi
  · rw [h.lam_zero]; exact .zero
  rw [lam_tail hi]; exact (h.tail hi).mobile

theorem field (i) : (d.w i).y.W = d.v.W := by
  rcases eq_or_ne i 0 with rfl | hi
  · rw [w_zero]; rfl
  simp only [w_tail hi, Aux.turn, Aux.act, Bud.act, (h.tail hi).W]
  exact still_comp h.head.allowed.axial_W _

end

variable [links : LoftLinks]
include links

private theorem row_zero : (Loft.stem 0).Row (Loft.tilt 0) (Loft.wind 0) p (d.w 0) where
  ready := ⟨_, (LoftLinks.perfect top_mem_acres 0).toReady⟩
  fits := by
    rw [LoftLinks.primary, w_zero]
    refine Aux.Fits.mono ⟨?_, h.head.allowed.even.toEvenZ, h.head.allowed.fits⟩ h.width.2
    rw [h.head.allowed.lam]
    exact .zero
  price := by rw [w_zero]; exact h.head.price
  w := by rw [w_zero]; exact h.head.allowed.w
  phase := by rw [LoftLinks.primary, w_zero]; exact h.head.allowed.dormant
  geo := by
    rw [w_zero]
    rintro i k (h' | rfl)
    · exact h.head.allowed.time _ _ (.inl h')
    · exact h.head.allowed.time _ _ (.inr (by decide))
  thin := by rw [w_zero]; exact h.head.allowed.time _ _ (.inr (by decide))
  tilt := by
    rw [LoftLinks.tilt_zero, LoftLinks.wind_zero, w_zero]
    constructor
    · refine Bud.Tilt.of_X ((Sheaf.tilt_zero_iff ..).mpr h.head.allowed.axial) ?_
        (still_comp h.head.allowed.axial_W)
      simp [Bud.turn, Bud.act, h.head.allowed.w]
    all_goals intro i; rw [h.head.allowed.time _ _ (.inr (by decide))]; exact .zero

variable [Ice] [ScriptOK] [paint : PaletteOK] [found : FoundryLaw]
include paint found

omit h in
private theorem spun (hi : i ≠ 0) :
    Loft.stem i = i.blend.stem.turn i.blend.d.wind i.spin := by
  rw [LoftLinks.ordinary hi]
  have h' : Loft.dye i = i.blend.d.turn i.spin := (Site.blend_good hi).turn_from i.spin
  rw [h']
  rfl

omit h in
private theorem tail_w (hi : i ≠ 0) : d.w i = (d.tail i).turn i.blend.d.wind i.spin := by
  rw [w_tail hi, Site.wind hi]

theorem row [FitTheory] [CellarTheory] (i : Site) :
    (Loft.stem i).Row (Loft.tilt i) (Loft.wind i) p (d.w i) := by
  rcases eq_or_ne i 0 with rfl | hi
  · exact h.row_zero
  have g := (LoftLinks.perfect top_mem_acres i).toReady
  rw [spun hi] at g ⊢
  rw [tail_w hi, Site.tilt hi, Site.wind hi]
  exact (h.tail hi).row.turn _ g

theorem packet [FitTheory] [CellarTheory] (i) :
    (Loft.stem i).pkt (d.w i) = d.y.pack i := by
  rcases eq_or_ne i 0 with rfl | hi
  · rw [LoftLinks.primary, w_zero]
    exact h.head.packet
  rw [spun hi, tail_w hi, (h.tail hi).row.toEntry.pkt_turn, (h.tail hi).packet,
    Site.unturn, Site.wind hi, ← Sheaf.orbit_add, add_neg_cancel, Sheaf.orbit_zero]

theorem load [PressTheory] (hi : i ≠ 0) :
    (Loft.stem i).dLoad (d.w i) = d.y.stress i := by
  rw [spun hi, tail_w hi, (h.tail hi).row.toEntry.dLoad_turn]
  exact (h.tail hi).stress

variable [FitTheory] [CellarTheory]

theorem fits_row (i) : (d.w i).Fits (Loft.tray i) false r := by
  refine (h.row i).toEntry.narrow (LoftLinks.perfect h.width i) ?_ (h.mobile i) ?_
  · rw [h.field]
    exact h.head.allowed.even.toEvenZ
  · rw [h.packet]
    exact h.rhs.pack.site i

theorem fits [LoftLaws] : d.v.Fits false r := by
  have hw : Aux.Joint d.w {i | i ≠ 0} :=
    (h.joint.act
      ((Anchor.spin_lifts.post KS3.lifts_az).mono (Set.subset_univ _))
      ((Anchor.spin_lifts.smul LoftLaws.wind_lifts).mono (Set.subset_univ _))).congr
      fun _ hi => (w_tail hi).symm
  have x : Sheaf.Joint (fun i => (d.w i).y.X) Set.univ :=
    Anchor.lifts_patch LiftsOn.id.fst ((h.fits_row 0).X.lifts.joint (U := Set.univ)) hw.y.X
      (fun _ hx hi => ⟨hx, by simp only [hi]⟩)
      (fun _ hx hi => ⟨⟨hi, hx.2⟩, rfl⟩)
  exact
    { X := ⟨fun i => (h.fits_row i).X, Anchor.as_bank x⟩
      mobile := h.mobile
      W := h.head.allowed.even
      axial := h.head.allowed.axial_W
      f := h.rhs.time_lifts
      lam := Anchor.lifts_patch_zero hw.y.lam fun _ _ => rfl
      nu := Anchor.lifts_patch_zero hw.y.nu fun _ _ => rfl
      t := Anchor.lifts_patch_zero ((hw.geo.apply _).apply _) fun _ _ => rfl
      k := Anchor.lifts_patch_zero ((hw.geo.apply _).apply _) fun _ _ => rfl
      ph := Anchor.lifts_patch_zero hw.phase fun _ _ => rfl }

theorem price : Price p d.v :=
  Sh.price_iff.mpr
    ⟨fun i => Bud.eye_X.price (h.row i).price.1,
      fun i => Bud.eye_lam.price (h.row i).price.1,
      fun i => Bud.eye_nu.price (h.row i).price.1,
      Bud.eye_W.price h.head.price.1,
      (RResid.eye_time.price h.rhs.price).mono h.cost,
      h.D, fun i => (h.row i).price.2.1 .., fun i => (h.row i).price.2.1 ..,
      fun i => (h.row i).price.2.2⟩

theorem regular [LoftLaws] [PlayedAD] : d.v.Regular r p := by
  have test {E : Type} [Arcs E] (f : Aux → E) (hf : ∀ x : K → Aux, Arc x → Arc (f ∘ x))
      {g : Site → E} (hg : ∀ i ≠ 0, g i = f (d.tail i)) : Slow g := by
    intro i hi
    exact ((h.slow i hi).map f (hf _ (h.slow.arc hi))).congr
      fun _ hn hh => (hg _ ((PlayedAD.pane hi).offset hn hh).2.ordinary).symm
  refine
    { fits := h.fits
      price := h.price
      tip := fun i => (h.row i).tilt.y.X
      tilt := fun i => (h.row i).tilt.geo2 _
      vacant := fun i j g => (h.row i).phase j fun k => k g
      primary := ⟨h.rhs.primary.1, ?_⟩
      f := h.rhs.time
      spin := test (fun a => a.y.X) (fun _ g => Bud.eye_X.arc g.1) ?_
      lam := test (fun a => a.y.lam) (fun _ g => Bud.eye_lam.arc g.1) ?_
      nu := test (fun a => a.y.nu) (fun _ g => Bud.eye_nu.arc g.1) ?_
      t := test (fun a => a.geo 1 0) (fun _ g => g.2.1 _ _) ?_
      k := test (fun a => a.geo 1 2) (fun _ g => g.2.1 _ _) ?_
      ph := test Aux.phase (fun _ g => g.2.2) ?_ }
  · simp only [v, w_zero]
    exact h.head.allowed.time _ _ (.inr (by decide))
  all_goals intro i hi; simp only [v, w_tail hi]; try rfl
  change Sheaf.turn _ _ (Sheaf.turn _ _ _) = _
  rw [← Sheaf.orbit_add, neg_add_cancel, Sheaf.orbit_zero]

theorem wallet [HullLaw] [LoftLaws] [PlayedAD] : Sh.wallet r p d.v := by
  refine (Sh.wallet_iff h.width).mpr ⟨h.regular, ?_⟩
  rw [LoftLinks.slice_iff]
  simp only [v, w_zero]
  exact h.head.allowed.slice

end OK

/-! ## Restitution laws -/

section
omit [Book] [Prime] [Palette] [Script] [Foundry] [Through]

theorem mass (d : Cast) (i : Site) : d.v.dotMass i = (Loft.stem i).dMass (d.w i) :=
  difZ_line.symm.trans difZ_line

theorem rad (d : Cast) (i : Site) : d.v.dotρ i = (Loft.stem i).dRad (d.w i) :=
  difZ_line.symm.trans difZ_line

end

/-! ### Local level bump -/

def bump (b : K) : Bud := { (0 : Bud) with b := b }

section
omit [Book] [Prime] [Palette] [Script] [Foundry] [Through] [Loft] [Vapor]

private theorem bump_fits [FitTheory] {C : Canopy} {b : K} : (bump b).Fits C false r :=
  ⟨.zero, .zero, .zero⟩

private theorem bump_price {b : K} (hb : Price p b) : Price p (bump b) :=
  Bud.price_iff.mpr ⟨.zero, hb, .zero, .zero, .zero, .zero⟩

private theorem bump_tilt (b s wind) : (bump b).Tilt p s wind := by
  refine Bud.Tilt.of_X .zero ?_ (fun _ => rfl)
  simp only [bump, Bud.turn, Bud.act, Bud.zero_w, Matrix.mulVec_zero, implies_true]

end

/-- Adding back the level removes dependence on it from the miss field. -/
private def bare (x : Bud) : KS2 → K := miss x + (fun _ => x.b)

private def airLevel : Eye Bud (KS2 → K) :=
  ⟨fun x _ => x.b, fun _ _ => rfl, fun _ _ => rfl,
    fun h _ => Bud.eye_b.price h, fun h _ => Bud.eye_b.arc h⟩

omit [Book] [Prime] [Palette] [Script] [Foundry] [Loft] [Vapor] in
private theorem bare_eq (x y : Bud) (hl : x.lam = y.lam) (hw : x.W = y.W) (hx : x.X = y.X) :
    bare x = bare y := by
  ext n
  simp only [bare, miss, Pi.add_apply, Bud.pot, Bud.ρ, hl, hx, hw, add_assoc,
    sub_add_cancel]

/-- Forward ball hypothesis. -/
abbrev Budget : Prop :=
  ∀ r ∈ acres, OnBall (Sh.wallet r) (RResid.wallet r) hullSize (-c 48) Sh.model Loft.o

variable [links : LoftLinks]
include links

theorem head_mass (d : Cast) : d.v.dotMass 0 = Prime.stem.dMass d.head := by
  rw [mass, LoftLinks.primary, w_zero]

theorem head_drift (d : Cast) :
    d.drift 0 = d.D - d.v.dotPot 0 - Prime.stem.due (Sh.H 0) d.head := by
  rw [drift, LoftLinks.primary, w_zero]

namespace OK

variable (h : d.OK r p)
include h

variable [Ice] [ScriptOK] [paint : PaletteOK] [found : FoundryLaw]
include paint found

section
variable [HighCellarTheory]

theorem tail_mass (hi : i ≠ 0) :
    d.v.dotMass i = i.blend.stem.dMass (d.tail i) := by
  rw [mass, spun hi, tail_w hi, (h.tail hi).row.toEntry.dMass_turn]

theorem tail_rad (hi : i ≠ 0) (n) :
    d.v.dotρ i (KS2.rotate (KS3.az i.spin) n) = i.blend.stem.dRad (d.tail i) n := by
  rw [rad, spun hi, tail_w hi, (h.tail hi).row.toEntry.dRad_turn]

theorem tail_drift (hi : i ≠ 0) :
    d.drift i = d.D - d.v.dotPot i - i.blend.due (d.tail i) := by
  rw [drift, spun hi, tail_w hi, (h.tail hi).row.toEntry.due_turn, Sh.H, Site.beta hi]

end

variable [FitTheory] [CellarTheory]

private theorem yoke (i) : d.v.yoke i = (d.w i).y + bump (d.drift i) := by
  unfold Sh.yoke
  simp only [mass, drift, Stem.due]
  refine Bud.ext (add_zero _).symm ?_ ?_ ?_ (add_zero _).symm (add_zero _).symm
  · simp only [Sh.seed, v, bump, Bud.add_b]
    abel
  · simp [Sh.seed, bump, (h.row i).w]
  · simp [Sh.seed, bump, h.field]

private theorem cols (i) : (Loft.stem i).cols (d.w i) = d.v.cols i := by
  rw [Sh.cols, LoftLinks.timeCol, LoftLinks.tiltCol, LoftLinks.phCol, Stem.cols,
    Finset.sum_add_distrib, Finset.sum_eq_single_of_mem 1 (Finset.mem_univ _)]
  · rw [Fin.sum_univ_four, (h.row i).thin, (h.row i).geo 1 1 (.inr rfl),
      zero_smul, zero_smul, add_zero, add_zero]
    rfl
  · intro j _ hj
    exact Finset.sum_eq_zero (fun _ _ => by rw [(h.row i).geo _ _ (.inl hj), zero_smul])

variable [LoftLaws]

private theorem ticket [RawAD] : d.v.Ticketed r p :=
  RawAD.ticket h.width h.fits h.price

variable [ArcTheory] [HullLaw] [PlayedAD]
variable (hb : Budget)
include hb

private theorem hasDif : HasDifZ Sh.model Loft.o d.v (Sh.L d.v) :=
  (hb r h.width).hasDifZ Wallet.ball_self h.wallet.has

theorem moment : (Sh.L d.v).moment = difZ (fun x : Sh => x.calm.moment) Loft.o d.v :=
  (RResid.eye_moment.hasDifZ (h.hasDif hb)).difZ.symm

private theorem time : (Sh.L d.v).time = d.y.time := by
  exact (RResid.eye_time.hasDifZ (h.hasDif hb)).uniq
    ((Sh.eye_f.hasDifZ (HasDifZ.id (x := Loft.o) (v := d.v))).congr_line
      (Filter.Eventually.of_forall (fun _ => rfl)))

private theorem stress [PressTheory] : (Sh.L d.v).stress = d.y.stress := by
  funext i
  have g := (RResid.eye_stress.hasDifZ (h.hasDif hb)).apply i
  change RResid.eye_stress (Sh.L d.v) i = _
  rw [← g.difZ]
  simp only [RResid.eye_stress, Sh.model]
  rcases eq_or_ne i 0 with rfl | hi
  · simp [h.rhs.primary.2]
  rw [← h.load hi]
  simp only [ite_eq_right hi]
  unfold Stem.dLoad
  apply difZ_congr_line
  refine Filter.Eventually.of_forall ?_
  intro t
  simp only [Bud.stress, Bud.ρ, Bud.impact]; rfl

variable [RawAD]

private theorem sensor :
    (Sh.L d.v).sensor - d.y.sensor = -(fun _ => d.drift 0) := by
  have k := (RResid.eye_sensor.hasDifZ (h.hasDif hb)).add (airLevel.hasDifZ (h.ticket.bulb.apply 0))
  have k' : HasDifZ bare (Loft.stem 0).toBud (d.w 0).y
      ((Sh.L d.v).sensor + (fun _ => (d.v.yoke 0).b)) := by
    apply k.congr_line (Filter.Eventually.of_forall fun t => ?_)
    refine bare_eq _ _ rfl ?_ rfl
    simp only [Bud.add_W, Bud.smul_W, h.field]
    rfl
  rw [h.yoke, LoftLinks.primary, w_zero, Bud.add_b] at k'
  replace k' := k'.sub (airLevel.hasDifZ .id)
  have e : (fun a => bare a - airLevel a) = miss := funext (fun _ => add_sub_cancel_right ..)
  rw [e] at k'
  rw [← h.head.sensor, k'.difZ]
  ext n
  simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, bump, airLevel]
  abel

variable [HighCellarTheory]

private theorem pack (i) :
    (Sh.L d.v).pack i - d.y.pack i = (Loft.stem i).dG (bump (d.drift i)) := by
  have g := RResid.eye_pack.hasDifZ (h.hasDif hb)
  have e := congrFun (g.uniq (h.ticket.packet.congr_line
    (Filter.Eventually.of_forall (fun _ => rfl)))) i
  change (Sh.L d.v).pack i = (Loft.stem i).dG (d.v.yoke i) + d.v.cols i at e
  have row := (h.row i).toEntry
  rw [e, h.yoke, row.changes.dG_add row.fits bump_fits,
    ← h.cols, ← h.packet, Stem.pkt]
  abel

variable [PressTheory]

/-- Exact drift cancellation. -/
theorem exact (he : d.drift = 0) : (d.y - Sh.L d.v).Pure where
  time := by rw [RResid.sub_time, h.time hb, sub_self]
  stress := by rw [RResid.sub_stress, h.stress hb, sub_self]
  sensor := by
    rw [RResid.sub_sensor, ← neg_sub, h.sensor hb, neg_neg, he]
    rfl
  pack := by
    funext i
    rw [RResid.sub_pack, Pi.sub_apply, ← neg_sub, h.pack hb, he]
    change - difZ _ _ 0 = 0
    simp

/-- Small drift only costs small residuals, even in tilt price. -/
theorem bill [PrimeLaws] (he : Price (c 61) d.drift)
    (hm : Price (c 60) ((Sh.L d.v).moment - d.y.moment)) :
    RResid.Bill (c 60) (Sh.L d.v - d.y) where
  price := by
    rw [RResid.price_iff, RResid.sub_time, RResid.sub_stress, h.time hb, h.stress hb,
      sub_self, sub_self, RResid.sub_sensor, h.sensor hb]
    refine ⟨fun i => ?_, .zero, .zero, hm, Price.neg (fun _ => (he 0).mono (by price []))⟩
    rw [RResid.sub_pack, Pi.sub_apply, h.pack hb]
    exact ((h.row i).toEntry.changes.price bump_fits (bump_price (he i))).1.mono (by price [])
  tip i := by
    rw [RResid.sub_pack, Pi.sub_apply, h.pack hb]
    exact (Stem.tilt_differential (Anchor.ready i) (Anchor.crisp i) bump_fits
      (bump_price (he i)) (bump_tilt _ _ _)).1.mono (by price [])
  tilt i := by
    rw [RResid.sub_stress, h.stress hb, sub_self]
    exact .zero

end OK

end Cast

end

section
/-! ## Unturned banks -/

variable [Request] [Design]
variable {r p : ℝ}

theorem acres_width (hr : r ∈ acres) : r ∈ Prime.widths :=
  ⟨le_trans (by unfold baseTier; price []) hr.1, hr.2⟩

variable [Block] [Loom] [Loft]

/-- Unturned packet array. -/
def plainBank (f : Bank) (i : Site) : Sheaf := i.unturn (f i)

section
variable [FitTheory] {f : Bank}

theorem price_plainBank (hf : Price p f) : Price p (plainBank f) :=
  fun i => Sheaf.price_act (hf i) _ _

variable [LoftLaws]

theorem joint_plainBank (hf : Bank.Lifts f) : Sheaf.Joint (plainBank f) Set.univ := by
  have h : Sheaf.Joint f Set.univ := hf.mono (fun _ h => h.2)
  have a := Anchor.spin_lifts.neg
  exact h.act (a.post KS3.lifts_az) (a.smul LoftLaws.wind_lifts)

end

variable [Script] [Foundry] [Palette] [Book] [Prime] [Vapor] [Ice]
variable [found : FoundryLaw] [ScriptOK] {i : Site}
include found

omit [Loft] in
theorem Site.safe (hi : i ≠ 0) : i.blend.Safe :=
  ⟨blend_good hi, Blend.Stay.at_tenth (FoundryLaw.bound i hi)⟩

variable [Through]

namespace Site

variable [paint : PaletteOK] [links : LoftLinks]
include paint links

theorem hood_eq (hi : i ≠ 0) : i.hood = i.blend.stem.can :=
  congrArg Stem.can (stem_unspin hi)

variable [FitTheory] {f : Bank}

theorem fits_plainBank (hr : r ∈ acres) (hf : Bank.Fits Loft.tray false r f)
    (hi : i ≠ 0) :
    Sheaf.Fits i.blend.stem.can false r (plainBank f i) := by
  rw [← hood_eq hi]
  exact (hf.site i).act ((LoftLinks.perfect hr i).deck.buffered (Bool.false_le _)) _ _

theorem Tape.fits_clock [PlayedAD] {z : K → Blend}
    (hz : Tape slowRate i z) (hi : Loft.tilt i ≠ 0)
    (hr : r ∈ acres) (hf : Bank.Fits Loft.tray false r f)
    (ph : Price p f) (sh : SpinSlow f)
    {x} (hx : x ∈ delta) :
    Sheaf.Fits (z x).stem.can false auxTop (i.clock (plainBank f) x) := by
  have g := PlayedAD.pane hi
  have t := ((g.bank_clock hr ph hf sh x hx).1).mono hr.2
  rw [hood_eq g.ordinary, ← hz.start] at t
  exact t.transport hz.toPath.zero.buffered (hz.good x hx).buffered (hz.toPath.matched hx).symm

end Site

end

/-! ## First correction: addressing all but moment rows -/

namespace Cast

variable [Request] [Design] [Block] [Loom] [Loft] [Book] [Prime] [Through]
variable {y : RResid} {r : ℝ} {a : Aux}

structure Opened (y : RResid) (r : ℝ) (a : Aux) : Prop where
  hr : r ∈ acres
  rhs : y.Regular r 0
  top : Top y r (-c 34) a
  mass : Prime.stem.dMass a = 0

/-- Pivot input. -/
def aim (a : Aux) (g : Sheaf) : Aux :=
  ⟨⟨0, 0, 0, a.y.W, 0, g⟩, 0, 0⟩

namespace Opened
variable (h : Opened y r a)
include h

private theorem aim_price {g} (pg : Price 0 g) : Price (-c 35) (aim a g) :=
  ⟨Bud.price_iff.mpr ⟨.zero, .zero, .zero,
    (Bud.eye_W.price h.top.price.1).mono (by price []),
    .zero, pg.mono (by price [])⟩, .zero, .zero⟩

private theorem W : EvenZ auxTop a.y.W :=
  let g := h.top.allowed.even
  ⟨g.even, g.reg.weaken h.hr.2⟩

variable [FitTheory]

private theorem pack_price : Price 0 (plainBank y.pack) :=
  price_plainBank (RResid.eye_pack.price h.rhs.price)

private theorem joint [LoftLaws] :
    Aux.Joint (fun i => aim a (plainBank y.pack i)) Set.univ :=
  ⟨⟨.const _, .const _, .const _,
    h.W.lifts.comp LiftsOn.id.snd (Set.mapsTo_univ ..),
    .const _, joint_plainBank h.rhs.pack.lifts⟩, .const _, .const _⟩

end Opened

variable [Palette] [Script] [Foundry] [Vapor] [links : LoftLinks]
include links

private theorem open_rows [LaceTheory] (hr : r ∈ acres) (hy : y.Regular r 0) :
    ∃ a, Opened y r a := by
  have fit := hy.pack.site 0
  rw [LoftLinks.tray_zero] at fit
  have ax := hy.tip 0
  rw [LoftLinks.tilt_zero, LoftLinks.wind_zero, Sheaf.tilt_zero_iff] at ax
  have w := acres_width hr
  obtain ⟨a, ha, hg, hm⟩ := LaceTheory.solve w fit ax hy.sensor hy.axial_sensor
  refine ⟨a, hr, hy, ⟨ha, ?_, hg, hm⟩, LaceTheory.mass w ha.lam ha.fits ha.slice⟩
  rw [← zero_sub]
  exact LaceTheory.cost w ha (hg.symm ▸ RResid.eye_pack.price hy.price 0)
    (hm.symm ▸ RResid.eye_sensor.price hy.price)

structure Began (y : RResid) (r : ℝ) (a : Aux) (b : Site → Aux) : Prop extends Opened y r a where
  joint : Aux.Joint b {i | i ≠ 0}
  reply {i : Site} : i ≠ 0 → i.blend.Reply (aim a (plainBank y.pack i)) (y.stress i) (b i)
  slow : Slow b

variable [Ice] [ScriptOK] [paint : PaletteOK] [found : FoundryLaw] [FitTheory]
include paint found

namespace Opened
variable (h : Opened y r a)
include h

private theorem cue {i : Site} (hi : i ≠ 0) :
    i.blend.Cue (aim a (plainBank y.pack i)) (y.stress i) where
  good := Site.blend_good hi
  fits := ⟨.zero, h.W, (Site.fits_plainBank h.hr h.rhs.pack hi).mono h.hr.2⟩
  price := h.aim_price (h.pack_price i)
  tilt := by
    change Aux.Tilt _ _ (i.blend.draw 0).wind _
    rw [← Site.tilt hi, ← Site.wind hi]
    refine ⟨Bud.Tilt.of_X (((h.rhs.tip i).turn (-i.spin)).mono (by price [])) ?_
      (still_comp h.top.allowed.axial_W), fun _ => .zero, fun _ => .zero⟩
    simp [aim, Bud.turn, Bud.act]
  stress := by
    rw [← Site.tilt hi]
    exact (h.rhs.tilt i).mono (by price [])
  w := rfl
  level := rfl
  nu := rfl
  geo := rfl
  phase := rfl

end Opened

variable [ArcTheory] [CellarTheory] [PressTheory] [HighCellarTheory]
variable [PlayLaw] [Motif.GridLaw] [PlayedAD] [LoftLaws]

private theorem Opened.begin (h : Opened y r a) : ∃ b, Began y r a b := by
  obtain ⟨b, l, rp, piv⟩ := Blend.Cue.select (U := {i | i ≠ 0}) (fun _ => h.cue)
    (Site.blend_lifts.mono (Set.subset_univ _)) (h.joint.mono (Set.subset_univ _))
    (h.rhs.stress_lifts.mono (Set.subset_univ _))
  refine ⟨b, h, l, fun {_} => rp _, ?_⟩
  intro i hi
  obtain ⟨z, hz⟩ := (Site.awake.mpr hi).tape (p := slowRate) (by price [])
  have s : Slow (plainBank y.pack) := h.rhs.spin
  have arc : Arc (fun x => aim a (i.clock (plainBank y.pack) x)) :=
    ⟨Bud.arc_iff.mpr ⟨.const _, .const _, .const _, .const _, .const _, s.arc hi⟩, .const _, .const _⟩
  refine ⟨_, hz.toPath.pivot_arc arc (h.rhs.stress.arc hi)
    (fun x hx => ⟨.zero, h.W, hz.fits_clock hi h.hr h.rhs.pack
      (RResid.eye_pack.price h.rhs.price) h.rhs.spin hx⟩)
    (fun x hx => h.aim_price ((s i hi).price (by price []) (fun _ _ _ => h.pack_price _) hx)), ?_⟩
  intro n hn hh
  beta_reduce
  rw [hz.read n hn hh, s.read hi hn hh, h.rhs.stress.read hi hn hh]
  obtain ⟨_, g⟩ := (PlayedAD.pane hi).offset hn hh
  exact (piv _ g.ordinary (by rw [← Site.tilt g.ordinary]; exact g.tilt_ne)).symm

variable [SingleTheory]

omit links [PlayLaw] [Motif.GridLaw] [PlayedAD] [LoftLaws] in
private theorem shift {b : Site → Aux} (h : Began y r a b)
    {i : Site} (hi : i ≠ 0) {k : K} (hk : Price (-c 39) k) :
    let u := b i + k • i.blend.mover
    Round y r (-c 46) a.y.W i u ∧ u.y.lam = 0 ∧ i.blend.stem.dMass u = k ∧
    i.blend.due u = (b i).y.b + difZ (level i.blend.p i.blend.t) i.blend.m 1 * k := by
  have s := Site.safe hi
  have g := s.quiet.smul hk
  have t := h.reply hi
  have m : i.blend.stem.dMass (b i) = 0 := t.dMass
  have l : (b i + k • i.blend.mover).y.lam = 0 := by simp [t.lam, aim, s.lam]
  dsimp only
  refine ⟨⟨(t.row.mono (by price [])).add (g.row.mono (by price [])), ?_, ?_, ?_, ?_⟩, l, ?_, ?_⟩
  · rw [l]; exact .zero
  · rw [Aux.add_y, Bud.add_W, g.W, add_zero, t.W]
    rfl
  · rw [t.row.pkt_add g.row.toEntry, t.pkt, g.pkt, add_zero]
    rfl
  · rw [t.row.dLoad_add g.row.toEntry, t.dLoad, g.load, add_zero]
  · rw [t.row.dMass_add g.row.toEntry, m, zero_add, s.quiet.row.dMass_smul, s.unit,
      smul_eq_mul, mul_one]
  · rw [Blend.due, t.row.due_add g.row.toEntry, s.quiet.row.due_smul, ← s.pay,
      Stem.due, m, zero_mul, add_zero, smul_eq_mul, mul_comm]

variable [LaceTheory]

private theorem drill (hr : r ∈ acres) (hy : y.Regular r 0) :
    ∃ d : Cast, d.y = y ∧ d.OK r (-c 46) ∧ d.v.lam = 0 ∧ d.drift = 0 := by
  obtain ⟨a, h⟩ := open_rows hr hy
  obtain ⟨b, h⟩ := h.begin
  let ζ (i : Site) := if i = 0 then a.y.b else (b i).y.b
  have lζ : Lifts ζ := Anchor.lifts_patch_zero h.joint.y.b fun _ hi => ite_eq_right hi
  have pζ : Price (-c 39) ζ := by
    intro i
    unfold ζ
    split
    · exact (Bud.eye_b.price h.top.price.1).mono (by price [])
    · rename_i hi
      exact Bud.eye_b.price (h.reply hi).row.price.1
  obtain ⟨w, D, lw, pw, pD, w0, sw, eq⟩ := FoundryLaw.solve lζ pζ
  let d : Cast := ⟨y, D, a, fun i => b i + w i • i.blend.mover⟩
  have ok : d.OK r (-c 46) := by
    refine ⟨hr, by price [], hy, pD.mono (by price []),
      { h.top with price := h.top.price.mono (by price []) },
      fun hi => (shift h hi (pw _)).1, ?_, ?_⟩
    · exact h.joint.add ((Blend.mover_joint (fun _ => Site.safe)
        (Site.blend_lifts.mono (Set.subset_univ _))).smul (lw.mono (Set.subset_univ _)))
    intro i hi
    have g := Site.awake.mpr hi
    have f := h.slow i hi
    have sw' : PlaysAt slowRate i w := by
      refine sw i g.ne g.depth
        ((f.map (fun x => x.y.b) (Bud.eye_b.arc f.arc.1)).congr ?_)
      exact fun _ hn hh => (ite_eq_right ((PlayedAD.pane hi).offset hn hh).2.ordinary).symm
    obtain ⟨z, hz⟩ := g.tape (p := slowRate) (by price [])
    have q : PlaysAt slowRate i (fun j => j.blend.mover) :=
      ⟨_, hz.toPath.mover_arc (Blend.Stay.at_quarter (hz.tight _ zero_mem_delta)),
        fun n hn hh => congrArg Blend.mover (hz.read n hn hh)⟩
    exact f.add (sw'.smul q)
  refine ⟨d, rfl, ok, ?_, ?_⟩
  · funext i
    rcases eq_or_ne i 0 with rfl | hi
    · exact ok.lam_zero
    rw [lam_tail hi]
    exact (shift h hi (pw _)).2.1
  have m : d.v.dotMass = w := by
    funext i
    rcases eq_or_ne i 0 with rfl | hi
    · rw [d.head_mass, w0]
      exact h.mass
    rw [ok.tail_mass hi]
    exact (shift h hi (pw _)).2.2.1
  funext i
  have q := eq i
  rcases eq_or_ne i 0 with rfl | hi
  · rw [d.head_drift, Sh.dotPot, m, LoftLinks.σ, Stem.due]
    simp only [d, h.mass, zero_mul, add_zero]
    simp only [ζ, ite_eq_left, w0, mul_zero, add_zero] at q
    rw [← q, add_sub_cancel_left, sub_self]
    rfl
  rw [ok.tail_drift hi, Sh.dotPot, m, LoftLinks.σ]
  dsimp only [d]
  rw [(shift h hi (pw _)).2.2.2, ← q, add_assoc, add_sub_cancel_left]
  simp only [ζ, ite_eq_right hi]
  exact sub_self _

theorem address [HullLaw] [RawAD] (hb : Budget) : Addresses Sh.L := by
  intro r hr y hy
  obtain ⟨d, rfl, ok, l, e⟩ := drill hr ((RResid.wallet_iff hr).mp hy)
  exact ⟨d.v, ok.wallet, l, ok.exact hb e⟩

end Cast

/-! ## Releasing radiation targets -/

open Motif

/-- Take a slice of a joint lift; helps avoid expensive defeq paths. -/
theorem lift_slice_two [Zoom] {X A Y B Z C : Type} [Reps X A] [Reps Y B] [Reps Z C]
    (f : X → Y → Z) {U : Set (X × Y)} {x : X}
    (h : LiftsOn (fun p => f p.1 p.2) U) (hx : ∀ y, (x, y) ∈ U) :
    Lifts (f x) :=
  h.comp (.pair (.const _) .id) fun y _ => hx y

variable [Request] [Design] [Block] [Loom]

namespace Blend

variable [Palette]

/-- Reference frozen mass on the route. -/
def ice [Ice] (z : Blend) : K := Ice.mass z.p z.t

/-- Budget test for a direction, at a given benchmark derivative. -/
def fee (z : Blend) (a : Aux) (g : K) : K :=
  z.due a + z.stem.dMass a * g

/-- Score using flat potential derivative at the frozen mass. -/
def score [Ice] [Vapor] (z : Blend) (a : Aux) : K :=
  z.fee a (difZ Vapor.flat z.ice 1)

end Blend

section
variable [Palette] [Script] [Foundry]

/-- Radiation variation of an unturned cell. -/
def grain (b : Site → Aux) (i : Site) : KS2 → K :=
  i.blend.stem.dRad (b i)

variable [Through] [Ice] [Vapor] [Loft]

/-- Admissible local expenditure on releasing radiation. -/
structure Coin (e : Room) (s : ℝ) (i : Site) (a : Aux) : Prop where
  quiet : i.blend.Quiet (-c 63) a
  mobile : (Loft.tray i).Mobile s a.y.lam
  cone : 0 ≤ a.y.lam ∧ (Loft.room i ≠ some e → a.y.lam = 0)
  score : Price (c 61) (i.blend.score a)

/-- A coherent release hitting a target on each copy. -/
structure Release (e : Room) (s : ℝ) (Y : K → KS2 → K) (b : Site → Aux) : Prop where
  coin {i : Site} : i ≠ 0 → Coin e s i (b i)
  stop (i : Site) : ¬ i.Awake ∨ Rim (copy i) → b i = 0
  joint : Aux.Joint b {i | i ≠ 0}
  slow : Slow b
  hit : Lifts (fun p : Site × KS2 => grain b p.1 p.2) →
    ∀ j ∈ copyZ.set, Price (c 61) (nc (fold (intraAvg (grain b) j)) - Y j)

end

/-! ### Locality in the level equation -/

section
variable [Loft] [Vapor] [Through] [Script]

omit [Vapor] [Through] [Script] in
private theorem slow_dif [PlayLaw] {v : Sh} {f : Sh → Site → K} {z : Site → K} {g : ℝ}
    (hd : HasDifZ f Loft.o v z) (hs : ∀ t : K, Price g t → Slow (f (Loft.o + t • v))) :
    Slow z := by
  have h₀ : Slow (f Loft.o) := by simpa using hs 0 .zero
  intro i hi
  refine PlayLaw.of_approx (by price []) fun p => ?_
  obtain ⟨r, hr⟩ := hd p
  let t := mon (max r g)
  refine ⟨_, Plays.smul (.const t⁻¹)
    ((hs t ((Price.mon _).mono (le_max_right _ _)) i hi).sub (h₀ i hi)), ?_⟩
  exact fun _ _ _ => ((hr t ((Price.mon _).mono (le_max_left _ _)) (mon_pos _).ne') _).sub_symm

private theorem Sh.slow_dotMass [HullLaw] [PlayedAD] [RawAD] [PlayLaw]
    {r p v} (hr : r ∈ acres) (hv : wallet r p v) : Slow v.dotMass := by
  have g := ((wallet_iff hr).mp hv).1
  refine slow_dif (RawAD.ticket hr g.fits g.price).mass (g := hullSize - p) fun t ht =>
    (Coast.wallet hr ?_).waft.mass
  rw [add_sub_cancel_left]
  simpa using hv.smul ht

end

open Vapor (radius)

private theorem steps_cash {i j : Site} (h : i.steps j ≤ radius) :
    Price (-(0.22 * Jj)) (i.steps j) :=
  (Price.mon _).of_le (Site.steps_nonneg ..) h

private theorem steps_touch {i j : Site} (h : i.steps j ≤ radius) : Site.Touch slowRate i j :=
  (steps_cash h).high (by price [])

variable [Loft] [Script]

private theorem Site.Pane.inner {i : Site} (h : i.Pane) : Site.Inner slowRate i := by
  apply Site.inner_of_le
  apply (mon_strictAnti.antitone (a := -Jj + c 69) (by price [])).trans
  rw [Site.steps_zero]
  exact le_min h.far₁ (by linarith only [h.far₂])

private theorem Site.Pane.neighbor {i j : Site} (h : i.Pane) (d : i.steps j ≤ radius) :
    Loft.tilt j ≠ 0 :=
  (h.halo ((h.inner.price_sub (steps_touch d) (steps_cash d)).mono (by price []))).tilt_ne

private theorem Site.Pane.price_neighbor [ArcTheory] [PlayLaw] {i j : Site} (h : i.Pane)
    {f : Site → K} {p : ℝ} (hp : Price p f) (hf : PlaysAt slowRate i f)
    (d : i.steps j ≤ radius) :
    Price (p + 0.03 * Jj) (f j - f i) :=
  (hf.price_touch (by price []) h.inner (fun k _ => hp k) (steps_touch d) (Site.touch_self ..)
    (by rw [Site.steps_comm]; exact steps_cash d)).mono (by price [])
variable [Foundry] [Through] [Vapor] [Palette] [Ice] [Book] [Prime]

private theorem Sh.frozen_dotPot [ArcTheory] [PlayLaw] [LoftLaws] [LoftLinks]
    [HullLaw] [RawAD] [PlayedAD] [VaporAD] [ScriptOK] [FoundryLaw] [IceLaw]
    {v r} (hr : r ∈ acres) (hv : Sh.wallet r (-c 63) v)
    (halt : ∀ i, ¬ i.Awake → v.dotMass i = 0) (i : Site) :
    Price (c 61) (v.dotPot i - v.dotMass i * difZ Vapor.flat i.blend.ice 1) := by
  have stop j (hj : ¬ Loft.tilt j ≠ 0) := halt j ((PlayedAD.zones j).not.not.mp hj)
  have g := ((wallet_iff hr).mp hv).1
  have t := (RawAD.ticket hr g.fits g.price).tangent
  have a := VaporAD.variation LoftLaws.margins t
  by_cases hi : Loft.tilt i ≠ 0
  · have pane := PlayedAD.pane hi
    have awake : i.Awake := (PlayedAD.zones i).not.mp hi
    have h := Site.blend_good pane.ordinary
    have ice : Blend.Stay i.blend.ice :=
      .at_tenth (IceLaw.bound h.admits h.road)
    have far : radius < i.steps 0 :=
      lt_of_le_of_lt (le_abs_self _) (pane.inner.lt ((Price.mon _).high (by price [])))
    refine (a.interior far ice.bound (r := 0.03 * Jj) (by price []) (by price []) ?_).mono
      (by price [])
    intro j d
    refine ⟨?_, pane.price_neighbor t.price (slow_dotMass hr hv i hi) d⟩
    have hp : Price 0 Loft.o.σ := fun k =>
      ((Loft.near (ext := false) hr).ledger.mass k).2.price
    have g := pane.price_neighbor hp (pane.mass.weaken (by price [])) d
    rw [zero_add] at g
    apply g.sub_trans
    rw [LoftLinks.σ]
    exact FoundryLaw.freeze i awake.ne awake.depth
  · rw [stop i hi, zero_mul, sub_zero]
    refine (a.locality ?_).1.mono (by price [])
    intro j d
    rw [Site.steps_comm] at d
    exact stop j fun hj => hi ((PlayedAD.pane hj).neighbor d)

/-! ### Hitting the moments -/

namespace Release

variable {e : Room} {s : ℝ} {Y : K → KS2 → K} {b : Site → Aux}
variable {y : RResid}

private def plan (y : RResid) (b : Site → Aux) : Cast := ⟨y, 0, 0, b⟩

variable (g : Release e s Y b)
include g

private theorem cast_ok [FitTheory] [LaceTheory]
    (hs : s ∈ acres) (hy : y.Regular s 0) (hp : y.Pure) :
    (plan y b).OK s (-c 63) where
  width := hs
  cost := by price []
  rhs := hy
  D := .zero
  head := by
    change Cast.Top y _ _ 0
    refine ⟨⟨rfl, rfl, .zero, fun _ => Sheaf.act_zero .., .zero,
      fun _ _ => rfl, LaceTheory.slice_zero, fun _ _ _ => rfl, fun _ _ => rfl⟩, .zero, ?_, ?_⟩
    · rw [Stem.pkt_zero, hp.pack]
      rfl
    · rw [hp.sensor]
      exact difZ_dir_zero miss _
  tail {i} hi := by
    have h := g.coin hi
    refine ⟨h.quiet.row, h.mobile, h.quiet.W, ?_, ?_⟩ <;> dsimp only [plan]
    · rw [h.quiet.pkt, hp.pack]
      exact (Sheaf.act_zero ..).symm
    · rw [h.quiet.load, hp.stress]
      rfl
  joint := g.joint
  slow := g.slow

omit [Book] [Prime] in
private theorem rotated [PlayedAD] [RawAD] [GridLaw] {v : Sh}
    (hs : s ∈ acres) (hv : v.Regular s (-c 63))
    (rot : ∀ i n, v.dotρ i (KS2.rotate (KS3.az i.spin) n) = grain b i n)
    (j : K) (hj : j ∈ copyZ.set) :
    Price (c 61) (intraAvgNC v.dotρ j - Y j) := by
  have l := (RawAD.ticket hs hv.fits hv.price).lifts
  have lf : Lifts (fun p : Site × KS2 => grain b p.1 p.2) := by
    simp only [← rot]
    exact l.comp (LiftsOn.id.fst.pair
      ((((LiftsOn.id.fst.post Anchor.spin_lifts).post KS3.lifts_az).pair LiftsOn.id.snd).post
        KS2.lifts_rotate)) (Set.mapsTo_univ ..)
  have avg : Lifts (intraAvg v.dotρ j) :=
    lift_slice_two _ (GridLaw.lifts_intra l) fun _ => ⟨hj, trivial⟩
  have axial := PlayedAD.copy_dot hs hv hj
  have eq (i : Site) : fold (v.dotρ i) = fold (grain b i) := by
    have lfi : Lifts (grain b i) := lift_slice_two _ lf fun _ => trivial
    rw [← GridLaw.fold_turn lfi i.int]
    congr 1
    ext n
    rw [← rot, ← KS2.rotate_mul]
    simp only [Site.spin, mul_inv_cancel, KS2.rotate_one]
  have h := g.hit lf j hj
  rw [← GridLaw.unfold_axial axial, ← GridLaw.nc_intra l hj, GridLaw.fold_nc avg,
    GridLaw.fold_intra l hj]
  rw [GridLaw.fold_intra lf hj] at h
  simpa only [← eq] using h

open Cast

/-- A coherent release produces a solution for the transfer subproblem. -/
theorem repair [ArcTheory] [PlayLaw] [GridLaw] [ScriptOK] [FitTheory] [PaletteOK]
    [PrimeLaws] [LaceTheory] [LoftLinks] [LoftLaws] [FoundryLaw] [IceLaw]
    [CellarTheory] [HighCellarTheory] [PressTheory]
    [VaporAD] [HullLaw] [RawAD] [PlayedAD] (hb : Budget)
    {r : ℝ} (hs : s ∈ acres) (hy : y.Regular s 0) (hp : y.Pure)
    (hg : Gather r y.moment Y) :
    ∃ v ∈ Sh.cone e, Sh.wallet s (-c 69) v ∧ RResid.Bill (c 60) (Sh.L v - y) := by
  let d := plan y b
  have h : d.OK s (-c 63) := g.cast_ok hs hy hp
  refine ⟨d.v, fun i => ?_, h.wallet.mono (by price []), ?_⟩
  · rcases eq_or_ne i 0 with rfl | hi
    · rw [h.lam_zero]; exact ⟨le_rfl, fun _ => rfl⟩
    rw [lam_tail hi]
    exact (g.coin hi).cone
  have z : d.w 0 = 0 := w_zero
  have bz : b 0 = 0 := g.stop _ (.inl fun hw => hw.ne rfl)
  have rad (i n) : d.v.dotρ i (KS2.rotate (KS3.az i.spin) n) = grain b i n := by
    rcases eq_or_ne i 0 with rfl | hi
    · rw [grain, bz, Stem.dRad_zero, Cast.rad, z, Stem.dRad_zero]
      rfl
    exact h.tail_rad hi n
  have rim i (hi : i = 0 ∨ Rim (copy i)) : d.v.X i = 0 ∧ d.v.lam i = 0 := by
    simp only [v]
    rcases eq_or_ne i 0 with rfl | hi'
    · rw [z]
      exact ⟨rfl, rfl⟩
    have : d.tail i = 0 := g.stop _ (.inr (hi.resolve_left hi'))
    rw [w_tail hi', this]
    exact ⟨Sheaf.act_zero .., rfl⟩
  have moment := (hg.hit hs h.fits h.price (g.rotated hs h.regular rad)).2 rim
  rw [← h.moment hb] at moment
  refine h.bill hb (fun i => ?_) (moment.mono (by price []))
  have bm : d.v.dotMass 0 = 0 := by rw [mass, z, Stem.dMass_zero]
  have halt j (hj : ¬ j.Awake) : d.v.dotMass j = 0 := by
    rcases eq_or_ne j 0 with rfl | hj'
    · exact bm
    have : d.tail j = 0 := g.stop j (.inl hj)
    rw [h.tail_mass hj', this, Stem.dMass_zero]
  have p := Sh.frozen_dotPot hs h.wallet halt i
  have D : d.D = 0 := rfl
  rcases eq_or_ne i 0 with rfl | hi
  · rw [bm, zero_mul, sub_zero] at p
    rw [drift, D, z, Stem.due_zero, sub_zero, zero_sub]
    exact p.neg
  have score : Price (c 61) (i.blend.score (d.tail i)) := (g.coin hi).score
  rw [Blend.score, Blend.fee, ← h.tail_mass hi] at score
  replace p := p.add score
  rw [add_comm (Blend.due _ _), ← add_assoc, sub_add_cancel] at p
  rw [h.tail_drift hi, D, sub_sub, zero_sub]
  exact p.neg

end Release

/-- Admissible targets on motif copies. -/
structure DropGoal (r : ℝ) (Y : K → KS2 → K) : Prop where
  lifts : LiftsOn (fun p : K × KS2 => Y p.1 p.2) {p | p.1 ∈ copyZ.set}
  price {j} : j ∈ copyZ.set → Price (-10) (Y j)
  even {j} : j ∈ copyZ.set → EvenZ0 r (Y j)
  axial {j} : j ∈ copyZ.set → KS2.Axial (Y j)
  rim {j} : j ∈ copyZ.set → Rim j → Y j = 0

/-- Remaining subproblem. -/
def Delivers : Prop :=
  ∀ (e : Room) (r s), e.lo ≤ r → r < s → s ≤ e.hi →
    ∀ Y, DropGoal r Y → ∃ b, Release e s Y b

theorem transfers_of_delivers [ArcTheory] [PlayLaw] [GridLaw] [ScriptOK] [FitTheory] [PaletteOK]
    [PrimeLaws] [LaceTheory] [LoftLinks] [LoftLaws] [FoundryLaw] [IceLaw]
    [CellarTheory] [HighCellarTheory] [PressTheory]
    [VaporAD] [HullLaw] [RawAD] [PlayedAD] [GatherLaw]
    (hb : Cast.Budget) (hd : Delivers) :
    Transfers Sh.L := by
  intro e r s hr hrs hs y hy hp
  have hr' := e.aisle ⟨hr, hrs.le.trans hs⟩
  have hs' := e.aisle ⟨hr.trans hrs.le, hs⟩
  have g := (RResid.wallet_iff hr').mp hy
  obtain ⟨Y, k⟩ := GatherLaw.gather hr' g.moment (RResid.eye_moment.price g.price)
  obtain ⟨_, h⟩ := hd e r s hr hrs hs Y
    ⟨k.lifts, k.price, k.evenZ, fun hj => k.axial hj g.axial_moment, k.rim⟩
  exact h.repair hb hs' (g.weaken hr' hs' hrs.le) hp k

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
