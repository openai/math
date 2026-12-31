module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeSpinFar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeSong
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Motif.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeBeamAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KS3.WaveMachineMainAzimuth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeMist
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveLatticeLockSteps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeColumns
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeClosure
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Station synthesis advance

Reflecting proof; see ADS `isynth`, `iprice`.

* Sail: `RawAD` (estimating the chart, unweighted)
* Wakes: `PlayedAD` (with slowness)
* Advance: `LeadingAdvance` (advance for station inversion)
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open ZoomCalc

-- Allow the same contracts throughout each group of estimates.

set_option linter.unusedSectionVars false

section Sail

/-!
# The unweighted estimates

Reflecting proof; cf. `ADS`, station synthesis and the variable estimates.
Here we prove `RawAD`.

* `Tack`, `Breeze`: the geometric quantities, in the presence of a
  viable gas input and mass control.
* On fitted inputs we have energy, bandwidth preservation, arc and
  joint-lift results for density; a price estimate for masses gives
  the `Tack` conditions.
* The through-field identities in the ledger are the bookkeeping
  for the split terms; the gas equations enter here.
* Linearization uses paths in the appropriate wallets/balls. In
  particular the *calm* variations provide the linearized local
  level used in the leading packet residual.
-/

variable [Request] [Design] [Block] [Loom] [Loft] [LoftLaws]

namespace Sh

theorem axis_price : Price 0 axisZ := by
  intro i
  rw [axisZ, Pi.single_apply]
  split
  · exact .one
  · exact .zero

/-! ## Into the gas lattice -/

namespace Near

variable {e : Bool} {r : ℝ} {x : Sh} (hx : x.Near e r)
include hx

theorem loose : Price (-c 40) x := by
  rw [← sub_add_cancel x Loft.o]
  exact (hx.small.mono (by price [])).add LoftLaws.regular.price

theorem pD : Price 0 x.D := by
  rw [← sub_add_cancel x.D Loft.o.D]
  exact ((eye_D.price hx.small).mono (by price [])).add LoftLaws.D

theorem pf : Price apron x.f := by
  simpa only [eye_f, sub_f, LoftLaws.f, sub_zero] using eye_f.price hx.small

theorem plam : Price apron x.lam := by
  simpa only [eye_lam, sub_lam, LoftLaws.lam, sub_zero] using eye_lam.price hx.small

theorem calmer : x.calm.Near e r := by
  refine ⟨hx.tier, { hx.fits with f := .const _ }, ?_⟩
  obtain ⟨a,b,c',d,_,g⟩ := price_iff.mp hx.small
  refine price_iff.mpr ⟨a,b,c',d,?_,g⟩
  rw [sub_f, LoftLaws.f, sub_zero]
  exact .zero

end Near

/-- Basic condition on the resulting masses. -/
structure Tack (e : Bool) (r : ℝ) (x : Sh) : Prop extends Near e r x where
  lifts : Lifts x.σ
  hd : Price 100 (x.σ - Loft.o.σ)

variable [Vapor] [VaporLaw] [SiteTheory] [GenericTheory] [IntegrationTheory] [ArcTheory]

/-! ## Geometry -/

namespace Tack

variable {e : Bool} {r : ℝ} {x : Sh} (hx : x.Tack e r)
include hx

theorem highMass : High 0 (x.σ - Loft.o.σ) := hx.hd.high (by norm_num)

theorem weights : Vapor.Weights x.σ :=
  LoftLaws.margins.weigh hx.lifts hx.highMass

theorem input : Vapor.Input x.σ x.f :=
  ⟨hx.weights, hx.fits.f, hx.toNear.pf.mono (by price [])⟩

theorem pb : Price 0 x.b :=
  fun i => (hx.toNear.pD.sub (hx.input.pot_price i)).sub (by
    simpa only [add_zero] using (hx.weights.price i).price.mul (LoftLaws.H_price i))

theorem lb : Lifts x.b :=
  .sub (.sub (.const _) hx.input.output.pot_lifts) (hx.lifts.mul LoftLaws.H_lifts)

theorem spacing : ExactPrice Jj x.Δ := hx.weights.spacing_price

theorem spacing_pos : 0 < x.Δ := hx.weights.spacing_pos

theorem upos (i : Site) : 0 < x.u i :=
  mul_pos (mul_pos hx.spacing_pos (mon_pos _)) (LoftLaws.beta_pos i)

theorem primary : ExactPrice (Bb + Jj) (x.u 0) := by
  rw [u, LoftLaws.beta_zero, show Bb + Jj = Jj + Vv + (Bb - Vv) by ring]
  exact (hx.spacing.mul (.mon _)).mul (.mon _)

theorem ordinary {i : Site} (hi : i ≠ 0) :
    Price (-(Vv + 2 * Jj)) (x.u i)⁻¹ := by
  rw [u, mul_inv]
  exact ((hx.spacing.mul (.mon _)).inv.price.mul (LoftLaws.beta_inv hi)).mono
    (by price [])

theorem lower (i : Site) : Price (-(c 111 : ℝ) / 2) (x.u i)⁻¹ := by
  rcases eq_or_ne i 0 with rfl | hi
  · exact hx.primary.inv.price.mono (by price [])
  · exact (hx.ordinary hi).mono (by price [])

theorem scales : Price Vv x.u :=
  fun i =>
    ((hx.spacing.price.mul (.mon _)).mul (LoftLaws.beta_price i)).mono (by price [])

theorem lu : Lifts x.u :=
  .mul (.const _) LoftLaws.beta_lifts

theorem frequencies : Lifts x.freqs :=
  (hx.lu.inv (fun _ _ => (hx.upos _).ne')).smul hx.fits.nu

theorem reg : x.grid.Reg (c 111) :=
  let h := hx.input.output.dial
  ⟨h.lifts, hx.lu, h.price, (hx.upos · |>.le), hx.scales.mono (by price []),
    fun i => (hx.lower i).mono (by price []),
    fun _ _ hij =>
      let a := h.apart hij
      ⟨a.ne_zero, a.inv.mono (by price [])⟩⟩

theorem rate_price : ExactPrice (-(Vv + Jj)) x.rate := by
  rw [add_comm]
  exact (hx.spacing.mul (.mon _)).inv

theorem scale_price : ExactPrice Ar x.scale := by
  have hp := Loom.N_price.mul hx.spacing
  rw [neg_add_cancel] at hp
  exact sub_zero Ar ▸ (show ExactPrice (Ar - 0) x.scale from (ExactPrice.mon Ar).div hp)

theorem offset : Price 0 (x.d0 - const0 * Vapor.mass x.σ) := by
  rw [d0, sub_right_comm, add_sub_cancel_right]
  exact hx.toNear.pD.sub hx.weights.adjust_price

theorem d_price : ExactPrice (-Jj) x.d0 := by
  have hg := exactPrice_const0.mul hx.weights.mass_price
  rw [zero_add] at hg
  simpa only [add_sub_cancel] using hg.add (hx.offset.high (by price []))

theorem speed_price : Price (-c 111) x.speed := by
  refine Speed.price_iff.mpr ⟨hx.d_price.price.mono (by price []),
    (hx.rate_price.price.smul axis_price).mono (by price []), ?_⟩
  change Price _ x.phases.val
  rw [phases_of_lifts _ hx.frequencies]
  exact fun i => ((hx.lower i).smul (eye_nu.price hx.toNear.loose i)).mono (by price [])

theorem close {y : Sh} (hy : y.Tack e r) : Vapor.Close 100 x.σ x.f y.σ y.f :=
  LoftLaws.margins.close hx.input hx.highMass hy.input (by norm_num)
    (hy.hd.sub_trans hx.hd.sub_symm)
    ((hy.toNear.pf.sub hx.toNear.pf).mono (by price []))

end Tack

/-! ## Geometry of motions -/

structure Breeze (e : Bool) (r : ℝ) (x : K → Sh) : Prop where
  arc : Arc x
  tack {t} : t ∈ delta → Tack e r (x t)
  mass : Arc (fun t => (x t).σ)

namespace Breeze

variable {e : Bool} {r : ℝ} {x : K → Sh} (h : Breeze e r x)
include h

theorem spacing : Arc (fun t => (x t).Δ) :=
  Vapor.arc_spacing h.mass (fun _ ht => (h.tack ht).weights)

theorem gas : Arc (fun t => (x t).q) ∧ Arc (fun t => (x t).gap) ∧ Arc (fun t => (x t).pot) :=
  VaporLaw.arc (fun _ ht => (h.tack ht).input) h.mass (eye_f.arc h.arc)

theorem b_arc : Arc (fun t => (x t).b) :=
  fun i => ((eye_D.arc h.arc).sub (h.gas.2.2 i)).sub ((h.mass i).mul (.const _))

theorem gapArc : Grid.GapArc (fun t => (x t).grid) where
  arc := Grid.arc_iff.mpr
    ⟨h.gas.1, fun _ => (h.spacing.mul (.const _)).mul (.const _)⟩
  zero_iff ht i := iff_of_false ((h.tack ht).upos i).ne' ((h.tack zero_mem_delta).upos i).ne'
  rel_u {t} ht i := by
    have h0 := h.tack zero_mem_delta
    change Price 20 (((x t).u i - (x 0).u i) / (x 0).u i)
    rw [u, u, ← sub_mul, ← sub_mul, mul_div_mul_right _ _ (LoftLaws.beta_pos i).ne',
      mul_div_mul_right _ _ (mon_pos _).ne']
    exact ((h0.close (h.tack ht)).spacing.div h0.spacing.low).mono (by price [])
  rel_q ht i j _ _ := by
    rcases eq_or_ne i j with rfl | hij
    · simp only [sub_self, zero_div]; exact .zero
    · exact (((h.tack zero_mem_delta).close (h.tack ht)).relative hij).mono (by norm_num)

theorem rate_arc : Arc (fun t => (x t).rate) :=
  (h.spacing.mul (.const _)).inv
    (fun _ ht => ((h.tack ht).spacing.mul (.mon _)).price)
    ((h.tack zero_mem_delta).spacing.mul (.mon _)).low

theorem scale_arc : Arc (fun t => (x t).scale) :=
  .div (.const _) (.mul (.const _) h.spacing)
    (fun _ ht => (Loom.N_price.mul (h.tack ht).spacing).price)
    (Loom.N_price.mul (h.tack zero_mem_delta).spacing).low

theorem speed_arc : Arc (fun t => (x t).speed) := by
  have hd := fun t ht => (h.tack (t := t) ht).weights
  refine Speed.arc_iff.mpr
    ⟨((eye_D.arc h.arc).add (.mul (.const _) (Vapor.arc_mass h.mass hd))).sub
      (Vapor.arc_adjust h.mass hd),
     h.rate_arc.smul (.const _),
     Phase.arc_iff.mpr ?_⟩
  intro i
  have hi : Arc (fun t => ((x t).rate * (Loft.beta i)⁻¹) • (x t).nu i) :=
    (h.rate_arc.mul (.const _)).smul (eye_nu.arc h.arc i)
  apply hi.congr
  intro t ht
  change _ = (x t).phases.val i
  rw [phases_of_lifts _ (h.tack ht).frequencies, freqs, u, mul_inv]
  rfl

end Breeze

/-! ## Energy and bandwidth -/

abbrev wing (e : Bool) (i : Site) := e && decide (i = 0)

theorem wing_le (e : Bool) (i : Site) : wing e i ≤ decide (i = 0) := by
  cases e <;> simp [wing]

theorem deck {r : ℝ} (hr : r ∈ acres) (i : Site) :
    DeckOK (Loft.tray i) (decide (i = 0)) r where
  tier := acres_tier hr
  valid := { LoftLaws.valid i with fits := (LoftLaws.valid i).fits.mono (by price []) }
  drop := (LoftLaws.drop i).mono hr.1
  nosat h := of_decide_eq_true h ▸ LoftLaws.primary

theorem lift_bank {X : Bank} : Sheaf.Joint X Set.univ ↔ Bank.Lifts X := by
  simp only [Sheaf.Joint, Set.mem_univ, true_and]

variable [Through] [FitTheory] [SingleTheory]

namespace Fits

variable {e : Bool} {r : ℝ} (hr : r ∈ acres) {x : Sh} (hf : x.Fits e r)
include hr hf

theorem uncurved (i : Site) : Sheaf.Plain (x.X i) :=
  (hf.X.site i).plain (LoftLaws.buffered hr _ _)

theorem even_ρ (i : Site) : EvenZ r (x.ρ i) :=
  (SingleTheory.moments.fits ((deck hr i).housed (wing_le e i)) (fun h => (hf.mobile i h).2)
    (hf.X.site i)).first

theorem energy (i : Site) : integralZ kProb2 (x.ρ i) = x.σ i :=
  (SingleTheory.moments.mass_eq _ (hf.uncurved hr i)).symm

theorem lift_ρ : Lifts (fun z : Site × KS2 => x.ρ z.1 z.2) :=
  (SingleTheory.moments.joint (fun i _ => hf.uncurved hr i) hf.lam
    (lift_bank.mpr hf.X.lifts)).fst

theorem lift_mass : Lifts x.σ :=
  SingleTheory.moments.mass_joint (fun i _ => hf.uncurved hr i) hf.lam
    (lift_bank.mpr hf.X.lifts)

theorem density_price (hp : Price (-c 40) x) : Price (-c 41) x.ρ :=
  fun i n => ((SingleTheory.moments.price (hf.uncurved hr i) (by price [])
    (eye_lam.price hp i) (eye_X.price hp i) n).1).mono (by price [])

theorem mass_price (hp : Price (-c 40) x) : Price (-apron / 2) x.σ :=
  fun i => (SingleTheory.moments.mass_price (hf.uncurved hr i) (by price [])
    (eye_lam.price hp i) (eye_X.price hp i)).mono (by price [])

end Fits

open Engine

variable [HullLaw]
variable {e : Bool} {r : ℝ}

theorem mass_arc (hr : r ∈ acres) {x : K → Sh}
    (hf : ∀ t ∈ delta, Fits e r (x t)) (ha : Arc x) :
    Arc (fun t => (x t).σ) :=
  fun i => SingleTheory.moments.mass_arc (fun _ h => (hf _ h).uncurved hr i)
    (eye_lam.arc ha i) (eye_X.arc ha i)

theorem density_arc (hr : r ∈ acres) {x : K → Sh}
    (hf : ∀ t ∈ delta, Fits e r (x t)) (ha : Arc x) :
    Arc (fun t => (x t).ρ) :=
  fun i n => (SingleTheory.moments.arc (fun _ h => (hf _ h).uncurved hr i)
    (eye_lam.arc ha i) (eye_X.arc ha i) n).1

theorem Near.mass_lip {x : Sh} (hx : x.Near e r) {p : ℝ} (hp : Price p (x - Loft.o)) :
    Price (-apron / 2 + (p - (-c 40))) (x.σ - Loft.o.σ) := by
  let w := fitsWallet e r
  have hm {y} : y ∈ w.ball (-c 40) 0 ↔ Fits e r y ∧ Price (-c 40) y := by
    change w _ (y - 0) ↔ _
    rw [sub_zero]
    exact fitsWallet_iff hx.tier
  have h : OnBall w (.cash _) (-c 40) (-apron / 2) σ 0 := by
    apply OnBall.of_bound
    · exact fun _ ha hf => mass_arc hx.tier (fun _ ht => (hm.mp (hf ht)).1) ha
    · exact fun _ hy => (hm.mp hy).1.mass_price hx.tier (hm.mp hy).2
  have ho : Near e r Loft.o := Loft.near hx.tier
  exact (h.lip (hm.mpr ⟨hx.fits, hx.loose⟩) (hm.mpr ⟨ho.fits, ho.loose⟩)
    ((fitsWallet_iff hx.tier).mpr ⟨hx.fits.sub ho.fits hx.tier, hp⟩)).price

theorem Near.tack {x : Sh} (hx : x.Near e r) : Tack e r x :=
  ⟨hx, hx.fits.lift_mass hx.tier, (hx.mass_lip hx.small).mono (by price [])⟩

theorem Near.rays {x : Sh} (hx : x.Near e r) : MomentVec.Rays r (-c 41) x.ρ :=
  ⟨hx.fits.even_ρ hx.tier, hx.fits.density_price hx.tier hx.loose,
    hx.fits.lift_ρ hx.tier⟩

structure Route (e : Bool) (r : ℝ) (x : K → Sh) : Prop where
  arc : Arc x
  near {t} : t ∈ delta → Near e r (x t)

namespace Route
variable {x : K → Sh} (h : Route e r x)
include h

theorem tier : r ∈ acres := (h.near zero_mem_delta).tier

theorem breeze : Breeze e r x :=
  ⟨h.arc, fun ht => (h.near ht).tack,
    mass_arc h.tier (fun _ ht => (h.near ht).fits) h.arc⟩

theorem arc_ρ : Arc (fun t => (x t).ρ) :=
  density_arc h.tier (fun _ ht => (h.near ht).fits) h.arc

theorem calmer : Route e r (fun t => (x t).calm) := by
  obtain ⟨a,b,c',d,_,g⟩ := arc_iff.mp h.arc
  exact ⟨arc_iff.mpr ⟨a,b,c',d,.const _,g⟩, fun ht => (h.near ht).calmer⟩

end Route

/-! ## Cells -/

theorem Fits.bud {x : Sh} (hf : x.Fits e r) (w : K) (i : Site) :
    (x.bud w i).Fits (Loft.tray i) (wing e i) r :=
  ⟨hf.mobile i, hf.W.toEvenZ, hf.X.site i⟩

theorem Fits.lift_W {x : Sh} (hf : x.Fits e r) :
    Lifts (fun z : Site × KS2 => x.W z.2) :=
  hf.W.toEvenZ.lifts.comp LiftsOn.id.snd (Set.mapsTo_univ ..)

open Mem
variable [CellarTheory]

theorem roof (hr : r ∈ acres) (e : Bool) (i : Site) :
    Bud.Sky (Loft.tray i) (wing e i) r :=
  CellarTheory.sky (deck hr i) (wing_le e i)

abbrev box (x : Sh) (i : Site) := x.bud (Loft.beta i) i

namespace Near
variable {x : Sh} (hx : x.Near e r)
include hx

theorem box_price (i : Site) : Price (-c 42) (x.box i) := by
  apply Price.mono _ (show -(c 42 : ℝ) ≤ -c 40 by price [])
  exact Bud.price_iff.mpr ⟨eye_lam.price hx.loose i, (hx.tack.pb i).mono (by price []),
    ((LoftLaws.beta_price i).smul axis_price).mono (by rw [add_zero]),
    eye_W.price hx.loose, eye_nu.price hx.loose i, eye_X.price hx.loose i⟩

theorem box_air (i : Site) : (x.box i).Air :=
  ⟨_,_,_,_,deck hx.tier i, wing_le e i, hx.fits.bud _ i⟩

theorem box_joint : Bud.Joint x.box Set.univ :=
  ⟨hx.fits.lam, hx.tack.lb, LoftLaws.beta_lifts.smul (.const _),
    hx.fits.lift_W, hx.fits.nu, lift_bank.mpr hx.fits.X.lifts⟩

theorem box_image (i : Site) :
    Price (-c 43) ((x.box i).G, (x.box i).pot, (x.box i).stress) :=
  ((CellarTheory.solo (hx.box_air i)).price (hx.box_price i) (by price [])).mono (by price [])

theorem box_fits : Bank.Fits Loft.tray e r (fun i => (x.box i).G) :=
  ⟨fun i => (roof hx.tier e i).G (hx.fits.bud _ i),
    lift_bank.mp (CellarTheory.joint (fun _ _ => hx.box_air _) hx.box_joint
      (fun _ _ => hx.box_price _)).1⟩

end Near

namespace Route
variable {x : K → Sh} (h : Route e r x)
include h

theorem arc_box (i : Site) : Arc (fun t => (x t).box i) :=
  Bud.arc_iff.mpr ⟨eye_lam.arc h.arc i, h.breeze.b_arc i, .const _,
    eye_W.arc h.arc, eye_nu.arc h.arc i, eye_X.arc h.arc i⟩

theorem arc_image (i : Site) :
    Arc (fun t => ((x t).box i).G) ∧ Arc (fun t => ((x t).box i).pot) :=
  let ⟨a,b,_⟩ := (roof h.tier e i).arc
    (fun _ ht => (h.near ht).fits.bud _ i) (h.arc_box i)
    (fun _ ht => (h.near ht).box_price i)
  ⟨a,b⟩

end Route

theorem Safe.pot_bound {x : Sh} (hx : x.Safe e r) :
    Price (hullSize - c 47) (fun i => (x.box i).pot - (Loft.o.bulb i).pot) := by
  have hc : Loft.o.calm = Loft.o := by
    rw [calm, ← LoftLaws.f]
  simp only [bulb, hc]
  intro i
  exact (hx.near.lip (Loft.near hx.tier) hx.small (fun x => (x.box i).pot)
    (fun _ ha hf => ((show Route e r _ from ⟨ha, fun ht => hf ht⟩).arc_image i).2)
    (fun _ h => (h.box_image i).2.1)).mono (by price [])

theorem bud_speed (x : Sh) {i : Site} (hi : Sheaf.Plain (x.X i)) (w v : K) :
    (x.bud w i).G - (x.bud v i).G =
      -Sheaf.detune ((w-v) • axisZ) 0 (x.X i) := by
  have h := SingleTheory.tunes.add ((w-v) • axisZ) (v • axisZ) 0 (x.nu i) hi
  rw [← add_smul, sub_add_cancel, zero_add] at h
  rw [eq_sub_iff_add_eq.mpr h.symm]
  funext u
  rw [Pi.sub_apply, Bud.G, Bud.G, sub_sub _ _ (_ • _), sub_sub _ _ (_ • _),
    Pi.neg_apply, Pi.sub_apply]
  have hp : (x.bud w i).pot = (x.bud v i).pot := rfl
  rw [hp]
  exact (sub_sub_sub_cancel_left ..).trans (neg_sub ..).symm

theorem Near.rate_shift {x : Sh} (hx : x.Near e r) {p : ℝ} {ω : K} (i : Site)
    (hp : Price p (ω - 1)) :
    Price (p - c 49) ((x.bud (ω * Loft.beta i) i).G - (x.bud (Loft.beta i) i).G) := by
  have hi := hx.fits.uncurved hx.tier i
  rw [bud_speed x hi, ← sub_one_mul]
  exact (SingleTheory.tunes.price hi ((hp.mul (LoftLaws.beta_price i)).smul axis_price)
    .zero (eye_X.price hx.loose i)).neg.mono (by price [])

/-! ## Moments -/

theorem Near.out {x : Sh} (hx : x.Near e r) : Vapor.Output x.σ x.f :=
  hx.tack.input.output

theorem Near.dial {x : Sh} (hx : x.Near e r) : Dial x.q :=
  hx.out.dial

theorem Route.q_close {x : K → Sh} (h : Route e r x) {t} (ht : t ∈ delta) :
    Price 100 ((x t).q - (x 0).q) :=
  ((h.near zero_mem_delta).tack.close (h.near ht).tack).q

section
variable [Wish] [MomentLaw]

theorem Near.samples {x : Sh} (hx : x.Near e r) :
    MomentVec.OK r x.moment ∧ Price (-c 41) x.moment :=
  MomentLaw.samples (acres_tier hx.tier) hx.rays hx.dial

theorem Near.sample_calm {x : Sh} (hx : x.Near e r) :
    Price (Ar / 4) (x.moment - x.calm.moment) :=
  (MomentLaw.samples_lip (acres_tier hx.tier) hx.rays hx.dial hx.calmer.dial
    hx.out.calm.2.2).mono (by price [])

theorem Route.travel {x : K → Sh} (h : Route e r x) : Travel x :=
  let b := h.breeze
  ⟨b.mass, h.arc_ρ, b.spacing, b.gas.2.2, b.gas.2.1, b.gapArc, b.speed_arc,
    b.rate_arc, b.scale_arc, h.calmer.arc_box, fun i =>
      (h.calmer.arc_image i).1.gadd (arc_cols h.arc i),
    MomentLaw.samples_arc (acres_tier h.tier) (fun _ ht => (h.near ht).rays)
      (fun _ ht => (h.near ht).dial) h.arc_ρ b.gas.1
      (fun _ ht => (h.q_close ht).mono (by norm_num))⟩

end

/-! ## Through fields -/

section
variable {M : K → (KS2 → K) → KS2 → K} (hm : Through.SmoothOp M)

def wind (M : K → (KS2 → K) → KS2 → K) (x : Sh) (i j : Site) : KS2 → K :=
  M (x.q i - x.q j) (x.ρ j)

namespace Near
variable {x : Sh} (hx : x.Near e r)
include hx

theorem reg (i : Site) : RegularZ r (x.ρ i) Set.univ := (hx.rays.evenZ i).reg

theorem nonneg : 0 ≤ r := by price [(acres_tier hx.tier).1]

include hm

theorem wind_lifts :
    Lifts (fun z : (Site × Site) × KS2 => x.wind M z.1.1 z.1.2 z.2) := by
  rw [Lifts, ← Set.univ_prod_univ]
  refine hm.lifts (τ := fun z : Site × Site => x.q z.1 - x.q z.2)
    (ρ := fun z => x.ρ z.2) ?_ (fun _ _ => hx.reg _) ?_
  · exact (hx.dial.lifts.comp LiftsOn.id.fst (Set.mapsTo_univ ..)).sub
      (hx.dial.lifts.comp LiftsOn.id.snd (Set.mapsTo_univ ..))
  · exact hx.rays.lifts.comp (.pair LiftsOn.id.fst.snd LiftsOn.id.snd) (Set.mapsTo_univ ..)

theorem wind_site (i : Site) (n : KS2) :
    Lifts (fun j => x.wind M i j n) :=
  (hx.wind_lifts hm).comp (.pair (.pair (.const i) .id) (.const n)) (Set.mapsTo_univ ..)

theorem wind_field : Anemone r (fun i n => ∫ᶻ j, x.wind M i j n ∂siteZ) where
  lifts := LiftsOn.integralZ_finite ((hx.wind_lifts hm).comp
    (.pair (.pair LiftsOn.id.fst.fst LiftsOn.id.snd) LiftsOn.id.fst.snd) (Set.mapsTo_univ ..))
  evenZ i := by
    have h (j) : EvenZ r (x.wind M i j) := (hm.good _).evenZ hx.nonneg (hx.reg _)
    constructor
    · intro n
      exact congrArg (integralZ siteZ) (funext fun j => (h j).even n)
    · exact regularZ_integralZ_finite ((hx.wind_lifts hm).comp
        (.pair (.pair (.const i) LiftsOn.id.snd) LiftsOn.id.fst) (Set.mapsTo_univ ..))
        (fun _ hn j _ => (h j).reg.hol _ hn)
  price i n :=
    (price_siteZ (hx.wind_site hm i n) (fun j => hm.price hx.nonneg _ (hx.reg j)
      (hx.rays.price j) n)).mono (by price [(acres_tier hx.tier).2])

end Near

namespace Route
variable {x : K → Sh} (h : Route e r x)
include h hm

theorem wind_arc (i j : Site) : Arc (fun t => (x t).wind M i j) := by
  refine hm.arc (h.near zero_mem_delta).nonneg
    ((h.breeze.gas.1 i).sub (h.breeze.gas.1 j)) ?_ (h.arc_ρ j) (fun _ ht => (h.near ht).reg j)
    (fun _ ht => (h.near ht).rays.price j)
  intro t ht
  rw [sub_sub_sub_comm]
  exact ((h.q_close ht i).sub (h.q_close ht j)).mono (by price [(acres_tier h.tier).2])

theorem wind_currents (i : Site) (n : KS2) :
    Arc (fun t => ∫ᶻ j, (x t).wind M i j n ∂siteZ) :=
  arc_integralZ_finite (fun j _ => h.wind_arc hm i j n)
    (fun _ ht => ((h.near ht).wind_site hm i n).mono (Set.subset_univ _))

end Route

end

namespace Anemone
variable {g : KS2 → K} {f f' : Site → KS2 → K}

theorem add (hf : Anemone r f) (hf' : Anemone r f') : Anemone r (f + f') :=
  ⟨fun i => (hf.evenZ i).add (hf'.evenZ i), hf.price.add hf'.price, hf.lifts.add hf'.lifts⟩

theorem sub (hf : Anemone r f) (hf' : Anemone r f') : Anemone r (f - f') :=
  ⟨fun i => (hf.evenZ i).sub (hf'.evenZ i), hf.price.sub hf'.price, hf.lifts.sub hf'.lifts⟩

theorem wave {a : Site → K} (hg : EvenZ r g) (hp : Price 0 g)
    (ha : Lifts a) (hq : Price 0 a) :
    Anemone r (fun i => a i • g) :=
  ⟨fun _ => hg.smul _, fun i => ((hq i).smul hp).mono (by price []),
    (ha.comp LiftsOn.id.fst (Set.mapsTo_univ ..)).mul
      (hg.lifts.comp LiftsOn.id.snd (Set.mapsTo_univ ..))⟩

end Anemone

variable [ThroughTheory] [ElemTheory]

theorem two_price : Price 0 (2:K) := by rw [← one_add_one_eq_two]; exact .add .one .one

theorem Near.fields {x : Sh} (hx : x.Near e r) {g : KS2 → K} (hg : EvenZ r g) (hp : Price 0 g) :
    Anemone r (fun i => x.U g (x.q i)) ∧ Anemone r (fun i => x.U' g (x.q i)) := by
  have ht := (LiftsOn.const (2:K)).mul hx.dial.lifts
  have hw : Anemone r (fun _ => x.W) :=
    ⟨fun _ => hx.fits.W.toEvenZ, fun _ => (eye_W.price hx.loose).mono (by price []),
      hx.fits.lift_W⟩
  exact ⟨(hw.add (.wave hg hp ht.sin (fun _ => .sin _))).sub (hx.wind_field Through.smooth_val),
    (Anemone.wave hg hp (.mul (.const (2:K)) ht.cos) (fun _ => by
      simpa only [add_zero] using two_price.mul (.cos _))).sub (hx.wind_field Through.smooth_time)⟩

theorem Route.fields_arc {x : K → Sh} (h : Route e r x) {g : K → KS2 → K} (hg : Arc g) :
    Arc (fun t i => (x t).U (g t) ((x t).q i)) ∧ Arc (fun t i => (x t).U' (g t) ((x t).q i)) := by
  have aq (i : Site) := (Arc.const (2:K)).mul (h.breeze.gas.1 i)
  have pq (i : Site) (t) (ht : t ∈ delta) :
      Price 0 (2 * (x t).q i - 2 * (x 0).q i) := by
    rw [← mul_sub]
    exact (two_price.mul (h.q_close ht i)).mono (by norm_num)
  exact ⟨fun i n => ((eye_W.arc h.arc n).add (((aq i).sin (pq i)).mul (hg n))).sub
    (h.wind_currents Through.smooth_val i n),
    fun i n => (((Arc.const (2:K)).mul ((aq i).cos (pq i))).mul (hg n)).sub
      (h.wind_currents Through.smooth_time i n)⟩

namespace Near
variable {x : Sh} (hx : x.Near e r)
include hx

theorem time_zero (i : Site) (n : KS2) : Through.time 0 (x.ρ i) n = 0 := by
  have h := congrFun (Through.time_neg 0 (hx.reg i).smoothZ) n
  rw [neg_zero, Pi.neg_apply] at h
  exact self_eq_neg.mp h

theorem through_time (i g n) (hi : i ≠ 0) :
    (∫ᶻ j, (if j = i then 0 else Through.totalTime (x.q i - x.q j) (x.ρ j) n) ∂siteZ)
      + x.U' g (x.q i) n =
    2 * K.cos (2 * x.q i) * g n - gasSize * x.f i / x.Δ := by
  let cot j := K.cos (x.q i - x.q j) / K.sin (x.q i - x.q j)
  have e (j : Site) :
      (if j = i then 0 else Through.totalTime (x.q i - x.q j) (x.ρ j) n) =
        Through.time (x.q i - x.q j) (x.ρ j) n -
          x.Δ⁻¹ * (x.σ j * x.Δ * cot j) := by
    unfold cot
    split
    · subst j
      rw [sub_self, hx.time_zero, K.sin_zero, div_zero, mul_zero, mul_zero, sub_self]
    · rw [Through.totalTime, hx.fits.energy hx.tier]
      rw [← mul_assoc, mul_comm _ x.Δ, inv_mul_cancel_left₀ hx.tack.spacing_pos.ne']
      ring
  have hf : (∫ᶻ j, x.σ j * x.Δ * cot j ∂siteZ) = _ := hx.out.force i hi
  simp only [e, integralZ_sub, integralZ_const_mul, hf, U', Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, fieldTime]
  ring

theorem level_log (i : Site) : H i = K.log (2 * x.Δ) - K.log (x.u i) - const0 := by
  have eq : 2 / (mon Vv * Loft.beta i) = 2 * x.Δ / x.u i := by
    rw [u, mul_assoc, mul_comm x.Δ, mul_div_mul_right _ _ hx.tack.spacing_pos.ne']
  rw [H, gasH, eq, K.log_div (mul_pos zero_lt_two hx.tack.spacing_pos).ne' (hx.tack.upos i).ne']

theorem through_field (i g n) :
    (∫ᶻ j, (if j = i then 0 else Through.total (x.q i - x.q j) (x.ρ j) n) ∂siteZ)
      + x.U g (x.q i) n - K.log (x.u i) * x.σ i - x.d0 =
    (x.bud (Loft.beta i) i).pot n + K.sin (2 * x.q i) * g n := by
  let ℓ j := K.log (2 * K.sin (x.q i - x.q j))
  have e (j : Site) :
      (if j = i then 0 else Through.total (x.q i - x.q j) (x.ρ j) n) =
        const0 * x.σ j - x.σ j * ℓ j + Through.val (x.q i - x.q j) (x.ρ j) n -
          (if j = i then const0 * x.σ i + Through.val 0 (x.ρ i) n else 0) := by
    unfold ℓ
    split
    · subst j
      rw [sub_self, K.sin_zero, mul_zero, K.log_zero, mul_zero, sub_zero, sub_self]
    · rw [Through.total, Through.scalar, hx.fits.energy hx.tier, const0]
      ring
  have hp : x.pot i = -(∫ᶻ j, x.σ j * ℓ j ∂siteZ)
      - x.σ i * K.log (2 * x.Δ) + Vapor.adjust x.σ := hx.out.potential i
  change _ = x.W n - Through.val 0 (x.ρ i) n - x.b i + _
  rw [b, hp, hx.level_log]
  simp only [e, integralZ_sub, integralZ_add, integralZ_const_mul, siteZ_spike, U,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, field, d0, Vapor.mass]
  ring

theorem reckon [Wish] [MomentLaw] : x.Ledger e r := by
  have t := hx.tack
  have hc := hx.calmer
  have hcol := hx.fits.cols hx.tier
  exact
    { price := hx.loose
      lam := hx.plam
      ρ := hx.rays.evenZ
      density := hx.rays.price
      lifts := hx.rays.lifts
      energy := hx.fits.energy hx.tier
      mass := fun i => ⟨t.weights.pos i, t.weights.price i⟩
      input := t.input
      output := hx.out
      pot := t.input.pot_price
      gap := hx.out.gap_exact
      b := t.pb
      b_lifts := t.lb
      grid := t.reg
      Δ := t.spacing
      Δ_pos := t.spacing_pos
      u_pos := t.upos
      primary := t.primary
      ordinary := t.ordinary
      scales := t.scales
      frequencies := t.frequencies
      rate := t.rate_price
      d0 := t.d_price
      offset := t.offset
      speed := t.speed_price
      scale := t.scale_price
      bulb := hc.box_price
      joint := hc.box_joint
      columns := hcol
      packet := (Bank.solid_fits (LoftLaws.buffered hx.tier e)).add hc.box_fits hcol
      packet_price := fun i => (hc.box_image i).1.add ((price_cols hx.loose i).mono (by price []))
      rate_shift := hc.rate_shift
      moments := hx.samples.1
      moment_price := hx.samples.2.mono (by price [])
      moment_calm := hx.sample_calm
      field := hx.through_field
      fieldTime := hx.through_time }

end Near

/-! ## Linearization at the reference -/

/-- Direction in the fit space. -/
structure Flag (e : Bool) (r p : ℝ) (v : Sh) : Prop where
  tier : r ∈ acres
  fits : v.Fits e r
  price : Price p v

namespace Flag
variable {p : ℝ} {v : Sh} (h : Flag e r p v)
include h

theorem ray :
    Route e r (fun t => Loft.o + t • mon (apron-p) • v) := by
  refine ⟨.gline .., fun {t} ht => ?_⟩
  have hv := ((fitsWallet_iff h.tier).mpr ⟨h.fits, h.price⟩).smul (.mon (apron-p))
  rw [sub_add_cancel] at hv
  change _ ∈ yard e r
  rw [yard_eq h.tier, Wallet.mem_ball, add_sub_cancel_left]
  exact hv.smul0 (mem_delta.mp ht).price

theorem has {E : Type} [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Gauze E]
    (f : Sh → E) {q : ℝ} (hb : ∀ {x}, Near e r x → Price q (f x))
    (ha : ∀ {x}, Route e r x → Arc (fun t => f (x t))) :
    HasDifZ f Loft.o v (difZ f Loft.o v) := by
  have g : OnBall (fitsWallet e r) (.cash E) apron q f Loft.o := by
    apply OnBall.of_bound <;> rw [← yard_eq h.tier]
    · exact fun _ hx hm => ha ⟨hx, fun ht => hm ht⟩
    · exact fun _ hx => hb hx
  exact g.hasDifZ (Loft.near h.tier).mem_ball ⟨_, (fitsWallet_iff h.tier).mpr ⟨h.fits, h.price⟩⟩

theorem mass : HasDifZ σ Loft.o v v.dotMass := by
  have d := h.has σ (fun hx i => (hx.tack.weights.price i).price) (fun a => a.breeze.mass)
  refine d.congr_value (funext fun i => Eq.symm ?_)
  exact (show HasDifZ Bud.σ (Loft.o.bulb i) (v.seed i 0) _ from d.apply i).difZ

theorem density : HasDifZ ρ Loft.o v v.dotρ := by
  have d := h.has ρ (fun hx => hx.rays.price) (fun a => a.arc_ρ)
  refine d.congr_value (funext fun i => Eq.symm ?_)
  exact (show HasDifZ Bud.ρ (Loft.o.bulb i) (v.seed i 0) _ from d.apply i).difZ

theorem weather :
    HasDifZ (fun x => x.calm.pot) Loft.o v v.dotPot ∧
    HasDifZ (fun x => x.calm.gap) Loft.o v v.dotGap := by
  have a := h.ray.breeze
  have m (t) (ht : t ∈ delta) :
      (Loft.o + t • mon (apron-p) • v).σ ∈ Vapor.purse.ball 100 Loft.o.σ :=
    ⟨(a.tack ht).lifts.sub LoftLaws.margins.lifts, (a.tack ht).hd⟩
  obtain ⟨g, f⟩ := LoftLaws.margins.balls (show (0:ℝ) < 100 by norm_num)
  rw [dotPot, dotGap, ← h.mass.difZ]
  exact ⟨g.chain_line (mon_pos _).ne' a.mass m, f.chain_line (mon_pos _).ne' a.mass m⟩

theorem level (i : Site) :
    HasDifZ (fun x => (x.bulb i).b) Loft.o v (v.yoke i).b := by
  have u : HasDifZ (fun x => x.σ i * H i) Loft.o v (v.dotMass i * H i) := by
    simpa only [mul_zero, add_zero] using (h.mass.apply i).mul (.const (H i))
  exact ((eye_D.hasDifZ .id).sub (h.weather.1.apply i)).sub u

theorem bulb_map : HasDifZ (fun x => x.bulb) Loft.o v v.yoke := by
  have d := h.has (fun x => x.bulb) (fun hx => hx.calmer.box_price) (fun a => a.calmer.arc_box)
  have g : HasDifZ (fun x => x) Loft.o v v := .id
  refine d.congr_value (funext fun i => ?_)
  have f := d.apply i
  apply Bud.ext
  · exact (Bud.eye_lam.hasDifZ f).uniq ((eye_lam.hasDifZ g).apply i)
  · exact (Bud.eye_b.hasDifZ f).uniq (h.level i)
  · exact (Bud.eye_w.hasDifZ f).uniq (.const _)
  · have gw := eye_W.hasDifZ g
    exact (Bud.eye_W.hasDifZ f).uniq gw
  · exact (Bud.eye_nu.hasDifZ f).uniq ((eye_nu.hasDifZ g).apply i)
  · exact (Bud.eye_X.hasDifZ f).uniq ((eye_X.hasDifZ g).apply i)

theorem gradient_cell (i : Site) :
    HasDifZ (fun x => (x.bulb i).G) Loft.o v (difZ Bud.G (Loft.o.bulb i) (v.yoke i)) := by
  have sky := roof h.tier e i
  let w : Wallet Bud := ⟨_, sky.cash⟩
  have iff {b : Bud} :
      b ∈ w.ball (-c 42) 0 ↔ b.Fits (Loft.tray i) (wing e i) r ∧ Price (-c 42) b := by
    rw [Wallet.mem_ball, sub_zero]
  have q : OnBall w (.cash Sheaf) (-c 42) (10 * -c 42 - c 25) Bud.G 0 := by
    apply OnBall.of_bound
    · exact fun _ a m => (sky.arc (fun _ ht => (iff.mp (m ht)).1) a
        (fun _ ht => (iff.mp (m ht)).2)).1
    · intro b hb
      obtain ⟨bf, bp⟩ := iff.mp hb
      exact ((CellarTheory.solo ⟨_,_,_,_,deck h.tier i, wing_le e i, bf⟩).price bp (by price [])).1
  have a := h.ray.calmer
  rw [← (h.bulb_map.apply i).difZ]
  exact q.chain_line (mon_pos _).ne' (a.arc_box i)
    (fun _ ht => iff.mpr ⟨(a.near ht).fits.bud _ i, (a.near ht).box_price i⟩)

theorem gradient :
    HasDifZ (fun x i => (x.bulb i).G) Loft.o v (fun i => difZ Bud.G (Loft.o.bulb i) (v.yoke i)) :=
  let f := h.has (fun x i => (x.bulb i).G) (fun hx i => (hx.calmer.box_image i).1)
    (fun a i => (a.calmer.arc_image i).1)
  f.congr_value (funext fun i => (f.apply i).uniq (h.gradient_cell i))

theorem wave :
    HasDifZ (fun x => x.packet) Loft.o v
      (fun i => difZ Bud.G (Loft.o.bulb i) (v.yoke i) + v.cols i) := by
  have l : HasDifZ (fun x => x.cols) Loft.o v v.cols := by
    refine fun _ => ⟨0, fun t _ ht => ?_⟩
    dsimp only
    rw [add_cols, smul_cols, add_sub_cancel_left, inv_smul_smul₀ ht, sub_self]
    exact .zero
  exact h.gradient.add l

theorem germ_fit (i : Site) :
    (v.seed i 0).Fits (Loft.tray i) (decide (i = 0)) r :=
  (roof h.tier e i).mono ⟨h.fits.mobile i, h.fits.W.toEvenZ, h.fits.X.site i⟩ (wing_le e i) le_rfl

theorem germ_price (i : Site) : Price p (v.seed i 0) :=
  Bud.price_iff.mpr ⟨eye_lam.price h.price i, .zero, .zero, eye_W.price h.price,
    eye_nu.price h.price i, eye_X.price h.price i⟩

theorem germ_joint : Bud.Joint (fun i => v.seed i 0) Set.univ :=
  ⟨h.fits.lam, .const _, .const _, h.fits.lift_W, h.fits.nu, lift_bank.mpr h.fits.X.lifts⟩

end Flag

open WGeo
variable [Book] [Prime] [Palette] [Script] [Lock.Foundry] [links : LoftLinks]
include links

theorem base_case : Loft.o.packet = 0 := by
  funext i
  rw [packet, cols_layout, Pi.zero_apply, add_zero]
  exact (LoftLinks.perfect base_mem_acres i).solved

variable [HighCellarTheory]

theorem Flag.ticket {p : ℝ} {v : Sh} (h : Flag e r p v) : Ticketed r p v := by
  have g (i) := (LoftLinks.perfect h.tier i).toReady
  have s (i) := HighCellarTheory.variations (g i) le_rfl
  have q (i) : Price (p - c 44) (v.dotρ i, v.dotMass i) :=
    ((s i).price (h.germ_fit i) (h.germ_price i)).2.mono (by price [])
  obtain ⟨_, a, b⟩ := HighCellarTheory.joint (fun i _ => ⟨_, _, g i, h.germ_fit i⟩)
    LoftLinks.joint h.germ_joint (fun i _ => h.germ_price i)
  exact
    { tangent := ⟨b, fun i => (q i).2⟩
      density := fun i => (q i).1
      lifts := a
      energy := fun i => ((s i).dσ (h.germ_fit i)).symm
      evenZ := fun i => (s i).dρ (h.germ_fit i)
      mass := h.mass
      ρ := h.density
      gap := h.weather.2
      pot := h.weather.1
      bulb := h.bulb_map
      packet := h.wave }

public theorem sail [Wish] [MomentLaw] : RawAD where
  calm h := h.calmer
  ledger h := h.reckon
  travel {ext r _} a m := Route.travel (e := ext) (r := r) ⟨a, fun ht => m ht⟩
  ticket hr hf hp := Flag.ticket ⟨hr,hf,hp⟩
  base := base_case
  mass h := (h.near.mass_lip h.small).mono (by price [])
  pot h := h.pot_bound
  fields h := h.fields
  fields_arc {ext r _ _} a m := Route.fields_arc (e := ext) (r := r) ⟨a, fun ht => m ht⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Sh.sail

end Sh

end Sail

section Wakes

/-!
# Slow regularity and angular cancellation

Reflecting proof, station synthesis. We prove `PlayedAD`.

* In each active halo the canopy is matched in the co-rotating frame
  and the bank clock remains fitted. Tilt is played on a somewhat
  wider window, including control in price *relative* to tilt. Important
  since the taper can make the tilt very small.
* The gas plays with the packet state. Positions are controlled directly
  by summation and `PlayLaw.difference`.
* The density profiles play after undoing the spin. They exemplify
  `Swirl`: angular data playing in this way and axial outside the
  spinning set. Thus via `SpinFar` we get axisymmetry **after**
  summation. We need this too for moments (including the singular
  weight) and for the through kernel evaluated at any one time.
* With a mask we get the cancellation per-motif; also get it for
  linearized profiles.
-/

open WGeo Mem Lock Motif

variable [Request] [Design] [Block] [Loom] [Loft] [Script]
variable [Palette] [Foundry] [Ice] [Book] [Prime] [Vapor] [Through]
variable [found : FoundryLaw] [links : LoftLinks] [paint : PaletteOK]
variable [ArcTheory] [PlayLaw] [GridLaw] [ScriptOK]
include found links paint

/-! ## The active halo -/

namespace Site

namespace Awake
variable {i : Site} (h : i.Awake)
include h

theorem plays_tilt : PlaysAt (0.4*Jj) i Loft.tilt :=
  h.sample (by price []) Blend.s (fun _ => tilt) (fun _ g => (Dye.arc_iff.mp (g.draw_arc 0)).1)

theorem plays_beta : PlaysAt (0.4*Jj) i Loft.beta :=
  h.sample (by price []) (fun z => (z.draw 0).beta) (fun _ => beta)
    (fun _ g => (Dye.arc_iff.mp (g.draw_arc 0)).2.2.2.2.1)

theorem plays_mass : PlaysAt (0.4*Jj) i Loft.o.σ := by
  rw [LoftLinks.σ]
  exact h.sample (by price []) Blend.m (fun _ _ => rfl) (fun _ g => g.arc.snd)

theorem halo {j : Site} (hp : Price (-(0.4*Jj)) ((j : K) - i)) : Halo i j := by
  -- Play on a wider window. Tape captures persistence *relative*
  -- to tilt, even where it is extremely small.
  obtain ⟨z, g⟩ := h.tape le_rfl
  let x := mon (0.45 * Jj) * ((j : K)-i)
  have px : Price (0.01 * Jj) x := ((Price.mon _).mul hp).mono (by price [])
  have hx : x ∈ delta := px.high (by price [])
  have hj := h.next (hp.high (by price []))
  have step : z x = j.blend :=
    (g.read _ (j.int.sub i.int) (hp.high (by price []))).trans (congrArg blend (offset_sub ..))
  have t₀ : Loft.tilt i = (z 0).s := g.start.symm ▸ tilt h.ne
  have t : Loft.tilt j = (z x).s := step.symm ▸ tilt hj.ne
  have ne₀ : (z 0).s ≠ 0 := t₀ ▸ awake.mp h
  have a : Arc (fun y => (z y).s / (z 0).s) := by
    simp only [div_eq_mul_inv]
    exact (Dye.arc_iff.mp (g.draw_arc 0)).1.mul (.const _)
  have unit (y) (hy : y ∈ delta) : ExactPrice 0 ((z y).s / (z 0).s) := by
    obtain ⟨u, hu, e⟩ := g.toPath.tilt hy
    rwa [e, mul_div_cancel_left₀ _ ne₀]
  refine ⟨?_, ?_, hj.ne, ?_, ?_, hj.lo, hj.hi, hj.port, hj.copy⟩
  · rw [t]
    exact fun e => (unit _ hx).ne_zero (by rw [e, zero_div])
  · rw [t, t₀]
    simpa only [div_self ne₀, zero_add] using a.price_sub (fun _ hy => (unit _ hy).price)
      hx zero_mem_delta (by rwa [sub_zero] : Price (0.01 * Jj) _)
  · rw [wind hj.ne, wind h.ne, ← step, ← g.start]
    exact (g.good _ hx).wind g.toPath.zero (g.port _ hx) 0 0
  · rw [hood_eq hj.ne, hood_eq h.ne, ← step, ← g.start]
    exact ((g.good _ hx).perfect 0 base_mem_acres).toReady.matched
      (g.toPath.zero.perfect 0 base_mem_acres).toReady
      ((g.toPath.draw_step 0 hx).mono (by price []))

theorem offset_halo {n} (hn : IntK n) (hp : High (-slowRate) n) :
    ((i.offset n : Site) : K) = i + n ∧ Halo i (i.offset n) :=
  have e := h.step hn (hp.mono (by price []))
  ⟨e, h.halo (by rw [e, add_sub_cancel_left]; exact hp.price.mono (by price []))⟩

end Awake
end Site

variable [LoftLaws] [FitTheory]

namespace Site

theorem hood_buffer {r} (hr : r ∈ acres) (i : Site) :
    i.hood.Buffered false r :=
  (LoftLaws.buffered hr false i).rotate _

theorem pane {i : Site} (hi : Loft.tilt i ≠ 0) : i.Pane := by
  have h := awake.mpr hi
  refine ⟨h.ne, h.far.1, h.far.2, h.plays_tilt, h.plays_beta, h.plays_mass, h.halo,
    h.offset_halo, ?_⟩
  intro r p X hr hp hx hs t ht
  have g (j : Site) : Price p (j.unturn (X j)) := Sheaf.price_act (hp j) _ _
  have b := hood_buffer hr i
  have s := Sheaf.solid_fits b
  have c := hs _ hi
  have d : 0 < slowRate := by price []
  refine ⟨c.closed d (fun _ _ _ => g _) (fun _ _ => s.add)
    (fun _ _ _ w => s.smul w _)
    (fun _ _ a f => s.limit a (Filter.Eventually.of_forall f)) (fun n hn hd => ?_) ht,
    (c.price d (fun _ _ _ => g _) ht).mono (by price [])⟩
  let j := i.offset n
  have jf : Sheaf.Fits j.hood false r (j.unturn (X j)) :=
    (hx.site j).act (LoftLaws.buffered hr false j) _ _
  exact jf.transport (hood_buffer hr j) b (h.offset_halo hn hd).2.hood

end Site

/-! ## Positions and antidifference -/

variable [SiteTheory] [IntegrationTheory] [GenericTheory] [VaporLaw]

namespace Sh.Ledger
variable {r : ℝ} {x : Sh} (d : x.Ledger false r)
include d

theorem position (i) : x.q i = x.Δ * ∫ᶻ j, (if j < i then x.gap j else 0) ∂siteZ :=
  d.output.position i

theorem dq {i j : Site} (e : (i : K) + 1 = j) : x.q j - x.q i = x.Δ * x.gap i := by
  rw [sub_eq_iff_eq_add', d.position j, d.position i, ← mul_add, siteZ_past_add]
  have ij : i < j := show (i : K) < j from (lt_add_one _).trans_eq e
  congr 1
  refine integralZ_congr fun k _ => ?_
  have hk : k < j ↔ k ≤ i := by
    exact ⟨fun h => show (k : K) ≤ i from le_of_add_le_add_right
      ((k.int.add_one_le j.int h).trans e.ge),
      fun h => h.trans_lt ij⟩
  simp only [hk]

theorem q_lip_of_le {i j : Site} (h : i ≤ j) :
    x.q j - x.q i ≤ x.Δ * (2 * ((j : K) - i)) := by
  let cut (i : Site) (f : Site → K) (k : Site) : K := if k < i then f k else 0
  have c (i) {f} (hf : Lifts f) : LiftsOn (cut i f) siteZ.set :=
    (lifts_site_lt hf).comp (.pair (.const i) .id) (Set.mapsTo_univ ..)
  rw [d.position j, d.position i, ← mul_sub]
  apply mul_le_mul_of_nonneg_left _ d.Δ_pos.le
  rw [← siteZ_past_one i, ← siteZ_past_one j, ← integralZ_sub, ← integralZ_sub,
    ← integralZ_const_mul]
  have g := d.output.gap_lifts
  refine integralZ_mono_finite siteZ_mass_pos.le ((c j g).sub (c i g))
    (.mul (.const _) (.sub (c j (.const _)) (c i (.const _)))) (fun k _ => ?_)
  by_cases hk : k < i
  · rw [ite_eq_left hk, ite_eq_left hk, ite_eq_left (hk.trans_le h), ite_eq_left (hk.trans_le h)]
    simp
  rw [ite_eq_right hk, ite_eq_right hk, sub_zero, sub_zero]
  split
  · rw [mul_one]
    exact (d.output.gap_bound k).2
  · rw [mul_zero]

theorem q_lip {i j : Site} {p} (hp : Price p ((j : K)-i)) :
    Price (Jj+p) (x.q j - x.q i) := by
  have f {i j : Site} (h : i ≤ j) (hp : Price p ((j : K)-i)) : Price (Jj+p) (x.q j - x.q i) := by
    have a := d.Δ.price.mul ((Price.ofNat 2).mul hp)
    rw [zero_add] at a
    exact a.of_le (sub_nonneg.mpr (d.output.dial.inc.monotone h)) (d.q_lip_of_le h)
  rcases le_total i j with h | h
  · exact f h hp
  · exact (f h hp.sub_symm).sub_symm

theorem gas_play {i} (hi : i.Awake) {p} (pl : 0.25 * Jj ≤ p) (pu : p ≤ 0.4 * Jj)
    (hm : PlaysAt p i x.σ) (hf : PlaysAt p i x.f) :
    PlaysAt p i x.gap ∧ PlaysAt p i x.pot ∧ PlaysAt p i x.q := by
  have w : mon (-p) ≤ i.steps 0 := by
    refine (mon_strictAnti.antitone (show -Jj + c 69 ≤ -p by price [pu])).trans ?_
    rw [Site.steps_zero]
    exact le_min hi.far.1 (by linarith only [hi.far.2])
  obtain ⟨a,b⟩ := VaporLaw.plays d.input pl (by price [pu]) w hm hf
  refine ⟨a, b, PlayLaw.difference (by price [pl]) ?_ ?_⟩
  · exact d.output.dial.lifts.comp (Site.liftsOn_offset.comp (.pair (.const i) .id)
      (fun _ hn => hn.1)) (Set.mapsTo_univ ..)
  · refine ((Plays.const x.Δ).mul a).congr (fun n hn hd => Eq.symm (d.dq ?_))
    have g := hd.mono (show -(0.45*Jj) ≤ -p by price [pu])
    rw [hi.step hn g, hi.step (hn.add .one) (g.add (Price.one.high (by price []))), add_assoc]

theorem sine {i} (hi : i.Awake) : Low (c 70) (K.sin (x.q i)) := by
  have hm := hi.far
  have w : mon (-Jj + c 69) ≤ i.steps 0 := by
    rw [Site.steps_zero]
    exact le_min hm.1 (by linarith only [hm.2])
  have s := (d.output.dial.sin i 0).1
  rw [d.output.dial.zero, sub_zero] at s
  have t : ExactPrice 0 (20:K) := by
    simpa only [map_ofNat] using ExactPrice.real (c := 20) (by norm_num)
  refine ((((ExactPrice.mon (-Jj+c 69)).div Loom.N_price).div t).low.mono
    (by price [])).of_abs_le ?_
  rw [abs_of_pos (div_pos (div_pos (mon_pos _) Loom.N_pos) (by norm_num))]
  exact (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right w Loom.N_pos.le)
    (by norm_num)).trans s

theorem q_clock {i} (hi : i.Awake) (hq : PlaysAt slowRate i x.q) :
    ∀ t ∈ delta, Price (0.69 * Jj) (i.clock x.q t - x.q i) := by
  refine PlayLaw.arc_price (p := slowRate) (hq.arc.sub (.const _)) (by price []) ?_
  intro n hn hd
  simp only [Site.clock, hq.samples n hn hd]
  have hp : Price (-slowRate) ((i.offset n : Site) - (i : K)) := by
    rw [(hi.offset_halo hn hd).1, add_sub_cancel_left]
    exact hd.price
  exact (d.q_lip hp).mono (by price [])

end Sh.Ledger

variable [ElemTheory]

namespace Site.Awake
variable {i : Site} (hi : i.Awake)
include hi

theorem slow_beta : PlaysAt slowRate i Loft.beta :=
  hi.plays_beta.weaken (by price [])

theorem low_beta : Low (c 40) (Loft.beta i) := by
  simpa using (LoftLaws.beta_inv hi.ne).inv (inv_ne_zero (LoftLaws.beta_pos i).ne')

theorem beta_step (n) (hn : IntK n) (hd : High (-slowRate) n) :
    Price (0.09 * Jj) (Loft.beta (i.offset n) - Loft.beta i) := by
  have p := hi.plays_beta.price_sub_zero (by price []) (fun _ _ _ => LoftLaws.beta_price _) hn
    (hd.mono (by price [])) hd.price
  simp only [Site.offset_zero] at p
  exact p.mono (by price [])

theorem H : PlaysAt slowRate i Sh.H := by
  have b := hi.slow_beta
  have l : PlaysAt slowRate i (fun j => K.log (Loft.beta j)) := by
    apply b.map K.log
    apply b.arc.log (p := c 40)
    · simpa only [b.zero, offset_zero] using hi.low_beta
    · intro t ht
      rw [b.zero]
      exact b.price_center (by price [])
        (fun _ hn hd => by rw [offset_zero]; exact (hi.beta_step _ hn hd).mono (by price [])) ht
  refine (((Plays.const (K.log 2)).sub ((Plays.const (K.log (mon Vv))).add l)).sub
    (.const const0)).congr ?_
  intro n _ _
  rw [Sh.H, gasH, K.log_div two_ne_zero (mul_pos (mon_pos _) (LoftLaws.beta_pos _)).ne',
    K.log_mul (mon_pos _).ne' (LoftLaws.beta_pos _).ne']

end Site.Awake

variable [RawAD] [HullLaw]

theorem position_layout {i} (hi : i.Awake) : PlaysAt (0.4*Jj) i Loft.o.q :=
  let d : Loft.o.Ledger false baseTier := (Loft.near base_mem_acres).ledger
  (d.gas_play hi (by price []) le_rfl hi.plays_mass
    (by rw [LoftLaws.f]; exact Plays.const _)).2.2

namespace Sh

theorem slow_u (x : Sh) : Slow x.u :=
  fun _ hi => (Plays.const _).mul (Site.awake.mpr hi).slow_beta

theorem Ledger.u_clock {r} {x : Sh} (d : x.Ledger false r) {i} (hi : Loft.tilt i ≠ 0) :
    ∀ t ∈ delta, Price (0.05 * Jj) (i.clock x.u t / x.u i - 1) := by
  refine PlayLaw.arc_price (p := slowRate) ?_ (by price []) ?_
  · simp only [div_eq_mul_inv]
    exact ((x.slow_u.arc hi).mul (.const _)).sub (.const _)
  · intro n hn hd
    have h := Site.awake.mpr hi
    rw [x.slow_u.read hi hn hd, u, u,
      mul_div_mul_left _ _ (mul_pos d.Δ_pos (mon_pos _)).ne', ← div_self h.low_beta.ne_zero,
      ← sub_div]
    exact ((h.beta_step n hn hd).div h.low_beta).mono (by price [])

/-! ## Turning back -/

variable [SingleTheory]

namespace Coast
variable {r : ℝ} {x : Sh} (h : x.Coast r)
include h

theorem quieter : x.calm.Coast r := by
  have z : (x.calm - Loft.o).f = 0 := by rw [sub_f, LoftLaws.f, sub_zero]; rfl
  refine ⟨h.tier,
    { h.regular with
      fits := { h.regular.fits with f := by rw [z]; exact .const _ }
      f := by rw [z]; exact fun _ _ => Plays.const 0
      primary := ⟨by rw [z]; rfl, h.regular.primary.2⟩
      price := ?_ }⟩
  obtain ⟨a,b,s,d,_,g⟩ := price_iff.mp h.regular.price
  exact price_iff.mpr ⟨a,b,s,d,z.symm ▸ Price.zero,g⟩

theorem plain_X (i) : Sheaf.Plain (x.X i) :=
  (h.near.fits.X.site i).plain (LoftLaws.buffered h.tier false i)

theorem turn_density (i : Site) (θ) :
    budρ (x.lam i) (Sheaf.turn (Loft.wind i) (-θ) (x.X i)) =
      x.ρ i ∘ KS2.rotate (KS3.az θ) := by
  conv_rhs => rw [show KS3.az θ = (KS3.az (-θ))⁻¹ by rw [azimuth_neg, inv_inv]]
  exact congrArg Trio.first (SingleTheory.moments.act _ _ _ (h.plain_X i))

theorem axis_ρ {i : Site} (hi : Loft.tilt i = 0) : KS2.Axial (x.ρ i) := by
  have g := h.self_regular.tip i
  rw [hi, Sheaf.tilt_zero_iff] at g
  intro θ n
  have t := h.turn_density i θ
  rw [g] at t
  exact congrFun t.symm n

theorem clock_plain {i} (hi : Loft.tilt i ≠ 0) (t) (ht : t ∈ delta) :
    Sheaf.Plain (i.clock (fun j => j.unturn (x.X j)) t) :=
  ((Site.pane hi).bank_clock h.tier (eye_X.price h.self_regular.price)
    h.near.fits.X h.self_regular.spin t ht).1.plain (i.hood_buffer h.tier)

theorem slow_ρ : Slow (fun i => x.ρ i ∘ KS2.rotate (KS3.az i.spin)) := by
  intro i hi
  have a := SingleTheory.moments.arc (h.clock_plain hi) ((h.self_regular.lam i hi).arc)
    (h.self_regular.spin i hi).arc
  exact (((h.self_regular.lam i hi).map₂ (h.self_regular.spin i hi) budρ
    (Trio.arc_iff.mp a).1).congr fun _ _ _ => h.turn_density _ _)

theorem slow_mass : Slow x.σ :=
  fun i hi => ((h.self_regular.lam i hi).map₂ (h.self_regular.spin i hi) budMass
    (SingleTheory.moments.mass_arc (h.clock_plain hi) ((h.self_regular.lam i hi).arc)
      (h.self_regular.spin i hi).arc)).congr
      fun _ _ _ => SingleTheory.moments.mass_act _ _ _ (h.plain_X _)

theorem gas {i} (hi : Loft.tilt i ≠ 0) :
    PlaysAt slowRate i x.gap ∧ PlaysAt slowRate i x.pot ∧ PlaysAt slowRate i x.q :=
  h.near.ledger.gas_play (Site.awake.mpr hi) (by price []) (by price [])
    (h.slow_mass i hi) (h.self_regular.f i hi)

theorem slow_b : Slow x.b :=
  fun i hi =>
    ((Plays.const _).sub (h.gas hi).2.1).sub ((h.slow_mass i hi).mul (Site.awake.mpr hi).H)

end Coast

end Sh

/-! ## Cancellation -/

/-- A slowly spinning family of angular data, using our active halos. -/
structure Swirl (r : ℝ) (f : Site → KS2 → K) : Prop where
  tier : r ∈ acres
  lifts : Lifts (Function.uncurry f)
  bounded : ∃ p, Price p f
  evenZ (i) : EvenZ r (f i)
  axis {i} : Loft.tilt i = 0 → KS2.Axial (f i)
  spun : Slow (fun i => f i ∘ KS2.rotate (KS3.az i.spin))

variable [KmanTheory] [KPolarAPI]

namespace Swirl
variable {r : ℝ} {f : Site → KS2 → K}

def pull (θ : K) := KS2.rotate (KS3.az (-θ))

theorem pull_zero (n) : pull 0 n = n := by
  rw [pull, neg_zero, azimuth_zero, KS2.rotate_one]

theorem pull_periodic (θ m : K) (hm : IntK m) : pull (θ + 4*K.pi*m) = pull θ := by
  have a : KS3.az (4*K.pi*m) = KS3.az 0 := by
    apply Subtype.ext
    rw [KS3.val_az, KS3.val_az, show 4*K.pi*m/2 = 2*K.pi*m by ring,
        zero_div, K.sin_zero, K.cos_zero]
    have h := hm.wave_eq_one
    rw [KC.wave] at h
    rw [← KC.phase_im, ← KC.phase_re, h, KC.one_im, KC.one_re]
  rw [pull, pull, azimuth_neg, azimuth_add, a, azimuth_zero, mul_one, azimuth_neg]

variable (h : Swirl r f)
include h

theorem nonneg : 0 ≤ r := by price [(acres_tier h.tier).1]

theorem pull_arc (i : Site) (θ : K) (n : KS2) :
    Arc (fun z => f i (pull (θ + mon (0.004 * Jj) * z) n)) := by
  have k := tightZ_ks2_rotate.comp_univ
    (show TightZ (fun q : KS3 => (q,n)) from .pair .id (.const n))
  have reg := (h.evenZ i).reg.pre k h.nonneg (Set.mapsTo_univ ..)
  have step (z : K) (hz : z ∈ delta) : High r (-(θ + mon (0.004 * Jj) * z) - -θ) := by
    rw [← neg_sub', add_sub_cancel_left]
    exact ((Price.mon _).mul_high (show High 0 z from hz)).neg.mono
      (by price [(acres_tier h.tier).2])
  have a : Arc (fun z => KS3.az (-(θ + mon (0.004 * Jj) * z))) :=
    azimuth_arc (.neg (.add (.const _) (.mul (.const _) .id))) (fun z hz => by
      simp only [mul_zero, add_zero]
      exact (step z hz).price.mono h.nonneg)
  have g := reg.hol (KS3.az (-θ)) trivial a (fun z hz => azimuth_high h.nonneg (step z hz))
  exact g

theorem pull_lifts (n : KS2) :
    Lifts (fun p : Site × K => f p.1 (pull p.2 n)) :=
  have a : Lifts (fun p : Site × K => KS3.az (-p.2)) :=
    KS3.lifts_az.comp LiftsOn.id.snd.neg (Set.mapsTo_univ ..)
  have b := KS2.lifts_rotate.comp (a.pair (.const n)) (Set.mapsTo_univ ..)
  have c := h.lifts.comp (LiftsOn.id.fst.pair b) (Set.mapsTo_univ ..)
  c

theorem pull_play (n : KS2) (θ : K) {i} (hi : Loft.tilt i ≠ 0) :
    Plays (0.01 * Jj) (fun m => f (i.offset m) (pull (θ - turnStep * m) n)) := by
  apply Plays.weaken (p := slowRate) _ (by price [])
  let u := -θ - i.spin
  let y := KS2.rotate (KS3.az u) n
  refine ((h.spun i hi).map (fun v => v y) ((h.spun i hi).arc y)).congr (fun m hm hd => ?_)
  have e : -(θ - turnStep * m) = (i.offset m).spin + u := by
    dsimp only [Site.spin, u]
    rw [((Site.awake.mpr hi).offset_halo hm hd).1]
    ring
  rw [pull, e, azimuth_add, KS2.rotate_mul]
  rfl

theorem cancel [SpinFar] : KS2.Axial (fun n => ∫ᶻ i, f i n ∂siteZ) := by
  intro θ n
  obtain ⟨p, hp⟩ := h.bounded
  have t : KS2.rotate (KS3.az θ) n = pull (-θ) n := by rw [pull, neg_neg]
  suffices (∫ᶻ i, f i (pull (-θ) n) ∂siteZ) = ∫ᶻ i, f i (pull 0 n) ∂siteZ by
    simpa only [t, pull_zero] using this
  refine SpinFar.sum (f := fun i v => f i (pull v n)) (fun i => Loft.tilt i ≠ 0)
    (h.pull_lifts n) (fun i _ => hp i _) (fun _ _ _ hm => by rw [pull_periodic _ _ hm])
    (fun _ _ => h.pull_arc _ _ _) ?_ ?_ (fun _ hi _ => h.pull_play _ _ hi) _
  · intro i hi v
    rw [pull_zero]
    exact h.axis (not_not.mp hi) (-v) n
  · intro i hi
    have d := (Site.awake.mpr hi).far
    have l : mon (-(0.01 * Jj)) ≤ mon (-Jj + c 69) :=
      mon_strictAnti.antitone (by price [])
    exact ⟨l.trans d.1, (add_le_add le_rfl l).trans d.2⟩

/-- Weighting by slowly playing scalars does not disturb cancellation. -/
theorem weight {w : Site → K} {q} (hl : Lifts w) (hq : Price q w) (hs : Slow w) :
    Swirl r (fun i => w i • f i) where
  tier := h.tier
  lifts := (hl.comp LiftsOn.id.fst (Set.mapsTo_univ ..)).mul h.lifts
  bounded :=
    let ⟨p, hp⟩ := h.bounded
    ⟨q+p, fun i => (hq i).smul (hp i)⟩
  evenZ i := (h.evenZ i).smul _
  axis hi := (h.axis hi).smul _
  spun i hi := (hs i hi).smul (h.spun i hi)

theorem rotate (i) (q : KS3) : EvenZ r (f i ∘ KS2.rotate q) := by
  have k := tightZ_ks2_rotate.comp_univ
    (show TightZ (fun n : KS2 => (q,n)) from .pair (.const q) .id)
  have a := (h.evenZ i).reg.pre k h.nonneg (Set.mapsTo_univ ..)
  refine ⟨fun n => ?_, a⟩
  have e : KS2.rotate q (-n) = -KS2.rotate q n := by
    apply Subtype.ext
    exact Matrix.mulVec_neg n.1 (KS3.rotate q)
  rw [Function.comp_apply, e]
  exact (h.evenZ i).even _

theorem spin_even {i} (hi : Loft.tilt i ≠ 0) (z) (hz : z ∈ delta) :
    EvenZ r (i.clock (fun j => f j ∘ KS2.rotate (KS3.az j.spin)) z) :=
  let ⟨_, hp⟩ := h.bounded
  (h.spun i hi).closed (by price []) (fun _ _ _ _ => hp _ _)
    (fun _ _ => EvenZ.add) (fun _ _ _ g => g.smul _)
    (fun _ _ a g => EvenZ.limit a (Filter.Eventually.of_forall g))
    (fun _ _ _ => h.rotate _ _) hz

end Swirl

variable [SpinFar] [SingleTheory] [ThroughTheory]

namespace Sh.Coast
variable {r : ℝ} {x : Sh} (h : x.Coast r)
include h

theorem swirl : Swirl r x.ρ :=
  let d := h.near.ledger
  ⟨h.tier, d.lifts, ⟨_, d.density⟩, d.ρ, h.axis_ρ, h.slow_ρ⟩

theorem slow_q : Slow x.q := fun _ hi => (h.gas hi).2.2

theorem pitch {i} (hi : Loft.tilt i ≠ 0) {t} (ht : t ∈ delta) :
    Price (0.69 * Jj) (i.clock x.q t - i.clock x.q 0) := by
  rw [h.slow_q.read_zero hi]
  exact h.near.ledger.q_clock (Site.awake.mpr hi) (h.slow_q i hi) _ ht

section Fog
variable {M : K → (KS2 → K) → KS2 → K} (hm : Through.SmoothOp M)
include hm

theorem fog_lifts (s) :
    Lifts (Function.uncurry (fun i => M (s - x.q i) (x.ρ i))) := by
  rw [Lifts, ← Set.univ_prod_univ]
  exact hm.lifts (.sub (.const _) h.near.ledger.output.dial.lifts)
    (fun _ _ => (h.swirl.evenZ _).reg) (by rw [Set.univ_prod_univ]; exact h.swirl.lifts)

theorem fog (s) : Swirl r (fun i => M (s - x.q i) (x.ρ i)) :=
  let w := h.swirl
  let d := h.near.ledger
  { tier := h.tier
    lifts := h.fog_lifts hm s
    bounded := ⟨_, fun i => hm.price w.nonneg _ (w.evenZ i).reg (d.density i)⟩
    evenZ := fun i => (hm.good _).evenZ w.nonneg (w.evenZ i).reg
    axis := fun hi => (hm.good _).axial (w.evenZ _).reg.smoothZ (w.axis hi)
    spun := by
      intro i hi
      have a := hm.arc w.nonneg ((Arc.const s).sub (h.slow_q.arc hi))
        (fun z hz => by
          rw [sub_sub_sub_cancel_left]
          exact (h.pitch hi hz).sub_symm.mono (by price [(acres_tier h.tier).2]))
        (w.spun i hi).arc
        (fun z hz => (w.spin_even hi z hz).reg)
        (fun _ hz => (w.spun i hi).price (by price []) (fun _ _ _ _ => d.density _ _) hz)
      exact ((h.slow_q i hi).map₂ (w.spun i hi) (fun t => M (s-t)) a).congr
        (fun _ _ _ => (hm.good _).rotate (w.evenZ _).reg.smoothZ _) }

theorem slow_fog :
    Slow (fun i n => ∫ᶻ j, M (x.q i - x.q j) (x.ρ j) n ∂siteZ) := by
  intro i hi
  apply (h.slow_q i hi).map (fun t n => ∫ᶻ j, M (t - x.q j) (x.ρ j) n ∂siteZ)
  intro n
  refine arc_integralZ_finite (fun j _ => ?_) ?_
  · have a := hm.arc h.swirl.nonneg ((h.slow_q.arc hi).sub (.const (x.q j)))
      (fun z hz => by
        rw [sub_sub_sub_cancel_right]
        exact (h.pitch hi hz).mono (by price [(acres_tier h.tier).2]))
      (Arc.const (x.ρ j)) (fun _ _ => (h.swirl.evenZ j).reg)
      (fun _ _ => h.near.ledger.density j)
    exact a n
  exact fun _ _ => (h.fog_lifts hm _).comp (.pair .id (.const n)) (Set.mapsTo_univ ..)

end Fog

theorem angular {g} (hg : KS2.Axial g) (t) :
    KS2.Axial (x.U g t) ∧ KS2.Axial (x.U' g t) :=
  ⟨(h.near.fits.axial.add (hg.smul _)).sub (h.fog Through.smooth_val t).cancel,
    (hg.smul _).sub (h.fog Through.smooth_time t).cancel⟩

theorem play_wave {i} (hi : Loft.tilt i ≠ 0) {k : K} (hk : Price (-3) k) :
    PlaysAt slowRate i (fun j => K.sin (2*k*x.q j)) ∧
    PlaysAt slowRate i (fun j => K.cos (2*k*x.q j)) :=
  have a := (Arc.const (2*k)).mul (h.slow_q.arc hi)
  have p (z) (hz : z ∈ delta) :
      Price 0 (2*k*i.clock x.q z - 2*k*i.clock x.q 0) := by
    rw [← mul_sub]
    exact (((Price.ofNat 2).mul hk).mul (h.pitch hi hz)).mono (by price [])
  ⟨(h.slow_q i hi).map (fun t => K.sin (2*k*t)) (a.sin p),
    (h.slow_q i hi).map (fun t => K.cos (2*k*t)) (a.cos p)⟩

theorem angular_slow (g) : Slow (fun i => x.U g (x.q i)) ∧ Slow (fun i => x.U' g (x.q i)) := by
  have t (i) (hi : Loft.tilt i ≠ 0) := h.play_wave hi (Price.one.mono (by norm_num))
  simp only [mul_one] at t
  exact ⟨fun i hi =>
      ((Plays.const _).add ((t i hi).1.smul (.const g))).sub (h.slow_fog Through.smooth_val i hi),
    fun i hi =>
      (((Plays.const _).mul (t i hi).2).smul (.const g)).sub
        (h.slow_fog Through.smooth_time i hi)⟩

open MomentVec

theorem plays_cotan : Slow (fun j => K.cos (-x.q j) / K.sin (-x.q j)) := by
  intro i hi
  refine (h.slow_q i hi).map (fun t => K.cos (-t) / K.sin (-t)) ?_
  let f := i.clock x.q
  have g {t} (ht : t ∈ delta) : Price (0.69 * Jj) (-f t - -f 0) := by
    rw [← neg_sub']
    exact (h.pitch hi ht).neg
  have s : Low (c 70) (K.sin (-f 0)) := by
    rw [K.sin_neg, show f 0 = x.q i from h.slow_q.read_zero hi]
    exact (h.near.ledger.sine (Site.awake.mpr hi)).neg
  have a := (h.slow_q.arc hi).neg
  have p (t) (ht : t ∈ delta) := (g ht).mono (show 0 ≤ 0.69 * Jj by price [])
  simp only [div_eq_mul_inv]
  exact (a.cos p).mul ((a.sin p).inv_of_price_sub (fun _ ht => (g ht).sin_sub.mono (by price [])) s)

theorem lifts_cotan : Lifts (fun j => K.cos (-x.q j) / K.sin (-x.q j)) := by
  have d := h.near.ledger.output.dial
  have l := d.lifts.neg.restrict {i | i ≠ 0}
  refine Anchor.lifts_patch_zero (l.cos.div l.sin ?_) (fun _ _ => rfl)
  intro i hi
  have n := d.apart (Ne.symm hi)
  rw [d.zero, zero_sub] at n
  exact n.ne_zero

theorem weights (k : K) :
    Lifts (fun i => weight k (x.q i)) ∧ Slow (fun i => weight k (x.q i)) := by
  unfold weight
  by_cases hk : ¬Allowed k
  · simp only [ite_eq_left hk]
    exact ⟨.const _, fun _ _ => Plays.const _⟩
  simp only [ite_eq_right hk]
  by_cases hc : k = cap + 1
  · simp only [ite_eq_left hc]
    exact ⟨h.lifts_cotan, h.plays_cotan⟩
  simp only [ite_eq_right hc]
  obtain ⟨_, hlo, hup⟩ := not_not.mp hk
  have hm : cap ≤ mon (-3) := K.floor_le _
  have p : Price (-3) k := by
    apply ((Price.mon (-3)).add (Price.one.mono (by norm_num))).of_abs_le
    exact (abs_le.mpr (by constructor <;> linarith only [hlo, hup, hm])).trans (le_abs_self _)
  have l := h.near.ledger.output.dial.lifts
  by_cases hn : k < 0
  · simp only [ite_eq_left hn]
    exact ⟨((LiftsOn.const _).mul l).sin, fun _ hi => (h.play_wave hi p.neg).1⟩
  simp only [ite_eq_right hn]
  exact ⟨((LiftsOn.const _).mul l).cos, fun _ hi => (h.play_wave hi p).2⟩

theorem axialMoment : x.moment.Axial := by
  intro k θ n
  obtain ⟨hl,hs⟩ := h.weights k
  obtain ⟨p,hp⟩ := Site.compact.exists_price_image hl
  have e := (h.swirl.weight hl (fun i => hp i trivial) hs).cancel θ n
  simp only [Pi.smul_apply, smul_eq_mul] at e
  simp only [moment, MomentVec.sample, mul_sub, integralZ_sub, e]

end Sh.Coast

/-! ## Per motif and at first variation -/

def veil (j : K) (i : Site) : K :=
  if i = 0 then 0 else max 0 (1 - |copy i - j|)

theorem veil_lifts (j) : Lifts (veil j) := by
  have l := (LiftsOn.const 0).max
    ((LiftsOn.const 1).sub (GridLaw.lifts_copy.sub (.const j)).abs)
  exact Anchor.lifts_patch_zero (l.restrict _) (fun _ hi => ite_eq_right hi)

theorem veil_slow (j) : Slow (veil j) := by
  intro i hi
  have h := Site.awake.mpr hi
  refine (Plays.const (veil j i)).congr (fun n hn hd => ?_)
  have g := (h.offset_halo hn hd).2
  rw [veil, veil, ite_eq_right h.ne, ite_eq_right g.ordinary, g.copy]

theorem unveil {j} (hj : j ∈ copyZ.set) {f : Site → K} (hf : Lifts f) :
    (∫ᶻ i, veil j i * f i ∂siteZ) = ∫ᶻ k, f (cell j k) ∂intraZ := by
  rw [GridLaw.site_sum ((veil_lifts j).mul hf)]
  simp only [veil, ↓reduceIte, zero_mul, zero_add]
  refine (gridBoxZ_eq_single hj ?_).trans ?_
  · intro m hm ne
    suffices s : max 0 (1 - |m - j|) = 0 by
      refine (integralZ_congr ?_).trans (integralZ_zero _)
      intro k hk
      dsimp only
      rw [ite_eq_right (GridLaw.cell_ne hm hk), GridLaw.copy_cell hm hk, s, zero_mul]
    have a := (mem_copyZ.mp hm).1
    have b := (mem_copyZ.mp hj).1
    refine max_eq_left (sub_nonpos.mpr ?_)
    rcases lt_or_gt_of_ne ne with h | h
    · rw [abs_of_neg (sub_neg.mpr h)]
      linarith only [a.add_one_le b h]
    · rw [abs_of_pos (sub_pos.mpr h)]
      linarith only [b.add_one_le a h]
  · refine integralZ_congr (fun _ hk => ?_)
    rw [ite_eq_right (GridLaw.cell_ne hj hk), GridLaw.copy_cell hj hk, sub_self, abs_zero, sub_zero,
      max_eq_right zero_le_one, one_mul]

def throughVeil (j : K) (f : Site → KS2 → K) (n : KS2) : K :=
  ∫ᶻ i, veil j i * f i n ∂siteZ

theorem axial_of_veil {j : K} {f : Site → KS2 → K} (hj : j ∈ copyZ.set)
    (l : Lifts (Function.uncurry f)) (a : KS2.Axial (throughVeil j f)) :
    KS2.Axial (intraAvgNC f j) := by
  have eq (n : KS2) : (∫ᶻ k, f (cell j k) n ∂intraZ) = throughVeil j f n :=
    (unveil hj (l.comp (.pair .id (.const n)) (Set.mapsTo_univ ..))).symm
  intro θ n
  simp only [intraAvgNC, copyMean, nc, integralZ_sub, eq, a θ n]

theorem Sh.Coast.veil_axis {r} {x : Sh} (h : x.Coast r) (j) : KS2.Axial (throughVeil j x.ρ) :=
  let ⟨_, hp⟩ := Site.compact.exists_price_image (veil_lifts j)
  (h.swirl.weight (veil_lifts j) (fun i => hp i trivial) (veil_slow j)).cancel

theorem through_sub (j) (f g : Site → KS2 → K) (n) :
    throughVeil j (f-g) n = throughVeil j f n - throughVeil j g n := by
  simp only [throughVeil, Pi.sub_apply, mul_sub, integralZ_sub]

theorem through_smul (j) (f : Site → KS2 → K) (t : K) (n) :
    throughVeil j (t • f) n = t * throughVeil j f n := by
  rw [throughVeil, throughVeil, ← integralZ_const_mul]
  exact integralZ_congr (fun _ _ => mul_left_comm _ t _)

namespace Sh

theorem veil_dot {r p} {v : Sh} {j} (hr : r ∈ acres) (hv : v.Regular r p) (hj : j ∈ copyZ.set) :
    KS2.Axial (intraAvgNC v.dotρ j) := by
  have o : Coast r Loft.o :=
    ⟨hr, by rw [sub_self]; exact (HullLaw.regular hr).zero⟩
  have d := RawAD.ticket hr hv.fits hv.price
  refine axial_of_veil hj d.lifts ?_
  intro θ n
  obtain ⟨w, hw⟩ := Site.compact.exists_price_image (veil_lifts j)
  refine eq_of_price (fun q => ?_)
  obtain ⟨s, hs⟩ := d.ρ (q+Jj-w)
  let t := mon (max s (hullSize-p))
  have slope := hs t ((Price.mon _).mono (le_max_left ..)) (mon_pos _).ne'
  let x := Loft.o + t • v
  have h : Coast r x := by
    refine ⟨hr, ?_⟩
    dsimp only [x]
    rw [add_sub_cancel_left, ← sub_add_cancel hullSize p]
    exact (HullLaw.regular hr).smul ((Price.mon _).mono (le_max_right ..)) hv
  let f := t⁻¹ • (x.ρ - Loft.o.ρ)
  have axis : KS2.Axial (throughVeil j f) := by
    intro φ y
    simp only [f, through_smul, through_sub, h.veil_axis j φ y, o.veil_axis j φ y]
  have g : Lifts (Function.uncurry (f - v.dotρ)) :=
    ((LiftsOn.const t⁻¹).mul (h.swirl.lifts.sub o.swirl.lifts)).sub d.lifts
  have small (y) : Price q (throughVeil j f y - throughVeil j v.dotρ y) := by
    rw [← through_sub]
    exact (price_siteZ ((veil_lifts j).mul (g.comp (.pair .id (.const y)) (Set.mapsTo_univ ..)))
      (fun i => (hw i trivial).mul (slope i y))).mono (by linarith only)
  exact (small _).sub_symm.sub_trans (by rw [axis θ n]; exact small n)

end Sh

public theorem wakes : PlayedAD where
  taper i := by
    obtain ⟨a,h,p,l,e⟩ := Site.taper i
    rw [e]
    exact ⟨⟨a,p.mono (by price []),rfl⟩,
      ⟨a⁻¹,l.inv.mono (by price []), by rw [smul_eq_mul, mul_inv_cancel_right₀ h.ne']⟩⟩
  pane := Site.pane
  q h := position_layout (Site.awake.mpr h)
  waft {r x} h :=
    let d := h.near.ledger
    { mass := h.slow_mass
      pot := fun _ hi => (h.gas hi).2.1
      gap := fun _ hi => (h.gas hi).1
      q := h.slow_q
      u := x.slow_u
      b := h.slow_b
      density := h.slow_ρ
      density_axial := h.axis_ρ
      moment := h.axialMoment
      copy := fun hj => axial_of_veil hj h.swirl.lifts (h.veil_axis _)
      angular := h.angular
      angular_slow := h.angular_slow
      sin := fun hi => d.sine (Site.awake.mpr hi)
      q_clock := fun hi => d.q_clock (Site.awake.mpr hi) (h.slow_q _ hi)
      u_clock := d.u_clock }
  calm h := h.quieter
  copy_dot := Sh.veil_dot

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.wakes

end Wakes

section Advance

/-!
# Model advance

Reflecting proof, ADS station synthesis. Here we prove `LeadingAdvance`,
concluding that the model advances for station inversion even with
the occupation cone, bandwidth, slowness and tilt gains.

To finish the argument of `Leading`, `Stitch`, `Song`, we need
forward bounds at the wallet level.
* Charts send our ball to model rows at good cost and preserving
  arcs. Besides raw estimates and moment symmetry, we need some
  work for columns (coming from rotating layout cells) and packet
  and stress maps. For slowness we use the unturned frame,
  arc stability and covariance. We need double tilt gain on
  stress; we get this from the corresponding local result on cells.
* Rows at the layout are zero except for the tiny moments.
-/

open WGeo Mem Lock Motif

/-! ## Combining slow terms -/

namespace SpinSlow

variable [Request] [Design] [Block] [Loom] [Loft] {f g : Bank}

theorem zero : SpinSlow (fun _ => 0) :=
  fun _ _ => (Plays.const _).congr fun _ _ _ => (Sheaf.act_zero ..).symm

theorem add (h : SpinSlow f) (k : SpinSlow g) : SpinSlow (fun i => f i + g i) :=
  fun i hi => ((h i hi).add (k i hi)).congr fun _ _ _ => (Sheaf.act_add ..).symm

theorem smul (h : SpinSlow f) {v : Site → K} (k : Slow v) :
    SpinSlow (fun i => v i • f i) :=
  fun i hi => ((k i hi).smul (h i hi)).congr fun _ _ _ => (Sheaf.act_smul ..).symm

theorem sum {ι : Type} (s : Finset ι) {u : Site → ι → Sheaf}
    (h : ∀ j, SpinSlow (fun i => u i j)) :
    SpinSlow (fun i => ∑ j ∈ s, u i j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | @insert j s hj ih => simp only [Finset.sum_insert hj]; exact (h j).add ih

end SpinSlow

/-! ## With the data of station synthesis -/

variable [Request] [Design] [Block] [Loom] [Book] [Prime] [Palette] [Ice]
  [Vapor] [Through] [Script] [Foundry] [Loft]
  [ArcTheory] [FitTheory] [PlayLaw] [CellarTheory] [ScriptOK] [FoundryLaw]
  [PaletteOK] [PrimeLaws] [GridLaw] [LaceTheory]
  [LoftLinks] [LoftLaws] [HullLaw] [RawAD] [PlayedAD]

namespace Sh
variable {r : ℝ}

theorem intact (hr : r ∈ acres) (i : Site) : DeckOK (Loft.tray i) (decide (i = 0)) r :=
  (LoftLinks.perfect hr i).deck

theorem sky (hr : r ∈ acres) (i : Site) : Bud.Sky (Loft.tray i) false r :=
  CellarTheory.sky (intact hr i) (Bool.false_le _)

namespace Coast
variable {x : Sh} (h : Coast r x)
include h

theorem bulb_fit (i : Site) : (x.bulb i).Fits (Loft.tray i) false r :=
  ⟨h.near.fits.mobile i, h.near.fits.W.toEvenZ, h.near.fits.X.site i⟩

theorem air (i : Site) : (x.bulb i).Air :=
  ⟨_, _, _, _, intact h.tier i, Bool.false_le _, h.bulb_fit i⟩

theorem solo (i : Site) : (x.bulb i).Solo := CellarTheory.solo (h.air i)

theorem pot_cost (i : Site) : Price (-c 48) (x.bulb i).pot :=
  ((h.solo i).price (h.near.ledger.bulb i) (by price [])).2.1.mono (by price [])

theorem stress_cost (i : Site) : Price (-c 48) (x.bulb i).stress :=
  ((h.solo i).price (h.near.ledger.bulb i) (by price [])).2.2.mono (by price [])

/-! ## Tilt -/

theorem tipped (i : Site) : (x.bulb i).Tilt (-c 42) (Loft.tilt i) (Loft.wind i) :=
  Bud.Tilt.of_X (fun θ => (h.self_regular.tip i θ).mono (by price []))
    (fun _ => azimuth_still ..) (still_comp h.near.fits.axial)

theorem tilt_out (i : Site) :
    Sheaf.Tilt (-c 48) (Loft.tilt i) (Loft.wind i) (x.bulb i).G ∧
    PriceTilt (-c 48) (Loft.tilt i ^ 2) (x.bulb i).stress :=
  let ⟨g,s,_⟩ := (sky h.tier i).tilt (by price []) (h.bulb_fit i)
    (h.near.ledger.bulb i) (h.tipped i)
    (fun v => (Anchor.crisp i).turn_fit v h.tier.1 (acres_tier h.tier) (h.bulb_fit i))
  ⟨fun θ => (g θ).mono (by price []), s.mono (by price [])⟩

theorem tip_cols (i : Site) : Sheaf.Tilt (-c 48) (Loft.tilt i) (Loft.wind i) (x.cols i) := by
  have s := Anchor.crisp i
  have r := h.self_regular
  unfold cols
  refine Sheaf.Tilt.add (.add ?_ ?_) (Finset.sum_induction _ _ (fun _ _ => Sheaf.Tilt.add)
    Sheaf.Tilt.zero (fun j _ => ?_))
  · rw [LoftLinks.timeCol]
    exact ((s.geo0 1).smul (eye_t.price r.price i)).mono (by price [])
  · -- No tilt gain on this column; instead use the gain on its multiplier.
    obtain ⟨a,p,e⟩ := r.tilt i
    intro θ
    have pz := LoftLaws.tilt_col i
    rw [e, Sheaf.turn, Sheaf.act_smul, ← smul_sub, smul_assoc]
    exact ⟨_,(p.smul ((Sheaf.price_act pz _ _).sub pz)).mono (by price []),rfl⟩
  · rw [LoftLinks.phCol]
    exact ((s.ph j).smul (eye_ph.price r.price i j)).mono (by price [])

theorem tip_packet : Tipped (-c 48) x.packet :=
  fun i => (h.tilt_out i).1.add (h.tip_cols i)

end Coast

/-! ## Slowness via cells in the unturned frame -/

def back (x : Sh) (i : Site) : Bud :=
  (x.bulb i).turn (Loft.wind i) (-i.spin)

theorem hood_deck (hr : r ∈ acres) {i : Site} (hi : i ≠ 0) :
    DeckOK i.hood false r := by
  rw [Site.hood_eq hi]
  exact ((Site.blend_good hi).perfect 0 hr).deck

namespace Coast
variable {x : Sh} (h : Coast r x)
include h

theorem back_fit (i : Site) : (x.back i).Fits i.hood false r :=
  (sky h.tier i).act (h.bulb_fit i) _ _

theorem slow_back : Slow x.back := by
  intro i hi
  have r := h.self_regular
  have t := (PlayedAD.pane hi).beta.weaken (by price [] : slowRate ≤ 0.4 * Jj)
  have p := (r.lam i hi).pair ((h.calm.waft.b i hi).pair ((t.smul (Plays.const axisZ)).pair
    ((Plays.const x.W).pair ((r.nu i hi).pair (r.spin i hi)))))
  refine (p.map Bud.tuple.symm p.arc).congr (fun _ _ _ => ?_)
  symm
  exact Bud.ext rfl rfl (azimuth_still ..) (still_comp h.near.fits.axial _) rfl rfl

theorem slow_out (i : Site) (hi : Loft.tilt i ≠ 0) :
    PlaysAt slowRate i (fun j => j.unturn (x.bulb j).G) ∧
    PlaysAt slowRate i (fun j => (x.bulb j).stress) := by
  have p := h.slow_back i hi
  have u := PlayedAD.pane hi
  have d := hood_deck h.tier u.ordinary
  have k := CellarTheory.sky d le_rfl
  have e (t) (ht : t ∈ delta) :
      (i.clock x.back t).Fits i.hood false r ∧ Price (-c 42) (i.clock x.back t) := by
    apply (walletWhere_iff k.cash).mp
    refine p.wallet (by price []) (fun n hn hd => ?_) ht
    have m := (u.offset hn hd).2
    exact (walletWhere_iff k.cash).mpr
      ⟨(h.back_fit _).transport ((hood_deck h.tier m.ordinary).buffered le_rfl)
        (d.buffered le_rfl) m.hood,
        (h.solo _).act_price (h.near.ledger.bulb _) _ _⟩
  obtain ⟨g, _, s⟩ := k.arc (fun t ht => (e t ht).1) p.arc (fun t ht => (e t ht).2)
  exact ⟨(p.map Bud.G g).congr (fun _ _ _ => (h.solo _).G_act _ _),
    (p.map Bud.stress s).congr (fun _ _ _ => (h.solo _).stress_turn ..)⟩

end Coast

/-! ### Columns -/

theorem exams (i : Site) : (Loft.stem i).Exam false baseTier :=
  CellarTheory.exam (LoftLinks.perfect base_mem_acres i).toReady (Bool.false_le _)

theorem moves {z} (g : Blend.Path z) :
    Mem.Stem.Travels (fun x => (z x).stem) false false auxTop :=
  CellarTheory.travels le_rfl (fun _ => g.ready) g.stem (fun _ => g.stem_near)

theorem spin_geo (j k) : SpinSlow (fun i => (Loft.stem i).geoCol j k) :=
  Site.slow (fun z => z.stem.geoCol j k)
    (fun i hi => ((exams i).geoCol_act ..).symm.trans
      (congrArg (fun s : Stem => s.geoCol j k) (Site.stem_unspin hi)))
    (fun _ g => (moves g).cols.fst j k)

theorem spin_ph (j) : SpinSlow (fun i => (Loft.stem i).phCol j) :=
  Site.slow (fun z => z.stem.phCol j)
    (fun i hi => ((exams i).phCol_act ..).symm.trans
      (congrArg (fun s : Stem => s.phCol j) (Site.stem_unspin hi)))
    (fun _ g => (moves g).cols.snd.fst j)

namespace Coast
variable {x : Sh} (h : Coast r x)
include h

theorem spin_cols : SpinSlow x.cols := by
  unfold cols
  simp only [LoftLinks.timeCol, LoftLinks.tiltCol, LoftLinks.phCol]
  have g := h.self_regular
  exact (((spin_geo _ _).smul g.t).add ((spin_geo _ _).smul g.k)).add
    (.sum _ fun j => (spin_ph j).smul (fun i hi => (g.ph i hi).apply j))

theorem spin_packet : SpinSlow x.packet :=
  SpinSlow.add (fun i hi => (h.slow_out i hi).1) h.spin_cols

/-! ## Stress row -/

theorem stress_lifts : Lifts x.model.stress :=
  Anchor.lifts_patch_zero
    ((CellarTheory.joint (fun i _ => h.air i) h.near.ledger.joint
      (fun i _ => h.near.ledger.bulb i)).2.2.1.mono (Set.subset_univ _))
    (fun _ hi => ite_eq_right hi)

theorem stress_slow : Slow x.model.stress :=
  fun i hi => (h.slow_out i hi).2.congr fun _ hn hd =>
    (ite_eq_right ((PlayedAD.pane hi).offset hn hd).2.ordinary).symm

theorem stress_tilt (i) : PriceTilt (-c 48) (Loft.tilt i ^ 2) (x.model.stress i) := by
  simp only [model]
  split
  · exact .zero
  · exact (h.tilt_out i).2

theorem stress_price : Price (-c 48) x.model.stress := by
  intro i
  simp only [model]
  split
  · exact .zero
  · exact h.stress_cost i

/-! ## Sensor row -/

theorem center : Sheaf.Fits Prime.stem.can false r (x.X 0) := by
  rw [← LoftLinks.tray_zero]
  exact h.near.fits.X.site 0

theorem center_price : Price (-c 40) (x.X 0) :=
  eye_X.price h.self_regular.price 0

theorem center_axis : Sheaf.Axial Pose.wind (x.X 0) := by
  have t := h.self_regular.tip 0
  rwa [LoftLinks.wind_zero, LoftLinks.tilt_zero, Sheaf.tilt_zero_iff] at t

theorem sensor_even : EvenZ r x.model.sensor :=
  (LaceTheory.air_even (acres_width h.tier) h.center).add ((sky h.tier 0).pot (h.bulb_fit 0))

theorem sensor_price : Price (-c 48) x.model.sensor :=
  ((LaceTheory.air_cost (acres_width h.tier) h.center h.center_price).mono (by price [])).add
    (h.pot_cost 0)

theorem sensor_axis [ThroughTheory] : KS2.Axial x.model.sensor := by
  refine (LaceTheory.air_axial (acres_width h.tier) h.center h.center_axis).add ?_
  have t := (ThroughTheory.smooth_val.good 0).axial (h.near.ledger.ρ 0).reg.smoothZ
    (h.waft.density_axial LoftLinks.tilt_zero)
  intro θ n
  change x.W _ - Through.val 0 (x.ρ 0) _ - _ = x.W n - Through.val 0 (x.ρ 0) n - _
  rw [h.near.fits.axial, t]

/-! ## Wallet bounds -/

theorem price_model : Price (-c 48) x.model :=
  RResid.price_iff.mpr
    ⟨h.near.ledger.packet_price.mono (by price []),
      (eye_f.price h.self_regular.price).mono (by price []), h.stress_price,
      h.calm.near.ledger.moment_price.mono (by price []), h.sensor_price⟩

theorem wallet_model [ThroughTheory] : RResid.wallet r (-c 48) x.model :=
  (RResid.wallet_iff h.tier).mpr
    { price := h.price_model
      pack := h.near.ledger.packet
      tip := h.tip_packet
      spin := h.spin_packet
      time_lifts := h.near.fits.f
      stress_lifts := h.stress_lifts
      time := h.self_regular.f
      stress := h.stress_slow
      tilt := h.stress_tilt
      primary := ⟨h.self_regular.primary.1, ite_eq_left rfl⟩
      moment := h.calm.near.ledger.moments
      axial_moment := h.calm.waft.moment
      sensor := h.sensor_even
      axial_sensor := h.sensor_axis }

end Coast

theorem arc_model (hr : r ∈ acres) {x : K → Sh} (a : Arc x)
    (h : ∀ t ∈ delta, Coast r (x t)) :
    Arc (fun t => (x t).model) := by
  have live := RawAD.travel a (fun t ht => (h t ht).near)
  have quiet := RawAD.travel (arc_calm a) (fun t ht => (h t ht).calm.near)
  have cell i := (sky hr i).arc (fun t ht => (h t ht).bulb_fit i) (live.bulb i)
    (fun t ht => (h t ht).near.ledger.bulb i)
  refine RResid.arc_iff.mpr ⟨live.packet, eye_f.arc a, ?_, quiet.moment, ?_⟩
  · intro i
    simp only [model]
    split
    · exact .const _
    · exact (cell i).2.2
  · exact (LaceTheory.air_arc (acres_width hr) (fun t ht => (h t ht).center)
      (eye_X.arc a 0) (fun t ht => (h t ht).center_price)).gadd (cell 0).2.1

theorem budget [ThroughTheory] : Cast.Budget := by
  intro r hr
  apply Engine.OnBall.of_bound
  · exact fun _ a s => arc_model hr a (fun _ ht => Coast.wallet hr (s ht))
  · exact fun _ hx => (Coast.wallet hr hx).wallet_model

theorem pure : Loft.o.model.Pure where
  pack := RawAD.base
  time := LoftLinks.f
  stress := by
    funext i
    simp only [model]
    split
    · rfl
    · rename_i hi
      rw [LoftLinks.bulb hi]
      exact (LoftLinks.run hi).stress
  sensor := by
    simp only [model]
    rw [LoftLinks.bulb_zero, PrimeLaws.miss]

theorem layout [ThroughTheory] [BaseLaw] :
    RResid.wallet baseTier (0.002 * Jj) Loft.o.model :=
  have h : Coast baseTier Loft.o := Coast.wallet base_mem_acres Wallet.ball_self
  have p : Price (0.004 * Jj) Loft.o.model.moment := by
    simp only [model, LoftLinks.calm]
    exact BaseLaw.moment h.waft.moment
  (pure.bill (p.mono (by price []))).wallet h.tier h.wallet_model.has

end Sh

public theorem advance [GenericTheory] [IntegrationTheory] [ElemTheory] [KmanTheory]
    [IceLaw] [VaporLaw] [SingleTheory] [HighCellarTheory] [PressTheory] [VaporAD]
    [FrostLaw] [DoseComparison] [PaletteAngle] [Angle.Synthesis]
    [ThroughTheory] [BaseLaw] [GatherLaw] : LeadingAdvance :=
  leadingAdvance_of Sh.budget Sh.layout (Cast.address Sh.budget)
    (transfers_of_delivers Sh.budget delivers)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.advance

end Advance

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
