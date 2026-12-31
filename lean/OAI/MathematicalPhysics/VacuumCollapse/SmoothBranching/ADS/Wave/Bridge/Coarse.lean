module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeBridgeTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Flux.Sources
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Permission
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveLatticeEven
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.MicroTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveLatticeLockSteps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeSpinLaw
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticePress
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Bridge: coarse packet model

Part of reflecting proof (ADS, station mechanics and synthesis).
For packet-gradient accuracy at the coarse scale, ignore dipoles.
The zeroth-order terms after angular compensation are precisely
what the bud model anticipates, up to the tiny command and gas changes.

Also here:
* the first-order time test (needs dipoles, and the compensation);
* holomorphy of all actual rows;
* spin feature laws for packets, sensor, and truncation errors;
* slowness after removing site spins, and inclination-weighted
  bounds on the error in the packet row.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Bridge

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open ZoomCalc Screen SingleTheory

/-! ## Angular compensation -/

section
variable [Zoom]

private theorem mom_zero (v) (x : Rad) : Pack.momAct v (fun _ => 0) x = 0 := by
  funext z
  simp [Pack.momAct, difZ_const]

private theorem dens_zero (x : Rad) : Pack.mADens (fun _ => 0) x = 0 := by
  funext z; simp [Pack.mADens]

theorem good_trio {r : ℝ} {f g : KS2 → K} (hf : EvenZ r f) (hg : EvenZ r g) :
    Trio.Good r (.mk f g 0) :=
  ⟨hf, hg, fun _ => neg_zero.symm, .const _⟩

end

variable [Request] [Design] [Block] [Loom]

section

private theorem bend_time (f) (X : Sheaf) :
    (Trio.mk 0 f 0).bend X = fun w => Pack.mATime (fun n => f n) (X w) := by
  funext w
  simp [Trio.bend, Trio.applyRad, Pack.mAImpact, mom_zero, dens_zero]

theorem bend_two [SingleTheory] {r : ℝ} {f g : KS2 → K} (hf : EvenZ r f) (hg : EvenZ r g)
    (u : K) {X : Sheaf} (hx : X.Plain) :
    (Trio.mk f (u • g) 0).bend X =
      fun w => Pack.mADens (fun n => f n) (X w) + u • Pack.mATime (fun n => g n) (X w) := by
  have a : u • Trio.mk 0 g 0 = Trio.mk 0 (u • g) 0 := by apply Trio.ext <;> simp
  have b : Trio.mk f (u • g) 0 = Trio.scalar f + Trio.mk 0 (u • g) 0 := by apply Trio.ext <;> simp
  rw [b, bends.add_left (Trio.good_scalar hf) (good_trio .zero (hg.smul _)) hx,
    ← a, bends.scalar, bends.smul_left _ (good_trio .zero hg) hx, bend_time]
  rfl

theorem price_bend [SingleTheory] {Y : Trio} (hy : Y.Good 1.1) {X : Sheaf} (hx : X.Plain)
    {p q} (py : Price p Y) (px : Price q X) : Price (p + q - Single.fee) (Y.bend X) := by
  simpa only [max_eq_left (show (1.1 : ℝ) / 10 ≤ 1 by norm_num), one_mul] using bends.price hy hx py px

end

theorem bud_G [Through] [SingleTheory] (b : Bud) :
    b.G = afG b.lam b.X + (Trio.scalar b.pot).bend b.X - b.X.detune b.w b.nu := by
  rw [bends.scalar]
  funext i
  exact sub_sub ..

section
variable [Loft] [Vapor] [Through] {ext : Bool} {r : ℝ} {x : Sh} {g : KS2 → K}

theorem addCol_zero (h : x.U g = 0) (h' : x.U' g = 0) : x.addCol g = 0 := by
  funext i w
  simp [Sh.addCol, h, h', dens_zero, Pack.mATime, mom_zero]

/-- Angular compensation fields. -/
def tweak (x : Sh) (g : KS2 → K) (i : Site) : Trio :=
  Trio.mk (x.U g (x.q i)) (x.u i • x.U' g (x.q i)) 0

/-- What remains after subtracting the calm potential. -/
def tiny (x : Sh) (g : KS2 → K) (i : Site) : Trio :=
  Trio.mk ((fun _ => x.pot i - x.calm.pot i) + K.sin (2 * x.q i) • g)
    (x.u i • x.U' g (x.q i)) 0

structure Voyage (ext : Bool) (r : ℝ) (x : Sh) (g : KS2 → K) : Prop where
  near : x.Near ext r
  even : EvenZ r g
  price : Price (0.9*Ar) g

section
variable [RawAD]

theorem price_X (hx : x.Near ext r) : Price (-(c 40 : ℝ)) x.X :=
  Sh.eye_X.price hx.ledger.price

namespace Voyage

variable (h : Voyage ext r x g)
include h

theorem fields :
    Sh.Anemone r (fun i => x.U g (x.q i)) ∧ Sh.Anemone r (fun i => x.U' g (x.q i)) :=
  RawAD.fields h.near h.even (h.price.mono (by price []))

theorem good (i : Site) : (tweak x g i).Good r :=
  good_trio (h.fields.1.evenZ i) ((h.fields.2.evenZ i).smul _)

theorem good' (i : Site) : (tweak x g i).Good 1.1 :=
  (h.good i).weaken (acres_tier h.near.tier).2

theorem tiny_good (i : Site) : (tiny x g i).Good 1.1 :=
  (good_trio ((EvenZ.const _).add (h.even.smul _))
    (h.good i).second).weaken (acres_tier h.near.tier).2

theorem second (i : Site) : Price (0.99 * Vv) (tweak x g i).second :=
  ((h.near.ledger.scales i).smul (h.fields.2.price i)).mono (by price [])

theorem bound (i : Site) : Price (-2 * Jj) (tweak x g i) :=
  Trio.price_iff.mpr ⟨h.fields.1.price i, (h.second i).mono (by price []), Price.zero⟩

theorem tiny_price (i : Site) : Price (0.4 * Ar) (tiny x g i) := by
  have hp : Price (0.4 * Ar) (fun _ : KS2 => x.pot i - x.calm.pot i) :=
    fun _ => h.near.ledger.output.calm.2.1 i
  exact Trio.price_iff.mpr ⟨hp.add (((Price.sin _).smul h.price).mono (by price [])),
    (h.second i).mono (by price []), Price.zero⟩

theorem joint : Trio.Joint (tweak x g) Set.univ :=
  have u : Lifts (fun p : Site × KS2 => x.u p.1) :=
    h.near.ledger.grid.lifts_u.comp (.fst .id) (fun _ _ => trivial)
  h.fields.1.lifts.pair ((u.mul h.fields.2.lifts).pair (.const _))

end Voyage

variable [LoftLaws] [FitTheory]

theorem plain (h : x.Near ext r) (i : Site) : Sheaf.Plain (x.X i) :=
  (Flux.cased h i).plain

variable [SingleTheory]

namespace Voyage

variable (h : Voyage ext r x g)
include h

theorem tweak_bend (i : Site) : (tweak x g i).bend (x.X i) = x.addCol g i :=
  bend_two (h.fields.1.evenZ i) (h.fields.2.evenZ i) _ (plain h.near i)

theorem fits : Bank.Fits Loft.tray ext r (x.addCol g) := by
  rw [← funext h.tweak_bend]
  exact ⟨fun i => bends.fits (Flux.housed h.near i) (h.good i) (h.near.fits.X.site i),
    (bends.joint (fun i _ => h.good i) (fun i _ => plain h.near i) h.joint
      h.near.ledger.joint.X).mono (fun _ hi => ⟨trivial, hi⟩)⟩

theorem cost : Price (-(c 113 : ℝ)) (x.addCol g) := by
  intro i
  rw [← h.tweak_bend]
  exact (price_bend (h.good' i) (plain h.near i) (h.bound i) (price_X h.near i)).mono (by price [])

end Voyage

theorem arc_addCol {x : K → Sh} {g : K → KS2 → K}
    (h : ∀ t ∈ delta, Voyage ext r (x t) (g t)) (ax : Arc x) (ag : Arc g) :
    Arc (fun t => (x t).addCol (g t)) := by
  have hy : Set.MapsTo x delta (Sh.yard ext r) := fun t ht => (h t ht).near
  have u := (RawAD.travel ax hy).grid.arc.2
  obtain ⟨a, b⟩ := RawAD.fields_arc ax hy ag
  intro i
  have c : Arc (fun t => tweak (x t) (g t) i) :=
    Trio.arc_iff.mpr ⟨a i, (u i).gsmul (b i), Arc.const (0 : KS2 → Fin 3 → K)⟩
  exact (bends.arc (fun t ht => (h t ht).good i) (fun t ht => plain (h t ht).near i)
    c (Sh.eye_X.arc ax i)).congr (fun t ht => (h t ht).tweak_bend i)

end

/-! ## The zeroth-order truncation -/

private theorem pot_step (i : Site) (n : KS2) :
    (x.bud (Loft.beta i) i).pot n =
      (x.bulb i).pot n + (x.pot i - x.calm.pot i) :=
  let alg (a d m m' s : K) : a - (d - m - s) = a - (d - m' - s) + (m - m') := by abel
  alg (x.W n - Through.val 0 (x.ρ i) n) x.D _ _ (x.σ i * Sh.H i)

section
variable [RawAD] (h : x.Near ext r)
include h

theorem sum_first (i : Site) (n : KS2) :
    (x.day.sumField false x.lam i).first n + x.U g (x.q i) n =
      (x.bulb i).pot n + (tiny x g i).first n := by
  let alg (s' s d t u p a b : K) (e : s' = s) (f : s + u - t - d = p + a + b) :
      (-d - t + s') + u = p + (a + b) := by
    rw [e, ← add_assoc, ← f]
    abel
  have f := h.ledger.field i g n
  rw [pot_step] at f
  rw [Boat.sumField_false_first]
  refine alg _ _ _ _ _ _ _ _ ?_ f
  have hu (j) : x.day.grid.u j ≠ 0 := (h.ledger.u_pos j).ne'
  refine integralZ_congr' fun j _ => ?_
  by_cases e : j = i
  · rw [ite_eq_left e, ite_eq_right (fun a => a.1 e.symm)]
  · rw [ite_eq_right e, ite_eq_left ⟨Ne.symm e, hu i, hu j⟩]
    rfl

theorem sum_tweak (i : Site) :
    x.day.sumField false x.lam i + tweak x g i =
      Trio.scalar (x.bulb i).pot + tiny x g i := by
  refine Trio.ext (funext (sum_first h i)) ?_ ?_
  · simp only [Trio.add_second, Trio.scalar_second, Boat.sumField_false_second]; rfl
  · simp only [Trio.add_third, Trio.scalar_third, Boat.sumField_false_third]; rfl

theorem spin_scale (ω : K) (i : Site) :
    x.u i • (x.sloop ω).speed.Ω = (ω * Loft.beta i) • axisZ := by
  change x.u i • (ω * x.rate) • axisZ = _
  have hn : x.Δ * mon Vv ≠ 0 := left_ne_zero_of_mul (h.ledger.u_pos i).ne'
  rw [smul_smul, Sh.rate, Sh.u, mul_comm ω, ← mul_assoc,
    mul_right_comm _ (Loft.beta i),
    mul_inv_cancel₀ hn, one_mul, mul_comm _ ω]

theorem phase_scale (i : Site) :
    x.u i • x.phases.val i = x.nu i := by
  rw [x.phases_of_lifts h.ledger.frequencies, Sh.freqs,
    smul_inv_smul₀ (h.ledger.u_pos i).ne']

end

section
variable [OptNorm] [SecNorm] [Tidy]

omit [Vapor] [Through] in
theorem divide [FitTheory] [Pr.Marking] {v : Boat} {tray p} (h : v.Deck tray ext r)
    (hr : v.Ridge) (hp : Credible p) :
    v.Divide (helm p) tray ext r := by
  cases p with
  | none => exact h.natural
  | some q =>
    exact ⟨h, fun hz hq ht hs => Pr.Marking.plain (h.port hz hq ht hs)
      (hr.inflate h (hz.price.mono (Nat.cast_nonneg _))) (hp q rfl)⟩

variable [RawAD] [LoftLaws] [FitTheory] {p : Option Pilot}

theorem sailable [Pr.Marking] (hx : x.Safe ext r) (hp : Credible p) {ω : K} (hw : Price 0 ω) :
    (x.sloop ω).Divide (helm p) Loft.tray ext r :=
  divide (hx.near.deck hw) (hx.ridge hw) hp

theorem day [Pr.Marking] (hx : x.Safe ext r) (hp : Credible p) :
    x.day.Divide (helm p) Loft.tray ext r := x.sloop_one ▸ sailable hx hp .one

variable [Portal] [SingleTheory] [TruncTheory]

namespace Voyage
variable (h : Voyage ext r x g)
include h

theorem bend_identity (i : Site) :
    (x.day.sumField false x.lam i).bend (x.X i) + x.addCol g i =
      (Trio.scalar (x.bulb i).pot).bend (x.X i) + (tiny x g i).bend (x.X i) := by
  have ps := (TruncTheory.point (Flux.day_truncated h.near)).sum_good false i
  have px := plain h.near i
  have pf : (Trio.scalar (x.bulb i).pot).Good 1.1 := by
    have s := trios.solid (by norm_num : (0 : ℝ) < 1.1)
    exact (eq_sub_iff_add_eq.mpr (sum_tweak h.near i).symm).symm ▸
      s.sub (s.add ps (h.good' i)) (h.tiny_good i)
  rw [← h.tweak_bend, ← bends.add_left ps (h.good' i) px,
      sum_tweak h.near, bends.add_left pf (h.tiny_good i) px]

/-- Packet matching at zeroth order, leaving a small field. -/
theorem packet_match (ω : K) (i : Site) :
    (x.sloop ω).Gtr false x.lam i + x.addCol g i =
      (x.calm.bud (ω * Loft.beta i) i).G + (tiny x g i).bend (x.X i) := by
  rw [bud_G]
  change afG (x.lam i) (x.X i) + (x.day.sumField false x.lam i).bend (x.X i) -
    x.u i • Sheaf.detune (x.sloop ω).speed.Ω (x.phases.val i) (x.X i) + x.addCol g i = _
  rw [← tunes.smul _ _ _ (plain h.near i), spin_scale h.near, phase_scale h.near,
    sub_add_eq_add_sub, add_assoc, h.bend_identity, ← add_assoc, ← sub_add_eq_add_sub]
  rfl

end Voyage

theorem raw [Pr.Marking] (hx : x.Safe ext r) (hp : Credible p) {ω : K} (hw : Price 0 ω)
    (hg : EvenZ r g) (pg : Price (0.9*Ar) g) :
    Price (0.01*Ar) ((x.sloop ω).divG (helm p) x.lam + x.addCol g -
      (fun i => (x.calm.bud (ω * Loft.beta i) i).G)) := by
  have h : Voyage ext r x g := ⟨hx.near, hg, pg⟩
  have err := (TruncTheory.divided (sailable hx hp hw) (hx.near.cabin ω) hx.near.occ).coarse
  intro i
  rw [Pi.sub_apply, Pi.add_apply,
    ← sub_add_cancel ((x.sloop ω).divG (helm p) x.lam i) ((x.sloop ω).Gtr false x.lam i),
    add_assoc, h.packet_match, add_sub_assoc, add_sub_cancel_left]
  exact ((err i).mono (by price [])).add
    ((price_bend (h.tiny_good i) (plain hx.near i) (h.tiny_price i) (price_X hx.near i)).mono
      (by price []))

end

/-! ## Packet bounds -/

variable {p : Option Pilot}

section
variable [RawAD] (hx : x.Near ext r)
include hx

theorem voyage [Turn] [TurnLaw] : Voyage ext r x x.g :=
  ⟨hx, hx.input.g_mem.toEvenZ, hx.price_g⟩

theorem price_lam : Price 0 x.lam := hx.ledger.lam.mono (by price [])

theorem cabin : x.day.Cabin := x.sloop_one ▸ hx.cabin 1

variable [LoftLaws]

theorem price_cols : Price (-(c 42 : ℝ)) x.cols := by
  intro i
  have z := hx.ledger.price
  have a := ((Sh.eye_t.price z) i).smul (LoftLaws.time_col i)
  have b := ((Sh.eye_k.price z) i).smul (LoftLaws.tilt_col i)
  exact ((a.add b).add (.sum fun j _ =>
    (Sh.eye_ph.price z i j).smul (LoftLaws.ph_col i j))).mono (by price [])

variable [FitTheory]

theorem plain_of_fits {Y : Bank} (hy : Bank.Fits Loft.tray ext r Y) : Y.Plain :=
  ⟨hy.lifts, fun i => ((hy.site i).cased (Flux.housed hx i)).plain⟩

theorem plain_X : Bank.Plain x.X := plain_of_fits hx hx.fits.X

end

section
variable [RawAD] [LoftLaws] [FitTheory]
variable [OptNorm] [SecNorm] [Tidy] [Portal]

omit [FitTheory] in
theorem fits_tr [TruncTheory] (hx : x.Near ext r) (full) :
    Bank.Fits Loft.tray ext r (x.day.Gtr full x.lam) :=
  (TruncTheory.graded hx.day_deck (cabin hx)).tr full hx.occ hx.stays

variable [Pr.Marking] (hx : x.Safe ext r) (hp : Credible p)
include hx hp

theorem compare [TruncTheory] : Trunc.Compared x.day x.lam (x.G p) :=
  TruncTheory.divided (day hx hp) (cabin hx.near) hx.near.occ

section
variable [Degree.DivisionProfile]

theorem fits_G : Bank.Fits Loft.tray ext r (x.G p) :=
  (day hx hp).fits_divG hx.near.occ hx.near.stays

theorem plain_G : (x.G p).Plain := plain_of_fits hx.near (fits_G hx hp)

variable [SingleTheory] [Turn] [TurnLaw]

theorem fits_split : Bank.Fits Loft.tray ext r (x.split p) :=
  (fits_G hx hp).add (voyage hx.near).fits

theorem plain_split : (x.split p).Plain := plain_of_fits hx.near (fits_split hx hp)

end

variable [SingleTheory] [TruncTheory] [Turn] [TurnLaw]

theorem packet_error : Price (0.01*Ar) (x.split p + x.cols - x.packet) := by
  have h := voyage hx.near
  have g := raw hx hp .one h.even h.price
  simp only [Sh.sloop_one, one_mul] at g
  change Price _ (_ - ((fun i => (x.bulb i).G) + x.cols))
  rw [add_sub_add_right_eq_sub]
  exact g

theorem price_split : Price (-(c 43 : ℝ)) (x.split p) :=
  sub_add_cancel (x.split p) (x.packet - x.cols) ▸
    Price.add (by
      rw [sub_sub_eq_add_sub]
      exact (packet_error hx hp).mono (by price []))
      (hx.near.ledger.packet_price.sub ((price_cols hx.near).mono (by price [])))

end

/-! ## Sensor

Subtracting the single-cell air term leaves the optical field to high
accuracy. Here we need only zeroth order, so the very same tiny field
difference controls sensor accuracy. -/

section
variable [RawAD]

theorem U_zero (hx : x.Near ext r) : x.U g 0 = x.U g (x.q 0) :=
  congrArg _ hx.ledger.output.dial.zero.symm

variable [LoftLaws] [OptNorm] [SecNorm] [Tidy] [Portal] [TruncTheory]
  [Turn] [TurnLaw] [WGeo.MicroTheory]

theorem sensor_price (hx : x.Near false r) :
    Price (0.4*Ar) (x.sensor + x.U x.g 0 - WGeo.miss (x.bulb 0)) := by
  have a := WGeo.MicroTheory.deck hx.day_deck (cabin hx) hx.occ (hx.ledger.scales 0)
  have b := (Trio.price_iff.mp ((TruncTheory.point (Flux.day_truncated hx)).opt_sub false 0)).1
  rw [Pi.sub_apply, Trio.sub_first] at b
  have e := (Trio.price_iff.mp ((voyage hx).tiny_price 0)).1
  have g : (x.day.sumField false x.lam 0).first + x.U x.g (x.q 0) =
      (x.bulb 0).pot + (tiny x x.g 0).first := funext (sum_first hx 0)
  rw [U_zero hx, WGeo.miss, add_sub_add_comm,
    show x.U x.g (x.q 0) - (x.bulb 0).pot = (tiny x x.g 0).first -
      (x.day.sumField false x.lam 0).first from sub_eq_sub_iff_add_eq_add.mpr (by
        rw [add_comm (x.U _ _), g, add_comm]),
    ← add_sub_assoc, ← sub_add_eq_add_sub]
  exact Price.add ((a.mono (by price [])).sub_trans (b.mono (by price []))) e

end

/-! ## Time

This row uses the split gradient; Ward identities reduce it to the
compensated interaction field in the station ledger. -/

section
variable [RawAD] (hx : x.Near ext r)
include hx

theorem sum_second {i} (hi : i ≠ 0) (n : KS2) :
    (x.day.sumField true x.lam i).second n + (tweak x g i).second n =
      x.u i * (2 * K.cos (2 * x.q i) * g n - gasSize * x.f i / x.Δ) := by
  rw [Boat.sumField, Trio.add_second, Pi.add_apply, Boat.selfField, Trio.scalar_second,
      Pi.zero_apply, zero_add, Trio.integral_second, ← hx.ledger.fieldTime i g n hi, mul_add,
      ← integralZ_const_mul]
  congr 1
  have hu (j) : x.day.grid.u j ≠ 0 := (hx.ledger.u_pos j).ne'
  refine integralZ_congr' fun j _ => ?_
  by_cases e : j = i
  · rw [Boat.share, ite_eq_left e, mul_zero, ite_eq_right (fun a => a.1 e.symm)]
    rfl
  · rw [Boat.share, ite_eq_right e, ite_eq_left ⟨Ne.symm e, hu i, hu j⟩]
    rfl

end

section
variable [SingleTheory]

omit [Loft] [Vapor] [Through] in
private theorem int_product {f g : KS2 → K} {p q} (lf : Lifts f) (lg : Lifts g)
    (pf : Price p f) (pg : Price q g) :
    Price (p+q) (∫ᶻ n, f n * g n ∂kProb2) := by
  change Price _ (∫ᶻ n, f n * (Trio.scalar g).first n ∂kProb2)
  rw [← Trio.scalar_pair]
  exact trios.pair_price (lf.pair (.const (0,0))) (lg.pair (.const (0,0)))
    (fun i => ⟨pf i, Price.zero⟩) (fun i => ⟨pg i, Price.zero⟩)

end

section
variable [RawAD] [LoftLaws] [FitTheory] [SingleTheory]
variable [OptNorm] [SecNorm] [Tidy] [Portal] [TruncTheory]

theorem Voyage.flat_time (h : Voyage ext r x g) {i : Site} (hi : i ≠ 0) :
    Price (Vv + 0.85 * Ar)
      (budPair (x.lam i) (x.day.Gtr true x.lam i + x.addCol g i)
          (Sheaf.rTime 0 (x.X i)) +
        x.u i * (gasSize * x.f i / x.Δ) * x.σ i) := by
  have c := Flux.cased h.near i
  have c' : (x.day.x i).Cased := c
  have gs := (TruncTheory.point (Flux.day_truncated h.near)).sum_good true i
  change Price _ (budPair _ _ (Sheaf.rTime _ (x.day.x i)) + _)
  rw [budPair_bilinear.add_left, Boat.Gtr, Boat.trGrad, budPair_bilinear.sub_left,
      budPair_bilinear.add_left, wards.af_time _ c', budPair_bilinear.smul_left,
      wards.tune_time _ _ _ c', mul_zero, zero_add, sub_zero, wards.bend_time _ gs c']
  rw [← h.tweak_bend]
  change Price _ (_ + budPair _ _ (Sheaf.rTime 0 (x.X i)) + _)
  rw [wards.bend_time _ (h.good' i) c, ← h.near.ledger.energy, ← integralZ_const_mul,
      ← integralZ_add, ← integralZ_add]
  have l := h.near.ledger
  have z := ((l.scales i).mul ((Price.ofNat 2).mul (Price.cos (2 * x.q i)))).mul
    (int_product h.even.lifts (l.ρ i).lifts h.price (l.density i))
  rw [← integralZ_const_mul] at z
  refine Eq.mp (congrArg (Price _) (integralZ_congr' fun n _ => ?_)) (z.mono (by price []))
  change _ = (_ * x.ρ i n + _ * x.ρ i n) + _
  rw [← add_mul, sum_second h.near hi, ← add_mul, ← mul_add, sub_add_cancel]
  simp only [mul_assoc]

variable [Turn] [TurnLaw] [Degree.DivisionProfile] [Degree.PairTheory] [Pr.Marking]

/-- Accuracy for a single time row before rescaling. Cost of changing the generator
to its flat version is small due to *quadratic* dependence on cell scale. -/
theorem clock_error (hx : x.Safe ext r) (hp : Credible p) {i : Site} (hi : i ≠ 0) :
    Price (Vv + 0.85 * Ar)
      (x.clockPair (x.split p) i + x.u i * (gasSize * x.f i / x.Δ) * x.σ i) := by
  have pl := price_lam hx.near i
  have cx := plain hx.near i
  have a := cx.actions (price_X hx.near i)
  have e₁ := price_budPair ((plain_split hx hp).site i)
    ((cx.retain.time _).sub (cx.retain.time _)) (price_split hx hp i)
    (a.timeDiff (hx.near.ledger.scales i)) pl
  have e₂ := price_budPair ((plain_G hx hp).site i |>.sub
      ((plain_of_fits hx.near (fits_tr hx.near true)).site i))
    (cx.retain.time _) ((compare hx hp).tr i) (a.time (.zero)) pl
  rw [budPair_bilinear.sub_right] at e₁
  rw [← add_sub_add_right_eq_sub _ _ (x.addCol x.g i), budPair_bilinear.sub_left] at e₂
  have e₃ := (voyage hx.near).flat_time hi
  rw [← sub_neg_eq_add _ (_ * x.σ i)] at e₃ ⊢
  refine Price.sub_trans (e₁.mono (by price [])) ?_
  exact Price.sub_trans (e₂.mono (by price [])) e₃

end

section
variable [RawAD]

theorem time_scale (hx : x.Near ext r) {i} (hi : i ≠ 0) :
    Price (-Vv - 0.51 * Ar) (-x.Δ / (x.σ i * x.u i * gasSize)) := by
  rw [div_eq_mul_inv, mul_inv, mul_inv]
  have l := hx.ledger
  exact (l.Δ.price.neg.mul (((l.mass i).2.inv.price.mul (l.ordinary hi)).mul
    (ExactPrice.mon _).inv.price)).mono (by price [])

private theorem time_cancel (hx : x.Near ext r) (i : Site) :
    -x.Δ / (x.σ i * x.u i * gasSize) *
      (x.u i * (gasSize * x.f i / x.Δ) * x.σ i) = -x.f i := by
  have l := hx.ledger
  have g : gasSize ≠ 0 := (mon_pos _).ne'
  field_simp [l.Δ_pos.ne', (l.mass i).1.ne', (l.u_pos i).ne', g]

variable [LoftLaws] [FitTheory] [Degree.PairTheory]

theorem price_time (hx : x.Near ext r) {Y : Bank} (hy : Y.Plain) {p} (py : Price p Y) :
    Price (p - 2*Vv) (x.timeMap Y) := by
  intro i
  unfold Sh.timeMap
  split
  · exact .zero
  · rename_i hi
    have c := plain hx i
    have e := price_budPair (hy.site i) (c.retain.time _) (py i)
      ((c.actions (price_X hx i)).time ((hx.ledger.scales i).mono (by price [])))
      (price_lam hx i)
    exact ((time_scale hx hi).mul e).mono (by price [])

variable [HullLaw] [OptNorm] [SecNorm] [Tidy] [Portal] [Degree.DivisionProfile] [Pr.Marking]
  [SingleTheory] [TruncTheory] [Turn] [TurnLaw]

theorem time_error (hx : x.Coast r) (hp : Credible p) :
    Price (0.3 * Ar) (x.timeMap (x.split p) - x.f) := by
  intro i
  rw [Pi.sub_apply, Sh.timeMap]
  split
  · subst i
    rw [hx.self_regular.primary.1, sub_zero]
    exact .zero
  · rename_i hi
    rw [sub_eq_add_neg, ← time_cancel hx.near, ← mul_add]
    exact ((time_scale hx.near hi).mul (clock_error hx.safe hp hi)).mono (by price [])

end

end

/-! ## Holomorphy of the actual map -/

def cum (f : Site → K) (i : Site) : K :=
  ∫ᶻ j, (if j ≠ 0 ∧ j ≤ i then f j else 0) ∂siteZ

theorem lifts_cum [SiteTheory] {f : Site → K} (hf : Lifts f) : Lifts (cum f) :=
  liftsOn_siteZ (.if_then_else (.and (.site_ne (.snd .id) (.const _))
    (.site_le (.snd .id) (.fst .id))) ((LiftsOn.id.snd).post hf) (.const _))

theorem arc_cum [IntegrationTheory] [SiteTheory] {f : K → Site → K}
    (hf : ∀ t ∈ delta, Lifts (f t)) (ha : Arc f) : Arc (fun t => cum (f t)) := by
  intro i
  unfold cum
  refine arc_integralZ_finite (fun j _ => ?_) (fun t ht => .if_then_else
    (.and (.site_ne .id (.const _)) (.site_le .id (.const _))) (hf t ht) (.const _))
  by_cases h : j ≠ 0 ∧ j ≤ i
  · simp only [ite_eq_left h]; exact ha j
  · simp only [ite_eq_right h]; exact .const _

variable [Loft]

theorem arc_cols {x : K → Sh} (ax : Arc x) : Arc (fun t => (x t).cols) :=
  fun i => (((Sh.eye_t.arc ax) i).gsmul (.const _)).gadd
    (((Sh.eye_k.arc ax) i).gsmul (.const _)) |>.gadd
      (.gsum fun j _ => ((Sh.eye_ph.arc ax) i j).gsmul (.const _))

variable [Vapor] [Through] [RawAD] {r : ℝ}

section
variable {ext : Bool}

theorem lifts_torque [LoftLaws] [FitTheory] [Degree.PairTheory]
    {x : Sh} (hx : x.Near ext r) {Y : Bank} (hy : Y.Plain) :
    Lifts (x.torquePair Y) :=
  Bank.lifts_site_budPair hy ((plain_X hx).retain.spin _) hx.fits.lam

variable [ArcTheory] {x : K → Sh} (ax : Arc x) (hx : Set.MapsTo x delta (Sh.yard ext r))
include ax hx

theorem arc_u_inv (i : Site) : Arc (fun t => ((x t).u i)⁻¹) := by
  have p t (ht : t ∈ delta) := (hx ht).ledger.Δ
  simp only [Sh.u, mul_inv]
  exact (((RawAD.travel ax hx).Δ.inv (fun t ht => (p t ht).price)
    (p 0 zero_mem_delta).low).mul (.const _)).mul (.const _)

variable [LoftLaws] [FitTheory] [Degree.PairTheory]
  {Y : K → Bank} (ay : Arc Y) (hy : ∀ t ∈ delta, (Y t).Plain)
include ay hy

theorem arc_time : Arc (fun t => (x t).timeMap (Y t)) := by
  intro i
  unfold Sh.timeMap
  by_cases hi : i = 0
  · simp only [ite_eq_left hi]; exact .const _
  simp only [ite_eq_right hi, div_eq_mul_inv, mul_inv]
  have tr := RawAD.travel ax hx
  have p t (ht : t ∈ delta) := ((hx ht).ledger.mass i).2
  have a := (tr.σ i).inv (fun t ht => (p t ht).price) (p 0 zero_mem_delta).low
  have c t (ht : t ∈ delta) := plain (hx ht) i
  exact (tr.Δ.neg.mul ((a.mul (arc_u_inv ax hx i)).mul (.const _))).mul
    (arc_budPair (fun t ht => (hy t ht).site i) (fun t ht => (c t ht).retain.time _) (ay i)
      ((Sheaf.arc_actions (Sh.eye_X.arc ax i) c).time (tr.grid.arc.2 i)) (Sh.eye_lam.arc ax i))

theorem arc_load [SiteTheory] [IntegrationTheory] : Arc (fun t => (x t).loadMap (Y t)) := by
  have q : Arc (fun t => (x t).torquePair (Y t)) :=
    fun i =>
      have c t (ht : t ∈ delta) := plain (hx ht) i
      arc_budPair (fun t ht => (hy t ht).site i) (fun t ht => (c t ht).retain.spin _) (ay i)
        ((Sheaf.arc_actions (Sh.eye_X.arc ax i) c).spin (.const _)) (Sh.eye_lam.arc ax i)
  intro i
  unfold Sh.loadMap
  by_cases hi : i = 0
  · simp only [ite_eq_left hi]; exact .const _
  simp only [ite_eq_right hi, div_eq_mul_inv, mul_inv]
  have tr := RawAD.travel ax hx
  exact ((tr.Δ.neg.mul (tr.gap i)).mul (.mul (.const _) (arc_u_inv ax hx i))).mul
    (arc_cum (fun t ht => lifts_torque (hx ht) (hy t ht)) q i)

end

variable [HullLaw] [LoftLaws] [OptNorm] [SecNorm] [Tidy] [Portal] [Turn] [Wish] [MomentLaw] [TurnLaw]
  [Pr.Marking] [Degree.DivisionProfile] [Degree.SensorTheory] [SingleTheory]
  [FitTheory] [Degree.PairTheory] [SiteTheory] [ArcTheory] [IntegrationTheory]

theorem hol {p} (hr : r ∈ acres) (hp : Credible p) :
    Hol (Sh.act p) ((Sh.wallet r).ball hullSize Loft.o) := by
  intro x ax hx
  have h t (ht : t ∈ delta) := (Sh.Coast.wallet hr (hx ht)).safe
  have y : Set.MapsTo x delta (Sh.yard false r) := fun t ht => (h t ht).near
  have tr := RawAD.travel ax y
  have ag : Arc (fun t => (x t).g) := tr.scale.gsmul (.const _)
  have ah : Arc (fun t => (x t).h) := tr.scale.gsmul (.const _)
  have mv := Sh.move ax y
  have occ t (ht : t ∈ delta) := (y ht).occ
  have l := Sh.eye_lam.arc ax
  have pack : Arc (fun t => (x t).G p) :=
    mv.divG (fun t ht => day (h t ht) hp) (fun n => (n (helm_marks p)).elim) l occ
  have split : Arc (fun t => (x t).split p) :=
    pack.gadd (arc_addCol (fun _ ht => voyage (y ht)) ax ag)
  have s := mv.divSensor (fun _ ht => (y ht).day_deck) l occ
  have u : Arc (fun t => (x t).U (x t).g 0) :=
    ((RawAD.fields_arc ax y ag).1 0).congr (fun _ ht => (U_zero (y ht)).symm)
  have m := MomentLaw.targets_arc (acres_tier hr) (fun _ ht => (y ht).input)
    (Sh.eye_W.arc ax) ag ah
  exact RResid.arc_iff.mpr ⟨split.gadd (arc_cols ax),
    arc_time ax y split (fun t ht => plain_split (h t ht) hp),
    arc_load ax y pack (fun t ht => plain_G (h t ht) hp),
    tr.moment.gsub m, s.gadd u⟩

end

section
open ZoomCalc Screen SingleTheory Wave.Spin
open scoped Matrix

/-! ## Feature laws

Check the symmetries and analytic requirements to invoke spin averaging.
Important that this applies to *both* levels of truncation, giving
tilt-weighted estimates on differences.
-/

section
variable [Zoom]

theorem axis : axisZ = arr3 (0 : K) 0 1 := ext3 rfl rfl rfl

theorem az_of_cross {v : Fin 3 → K} (h : cross3 axisZ v = 0) (t : K) :
    KS3.rotate (KS3.az t) *ᵥ v = v := by
  rw [axis] at h
  have a := congrFun h 0
  have b := congrFun h 1
  simp [cross3] at a b
  rw [KS3.az_mulVec]
  exact ext3 (by simp [a, b]) (by simp [a, b]) rfl

theorem cross_axis (s : K) : cross3 axisZ (s • axisZ) = 0 := by
  rw [axis]
  apply ext3 <;> simp [cross3]

theorem az_axis (t : K) : KS3.rotate (KS3.az t) *ᵥ axisZ = axisZ :=
  az_of_cross (by simpa using cross_axis 1) t

end

variable [Request] [Design] [Block] [Loom] [Loft]
variable {p : Option Pilot} {v : Boat} {lam : Dose} {plate : Tray}

theorem truncated (h : Fair v lam plate) : v.Truncated lam :=
  h.deck.truncated h.cabin h.occ

variable [OptNorm] [Tidy]

section
variable [ArcTheory] [Degree.SensorTheory] [LensTheory] [FitTheory]

theorem readout : Readout Boat.divSensor where
  arc mv a h := mv.divSensor (fun t ht => (h t ht).deck) a (fun t ht => (h t ht).occ)
  lifts mv h n := by
    choose plate g using h
    exact (LiftsOn.pair .id (.const n)).post
      ((mv.divSensor (fun t _ => ⟨_, _, (g t).deck⟩)
        ((LiftsOn.id.snd).post (g 0).occ.lifts) (fun t _ => (g t).occ)).mono
          (by simp))
  phase h _ := h.deck.divSensor_phase h.occ _
  rotate h _ := h.deck.divSensor_rotate h.axial h.occ
  reindex h g := fun s => h.deck.divSensor_reindex g.deck s h.occ
  ghost h g s := h.deck.divSensor_ghost g.deck s h.occ g.occ

theorem bound_readout : Bound (-lumen) Boat.divSensor :=
  fun h => h.deck.divSensor_price h.occ

end

variable [SecNorm] [Portal]

abbrev gradient (p : Option Pilot) (v : Boat) := v.divG (helm p)

section
variable [FitTheory] [Pr.Marking]

omit [Portal] in
theorem permission (hp : Credible p) (h : Fair v lam plate) :
    v.Divide (helm p) plate false 1.1 :=
  divide h.deck h.ridge hp

variable [Degree.DivisionTheory]

theorem feature (hp : Credible p) : Feature (gradient p) where
  arc mv a h := mv.divG (fun t ht => permission hp (h t ht))
    (fun n => (n (helm_marks p)).elim) a (fun t ht => (h t ht).occ)
  joint mv h := by
    choose plate g using h
    exact mv.divG (fun t _ => ⟨_, _, _, permission hp (g t)⟩)
      ((LiftsOn.id.snd).post (g 0).occ.lifts) (fun t _ => (g t).occ)
  plain h := (permission hp h).plain_divG h.occ
  phase h g := (permission hp h).divG_phase (permission hp g) h.occ
  rotate h g := (permission hp h).divG_rotate h.axial
    (fun t => let ⟨_, k⟩ := g t; ⟨_, _, permission hp k⟩) h.occ
  reindex h g s := (permission hp h).divG_reindex (permission hp g) s h.occ
  ghost h g s := (permission hp h).divG_ghost (permission hp g) s h.occ g.occ

theorem closed (hp : Credible p) : Closed (gradient p) :=
  fun a b e h g => Boat.green_divG a b e (fun t ht => permission hp (h t ht))
    (fun t ht => permission hp (g t ht)) (h 0 zero_mem_delta).occ

theorem bound (hp : Credible p) : Bound (-(c 125 : ℝ)) (gradient p) :=
  fun h => ((permission hp h).price h.occ).mono (by price [])

end

section
variable [Through] [TruncTheory]

abbrev trunc (full : Bool) (v : Boat) := v.Gtr full

theorem feature_trunc [FitTheory] (full) : Feature (trunc full) where
  arc mv a h := (TruncTheory.motion (fun t ht => truncated (h t ht)) mv a).tr full
  joint mv h := by
    choose plate g using h
    exact (TruncTheory.joint (fun t _ => truncated (g t)) mv
      ((LiftsOn.id.snd).post (g 0).occ.lifts)).tr full
  plain h := by
    have f := (TruncTheory.graded h.deck h.cabin).tr full h.occ (h.deck.stays_full _)
    exact Bank.MatchGrid.plain {
      tier := h.deck.tier, valid := h.deck.valid
      tight := f.tight h.deck.full
      absent := fun i e => (TruncTheory.point (truncated h)).tr_zero full i (h.deck.absent i e) }
  phase h g :=
    (TruncTheory.symmetry (truncated h) (truncated g)).phase full _ rfl rfl rfl rfl
  rotate h g t :=
    let ⟨_, k⟩ := g t
    (TruncTheory.symmetry (truncated h) (truncated k)).act full _ _ rfl rfl rfl rfl
      (az_of_cross h.axial t).symm rfl
  reindex h g s :=
    (TruncTheory.symmetry (truncated h) (truncated g)).reindex full _ s.lifts s.symm s.d0 s.Ω s.x
      (fun i _ => ⟨s.q i, s.u i, s.ν i, rfl⟩)
  ghost h g s he :=
    (TruncTheory.symmetry (truncated h) (truncated g)).ghost full s.d0 s.Ω s.x fun i hi => by
      have e := mt (g.deck.absent i) hi
      exact ⟨s.q i e, s.u i e, s.ν i e, he i (s.x ▸ hi)⟩

end

end

section
open ZoomCalc Screen SingleTheory Wave.Spin

variable [Request] [Design] [Block] [Loom] [Loft]

/-- Spin-weighted accuracy on a packet quantity at a station input. -/
structure Feather (p : ℝ) (Y : Bank) : Prop where
  plain : Y.Plain
  price : Price p Y
  tip : Tipped (p - 0.001*Jj) Y
  slow : SpinSlow Y

variable [Vapor] [Through] [RawAD] [HullLaw] [LoftLaws]
  {x : Sh} {r : ℝ} {p : Option Pilot} (hx : x.Coast r)
include hx

theorem fair : Fair x.day x.lam Loft.tray where
  deck := hx.near.day_deck.mono (acres_tier hx.tier).2 le_rfl
  ridge := x.sloop_one ▸ hx.safe.ridge .one
  cabin := cabin hx.near
  occ := hx.near.occ
  axial := cross_axis _

variable [Script] [SpinLaw]

theorem feather {p Y} (hy : Feature Y) (b : Bound p Y) :
    Feather p (Y x.day x.lam) :=
  ⟨hy.plain (fair hx), b (fair hx), SpinLaw.tipped hx hy b, SpinLaw.slow hx hy b⟩

variable [OptNorm] [SecNorm] [Tidy] [Portal] [FitTheory] [Pr.Marking] [Degree.DivisionTheory]

theorem feather_G (hp : Credible p) : Feather (-(c 125 : ℝ)) (x.G p) :=
  feather hx (feature hp) (bound hp)

theorem feather_screen (hp : Credible p) :
    Feather (life - c 130 * lumen) (x.G p - x.G none) :=
  feather hx ((feature hp).sub (feature .none)) (fun h =>
    ((permission hp h).price_sub_natural h.occ).mono (by price []))

theorem feather_two {q q' : Pilot} (hq : q.Worthy) (hq' : q'.Worthy) :
    Feather (2 * life - c 130 * lumen)
      (x.G (some q) - x.G none - (q.mass/q'.mass) • (x.G (some q') - x.G none)) :=
  feather hx (((feature (.some hq)).sub (feature .none)).sub
    (((feature (.some hq')).sub (feature .none)).smul (q.mass/q'.mass))) (fun h =>
      ((permission (.some hq) h).price_sub_pair (permission (.some hq') h) h.occ).mono (by price []))

variable [TruncTheory]

theorem feather_fine (hp : Credible p) : Feather (1.1 * Vv) (x.G p - x.day.Gtr true x.lam) :=
  feather hx ((feature hp).sub (feature_trunc true)) (fun h =>
    (TruncTheory.divided (permission hp h) h.cabin h.occ).tr)

theorem feather_coarse (hp : Credible p) : Feather (0.9 * Vv) (x.G p - x.day.Gtr false x.lam) :=
  feather hx ((feature hp).sub (feature_trunc false)) (fun h =>
    (TruncTheory.divided (permission hp h) h.cabin h.occ).coarse)

end

open ZoomCalc Screen SingleTheory Flux

/-! ## Slowness of the comparison

On each active window spin packets back to the slowly varying frame.
Angular compensation fields used on-coast are axisymmetric, so
their action on packets commutes with this. Time and load readings
also commute; for the cumulative sums use discrete antidifference.
-/

section
variable [Zoom]

def Axial (Y : Trio) : Prop :=
  ∀ θ, Y.act (KS3.az θ) = Y

theorem axial {f g : KS2 → K} (hf : KS2.Axial f) (hg : KS2.Axial g) :
    Axial (.mk f g 0) := by
  intro θ
  simp only [Trio.act, Trio.mk_third, Pi.zero_apply, Matrix.mulVec_zero,
    Trio.mk_first, Trio.mk_second]
  have e : (KS3.az θ)⁻¹ = KS3.az (-θ) := inv_eq_of_mul_eq_one_right (by
    rw [← azimuth_add, add_neg_cancel, azimuth_zero])
  rw [e]
  exact Trio.ext (funext (hf _)) (funext (hg _)) rfl

end

variable [Request] [Design] [Block] [Loom]

section
variable [SingleTheory] {Y : Trio} (h : Axial Y) (hy : Y.Good 1.1)
include h hy

theorem bend_turn {X : Sheaf} (hx : X.Plain) (w t) :
    Sheaf.turn w t (Y.bend X) = Y.bend (Sheaf.turn w t X) := by
  rw [Sheaf.turn, ← bends.act _ _ hy hx, h]

theorem bend_tip [FitTheory] {X : Sheaf} (hx : X.Plain)
    {p q s w} (px : Sheaf.Tilt q s w X) (py : Price p Y) :
    Sheaf.Tilt (p + q - Single.fee) s w (Y.bend X) := by
  intro t
  rw [bend_turn h hy hx]
  by_cases hs : s = 0
  · subst s
    rw [(Sheaf.tilt_zero_iff ..).mp px, sub_self]
    exact PriceTilt.zero
  have g := (hx.act (KS3.az t) (t • w))
  apply (priceTilt_iff hs).2
  have pz : Price q (s⁻¹ • (Sheaf.turn w t X - X)) := (priceTilt_iff hs).1 (px t)
  have e := (bends.add_right hy (g.sub hx) hx)
  rw [sub_add_cancel] at e
  rw [Sheaf.turn, e, add_sub_cancel_right, ← bends.smul_right _ hy (g.sub hx)]
  exact price_bend hy ((g.sub hx).smul _) py pz

end

variable [Loft]

theorem spin_add [FitTheory] {X Y} (hx : SpinSlow X) (hy : SpinSlow Y) :
    SpinSlow (X + Y) :=
  fun i hi => ((hx i hi).add (hy i hi)).congr (fun _ _ _ => (Sheaf.act_add ..).symm)

theorem slow_field {f g : Site → KS2 → K} (hf : Slow f) (hg : Slow g) :
    Slow (fun i => Trio.mk (f i) (g i) 0) :=
  fun i hi => (hf i hi).map₂ (hg i hi) (fun a b => Trio.mk a b 0)
    (Trio.arc_iff.mpr ⟨hf.arc hi, hg.arc hi, Arc.const (0 : KS2 → Fin 3 → K)⟩)

section
variable [Vapor] [Through] [RawAD] [LoftLaws] [HullLaw] [FitTheory]
  [PlayLaw] {x : Sh} {r : ℝ} (hx : x.Coast r)
include hx

def un (X : Bank) (j : Site) := j.unturn (X j)

omit [Vapor] [Through] [RawAD] [FitTheory] [PlayLaw] in
theorem slow_X : SpinSlow x.X := hx.self_regular.spin

theorem plain_clock {i : Site} (hi : Active i) :
    ∀ t ∈ delta, Sheaf.Plain (i.clock (un x.X) t) :=
  fun _ => clock_plain (slow_X hx) (plain hx.near) (price_X hx.near) hi

theorem slow_bend [SingleTheory] {Y : Site → Trio} {p}
    (hy : ∀ i, (Y i).Good 1.1) (a : ∀ i, Axial (Y i)) (s : Slow Y) (b : Price p Y) :
    SpinSlow (fun i => (Y i).bend (x.X i)) := by
  intro i hi
  refine ((s i hi).map₂ (slow_X hx i hi) Trio.bend ?_).congr
    (fun _ _ _ => (bend_turn (a _) (hy _) (plain hx.near _) _ _).symm)
  exact bends.arc (fun _ => clock_solid (trios.solid (by norm_num)) s hy b hi)
    (plain_clock hx hi) (s.arc hi) ((slow_X hx i hi).arc)

end

section
variable [Vapor] [Through] [Script] [PlayedAD] [Turn]
  {x : Sh} {r : ℝ} (hx : x.Coast r)
include hx

theorem slow_tweak : Slow (tweak x x.g) :=
  slow_field (hx.waft.angular_slow _).1
    (fun i hi => (hx.waft.u i hi).smul ((hx.waft.angular_slow _).2 i hi))

theorem slow_tiny [ElemTheory] : Slow (tiny x x.g) := by
  apply slow_field _ (fun i hi => (hx.waft.u i hi).smul ((hx.waft.angular_slow _).2 i hi))
  intro i hi
  refine (Plays.of_apply fun _ => (hx.waft.pot i hi).sub (hx.calm.waft.pot i hi)).add
    (((hx.waft.q i hi).map (fun q => K.sin (2*q)) ?_).smul (.const x.g))
  refine ((Arc.const _).mul (hx.waft.q.arc hi)).sin fun t ht => ?_
  rw [hx.waft.q.read_zero hi, ← mul_sub]
  exact ((Price.ofNat 2).mul (hx.waft.q_clock hi t ht)).mono (by price [])

variable [TurnLaw]

theorem axial_tweak (i) : Axial (tweak x x.g i) :=
  axial (hx.waft.angular x.axial_g _).1 ((hx.waft.angular x.axial_g _).2.smul _)

theorem axial_tiny (i) : Axial (tiny x x.g i) :=
  axial ((KS2.Axial.const _).add (x.axial_g.smul _)) ((hx.waft.angular x.axial_g _).2.smul _)

variable [RawAD] [HullLaw] [LoftLaws] [FitTheory] [SingleTheory] [PlayLaw]
  [OptNorm] [SecNorm] [Tidy] [Portal] [Pr.Marking] [Degree.DivisionTheory] [SpinLaw] {p : Option Pilot}

theorem slow_split (hp : Credible p) : SpinSlow (x.split p) := by
  have v := voyage hx.near
  rw [Sh.split, ← funext v.tweak_bend]
  exact spin_add (feather_G hx hp).slow
    (slow_bend hx v.good' (axial_tweak hx) (slow_tweak hx) v.bound)

/-- Coarse packet error with inclination. The error against zeroth-order truncation
is a spin feature so inherits the tilt gain. The remaining error is the tiny field
acting on a tipped packet; the same gain here since the field is axial. -/
theorem packet_spin [TruncTheory] [ElemTheory] (hp : Credible p) :
    SpinSlow (x.split p + x.cols - x.packet) ∧
    Tipped (0.3 * Ar) (x.split p + x.cols - x.packet) := by
  have v := voyage hx.near
  have e : x.split p + x.cols - x.packet =
      (x.G p - x.day.Gtr false x.lam) + (fun i => (tiny x x.g i).bend (x.X i)) := by
    funext i
    have a := v.packet_match 1 i
    rw [Sh.sloop_one, one_mul] at a
    rw [Pi.sub_apply, Pi.add_apply, Sh.packet, Sh.split, add_sub_add_right_eq_sub,
      Pi.add_apply, Pi.add_apply, Pi.sub_apply]
    change _ = _ + (tiny x x.g i).bend (x.X i)
    rw [add_sub_assoc, sub_add_eq_add_sub, add_sub_assoc]
    congr 1
    exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm, a, add_comm]; rfl)
  have s := feather_coarse hx hp
  rw [e]
  refine ⟨spin_add s.slow (slow_bend hx v.tiny_good (axial_tiny hx) (slow_tiny hx) v.tiny_price), ?_⟩
  intro i
  have d := bend_tip (axial_tiny hx i) (v.tiny_good i) (plain hx.near i)
    (hx.self_regular.tip i) (v.tiny_price i)
  exact ((s.tip i).mono (by price [])).add (d.mono (by price []))

end

section
variable [FitTheory]

theorem spin_time [Degree.PairTheory] {X Y : Bank} (xc : X.Plain) (yc : Y.Plain)
    (j : Site) (l u) :
    budPair l (un Y j) (Sheaf.rTime u (un X j)) = budPair l (Y j) (Sheaf.rTime u (X j)) := by
  unfold un Site.unturn Sheaf.turn
  rw [← (xc.site j).rotation.time, budPair_act (yc.site j) ((xc.site j).retain.time _)]

theorem spin_turn [Degree.PairTheory] {X Y : Bank} (xc : X.Plain) (yc : Y.Plain)
    (j : Site) (l) :
    budPair l (un Y j) (Sheaf.rTurn axisZ (un X j)) = budPair l (Y j) (Sheaf.rTurn axisZ (X j)) := by
  have h := (xc.site j).rotation.spin (KS3.az (-j.spin)) ((-j.spin) • Loft.wind j) axisZ
  rw [az_axis] at h
  unfold un Site.unturn Sheaf.turn
  rw [← h, budPair_act (yc.site j) ((xc.site j).retain.spin _)]

end

section
variable [Vapor] [Through] [RawAD] [LoftLaws] [FitTheory] [Degree.PairTheory]
  {r : ℝ} {x : Sh} {Y : Bank}

section
variable {ext : Bool} (hx : x.Near ext r) (yc : Y.Plain)
include hx yc

theorem lifts_clock : Lifts (x.clockPair Y) :=
  let c := plain hx
  let a := hx.ledger.joint.X.actions (fun j _ => c j)
  liftsOn_budPair (fun j _ => yc.site j) (fun j _ => (c j).retain.time _)
    (yc.lifts.mono fun _ h => h.2) (a.time hx.ledger.grid.lifts_u) hx.fits.lam

theorem lifts_time : Lifts (x.timeMap Y) := by
  unfold Sh.timeMap
  simp only [div_eq_mul_inv, mul_inv]
  have l := hx.ledger
  have s := l.input.weights.lifts.inv (fun j _ => (l.mass j).1.ne')
  have u := l.grid.lifts_u.inv (fun j _ => (l.u_pos j).ne')
  exact .if_then_else (.site_eq .id (.const _)) (.const _)
    (.mul (.mul (.const _) (.mul (s.mul u) (.const _))) (lifts_clock hx yc))

theorem lifts_load [SiteTheory] : Lifts (x.loadMap Y) := by
  unfold Sh.loadMap
  simp only [div_eq_mul_inv, mul_inv]
  have l := hx.ledger
  have u := l.grid.lifts_u.inv (fun j _ => (l.u_pos j).ne')
  exact .if_then_else (.site_eq .id (.const _)) (.const _)
    (.mul (.mul (.mul (.const _) l.output.gap_lifts) (.mul (.const _) u))
      (lifts_cum (lifts_torque hx yc)))

end

variable [PlayLaw] [HullLaw] (hx : x.Coast r) {p : ℝ} (yc : Y.Plain) (py : Price p Y)
  (s : SpinSlow Y)
include hx yc py s

theorem slow_torque : Slow (x.torquePair Y) := by
  intro i hi
  have uy : Slow (fun j => j.unturn (Y j)) := s
  have ux : Slow (un x.X) := slow_X hx
  have l := hx.self_regular.lam
  have bx := plain_clock hx hi
  refine ⟨_, arc_budPair (fun _ => clock_plain s yc.site py hi) (fun t ht => (bx t ht).retain.spin _)
    (uy.arc hi) ((Sheaf.arc_actions (ux.arc hi) bx).spin (.const axisZ)) (l.arc hi), ?_⟩
  intro n hn dn
  beta_reduce
  rw [l.read hi hn dn, uy.read hi hn dn, ux.read hi hn dn]
  exact spin_turn (plain_X hx.near) yc _ _

theorem slow_clock [Script] [PlayedAD] : Slow (x.clockPair Y) := by
  intro i hi
  have uy : Slow (fun j => j.unturn (Y j)) := s
  have ux : Slow (un x.X) := slow_X hx
  have l := hx.self_regular.lam
  have bx := plain_clock hx hi
  have u := hx.waft.u
  refine ⟨_, arc_budPair (fun _ => clock_plain s yc.site py hi) (fun t ht => (bx t ht).retain.time _)
    (uy.arc hi) ((Sheaf.arc_actions (ux.arc hi) bx).time (u.arc hi)) (l.arc hi), ?_⟩
  intro n hn dn
  beta_reduce
  rw [l.read hi hn dn, uy.read hi hn dn, u.read hi hn dn, ux.read hi hn dn]
  exact spin_time (plain_X hx.near) yc _ _ _

end

/-! ### Cumulative sums -/

omit [Loft] in
theorem cum_succ [SiteTheory] (f) {i k : Site} (h : (i : K) + 1 = k) :
    cum f k - cum f i = f k := by
  have ik : i < k := Site.coe_lt_coe.mp (h ▸ lt_add_one _)
  have nk : k ≠ 0 := ((Site.coe_le_coe.mp i.nonneg).trans_lt ik).ne'
  unfold cum
  rw [← integralZ_sub]
  refine Eq.trans (integralZ_congr' fun j _ => ?_) (siteZ_spike k _)
  rcases lt_trichotomy j k with g|g|g
  · have gi : j ≤ i := Site.coe_le_coe.mp (le_of_not_gt fun e =>
      (Site.coe_lt_coe.mpr g).not_ge (h ▸ i.int.add_one_le j.int e))
    simp [g.le, gi, g.ne]
  · subst j; simp [ik.not_ge, nk]
  · simp [g.ne', g.not_ge, (ik.trans g).not_ge]

section
variable [SiteTheory] [PlayLaw] [ArcTheory] {i : Site}

omit [Loft] in
private theorem plays_cum (paneSeries :
    ∀ n, IntK n → High (-slowRate) n → (i.offset n : K) = i + n)
    {f} (hf : Lifts f) (pf : PlaysAt slowRate i f) :
    PlaysAt slowRate i (cum f) := by
  have p := pace_pos.trans_le pace_slow
  refine PlaysAt.difference p paneSeries (lifts_cum hf) ?_
  have d : High (-slowRate) (1 : K) := Price.one.high (neg_neg_of_pos p)
  refine (pf.shift .one d).congr fun n hn dn => ?_
  beta_reduce
  rw [Site.offset_assoc (paneSeries n hn dn), add_comm (1 : K), cum_succ]
  rw [paneSeries n hn dn, paneSeries _ (hn.add .one) (dn.add d), add_assoc]

end

variable [Vapor] [Through] [RawAD] [LoftLaws] [HullLaw]
  [Script] [PlayedAD] [ArcTheory] {r : ℝ} {x : Sh} (hx : x.Coast r)
include hx

theorem slow_u_inv : Slow (fun i => (x.u i)⁻¹) := by
  intro i hi
  have a := hx.waft.u
  have ne := (hx.near.ledger.u_pos i).ne'
  have b : Arc (fun t => i.clock x.u t / x.u i) := by
    simp only [div_eq_mul_inv]
    exact (a.arc hi).mul (.const _)
  have c : Arc (fun t => (i.clock x.u t / x.u i)⁻¹) := by
    refine b.inv_of_price_sub (p := 0) (fun t ht => ?_) ?_
    · rw [a.read_zero hi, div_self ne]
      exact (hx.waft.u_clock hi t ht).mono (by price [])
    · rw [a.read_zero hi, div_self ne]
      exact ExactPrice.one.low
  refine ⟨_, (Arc.const (x.u i)⁻¹).mul c, fun n hn dn => ?_⟩
  beta_reduce
  rw [a.read hi hn dn, inv_div, div_eq_mul_inv, inv_mul_cancel_left₀ ne]

variable [PlayLaw] [FitTheory] [Degree.PairTheory] {Y : Bank} {p : ℝ}
  (yc : Y.Plain) (py : Price p Y) (s : SpinSlow Y)
include yc py s

theorem slow_time : Slow (x.timeMap Y) := by
  intro i hi
  have m := hx.near.ledger.mass
  have a := (hx.waft.mass i hi).inv (pace_pos.trans_le pace_slow) (fun _ _ _ => (m _).2.price)
    (m _).2.low
  refine ((Plays.const (-x.Δ) |>.mul ((a.mul (slow_u_inv hx i hi)).mul (.const gasSize⁻¹))).mul
    (slow_clock hx yc py s i hi)).congr fun n hn dn => ?_
  beta_reduce
  rw [Sh.timeMap, ite_eq_right ((PlayedAD.pane hi).offset hn dn).2.ordinary]
  simp only [div_eq_mul_inv, mul_inv]

theorem slow_load [SiteTheory] : Slow (x.loadMap Y) := by
  intro i hi
  have w := PlayedAD.pane hi
  have z := plays_cum (fun _ a b => (w.offset a b).1) (lifts_torque hx.near yc)
    (slow_torque hx yc py s i hi)
  refine ((((Plays.const (-x.Δ)).mul (hx.waft.gap i hi)).mul
    ((Plays.const (2 : K)⁻¹).mul (slow_u_inv hx i hi))).mul z).congr fun n hn dn => ?_
  beta_reduce
  rw [Sh.loadMap, ite_eq_right (w.offset hn dn).2.ordinary, div_eq_mul_inv, mul_inv]
  rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Bridge
