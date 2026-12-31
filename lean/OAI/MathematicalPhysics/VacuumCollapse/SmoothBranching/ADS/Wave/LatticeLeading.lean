module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeLedger
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MemKT
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Air
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Engine.Solve
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Leading station system and advance criterion

Reflecting proof; cf. `ADS`, station synthesis chapter (`isynth`).
`Sh.model` is an approximate system, with a reference solution
up to a small error (only in the moment vector). See
`LeadingAdvance` for the results including approximate right inverse.

We split the inversion problem in two.
* `Addresses`: solve the rows other than moments.
* `Transfers`: target the moments to positive gain keeping the
  other rows of good price as well.

We prove the combination principle here. In particular part of the
regularity bookkeeping for the inverse is relegated to the *forward*
estimates for the model, via differentiation in wallets.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

open Engine
variable [Request] [Design]

theorem Room.aisle (e : Room) : Set.Icc e.lo e.hi ⊆ acres :=
  Set.Icc_subset_Icc e.lo_mem.1 e.hi_mem.2

variable [Block] [Loom] [Loft]

/-! ## Calculus on the larger neighborhood -/

section
variable [HullLaw] [LoftLaws] {e : Bool} {r : ℝ} {x y : Sh}

theorem Sh.Near.mem_ball (hx : x.Near e r) :
    x ∈ (fitsWallet e r).ball apron Loft.o := by
  rw [← yard_eq hx.tier]
  exact hx

variable [ArcTheory] {E : Type} [AddCommGroup E] [Module K E]
  [Prices E] [Arcs E] [Gauze E] {b p : ℝ}

theorem Sh.Near.lip (hx : x.Near e r) (hy : y.Near e r) (hp : Price p (x-y))
    (f : Sh → E) (hf : Hol f (yard e r))
    (hb : ∀ z, Near e r z → Price b (f z)) :
    Price (b + (p - apron)) (f x - f y) := by
  have h : OnBall (fitsWallet e r) (.cash E) apron b f Loft.o := by
    apply OnBall.of_bound <;> rw [← yard_eq hx.tier]
    · exact hf
    · exact hb
  exact (h.lip hx.mem_ball hy.mem_ball
    ((fitsWallet_iff hx.tier).mpr ⟨hx.fits.sub hy.fits hx.tier, hp⟩)).price

end

/-! ## Occupation cone -/

namespace Sh

theorem cone_of_lam (e : Room) {x : Sh} (h : x.lam = 0) : x ∈ cone e := by
  intro i
  rw [h]
  exact ⟨le_rfl, fun _ => rfl⟩

theorem cone_ok (e : Room) : Cone (cone e) where
  zero := cone_of_lam e rfl
  add hx hy i := by
    rw [add_lam, Pi.add_apply]
    exact ⟨add_nonneg (hx i).1 (hy i).1,
      fun h => by rw [(hx i).2 h, (hy i).2 h, add_zero]⟩
  smul hc hx i := by
    rw [smul_lam, Pi.smul_apply, smul_eq_mul]
    exact ⟨mul_nonneg hc (hx i).1, fun h => by rw [(hx i).2 h, mul_zero]⟩
  limit {s x} hs h i := by
    have hsi (p : ℝ) : ∃ n, Price p ((s n).lam i - x.lam i) :=
      let ⟨n,hn⟩ := (hs p).exists
      ⟨n, eye_lam.price hn i⟩
    constructor
    · rcases le_total 0 (x.lam i) with hx | hx
      · exact hx
      apply le_of_eq
      refine eq_of_price fun p => ?_
      obtain ⟨n,hn⟩ := hsi p
      exact hn.of_le (sub_nonneg.mpr hx) (sub_le_sub_right (h n i).1 (x.lam i))
    · intro hi
      symm
      refine eq_of_price fun p => ?_
      obtain ⟨n,hn⟩ := hsi p
      rwa [(h n i).2 hi] at hn

end Sh

/-! ## Bookkeeping -/

namespace RResid

/-- The price part of `Regular`. -/
structure Bill (p : ℝ) (y : RResid) : Prop where
  price : Price p y
  tip : Tipped p y.pack
  tilt (i : Site) : PriceTilt p (Loft.tilt i ^ 2) (y.stress i)

structure Pure (y : RResid) : Prop where
  pack : y.pack = 0
  time : y.time = 0
  stress : y.stress = 0
  sensor : y.sensor = 0

variable {r p : ℝ} {y : RResid}

omit [Loft] in
theorem Pure.smul (h : Pure y) (a : K) : Pure (a • y) := by
  constructor <;> simp only [smul_pack, smul_time, smul_stress, smul_sensor, h.pack, h.time,
    h.stress, h.sensor, smul_zero]

variable [HullLaw]

theorem Bill.wallet (h : Bill p y) (hr : r ∈ acres) (hy : (RResid.wallet r).Has y) :
    RResid.wallet r p y :=
  let ⟨_,h0⟩ := hy
  (wallet_iff hr).mpr
    { (wallet_iff hr).mp h0 with
      price := h.price
      tip := h.tip
      tilt := h.tilt }

theorem Pure.bill (h : Pure y) (hy : Price p y.moment) : Bill p y := by
  have hz : Regular baseTier p 0 := (HullLaw.residuals base_mem_acres).zero
  constructor
  · rw [price_iff, h.pack, h.time, h.stress, h.sensor]
    exact ⟨.zero, .zero, .zero, hy, .zero⟩
  · rw [h.pack]; exact hz.tip
  · rw [h.stress]; exact hz.tilt

end RResid

/-- Correct all but moment rows, at no occupation cost. -/
def Addresses (L : Sh → RResid) : Prop :=
  ∀ r ∈ acres, ∀ y, RResid.wallet r 0 y →
    ∃ v : Sh, Sh.wallet r (-c 46) v ∧ v.lam = 0 ∧ (y - L v).Pure

/-- Correct moment rows approximately while preserving others approximately. -/
def Transfers (L : Sh → RResid) : Prop :=
  ∀ (e : Room) (r s), e.lo ≤ r → r < s → s ≤ e.hi →
    ∀ y, RResid.wallet r 0 y → y.Pure →
      ∃ v ∈ Sh.cone e, Sh.wallet s (-c 69) v ∧ RResid.Bill (c 60) (L v - y)

section Combination
variable [ArcTheory] [HullLaw]

theorem Addresses.advances {f : Sh → RResid}
    (hb : ∀ r ∈ acres,
      OnBall (Sh.wallet r) (RResid.wallet r) hullSize (-c 48) f Loft.o)
    (hm : ∀ r ∈ acres, ∀ v, Sh.wallet r (-c 46) v →
      Price (-c 49) (difZ f Loft.o v).moment)
    (ha : Addresses (difZ f Loft.o))
    (ht : Transfers (difZ f Loft.o))
    (e : Room) :
    Advances Sh.wallet RResid.wallet (Sh.cone e) e.lo e.hi (c 70) 10 (difZ f Loft.o) := by
  intro r s hr hrs hs y hy
  have hr' := e.aisle ⟨hr, hrs.le.trans hs⟩
  have hs' := e.aisle ⟨hr.trans hrs.le, hs⟩
  obtain ⟨v, hv, hv0, h⟩ := ha r hr' y hy
  let z := y - difZ f Loft.o v
  have hz : RResid.wallet r (-c 49) z := by
    have hm' : Price (-c 49) z.moment :=
      ((RResid.eye_moment.price hy.price).mono (by price [])).sub (hm r hr' v hv)
    exact (h.bill hm').wallet hr' (hy.has.sub
      ((hb r hr').derivative Wallet.ball_self hv).has)
  have hz' := hz.smul (.mon (c 49))
  rw [add_neg_cancel] at hz'
  obtain ⟨w, hc, hw, he⟩ := ht e r s hr hrs hs _ hz' (h.smul _)
  replace he := he.wallet hs' (((hb s hs').derivative Wallet.ball_self hw).has.sub
    (hz'.incl (RResid.wallet_mono hr' hs' hrs.le)).has)
  have hv' := hv.incl (Sh.wallet_mono hr' hs' hrs.le)
  have hw' := hw.smul (.mon (-c 49))
  refine ⟨_, (Sh.cone_ok e).add (Sh.cone_of_lam e hv0)
    ((Sh.cone_ok e).smul (mon_pos _).le hc),
    (hv'.mono (by price [])).add (hw'.mono (by price [])), ?_⟩
  rw [(hb s hs').difZ_add Wallet.ball_self hv'.has hw'.has,
    (hb s hs').difZ_smul Wallet.ball_self hw.has,
    add_comm, ← sub_sub_eq_add_sub]
  have hlast := he.smul (.mon (-c 49))
  rw [smul_sub, mon_neg, inv_smul_smul₀ (mon_pos _).ne'] at hlast
  rw [mon_neg]
  exact hlast.mono (by price [])

end Combination

/-! ## The cheaper moment bound -/

omit [Loft] in
theorem Sh.arc_calm {x : K → Sh} (h : Arc x) : Arc (fun t => (x t).calm) :=
  let ⟨a,b,d,e,_,f⟩ := arc_iff.mp h
  arc_iff.mpr ⟨a,b,d,e,.const _,f⟩

variable [Vapor] [Through]

theorem Sh.calm_ball [HullLaw] [LoftLaws] [RawAD] {r} (hr : r ∈ acres) (ext : Bool) :
    OnBall (fitsWallet ext r) (.cash _) apron (-c 43) (fun x => x.calm.moment) Loft.o := by
  apply OnBall.of_bound
  · rw [← yard_eq hr]
    intro x hx h
    exact (RawAD.travel (arc_calm hx)
      (ext := ext) (r := r) (fun _ ht => RawAD.calm (h ht))).moment
  · rw [← yard_eq hr]
    exact fun _ h => (RawAD.calm h).ledger.moment_price

/-! ## Leading system -/

namespace Sh

/-- The station model residual. Potential discrepancies are computed
with gas force set to zero. -/
def model (x : Sh) : RResid where
  pack := x.packet
  time := x.f
  stress i := if i = 0 then 0 else (x.bulb i).stress
  moment := x.calm.moment
  sensor := WGeo.miss (x.bulb 0)

/-- Linearization at the reference layout. -/
abbrev L : Sh → RResid := difZ model Loft.o

end Sh

class LeadingAdvance : Prop where
  ball {r} : r ∈ acres →
    OnBall (Sh.wallet r) (RResid.wallet r) hullSize (-c 48) Sh.model Loft.o
  base {r} : r ∈ acres → RResid.wallet r (0.002 * Jj) (Sh.model Loft.o)
  advances (e : Room) :
    Advances Sh.wallet RResid.wallet (Sh.cone e) e.lo e.hi (c 70) 10 Sh.L

theorem leadingAdvance_of [ArcTheory] [HullLaw] [LoftLaws] [RawAD]
    (hb : ∀ r ∈ acres,
      OnBall (Sh.wallet r) (RResid.wallet r) hullSize (-c 48) Sh.model Loft.o)
    (h0 : RResid.wallet baseTier (0.002 * Jj) (Sh.model Loft.o))
    (ha : Addresses Sh.L) (ht : Transfers Sh.L) :
    LeadingAdvance := by
  refine ⟨fun {_} => hb _, fun hr =>
    h0.incl (RResid.wallet_mono base_mem_acres hr hr.1),
    Addresses.advances hb ?_ ha ht⟩
  intro r hr v hv
  have he := RResid.eye_moment.hasDifZ ((hb r hr).hasDifZ Wallet.ball_self hv.has)
  change HasDifZ (fun x : Sh => x.calm.moment) Loft.o v (Sh.L v).moment at he
  change Price _ (Sh.L v).moment
  rw [← he.difZ]
  exact ((Sh.calm_ball hr false).derivative Wallet.ball_self
    (hv.incl (Sh.wallet_le_fitsWallet false hr))).price.mono (by price [])

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
