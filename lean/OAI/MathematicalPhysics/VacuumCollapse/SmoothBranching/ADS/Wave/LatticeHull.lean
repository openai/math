module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeVapor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Fit
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Spaces and weights for the station equations

Reflecting proof; cf. `ADS`, station mechanics and synthesis chapters
(`imech`, `isynth`).

* `Sh.Fits` imposes basic bandwidth, row, liftability and symmetry
  conditions.
* `RResid` is the residual vector space for the regular station
  problem (including moments and potential target).
* The predicates `Regular` (on both spaces) use also **tilt weights**
  and **slowness**. In the wallet for inputs there's additionally
  the slice constraint.
* See also `Sh.Settled` for some conditions on the solutions we seek.

This file mostly provides vocabulary. In particular `wallet` definitions are made via
`walletWhere`, to avoid depending on proofs of closure properties here.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section

open ZoomCalc

/-! ## Wallet helper -/

section

variable [Zoom] {E : Type} [AddCommGroup E] [Module K E] [Prices E]
  [PriceGroup E] [PriceSMul K E]

open Classical in
def walletWhere (P : ℝ → E → Prop) : Wallet E :=
  if h : IsWallet P then ⟨P, h⟩ else .cash E

theorem walletWhere_iff {P : ℝ → E → Prop} (h : IsWallet P) {p} {x} :
    walletWhere P p x ↔ P p x := by
  rw [walletWhere, dite_eq_left h]

end

@[expose] section

variable [Request] [Design]

/-- Tier range containing all rooms. -/
def acres : Set ℝ := Set.Icc baseTier (1 + a₁)

theorem base_mem_acres : baseTier ∈ acres :=
  ⟨le_rfl, by unfold baseTier; price []⟩

theorem top_mem_acres : 1 + a₁ ∈ acres := ⟨base_mem_acres.2, le_rfl⟩

theorem acres_tier {r} (hr : r ∈ acres) : Tier r := by
  refine ⟨le_trans ?_ hr.1, hr.2.trans ?_⟩
  · unfold baseTier
    price []
  · price []

theorem Room.space (e : Room) : baseTier < e.lo ∧ e.lo < e.hi ∧ e.hi < 1 + a₁ := by
  unfold baseTier
  cases e <;> simp only [Room.lo, Room.hi] <;> price []

theorem Room.lo_mem (e : Room) : e.lo ∈ acres :=
  ⟨e.space.1.le, (e.space.2.1.trans e.space.2.2).le⟩

theorem Room.hi_mem (e : Room) : e.hi ∈ acres :=
  ⟨(e.space.1.trans e.space.2.1).le, e.space.2.2.le⟩

/-- Exponent for the main patch size in the regular station estimates. -/
abbrev hullSize : ℝ := 0.00001 * Jj

/-- Clock exponent for the corrected state (the reference can be slower). -/
abbrev slowRate : ℝ := 0.30 * Jj

variable [Block] [Loom]

/-! ## Residual vector -/

@[ext (iff := false)] structure RResid where
  /-- Packet equation. -/
  pack : Bank
  /-- Time row. -/
  time : Site → K
  /-- Flux row. -/
  stress : Site → K
  moment : MomentVec
  /-- Primary sensor plus compensation. -/
  sensor : KS2 → K

namespace RResid

def tuple : RResid ≃ Bank × (Site → K) × (Site → K) × MomentVec × (KS2 → K) where
  toFun x := (x.pack, x.time, x.stress, x.moment, x.sensor)
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

section

-- Instance search on this product may need to construct terms larger than the usual limit.

set_option synthInstance.maxSize 4096

-- Spell out operations to make reduction at projections cheaper.

instance : AddCommGroup RResid :=
  { tuple.addCommGroup with
    zero := ⟨0, 0, 0, 0, 0⟩
    add x y := ⟨x.pack + y.pack, x.time + y.time, x.stress + y.stress, x.moment + y.moment,
      x.sensor + y.sensor⟩
    sub x y := ⟨x.pack - y.pack, x.time - y.time, x.stress - y.stress, x.moment - y.moment,
      x.sensor - y.sensor⟩
    neg x := ⟨-x.pack, -x.time, -x.stress, -x.moment, -x.sensor⟩ }

instance : Module K RResid :=
  { tuple.addEquiv.module K with
    smul t x := ⟨t • x.pack, t • x.time, t • x.stress, t • x.moment, t • x.sensor⟩ }

instance : Prices RResid := Gauze.prices tuple
instance : Arcs RResid := Gauze.arcs tuple
instance : Gauze RResid := Gauze.equiv tuple

end

theorem price_iff {p} {x : RResid} : Price p x ↔
    Price p x.pack ∧ Price p x.time ∧ Price p x.stress ∧ Price p x.moment ∧
    Price p x.sensor := Iff.rfl

theorem arc_iff {x : K → RResid} : Arc x ↔
    Arc (fun s => (x s).pack) ∧ Arc (fun s => (x s).time) ∧ Arc (fun s => (x s).stress) ∧
    Arc (fun s => (x s).moment) ∧ Arc (fun s => (x s).sensor) := Iff.rfl

variable (x y : RResid) (a : K)

@[simp] theorem zero_pack : (0 : RResid).pack = 0 := rfl
@[simp] theorem add_pack : (x + y).pack = x.pack + y.pack := rfl
@[simp] theorem sub_pack : (x - y).pack = x.pack - y.pack := rfl
@[simp] theorem neg_pack : (-x).pack = -x.pack := rfl
@[simp] theorem smul_pack : (a • x).pack = a • x.pack := rfl

def eye_pack : Eye RResid Bank :=
  ⟨pack, add_pack, fun _ _ => rfl, fun h => h.1, fun h => h.1⟩

@[simp] theorem zero_time : (0 : RResid).time = 0 := rfl
@[simp] theorem add_time : (x + y).time = x.time + y.time := rfl
@[simp] theorem sub_time : (x - y).time = x.time - y.time := rfl
@[simp] theorem neg_time : (-x).time = -x.time := rfl
@[simp] theorem smul_time : (a • x).time = a • x.time := rfl

def eye_time : Eye RResid (Site → K) :=
  ⟨time, add_time, fun _ _ => rfl, fun h => h.2.1, fun h => h.2.1⟩

@[simp] theorem zero_stress : (0 : RResid).stress = 0 := rfl
@[simp] theorem add_stress : (x + y).stress = x.stress + y.stress := rfl
@[simp] theorem sub_stress : (x - y).stress = x.stress - y.stress := rfl
@[simp] theorem neg_stress : (-x).stress = -x.stress := rfl
@[simp] theorem smul_stress : (a • x).stress = a • x.stress := rfl

def eye_stress : Eye RResid (Site → K) :=
  ⟨stress, add_stress, fun _ _ => rfl, fun h => h.2.2.1, fun h => h.2.2.1⟩

@[simp] theorem zero_moment : (0 : RResid).moment = 0 := rfl
@[simp] theorem add_moment : (x + y).moment = x.moment + y.moment := rfl
@[simp] theorem sub_moment : (x - y).moment = x.moment - y.moment := rfl
@[simp] theorem neg_moment : (-x).moment = -x.moment := rfl
@[simp] theorem smul_moment : (a • x).moment = a • x.moment := rfl

def eye_moment : Eye RResid MomentVec :=
  ⟨moment, add_moment, fun _ _ => rfl, fun h => h.2.2.2.1, fun h => h.2.2.2.1⟩

@[simp] theorem zero_sensor : (0 : RResid).sensor = 0 := rfl
@[simp] theorem add_sensor : (x + y).sensor = x.sensor + y.sensor := rfl
@[simp] theorem sub_sensor : (x - y).sensor = x.sensor - y.sensor := rfl
@[simp] theorem neg_sensor : (-x).sensor = -x.sensor := rfl
@[simp] theorem smul_sensor : (a • x).sensor = a • x.sensor := rfl

def eye_sensor : Eye RResid (KS2 → K) :=
  ⟨sensor, add_sensor, fun _ _ => rfl, fun h => h.2.2.2.2, fun h => h.2.2.2.2⟩

end RResid

instance : Inhabited RResid := ⟨0⟩

/-! ## Slowness and tilt weights -/

def Site.spin (i : Site) : K := turnStep * (i : K)

variable [Loft]

/-- Slowness tested in non-axial windows. -/
def Slow {E : Type} [Arcs E] (f : Site → E) : Prop :=
  ∀ i, Loft.tilt i ≠ 0 → PlaysAt slowRate i f

def Site.unturn (i : Site) : Sheaf → Sheaf :=
  Sheaf.turn (Loft.wind i) (-i.spin)

/-- Slowness after rotating back by the unslow angle. -/
def SpinSlow (x : Bank) : Prop :=
  Slow (fun i => i.unturn (x i))

def Tipped (p : ℝ) (x : Bank) : Prop :=
  ∀ i, Sheaf.Tilt p (Loft.tilt i) (Loft.wind i) (x i)

/-! ## Wallets -/

namespace Sh

structure Fits (ext : Bool) (r : ℝ) (x : Sh) : Prop where
  X : Bank.Fits Loft.tray ext r x.X
  mobile (i : Site) : (Loft.tray i).Mobile r (x.lam i)
  W : EvenZ0 r x.W
  axial : KS2.Axial x.W
  lam : Lifts x.lam
  nu : Lifts x.nu
  f : Lifts x.f
  t : Lifts x.t
  k : Lifts x.k
  ph : Lifts x.ph

structure Regular (r p : ℝ) (x : Sh) : Prop where
  fits : Fits false r x
  price : Price p x
  tip : Tipped p x.X
  tilt (i : Site) : PriceTilt p (Loft.tilt i) (x.k i)
  vacant (i : Site) (j : Clr) : (Loft.tray i).flag j = 0 → x.ph i j = 0
  primary : x.f 0 = 0 ∧ x.k 0 = 0
  spin : SpinSlow x.X
  lam : Slow x.lam
  nu : Slow x.nu
  f : Slow x.f
  t : Slow x.t
  k : Slow x.k
  ph : Slow x.ph

def Slice (x : Sh) : Prop := Loft.slice (x.X 0) (x.nu 0)

def fitsWallet (ext : Bool) (r : ℝ) : Wallet Sh :=
  walletWhere (fun p x => Fits ext r x ∧ Price p x)

/-- Main input wallet for the station solver. -/
def wallet (r : ℝ) : Wallet Sh :=
  walletWhere (fun p x => Regular r p x ∧ Slice x)

/-- Cone for starting satellites in one room. -/
def cone (room : Room) : Set Sh :=
  {x | ∀ i, 0 ≤ x.lam i ∧ (Loft.room i ≠ some room → x.lam i = 0)}

end Sh

namespace RResid

structure Regular (r p : ℝ) (x : RResid) : Prop where
  price : Price p x
  pack : Bank.Fits Loft.tray false r x.pack
  tip : Tipped p x.pack
  spin : SpinSlow x.pack
  time_lifts : Lifts x.time
  stress_lifts : Lifts x.stress
  time : Slow x.time
  stress : Slow x.stress
  tilt (i : Site) : PriceTilt p (Loft.tilt i ^ 2) (x.stress i)
  primary : x.time 0 = 0 ∧ x.stress 0 = 0
  moment : MomentVec.OK r x.moment
  axial_moment : MomentVec.Axial x.moment
  sensor : EvenZ r x.sensor
  axial_sensor : KS2.Axial x.sensor

def wallet (r : ℝ) : Wallet RResid :=
  walletWhere (Regular r)

end RResid

/-! ## Closure -/

class HullLaw : Prop where
  fits_add {ext r x y} : r ∈ acres →
    Sh.Fits ext r x → Sh.Fits ext r y → Sh.Fits ext r (x + y)
  fits_smul {ext r x} : r ∈ acres →
    Sh.Fits ext r x → ∀ a : K, Sh.Fits ext r (a • x)
  fits_weaken {ext₁ ext₂ r s x} :
    Sh.Fits ext₁ r x → r ∈ acres → s ∈ acres → r ≤ s → ext₁ ≤ ext₂ → Sh.Fits ext₂ s x
  regular {r} : r ∈ acres → IsWallet (Sh.Regular r)
  fits {r ext} : r ∈ acres → IsWallet (fun p x => Sh.Fits ext r x ∧ Price p x)
  inputs {r} : r ∈ acres → IsWallet (fun p x => Sh.Regular r p x ∧ Sh.Slice x)
  residuals {r} : r ∈ acres → IsWallet (RResid.Regular r)
  residuals_weaken {r s p x} :
    RResid.Regular r p x → r ∈ acres → s ∈ acres → r ≤ s → RResid.Regular s p x

section
variable [HullLaw]

namespace Sh

variable {ext : Bool} {r s p : ℝ} {x y : Sh}

theorem fitsWallet_iff (hr : r ∈ acres) :
    fitsWallet ext r p x ↔ Fits ext r x ∧ Price p x :=
  walletWhere_iff (HullLaw.fits hr)

theorem wallet_iff (hr : r ∈ acres) :
    wallet r p x ↔ Regular r p x ∧ Slice x :=
  walletWhere_iff (HullLaw.inputs hr)

theorem Fits.zero (hr : r ∈ acres) : Fits ext r 0 :=
  ((HullLaw.fits (ext := ext) hr).zero (p := 0)).1

theorem Fits.add (hx : Fits ext r x) (hy : Fits ext r y) (hr : r ∈ acres) :
    Fits ext r (x + y) :=
  HullLaw.fits_add hr hx hy

theorem Fits.smul (hx : Fits ext r x) (hr : r ∈ acres) (a : K) :
    Fits ext r (a • x) :=
  HullLaw.fits_smul hr hx a

theorem Fits.neg (hx : Fits ext r x) (hr : r ∈ acres) : Fits ext r (-x) := by
  simpa only [neg_one_smul] using hx.smul hr (-1)

theorem Fits.sub (hx : Fits ext r x) (hy : Fits ext r y) (hr : r ∈ acres) :
    Fits ext r (x - y) := by
  simpa only [sub_eq_add_neg] using hx.add (hy.neg hr) hr

theorem Fits.weaken {ext' : Bool} (hx : Fits ext r x)
    (hr : r ∈ acres) (hs : s ∈ acres) (hrs : r ≤ s) (he : ext ≤ ext') :
    Fits ext' s x :=
  HullLaw.fits_weaken hx hr hs hrs he

theorem fitsWallet_mono (ext : Bool) : MonotoneOn (fitsWallet ext) acres := by
  intro _ hr _ hs hrs _ _ hx
  rw [fitsWallet_iff hr] at hx
  rw [fitsWallet_iff hs]
  exact ⟨hx.1.weaken hr hs hrs le_rfl, hx.2⟩

theorem Regular.weaken (hx : Regular r p x)
    (hr : r ∈ acres) (hs : s ∈ acres) (hrs : r ≤ s) :
    Regular s p x :=
  { hx with fits := hx.fits.weaken hr hs hrs le_rfl }

theorem wallet_mono : MonotoneOn wallet acres := by
  intro _ hr _ hs hrs _ _ hx
  rw [wallet_iff hr] at hx
  rw [wallet_iff hs]
  exact ⟨hx.1.weaken hr hs hrs, hx.2⟩

theorem wallet_le_fitsWallet (ext : Bool) (hr : r ∈ acres) :
    wallet r ≤ fitsWallet ext r := by
  intro p x hx
  rw [wallet_iff hr] at hx
  rw [fitsWallet_iff hr]
  exact ⟨hx.1.fits.weaken hr hr le_rfl (by cases ext <;> decide), hx.1.price⟩

variable {q : ℝ}

theorem Regular.mono (hx : Regular r p x) (hr : r ∈ acres) (hq : q ≤ p) :
    Regular r q x :=
  (HullLaw.regular hr).mono hx hq

theorem Regular.add (hx : Regular r p x) (hy : Regular r p y) (hr : r ∈ acres) :
    Regular r p (x+y) :=
  (HullLaw.regular hr).add hx hy

end Sh

namespace RResid

variable {r s p : ℝ} {x : RResid}

theorem wallet_iff (hr : r ∈ acres) :
    wallet r p x ↔ Regular r p x :=
  walletWhere_iff (HullLaw.residuals hr)

theorem Regular.weaken (hx : Regular r p x)
    (hr : r ∈ acres) (hs : s ∈ acres) (hrs : r ≤ s) :
    Regular s p x :=
  HullLaw.residuals_weaken hx hr hs hrs

theorem wallet_mono : MonotoneOn wallet acres := by
  intro _ hr _ hs hrs _ _ hx
  rw [wallet_iff hr] at hx
  rw [wallet_iff hs]
  exact hx.weaken hr hs hrs

end RResid
end

/-! ## Corrected layout -/

class TurnLaw [Turn] : Prop where
  cmd : EvenZ0 baseTier Turn.cmd
  imp : EvenZ0 baseTier Turn.imp
  cmd_price : Price (-c 48) Turn.cmd
  imp_price : Price (-c 48) Turn.imp
  cmd_axial : KS2.Axial Turn.cmd
  imp_axial : KS2.Axial Turn.imp

variable [Vapor] [Through] [Turn] [Wish]

/-- Conditions on the solution in regular or screening steps.
Contains some geometric requirements like meeting the moment target;
does not include equations for the actual field. -/
structure Sh.Settled (x : Sh) : Prop where
  regular : Sh.Regular Room.second.hi (0.001 * Jj) (x - Loft.o)
  slice : Sh.Slice (x - Loft.o)
  lam (i : Site) : 0 ≤ x.lam i
  support (i : Site) : x.lam i ≠ 0 →
    Loft.room i = some .first ∨ Loft.room i = some .second
  t : x.t = 0
  k : x.k = 0
  ph : x.ph = 0
  moment : x.moment = Wish.target x.W x.g x.h
  U : x.U x.g = 0
  U' : x.U' x.g = 0
  imp : x.fieldImpact = x.h

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
