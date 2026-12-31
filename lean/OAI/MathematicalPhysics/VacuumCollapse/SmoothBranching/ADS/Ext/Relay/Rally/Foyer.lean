module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rally.Key
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wax.RangeRamp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wallet.FacetCoin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.CapStage.Shelter
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Scale comparisons and chamber tools

We'll use the wallet (`Sealed`), and arithmetic from the year
pair (`Budget`). In particular when using chambers at age zero
we can ask for all high motions at chamber cost as well as the
structured motions at planar and radial pace.

Here also:

* Spending wallet protections through a leg.
* A simple criterion for a chamber, with no exposed depth.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rally

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc DSL Room Room.Zones Wax Heel Stave Silo
open Zinc (Iron)

open Room.CapStage

variable [Zoom]

theorem pace_equiv (F : Zones.Frame) : Equivalence F.pace := by
  unfold Zones.Frame.pace stride
  simp only [sub_div]
  refine ⟨fun x => by simp, fun h => ?_, fun h g => ?_⟩
  · simpa using And.intro h.1.neg h.2.neg
  · simpa using And.intro (g.1.add h.1) (g.2.add h.2)

theorem seed_low [Grain] : Low 0 (K.real Grain.p) :=
  (ExactPrice.real Grain.pos.ne').low

theorem seed [Grain] : K.real Grain.p ∈ Set.Ioc (0 : K) 0.1 := by
  have h : Grain.p ≤ 0.1 := Grain.tiny.trans (by norm_num)
  constructor
  · simpa using K.real_strictMono Grain.pos
  · exact (K.real_strictMono.monotone h).trans_eq (by norm_num [map_ofNat])

theorem cap_axis [Grain] [AxK.Theory] {x : KV 4}
    (hb : belt 0.385 x) (hh : hood (K.real Grain.p) 0.625 x) : 2 ≤ |x 3| :=
  le_trans (by norm_num : (2 : K) ≤ 2.1)
    (hood_axis hh (by norm_num) seed (thin_shell hb))

variable [Request] [Design] [Forecast] [Block]

/-- Budget for any lane. -/
structure Budget (c : Coupon) (μ : K) : Prop where
  credit : Wage.Credits c.dw c.y.slip c.z.slip
  coins : c.y.hall.Coins c.dw
  slow : μ ≠ 0
  solo (h : c.pair = false) : c.z = c.y

namespace Budget
variable {c : Coupon} {μ : K} (b : Budget c μ)
include b

theorem spin : Calendar.Stamp (Wage.sp c.dw) c.y.hall.s := b.coins.s

theorem sp : 0 ≤ Wage.sp c.dw := b.credit.current.motion.1

theorem palm : feeAngle c.dw ≤ Wage.palm c.dw c.y.slip := by
  have y := b.credit.current
  unfold feeAngle Wage.palm
  split
  · exact le_rfl
  next h =>
    eprice [y.x_base, y.nonneg, y.wide_steep (by omega), c.y.slip.pos]

theorem pace [AxK.Theory] {x y : Pin} {t p}
    (cost : t + Wage.sp c.dw ≤ p) (h : High p (y-x)) :
    Zones.Frame.pace ⟨c.y.hall.s, t⟩ x y :=
  ⟨h.mono ((le_add_of_nonneg_right b.sp).trans cost),
    ((high_srad_sub h.snd).div b.spin.low).mono (le_sub_iff_add_le.mpr cost)⟩

variable (age : c.y.slip.age = 0)
include age

theorem one : c.dw = 1 :=
  b.credit.current.startup (by rw [age]; decide)

theorem scale : Calendar.Stamp 1 c.y.hall.d :=
  (b.one age) ▸ b.coins.d

theorem funds : 2 * s 500 + 2 * Wage.sp c.dw ≤ c.y.slip.x := by
  eprice [b.one age, b.credit.current.x_base, c.y.slip.pos]

theorem pays {t : ℝ} (le : t ≤ s 500) :
    t + Wage.sp c.dw ≤ c.y.slip.x :=
  (add_le_add (le.trans (by eprice [])) (le_mul_of_one_le_left b.sp one_le_two)).trans (b.funds age)

end Budget

variable {c : Coupon} {μ : K}

theorem fresh_hol (b : Budget c μ) (fresh : c.Fresh)
    (d) {x : Pin} {t : ℝ} (pos : 0 ≤ t)
    (seat : (0.04 ≤ c.y.hall.R x.2 ∧ T.sVal ≤ t) ∨ 2 ≤ |x.2 3|) :
    Hol (Function.uncurry (c.day d).nom) (disc t x) := by
  rw [show c.day d = c.y by cases d; rfl; exact b.solo fresh.solo]
  rcases seat with h|h
  · exact (fresh.dawn _ h.1 _).mono (disc_anti h.2)
  · exact (fresh.hood _ h _).mono (disc_anti pos)

/-! ## Leg facts -/

variable [Grain] [Peaks] [PiecerAll] [Iron]

section
variable [Press] [Head] [Harmony]
variable {a : Take} {d e : Bool} {v : K} {l : Launch K} {s t : K}

theorem Leg.sways (scope : a.Scope c d) (h : Leg (a.half e) v l s t) :
    Wallet.sways (c.day d) v a.role.rank
      (point (a.half e) v l s).2 (point (a.half e) v l t).2 := by
  refine ⟨_, _, a.in_cells.mpr scope.plays, rfl, e, ?_⟩
  rw [Wallet.stave, ← scope.eq, a.press_stave]
  exact scope.clean.swoop_at h.first.pos h.last.pos h.gate

theorem alive (scope : a.Scope c d)
    (on : Bright ((a.half e v).light (l, s))) :
    Wallet.alive (c.day d) v a.role.rank (point (a.half e) v l s).2 := by
  refine ⟨_, _, a.in_cells.mpr scope.plays, rfl, .inr ⟨e, ?_⟩⟩
  rw [Wallet.stave, ← scope.eq, a.press_stave]
  exact ⟨(l, s), on.pos, rfl⟩

def polarPocket : Set Pin :=
  {x | x.2 ∈ Wallet.cap 0.385 0.625}

variable [Loom] [Facia]

omit [Head] [Harmony] [PiecerAll] [Iron] in
theorem harbor (w : Wallet.Sealed c) (v) :
    Wallet.Harbor c v (Wallet.cap 0.385 0.625) :=
  w.cap v (by constructor <;> norm_num) (by constructor <;> norm_num)

theorem polar_secure (w : Wallet.Sealed c) (age : c.y.slip.age = 0)
    (scope : a.Scope c d) :
    Secure (a.half e) polarPocket :=
  fun ⦃_ _ _ _⦄ h hp => (harbor w _).secure d _ (h.sways scope) hp (.inl age)

end

/-! ## Chamber criterion -/

section
variable (c μ)

/-- A chamber with simple geometry and no sharp interaction.
The pace box is already secured against all transmissions, and
is the goal used by the actors. -/
structure Calm (j : VenueLane) (i : Seal) (C : Chamber) : Prop where
  earned : i.earned c μ
  crop : i.crop = j.crop
  chooses (r : Role) : j.chooses r.rank → i.chooses r
  plain : i.exposed = false
  grid : Grid.pace C.frame = i.grid c μ
  charge {x : Pin} : x.2 ∈ C.region → i.charge c x
  seat {x : Pin} : x.2 ∈ C.region → Seated c x
  paid : C.frame.σ = c.y.hall.s ∧ C.frame.T + Wage.sp c.dw ≤ j.cost c
  hol (d) {x : Pin} : x.2 ∈ C.region →
    Hol (Function.uncurry (c.day d).nom) (disc C.frame.T x)
  stable {x y : Pin} : x.2 ∈ C.region → C.frame.pace x y → y.2 ∈ C.region
  secure {a : Take} {d} : a.Scope c d → j.chooses a.role.rank →
    ∀ e, Secure (a.half e) {x | x.2 ∈ C.region}

end

/-- Unexposed lane. -/
def quiet (C : Chamber) : Lane where
  toGrid := .pace C.frame
  pocket := {x | x.2 ∈ C.region}
  exposure := ∅
  depth := 0
  width := 0

variable {j : VenueLane} {i : Seal} {C : Chamber}

omit [Request] [Design] [Forecast] [Block] [Grain] [Peaks] [PiecerAll] [Iron] in
private theorem nudges : (quiet C).nudge = C.frame.pace :=
  funext fun _ => funext fun _ => propext ⟨And.left, fun h => ⟨h, False.elim⟩⟩

/-- Pay for a chamber. -/
theorem Calm.covered [AxK.Theory] (b : Budget c μ)
    (h : Calm c μ j i C) : Covered c μ j C.probes := by
  have eq : C.probes = (quiet C).probes := by
    rw [Lane.probes, nudges]
    rfl
  rw [eq]
  apply Permit.covered (i := i)
  exact {
    ok := ⟨pace_equiv _, fun hp g => ⟨h.stable hp g.1, Iff.rfl⟩,
      fun _ e => e.elim, fun _ e => e.elim, fun _ e => e.elim, fun _ e => e.elim⟩
    fine := by
      rw [nudges]
      intro x _ y hy
      have f : Zones.Frame.mk c.y.hall.s C.frame.T = C.frame := by rw [← h.paid.1]
      exact f ▸ b.pace h.paid.2 hy
    seat := h.seat
    nom := fun d _ ha => h.hol d ha.2.1 ha.1 (fun u hu => (ha.2.2 u hu).1.1)
    earned := h.earned
    grid := h.grid
    crop := h.crop
    charge := h.charge
    gate := by
      intro a d scope _ choose e
      refine ⟨False, ?_, h.secure scope choose _, False.elim⟩
      intro x _ _
      rw [nudges, Seal.goal, ← h.grid, h.plain]
      exact ⟨h.chooses _ choose, fun _ g => ⟨g, by simp⟩, fun _ _ => And.left⟩ }

/-! ## Polar chamber -/

section
variable [AxK.Theory]
variable (b : Budget c μ) (fresh : c.Fresh)

omit [Block] [Peaks] [PiecerAll] [Iron] in
theorem polar_seat {x : Pin} (h : x ∈ polarPocket) : Seated c x :=
  .inr (cap_axis h.1 h.2)

include b fresh

omit [Peaks] [PiecerAll] [Iron] in
theorem polar_hol (d) {x : Pin} (h : x ∈ polarPocket)
    {t : ℝ} (ht : 0 ≤ t) :
    Hol (Function.uncurry (c.day d).nom) (disc t x) :=
  fresh_hol b fresh d ht (.inr (cap_axis h.1 h.2))

variable [Press] [Head] [Harmony] [Loom] [Facia] [Keel]

/-- In a fresh coupon, cover all probes in the polar cap test. -/
theorem cap (w : Wallet.Sealed c) (z) :
    Covered c μ .cap (VenueLane.cap.probes c μ z) :=
  Calm.covered (i := .cap) (C := polarAt c.y.hall.s (K.real Grain.p)) b {
    earned := fresh
    crop := rfl
    chooses := fun r => by cases r <;> decide
    plain := rfl
    grid := rfl
    charge := id
    seat := polar_seat
    paid := ⟨rfl, b.pays fresh.age (show Wage.polar ≤ _ by eprice [])⟩
    hol := fun d _ h => polar_hol b fresh d h (show 0 ≤ Wage.polar by eprice [])
    stable := fun h g => polarAt_disk seed_low h
      (g.1.snd.mono (show 0 ≤ Wage.polar by eprice []))
    secure := fun scope _ _ => polar_secure w fresh.age scope }

end

/-! ## Lower chamber -/

variable [Press] [Head] [Harmony] [Loom] [Facia]

private theorem floor_secure
    (w : Wallet.Sealed c) (age : c.y.slip.age = 0) (low : c.Lower)
    {a : Take} {d} (scope : a.Scope c d)
    (choose : VenueLane.floor.chooses a.role.rank) (e) :
    Secure (a.half e) {x | x.2 ∈ (floorSet c).region} := by
  rintro v l s t leg ⟨belt, hood, twin⟩
  have rank : a.role.rank = 8 := by simpa [VenueLane.chooses] using choose
  have hr := w.cap v (w := 0.385) (r := 0.615)
    (by constructor <;> norm_num) (by constructor <;> norm_num)
  have g := hr.secure _ _ (leg.sways scope) ⟨belt, hood⟩ (.inl age)
  refine ⟨g.1, g.2, ?_⟩
  have fixed : c.y.twin v 7.2 = c.y.twin 0 7.2 := by
    unfold Brochure.twin Brochure.atlas
    rw [show c.y.ledger v = _ from low.fixed false v]
    rfl
  have patrol := (w.patrol v).twin (a := 7.2) (by constructor <;> norm_num) _ rank.le
  rw [fixed] at patrol
  exact patrol.secure d (leg.sways scope) twin

/-- Cover all probes in the lower chamber. -/
theorem floor [AxK.Theory] [Keel]
    (b : Budget c μ) (w : Wallet.Sealed c)
    (low : c.Lower) (age : c.y.slip.age = 0)
    (charge : ∀ x : Pin, x.2 ∈ (floorSet c).region → Seal.floor.charge c x)
    (z) : Covered c μ .floor (VenueLane.floor.probes c μ z) := by
  have hoods x (h : x ∈ (floorSet c).region) : hood (K.real Grain.p) 0.625 x :=
    capped.mono h.2.1 (by norm_num)
  exact Calm.covered (i := .floor) (C := floorSet c) b {
    earned := ⟨low, age⟩
    crop := rfl
    chooses := fun r => by cases r <;> decide
    plain := rfl
    grid := rfl
    charge := charge _
    seat := fun h => .inr (cap_axis h.1 (hoods _ h))
    paid := ⟨rfl, b.pays age (show Wage.basement ≤ _ by eprice [])⟩
    hol := fun d _ h => low.polar age d _ h.1 (hoods _ h) _
    stable := by
      intro x y h g
      have hy := g.1.snd.mono (show 0 ≤ Wage.basement by eprice [])
      exact ⟨h.1.high hy, h.2.1.high seed_low (thin_shell h.1) hy, w.lower 0 age _ h g.1.snd⟩
    secure := floor_secure w age low }

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rally
