module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.FareDoor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloCounterMeter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloInvoiceBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DScopeWide
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Erasure policy in one era

See ADS dann, especially the repeated packet billing and
price causality at joins. We're comparing effective vacuum
densities and Hamiltonians at different truncations of the
packet list (z = year ahead). This file sets up a common policy for
where, and up to what price, one calculation can stand in for another.

Several chamber calculations, the payment already in hand and
the ordinary call for z all involve **different** wave packets.
Among the differences one meets:

* packets present or absent, different carriers, special treatment
  of the packet switching from the incoming calculations, different
  seals and price budgets;
* "cropped" packets for prepayment, with a *different* endpoint
  geometry further down the collar. A crop change is not the
  insertion/deletion of an expensive packet.

The policy puts the many cuts and apertures needed by the join
arguments behind a small discrete accounting scheme. Speakers sit
in *chairs* (forward responses at that truncation); a *station*
says where in spacetime we wish to compare them. Compatibility is
the combinatorial test that everything sensitive for comparison
is actually in common or can be migrated. The fee is the claimed
accuracy of this accounting. It is separate from the price to which
the metric inputs themselves match.

The objects here are low-level descriptions, independent of the actual
era setups and their authority proofs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
namespace Campaign.Erase

open ZoomCalc T.Glide

/-- Players in the erasure comparison.

* `main`: ordinary inner packets for the chamber.
* `idle`: adds the next step with the idle seed.
* `side`: instead, adds the relay rank reaching close to the entrance.
* `paid`: the call already covered by prepayment.
* `plain`: all ordinary packets, no added step.
-/
inductive Chair
  | main | idle | side | paid | plain
  deriving DecidableEq

/-- Where the comparison starts, going up in level. -/
inductive Terrace
  | floor | wall | outer
  deriving DecidableEq

/-- Width of audience.

* `radial`: unrestricted above a level.
* `edge`: through the chambers, outside an aperture.
* `blind`, `dark`: like `edge` but fewer choices of aperture.
-/
inductive Aisle
  | radial | edge | blind | dark
  deriving DecidableEq

inductive Station
  | whole
  | band (t : Terrace) (k : Aisle)

inductive Fee
  | ward | royal
  deriving DecidableEq

section
variable [Zoom]

def Terrace.Bound (t : Terrace) (d : Dial K) (b : K) : Prop :=
  match t with
  | .floor => 1e-19 * d.Ldiam ≤ b ∧ b ≤ 1e-13 * d.Ldiam
  | .wall => 1.67e-6 * d.W ≤ b ∧ b ≤ 10e-6 * d.W
  | .outer => 50 * d.W ≤ b ∧ b ≤ 60 * d.W

def Aisle.Bound (k : Aisle) (j : K) : Prop :=
  match k with
  | .radial => False
  | .edge => 350 ≤ j ∧ j ≤ 980
  | .blind => 350 ≤ j ∧ j ≤ 590
  | .dark => 350 ≤ j ∧ j ≤ 390

/-- We are at this station; this is our region.
Thresholds use halos (as do the apertures). -/
inductive Here [Request] [Design] (a : Ann K) (d : Dial K) : Station → Set K4 → Prop
  | whole : Here a d .whole Set.univ
  | above {t b} (h : Terrace.Bound t d b) :
      Here a d (.band t .radial) (Scope.above a b)
  | shady {t k b j} (h : Terrace.Bound t d b) (hj : Aisle.Bound k j) :
      Here a d (.band t k) (Scope.shady a d b (2 * d.Hdiam) j)

end

def Fee.amount [Request] [Design] [Forecast] (f : Fee) (z : Year) : ℝ :=
  match f with
  | .ward => 100 * z.P 2
  | .royal => 100 * z.P 31

/-! ## The policy -/

namespace Chair

/-- Main engine chairs. -/
def core : Chair → Bool
  | main | idle => true
  | side | paid | plain => false

/-- Occupancy beyond the ordinary packets. -/
def extra : Chair → Bool
  | paid | idle => true
  | side | main | plain => false

/-- Keeps the distant ordinary packets. -/
def distant : Chair → Bool
  | paid | plain => true
  | main | idle | side => false

end Chair

namespace Station

section

def allowsPaid : Station → Bool
  | whole => true
  | band t _ => t != .floor

def allowsIdle : Station → Bool
  | whole => true
  | band t _ => t != .outer

/-- We can afford to skip an extra occupant. -/
def skip : Station → Bool
  | whole => false
  | band t k => t == .outer || k == .blind || k == .dark

/-- We're keeping the relay rank alongside the inner packets,
except if using an engine chair where it's not present. -/
def alongside : Station → Fee → Bool
  | whole, _ => true
  | band .., f => f == .royal

/-- We're accounting for the distant packets as well. -/
def full : Station → Fee → Bool
  | whole, _ => true
  | band _ k, f => f == .royal && k == .radial

/-- To stay with a nonengine player at high cost, we need the
comparison to be radial or in the safest aisle. -/
def clearance : Station → Fee → Bool
  | whole, _ => true
  | band _ k, f => f == .ward || k == .radial || k == .dark

/-- Which chairs may participate here? -/
def eligible (s : Station) (f : Fee) (m : Chair) : Bool :=
  ((m != .paid || s.allowsPaid) &&
    (m != .idle || s.allowsIdle)) &&
  (m.core || s.clearance f)

/-- Can these two be compared here? Evaluate by reduction on constructors.

Globally (`whole`) it says they are the same. On a band:

* both are eligible,
* they agree about extra occupancy unless we can skip it,
* if paying the higher fee, both or neither are engine chairs;
  and in the radial case, both or neither keep distant packets.
-/
def compat (s : Station) (f : Fee) (m n : Chair) : Bool :=
  s.eligible f m && s.eligible f n &&
  (s.skip || m.extra == n.extra) &&
  (!s.alongside f || m.core == n.core) &&
  (!s.full f || m.distant == n.distant)

end

variable {s : Station} {f : Fee} {m n : Chair}

theorem compat_whole :
    whole.compat f m n = true ↔ m = n := by
  change whole.compat .ward m n = true ↔ m = n
  cases m <;> cases n <;> decide

theorem eligible_iff :
    s.eligible f m = true ↔
      (m = .paid → s.allowsPaid) ∧
      (m = .idle → s.allowsIdle) ∧
      (m.core = false → s.clearance f) := by
  simp [eligible, and_assoc, imp_iff_not_or]

theorem compat_iff :
    s.compat f m n = true ↔
      (s.eligible f m ∧ s.eligible f n) ∧
      (m.extra ≠ n.extra → s.skip) ∧
      (s.alongside f → m.core = n.core) ∧
      (s.full f → m.distant = n.distant) := by
  simp [compat, and_assoc, or_comm, imp_iff_not_or]

theorem compat_symm (h : s.compat f m n) : s.compat f n m := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := compat_iff.mp h
  exact compat_iff.mpr
    ⟨h₁.symm, fun w => h₂ (Ne.symm w), fun w => (h₃ w).symm, fun w => (h₄ w).symm⟩

theorem compat_migration (h : s.compat f .idle .paid) :
    f = .ward ∧ ∃ k, s = .band .wall k := by
  obtain ⟨h₁,_,h₃,_⟩ := compat_iff.mp h
  have hp := (eligible_iff.mp h₁.2).1 rfl
  have hi := (eligible_iff.mp h₁.1).2.1 rfl
  have ha : ¬ s.alongside f := fun w => Bool.noConfusion (h₃ w)
  cases s with
  | whole => exact (ha rfl).elim
  | band t k =>
    constructor
    · cases f with
      | ward => rfl
      | royal => exact (ha rfl).elim
    · cases t with
      | floor => exact Bool.noConfusion hp
      | outer => exact Bool.noConfusion hi
      | wall => exact ⟨_, rfl⟩

end Station

/-! ## Credentials for an extra occupant

We formulate just the horizontal credentials needed to compare the
response with the extra occupant (an additional averaging step).
These are smaller than what one would need recursively to build and
verify the entire solve. We work with a *receipt*, so that comparison
will apply to any calculation honoring this evidence.

`cashbox` is the price environment *before* restricting to a station
or a fee. Not every estimate needs its full ceiling.
-/

open Score

variable [Request] [Design] [Forecast] [Zoom]

def cashbox (Λ : KC) (z : Year) (Ω : Avg.Port) : World where
  Λ := Λ
  Ω := Ω
  w := z.x * c 191
  r := z.reserve
  e := z.cap
  gain := z.spin

variable {i : Type} [Finite i]

/-- Comparisons with this same occupant, and erasure of the
occupant in the regions where the policy skips. `allow` restricts
where we compare, e.g. the incoming receipt isn't tested at the
floor. `w` for a width requirement on the regions. -/
structure Scout (allow : Station → Bool) (a : Ann K) (d : Dial K) (Λ : KC)
    (z : Year) (Ω : Avg.Port) (w : ℝ) (r : Receipt i) : Prop where
  same {s U} : Here a d s U → allow s = true → Avg.Wide w U →
    ∀ f : Fee,
      let W := (cashbox Λ z Ω).loc U (f.amount z)
      W.OK → r.Match r W U
  skip {s U} : Here a d s U → allow s = true → s.skip = true → Avg.Wide w U →
    ∀ f : Fee,
      let W := (cashbox Λ z Ω).loc U (f.amount z)
      W.OK → r.Skippable W U

/-- Comparison with an occupant from another solve at the wall.
This is where the added step of averaging still matters in the
overlap, yet the two solves needn't even use the same pilot for it. -/
def CanMigrate (a : Ann K) (d : Dial K) (Λ : KC)
    (z : Year) (Ω₀ : Avg.Port) (w : ℝ) (r p : Receipt i) : Prop :=
  ∀ {k U}, Here a d (.band .wall k) U → Avg.Wide w U →
    let W := (cashbox Λ z Ω₀).loc U (Fee.ward.amount z)
    W.OK → r.Match p W U

end Campaign.Erase
end

section
namespace Campaign.Erase
open ZoomCalc Score Raw

variable [Zoom] [Request] [Design] [Forecast]

/-- Aperture to use for comparison: the larger one for a pair
of engine chairs. -/
def shared (big small : Avg.Port) (m n : Chair) : Avg.Port :=
  cond (m.core && n.core) big small

omit [Request] [Design] [Forecast] in
theorem shared_comm (big small : Avg.Port) (m n : Chair) :
    shared big small m n = shared big small n m := by
  rw [shared, shared, Bool.and_comm]

/-- Crude price loss, used to also return Lip estimates
for the entire operators, not only their effective corrections. -/
abbrev debit (z : Year) : ℝ := z.x * c 192

/-- Price comparison return values. On metric input difference
of price `p`, these are the output prices at threshold `q`.
On the optical side we restrict to a common port over the region. -/
structure Gains (Λ : KC) (z : Year) (U : Set K4) (Ω : Avg.Port) (q p : ℝ)
    (g F : MF) (H : OH) (g' F' : MF) (H' : OH) : Prop where
  vac : PriceOn U (min q (p - debit z)) (F - F')
  opt : PriceOn (Ω ∩ Prod.fst ⁻¹' U) (min q (p - debit z)) (H - H')
  eff : PriceOn U (min q (p + z.spin)) ((F - E Λ g) - (F' - E Λ g'))
  light : PriceOn (Ω ∩ Prod.fst ⁻¹' U) (min q (p + z.spin)) ((H - Q g) - (H' - Q g'))

end Campaign.Erase
end

/-! ## Width of stations

The extra occupant comparisons need unusually cheap widths, even
down around a fixed multiple of the low-tier chord diameter.
-/

open scoped KArith
open DSL ZoomCalc T.Glide Scope

variable [Request] [Design] [Forecast] [Zoom]
variable {a : Ann K} {z : Slip}

local notation "δ" => z.dialPrices.δ
local notation "d" => z.dial

namespace Campaign.Erase

/-- Ability to stay in shade under a perturbation (`x` to `y`). -/
def Carries (a : Ann K) (z : Slip) (x y : K4) : Prop :=
  x ∈ a.tube → ∀ j, z.dial.Admit a j y → z.dial.Admit a j x

theorem Carries.near (h : Weather a z) {x y}
    (m : High (2 * z.dialPrices.Δ) (y - x)) : Carries a z x y :=
  fun hx _ hy => h.admit_perturb le_rfl hy hx (by rw [← neg_sub]; exact m.neg)

/-- Width requirement that scrutinizes only level and aperture.
This is particularly strong tangentially. -/
def Spacious (a : Ann K) (z : Slip) (U : Set K4) : Prop :=
  ∀ ⦃x y⦄, x ∈ U → Carries a z x y →
    High (2 * z.dialPrices.δ) (a.level y - a.level x) → y ∈ U

theorem Spacious.wide {U} (e : Spacious a z U) (h : Weather a z) :
    Avg.Wide (2.15 * δ) U := by
  have cost : 2 * z.dialPrices.Δ ≤ 2.15 * δ := by
    karith [h.Δ_le_W, h.W_le_δ, h.ladder.δ_pos]
  have rate : 2 * δ + z.dialPrices.χ ≤ 2.15 * δ := by
    karith [h.χ_le_Δ, h.Δ_le_W, h.ladder.W_δ, h.ladder.δ_pos]
  intro x hx y m
  exact e hx (.near h (High.mono m cost)) (Door.high_level h.ann (High.mono m rate))

theorem Spacious.inter {U V} (e : Spacious a z U) (e' : Spacious a z V) :
    Spacious a z (U ∩ V) :=
  fun _ _ hx m l => ⟨e hx.1 m l, e' hx.2 m l⟩

variable {b t j : K}

private theorem mark_pos : 0 < 1e-19 * (d).Ldiam :=
  mul_pos (by norm_num) z.scale.Ldiam_pos

private theorem mark_low (hb : Fuzzy (1e-19 * (d).Ldiam) b) : Low (2 * δ) b := by
  apply hb.low mark_pos.le
  ezprice [z.scale.Ldiam]

theorem Spacious.above (hb : Fuzzy (1e-19 * (d).Ldiam) b) :
    Spacious a z (above a b) :=
  fun _ _ hx _ e => Fuzzy.perturb_right hx (mark_low hb) e

theorem Spacious.below (ht : Fuzzy (1e-19 * (d).Ldiam) t) :
    Spacious a z (below a t) :=
  fun _ _ hx _ e => Fuzzy.perturb hx (mark_low ht) e

theorem Spacious.strip (hb : Fuzzy (1e-19 * (d).Ldiam) b) (ht : Fuzzy (1e-19 * (d).Ldiam) t) :
    Spacious a z (strip a b t) :=
  .inter (.above hb) (.below ht)

theorem Spacious.shady (h : Weather a z)
    (hb : Fuzzy (1e-19 * (d).Ldiam) b) (ht : Fuzzy (1e-19 * (d).Ldiam) t)
    (hi : t ≤ 3 * (d).Hdiam) :
    Spacious a z (shady a d b t j) := by
  have lo : -3 * (d).Hdiam ≤ b := by
    karith [z.scale.Hdiam_pos, hb.pos mark_pos]
  rintro x y ⟨hx, out⟩ e l
  refine ⟨Spacious.strip hb ht hx e l, fun hy => out ?_⟩
  exact e (h.strip_tube lo hi hx) _ hy

end Campaign.Erase

theorem Scope.Weather.mark_Ldiam (h : Weather a z) : 1e40 * (d).Ldiam ≤ (d).W :=
  le_trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left z.scale.Odiam_pos.le (by norm_num)) (by norm_num)) h.Odiam_W

namespace Campaign.Erase

variable {r : Terrace} {b : K}

theorem Terrace.Bound.mark (hb : r.Bound d b) (h : Weather a z) :
    1e-19 * (d).Ldiam ≤ b := by
  cases r
  · exact hb.1
  · karith [h.mark_Ldiam, z.scale.W_pos, hb.1]
  · karith [h.mark_Ldiam, z.scale.W_pos, hb.1]

variable {s : Station} {U : Set K4}

/-- Even down to the floor these widths are cheap. -/
theorem Here.spacious (here : Here a d s U) (h : Weather a z) :
    Spacious a z U := by
  cases here with
  | whole => exact fun _ _ _ _ _ => trivial
  | above hb => exact .above (.of_le (hb.mark h))
  | shady hb _ =>
    exact .shady h (.of_le (hb.mark h)) (.of_le (by
      have : (d).Ldiam ≤ (d).Hdiam := h.diam_le .low
      karith [this, z.scale.Hdiam_pos])) (by karith [z.scale.Hdiam_pos])

theorem Here.wide (here : Here a d s U) (h : Weather a z) :
    Avg.Wide (2.15 * δ) U :=
  (here.spacious h).wide h

/-! ## Station geometry -/

theorem Terrace.Bound.inner (hb : r.Bound d b) (h : Weather a z) (hi : r ≠ .outer) :
    b ≤ 10e-6 * (d).W := by
  cases r
  · karith [hb.2, h.mark_Ldiam, z.scale.W_pos]
  · exact hb.2
  · contradiction

theorem Terrace.Bound.top (hb : r.Bound d b) (h : Weather a z) :
    b ≤ 60 * (d).W := by
  by_cases eq : r = .outer
  · subst r; exact hb.2
  · karith [hb.inner h eq, z.scale.W_pos]

theorem Terrace.Bound.paid (hb : r.Bound d b) (hp : r ≠ .floor) :
    1.67e-6 * (d).W ≤ b := by
  cases r
  · contradiction
  · exact hb.1
  · karith [hb.1, z.scale.W_pos]

variable {k : Aisle}

omit [Request] [Design] [Forecast] in
theorem Aisle.Bound.weaken (hj : k.Bound b) :
    350 ≤ b ∧ b ≤ 980 := by
  cases k
  · exact False.elim hj
  · exact hj
  · exact ⟨hj.1, hj.2.trans (by norm_num)⟩
  · exact ⟨hj.1, hj.2.trans (by norm_num)⟩

namespace Here

variable {x y : K4}

private theorem lower (here : Here a d (.band r k) U) (hx : x ∈ U) :
    ∃ t, r.Bound d t ∧ Fuzzy t (a.level x) := by
  cases here with
  | above hb => exact ⟨_, hb, hx⟩
  | shady hb _ => exact ⟨_, hb, hx.1.1⟩

theorem mark (here : Here a d (.band r k) U) (h : Weather a z) (hx : x ∈ U) :
    Fuzzy (1e-19 * (d).Ldiam) (a.level x) :=
  let ⟨_,hb,fl⟩ := here.lower hx
  fl.trans_left (hb.mark h)

theorem paid (here : Here a d (.band r k) U) (hp : (Station.band r k).allowsPaid)
    (hx : x ∈ U) : Fuzzy (1.67e-6 * (d).W) (a.level x) :=
  let ⟨_,hb,fl⟩ := here.lower hx
  fl.trans_left (hb.paid (by simpa [Station.allowsPaid] using hp))

theorem wall (here : Here a d (.band .wall k) U) (hx : x ∈ U) :
    Fuzzy (1.67e-6 * (d).W) (a.level x) :=
  here.paid rfl hx

theorem outer (here : Here a d (.band .outer k) U) (hx : x ∈ U) :
    Fuzzy (50 * (d).W) (a.level x) :=
  let ⟨_,hb,fl⟩ := here.lower hx
  fl.trans_left hb.1

theorem shade (here : Here a d (.band r k) U) (kn : k ≠ .radial) (hx : x ∈ U) :
    Fuzzy (a.level x) (2 * (d).Hdiam) ∧ ∃ j, k.Bound j ∧ ¬(d).Admit a j x := by
  cases here with
  | above => contradiction
  | shady hb hj => exact ⟨hx.1.2,_,hj,hx.2⟩

theorem edge (here : Here a d (.band r k) U) (kn : k ≠ .radial) (hx : x ∈ U) :
    ¬(d).Admit a 980 x :=
  let ⟨_,_,hj,out⟩ := here.shade kn hx
  fun m => out (m.mono z.scale.Δ_pos.le hj.weaken.2)

theorem dark (here : Here a d (.band r .dark) U) (hx : x ∈ U) :
    ¬(d).Admit a 390 x :=
  let ⟨_,_,hj,out⟩ := here.shade (by decide) hx
  fun m => out (m.mono z.scale.Δ_pos.le hj.2)

theorem skip_idle (here : Here a d s U) (hi : s.allowsIdle) (hs : s.skip) (hx : x ∈ U) :
    ¬(d).Admit a 590 x := by
  cases s with
  | whole => exact Bool.noConfusion hs
  | band r k =>
    simp only [Station.allowsIdle, bne_iff_ne] at hi
    simp [Station.skip, hi] at hs
    rcases hs with (rfl | rfl)
    · obtain ⟨_,_,hj,out⟩ := here.shade (by decide) hx
      exact fun m => out (m.mono z.scale.Δ_pos.le hj.2)
    · exact fun m => here.dark hx (m.mono z.scale.Δ_pos.le (by norm_num))

theorem skip (here : Here a d s U) (hs : s.skip) (hx : x ∈ U) :
    Fuzzy (50 * (d).W) (a.level x) ∨ ¬(d).Admit a 590 x := by
  cases s with
  | whole => exact Bool.noConfusion hs
  | band r k =>
    by_cases eq : r = .outer
    · subst r
      exact Or.inl (here.outer hx)
    · exact Or.inr (here.skip_idle (by simpa [Station.allowsIdle]) hs hx)

/-- Sufficient test for forward-invariance of any station region.
Use for moving along both kinds of chords of guests (guest geometry
is fixed before consulting any station). -/
theorem advance (here : Here a d s U) (h : Weather a z) (hx : x ∈ U)
    (lo : ∀ r t, Terrace.Bound r d t → Fuzzy t (a.level x) → Fuzzy t (a.level y))
    (hi : Fuzzy (a.level x) (2 * (d).Hdiam) → Fuzzy (a.level y) (2 * (d).Hdiam))
    (c : Carries a z x y) :
    y ∈ U := by
  cases here with
  | whole => trivial
  | above hb => exact lo _ _ hb hx
  | shady hb _ =>
    refine ⟨⟨lo _ _ hb hx.1.1, hi hx.1.2⟩, fun hy => hx.2 ?_⟩
    refine c ?_ _ hy
    refine h.strip_tube ?_ ?_ hx.1
    · karith [z.scale.Hdiam_pos, hb.mark h, z.scale.Ldiam_pos]
    · karith [z.scale.Hdiam_pos]

end Here

/-! ## Motion through the pocket

These criteria use a width budget that can be extremely cheap in
all but the radial direction. What matters tangentially for these
stations is only that one can transport aperture exclusions.
-/

variable {p q : K4}

theorem Carries.pocket (h : Weather a z) (hp : p ∈ a.pocketBand) (hq : q ∈ a.pocketBand)
    (near : High z.dialPrices.W (q - p)) :
    Carries a z (a.pocketChart p) (a.pocketChart q) := by
  intro _ j
  rw [Dial.admit_pocket h.ann hq, Dial.admit_pocket h.ann hp]
  intro m
  refine m.perturb z.scale.Δ_pos.le z.scale.Δ.low ?_
  rw [← neg_sub]
  exact ((high_pi_iff.mp near 3).mono h.Δ_le_W).neg

theorem Spacious.pocket (sp : Spacious a z U) (h : Weather a z)
    (hp : p ∈ a.pocketBand) (hq : q ∈ a.pocketBand) (hx : a.pocketChart p ∈ U)
    (near : High z.dialPrices.W (q - p)) (flat : High (2 * δ) (q 2 - p 2)) :
    a.pocketChart q ∈ U := by
  apply sp hx (.pocket h hp hq near)
  rwa [Door.level_chart h.ann hp, Door.level_chart h.ann hq]

theorem Here.pocket (here : Here a d s U) (h : Weather a z)
    (hp : p ∈ a.pocketBand) (hq : q ∈ a.pocketBand) (hx : a.pocketChart p ∈ U)
    (near : High z.dialPrices.W (q - p)) (move : Fuzzy (p 2) (q 2)) :
    a.pocketChart q ∈ U := by
  refine here.advance h hx ?_ ?_ (.pocket h hp hq near)
  · rw [Door.level_chart h.ann hp, Door.level_chart h.ann hq]
    exact fun _ _ _ m => m.trans move
  · rw [Door.level_chart h.ann hp, Door.level_chart h.ann hq]
    intro m
    exact m.perturb (by ezprice [z.scale.Hdiam]) (high_pi_iff.mp near 2)

end Campaign.Erase

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D
