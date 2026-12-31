module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Vintage.Bank
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Shore
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Sleeve
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMean
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Iso.Axial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Short-chord coverage and propagation

Completes the local D geometry of ADS `dann`, Coverage and direction
of propagation. Given a wired year with its footprint recipe,
`Soundings` builds the footprint geometry; here we control how
inputs run on the chords and assign coverage, including paths to
waste. See `Scallops` in `Bank` for the API.

* Parabolic rides between D footprints
* Deployment of D wings
* Coverage zones and disc-scale stability
* Marking the bays
* Ferries to waste
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open scoped Shore

/-!
## Parabolic rides between D footprints

Short-chord transmission and tapers for the D annular actuators.
See ADS `dann` on coverage and propagation. Here we will do
geometry per se, before reinterpreting in the Cartesian chart.

Analyze transmissions in relative launch-height / parabolic
coordinates. We must preserve footprint thresholds, including across
different depth scales. We must also respect an edge of protection
in main (pocket) geometry. At extreme angles in the lip row this
last issue needs a specially positioned switch; see `edge`.
-/

section

open ZoomCalc

-- Common parameters within this implementation of Scallops.

set_option linter.unusedSectionVars false

open T.Glide DSL Set Signals Scallop

variable [Request] [Design] [Forecast] [Widget] [Zoom]
  [Locate] [ArcTheory]
  {v : Vintage}

namespace Vintage.Bank

variable (b : v.Bank) {k m : Row} {x y z w : K}

include b

/-! ### Hulls and terminal signs -/

theorem radius (k) : (b.comb k).radius ∈ Icc (0.49*(v.ann.a*v.ann.door))
    (0.51*(v.ann.a*v.ann.door)) := (b.grid k).bound

theorem room_tooth (k : Row) :
    20*v.len k < v.ann.a*v.ann.door := by
  have g := b.grid k
  have h : LapEq v.dial.Δ (b.comb k).radius (v.dial.edge v.ann k.rung) :=
    LapEq.of_high g.radius v.slip.dial_Δ.low
  have lo : (100:K) ≤ k.rung := by cases k <;> norm_num [Row.rung]
  unfold Dial.edge at h
  have e : 100*v.dial.Δ ≤ k.rung*v.dial.Δ :=
    mul_le_mul_of_nonneg_right lo v.slip.dial_Δ_pos.le
  kshore (units := [show 0 < v.dial.Δ from v.slip.dial_Δ_pos])
    [e,h,(b.radius k).1,b.len_Δ k]

theorem not_both (e : (b.comb k).East v.ann z) :
    ¬ (b.comb k).West v.ann z := by
  rintro ⟨_,y,g,a⟩
  obtain ⟨_,w,h,c⟩ := e
  have l := (b.radius k)
  have d : y=w := b.posts.sep g h (by kshore [l,a,c])
  kshore [d,l,a,c,b.room_tooth k,v.len_pos k]

theorem inside_gap (g : b.Inside k w) (o : v.ann.orient = -1) :
    apGap v.ann w ≤ (b.comb k).radius := by
  simp [Inside,gap,Comb.hull,o] at g
  exact g (by norm_num)

theorem inward (i : b.Inside k w) (d : |w-z| ≤ 10*v.len k)
    (o : v.ann.orient = -1) (p : Post v.ann y) (a : |z-y| ≤ (b.comb k).radius) :
    |w-y| ≤ (b.comb k).radius :=
  (b.posts.near p
    (by kshore [a,d,(b.radius k).2,b.room_tooth k])).symm.trans_le (b.inside_gap i o)

theorem post_neg (p : Post v.ann y) : Post v.ann (-y) := by
  obtain ⟨z,q,e⟩ := b.posts.nearest (-y)
  have a := b.posts.le y p
  rw [b.posts.rev] at e
  rw [show -y=z by kshore [a,e]]
  exact q

theorem east_neg : (b.comb k).East v.ann (-y) ↔ (b.comb k).West v.ann y := by
  constructor
  · rintro ⟨o,w,p,e⟩
    exact ⟨o,_,b.post_neg p,by kshore [e]⟩
  · rintro ⟨o,w,p,e⟩
    exact ⟨o,_,b.post_neg p,by kshore [e]⟩

def setting (k : Row) (z : K) :=
  if k = .lip then (b.comb k).side v.ann z else 0

open Classical in
theorem setting_rev (z) : b.setting k (-z) = -b.setting k z := by
  unfold setting
  split
  · have g : (b.comb k).West v.ann (-z) ↔ _ := b.east_neg.symm
    rw [neg_neg] at g
    simp only [Comb.side,g,b.east_neg]
    split
    next h => rw [ite_eq_right (b.not_both h)]
    split <;> simp
  · simp

theorem gap_zero (h : b.gap k false z = 0) : b.Inside k z :=
  (b.grid k).hull_zero h

theorem gap_zero_both (h : (b.comb k).Tooth z) (s) : b.gap k s z = 0 := by
  cases s
  · exact h
  · exact b.gap_zero h

theorem gap_le {s} (h : b.gap k s z = 0) : |b.gap k s y| ≤ |y-z| := by
  rw [abs_of_nonneg (b.gap_pos ..)]
  simpa [h] using b.gap_slope k s z y

theorem nearest (y s) :
    ∃ w, b.Inside k w ∧ b.gap k s w = 0 ∧ b.gap k s y = |y-w| := by
  obtain ⟨w,t,e⟩ := (b.grid k).nearest y
  cases s
  · exact ⟨w,b.gap_zero t,t,e⟩
  · by_cases g : b.Inside k y
    · exact ⟨y,g,g,by rw [sub_self,abs_zero]; exact g⟩
    · exact ⟨w,b.gap_zero t,b.gap_zero t,(b.outside g).symm.trans e⟩

/-! ### Comparing row scales -/

def Before (m k : Row) : Prop := (m.rung : K) + 12 ≤ k.rung

omit b in
theorem row_order (k m : Row) : k=m ∨ Before k m ∨ Before m k := by
  cases k <;> cases m <;> norm_num [Before,Row.rung]

omit b in
theorem Before.ne_lip (h : Before k m) : m ≠ .lip := by
  rintro rfl
  cases k <;> norm_num [Before,Row.rung] at h

omit b in
theorem lip_before (h : k ≠ .lip) : Before .lip k := by
  cases k <;> norm_num [Before,Row.rung] at *

theorem span_compare (r : Before k m) : v.span k ≤ 1e-14*v.span m := by
  have h := b.fresh.seq
  have a : LapEq (v.span .low) (v.span .lip) 0 := by
    apply LapEq.of_high _ v.slip.L_price.low
    rw [sub_zero]
    exact v.slip.lip_price.price.high (by rw [v.slip.prices_a]; linarith only [h.delta_lt_x, v.slip.pos])
  have u : v.span .low = 1e-14*v.span .out := rfl
  have c : LapEq (v.span .high) (v.span .out) 0 := by
    apply LapEq.of_high _ v.slip.H_price.low
    rw [sub_zero]
    exact v.slip.O_price.price.high (by linarith only [h.W_lt_delta,h.delta_pos])
  have a' : v.span .lip ≤ 1e-14*v.span .low := by kshore (units := [v.span_pos .low]) [a]
  have c' : v.span .out ≤ 1e-14*v.span .high := by kshore (units := [v.span_pos .high]) [c]
  cases k <;> cases m <;> try kshore [a',u,c',v.span_pos .low]
  all_goals norm_num [Before,Row.rung] at r

theorem len_compare (r : Before k m) : v.len k ≤ 1e-7*v.len m :=
  le_of_sq_le_sq
    (by rw [mul_pow, ←v.span_sq, ←v.span_sq]; kshore [b.span_compare r])
    (by kshore [v.len_pos m])

/-! ### Lit points -/

variable {crop : Bool} {H : K}

structure Lit (k : Row) (crop : Bool) (H x y z : K) : Prop where
  present : k.Present v.ann
  tooth : (b.comb k).Tooth z
  spot : (v.pattern k).Spot H x y z
  lit : H ≤ 1 + 2 * fuzz
  taper : (k.taper v.dial crop).lo ≤ x

omit b in
theorem shoal_pos (k crop) : 0 < shoal v.dial k crop := by
  unfold shoal; split
  · exact mul_pos (by norm_num) v.slip.dial_W_pos
  · exact mul_pos (by norm_num) v.slip.L_pos

theorem κ_eq (a : v.dial.Ap v.ann k.rung y) :
    b.chart.κ y = bend v.ann y :=
  have h := (b.fresh.valid k).bend_range a (by cases k <;> norm_num [Row.rung])
  (congrArg (max _) (min_eq_right h.2)).trans (max_eq_right h.1)

/-- At local depths and angles, no clipping or clamping in the roof estimate. -/
theorem height_eq
    (l : -0.2*v.span k ≤ x)
    (a : v.dial.Ap v.ann k.rung y) (g) :
    b.chart.height k x y g = (x + (v.pattern k).dent y g)/v.span k := by
  rw [height,b.κ_eq a,max_eq_right (by kshore (units := [v.span_pos k]) [l]),
    div_pow, ← v.span_sq, add_div, ← mul_div_assoc]
  rfl

variable {b}

namespace Lit

variable (a : b.Lit k crop H x y z)
include a

theorem positive (h : 0 < k.tier) : 0.1 * shoal v.dial k crop ≤ x := by
  refine le_trans ?_ a.taper
  rw [shoal,Row.taper,ite_eq_right h.ne']
  split <;> dsimp only
  · kshore [show 0 < v.dial.W from v.slip.dial_W_pos]
  · kshore [show 0 < v.dial.Ldiam from v.slip.L_pos]

theorem lower : -0.2*v.span k ≤ x := v.pattern_span k ▸ a.spot.lo

theorem bottom : -0.2*v.span .low ≤ x := by
  rcases le_or_gt k.tier 0 with h|h
  · have e : v.span k ≤ v.span .low := by
      cases k with
      | low => exact le_rfl
      | lip => exact (b.spans .low).1
      | out | high => norm_num [Row.tier] at h
    kshore [a.lower,e]
  kshore [a.positive h, show 0 < shoal v.dial k crop from shoal_pos .., v.span_pos .low]

theorem floor : -0.64*v.span .low ≤ x := by kshore [a.bottom,v.span_pos .low]

theorem high : H ≤ 1.0001 := by kshore [a.lit,fuzz_small]

theorem upper : x ≤ 1.001*v.span k := by
  have c := a.spot.cap (b.fresh.valid k)
  rw [v.pattern_span] at c
  kshore (units := [v.span_pos k]) [c,a.high]

theorem offset : |y-z| ≤ 3*v.len k := a.spot.angle

theorem nearby (s) : |b.gap k s y| ≤ |y-z| :=
  b.gap_le (b.gap_zero_both a.tooth s)

theorem ap : v.dial.Ap v.ann k.rung y :=
  b.ap_near (by kshore [a.nearby false,a.offset])

theorem height (s) :
    b.roof s k x y = (x + (v.pattern k).dent y (b.gap k s y))/v.span k :=
  b.height_eq a.lower a.ap _

/-- Ignore angular trim: the roof using the ride's tooth agrees to
infinitesimal with the crest. -/
theorem to_crest :
    Lap 1 (b.chart.height k x y (y-z)) H := by
  have g := a.spot.bound (b.fresh.valid k) le_rfl
  rw [v.pattern_span] at g
  rw [b.height_eq a.lower a.ap]
  kshore (units := [v.span_pos k]) [g]

theorem bound (s) : Lap 1 (b.roof s k x y) H :=
  (.trans (.of_le (b.height_mono (a.nearby s))) a.to_crest)

theorem lee (r : Before m k) (p : m.Present v.ann)
    (lo : x ≤ 0.9*v.span m) {t} (ht : t ∈ Icc (-10) 10) (s) :
    b.Test s m t x y :=
  b.acquire_ap (a.ap.mono v.slip.dial_Δ_pos.le r) ht p
    (by kshore [lo,v.span_pos m]) a.floor s

theorem lee_here (n : 15 ≤ b.chart.air k y) :
    b.Test false k (-5) x y :=
  ⟨by constructor <;> norm_num, a.present,
   (a.bound false).trans (.of_le (by
      rw [limit,map_neg,map_ofNat]; kshore [a.lit,fuzz_pos])),
   by kshore [n],
   b.floor_ready (by constructor <;> norm_num) a.floor⟩

theorem splash {X} (eq : v.ann.level X = x) (g : Sight v.ann X y) :
    Splash v.ann v.dial v.sound k crop X := by
  subst x
  refine ⟨a.present, ?_,a.upper,g.admit a.ap,a.positive,?_,?_⟩
  · change -0.25*v.span k ≤ _
    kshore [a.lower,v.span_pos k]
  · intro o lo
    apply Takes.reach (b:=b) (k:=.lip) ⟨_,g,?_⟩ (by decide)
    by_cases n : k = .lip
    · subst k
      exact a.lee_here (by rw [b.air_lip]; norm_num)
    · exact a.lee (lip_before n) (fun _ => o) lo (by constructor <;> norm_num) false
  · intro o
    have n := b.breathe (b.ap_iff.mpr (Or.inl o) : v.dial.Ap v.ann (k.rung+12) y)
    exact Takes.reach ⟨_,g,a.lee_here n.1⟩ le_rfl

end Lit

variable (b)

structure Run (k : Row) (crop : Bool) (H s x y x' y' z : K) : Prop where
  start : b.Lit k crop H x y z
  stop : b.Lit k crop H x' y' z
  ride : (v.pattern k).Ride H s x y x' y' z
  zero : b.setting k z = 0 → s = 0
  sign : 0 ≤ s * b.setting k z
  full : |b.setting k z| = 1 → 0.995 ≤ H → bend v.ann z * s ^ 2 = 0.98

variable {b} {s x' y' : K}

namespace Run

variable (r : b.Run k crop H s x y x' y' z)
include r

theorem descends (n : k ≠ .lip) : Lap (v.span k) x' x :=
  v.pattern_span k ▸ r.ride.descends (b.fresh.valid k) (.inl (r.zero (ite_eq_right n)))

theorem angle : |y'-y| ≤ 10*v.len k := by kshore [r.start.offset,r.stop.offset]

theorem gap (h : x ≤ 1e-7*v.span k ∨ x' ≤ 1e-7*v.span k) :
    x' ≤ x - 1e-4*v.len k*|y'-y| :=
  r.ride.gap (b.fresh.valid k) (by rwa [v.pattern_span])

open Classical in
theorem side (i : b.Inside k w) (d : |w-z| ≤ 10*v.len k) : s * (w-z) ≤ 0 := by
  by_cases n : b.setting k z = 0
  · rw [r.zero n, zero_mul]
  have gn := And.intro r.sign n
  unfold setting Comb.side at gn
  split at gn
  · split at gn
    next h =>
      obtain ⟨o,_,p,e⟩ := h
      have a := b.inward i d o p (by kshore [e,b.radius k])
      exact mul_nonpos_of_nonpos_of_nonneg (by kshore [gn.1]) (by kshore [a,e])
    split at gn
    next h =>
      obtain ⟨o,_,p,e⟩ := h
      have a := b.inward i d o p (by kshore [e,b.radius k])
      exact mul_nonpos_of_nonneg_of_nonpos (by kshore [gn.1]) (by kshore [a,e])
    next => exact (gn.2 rfl).elim
  · exact (gn.2 rfl).elim

/-- Carry own scale, core or hull. -/
theorem roof (u) :
    Lap 1 (b.roof u k x' y') (b.roof u k x y) := by
  obtain ⟨w,i,c,e⟩ := b.nearest (k:=k) y u
  have g := r.ride.carry (b.fresh.valid k) e
    ((le_abs_self _).trans (r.start.nearby u))
    (b.gap_le c) (r.stop.nearby u) (fun d => r.side i d)
  rw [v.pattern_span] at g
  rw [r.stop.height,r.start.height]
  exact (Lap.ratio_iff (v.span_pos k)).mp g

theorem carry {u t} (p : b.Test u m t x y) : b.Test u m t x' y' := by
  have d : |y'-y| ≤ 100*v.len k := by kshore [r.angle]
  have f := p.air.trans (b.air_motion d).le
  rcases row_order k m with e|i|i
  · subst m
    exact ⟨p.margin,p.present,(r.roof u).trans p.roof,f,
      b.floor_ready p.margin r.stop.floor⟩
  · -- carrying a larger scale footprint: very shallow
    have h : -20 ≤ b.chart.air m y' := by kshore [p.margin,f]
    exact b.acquire (b.inner i.ne_lip h) p.margin p.present
      (by kshore [b.span_compare i,r.stop.upper,v.span_pos k]) r.stop.floor f _
  · -- carrying a smaller scale footprint: more than enough depth drop
    by_cases lo : x' ≤ 0
    · exact r.stop.lee i p.present (by kshore [lo,v.span_pos m]) p.margin _
    have g := r.gap (.inl (by kshore [b.span_compare i,p.upper,v.span_pos k]))
    have l : 100*v.len m ≤ 1e-4*v.len k := by kshore [b.len_compare i,v.len_pos k]
    exact p.nudge (le_of_not_ge lo)
      (.of_le (g.trans (sub_le_sub_left
        (mul_le_mul_of_nonneg_right l (abs_nonneg _)) _)))

end Run

/-! ### Crossing the edge -/

omit b in
private theorem fuzz_fine : 100*fuzz ≤ K.real fineness := by
  unfold fineness fuzz
  rw [map_inv₀,map_pow,map_ofNat]
  have p : (0 : K) < 2 := by norm_num
  rw [← div_eq_mul_inv, div_le_iff₀ (pow_pos p _), ← div_eq_inv_mul,
    le_div_iff₀ (pow_pos p _)]
  rw [show 10240 = 2048+8192 by rfl, pow_add]
  exact mul_le_mul_of_nonneg_right
    ((by norm_num : (100:K) ≤ 2^7).trans (pow_le_pow_right₀ (by norm_num) (by decide)))
    (pow_pos p _).le

namespace Lit

variable (a : b.Lit k crop H x y z)
include a

/-- If there's a tooth closer by one spacing, acquisition has a large
gain when we're near the end of the chord. -/
theorem lee_tooth (l : v.len k ≤ |y-z|)
    (t : (b.comb k).Tooth w) (d : |y-w| + (b.comb k).v ≤ |y-z|) :
    Lap 1 (b.roof false k x y) (limit 10) := by
  let q := |b.gap k false y| / v.len k
  let p := |y-z| / v.len k
  have q0 : 0 ≤ q := div_nonneg (abs_nonneg _) (v.len_pos k).le
  have p1 : 1 ≤ p := (one_le_div (v.len_pos k)).mpr l
  have g : q + 100*fuzz ≤ p := by
    have f : |b.gap k false y| ≤ |y-w| := b.gap_le t
    have h : K.real fineness*v.len k ≤ (b.comb k).v := (b.grid k).v_bounds.1
    dsimp only [p,q]
    kshore (units := [v.len_pos k]) [f,d,h,fuzz_fine]
  have sq : q^2 + 100*fuzz ≤ p^2 := by
    have n : 0 ≤ p-q := by kshore [g,fuzz_pos]
    kshore [g,n * p1,n * q0]
  have shifted (t : K) :
      b.chart.height k x y t = max (-0.25) (x/v.span k) + b.chart.κ y * (|t|/v.len k)^2 := by
    rw [b.height,div_pow,div_pow,sq_abs]
  have h := a.to_crest
  rw [shifted] at h
  rw [roof,shifted,limit,map_ofNat]
  change Lap 1 (_ + b.chart.κ y * p ^ 2) _ at h
  change Lap 1 (_ + b.chart.κ y * q ^ 2) _
  kshore [h,sq * b.κ_pos y,fuzz_pos * (b.κ_range y).1,a.lit,fuzz_pos]

theorem unprotected
    (bad : ¬ Lap 1 (b.roof false k x y) (limit 10))
    (low : x ≤ 0.09*v.span k) :
    0.995 ≤ H ∧
     (((b.comb k).East v.ann z ∧ z ≤ y) ∨ ((b.comb k).West v.ann z ∧ y ≤ z)) := by
  have lm := limit_range (t:=10) ⟨by norm_num,le_rfl⟩
  have far : v.len k ≤ |y-z| := by
    by_contra! n
    have d : (b.gap k false y / v.len k)^2 ≤ 1 :=
      (sq_le_one_iff_abs_le_one _).mpr (by
        rw [abs_div,abs_of_pos (v.len_pos k)]
        exact (div_le_one (v.len_pos k)).mpr ((a.nearby false).trans n.le))
    have m : max (-0.25) (x/v.span k) ≤ 0.09 :=
      max_le (by norm_num) ((div_le_iff₀ (v.span_pos k)).mpr low)
    rw [roof,b.height] at bad
    kshore [d * b.κ_pos y,b.κ_range y,m,bad,lm]
  have sm : (b.comb k).v ≤ v.len k := (b.grid k).small
  refine ⟨by kshore [a.bound false,bad,lm], ?_⟩
  rcases le_total z y with h|h
  · exact .inl ⟨by_contra fun no =>
      bad (a.lee_tooth far ((b.grid k).right a.tooth no) (by kshore [sm,h,far])),h⟩
  · exact .inr ⟨by_contra fun no =>
      bad (a.lee_tooth far ((b.grid k).left a.tooth no) (by kshore [sm,h,far])),h⟩

end Lit

namespace Run

variable (r : b.Run k crop H s x y x' y' z)
include r

theorem edge (o : v.ann.orient = -1)
    {θ : K} (hi : θ ∈ Icc 0.04 0.06)
    (start : Lap (v.span .lip) (θ*v.span .lip) x)
    (stop : ¬Lap (v.span .lip) (θ*v.span .lip) x') :
    b.Test false .lip 10 x' y' := by
  have low : x' ≤ 0.09*v.span .lip := by kshore (units := [v.span_pos .lip]) [stop,hi]
  have p : Row.lip.Present v.ann := fun _ => o
  have ht : (10:ℝ) ∈ Icc (-10) 10 := ⟨by norm_num,le_rfl⟩
  by_cases n : k ≠ .lip
  · exact r.stop.lee (lip_before n) p (by kshore [low,v.span_pos .lip]) ht false
  replace n := not_not.mp n
  subst k
  refine ⟨ht,p,?_,by rw [b.air_lip]; kshore,
    b.floor_ready ht r.stop.floor⟩
  classical
  by_contra bad
  have j : H ≤ 1.001 := by kshore [r.stop.high]
  have g := r.sign
  have h := r.ride.swell
  rw [v.pattern_span] at h
  rw [Lap.ratio_iff (v.span_pos .lip), mul_div_cancel_right₀ _ (v.span_pos .lip).ne'] at start stop
  obtain ⟨launch,terminal⟩ := r.stop.unprotected bad low
  rcases terminal with ⟨e,u⟩|⟨e,u⟩
  · have a : b.setting .lip z = 1 := by simp [setting,Comb.side,e,b.not_both e]
    have f := r.full (by rw [a,abs_one]) launch
    exact (h.edge j (.of_le f.ge) (by rw [a,mul_one] at g; exact g) hi.1 start stop).not_ge
      (div_nonneg (sub_nonneg.mpr u) (v.len_pos .lip).le)
  · have a : b.setting .lip z = -1 := by simp [setting,Comb.side,e]
    have f := r.full (by rw [a,abs_neg,abs_one]) launch
    rw [a,mul_neg_one] at g
    exact (h.flip.edge j (by rw [neg_sq]; exact .of_le f.ge) g hi.1 start stop).not_ge
      (neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr u) (v.len_pos .lip).le))

end Run

theorem Lit.shell (a : b.Lit k crop H x y z) :
    x ∈ Icc (-0.3*v.span .low) (1.01*v.span .high) := by
  kshore [a.bottom,a.upper,b.spans k,b.spans .low,v.span_pos .low]

theorem Run.wavelet {X X'}
    (r : b.Run k crop H s (v.ann.level X) y (v.ann.level X') y' z)
    (u : Sight v.ann X y) (w : Sight v.ann X' y')
    (price : Price (2*v.slip.dialPrices.Δ) (X'-X)) :
    Wavelet v.ann v.dial v.sound k X X' where
  depth := r.descends
  gap := ⟨y,y',u,w,r.angle,r.gap⟩
  surf := {
    start := r.start.shell
    stop := r.stop.shell
    angle := ⟨y,y',u,w,r.angle.trans (mul_le_mul_of_nonneg_left (b.lengths k).2 (by norm_num))⟩
    cart := fun _ i =>
      (LapEq.of_high ((price.apply i).high (by linarith only [v.slip.room_pos]))
        v.slip.dial_Δ.low).symm
    carry := by
      intro _ _ _ t h
      obtain ⟨m,a,p⟩ := b.split t h
      exact Takes.reach ⟨_,w,r.carry (p.test u)⟩ a
    edge := fun o hi a =>
      or_iff_not_imp_left.mpr fun n =>
        Takes.reach ⟨_,w,r.edge o hi a n⟩ (by decide)
  }

end Vintage.Bank

end

/-!
## Deployment of D wings

Transfer the parabolic ride geometry to actual transmissions, climbing
from pocket charts to the placed wings and including their dressings
by axial rotations and time shifts.
-/

section

open ZoomCalc

-- Common parameters within this implementation of Scallops.

set_option linter.unusedSectionVars false

open T.Glide DSL Set Signals Scallop

variable [Request] [Design] [Forecast] [Widget] [Zoom]
  [Locate] [ArcTheory]
  {v : Vintage}

namespace Vintage.Bank

/-! ### Cartesian displacement -/

private theorem same_ray
    {q : Chord K} {p : Pattern} {z : K} (pv : p.Valid) (h : q.Charted p z)
    {a c : Coord K} (g : p.wavy z a) (g' : p.wavy z c) (e : a.1 = c.1) :
    Price p.fee (q.pos c - q.pos a) := by
  have d : Price p.fee (c.2-a.2) := g'.2.sub g.2
  have delta : c-a = (c.2-a.2) • Wing.unit 3 := by
    have u : Wing.unit 3 = (0,1) :=
      Prod.ext (funext fun i => by fin_cases i <;> rfl) rfl
    rw [u]; exact Prod.ext (by simp [e]) (by simp)
  have near : Price p.fee (c-a) := by
    have j : Price p.fee (c.1-a.1) := by rw [e,sub_self]; exact Price.zero
    exact j.pair d
  have w := pv.window g
  have r := h.pos_rate.hol a w
  refine r.price_sub_disc_of_dir ?_ (near.high pv.broad_lt_fee) mem_disc_self
  intro x hx
  have j := mem_disc.mp hx
  have inside : x ∈ p.window z := by
    constructor
    · change High p.broad (x.1 2-z)
      simpa only [sub_add_sub_cancel] using
        (show High p.broad (x.1 2-a.1 2+(a.1 2-z)) from (j.fst.apply 2).add w.1)
    · simpa only [sub_add_cancel] using
        (show High p.broad (x.2-a.2+a.2) from j.snd.add w.2)
  rw [delta,(r.at_disc hx).difZ_dir_smul]
  have g0 : Price 0 (difZ q.pos x (Wing.unit 3)) := fun i => (h.jac inside).entry i 3
  simpa using d.smul g0

theorem pocket_cost {b : Ann K} {w p : ℝ} (h : b.Regular w)
    {a c : Vec K} (d : Price p (a-c)) :
    Price (p-2*w) (b.pocket a - b.pocket c) := by
  have u : Price (-(2*w)) b.pocketUnit :=
    (h.len.val.div h.a.priceLow).mono (by linarith only)
  have r : Price 0 b.red := by
    rw [h.red]
    simpa using (Price.sqrt (a:=3) (Price.ofNat _))
  have l : Low 0 (3:K) := by
    simpa only [map_ofNat] using (ExactPrice.real (by norm_num : (3:ℝ) ≠ 0)).low
  intro i
  fin_cases i
  · change Price _ (a 0*b.pocketUnit*b.red-c 0*b.pocketUnit*b.red)
    rw [←sub_mul,←sub_mul]
    exact (((d.apply _).mul u).mul r).mono (by linarith only)
  · change Price _ (a 1*b.pocketUnit/3-c 1*b.pocketUnit/3)
    rw [←sub_div,←sub_mul]
    exact (((d.apply _).mul u).div l).mono (by linarith only)
  · change Price _ ((b.pdag+a 2/b.a)-(b.pdag+c 2/b.a))
    rw [add_sub_add_left_eq_sub,←sub_div]
    exact ((d.apply _).div h.a.priceLow).mono (by linarith only [h.width])
  · change Price _ (a 3/b.a-c 3/b.a)
    rw [←sub_div]
    exact ((d.apply _).div h.a.priceLow).mono (by linarith only [h.width])

open Rotate Viewfinder

theorem cart_cost {b : Ann K} {w p : ℝ} (h : b.Regular w)
    {a c} (g : a ∈ b.pocketBand) (f : c ∈ b.pocketBand) (d : Price p (a-c))
    (t z : K) :
    Price (p-2*w)
      ((Iso.az t z).pos (b.pocketChart a) - (Iso.az t z).pos (b.pocketChart c)) := by
  have band u (hu : u ∈ b.pocketBand) : b.pocket u ∈ b.band := hu
  have k u (hu : u ∈ b.band) : slide t z u ∈ b.band := by
    change b.Wide (u 2 + 0)
    rwa [add_zero]
  change Price _ ((Iso.az t z).pos (b.chart _) - (Iso.az t z).pos (b.chart _))
  rw [Iso.pos_az_eq,Iso.pos_az_eq,
    ← h.chart_slide (band a g), ← h.chart_slide (band c f)]
  apply h.chart_price_sub (k _ g) (k _ f)
  rw [slide,slide,add_sub_add_right_eq_sub]
  exact pocket_cost h d

variable [Jump]

private theorem run_cost {c : Coil} (h : c.Tuned) {a b} (r : c.Run a b) (t z) :
    Price (2*c.room)
      ((Iso.az t z).pos (c.wing.chart.pos b) - (Iso.az t z).pos (c.wing.chart.pos a)) := by
  have p := h.pattern
  have jump := Jump.coil h
  have g := jump.glint r.lit
  have f := jump.glint r.lit'
  have f' := f.wavy
  rw [← r.lab] at f'
  rw [(h.place g.center f').pos,(h.place g.center g.wavy).pos]
  refine (cart_cost p.regular f.band g.band (p:=c.fee) ?_ t z).mono ?_
  · rw [Coil.pocket,Coil.pocket,
      (h.place g.center f').play,(h.place g.center g.wavy).play]
    have d := same_ray p (h.safe g.center).toCharted g.wavy f' r.lab
    unfold Coil.place
    split
    · let q := (c.chord (c.spindle.center a.1)).pos
      have m (i) : Price c.fee (-q b i - -q a i) := by
        rw [show -q b i - -q a i = -(q b i-q a i) by ring]
        exact (d.apply i).neg
      intro i
      fin_cases i
      exacts [m 0,m 1,d.apply 2,m 3]
    · exact d
  · linarith only [p.cost_pos,p.bend_cost,p.pitch_ge,p.fee_ge]

/-! ### Deployment and lift back to pocket sightings -/

variable (b : v.Bank)

include b

theorem deploy {crop a e w k} (h : v.Has k (a,e)) (g : v.Eligible crop a e w) :
    ∃ t z, w = Breeze.wing (.az t z) (b.coil crop a e).wing := by
  obtain ⟨t,z,rfl⟩ := g
  rw [b.stave crop h.1]
  exact ⟨t,z,rfl⟩

theorem az_level (t z : K) (X : Vec K) :
    v.ann.level ((Iso.az t z).pos X) = v.ann.level X := by
  rw [Iso.pos_az_eq,Ann.level,b.fresh.regular.pitch_time,b.fresh.regular.pitch_rot]
  rfl

theorem az_sight (t z : K) {X Y} (g : Sight v.ann X Y) :
    Sight v.ann ((Iso.az t z).pos X) Y := by
  rw [Iso.pos_az_eq]
  exact sight_slide b.fresh.regular g t z

variable {k : Row} {i : Year.Cell × Bool} (h : v.Has k i)
include h

theorem present_has : k.Present v.ann := by
  rintro rfl
  rw [b.fresh.orient, ite_eq_left (lip_main h.1 (isLip_iff.mpr ?_))]
  have e := h.2
  unfold row at e
  split at e
  next a =>
    split at e
    next d => exact ⟨Fin.ext a,d⟩
    contradiction
  split at e <;> contradiction

theorem tooth {y} (s : (b.ribbon i.1 i.2).Shows v.ann i.2 y) :
    (b.comb k).Tooth y :=
  ((b.grid k).display (b.present_has h)).tooth h s

variable (crop : Bool)
abbrev craft (crop : Bool) (i : Year.Cell × Bool) := b.coil crop i.1 i.2

local notation "craftHere" => craft b crop i

theorem spot {a} (l : 0 < (craftHere).wing.chart.light a) :
    b.Lit k crop ((craftHere).crest a.1) ((craftHere).depth a) ((craftHere).mer a) ((craftHere).pole a) := by
  obtain rfl := h.2
  have r := b.tuned crop h.1 i.2
  have g := (Jump.coil r).glint l
  exact ⟨b.present_has h,b.tooth h (g.center.shows _ _),r.spot l,g.launch.2,g.depth⟩

theorem heading {a} (l : 0 < (craftHere).wing.chart.light a) :
    b.setting k ((craftHere).pole a) =
    mirror (craftHere).rev ((craftHere).ribbon.side ((craftHere).spindle.center a.1)) := by
  have g := ((Jump.coil (b.tuned crop h.1 i.2)).glint l).center
  have s : (craftHere).ribbon.side _ = b.setting k _ := (b.grid k).side h.1 h.2 i.2 g
  rw [Coil.pole,s]
  unfold mirror
  split
  · exact b.setting_rev _
  · rfl

theorem launch {a c} (r : (craftHere).Run a c) :
    let u := craftHere
    b.Run k crop (u.crest a.1) (u.shove a.1) (u.depth a) (u.mer a)
      (u.depth c) (u.mer c) (u.pole a) := by
  obtain rfl := h.2
  have t : (craftHere).Tuned := b.tuned crop h.1 i.2
  have f := (t.lit.wavy r.lit).face
  refine ⟨b.spot h crop r.lit,?_,r.ride t,?_,?_,?_⟩
  · rw [Coil.pole,r.lab]
    exact b.spot h crop r.lit'
  · rw [b.heading h crop r.lit]
    exact fun g => Coil.shove_zero (by unfold mirror at g; split at g <;> simpa using g)
  · rw [b.heading h crop r.lit, Coil.shove]
    unfold mirror; split
    · rw [neg_mul_neg]; exact swing_sign
    · exact swing_sign
  · rw [b.heading h crop r.lit, Coil.shove]
    change _ → _ → bend (craftHere).b _ * _ = _
    have p := lt_of_lt_of_le (by norm_num : (0 : K) < 0.499) (f.bend_range t).1
    rw [f.bend_eq t] at p ⊢
    unfold mirror; split
    · rw [neg_sq,abs_neg]
      exact swing_full p
    · exact swing_full p

variable (t z : K)

local notation "sheet" => Breeze.wing (Iso.az t z) (Coil.wing (craft b crop i))

theorem position {a} (l : 0 < (craftHere).wing.chart.light a) :
    v.ann.level ((sheet).chart.pos a) = (craftHere).depth a ∧
      Sight v.ann ((sheet).chart.pos a) ((craftHere).mer a) := by
  have j : (craftHere).Tuned := b.tuned crop h.1 i.2
  have g := j.lit.wavy l
  rw [Breeze.wing_pos,Iso.symm_az,b.az_level]
  exact ⟨j.level g,b.az_sight _ _ (j.sight g)⟩

theorem dressed_lamp {X} (g : Lamp (sheet) X) :
    Splash v.ann v.dial v.sound k crop X :=
  let ⟨_,l,e⟩ := g
  let ⟨dep,sig⟩ := b.position h crop t z l
  e ▸ (b.spot h crop l).splash dep sig

theorem dressed_taper {a}
    (l : 0 < (sheet).chart.light a)
    (s : 0 < (sheet).shine a.1) (g : (sheet).canvas a ≠ 1) :
    (k.tier = 0 → v.ann.level ((sheet).chart.pos a) ≤ -0.09 * k.diam v.dial) ∧
    (0 < k.tier → v.ann.level ((sheet).chart.pos a) ≤ 3 * shoal v.dial k crop) := by
  have j : (craftHere).Tuned := b.tuned crop h.1 i.2
  have low : (craftHere).depth a ≤ (craftHere).taper.hi :=
    le_of_not_ge fun e => g ((Jump.coil j).full s (j.lit.wavy l) e)
  rw [(b.position h crop t z l).1]
  have tap : (craftHere).taper = k.taper v.dial crop := by rw [←h.2]; rfl
  constructor
  · intro a
    refine low.trans ?_
    rw [tap,Row.taper,ite_eq_left a]
    exact mul_le_mul_of_nonneg_right (by norm_num) (v.span_pos k).le
  · intro a
    refine low.trans ?_
    rw [tap,Row.taper,ite_eq_right a.ne',shoal]
    split <;> dsimp only
    · kshore [show 0 < v.dial.W from v.slip.dial_W_pos]
    · kshore [show 0 < v.dial.Ldiam from v.slip.L_pos]

theorem dressed_swoop {X X'} (s : Swoop (sheet) X X') :
    Wavelet v.ann v.dial v.sound k X X' ∧
    Price (2*v.slip.dialPrices.Δ) (X'-X) := by
  have k' : ∃ Y Y', X = (Iso.az t z).symm.pos Y ∧ X' = (Iso.az t z).symm.pos Y' ∧
      Swoop (craftHere).wing Y Y' := by
    obtain ⟨_,_,_,l,l',rfl,rfl,g⟩ := s
    exact ⟨_,_,rfl,rfl,_,_,_,l,l',rfl,rfl,g⟩
  obtain ⟨Y,Y',rfl,rfl,g⟩ := k'
  have j : (craftHere).Tuned := b.tuned crop h.1 i.2
  obtain ⟨a,c,r,rfl,rfl⟩ := j.run g
  obtain ⟨dep,sig⟩ := b.position h crop t z r.lit
  obtain ⟨dep',sig'⟩ := b.position h crop t z r.lit'
  have rr := b.launch h crop r
  dsimp only at rr
  rw [← dep, ← dep'] at rr
  have cost : Price (2*(craftHere).room) ((sheet).chart.pos c - (sheet).chart.pos a) := by
    rw [Breeze.wing_pos,Breeze.wing_pos,Iso.symm_az]
    exact run_cost j r _ _
  exact ⟨rr.wavelet sig sig' cost,cost⟩

theorem tide {w} (g : v.Eligible crop i.1 i.2 w) : Tide v.ann v.dial v.sound k crop w := by
  obtain ⟨t,z,rfl⟩ := b.deploy h g
  exact ⟨b.dressed_lamp h crop t z,b.dressed_taper h crop t z,
    fun s => (b.dressed_swoop h crop t z s).1⟩

theorem strong {w X X'} (g : v.Eligible crop i.1 i.2 w) (s : Swoop w X X') :
    Price (2*v.slip.dialPrices.Δ) (X'-X) := by
  obtain ⟨t,z,rfl⟩ := b.deploy h g
  exact (b.dressed_swoop h crop t z s).2

end Vintage.Bank

end

/-!
## Coverage zones and disc-scale stability

For a wing that displays a tooth, define zones qualified by this tooth.
The qualifying tests include two margins adapted to the tooth's
rulings (upper **and** lower launch height) as well as aperture
and lower depth. The zones will be used with entry and exit
margins to place badges and aprons.

Zones and footprints are stable at a year's spacetime disc scale.
Center displacement is also affordable on the incoming width
for footprints high enough.
-/

section

open ZoomCalc

-- Common parameters within this implementation of Scallops.

set_option linter.unusedSectionVars false

open T.Glide DSL Set Signals Scallop Viewfinder

variable [Request] [Design] [Forecast] [Widget] [Zoom]
  [Locate] [ArcTheory]
  {v : Vintage}

namespace Vintage.Bank

variable (b : v.Bank) {k : Row} {X X' : Vec K} {y y' z : K}

abbrev width (v : Vintage) : ℝ := v.slip.x * c 100

/-! ### Stability -/

include b

theorem ann_small : 100*v.slip.annulusFee ≤ v.slip.dialPrices.W := by
  have p := b.fresh.valid .high
  change 100*(v.pattern .high).cost ≤ _
  refine le_trans ?_ v.slip.pitch_W
  change _ ≤ 20 * (v.pattern .high).pitch
  linarith only [p.cost_pos,p.buffer_ge,p.room_ge,p.pitch_ge]

private theorem current (k : Row) :
    2*k.fee v.slip + v.slip.annulusFee ≤ width v := by
  have h : 20*v.slip.x ≤ width v := by eprice [v.slip.pos]
  have s := b.fresh.seq
  linarith only [h,(s.fee_bounds k).2,b.ann_small,s.W_lt_delta,s.delta_lt_x,v.slip.pos]

private theorem previous (p : v.slip.age ≠ 0) :
    2*Row.high.fee v.slip + v.slip.annulusFee ≤ v.slip.old * c 100 := by
  have e : v.slip.dialPrices.W = 2 * (v.slip.old * Depth.U) := by
    rw [Slip.dialPrices, show (v.slip.age == 0) = false by simpa using p]
    rfl
  have h : 2*v.slip.dialPrices.W ≤ v.slip.old * c 100 := by
    rw [e]; eprice [b.fresh.seq.old_pos]
  rw [Row.fee]
  linarith only [h,b.ann_small,v.slip.annulusFee_pos]

private theorem move {p}
    (u : 2*k.fee v.slip + v.slip.annulusFee ≤ p)
    (e : High p (X'-X)) (a : |v.ann.level X| ≤ 2*v.span .high)
    (s : Sight v.ann X y) :
    LapEq (v.span k) (v.ann.level X') (v.ann.level X) ∧
    ∃ y', Sight v.ann X' y' ∧ LapEq (v.len k) y y' := by
  have d := b.fresh.seq.fee_pos k
  obtain ⟨y',s',f⟩ := (safe_high b.fresh.regular (b.scope a)).move
    b.fresh.regular s (by linarith only [u,d]) e
  exact ⟨.of_high ((level_high b.fresh.regular e).mono (by linarith only [u]))
      (v.slip.diam_price k).low,
    y', s', LapEq.symm (.of_high (f.mono (by linarith only [u,d])) (v.slip.ℓ_price k).low)⟩

theorem disc_level (e : X' ∈ disc (width v) X) (k) :
    LapEq (v.span k) (v.ann.level X') (v.ann.level X) :=
  .of_high ((level_high b.fresh.regular (mem_disc.mp e)).mono (by linarith only [b.current k]))
    (v.slip.diam_price k).low

theorem disc_sight (e : X' ∈ disc (width v) X) (k)
    (a : |v.ann.level X| ≤ 2*v.span .high)
    (s : Sight v.ann X y) :
    ∃ y', Sight v.ann X' y' ∧ LapEq (v.len k) y y' :=
  (b.move (b.current k) (mem_disc.mp e) a s).2

private theorem thin (n : k ≠ .high) : LapEq v.dial.W (v.span k) 0 := by
  apply LapEq.of_high _ v.slip.dial_W.low
  rw [sub_zero]
  have h := b.fresh.seq
  refine (v.slip.diam_price k).price.high ?_
  cases k
  · rw [Row.fee,v.slip.prices_a]
    linarith only [h.W_lt_delta,h.delta_lt_x,h.W_pos]
  · rw [Row.fee]; linarith only [h.W_lt_delta,h.W_pos]
  · rw [Row.fee]; linarith only [h.W_lt_delta,h.W_pos]
  · exact (n rfl).elim

variable {s : Bool} {j : ℤ} {t : ℝ} {x : K}

omit b in
theorem Test.size {b} (a : (b : v.Bank).Test s k t x y) : |x| ≤ 2*v.span .high := by
  kshore [a.upper,a.lower,b.spans k,b.spans .low,v.span_pos .low]

private theorem here (ht : t ∈ Icc (-10) 10) (e : X' ∈ disc (width v) X)
    (h : Reached v.sound s j t X) : Reached v.sound s j t X' := by
  obtain ⟨k,r,y,c,a⟩ := b.split ht h
  obtain ⟨_,g,d⟩ := b.disc_sight e k a.size c
  exact Takes.reach ⟨_,g,a.persists d (b.disc_level e _).le
    (.inr (b.disc_level e _).symm.le)⟩ r

private theorem there (ht : t ∈ Icc (-10) 10) (p : v.slip.age ≠ 0)
    (e : High (v.slip.old * c 100) (X'-X))
    (l : 1e-11 * v.dial.W ≤ v.ann.level X) (g : 0 ≤ v.ann.level X')
    (h : Reached v.sound s j t X) : Reached v.sound s j t X' := by
  obtain ⟨k,r,y,c,a⟩ := b.split ht h
  obtain rfl : k = Row.high := by
    by_contra n
    kshore (units := [show 0 < v.dial.W from v.slip.dial_W_pos]) [l,b.thin n,a.upper]
  obtain ⟨f,_,u,d⟩ := b.move (b.previous p) e a.size c
  exact Takes.reach ⟨_,u,a.persists d f.le (.inl (by kshore [g,v.span_pos .low]))⟩ r

theorem blur : Blur v.ann v.slip v.sound where
  now ht e := ⟨b.here ht e,b.here ht (mem_disc.mpr (mem_disc.mp e).sub_symm)⟩
  incoming p := by
    intro X X' s j t ht e l
    have f : LapEq v.dial.W (v.ann.level X') (v.ann.level X) := by
      have u := b.previous p
      rw [Row.fee] at u
      exact .of_high ((level_high b.fresh.regular (mem_disc.mp e)).mono (by linarith only [u]))
        v.slip.dial_W.low
    have g : 0 < v.dial.W := v.slip.dial_W_pos
    change 1e-10 * v.dial.W ≤ _ at l
    have a : 1e-11 * v.dial.W ≤ v.ann.level X' := by kshore (units := [g]) [l,f]
    exact ⟨b.there ht p (mem_disc.mp e) (by kshore [l,g]) (by kshore [a,g]),
      b.there ht p (mem_disc.mp e).sub_symm a (by kshore [l,g])⟩

/-! ### Zone geometry -/

omit b

def quay (v : Vintage) (j : ℤ) :=
  if j = 0 then -1e-8*v.span .lip else 1e-8*v.span .low

def sand (v : Vintage) (j : ℤ) (x : K) :=
  if j = 0 then 1e9 * (x/v.span .lip) + 10 else 1e9 * (x/v.span .low) - 10

theorem sand_quay : sand v j (quay v j) = 0 := by
  unfold sand quay; split
  · kshore (units := [v.span_pos .lip])
  · kshore (units := [v.span_pos .low])

theorem sand_strict : StrictMono (sand v j) := by
  intro x x' e
  unfold sand; split
  · kshore (units := [v.span_pos .lip]) [e]
  · kshore (units := [v.span_pos .low]) [e]

theorem before_nonzero (n : k.tier ≠ 0) : Before .low k := by
  cases k <;> norm_num [Row.tier,Before, Row.rung] at *

include b in
theorem quay_size (k : Row) : |quay v k.tier| ≤ 1e-8*v.span k := by
  unfold quay; split
  · kshore [b.spans k,v.span_pos .lip]
  · kshore [b.span_compare (before_nonzero ‹_›), v.span_pos .low]

/-- Zone thresholds. -/
structure Grades where
  top : ℝ
  bottom : ℝ
  height : ℝ
  margin : top ∈ Icc (-10) 10
  floor : -2 ≤ bottom
  lo : 2e-6 ≤ height

/-- Qualification by a gap. -/
structure Zone (k : Row) (m : Grades) (x y g : K) : Prop where
  roof : Lap 1 (b.chart.height k x y g) (limit m.top)
  air : AtLeast (b.chart.air k y) m.top
  bottom : AtLeast (sand v k.tier x) m.bottom
  lo : AtLeast (b.chart.height k x y g) m.height

abbrev Show (i : Year.Cell × Bool) (z : K) :=
  (b.ribbon i.1 i.2).Shows v.ann i.2 z

/-- Qualification by a displayed tooth of the wing. -/
structure Bay (k : Row) (i : Year.Cell × Bool) (m : Grades) (x y z : K) : Prop
    extends b.Zone k m x y (y-z) where
  has : v.Has k i
  shows : b.Show i z

include b

theorem height_abs {g g'} (e : |g| = |g'|) :
    b.chart.height k x y g = b.chart.height k x y g' :=
  le_antisymm (b.height_mono e.le) (b.height_mono e.ge)

variable {b} {m : Grades} {g : K} {i : Year.Cell × Bool}

namespace Zone

variable (p : b.Zone k m x y g)
include p

theorem congr_gap {g'} (e : |g| = |g'|) : b.Zone k m x y g' :=
  ⟨by rw [←b.height_abs e]; exact p.roof,p.air,p.bottom,
   by rw [←b.height_abs e]; exact p.lo⟩

theorem lower : -2e-8*v.span k ≤ x ∧ -2e-8*v.span .low ≤ x := by
  have u : -3 ≤ sand v k.tier x := by kshore [m.floor,p.bottom]
  unfold sand at u; split at u
  · kshore (units := [v.span_pos .lip]) [u,b.spans k,b.spans .low]
  · kshore (units := [v.span_pos .low]) [u,v.span_pos k]

theorem taper : (k.taper v.dial false).hi ≤ x := by
  rw [Row.taper]
  split
  · change -0.1*v.span k ≤ x
    kshore [p.lower,v.span_pos k]
  next n =>
    rw [ite_eq_right (by simp)]
    have a := p.bottom
    rw [sand,ite_eq_right n] at a
    change 2e-20*v.span .low ≤ x
    kshore (units := [v.span_pos .low]) [a,m.floor]

theorem height : b.chart.height k x y g ≤ 1.001 := by
  kshore [p.roof,limit_range m.margin]

theorem angle : |g| ≤ 2*v.len k := b.gap_limit p.height

theorem limit : |x| ≤ 2*v.span k := by
  kshore (units := [v.span_pos k]) [p.lower,p.height,b.depth_le k x y g]

theorem size : |x| ≤ 2*v.span .high := by kshore [p.limit,b.spans k]

theorem shift {x' g'} (u : AtLeast (sand v k.tier x') m.bottom)
    (d : LapEq (v.span k) x' x) (e : LapEq (v.len k) y y')
    (a : LapEq (v.len k) g g') :
    b.Zone k m x' y' g' := by
  have s : |y'-y| ≤ 100*v.len k := by kshore (units := [v.len_pos k]) [e]
  have h : LapEq 1 (b.chart.height k x y g) (b.chart.height k x' y' g') :=
    LapEq.pair.mpr ⟨b.height_fall ((abs_sub_comm ..).trans_le s)
      (by kshore [a]) (by kshore (units := [v.len_pos k]) [a,p.angle]) d.symm.le,
      b.height_fall s (by kshore [a]) (by kshore [p.angle]) d.le⟩
  exact ⟨h.symm.le.trans p.roof,p.air.trans (b.air_motion s).le,u,p.lo.trans h.le⟩

end Zone

variable [Jump]

namespace Bay

theorem test (p : b.Bay k i m x y z) : b.Test false k m.top x y :=
  ⟨m.margin,b.present_has p.has,
   .trans (.of_le (b.height_mono (b.gap_le (b.tooth p.has p.shows)))) p.roof,
   p.air,b.floor_ready m.margin (by kshore [p.toZone.lower,v.span_pos .low])⟩

theorem move (p : b.Bay k i m (v.ann.level X) y z)
    (s : Sight v.ann X y) (e : X' ∈ disc (width v) X) :
    ∃ y', Sight v.ann X' y' ∧ b.Bay k i m (v.ann.level X') y' z := by
  obtain ⟨y',f,d⟩ := b.disc_sight e k p.toZone.size s
  refine ⟨_,f,p.toZone.shift (p.bottom.trans ?_) (b.disc_level e _) d (by kshore [d]),
    p.has,p.shows⟩
  unfold sand; split
  · kshore (units := [v.span_pos .lip]) [b.disc_level e .lip]
  · kshore (units := [v.span_pos .low]) [b.disc_level e .low]

theorem past (p : b.Bay k i m (v.ann.level X) y z)
    (s : Sight v.ann X y) (d : v.ann.level X = quay v k.tier)
    (e : X' ∈ disc (width v) X) :
    Crest.Past v.ann v.sound k.tier X' := by
  unfold quay at d
  split at d
  · left
    kshore (units := [v.span_pos .lip]) [d,b.disc_level e .lip]
  next n =>
    right
    have a : Row.low.tier ≤ k.tier - 1 := by
      change 0 ≤ _
      have := k.tier_range.1
      omega
    apply (b.blur.now (by constructor <;> norm_num) e).mp
    apply Takes.reach (b:=b) _ a
    exact ⟨_,s,b.acquire_ap
      (p.test.ap.mono v.slip.dial_Δ_pos.le (before_nonzero n))
      (by constructor <;> norm_num) (by intro; contradiction)
      (by kshore [d,v.span_pos .low]) (by kshore [d,v.span_pos .low]) _⟩

end Bay

/-! ### Coverage -/

variable (b)

private theorem into_hull (d : b.gap k false y ≤ 0.5*v.len k) :
    ∃ w, |y-w| = 0.7*v.len k ∧ b.Inside k w := by
  have l := v.len_pos k
  replace d := b.hull_le.trans d
  simp only [Inside,gap,ite_true,Comb.hull] at d ⊢
  by_cases h : v.ann.orient = 1
  · exact ⟨y + 0.7*v.len k, by kshore [l],ite_eq_left h⟩
  simp only [ite_eq_right h] at d ⊢
  obtain ⟨z,p,e⟩ := b.posts.nearest y
  replace d := (le_max_right ..).trans d
  rw [e] at d
  have r : v.len k ≤ (b.comb k).radius := by kshore [b.room_tooth k,b.radius k,l]
  rcases le_total y z with u|u
  · refine ⟨y + 0.7*v.len k, by kshore [l],max_eq_left ?_⟩
    exact sub_nonpos.mpr ((b.posts.le _ p).trans (by kshore [r,l,d,u]))
  · refine ⟨y - 0.7*v.len k, by kshore [l],max_eq_left ?_⟩
    exact sub_nonpos.mpr ((b.posts.le _ p).trans (by kshore [r,l,d,u]))

private theorem farther (d : b.gap k false y ≤ 0.5*v.len k) :
    ∃ z, (b.comb k).Tooth z ∧ |y-z| ∈ Icc (0.6*v.len k) (0.8*v.len k) := by
  obtain ⟨w,f,h⟩ := b.into_hull d
  obtain ⟨z,a,e⟩ := (b.grid k).nearest w
  have near := e.ge.trans (b.small h false)
  exact ⟨z,a,by kshore [near,f]⟩

theorem hill (l : 0 ≤ x) (a : 0.5*v.len k ≤ |g|) : 0.1 ≤ b.chart.height k x y g := by
  have r : 0.25 ≤ (g/v.len k)^2 := by
    rw [div_pow,← sq_abs g]
    kshore (units := [v.len_pos k]) [a*abs_nonneg g,a]
  rw [height]
  kshore (units := [v.span_pos k])
    [l,r*b.κ_pos y,b.κ_range y,le_max_right (-0.25) (x/v.span k)]

/-- Usually use a nearest tooth. If too low for this, switch
to one a little farther away (still very safe for the roof). -/
private theorem witness (p : b.Test false k t x y) (l : 0 ≤ x) :
    ∃ z, (b.comb k).Tooth z ∧ 0.1 ≤ b.chart.height k x y (y-z) ∧
      Lap 1 (b.chart.height k x y (y-z)) (limit t) := by
  rcases le_or_gt 0.1 (b.roof false k x y) with u|u
  · obtain ⟨z,a,e⟩ := (b.grid k).nearest y
    have r : b.roof false k x y = b.chart.height k x y (y-z) :=
      b.height_abs ((abs_of_nonneg (b.gap_pos ..)).trans e)
    exact ⟨z,a,by rw [←r]; exact u,by rw [←r]; exact p.roof⟩
  have d : b.gap k false y ≤ 0.5*v.len k :=
    le_of_not_ge (fun e => u.not_ge (b.hill l (e.trans (le_abs_self _))))
  obtain ⟨z,a,lo,hi⟩ := b.farther d
  have s : x/v.span k ≤ 0.1 := (b.depth_le ..).trans u.le
  refine ⟨z,a,b.hill l (by kshore [lo,v.len_pos k]),.of_le ?_⟩
  have r : ((y-z)/v.len k)^2 ≤ 0.64 := by
    kshore (units := [v.len_pos k]) [abs_le.mp hi * abs_le.mp hi]
  rw [height]
  kshore [r*b.κ_pos y,b.κ_range y,max_le (by norm_num : (-0.25:K) ≤ 0.1) s,limit_range p.margin]

theorem cover
    (g : Reached v.sound false j m.top X)
    (l : 0 ≤ v.ann.level X)
    (n : ¬ Reached v.sound false (j-1) m.top X)
    (d : m.bottom ≤ 1) (u : m.height ≤ 0.1) :
    ∃ k : Row, k.tier = j ∧ ∃ i y z, Sight v.ann X y ∧ b.Bay k i m (v.ann.level X) y z := by
  obtain ⟨k,h,r⟩ := b.split m.margin g
  obtain rfl : k.tier = j := le_antisymm h
    (le_of_not_gt fun a => n (r.reach (by omega)))
  obtain ⟨y,f,p⟩ := r
  obtain ⟨z,a,lo,q⟩ := b.witness p l
  obtain ⟨i,s,e⟩ := ((b.grid k).display p.present).full a
  refine ⟨k,rfl,i,y,z,f,⟨q,p.air,?_,by kshore [lo,u]⟩,s,e⟩
  unfold sand; split
  · kshore (units := [v.span_pos .lip]) [l,d]
  next a =>
    have e' : Row.low.tier ≤ k.tier-1 := by
      change 0 ≤ _
      have := k.tier_range.1
      omega
    have lower : 0.999*v.span .low ≤ v.ann.level X :=
      le_of_not_ge (fun e => n (Takes.reach ⟨_,f,b.acquire_ap
        (p.ap.mono v.slip.dial_Δ_pos.le (before_nonzero a)) m.margin
        (by intro; contradiction) e (by kshore [l,v.span_pos .low]) _⟩ e'))
    kshore (units := [v.span_pos .low]) [lower,d]

/-! ### Rulings -/

variable {b}

namespace Bay

local notation "barge" => craft b false i
variable {a : Coord K}

theorem parallax (p : b.Bay k i m x y z) :
    LapEq 1 (x/v.span k + bend v.ann z * ((y-z)/v.len k)^2)
      (b.chart.height k x y (y-z)) := by
  have g := p.toZone.angle
  have d : |y-z| ≤ 5*v.len k := by kshore [g]
  have d' : |y-z| ≤ 100*v.len k := by kshore [g]
  have e : LapEq 1 (b.chart.height k x z (y-z)) (b.chart.height k x y (y-z)) :=
    LapEq.pair.mpr ⟨b.height_fall ((abs_sub_comm ..).trans_le d') Lap.rfl d Lap.rfl,
      b.height_fall d' Lap.rfl d Lap.rfl⟩
  rwa [height,b.κ_eq ((b.grid k).ap (b.tooth p.has p.shows)),max_eq_right
    (by kshore (units := [v.span_pos k]) [p.toZone.lower])] at e

theorem height_crest (p : b.Bay k i m x y z) (f : (barge).Face a x y z) :
    LapEq 1 (b.chart.height k x y (y-z)) ((barge).crest a.1) := by
  apply p.parallax.symm.trans
  obtain rfl := p.has.2
  rw [←v.pattern_span]
  exact f.parabola (b.tuned _ p.has.1 _)

theorem beacon (p : b.Bay k i m x y z) (f : (barge).Face a x y z)
    (h : 0 < m.top) :
    (barge).wing.chart.light a = 1 ∧ (barge).wing.canvas a = 1 ∧
    (barge).wing.shine a.1 = 1 := by
  have c := p.height_crest f
  apply f.full (b.tuned _ p.has.1 _)
  · change _ ∈ Icc 1e-6 1
    refine ⟨by kshore [m.lo,p.lo,c],?_⟩
    have n := (height_iff.mpr (c.symm.le.trans p.roof)).strict h
    rw [map_zero,heightScore,unit_eq,lt_div_iff₀ fuzz_pos] at n
    kshore [n]
  · obtain rfl := p.has.2; exact p.toZone.taper

/-- Anywhere on the illuminated ruling of the qualified face. -/
theorem back (p : b.Bay k i m x y z) (f : (barge).Face a x y z)
    {a' : Coord K} (e : a'.1 = a.1)
    (l : 0 < (barge).wing.chart.light a') :
    b.Test false k m.top ((barge).depth a') ((barge).mer a') := by
  have lit := b.spot p.has false l
  refine ⟨m.margin,lit.present,(lit.bound _).trans ?_,?_,b.floor_ready m.margin lit.floor⟩
  · rw [e]
    exact (p.height_crest f).symm.le.trans p.roof
  · have d := lit.offset
    have eq : (barge).pole a' = (barge).pole a := by unfold Coil.pole; rw [e]
    rw [eq] at d
    obtain ⟨_,r,rfl,rfl⟩ := f.turn
    have g : |(barge).mer a' - (barge).mer a| ≤ 100*v.len k := by
      kshore [d,p.toZone.angle]
    exact p.air.trans (.trans (.of_le (b.turn _ r).air.le) (b.air_motion g).le)

theorem short (p : b.Bay k i m x y z) {q : Vec K} (d : q 2 = x) (e : q 3 = y) :
    (barge).short z q := by
  have h := b.fresh.valid k
  have g := h.allowanceD (x:=x) (by rw [v.pattern_span]; kshore [p.toZone.limit])
  have f := h.allowanceℓ (x:=y-z) (by
    change _ ≤ _ * v.len k; kshore [p.toZone.angle])
  obtain rfl := p.has.2
  subst x y
  exact ⟨g,f⟩

open Rotate

theorem through (p : b.Bay k i m (v.ann.level X) y z)
    (s : Sight v.ann X y)
    (h : 0 < m.top) {w} (e : v.Eligible false i.1 i.2 w) :
    Crest.Through v.sound k.tier m.top w X := by
  obtain ⟨t,r,rfl⟩ := b.deploy p.has e
  obtain ⟨q,hq,xq,yq⟩ := (b.az_sight t r s).via_pocket b.fresh.regular
  have d := Cove.level b.fresh.regular hq
  rw [xq,b.az_level] at d
  have g : (barge).Tuned := b.tuned false p.has.1 _
  obtain ⟨⟨u,v₀⟩,f,pos,_⟩ := g.hit p.shows (p.short d.symm yq)
  rw [yq,←d] at f
  obtain ⟨a,c,shine⟩ := p.beacon f h
  refine ⟨u,v₀,?_,shine,c,a,?_⟩
  · exact (congrArg _ (pos.trans xq)).trans ((Iso.az t r).pos_symm_pos X)
  · intro v' l
    obtain ⟨level,sight⟩ := b.position p.has false t r l
    exact Takes.reach (b:=b) ⟨_,sight,level.symm ▸ p.back f rfl l⟩ le_rfl

end Bay

end Vintage.Bank

end

/-!
## Marking the bays

Liftable badges and aprons based on the zone qualification.
Inner thresholds trigger a marker value of one; positives
still qualify with the outer thresholds. We use that distinct
displayed teeth of the same ribbon are very far apart, so the
local search for the relevant center causes no lifting issues.
-/

section

open ZoomCalc

-- Common parameters within this implementation of Scallops.

set_option linter.unusedSectionVars false

open T.Glide DSL Set Signals Scallop Viewfinder

variable [Request] [Design] [Forecast] [Widget] [Zoom]
  [Locate] [ArcTheory]
  {v : Vintage}

namespace Vintage.Bank

/-! ### Gates -/

structure Gate where
  outside : Grades
  inside : Grades
  top : outside.top < inside.top
  bottom : outside.bottom < inside.bottom
  height : outside.height < inside.height

def meter (l r : ℝ) (x : K) : K :=
  2 * (x-K.real l) / (K.real r-K.real l)

namespace Gate

variable {l r : ℝ} {x : K}

theorem meter_full (d : l < r) (h : AtLeast x r) : 1 ≤ meter l r x := by
  have p : 0 < K.real r-K.real l := by kshore [d]
  rw [meter,le_div_iff₀ p]
  kshore [d,h]

theorem meter_support (d : l < r) (h : 0 < meter l r x) : AtLeast x l := by
  have p : 0 < K.real r-K.real l := by kshore [d]
  rw [meter,lt_div_iff₀ p] at h
  kshore [h]

variable (g : Gate)

/-- Gate input signals: air, sand and parabolic height -/
def signal (a s h : K) :=
  max 0 (min 1 (min
    (meter g.outside.top g.inside.top (min (heightScore h) a))
    (min (meter g.outside.bottom g.inside.bottom s)
         (meter g.outside.height g.inside.height h))))

theorem range (a s h) : g.signal a s h ∈ Icc 0 1 :=
  ⟨le_max_left .., max_le zero_le_one (min_le_left ..)⟩

section

variable {A R : Type} [Reps A R]

private theorem meter_lifts (l r) {f : A → K} (h : Lifts f) :
    Lifts (fun a => meter l r (f a)) := by
  simp only [meter,div_eq_mul_inv]
  exact .mul (.mul (.const _) (h.sub (.const _))) (.const _)

theorem lifts {a s t : A → K} (ha : Lifts a) (hs : Lifts s) (ht : Lifts t) :
    Lifts (fun i => g.signal (a i) (s i) (t i)) := by
  have u : Lifts (fun i => heightScore (t i)) := by
    simp only [heightScore,div_eq_mul_inv]
    exact .mul (.sub (.const _) ht) (.const _)
  exact .max (.const _) (.min (.const _) (.min
    (meter_lifts _ _ (u.min ha))
    (.min (meter_lifts _ _ hs) (meter_lifts _ _ ht))))

end

variable {b : v.Bank} {k : Row} {y d : K}

theorem full (p : b.Zone k g.inside x y d) :
    g.signal (b.chart.air k y) (sand v k.tier x) (b.chart.height k x y d) = 1 :=
  le_antisymm (g.range ..).2 (le_max_of_le_right (le_min le_rfl (le_min
    (meter_full g.top (AtLeast.min_iff.mpr ⟨height_iff.mpr p.roof,p.air⟩))
    (le_min (meter_full g.bottom p.bottom) (meter_full g.height p.lo)))))

theorem support (p : 0 < g.signal (b.chart.air k y) (sand v k.tier x) (b.chart.height k x y d)) :
    b.Zone k g.outside x y d := by
  rw [signal,lt_max_iff,or_iff_right (lt_irrefl _),lt_min_iff,lt_min_iff,lt_min_iff] at p
  obtain ⟨u,v⟩ := AtLeast.min_iff.mp (meter_support g.top p.2.1)
  exact ⟨height_iff.mp u,v,meter_support g.bottom p.2.2.1,meter_support g.height p.2.2.2⟩

end Gate

/-! ### Markings -/

variable [Scanner] [Jump]

abbrev Seat := Year.Cell × Bool

variable (b : v.Bank) {k : Row} {i : Seat} {x y z : K}

/-- Capped offset from a wing's displayed teeth. -/
def cap (k : Row) (i : Seat) (y : K) :=
  min 4 |(b.ribbon i.1 i.2).offset (v.pattern k) i.2 y| * v.len k

def stamp (g : Gate) (k : Row) (i : Seat) (p : K × K) :=
  g.signal (b.chart.air k p.2) (sand v k.tier p.1)
    (b.chart.height k p.1 p.2 (b.cap k i p.2))

def marker (g : Gate) (i : Seat) :=
  see v.ann (b.stamp g (row i.1) i)

include b

theorem cap_close (h : |b.cap k i y| ≤ 2*v.len k) :
    ∃ z, b.Show i z ∧ |b.cap k i y| = |y-z| := by
  let o := (b.ribbon i.1 i.2).offset (v.pattern k) i.2 y
  have d : min 4 |o| ≤ 2 :=
    le_of_mul_le_mul_right ((le_abs_self _).trans h) (v.len_pos k)
  have e := (min_le_iff.mp d).resolve_left (by norm_num)
  obtain ⟨z,s,f⟩ := Ribbon.posted (e.trans_lt (by norm_num))
  refine ⟨_,s,?_⟩
  change o = (y-z)/v.len k at f
  unfold cap
  rw [min_eq_right (e.trans (by norm_num))]
  kshore (units := [v.len_pos k]) [f]

variable (h : v.Has k i)
include h

theorem ribbon_ok : (b.ribbon i.1 i.2).Good (v.pattern k) :=
  ((b.grid k).display (b.present_has h)).ribbon h

theorem cap_eq (s : b.Show i z) (d : |y-z| ≤ 2*v.len k) :
    |b.cap k i y| = |y-z| := by
  rw [cap,(b.ribbon_ok h).offset_eq (b.fresh.valid k) s
    (show _ ≤ 10*v.len k by kshore [d])]
  change |min 4 |(y-z)/v.len k| * _| = _
  rw [min_eq_right (by kshore (units := [v.len_pos k]) [d])]
  kshore (units := [v.len_pos k])

theorem stamp_lifts (g) : Lifts (b.stamp g k i) := by
  have c : Lifts (b.cap k i) :=
    .mul ((b.ribbon_ok h).lifts (b.fresh.valid k) _ (f:=fun x => min 4 |x|)
      (.min (.const _) (.abs .id)) (fun _ e =>
        (min_eq_left (le_trans (by norm_num) e)).trans (min_eq_left (by norm_num)).symm))
      (.const _)
  have x : Lifts (Prod.fst : K × K → K) := .fst .id
  have y : Lifts (Prod.snd : K × K → K) := .snd .id
  apply g.lifts
  · unfold Chart.air
    split
    · split
      · exact .const _
      · simp only [div_eq_mul_inv]
        exact .mul (.const _) (.mul (.sub (.const _) (b.posts.lifts.comp y (mapsTo_univ ..))) (.const _))
    · exact .const _
  · simp only [sand,div_eq_mul_inv]
    split
    · exact .add (.mul (.const _) (x.mul (.const _))) (.const _)
    · exact .sub (.mul (.const _) (x.mul (.const _))) (.const _)
  · have u : Lifts b.chart.κ :=
      .max (.const _) (.min (.const _) (Locate.bend_ok b.fresh.regular).rate.lifts)
    simp only [height,div_eq_mul_inv]
    exact .add (.max (.const _) (x.mul (.const _))) (.mul (u.comp y (mapsTo_univ ..))
      (((c.comp y (mapsTo_univ ..)).mul (.const _)).pow _))

theorem seam_stamp (g) : Seam v.ann (b.stamp g k i) := by
  intro x y t u
  have e : b.cap k i (y + v.ann.a*t) = b.cap k i y :=
    congrArg (fun x => min 4 |x| * v.len k) ((b.ribbon_ok h).offset_turn (b.fresh.valid k) y u)
  dsimp only [stamp]
  rw [e,(b.turn _ u).air,(b.turn _ u).height]

variable {g : Gate} {X : Vec K}

theorem toric (g) : Crest.ToricMark (b.marker g i) := by
  rw [marker,h.2]
  have dc := b.seam_stamp h g
  have f := b.fresh.regular
  refine ⟨dc.lifts f (short_high (off:=0) f ?_) (b.stamp_lifts h g),
    dc.time f,dc.rot f,fun _ => g.range ..⟩
  intro x y e
  exact b.scope (g.support (lt_of_le_of_ne (g.range ..).1 (Ne.symm e))).size

theorem read_stamp (s : Sight v.ann X y) :
    b.marker g i X = b.stamp g k i (v.ann.level X,y) := by
  rw [marker,h.2]
  exact (b.seam_stamp h g).eval b.fresh.regular s

/-- A positive marker always gives a bay at the common angle
(the `az` sighting). -/
theorem bay_of_marker (u : 0 < b.marker g i X) :
    Sight v.ann X (az v.ann X) ∧
      ∃ z, b.Bay k i g.outside (v.ann.level X) (az v.ann X) z := by
  rw [marker,h.2] at u
  have p := g.support u
  obtain ⟨z,s,e⟩ := b.cap_close p.angle
  exact ⟨sight_high b.fresh.regular (b.scope p.size),z,p.congr_gap e,h,s⟩

omit h

variable {b}

theorem Bay.one (p : b.Bay k i g.inside (v.ann.level X) y z) (s : Sight v.ann X y) :
    b.marker g i X = 1 := by
  rw [b.read_stamp p.has s]
  exact g.full (p.toZone.congr_gap (b.cap_eq p.has p.shows p.toZone.angle).symm)

theorem Bay.surround (p : b.Bay k i g.inside (v.ann.level X) y z) (s : Sight v.ann X y) :
    ∀ X' ∈ disc (width v) X, b.marker g i X' = 1 := by
  intro X' e
  obtain ⟨_,f,q⟩ := p.move s e
  exact q.one f

/-! ### Two gates: badge and apron -/

omit b

structure Levels where
  lo : ℝ
  hi : ℝ
  pos : 0 < lo
  lt : lo < hi
  bound : hi ≤ 10

namespace Levels

variable (l : Levels)

def mid := (l.lo+l.hi)/2

theorem scale :
    l.lo ∈ Icc (-10) 10 ∧ l.mid ∈ Icc (-10) 10 ∧ l.hi ∈ Icc (-10) 10 := by
  unfold mid
  simp only [mem_Icc]
  constructor
  · constructor <;> linarith only [l.pos,l.lt,l.bound]
  · constructor <;> constructor <;> linarith only [l.pos,l.lt,l.bound]

def badge : Gate where
  outside := ⟨l.mid,0.2,0.08,l.scale.2.1,by norm_num,by norm_num⟩
  inside := ⟨l.hi,1,0.1,l.scale.2.2,by norm_num,by norm_num⟩
  top := by dsimp only [mid]; linarith only [l.lt]
  bottom := by dsimp; norm_num
  height := by dsimp; norm_num

def apron : Gate where
  outside := ⟨l.lo,-2,2e-6,l.scale.1,le_rfl,le_rfl⟩
  inside := ⟨l.mid,0,5e-6,l.scale.2.1,by norm_num,by norm_num⟩
  top := by dsimp only [mid]; linarith only [l.lt]
  bottom := by dsimp; norm_num
  height := by dsimp; norm_num

end Levels

include b

theorem Bay.overlap {l : Levels} (p : b.Bay k i l.badge.outside x y z) :
    b.Bay k i l.apron.inside x y z :=
  ⟨⟨p.roof,p.air,p.bottom.weaken (by norm_num [Levels.apron,Levels.badge]),
     p.lo.weaken (by norm_num [Levels.apron,Levels.badge])⟩,p.has,p.shows⟩

variable (b)
include h

theorem sealed_bays (l : Levels) :
    Crest.Seal (width v) v.sound k.tier l.lo (v.Eligible false i.1 i.2)
      (b.marker l.badge i) (b.marker l.apron i) where
  toric_badge := b.toric h _
  toric_apron := b.toric h _
  on u := by
    obtain ⟨s,_,p⟩ := b.bay_of_marker h u
    exact p.overlap.surround s
  through e u := by
    obtain ⟨s,_,p⟩ := b.bay_of_marker h u
    exact p.through s l.pos e

end Vintage.Bank

end

/-!
## Ferries to waste

On the overlap between positive badges carve a path back to waste.
Work with bays for each of the two wings. Move at constant speed
in pocket coordinates to a common low depth; we can afford also a
slight angular shift to stay off the tooth centers at these low depths
(thereby not losing the lower launch-height bound). This even
works with two teeth to avoid. When mixing scales (the two tier
zero rows), use the shorter length; as far as the longer one is
concerned, height is then fixed up to infinitesimals.

This completes the overlap geometry in ADS dann for ordinary short
chords.
-/

open ZoomCalc

-- Common parameters within this implementation of Scallops.

set_option linter.unusedSectionVars false

open T.Glide DSL Set Signals Scallop Viewfinder

variable [Request] [Design] [Forecast] [Widget] [Zoom]
  [Locate] [ArcTheory]
  {v : Vintage}

namespace Vintage.Bank

variable [Scanner] [Jump] {b : v.Bank} {k k' : Row} {i i' : Seat} {l : Levels} {j : ℤ}
  {x y z z' d t : K}

/-! ### Routing in one scale -/

def descend (v : Vintage) (j : ℤ) (x t : K) := x+t*(quay v j-x)

private theorem kick (k : Row) (y z z' : K) :
    ∃ d, |d| ≤ 0.012*v.len k ∧
      0.005*v.len k ≤ |y+d-z| ∧ 0.005*v.len k ≤ |y+d-z'| := by
  by_contra h
  have u (d) (a : |d| ≤ 0.012*v.len k) :
      |y+d-z| < 0.005*v.len k ∨ |y+d-z'| < 0.005*v.len k :=
    or_iff_not_imp_left.mpr fun g => lt_of_not_ge fun e => h ⟨d,a,le_of_not_gt g,e⟩
  have p := v.len_pos k
  kshore [p,u 0 (by kshore [p]),
    u (0.012*v.len k) (by kshore [p]),
    u (-0.012*v.len k) (by kshore [p])]

namespace Bay

variable (p : b.Bay k i l.badge.outside x y z)
include p

theorem above : quay v k.tier ≤ x := by
  rw [← sand_strict (j:=k.tier) (v:=v) |>.le_iff_le,sand_quay]
  kshore [show AtLeast (sand v k.tier x) 0.2 from p.bottom]

variable (ht : t ∈ Icc 0 1)
include ht

theorem route : descend v k.tier x t ∈ Icc (quay v k.tier) x := by
  unfold descend
  kshore [p.above * ht]

theorem sand_route :
    AtLeast (sand v k.tier (descend v k.tier x t)) l.apron.inside.bottom :=
  AtLeast.of_le ((show K.real l.apron.inside.bottom = 0 from map_zero K.real).le.trans
    (sand_quay.symm.trans_le (sand_strict.monotone (p.route ht).1)))

theorem size_route : |descend v k.tier x t| ≤ 2*v.span k := by
  kshore [p.route ht,p.toZone.limit,b.quay_size k]

/-- Low depth: straight down. -/
theorem direct (low : x ≤ 0.05*v.span k) :
    b.Bay k i l.apron.inside (descend v k.tier x t) y z := by
  have a := p.route ht
  refine ⟨⟨Lap.trans (.of_le ?_) p.roof,p.air,p.sand_route ht,?_⟩,p.has,p.shows⟩
  · rw [height,height]
    exact add_le_add (max_le_max le_rfl
      (div_le_div_of_nonneg_right a.2 (v.span_pos k).le)) le_rfl
  · change AtLeast _ 5e-6
    have u : AtLeast (b.chart.height k x y (y-z)) 0.08 := p.lo
    have e : max (-0.25) (x/v.span k) ≤ 0.05 :=
      max_le (by norm_num) ((div_le_iff₀ (v.span_pos k)).mpr low)
    rw [height] at u ⊢
    kshore (units := [v.span_pos k])
      [u,e,a,b.quay_size k,le_max_right (-0.25) (descend v k.tier x t/v.span k)]

variable (hd : |d| ≤ 0.012*v.len k)
include hd

omit p in
theorem pace : |t*d| ≤ t*(0.012*v.len k) ∧ |t*d| ≤ 0.012*v.len k := by
  rw [abs_mul,abs_of_nonneg ht.1]
  kshore [ht.1*hd,ht.2* v.len_pos k]

omit p in
theorem drift (y : K) : |y+t*d-y| ≤ 100*v.len k := by kshore [pace ht hd]

/-- Rise of the dent: parabolic finite difference on the scale,
plus harmless drift of the coefficient. -/
theorem rise :
    Lap 1 (b.delta k (y+t*d) (y+t*d-z)) (b.delta k y (y-z) + 0.03*t) := by
  have s := pace ht hd
  have a := p.toZone.angle
  have e : |y+t*d-z| ≤ 2.1*v.len k := by kshore [s,a]
  apply Lap.trans (b.delta_fall (drift ht hd y) Lap.rfl (by kshore [e]))
  have g : (y+t*d-z)+(y-z) ∈ Icc (-4.1*v.len k) (4.1*v.len k) := by kshore [e,a]
  -- product with the displacement: use t factor here
  have f : ((y+t*d-z)/v.len k)^2 - ((y-z)/v.len k)^2 ≤ 0.0492*t := by
    have u : ((y+t*d-z)+(y-z))*d ≤ 0.0492*(v.len k)^2 := by
      kshore [g * abs_le.mp hd]
    kshore (units := [v.len_pos k]) [ht.1*u]
  unfold delta
  kshore [ht.1,ht.1*(b.κ_range y).2,f*b.κ_pos y]

variable (deep : 0.05*v.span k ≤ x)
include deep

theorem kick_roof :
    Lap 1 (b.chart.height k (descend v k.tier x t) (y+t*d) (y+t*d-z))
      (limit l.mid) := by
  have a := b.quay_size k
  have lo : -0.25 ≤ descend v k.tier x t / v.span k := by
    kshore (units := [v.span_pos k]) [a,p.route ht]
  apply Lap.trans _ p.roof
  change Lap 1 (max _ (_ / v.span k) + b.delta k (y+t*d) _) (max _ (_ / v.span k) + b.delta k y _)
  rw [max_eq_right lo,descend]
  kshore (units := [v.span_pos k])
    [p.rise ht hd, ht.1*deep,ht.1*(abs_le.mp a).2,ht,le_max_right (-0.25) (x/v.span k)]

theorem kick_low (e : 0.005*v.len k ≤ |y+d-z|) :
    6e-6 ≤ b.chart.height k (descend v k.tier x t) (y+t*d) (y+t*d-z) := by
  have a := b.quay_size k
  rcases le_total t 0.99 with r|r
  · refine le_trans ?_ (b.depth_le ..)
    have s : 0 ≤ 1-t := sub_nonneg.mpr ht.2
    unfold descend
    kshore (units := [v.span_pos k]) [s*deep,ht.1*(abs_le.mp a).1,r]
  · have s : |d-t*d| ≤ 0.001*v.len k := by
      have g : 1-t ∈ Icc 0 0.01 := by kshore [r,ht.2]
      rw [← one_sub_mul, abs_mul,abs_of_nonneg g.1]
      kshore [g.1*hd,g.2*v.len_pos k,v.len_pos k]
    have u : 0.004*v.len k ≤ |y+t*d-z| := by kshore [s,e]
    have f : 16e-6 ≤ ((y+t*d-z)/v.len k)^2 := by
      rw [div_pow,← sq_abs (y+t*d-z)]
      kshore (units := [v.len_pos k]) [u*abs_nonneg (y+t*d-z),u]
    rw [height]
    kshore (units := [v.span_pos k])
      [a,p.route ht,f*b.κ_pos (y+t*d),b.κ_range (y+t*d),
        le_max_right (-0.25) (descend v k.tier x t/v.span k)]

theorem kicked (e : 0.005*v.len k ≤ |y+d-z|) :
    b.Bay k i l.apron.inside (descend v k.tier x t) (y+t*d) z :=
  ⟨⟨p.kick_roof ht hd deep,p.air.trans (b.air_motion (drift ht hd y)).le,
     p.sand_route ht,show AtLeast _ 5e-6 by kshore [p.kick_low ht hd deep e]⟩,
    p.has,p.shows⟩

end Bay

/-! ### Coordination of two routes -/

include b in
private theorem fee_gap (h : Before k k') (e : k.tier = k'.tier) :
    k'.fee v.slip < k.fee v.slip := by
  cases k <;> cases k' <;> norm_num [Row.tier] at e
  all_goals norm_num [Before,Row.rung] at h
  rw [Row.fee,Row.fee,v.slip.prices_a]
  linarith only [b.fresh.seq.delta_lt_x,v.slip.pos]

/-- The second route, when mixing scales: even the larger
height stays fixed up to infinitesimals. -/
private theorem mixed (h : Before k k') (e : k.tier = k'.tier)
    (p : b.Bay k i l.badge.outside x y z)
    (p' : b.Bay k' i' l.badge.outside x y z')
    (hd : |d| ≤ 0.012*v.len k)
    (ht : t ∈ Icc 0 1) :
    b.Bay k' i' l.apron.inside (descend v k.tier x t) (y+t*d) z' := by
  have f := fee_gap (b:=b) h e
  have dy : LapEq (v.len k') y (y+t*d) :=
    .of_high ((allowance (v.slip.ℓ_price k).price
      (show |y-(y+t*d)| ≤ 10000*v.len k by kshore [Bay.pace ht hd])).high f)
      (v.slip.ℓ_price k').low
  have dx : LapEq (v.span k') (descend v k.tier x t) x :=
    .of_high ((allowance (v.slip.diam_price k).price
      (show |descend v k.tier x t-x| ≤ 10000*v.span k by
        kshore [p.size_route ht,p.toZone.limit])).high (by linarith only [f]))
      (v.slip.diam_price k').low
  exact ⟨p'.overlap.toZone.shift (by rw [e]; exact p'.sand_route ht)
    dx dy (by kshore [dy]),p'.has,p'.shows⟩

private theorem route_sorted (h : k = k' ∨ Before k k') (e : k.tier = k'.tier)
    (p : b.Bay k i l.badge.outside x y z)
    (p' : b.Bay k' i' l.badge.outside x y z') :
    ∃ d, |d| ≤ v.len .high ∧ ∀ t ∈ Icc (0:K) 1,
      b.Bay k i l.apron.inside (descend v k.tier x t) (y+t*d) z ∧
      b.Bay k' i' l.apron.inside (descend v k.tier x t) (y+t*d) z' := by
  rcases le_total x (0.05*v.span k) with g|g
  · refine ⟨0,by kshore [v.len_pos .high],fun t ht => ⟨by
      rw [mul_zero,add_zero]; exact p.direct ht g,?_⟩⟩
    rcases h with rfl|h
    · rw [mul_zero,add_zero]
      exact p'.direct ht g
    · exact mixed h e p p' (by kshore [v.len_pos k]) ht
  · obtain ⟨d,hd,f,f'⟩ := kick (v:=v) k y z z'
    refine ⟨d,by kshore [hd,b.lengths k],fun t ht => ⟨p.kicked ht hd g f,?_⟩⟩
    rcases h with rfl|h
    · exact p'.kicked ht hd g f'
    · exact mixed h e p p' hd ht

theorem Bay.route_pair (p : b.Bay k i l.badge.outside x y z)
    (p' : b.Bay k' i' l.badge.outside x y z') (e : k.tier = k'.tier) :
    ∃ d, |d| ≤ v.len .high ∧ ∀ t ∈ Icc (0:K) 1,
      b.Bay k i l.apron.inside (descend v k.tier x t) (y+t*d) z ∧
      b.Bay k' i' l.apron.inside (descend v k.tier x t) (y+t*d) z' := by
  rcases or_assoc.symm.mp (row_order k k') with h|h
  · exact route_sorted h e p p'
  · obtain ⟨d,hd,f⟩ := route_sorted (.inr h) e.symm p' p
    rw [e]; exact ⟨d,hd,fun t ht => (f t ht).symm⟩

/-! ### Cartesian path and speed -/

variable [TransferTheory] [FilterTheory] (b) {X : Vec K}

abbrev fee (v : Vintage) := v.slip.dialPrices.W/3
abbrev tollRate (v : Vintage) := v.slip.dialPrices.W/2-v.slip.annulusFee

include b

private theorem line {q r : Vec K}
    (s : disc v.slip.annulusFee q ⊆ v.ann.band)
    (p : Price (tollRate v) r) :
    MapsTo (fun t => q+t • r) (Icc (0:K) 1) v.ann.band ∧
      Crest.Slow (fee v) (fun t => v.ann.chart (q+t • r))
        (fun t => difZ v.ann.chart (q+t • r) r) := by
  have u : fee v ≤ tollRate v - v.slip.annulusFee := by
    unfold fee tollRate; linarith only [b.ann_small,v.slip.annulusFee_pos]
  have m : MapsTo (fun t => q+t • r) (Icc (0:K) 1) (disc v.slip.annulusFee q) := by
    intro t ht
    apply mem_disc.mpr
    rw [add_sub_cancel_left]
    apply ((Price.one.of_le ht.1 ht.2).smul p).high
    unfold fee at u
    linarith only [u,b.fresh.seq.W_pos]
  have g := b.fresh.regular.chart_reg
  have aq := s mem_disc_self
  have lifts : LiftsOn (fun t => q+t • r) (Icc (0:K) 1) :=
    .add (.const q) (.smul .id (.const r))
  have into := m.mono_right s
  refine ⟨into,g.lifts.comp lifts into,?_,?_,fun t ht =>
    (g.price_difZ (into ht) p).mono u⟩
  · have d := (g.lifts.mono s).difZ_local (r:=v.slip.annulusFee) (fun _ h =>
      ⟨disc_subset h,g.hol _ (s h)⟩)
    have j := d.comp (lifts.pair (.const r)) (fun _ h => ⟨m h,trivial⟩)
    exact j
  · intro t h
    have j : HasDifZ (fun t : K => q+t • r) t 1 r := by
      simpa using (HasDifZ.const q (x:=t) (v:=1)).add (.smul .id (.const r))
    exact j.comp ((g.hol q aq).at_disc (m h))

private theorem wide_line {q}
    (band : q ∈ v.ann.band)
    (w : |v.ann.level (v.ann.chart q)| ≤ 2*v.span .high) :
    disc v.slip.annulusFee q ⊆ v.ann.band := by
  intro q' d
  have h := safe_high b.fresh.regular (b.scope w)
  rw [Safe,b.fresh.regular.pitch_chart band] at h
  have f : LapEq v.ann.wide (q' 2) (q 2) :=
    .of_high (((mem_disc.mp d).apply 2).mono v.slip.annulusFee_pos.le)
      (Cove.pos_low b.fresh.regular.wide)
  change |q' 2-v.ann.p₀| < v.ann.wide
  kshore (units := [b.fresh.regular.wide.pos]) [h,f]

private theorem ticket (k : Row) (hx : |x| ≤ 2*v.span .high) (hd : |d| ≤ v.len .high) :
    Price (tollRate v) (![0,0,(quay v k.tier-x)/v.ann.a,d/v.ann.a] : Vec K) := by
  have p := allowance v.slip.H_price.price
    (show |quay v k.tier-x| ≤ 10000*v.span .high by kshore [hx,b.quay_size k,b.spans k])
  have g := allowance (v.slip.ℓ_price .high).price
    (show |d| ≤ 10000*v.len .high by kshore [hd])
  have f := Cove.pos_low b.fresh.regular.a
  intro i; fin_cases i
  · exact Price.zero
  · exact Price.zero
  · exact (p.div f).mono (by unfold tollRate; linarith only [b.fresh.seq.W_pos])
  · exact g.div f

theorem path (s : Sight v.ann X y) (hx : |v.ann.level X| ≤ 2*v.span .high)
    (hd : |d| ≤ v.len .high) (k : Row) :
    ∃ γ γ', Crest.Slow (fee v) γ γ' ∧ γ 0 = X ∧
      ∀ t ∈ Icc (0:K) 1, v.ann.level (γ t) = descend v k.tier (v.ann.level X) t ∧
        Sight v.ann (γ t) (y+t*d) := by
  obtain ⟨q,g,rfl,rfl⟩ := s
  obtain ⟨m,h⟩ := b.line (b.wide_line g hx) (b.ticket k hx hd)
  refine ⟨_,_,h,by rw [zero_smul,add_zero],fun t ht => ⟨?_,_,m ht,rfl,?_⟩⟩
  · rw [Ann.level,b.fresh.regular.pitch_chart (m ht),Ann.x]
    change _ * (q 2 + t*((quay v _ - v.ann.level _)/v.ann.a) - _) = _
    rw [Ann.level,b.fresh.regular.pitch_chart g,Ann.x,descend]
    kshore (units := [b.fresh.regular.a.pos])
  · change _ * (q 3 + t*(d/v.ann.a)) = _
    kshore (units := [b.fresh.regular.a.pos])

/-! ### Overlap transit and the geometry theorems -/

theorem transit (h : v.Has k i) (h' : v.Has k' i') (e : k.tier = k'.tier)
    (g : 0 < b.marker l.badge i X) (g' : 0 < b.marker l.badge i' X) :
    Crest.Transit (width v) (fee v) (Crest.Past v.ann v.sound k.tier)
      (b.marker l.apron i) (b.marker l.apron i') X := by
  obtain ⟨s,z,p⟩ := b.bay_of_marker h g
  obtain ⟨_,z',p'⟩ := b.bay_of_marker h' g'
  obtain ⟨_,d,r⟩ := p.route_pair p' e
  obtain ⟨γ,u,a,c,m⟩ := b.path s p.toZone.size d k
  refine ⟨γ,u,a,c,?_,?_⟩
  · intro t ht Y d
    have q := r t ht
    obtain ⟨depth,s⟩ := m t ht
    rw [← depth] at q
    exact ⟨q.1.surround s Y d,q.2.surround s Y d⟩
  · have ht : (1:K) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
    have q := (r 1 ht).1
    obtain ⟨depth,s⟩ := m 1 ht
    rw [←depth] at q
    exact fun _ => q.past s (by rw [depth,descend]; ring)

omit b in
private theorem seat_tier {lane} {a} (h : a ∈ Geo.cells lane) :
    (row a).tier = a.rank.val :=
  tier_row a (Nat.lt_succ_iff.mp (cells_rank h))

theorem seals (l : Levels) :
    Crest.Seals v.ann v.sound j l.lo l.hi
      (fun i : Seat => i.1 ∈ v.cells ∧ i.1.rank.val = j)
      (fun i => v.Eligible false i.1 i.2)
      (width v) (fee v)
      (b.marker l.badge) (b.marker l.apron) where
  each i h := by
    rw [← h.2,← seat_tier h.1]
    exact b.sealed_bays ⟨h.1,rfl⟩ l
  cover g x n := by
    obtain ⟨_,e,i,_,_,s,p⟩ := b.cover (m:=l.badge.inside) g x n le_rfl le_rfl
    refine ⟨i,⟨p.has.1,?_⟩,p.surround s⟩
    rw [← seat_tier p.has.1,p.has.2,e]
  transit h h' g g' := by
    rw [← h.2,← seat_tier h.1]
    refine b.transit ⟨h.1,rfl⟩ ⟨h'.1,rfl⟩ ?_ g g'
    rw [seat_tier h.1,seat_tier h'.1,h.2,h'.2]

theorem swash : v.Swash where
  renders := b.flags_renders
  foam := b.foam
  rich := b.rich
  blur := b.blur
  tide {_ a e _} h := b.tide (i:=(a,e)) ⟨h,rfl⟩ _
  strong {_ a e _ _ _} h := b.strong (i:=(a,e)) ⟨h,rfl⟩ _
  crest := ⟨fun _ _ p q r => ⟨_,_,b.seals ⟨_,_,p,q,r⟩⟩⟩

end Vintage.Bank

omit [Request] [Design] [Forecast] [Widget] [Zoom] in
public theorem makeScallops [Jump] [Scanner] [TransferTheory] [FilterTheory] :
    Scallops where
  swash b := b.swash

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.Geo.makeScallops

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo
