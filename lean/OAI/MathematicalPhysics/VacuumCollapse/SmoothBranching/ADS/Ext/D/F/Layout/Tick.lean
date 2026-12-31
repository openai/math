module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Layout.Bill
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DPrice

/-!
# The fan clock

We transport D waves backwards to the top. One issue is
holomorphy with the required radial width. In the fast-changing
part of the fan (at and below meeting depth), this width can be
tiny in comparison with the natural width of geometry. Instead of
estimating a ray-trace map whose error may swamp this width, we
equip each ray with a clock making the radial component of that
map *exact*, whenever the destination is in that part.

Near the top, angle is a good clock; below, we want square root
of depth drop to be the clock. We'll interpolate between, in this
file showing intrinsic clock estimates in coordinates (E,v) of
nominal depth discrepancy and angle relative to the top. The scale s
is the price of the angle, capped at d-width; y-width will be lo−s.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Layout

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped DPrice

open ZoomCalc Set Pencil RoadRates

variable [Zoom] [Request] [Design] [Forecast] {c : Chance}

local notation "δ" => c.dSlope

namespace Tick

structure Scale (c : Chance) (s : ℝ) (v : K) : Prop where
  le : s ≤ c.dWidth
  price : Price s v
  low : s < c.dWidth → Low s v

theorem scale_exists (c : Chance) (v) : ∃ s, Scale c s v := by
  by_cases e : v = 0
  · subst v
    exact ⟨_, le_rfl,Price.zero,fun h => (lt_irrefl _ h).elim⟩
  obtain ⟨p,h⟩ := exists_exact e
  rcases le_total p c.dWidth with a|a
  · exact ⟨p,a,h.price,fun _ => h.low⟩
  · exact ⟨_,le_rfl,h.price.mono a,fun g => (lt_irrefl _ g).elim⟩

variable {s : ℝ} {v : K}

theorem Scale.move (h : Scale c s v) {v'} (e : Price c.dWidth (v'-v)) : Scale c s v' :=
  ⟨h.le, by zprice [h.price,h.le,e],fun p => by zprice [e,h.low p,p]⟩

/-- Positive regularizer for v². -/
def gate (c : Chance) (v : K) :=
  K.smoothTransition (2 + 4*v*c.dSlope⁻¹) *
  K.smoothTransition (2 - 4*v*c.dSlope⁻¹)

def den (c : Chance) (v : K) := v^2 + c.dSlope^2 * gate c v

theorem den_ge : v^2 ≤ den c v :=
  le_add_of_nonneg_right (mul_nonneg (sq_nonneg _)
    (mul_nonneg (K.smoothTransition.nonneg _) (K.smoothTransition.nonneg _)))

theorem gate_price : Price 0 (gate c v) :=
  ((Price.smoothTransition _).mul (Price.smoothTransition _)).mono (by simp)

theorem den_far (p : δ/2 ≤ |v|) : den c v = v^2 := by
  have : gate c v = 0 := by
    unfold gate
    rcases le_abs.mp p with a|a
    · rw [K.smoothTransition.zero_of_nonpos
        (show 2-4*v*δ⁻¹ ≤ 0 by
          rw [← div_eq_mul_inv,sub_nonpos, le_div_iff₀ (mon_pos _)]
          linarith only [a]),mul_zero]
    · rw [K.smoothTransition.zero_of_nonpos
        (show 2+4*v*δ⁻¹ ≤ 0 by
          rw [← div_eq_mul_inv, ← le_neg_add_iff_add_le,
            div_le_iff₀ (mon_pos _)]
          linarith only [a]),zero_mul]
  simp [den,this]

theorem den_lower : (δ/4)^2 ≤ den c v := by
  have d : 0 < δ := mon_pos _
  rcases le_total (δ/4) |v| with a | a
  · exact (sq_le_sq.mpr (by rwa [abs_of_pos (by positivity)])).trans den_ge
  · have b : gate c v = 1 := by
      have t := abs_le.mp a
      unfold gate
      rw [K.smoothTransition.one_of_one_le, K.smoothTransition.one_of_one_le, one_mul]
      all_goals field_simp; linarith only [t]
    rw [den,b,mul_one]
    nlinarith only [sq_nonneg δ,sq_nonneg v]

theorem den_pos : 0 < den c v := by
  have : 0 < δ := mon_pos _
  exact lt_of_lt_of_le (by positivity) den_lower

theorem Scale.den (h : Scale c s v) : ExactPrice (2*s) (den c v) := by
  constructor
  · unfold Tick.den; zprice [h.price,h.le,gate_price (c := c) (v := v)]
  · rcases h.le.lt_or_eq with p|p
    · refine Low.of_abs_le (show Low (2*s) (v^2) by zprice [h.low p]) ?_
      rw [abs_of_nonneg (sq_nonneg _), abs_of_pos den_pos]
      exact den_ge
    · subst s
      refine Low.of_abs_le (show Low _ ((δ/4)^2) by zprice []) ?_
      rw [abs_of_nonneg (sq_nonneg _), abs_of_pos den_pos]
      exact den_lower

theorem gate_hol [ElemTheory] : Hol (gate c) (disc c.dWidth v) := by
  let f (v : K) := 4*v*δ⁻¹
  have hf : Hol f (disc c.dWidth v) :=
    ((Hol.const _).mul Hol.id).mul (.const _)
  have g {v'} (e : v' ∈ disc c.dWidth v) : High 0 (f v'-f v) := by
    unfold f; rw [← sub_mul, ← mul_sub]
    zprice [mem_disc.mp e]
  refine ((hol_smoothTransition (2+f v)).comp
    ((Hol.const 2).add hf) ?_).mul
    ((hol_smoothTransition (2-f v)).comp ((Hol.const 2).sub hf) ?_)
  · intro v' e
    rw [mem_disc,add_sub_add_left_eq_sub]
    exact g e
  · intro v' e
    rw [mem_disc,sub_sub_sub_cancel_left]
    exact (g e).sub_symm

theorem den_hol [ElemTheory] : Hol (den c) (disc c.dWidth v) :=
  (Hol.id.pow 2).add ((Hol.const _).mul gate_hol)

/-- Work panel at slope v. First coordinate will have depth meaning
(discrepancy, or intercept), second is the slope. -/
abbrev panel (c : Chance) (v : K) : Set Plane :=
  pool c.threshold ×ˢ disc c.dWidth v

def base (c : Chance) (k : K) (z : Plane) :=
  1 - (2*k⁻¹) * z.1 / den c z.2

/-- Turning clock at discrepancy E and slope v. -/
def W (c : Chance) (k : K) (z : Plane) :=
  z.2 * K.sqrt (base c k z)

theorem W_zero (c : Chance) (k E) : W c k (E,0) = 0 := zero_mul _

namespace Scale

variable (h : Scale c s v) {k : K} (hk : ExactPrice 0 k)
include h hk

theorem base_cost {E} (e : High c.threshold E) :
    Price (c.threshold-2*s) (base c k (E,v) - 1) := by
  rw [base,sub_sub_cancel_left]
  dsimp only
  zprice [hk,e,h.den]

theorem near_one {E} (e : High c.threshold E) :
    High 0 (base c k (E,v)-1) :=
  (h.base_cost hk e).high (by linarith only [c.slope_threshold,h.le])

theorem pos {E} (e : High c.threshold E) :
    0 < base c k (E,v) := by
  have d := (h.near_one hk e).abs_lt ExactPrice.one.low
  rw [abs_one,abs_lt] at d
  linarith only [d]

theorem err {E} (e : High c.threshold E) :
    Price (c.threshold-s) (W c k (E,v) - v) := by
  let b := base c k (E,v)
  have a : Low 0 (b.sqrt+1) :=
    ExactPrice.one.low.of_abs_le (by
      rw [abs_one]
      exact (le_add_of_nonneg_left (K.sqrt_nonneg _)).trans (le_abs_self _))
  have r : Price (c.threshold-2*s) ((b.sqrt-1)*(b.sqrt+1)) := by
    rw [show (b.sqrt-1)*(b.sqrt+1) = b.sqrt^2-1^2 from by ring,
      K.sq_sqrt (show 0 ≤ b from (h.pos hk e).le), one_pow]
    exact h.base_cost hk e
  change Price _ (v * b.sqrt - v)
  rw [show v*b.sqrt-v = v*(b.sqrt-1) from by ring]
  zprice [r,a,h.price]

theorem hol [ArcTheory] [ElemTheory] : Hol (W c k) (panel c v) := by
  have d : Hol (fun z => Tick.den c z.2) (panel c v) :=
    den_hol.comp Hol.id.snd (fun _ hz => hz.2)
  have b : Hol (base c k) (panel c v) :=
    (Hol.const 1).sub (((Hol.const _).mul Hol.id.fst).div d
      (fun _ hz => (h.move (mem_disc.mp hz.2).price).den))
  exact Hol.id.snd.mul ((hol_sqrt ExactPrice.one.low).comp b
    (fun _ hz => (h.move (mem_disc.mp hz.2).price).near_one hk hz.1))

end Scale

theorem W_far {k E : K} (hk : ExactPrice 0 k)
    (e : High c.threshold E) (p : δ/2 ≤ |v|) :
    k * W c k (E,v)^2/2 = k * v^2/2 - E := by
  obtain ⟨s,h⟩ := scale_exists c v
  rw [W,mul_pow,K.sq_sqrt (h.pos hk e).le,base,den_far p]
  have nv : v^2 ≠ 0 := by rw [← den_far p]; exact den_pos.ne'
  dsimp only
  field_simp [hk.low.ne_zero]
  rw [mul_sub,mul_div_cancel₀ _ nv,mul_comm]

theorem lifts_W {I T : Type} [Reps I T] {S : Set I} {k z} (hk : LiftsOn k S)
    (p : ∀ i ∈ S, k i ≠ 0) (lz : LiftsOn z S) :
    LiftsOn (fun i => W c (k i) (z i)) S := by
  have b := ((LiftsOn.const 4).mul lz.snd).mul (.const δ⁻¹)
  have d : LiftsOn (fun i => den c (z i).2) S :=
    (lz.snd.pow 2).add ((LiftsOn.const _).mul
      ((((LiftsOn.const 2).add b).smoothTransition).mul
        (((LiftsOn.const 2).sub b).smoothTransition)))
  have r : LiftsOn (fun i => base c (k i) (z i)) S :=
    (LiftsOn.const 1).sub ((((LiftsOn.const 2).mul (hk.inv p)).mul lz.fst).div d
      (fun _ _ => den_pos.ne'))
  exact lz.snd.mul r.sqrt

/-! ## Clock inversions -/

def repay (f : Plane → K) (z : Plane) (u : K) :=
  z.2 - (f (z.1,u) - u)

def undo (c : Chance) (f : Plane → K) (z : Plane) :=
  fixedZ (repay f z) (disc c.dWidth z.2)

structure Dial (c : Chance) (s : ℝ) (v : K) (f : Plane → K) : Prop extends Scale c s v where
  hol : Hol f (panel c v)
  err {z} : z ∈ panel c v → Price (c.threshold-s) (f z - z.2)

theorem Scale.dial [ArcTheory] [ElemTheory] (h : Scale c s v)
    {k} (hk : ExactPrice 0 k) :
    Dial c s v (W c k) :=
  ⟨h,h.hol hk,fun m => (h.move (mem_disc.mp m.2).price).err hk m.1⟩

theorem Scale.lab {z} (h : Scale c s v) (m : z ∈ panel c v) : Scale c s z.2 :=
  h.move (mem_disc.mp m.2).price

theorem Scale.gap (h : Scale c s v) : c.dWidth < c.threshold-s := by
  linarith only [h.le,c.slope_threshold]

theorem wide : WideZ (panel c v) := by
  rw [panel,pool_eq]
  exact .prod (.disc ..) (.disc ..)

theorem also {z} (m : z ∈ panel c v) {u} (hu : u ∈ disc c.dWidth z.2) :
    (z.1,u) ∈ panel c v :=
  ⟨m.1,disc_subset m.2 hu⟩

namespace Dial

variable {f : Plane → K} (h : Dial c s v f)
include h

variable {z} (m : z ∈ panel c v)
include m

theorem mem : f z ∈ disc c.dWidth z.2 := (h.err m).high h.gap

theorem maps : (z.1,f z) ∈ panel c v := also m (h.mem m)

theorem scale : Scale c s (f z) := h.lab (h.maps m)

variable [ArcTheory]

theorem basin : BasinZ (repay f z) (disc c.dWidth z.2) :=
  .of_hol ((Hol.const _).sub
      ((h.hol.comp ((Hol.const _).pair Hol.id) (fun _ => also m)).sub Hol.id))
    (fun u hu => by
      rw [repay,sub_right_comm,sub_self,zero_sub]
      exact (h.err (also m hu)).neg) h.gap

theorem pays : f (z.1, undo c f z) = z.2 := by
  have e := (h.basin m).fixed
  change z.2 - (f (z.1, undo c f z) - undo c f z) = undo c f z at e
  rw [sub_sub_eq_add_sub, add_sub_right_comm] at e
  exact (sub_eq_zero.mp (right_eq_add.mp e.symm)).symm

theorem recover : undo c f (z.1, f z) = z.2 := by
  refine (h.basin (h.maps m)).eq ?_ ?_
  · exact (mem_disc.mp (h.mem m)).sub_symm
  · simp [repay]

omit m

theorem inverse : Dial c s v (undo c f) where
  toScale := h.toScale
  hol := hol_fixedZ (fun _ m => h.basin m)
    ⟨_,Hol.id.snd,fun _ _ => mem_disc_self⟩
    (Hol.id.fst.snd.sub ((h.hol.comp (Hol.id.fst.fst.pair Hol.id.snd)
      (fun _ hz => also hz.1 hz.2)).sub Hol.id.snd))
  err {z} m := by
    have e := h.err (also m (show undo c f z ∈ _ from (h.basin m).mem))
    rw [h.pays m] at e
    exact e.sub_symm

omit [ArcTheory] in
theorem slice {r} (hr : High c.threshold r) :
    Hol (fun u => f (r,u)) (disc c.dWidth v) :=
  h.hol.comp ((Hol.const r).pair Hol.id) (fun _ hu => ⟨hr,hu⟩)

theorem stable {w} (m : z ∈ panel c v) (n : w ∈ panel c v)
    {p} (hr : High p (z.1-w.1)) (hv : High (p-s) (z.2-w.2)) :
    High (p-s) (f z - f w) := by
  have r : High (p-s) (f z - f (w.1,z.2)) := by
    obtain ⟨q,g,e⟩ := hr
    have k := pool_gap
      ((h.hol.comp (Hol.id.pair (.const z.2)) (fun _ hz => ⟨hz,m.2⟩)).sub (.const z.2))
      (fun _ hz => h.err ⟨hz,m.2⟩) m.1 n.1 e
    rw [sub_sub_sub_cancel_right] at k
    exact k.high (by linarith only [g])
  refine r.sub_trans ?_
  have a := ((h.slice n.1).sub Hol.id).price_sub_disc
    (fun _ hu => h.err ⟨n.1,hu⟩) m.2 n.2 hv.price
  rw [sub_sub_sub_comm] at a
  simpa only [sub_add_cancel] using (a.high (show p-s < _ by linarith only [h.gap])).add hv

end Dial

def speed (f : Plane → K) (z : Plane) :=
  difZ (fun u => f (z.1,u)) z.2 1

namespace Dial
variable [ArcTheory] {f : Plane → K} (h : Dial c s v f)
include h

theorem speed_dif {z} (m : z ∈ panel c v) :
    HasDifZ (fun u => f (z.1,u)) z.2 1 (speed f z) :=
  ((h.slice m.1).at_disc m.2).hasDifZ _

theorem speed_exact {z} (m : z ∈ panel c v) :
    ExactPrice 0 (speed f z) := by
  have a := ((h.slice m.1).sub Hol.id).price_difZ_disc
    (fun _ hu => h.err ⟨m.1,hu⟩) m.2 Price.one
  rw [((h.speed_dif m).sub HasDifZ.id).difZ] at a
  zprice [a,h.gap]

theorem speed_hol : Hol (speed f) (panel c v) := by
  refine (h.hol.hol_difZ_const wide (0,1)).congr (fun z m => ?_)
  obtain ⟨_,r⟩ := wide (c := c) (v := v)
  have a : HolAt f z := ⟨_,h.hol.mono (r z m)⟩
  have k : HasDifZ (fun u => f (z.1,u)) z.2 1 (difZ f z (0,1)) :=
    ((HasDifZ.const z.1).pair HasDifZ.id).comp a
  exact k.uniq (h.speed_dif m)

end Dial

/-- Full range of the panel coordinates during short travel.
Used both with (E,v) and (r,w). -/
def range (c : Chance) : Set Plane :=
  pool c.threshold ×ˢ {v | Price (travel c) v}

theorem in_panel {z} (m : z ∈ range c) : z ∈ panel c z.2 :=
  ⟨m.1,mem_disc_self⟩

theorem panel_travel (hv : Price (travel c) v) : panel c v ⊆ range c := by
  intro z m
  refine ⟨m.1,?_⟩
  have e := mem_disc.mp m.2
  change Price _ z.2
  dprice c.y.pos [hv,e]

end Tick

open Tick
open Geo (MeridianTheory Short)

/-! ## Using clocks

We use the following coordinate systems:
* (x,y) depth, angle (relative to seat). Event in the strip.
* (E,v): discrepancy from parabolic depth, angle from top. `slot`.
* (r,v): launch depth label (at y=0), angle from top.
* (r,w): launch depth label, turning clock. `ticket`.

Transitions are holomorphic panel-by-panel.
-/

namespace Load

variable (l : Load c)

def slot (z : Plane) := (l.E z, l.turn z.2)
def strip := l.slot ⁻¹' Tick.range c
def patch (v) := l.slot ⁻¹' panel c v

def ticket (z : Plane) := (l.R (l.job z), W c l.d.k (l.slot z))

def angle (v : K) := v - δ*l.u

def shoot (z : Plane) :=
  (l.X (l.job (z.1,l.angle z.2)), l.angle z.2)

def tick (z) := W c l.d.k (l.slot (l.shoot z))
def read := undo c l.tick

def fly (z : Plane) := l.shoot (z.1,l.read z)

def velocity (z : Plane) := l.d.n (l.aim (l.job z))

def rate (z) := speed l.read (l.ticket z) / l.velocity z 3

theorem angle_slot (z) : l.angle (l.slot z).2 = z.2 := by
  simp [angle,slot,Launch.turn]

theorem turn_angle (v) : l.turn (l.angle v) = v := by
  simp [Launch.turn,angle]

theorem shoot_slot (z) : (l.slot (l.shoot z)).2 = z.2 := l.turn_angle _

theorem job_hol : Hol l.job l.strip := (Hol.const _).pair Hol.id

theorem slot_hol {S} : Hol l.slot S :=
  l.toLaunch.E_hol.pair ((Hol.const _).add Hol.id.snd)

local macro "fee" : tactic => `(tactic| eprice [c.y.pos])

namespace Good
variable {l} (h : l.Good)
include h

theorem angle_cost {v} (hv : Price (travel c) v) : Price (travel c) (l.angle v) := by
  unfold angle; dprice c.y.pos [hv,h.price_u]

theorem job {z} (m : z ∈ l.strip) : l.job z ∈ l.jobs count :=
  ⟨h.small,by rw [← l.angle_slot]; exact h.angle_cost m.2,(High.price m.1).mono (by fee)⟩

theorem shot {z} (m : z ∈ Tick.range c) :
    l.job (z.1,l.angle z.2) ∈ Launch.shots c count :=
  ⟨h.small,(High.price m.1).mono (by fee),h.angle_cost m.2⟩

variable [MeridianTheory] [ArcTheory] [Short]

theorem shoot_hol : Hol l.shoot (Tick.range c) :=
  (h.hol_X.comp ((Hol.const _).pair (Hol.id.fst.pair (Hol.id.snd.sub (.const _))))
    (fun _ => h.shot)).pair (Hol.id.snd.sub (.const _))

theorem phase_hol : Hol l.phase l.strip :=
  ((Hol.const _).mul (h.hol_G.comp l.job_hol (fun _ => h.job))).add (.const _)

theorem velocity_hol : Hol l.velocity l.strip :=
  h.n_hol.comp (h.hol_aim.comp l.job_hol (fun _ => h.job))
    (fun _ m => h.firing (h.job m))

theorem velocity_exact {z} (m : z ∈ l.strip) :
    ExactPrice 0 (l.velocity z 3) :=
  ⟨h.n_price (h.firing (h.job m)) 3,h.fast (h.firing (h.job m))⟩

theorem ticket_drift {z} (m : z ∈ l.strip) :
    Price (drift c) ((l.ticket z).1 - l.E z) :=
  h.discrepancy (h.job m)

theorem ticket_depth {z} (m : z ∈ l.strip) :
    High c.threshold (l.ticket z).1 := by
  rw [← sub_add_cancel (l.ticket z).1 (l.E z)]
  exact ((h.ticket_drift m).high (by fee)).add m.1

theorem ticket_shoot {z} (m : z ∈ Tick.range c) :
    l.ticket (l.shoot z) = (z.1,l.tick z) :=
  Prod.ext (h.R_X (h.shot m)) rfl

theorem shoot_ticket {z} (m : z ∈ l.strip) :
    l.shoot ((l.ticket z).1,(l.slot z).2) = z := by
  rw [shoot]; dsimp only; rw [l.angle_slot]
  exact Prod.ext (h.X_R (h.job m)) rfl

theorem shoot_range : MapsTo l.shoot (Tick.range c) l.strip := by
  intro z m
  change l.slot (l.shoot z) ∈ Tick.range c
  have d : Price (drift c) ((l.slot (l.shoot z)).1 - z.1) := h.shot_err (h.shot m)
  refine ⟨?_,by rw [l.shoot_slot]; exact m.2⟩
  rw [← sub_add_cancel (l.slot (l.shoot z)).1 z.1]
  exact (d.high (by fee)).add m.1

variable {v : K} (hv : Price (travel c) v)
include hv

theorem shoot_patch : MapsTo l.shoot (panel c v) (l.patch v) :=
  fun _ m => ⟨(h.shoot_range (panel_travel hv m)).1, by rw [l.shoot_slot]; exact m.2⟩

variable [ElemTheory]

theorem ticket_hol : Hol l.ticket (l.patch v) := by
  obtain ⟨s,g⟩ := scale_exists c v
  have r := h.hol_R.comp l.job_hol (fun _ => h.job)
  exact (r.mono (fun _ m => panel_travel hv m)).pair
    ((g.hol h.k).comp l.slot_hol (fun _ m => m))

theorem ticket_patch : MapsTo l.ticket (l.patch v) (panel c v) := by
  obtain ⟨s,g⟩ := scale_exists c v
  exact fun _ m => ⟨h.ticket_depth (panel_travel hv m),((g.dial h.k).maps m).2⟩

theorem dial {s} (g : Scale c s v) : Tick.Dial c s v l.tick where
  toScale := g
  hol := (g.hol h.k).comp
    (l.slot_hol.comp (h.shoot_hol.mono (panel_travel hv)) (fun _ m => h.shoot_patch hv m))
    (fun _ m => h.shoot_patch hv m)
  err {z} m := by
    have e := (g.dial h.k).err (h.shoot_patch hv m)
    rwa [l.shoot_slot] at e

theorem reading {s} (g : Scale c s v) : Tick.Dial c s v l.read :=
  (h.dial hv g).inverse

theorem fly_hol : Hol l.fly (panel c v) := by
  obtain ⟨s,g⟩ := scale_exists c v
  exact h.shoot_hol.comp (Hol.id.fst.pair (h.reading hv g).hol)
    (fun _ m => panel_travel hv ((h.reading hv g).maps m))

theorem fly_patch : MapsTo l.fly (panel c v) (l.patch v) := by
  obtain ⟨s,g⟩ := scale_exists c v
  exact fun _ m => h.shoot_patch hv ((h.reading hv g).maps m)

theorem rate_hol : Hol l.rate (l.patch v) := by
  obtain ⟨s,g⟩ := scale_exists c v
  exact ((h.reading hv g).speed_hol.comp (h.ticket_hol hv) (h.ticket_patch hv)).div
    ((h.velocity_hol.apply 3).mono (fun _ m => panel_travel hv m))
    (fun _ m => h.velocity_exact (panel_travel hv m))

omit hv

theorem ticket : MapsTo l.ticket l.strip (Tick.range c) :=
  fun _ m => panel_travel m.2 (h.ticket_patch m.2 (in_panel m))

theorem fly : MapsTo l.fly (Tick.range c) l.strip :=
  fun _ m => panel_travel m.2 (h.fly_patch m.2 (in_panel m))

theorem ticket_fly {z} (m : z ∈ Tick.range c) : l.ticket (l.fly z) = z := by
  obtain ⟨s,g⟩ := scale_exists c z.2
  rw [Load.fly,h.ticket_shoot (panel_travel m.2 ((h.reading m.2 g).maps (in_panel m)))]
  exact Prod.ext rfl ((h.dial m.2 g).pays (in_panel m))

variable {z} (m : z ∈ l.strip)
include m

theorem rate_exact : ExactPrice 0 (l.rate z) := by
  obtain ⟨s,g⟩ := scale_exists c (l.slot z).2
  simpa only [rate, sub_zero] using
    ((h.reading m.2 g).speed_exact (h.ticket_patch m.2 (in_panel m))).div (h.velocity_exact m)

theorem read_ticket : l.read (l.ticket z) = (l.slot z).2 := by
  obtain ⟨s,g⟩ := scale_exists c (l.slot z).2
  have e := (h.dial m.2 g).recover
    (z := ((l.ticket z).1,(l.slot z).2)) ⟨h.ticket_depth m,mem_disc_self⟩
  rw [tick,h.shoot_ticket m] at e
  exact e

theorem fly_ticket : l.fly (l.ticket z) = z := by
  rw [Load.fly,h.read_ticket m,h.shoot_ticket m]

/-- Clockwise motion is along the null characteristic. -/
theorem fly_dif :
    HasDifZ (fun w => l.fly ((l.ticket z).1,w)) (l.ticket z).2 1
      (l.rate z • tailXY (l.velocity z)) := by
  let X (y : K) := l.X (l.job ((l.ticket z).1,y))
  let Y (w : K) := l.angle (l.read ((l.ticket z).1,w))
  let a := speed l.read (l.ticket z)
  obtain ⟨s,g⟩ := scale_exists c (l.slot z).2
  have dY : HasDifZ Y (l.ticket z).2 1 a :=
    (((h.reading m.2 g).speed_dif (h.ticket_patch m.2 (in_panel m))).sub
      (.const _)).congr_value (sub_zero _)
  have e : Y (l.ticket z).2 = z.2 := by
    change l.angle (l.read (l.ticket z)) = _
    rw [h.read_ticket m,l.angle_slot]
  have k : HolAt X z.2 := by
    refine ⟨travel c,h.hol_X.comp
      ((Hol.const _).pair ((Hol.const _).pair Hol.id))
      (fun y p => ⟨h.small,h.intercept (h.job m),?_⟩)⟩
    change Price _ y
    rw [← sub_add_cancel y z.2]
    exact (mem_disc.mp p).price.add (h.job m).2.1
  have dx : HasDifZ X z.2 1 (l.velocity z 2 / l.velocity z 3) :=
    h.X_vel (h.job m)
  have t : HolAt X (Y (l.ticket z).2) := e.symm ▸ k
  have d := (dY.comp t).pair dY
  rw [e] at d
  have b := k.difZ_dir_smul a 1
  rw [dx.difZ,smul_eq_mul,mul_one,smul_eq_mul] at b
  rw [b] at d
  have target :
      (a * (l.velocity z 2 / l.velocity z 3), a) =
        (a / l.velocity z 3) • tailXY (l.velocity z) :=
    Prod.ext (by simp [tailXY]; ring)
      (div_mul_cancel₀ _ (h.velocity_exact m).low.ne_zero).symm
  rw [target] at d
  exact d

end Good

namespace Family
variable {I T J V : Type} [Reps I T] [Reps J V]
    {S : Set I} {L : I → Load c} (F : Family S L)
include F

open ZoomCalc.LiftsOn renaming id → lid

theorem reindex {S' : Set J} {j} (e : LiftsOn j S') (m : MapsTo j S' S) :
    Family S' (L ∘ j) :=
  ⟨F.launch.reindex e m,fun _ h => F.good _ (m h),F.knob.comp e m,F.tone.comp e m,
    F.offset.comp e m⟩

theorem job {z} (e : LiftsOn z S) :
    LiftsOn (fun i => (L i).job (z i)) S :=
  F.knob.pair e

theorem angle {v} (e : LiftsOn v S) :
    LiftsOn (fun i => (L i).angle (v i)) S :=
  e.sub ((LiftsOn.const _).mul F.launch.u)

variable [MeridianTheory] [ArcTheory] [Short] [GenericTheory] [TransferTheory] [FilterTheory]

theorem slot {z} (e : LiftsOn z S) :
    LiftsOn (fun i => (L i).slot (z i)) S :=
  (F.launch.E e).pair (F.launch.turn e.snd)

theorem clock {z} (e : LiftsOn z S) :
    LiftsOn (fun i => W c (L i).d.k ((L i).slot (z i))) S :=
  lifts_W F.launch.frame.k (fun i h => (F.good i h).k.low.ne_zero) (F.slot e)

section
variable {z} (e : LiftsOn z S) (m : ∀ i ∈ S, z i ∈ (L i).strip)
include e m

theorem phase : LiftsOn (fun i => (L i).phase (z i)) S :=
  ((F.tone.mul (.const _)).mul
    (F.launch.G (F.job e) (fun i h => (F.good i h).job (m i h)))).add F.offset

theorem velocity : LiftsOn (fun i => (L i).velocity (z i)) S :=
  F.launch.frame.n (F.launch.aim (F.job e) (fun i h => (F.good i h).job (m i h)))
    (fun i h => (F.good i h).firing ((F.good i h).job (m i h)))

theorem ticket : LiftsOn (fun i => (L i).ticket (z i)) S :=
  (F.launch.R (F.job e) (fun i h => (F.good i h).job (m i h))).pair (F.clock e)
end

section
variable {z} (e : LiftsOn z S) (m : MapsTo z S (Tick.range c))
include e m

theorem shoot : LiftsOn (fun i => (L i).shoot (z i)) S :=
  (F.launch.X (F.job (e.fst.pair (F.angle e.snd)))
    (fun i h => (F.good i h).shot (m h))).pair (F.angle e.snd)

theorem tick : LiftsOn (fun i => (L i).tick (z i)) S :=
  F.clock (F.shoot e m)

variable [ElemTheory]

theorem read : LiftsOn (fun i => (L i).read (z i)) S := by
  unfold Load.read undo
  refine BasinZ.lifts_fixedZ (fun i h => ?_) e.snd ?_
  · obtain ⟨s,g⟩ := scale_exists c (z i).2
    exact ((F.good i h).dial (m h).2 g).basin (in_panel (m h))
  · exact ((e.comp lid.fst (fun _ h => h.1)).snd).sub
      (((F.reindex lid.fst (fun _ h => h.1)).tick
        ((e.comp lid.fst (fun _ h => h.1)).fst.pair lid.snd)
        (fun _ h => panel_travel (m h.1).2 (also (in_panel (m h.1)) h.2))).sub lid.snd)

theorem fly : LiftsOn (fun i => (L i).fly (z i)) S := by
  refine F.shoot (e.fst.pair (F.read e m)) (fun i h => ?_)
  obtain ⟨s,g⟩ := scale_exists c (z i).2
  exact panel_travel (m h).2 (((F.good i h).reading (m h).2 g).maps (in_panel (m h)))

theorem speed : LiftsOn (fun i => speed (L i).read (z i)) S := by
  refine LiftsOn.difZ_family (r := c.dWidth) (f := fun i u => (L i).read ((z i).1,u))
    ?_ ?_ e.snd (.const _)
  · exact (F.reindex lid.fst (fun _ h => h.1)).read
      ((e.comp lid.fst (fun _ h => h.1)).fst.pair lid.snd)
      (fun _ h => panel_travel (m h.1).2 (also (in_panel (m h.1)) h.2))
  · intro i h
    obtain ⟨s,g⟩ := scale_exists c (z i).2
    exact ((F.good i h).reading (m h).2 g).slice (m h).1
end

theorem rate [ElemTheory] {z} (e : LiftsOn z S) (m : ∀ i ∈ S, z i ∈ (L i).strip) :
    LiftsOn (fun i => (L i).rate (z i)) S :=
  (F.speed (F.ticket e m) (fun i h => (F.good i h).ticket (m i h))).div
    ((F.velocity e m).apply 3)
    (fun i h => ((F.good i h).velocity_exact (m i h)).low.ne_zero)

end Family
end Load

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Layout
