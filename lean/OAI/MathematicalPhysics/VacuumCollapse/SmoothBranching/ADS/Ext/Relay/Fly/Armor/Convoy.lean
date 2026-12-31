module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Armor.Berth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorRSiloWardenLowTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Armor.Light
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Lining
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastWardrobeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastCash
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Passage
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# The transport plan

See ADS breact, rgeo. We plan incidence repair on the glider arcs
and verify the consequent angular criteria.

* First we make the plan assuming we can read the gliding travel
  time and nominal momentum from observation site. This includes
  flight, permit, and the angle geometry.
* Next we verify the readout: as renderable fields, we recover the
  view (after resetting longitude) and can navigate the arc.
* Finally we verify the velocity approximations for the angle
  checks, using geometric estimates on the glider pencils;
  and assemble clearance in actual relay conditions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Armor

set_option autoImplicit false

@[expose] public section
open scoped ZoomCalc.Fast.Table ZoomCalc.Fast
noncomputable section

section
open scoped ZoomCalc.KGrow KArith

open ZoomCalc Set DSL Geod Silo T.Glide
open ZoomCalc.Cart (size)

section
variable [Request] [Design] [Forecast] [Block]
variable [Zoom]
variable [T.Ridge] [Loop] [Cap] [FlightTheory] [Cinema]
variable [Desk] [Calendar] [RoundTheory]

variable {y : Brochure}
local notation "H" => y.hall
local notation "B" => y.hall.ann
local notation "W" => y.slip.dial
local notation "δ" => room y
local notation "ω" => width y

open Silo.Incidence

structure Scope where
  trip : Site → K
  pulse : Site → K4

variable (y)

/-- Aperture for exempting angles: proportional to depth. -/
def radius (z : Site) := floorX y z * (W).Δ ^ 2

structure Works (s : Scope) : Prop where
  trip : LiftsOn s.trip (berthZone y)
  pulse : LiftsOn s.pulse (berthZone y)
  read {u m e} : Porch y u → u.leg = m.leg e → ∀ v,
    let z := (v, see y v u)
    s.trip z = clock (path y v m e u) (reach y u.leg 102) - clock (path y v m e u) (start y u) ∧
    s.pulse z = future (Wing.sign e) (pose y v m e u)
  period {vs t} : Round y.slip.time.inherited y.slip.time.slow vs t → ∀ z ∈ berthZone y,
    let z' := advance vs t z
    mark y z' = mark y z ∧ s.trip z' = s.trip z ∧
      s.pulse z' = s.pulse z ∧ floorX y z' = floorX y z

/-- Region traveled: observation moored and direction in aperture. -/
def route : Radar.Region :=
  fun v => {z | (H).Cone ((H).coneWidth y.slip.X 0.03) z.1 z.2 ∧
    ∃ u, Moor H W u ∧ see y v u = z.1}

def waste : Radar.Region :=
  fun v => {z | ∃ u, Pay H W u ∧ see y v u = z.1}

def radar (s : Scope) : Radar :=
  ⟨mark y, s.trip, fun z => yaw (ksp (s.pulse z)), radius y⟩

def plan (s : Scope) : Plan :=
  (radar y s).plan ω (route y) (waste y)

variable {y}

namespace Berth

variable (g : Berth y)
include g

theorem radius_eq {u} (hu : Porch y u) (v) :
    radius y (v, see y v u) = u.x * (W).Δ ^ 2 := by
  rw [radius, g.floor_see (g.good hu.canopy)]

theorem radius_exact {u} (hu : Porch y u) {p : ℝ} (h : ExactPrice p u.x) (v) :
    ExactPrice (p + 2 * δ) (radius y (v, see y v u)) := by
  rw [g.radius_eq hu]
  apply h.mul
  exact_mod_cast y.slip.dial_Δ.pow 2

omit g in
/-- Prices of the normalized future momenta on year scales. -/
structure Beam (v : K) (x q : K4) : Prop where
  null : quadForm (y.nom v x) q = 0
  sign : q 0 < 0
  price : Price 0 q
  low : Low (1e-20 * δ) (q 0)
  ray : Low (1e-20 * δ) (ksp q)

theorem beam_of_aligned [GenericTheory] {e v z vec}
    (a : Aligned H e (y.nom v) z vec) :
    Beam (y := y) v z.1 (future (Wing.sign e) z) := by
  have low := g.low ((show (H).d ^ s 650 ≤ (H).d ^ s 604 by kgrow [g.d_pos, g.small]))
  have pos := (pow_pos g.d_pos (s 604)).le
  refine ⟨a.null_smul _, ?_, ?_, ?_, ?_⟩
  · change -Wing.sign e * z.2 0 < 0
    karith [a.energy_pos]
  · apply Cart.price_size.mp
    rw [future, Cart.size_smul, abs_neg, abs_sign, one_mul]
    have v0 : Price 0 |vec 0| := by
      refine Price.of_le ?_ (abs_nonneg _) ((le_of_eq a.abs_time).trans a.hi)
      have c : Price 0 Cap.limit := .real _
      simpa using ((Price.ofNat 2).mul c).mul g.stride_price
    exact price_small v0 (Cart.size_nonneg _) (by karith [a.size_mom_hi, abs_nonneg (vec 0)])
  · change Low _ (-Wing.sign e * z.2 0)
    rw [neg_mul]
    exact (low_big low pos (by karith [a.energy_lo, a.time, a.abs_time, pos])).neg
  · apply low_krad_iff.mp
    rw [future, neg_smul]
    change Low _ (krad (-vector e z.2))
    rw [krad_neg]
    exact low_big low pos (by karith [a.vector_lo, pos])

variable [GenericTheory] [IntegrationTheory] [ShootAPI] [ArcTheory]
variable {s : Scope} (r : Works y s)
include r

theorem pulse {v x} (hz : (v, x) ∈ berthZone y) : Beam (y := y) v x (s.pulse (v, x)) := by
  obtain ⟨u, hu, rfl⟩ := g.locate hz
  rw [(r.read hu u.leg.runs.symm v).2]
  rw [← g.pose_see (g.good hu.canopy) u.leg.runs.symm]
  exact g.beam_of_aligned (g.aligned (g.good hu.canopy) u.leg.runs.symm v)

theorem trip {v x} (hz : (v, x) ∈ berthZone y) :
    s.trip (v, x) ∈ Icc 0 (mon (-ω)) := by
  obtain ⟨u, hu, rfl⟩ := g.locate hz
  have h := g.run hu u.leg.runs.symm v
  have k := g.endpoint_ok hu
  rw [(r.read hu u.leg.runs.symm v).1]
  refine ⟨sub_nonneg.mpr (h.tempo.strictMono.monotoneOn ⟨le_rfl, h.ordered⟩ k k.1),
    (h.elapsed k).trans (small_le (p := 0+0+0) ?_ (ExactPrice.mon _).low (mon_pos _).le ?_)⟩
  · exact ((Price.ofNat 20).mul (Price.real _)).mul g.stride_price
  · karith [handles y]

theorem stable {v v' x x'} (m : 0 ≤ mark y (v, x)) (d : Price ω ((v', x') - (v, x))) :
    |mark y (v', x') - mark y (v, x)| ≤ 1 ∧
      Price (ω/2) (s.trip (v', x') - s.trip (v, x)) ∧
      Price (ω/2) (yaw (ksp (s.pulse (v', x'))) - yaw (ksp (s.pulse (v, x)))) ∧
      Price (ω/2) (radius y (v', x') - radius y (v, x)) := by
  have hz : (v, x) ∈ berthZone y := le_trans (by karith) m
  have low := (g.pulse r hz).ray
  obtain ⟨u, hu, rfl⟩ := g.locate hz
  obtain ⟨md, w, hw, same, near, rfl⟩ := g.partner hu m d
  have leg := u.leg.runs.symm
  obtain ⟨st, ed⟩ := g.compare (v := v) (v' := v') hu hw same leg near d.fst
  have ru := r.read hu leg v
  have rw' := r.read hw (same.trans leg) v'
  refine ⟨md, ?_, ?_, ?_⟩
  · rw [ru.1, rw'.1, sub_sub_sub_comm]
    unfold clock
    rw [path_start leg, path_start (same.trans leg)]
    exact ((ed.fst.apply 0).sub (st.fst.apply 0)).mono (by karith [handles y])
  · refine (yaw_lip low (p := 0.9 * ω) ?_).mono (by karith [handles y])
    rw [ru.2, rw'.2]
    have sg : Price 0 (-Wing.sign u.leg.bit : K) :=
      Price.one.of_abs_le (by rw [abs_neg, abs_sign, abs_one])
    have p := sg.smul st.snd
    rw [zero_add, Prod.snd_sub, smul_sub] at p
    exact p.ksp
  · rw [g.radius_eq hu, g.radius_eq hw, ← sub_mul]
    exact ((near.apply 2).mul (y.slip.dial_Δ.price.pow 2)).mono
      (by rw [Nat.cast_ofNat]; karith [handles y])

theorem sound : Radar.Sound ω (radar y s) := by
  refine ⟨by karith [handles y], g.mark_lifts, r.trip,
    lifts_yaw (.pi fun i => r.pulse.apply i.succ) (fun _ hz => (g.pulse r hz).ray.ne_zero),
    ((g.floor_lifts.mono (subset_univ _)).mul (.const _)), fun hz => g.trip r hz,
    ?_, ?_, fun m d => g.stable r m d⟩
  · rintro ⟨v, x⟩ hz
    obtain ⟨u, hu, rfl⟩ := g.locate hz
    change 0 < radius ..
    rw [g.radius_eq hu]
    exact mul_pos (g.deep (g.moor hu.canopy).depth).pos (pow_pos y.slip.dial_Δ_pos 2)
  · rintro ⟨v, x⟩ hz
    obtain ⟨u, hu, rfl⟩ := g.locate hz
    obtain ⟨p, h, -, l⟩ := g.exact (g.moor hu.canopy).depth
    exact (g.radius_exact hu h v).low.mono (by karith [l, handles y])

theorem holds {vs t} (h : Round y.slip.time.inherited y.slip.time.slow vs t) :
    Plate.Holds (plan y s).haze vs t ∧ Plate.Holds (plan y s).τ vs t := by
  apply (g.sound r).period
  intro z hz
  have hz0 : z ∈ berthZone y := by
    rcases hz with a|a
    · exact a
    · have k := (r.period h.neg _ a).1
      have d : advance (-vs) (-t) (advance vs t z) = z := by simp [advance, Pi.single_neg]
      rw [d] at k
      exact k.ge.trans' a
  obtain ⟨l, p, q, f⟩ := r.period h z hz0
  exact ⟨l, p, congrArg (fun z => yaw (ksp z)) q, congrArg (· * _) f⟩

/-! ## Tube checks -/

omit r

theorem tube {v : K} {u m e} (hu : Canopy y u) (leg : u.leg = m.leg e)
    {p : ℝ} (lo : Low p u.x)
    {z} (hz : z ∈ Plate.band)
    (hx : Price (p + 1.5 * δ) (z.1 - (pose y v m e u).1))
    (hd : Price (p + 1.5 * δ) (yaw z.2 - facing (Wing.sign e) (pose y v m e u))) :
    Smooth (y.nom v) (stride H) (K.real (Cap.C+1)) z.1 ∧ z ∈ route y v ∧
      (u.margin B ≤ gap H - 100 * (W).Δ → z ∈ waste y v) := by
  have p0 := (g.deep (g.moor hu).depth).price.le lo
  have a := g.aligned (g.good hu) leg v
  obtain ⟨w, -, seen, -, moor, pay⟩ := g.nearby (v := v) (v' := v) (x := z.1) hu lo le_rfl
    (by simp) (by rw [← g.pose_see (g.good hu) leg]; exact hx)
  refine ⟨seen ▸ g.smooth moor v, ⟨?_, w, moor, seen⟩, fun h => ⟨w, pay h, seen⟩⟩
  have tiny {x : K} (h : Price (p + 1.5 * δ) x) : x ≤ (H).d ^ s 610 :=
    small_le h (g.low (by kgrow [g.d_pos, g.small])) (pow_nonneg g.d_pos.le _)
      (by karith [handles y, p0])
  refine Sight.cone (a.sight ?_ ?_) g.cone (Plate.ne_zero_of_mem_band hz)
  · exact tiny (Cart.price_size.mpr hx)
  · rw [yaw_neg, ← neg_neg (yaw (vector _ _)), ← neg_sub', Cart.size_neg, ← yaw_neg]
    rw [facing, future, neg_smul] at hd
    exact tiny (Cart.price_size.mpr hd)

include r

theorem permit [ElemTheory] [Bridle] :
    Permit ω (fun v => energy (y.nom v)) (plan y s) := by
  apply (g.sound r).permit
  rintro v ⟨x, ξ⟩ hz hc t ht hr
  have h : (v, x) ∈ berthZone y := by
    obtain ⟨τ, -, hl⟩ := hr
    exact le_trans (by karith) (hc τ hl).marked
  obtain ⟨u, hu, rfl⟩ := g.locate h
  have leg := u.leg.runs.symm
  obtain ⟨p, px, p0, p1⟩ := g.exact (g.moor hu.canopy).depth
  refine (g.run hu leg v).radar hz hc rfl (c := 0.01*δ) (d := p + 1.5*δ)
    (by karith [handles y]) (by karith [handles y, p0]) (by karith [handles y, p1])
    (g.stride_price.mono (by karith [handles y])) (g.stride_low.mono (by karith [handles y]))
    (g.ready_reach hu) (g.reach_mono _ (by karith)) (g.endpoint_ok hu).2
    (g.reach_low _ (by karith)) (g.reach_low _ (by karith)) ?_ ?_
    (g.radius_exact hu px v) (by karith [handles y]) (r.read hu leg v).1 (Cap.C+1) ?_ ht hr
  · rw [path_start leg, g.pose_see (g.good hu.canopy) leg]
  · rw [path_start leg]
    exact congrArg (fun q => yaw (ksp q)) (r.read hu leg v).2
  intro t ht z hz
  have b := g.canopy_along hu ht
  rw [g.along_path (g.good hu.canopy) leg (g.good b)]
  intro x d
  obtain ⟨a, c, e⟩ := g.tube b leg px.low hz x d
  exact ⟨a, c, fun l => e (g.mouth l)⟩

end Berth

/-! ## Clearance -/

open scoped Matrix

variable (y)

/-- The angular check, paying for exemption as needed. -/
def Clears (s : Scope) (v : K) (x : K4) (b : K) (u : K4) : Prop :=
  ∀ ξ : KV 3, ξ ⬝ᵥ ξ = 1 → (plan y s).haze v (x, ξ) ≤ 0.99 →
    let q := ktx (-OpticK.root (y.nom v x) ξ) ξ
    100 * b^2 * (q ⬝ᵥ q) ≤ (q ⬝ᵥ u)^2

def lead (s : Scope) (v : K) (x : K4) :=
  (y.nom v x)⁻¹ *ᵥ s.pulse (v, x)

def bezel (x : K4) := ((H).level x * (W).Δ ^ 3)^2

structure Lit (s : Scope) (v : K) (x : K4) (b : K) (u grad : K4) : Prop where
  hard : Clears y s v x b u
  tile : Clears y s v x b ((y.nom v x)⁻¹ *ᵥ grad)
  tangent : ∃ γ : K, γ ≠ 0 ∧ u = γ • lead y s v x
  time : 10^100 * b ≤ |u 0|

variable {y}

namespace Berth

variable (g : Berth y)
include g

variable {s : Scope} {v : K}

theorem bezel_price {u} (hu : Porch y u) {p} (hp : Price p u.x) (v) :
    Price (2 * (p + 3 * δ)) (bezel y (see y v u)) := by
  have m := g.moor hu.canopy
  have l := abs_le.mp (g.level_seen m v)
  have x := (g.deep m.depth).pos
  have k := price_small hp (show 0 ≤ (H).level (see y v u) by karith [l, x]) (by karith [l, x])
  simpa only [Nat.cast_ofNat, bezel] using (k.mul (y.slip.dial_Δ.price.pow 3)).pow 2

variable [Warden.LowTheory]

private theorem speed {x : K4} {b : K} {p : ℝ} (hb : Price (2*p) b)
    {u : K4} {ξ : KV 3} (hξ : ξ ⬝ᵥ ξ = 1) :
    let q := ktx (-OpticK.root (y.nom v x) ξ) ξ
    ¬ 100 * b^2 * (q ⬝ᵥ q) ≤ (q ⬝ᵥ u)^2 →
      Price (2*p) (q ⬝ᵥ u) := by
  have e : ExactPrice 0 ξ := by
    apply exactPrice_krad_iff.mp
    rw [krad_def, hξ, K.sqrt_one]
    exact .one
  have w := (g.wholesome v x).healthy (by karith)
    (low_big ExactPrice.one.low zero_le_one (by karith))
  intro q h
  have hq : Price 0 q := (w.root_exact e).price.neg.ktx e.price
  rw [← krad_sq, not_le] at h
  have t := (((Price.ofNat 100).mul (hb.pow 2)).mul (hq.krad.pow 2)).of_le (sq_nonneg _) h.le
  have t := t.sqrt
  rw [K.sqrt_sq_eq_abs, Nat.cast_ofNat] at t
  exact (t.mono (by karith)).of_abs_le (by rw [abs_abs])

variable [GenericTheory] [IntegrationTheory] [ShootAPI] [ArcTheory] [Bridle]
variable (r : Works y s)
include r

private theorem clears {u crop} (e : Viewer.Envelope H W crop u)
    {p : ℝ} (px : ExactPrice p u.x)
    {γ : K} (hy : Low 0 γ)
    {d : K4} (hd : Price (p + 3 * δ) d)
    (perp : s.pulse (v, see y v u) ⬝ᵥ d = 0) :
    Clears y s v (see y v u) (bezel y (see y v u)) (γ • lead y s v (see y v u) + d) := by
  intro ξ hξ hazy q
  by_contra k
  have hu := envelope_porch (y := y) e
  have b := g.pulse r (g.berthZone_see hu v)
  have gap := Bridle.gap (g.wholesome v (see y v u)) b.null b.sign
    (by karith [handles y]) (b.price.mono (by karith [handles y])) b.low
    (hy.mono (by karith [handles y])) hξ perp hd (g.speed (g.bezel_price hu px.price v) hξ k)
  have haze : (plan y s).haze v (see y v u, ξ) = 1 := by
    refine (g.sound r).beacon (route := route y) (waste := waste y)
      (v := v) (z := (see y v u, ξ)) (g.envelope_mark e v) (g.radius_exact hu px v) ?_
    rw [show yaw (see y v u, ξ).2 = ξ from yaw_of_unit hξ]
    change High _ (ξ - yaw (ksp (s.pulse (v, see y v u))))
    rw [yaw, krad_def]
    exact gap.sub_symm.high (by karith [handles y])
  karith [haze, hazy]

private theorem tile {u crop} (e : Viewer.Envelope H W crop u) {p : ℝ}
    (px : ExactPrice p u.x)
    {γ t : K} (hy : Low 0 γ) (ht : ExactPrice 0 t)
    {d : K4} (hd : Price (p + 3 * δ) (t • d + γ • s.pulse (v, see y v u)))
    (perp : lead y s v (see y v u) ⬝ᵥ d = 0) :
    Clears y s v (see y v u) (bezel y (see y v u)) ((y.nom v (see y v u))⁻¹ *ᵥ d) := by
  let N := (y.nom v (see y v u))⁻¹
  let q := s.pulse (v, see y v u)
  have nd : q ⬝ᵥ (N *ᵥ d) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      show Nᵀ = N from (g.wholesome _ _).symm.inv]
    exact perp
  have null : q ⬝ᵥ (N *ᵥ q) = 0 :=
    (g.pulse r (g.berthZone_see (envelope_porch e) _)).null
  have eq :
      -(t⁻¹ * γ) • (N *ᵥ q) + t⁻¹ • (N *ᵥ (t • d + γ • q)) = N *ᵥ d := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, smul_add,
      inv_smul_smul₀ ht.low.ne_zero, neg_smul, mul_smul,
      add_left_comm, neg_add_cancel, add_zero]
  change Clears _ _ _ _ _ (N *ᵥ d)
  rw [← eq]
  apply g.clears r e px
  · exact (ht.inv.low.mul hy).neg.mono (by karith)
  · exact (ht.inv.price.smul ((g.inv_price v (see y v u)).mulVec hd)).mono (by karith)
  · change q ⬝ᵥ _ = _
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_smul, dotProduct_add,
      dotProduct_smul, dotProduct_smul, nd, null, smul_zero, smul_zero, add_zero, smul_zero]

/-- Angle check on any envelope, given the formulas for hard
and fringe velocity. `f` is ordinary speed modulation and `t`
is tilt. -/
theorem lit {u crop m e} (env : Viewer.Envelope H W crop u)
    (leg : u.leg = m.leg e) {grad head : K4} {f t : K}
    (h : head = f • Geod.vel (y.nom v) (pose y v m e u))
    (hf : Low 0 f) (ht : ExactPrice 0 t)
    {p : ℝ} (px : ExactPrice p u.x)
    (err : Price (p + 3 * δ) (t • grad - f • (pose y v m e u).2))
    (orth : head ⬝ᵥ grad = 0) :
    Lit y s v (see y v u) (bezel y (see y v u)) head grad := by
  let z := pose y v m e u
  let γ := (Wing.sign e : K) * f
  have pulse := (r.read (envelope_porch env) leg v).2
  have γq : γ • s.pulse (v, see y v u) = -(f • z.2) := by
    rw [pulse, future, ← mul_smul, show γ * -Wing.sign e = -f by
      unfold γ; cases e <;> simp [Wing.sign], neg_smul]
  have γlo : Low 0 γ := hf.of_abs_le (by rw [show γ = _*f from rfl, abs_mul, abs_sign, one_mul])
  have pace : head = γ • lead y s v (see y v u) := by
    rw [h, Geod.vel, g.pose_see env.good leg, smul_neg,
      lead, ← Matrix.mulVec_smul _ γ, γq, Matrix.mulVec_neg, Matrix.mulVec_smul]
  refine ⟨?_, g.tile r env px γlo ht (by rw [γq, ← sub_eq_add_neg]; exact err) ?_, ⟨γ, γlo.ne_zero, pace⟩, ?_⟩
  · rw [pace, ← add_zero (γ • _)]
    exact g.clears r env px γlo Price.zero (by rw [dotProduct_zero])
  · rw [pace, smul_dotProduct, smul_eq_mul] at orth
    exact (mul_eq_zero.mp orth).resolve_left γlo.ne_zero
  have vel := g.aligned env.good leg v
  have lo : Low (1e-20 * δ) |Geod.vel (y.nom v) z 0| := by
    apply g.low
    rw [vel.abs_time]
    exact le_trans (by kgrow [g.d_pos, g.small]) vel.time
  have hl : Low (0 + 1e-20 * δ) |head 0| := by
    rw [h, Pi.smul_apply, smul_eq_mul, abs_mul]
    exact hf.abs.mul lo
  have hu := envelope_porch (y := y) env
  have p0 := (g.deep (g.moor hu.canopy).depth).price.le px.low
  have a := small_abs (g.bezel_price hu px.price v) hl (abs_nonneg _) (by karith [p0, handles y])
  karith [abs_le.mp a]

end Berth

end

section

variable [Zoom]

/-! ## Longitude reset

We unchart in a single branch per leg, after putting longitude
to zero. No need to first lift the periodic longitudinal
coordinate itself.
-/

open AxK

def reset (x : K4) : K4 :=
  ![x 0, cylrad x, 0, x 3]

def restore (x y : K4) : K4 :=
  let c := x 1 / cylrad x
  let s := x 2 / cylrad x
  vec4 (y 0) (c * y 1 - s * y 2) (s * y 1 + c * y 2) (y 3)

/-- x is at longitude l. -/
structure At (x : K4) (l : K) : Prop where
  pos : 0 < cylrad x
  one : x 1 = cylrad x * K.cos l
  two : x 2 = cylrad x * K.sin l
open Rotate

theorem At.reset_eq {x l} (h : At x l) :
    reset x = (Iso.az 0 (-l)).pos x := by
  have forward : (Iso.az 0 l).pos (reset x) = x := by
    rw [Iso.pos_az_rot]
    ext i
    fin_cases i
    · rfl
    · change K.cos l * cylrad x - _ * 0 = x 1
      rw [mul_zero, sub_zero, mul_comm, h.one]
    · change K.sin l * cylrad x + _ * 0 = x 2
      rw [mul_zero, add_zero, mul_comm, h.two]
    · rfl
  nth_rw 2 [← forward]
  rw [show Iso.az 0 l = (Iso.az 0 (-l)).symm by rw [Iso.symm_az, neg_zero, neg_neg], Iso.pos_pos_symm]

theorem At.restore_eq {x l} (h : At x l) (y : K4) :
    restore x ((Iso.az 0 (-l)).pos y) = y := by
  have back (u : K4) : restore x u = (Iso.az 0 l).pos u := by
    rw [restore, h.one, h.two, mul_div_cancel_left₀ _ h.pos.ne',
      mul_div_cancel_left₀ _ h.pos.ne', Iso.pos_az_rot]
    rfl
  rw [back, show Iso.az 0 (-l) = (Iso.az 0 l).symm by rw [Iso.symm_az, neg_zero], Iso.pos_pos_symm]

section
variable {A R : Type} [Reps A R] {U : Set A} {f g : A → K4}

theorem lifts_cylrad (h : LiftsOn f U) : LiftsOn (fun x => cylrad (f x)) U :=
  (((h.apply 1).pow 2).add ((h.apply 2).pow 2)).sqrt

theorem lifts_reset (h : LiftsOn f U) : LiftsOn (fun x => reset (f x)) U := by
  apply LiftsOn.pi
  intro i
  fin_cases i
  · exact h.apply 0
  · exact lifts_cylrad h
  · exact LiftsOn.const 0
  · exact h.apply 3

theorem lifts_restore (h : LiftsOn f U) (ok : ∀ x ∈ U, cylrad (f x) ≠ 0) (k : LiftsOn g U) :
    LiftsOn (fun x => restore (f x) (g x)) U := by
  have c := (h.apply 1).div (lifts_cylrad h) ok
  have s := (h.apply 2).div (lifts_cylrad h) ok
  apply LiftsOn.pi
  intro i
  fin_cases i
  · exact k.apply 0
  · exact (c.mul (k.apply 1)).sub (s.mul (k.apply 2))
  · exact (s.mul (k.apply 1)).add (c.mul (k.apply 2))
  · exact k.apply 3

end

/-! ## Reading -/

private theorem view_ext {u v : View} (a : u.leg = v.leg) (b : u.q = v.q) : u = v := by
  cases u; cases v
  congr

private theorem shiftT_eq (t : K) (x : K4) : shiftT t x = x + Pi.single 0 t := by
  ext i
  fin_cases i
  · rfl
  all_goals rw [Pi.add_apply, Pi.single_eq_of_ne (by decide), add_zero]; rfl

/-- Rotate and translate the glider view. -/
def slideView (b : Ann K) (u : View) (t z : K) : View :=
  ⟨u.leg, u.q + Passage.shift b t z 0⟩

section
variable (b : Ann K) (u : View) (t z : K)

theorem slide_x : (slideView b u t z).x = u.x := Passage.shift_x ..

theorem slide_y : (slideView b u t z).Y = u.Y := by
  change u.Y + 0 * b.a = _
  rw [zero_mul, add_zero]

theorem slide_margin : (slideView b u t z).margin b = u.margin b := by
  rw [View.margin, slide_y]
  rfl

end

variable [Request] [Design] [Forecast] [Block]
variable [T.Ridge] [Loop] [Cap] [FlightTheory] [Cinema]
variable [Desk] [Calendar] [RoundTheory]

variable {y : Brochure}
local notation "H" => y.hall
local notation "B" => y.hall.ann
local notation "W" => y.slip.dial
local notation "δ" => room y
local notation "ω" => width y

/-- The stationary position. -/
def ground (y : Brochure) (z : Site) := rev y z.1 z.2

variable (y)

def hinge := legValue y Leg.hinge

def roundtrip := legValue y (fun k => reach y k 102)

/-- Reading the pocket view with longitude reset. -/
def extract (z : Site) : K4 :=
  (B).unpocket ((B).unchart (0, hinge y z) (reset (ground y z)))

def onset (z : Site) : K := extract y z 3 / (B).a - hinge y z

/-- The reset pocket coordinates at another angle. -/
def atAngle (z : Site) (r : K) : K4 :=
  Passage.move B (extract y z) ((B).a * (hinge y z + r) - extract y z 3)

/-- Arc observation. -/
def play (z : Site) (r : K) : K4 :=
  (viewer H (y.nom z.1)).map
    (restore (ground y z) ((B).pocketChart (atAngle y z r)))

variable {y}

namespace Berth

variable {u : View} (g : Berth y)
include g

theorem strip_q (hu : |u.x| ≤ 2 * tip H) : u.q ∈ Passage.strip B := g.near hu

theorem slidePocket {q} (t z : K) :
    (B).pocket (q + Passage.shift B t z 0) = slide t z ((B).pocket q) :=
  Passage.pocket_shift g.hub.reg t z 0

theorem slideMove {q} (h : q ∈ Passage.strip B) (t z c) :
    Passage.move B (q + Passage.shift B t z 0) c =
      Passage.move B q c + Passage.shift B t z 0 :=
  Passage.move_shift g.hub.reg h t z Passage.turn_zero c

theorem passage (h : u.q ∈ Passage.strip B) (c) :
    (u.bend B c).q = Passage.move B u.q (c - u.Y) :=
  congrArg View.q (Passage.bend g.hub.reg h c)

theorem cart_add (hu : |u.x| ≤ 2 * tip H) (t z) :
    (slideView B u t z).cart B = (Iso.az t z).pos (u.cart B) := by
  have q : (B).pocket u.q ∈ (B).band := g.hub.reg.near_wide (g.near hu)
  change (B).chart ((B).pocket (u.q + _)) = _
  rw [g.slidePocket, g.hub.reg.chart_slide q, Iso.pos_az_eq]
  rfl

def lon (b : Ann K) (u : View) : K := b.pocket u.q 1

theorem at_lon (hu : u.Good H) : At (u.cart B) (lon B u) := by
  have q : (B).pocket u.q ∈ (B).band := g.band hu
  have p : |cylrad (u.cart B) - 3| < 1 / 100 :=
    (g.hub.reg.locus (g.hub.reg.toCharted.into q)).1
  exact ⟨by karith [abs_lt.mp p], (g.hub.reg.longitude q).1, (g.hub.reg.longitude q).2⟩

theorem branch (hu : u.Good H) (v) :
    let z := (v, see y v u)
    (B).Branch (0, Armor.hinge y z) (reset (ground y z)) ∧
      extract y z = (slideView B u 0 (-lon B u)).q := by
  dsimp only
  let w := slideView B u 0 (-lon B u)
  have d : |w.x| ≤ 2 * tip H := (slide_x ..).symm ▸ hu.1
  have q : (B).pocket w.q ∈ (B).band := g.hub.reg.near_wide (g.near d)
  have l : (B).pocket w.q 1 = 0 := by
    unfold w slideView
    simp only [g.slidePocket]
    exact add_neg_cancel _
  have a : |(B).pocket w.q 3 - u.leg.hinge| < 2 := by
    change |(slideView B _ _ _).Y / (B).a - _| < 2
    rw [slide_y]
    exact g.start_lt hu
  rw [extract, ground, g.rev_see, (g.at_lon hu).reset_eq, ← g.cart_add hu.1, Armor.hinge, g.leg_see hu]
  have l' : |(B).pocket w.q 1 - 0| < 2 := by rw [l, sub_zero, abs_zero]; karith
  refine ⟨⟨_, q, l', a, rfl⟩, ?_⟩
  change (B).unpocket ((B).unchart _ ((B).chart ((B).pocket w.q))) = _
  rw [g.hub.reg.unchart_chart q l' a, g.hub.reg.unpocket_pocket]

theorem onset_eq (hu : u.Good H) (v) :
    onset y (v, see y v u) = start y u := by
  rw [onset, (g.branch hu v).2, Armor.hinge, g.leg_see hu]
  change (slideView B _ _ _).Y / (B).a - _ = _
  rw [slide_y]
  rfl

theorem atAngle_eq (hu : u.Good H) (v r) :
    atAngle y (v, see y v u) r = (slideView B (along y u r) 0 (-lon B u)).q := by
  rw [atAngle, (g.branch hu v).2, Armor.hinge, g.leg_see hu]
  change Passage.move B (u.q + _) (_ - (slideView B _ _ _).Y) = _
  rw [slide_y, g.slideMove (g.strip_q hu.1), ← g.passage (g.strip_q hu.1)]
  rfl

theorem play_eq (hu : u.Good H) (v r) :
    play y (v, see y v u) r = see y v (along y u r) := by
  rw [play, g.atAngle_eq hu, ground, g.rev_see]
  change (viewer H (y.nom v)).map (restore _ ((slideView B _ _ _).cart B)) = _
  rw [g.cart_add (u := along y u r) hu.1, (g.at_lon hu).restore_eq]
  rfl

/-! ### Lifts -/

theorem ground_lifts : LiftsOn (ground y) (berthZone y) :=
  g.lifts_rev.mono (subset_univ _)

theorem hinge_lifts : LiftsOn (Armor.hinge y) (berthZone y) := g.leg_lifts _

theorem extract_lifts : LiftsOn (extract y) (berthZone y) := by
  refine (Passage.unpocket_rate g.hub.reg).lifts.comp (g.hub.reg.unchart_reg.lifts.comp
    (((LiftsOn.const 0).pair g.hinge_lifts).pair (lifts_reset g.ground_lifts)) ?_) (mapsTo_univ ..)
  rintro ⟨v, x⟩ hz
  obtain ⟨u, hu, rfl⟩ := g.locate hz
  exact (g.branch (g.good hu.canopy) v).1

theorem onset_lifts : LiftsOn (onset y) (berthZone y) :=
  ((g.extract_lifts.apply 3).div (.const _) (fun _ _ => g.a_pos.ne')).sub g.hinge_lifts

-- Avoid defeq looking inside compositions.

attribute [local irreducible] Passage.move

theorem atAngle_lifts :
    LiftsOn (Function.uncurry (atAngle y)) (berthZone y ×ˢ univ) := by
  have proj : MapsTo Prod.fst (berthZone y ×ˢ (@univ K)) (berthZone y) := fun _ h => h.1
  have ex := g.extract_lifts.comp (.fst .id) proj
  have hi := g.hinge_lifts.comp (.fst .id) proj
  refine (Passage.lifts g.hub.reg).comp
    (ex.pair (((LiftsOn.const _).mul (hi.add (.snd .id))).sub (ex.apply 3))) ?_
  rintro ⟨⟨v, x⟩, r⟩ hz
  obtain ⟨u, hu, rfl⟩ := g.locate hz.1
  refine ⟨?_, trivial⟩
  dsimp only
  have a := g.good hu.canopy
  rw [(g.branch a _).2]
  exact g.strip_q (by rw [slide_x]; exact a.1)

theorem play_lifts :
    LiftsOn (Function.uncurry (play y)) (berthZone y ×ˢ univ) := by
  have proj : MapsTo Prod.fst (berthZone y ×ˢ (@univ K)) (berthZone y) := fun _ h => h.1
  have gr := g.ground_lifts.comp (.fst .id) proj
  refine g.fwd.comp (LiftsOn.id.fst.fst.pair
    (lifts_restore gr ?_ (g.kin.chart_lifts.comp g.atAngle_lifts ?_))) (mapsTo_univ ..)
  · rintro ⟨⟨v, x⟩, r⟩ hz
    obtain ⟨u, hu, rfl⟩ := g.locate hz.1
    rw [ground, g.rev_see]
    exact (g.at_lon (g.good hu.canopy)).pos.ne'
  · rintro ⟨⟨v, x⟩, r⟩ hz
    obtain ⟨u, hu, rfl⟩ := g.locate hz.1
    have a := g.good hu.canopy
    change atAngle _ _ _ ∈ (B).pocketBand
    rw [g.atAngle_eq a]
    exact g.hub.reg.near_wide (g.strip_q (by rw [slide_x]; exact a.1))

end Berth

/-! ## Plan data -/

open scoped Matrix

variable (y)

/-- Travel and direction used by the plan. -/
def scope : Scope where
  trip z := play y z (roundtrip y z) 0 - z.2 0
  pulse z := y.nom z.1 z.2 *ᵥ difZ (play y z) (onset y z) 1

variable {y}

namespace Berth

variable (g : Berth y)
include g

theorem trip_lifts : LiftsOn (scope y).trip (berthZone y) :=
  ((g.play_lifts.comp (LiftsOn.id.pair (g.leg_lifts (fun k => reach y k 102)))
    (fun _ h => ⟨h, trivial⟩)).apply 0).sub (LiftsOn.id.snd.apply 0)

variable {u : View} {v : K} {m : Model} {e : Bool}

theorem play_path (hu : Porch y u) (leg : u.leg = m.leg e)
    {r} (a : Canopy y (along y u r)) :
    (path y v m e u r).1 = play y (v, see y v u) r := by
  rw [g.along_path (g.good hu.canopy) leg (g.good a), g.pose_see (g.good a) leg, g.play_eq (g.good hu.canopy)]

theorem scope_trip (hu : Porch y u) (leg : u.leg = m.leg e) :
    (scope y).trip (v, see y v u) =
      clock (path y v m e u) (reach y u.leg 102) - clock (path y v m e u) (start y u) := by
  dsimp only [scope, clock]
  rw [roundtrip, g.leg_see (g.good hu.canopy), path_start leg, g.pose_see (g.good hu.canopy) leg,
    g.play_path hu leg (g.canopy_along hu (g.endpoint_ok hu))]

variable [ShootAPI]

theorem pulse_lifts [TransferTheory] [FilterTheory] :
    LiftsOn (scope y).pulse (berthZone y) := by
  have a := g.play_lifts
  have n := g.joint.lifts.mono (subset_univ (berthZone y))
  refine n.mulVec (LiftsOn.difZ_family (r := ω)
    (a.mono (fun _ hz => ⟨hz.1, trivial⟩)) ?_ g.onset_lifts (.const _))
  rintro ⟨v, x⟩ hz
  obtain ⟨u, hu, rfl⟩ := g.locate hz
  have leg := u.leg.runs.symm
  rw [g.onset_eq (g.good hu.canopy)]
  exact (g.path_hol (g.good hu.canopy) leg v).fst.congr
    fun _ hr => g.play_path hu leg (g.canopy_local hu hr)

variable [ArcTheory] [GenericTheory] [IntegrationTheory]

theorem dif_play (hu : Porch y u) (leg : u.leg = m.leg e) (v) :
    HasDifZ (play y (v, see y v u)) (start y u) 1
      ((Wing.sign e : K) • Geod.vel (y.nom v) (pose y v m e u)) := by
  have run := g.run hu leg v
  have d := run.dif ⟨le_rfl, run.ordered⟩
  rw [path_start leg] at d
  exact d.fst.congr (Filter.mem_of_superset (disc_mem_nhdsZ ω)
    (fun _ hr => g.play_path hu leg (g.canopy_local hu hr)))

theorem scope_pulse (hu : Porch y u) (leg : u.leg = m.leg e) :
    (scope y).pulse (v, see y v u) = future (Wing.sign e) (pose y v m e u) := by
  dsimp only [scope]
  have unit : IsUnit (y.nom v (see y v u)).det :=
    isUnit_iff_ne_zero.mpr (ne_of_lt ((g.wholesome _ _).det.trans_lt (by karith)))
  rw [g.onset_eq (g.good hu.canopy), (g.dif_play hu leg v).difZ,
    Geod.vel, g.pose_see (g.good hu.canopy) leg, Matrix.mulVec_smul, Matrix.mulVec_neg,
    Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ unit, Matrix.one_mulVec,
    smul_neg, future, neg_smul]

/-! ## Periodicity -/

variable {vs t : K}

section
variable (h : Round y.slip.time.inherited y.slip.time.slow vs t)
omit [ArcTheory] [GenericTheory] [IntegrationTheory] [ShootAPI]

theorem along_add (hu : u.Good H) (t r) :
    along y (slideView B u t 0) r = slideView B (along y u r) t 0 := by
  refine view_ext rfl ?_
  change ((slideView B u t 0).bend B _).q = (u.bend B _).q + _
  rw [g.passage (g.strip_q hu.1), g.passage (g.strip_q (by rw [slide_x]; exact hu.1)), slide_y]
  exact g.slideMove (g.strip_q hu.1) t 0 _

include h

theorem see_add (hu : u.Good H) (v) :
    see y (v + vs) (slideView B u t 0) = shiftT t (see y v u) := by
  have nm : NomMatch (Iso.az t 0) univ (y.nom v) (y.nom (v + vs)) := by
    intro x _
    rw [Iso.m_az, Iso.azMat_zero, one_mul, Matrix.transpose_one, mul_one, Iso.pos_az_shift]
    exact g.period h ..
  obtain ⟨w, -, -, -, -, cart, a⟩ := (g.replay _ _).move false _ ⟨_, _, rfl⟩ nm hu
  rw [← Iso.pos_az_shift, ← a]
  change (viewer H _).map ((slideView B _ _ _).cart B) = _
  rw [g.cart_add hu.1, ← cart]
  rfl

theorem play_add (hu : u.Good H) (v) {r} (a : (along y u r).Good H) :
    play y (v + vs, see y (v+vs) (slideView B u t 0)) r =
      play y (v, see y v u) r + Pi.single 0 t := by
  have k : (slideView B u t 0).Good H := by rw [View.Good, slide_x, slide_margin]; exact hu
  rw [g.play_eq k, g.play_eq hu, g.along_add hu, g.see_add h a, shiftT_eq]

end

theorem works [TransferTheory] [FilterTheory] : Works y (scope y) := by
  refine ⟨g.trip_lifts, g.pulse_lifts,
    fun hu leg v => ⟨g.scope_trip hu leg, g.scope_pulse hu leg⟩, ?_⟩
  rintro vs t h ⟨v, x⟩ hz
  dsimp only
  obtain ⟨u, hu, rfl⟩ := g.locate hz
  have a := g.good hu.canopy
  have b : (slideView B u t 0).Good H := by rw [View.Good, slide_x, slide_margin]; exact a
  rw [advance, ← shiftT_eq, ← g.see_add h a, g.mark_see a, g.mark_see b,
    g.floor_see a, g.floor_see b, slide_x, slide_margin]
  refine ⟨rfl, ?_, ?_, rfl⟩
  · dsimp only [scope]
    rw [roundtrip, g.leg_see a, g.leg_see b]
    have e := g.good (g.canopy_along hu (g.endpoint_ok hu))
    rw [show (slideView B u t 0).leg = u.leg from rfl]
    rw [g.play_add h a v e, g.see_add h a, shiftT_eq,
      Pi.add_apply, Pi.add_apply, add_sub_add_right_eq_sub]
  · dsimp only [scope]
    rw [g.onset_eq b, g.onset_eq a]
    have d := g.dif_play hu u.leg.runs.symm v
    have eq : difZ (play y (v + vs, see y (v+vs) (slideView B u t 0))) (start y u) 1 =
        difZ (play y (v, see y v u)) (start y u) 1 := by
      rw [d.difZ]
      have k := d.add (.const (Pi.single 0 t))
      rw [add_zero] at k
      exact (k.congr (Filter.mem_of_superset (disc_mem_nhdsZ ω) fun _ hr =>
        (g.play_add h a v (g.good (g.canopy_local hu hr))).symm)).difZ
    have start_eq : start y (slideView B u t 0) = start y u := by rw [start, slide_y]; rfl
    rw [start_eq, eq, g.see_add h a, g.period h]

end Berth

end

/-! ## Glider velocity estimates -/

section
variable [Zoom]

open Stave
open scoped Matrix

theorem transverse (f : Half K) (a : Coord K) :
    f.guide.heading a ⬝ᵥ f.grad a = 0 := by
  have col : f.guide.heading a = f.guide.jac a *ᵥ Pi.single 3 1 := by
    rw [Matrix.mulVec_single_one]; rfl
  rw [Half.grad, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, col, Matrix.mulVec_mulVec]
  by_cases h : IsUnit (f.guide.jac a).det
  · rw [Matrix.nonsing_inv_mul _ h, Matrix.one_mulVec, single_dotProduct, one_mul]
    have u : (Wing.unit 3).1 = 0 := by
      funext i
      fin_cases i <;> rfl
    rw [u, difZ_dir_zero]
  · rw [Matrix.nonsing_inv_apply_not_isUnit _ h, zero_mul, Matrix.zero_mulVec, zero_dotProduct]

private theorem ink {r : Gear} {f : Half K} (hf : f.Groom r)
    {z} (hz : (lamp f).Shows z) : f.ink z = 1 := by
  apply hf.check
  refine Or.inl ?_
  rcases hz with a|a|a
  · exact Or.inl ⟨false, by rw [hf.haze_light false a]; exact zero_lt_one⟩
  · exact Or.inr a
  · exact Or.inl a

private theorem pointers [LensTheory] {r : Gear} {f g : Half K}
    (hf : f.Groom r) (hg : f.bare = g) {z} (hz : (lamp f).Shows z) :
    g.shot.gradient z = f.grad z ∧ g.shot.head 0 z = f.guide.heading z := by
  have h : Bright (f.ink z) := ⟨1, zero_lt_one, by rw [ink hf hz, map_one]⟩
  subst g
  exact ⟨hf.gradient h, hf.head h⟩

variable [Request] [Design] [Forecast] [Block]
section
variable [T.Ridge] [Loop] [Cap] [FlightTheory] [Cinema]

open Flare

private theorem litmus [PiecerAll] {a : Take} {s : Scope}
    (h : ∀ {v e z}, (lamp (a.half e v)).Shows z →
      let f := a.half e v
      Lit a.b s v (f.win.pos z) (a.band v (f.win.pos z)) (f.guide.heading z) (f.grad z)) :
    Litmus a (plan a.b s).haze where
  hard l ξ hξ _ _ := (h (.inl l)).hard ξ hξ
  tile l ξ hξ _ _ := (h (.inr (.inl l))).tile ξ hξ
  time l := (h (.inl l)).time
  duo _ l l' e := by
    obtain ⟨γ, -, h₁⟩ := (h (.inl l)).tangent
    obtain ⟨γ', ok, h₂⟩ := (h (.inl l')).tangent
    exact ⟨γ * γ'⁻¹, by rw [h₁, h₂, e, mul_smul, inv_smul_smul₀ ok]⟩

variable [Spindle]

section
variable {a : Take}

omit [Cinema] in
private theorem clock_low (h : Cut a) (z) : Low 0 (frequency a z) := by
  unfold frequency
  exact low_big ExactPrice.one.low zero_le_one (by karith [(h.range (level a.b.hall.ann z.1)).1])

omit [Cinema] in
private theorem tilt (h : Cut a) (e v l) :
    ExactPrice 0 ((spindleBare a e v).fringe.tilt l) := by
  rw [h.fringe]
  change ExactPrice _ ((wheel a.b).tilt _ _ _ _)
  have n := abs_le.mp (Wheel.tilt_close h.phase (level a.b.hall.ann l))
  exact ⟨price_small Price.one (by karith [n]) (by karith [n]),
    low_big ExactPrice.one.low zero_le_one (by karith [n])⟩

variable [Desk] [Calendar] [RoundTheory]

private theorem slack_price (g : Berth a.b) (h : Cut a)
    {x c} (e : spindleGuard a 45 x c)
    {p} (px : Price p x) :
    Price (p + 3 * room a.b) (allowance a.b.hall * slack a.b c) := by
  have good := h.phase.good
  unfold spindleGuard at e
  have b := (e.mono good (by norm_num)).here.size good.toGood
  have pc : Price p c := price_small px (by karith [b]) (by karith [b])
  have k : Price (-(1e-20 * room a.b)) (allowance a.b.hall) :=
    (g.low (by kgrow [g.d_pos, g.small])).inv
  exact (k.mul (pc.mul (a.b.slip.dial_Δ.price.pow 4))).mono
    (by rw [Nat.cast_ofNat]; karith [handles a.b])

variable [PiecerAll] [Show] {P : Paint}

private theorem pose_ray (g : Berth a.b) (h : Illuminated a P)
    {e z} (hz : (frame a e z).Good a.b.hall) (v) :
    pose a.b v (model a.color) e (frame a e z) = ray a e v z := by
  have k := (g.circuit (model a.color) e).entry_cast (a := scaleTime _ (drum a).gain z) (g.span hz)
  change enter a.b _ e (frame a e z) = _ at k
  rw [pose, k, h.gain]
  rfl

variable [GenericTheory] [IntegrationTheory] [ShootAPI] [ArcTheory]
variable [Warden.LowTheory] [Bridle] [LensTheory]

/-- Angle verification on a painted glider. -/
theorem Berth.litmus (g : Berth a.b) {s : Scope} (r : Works a.b s)
    (h : Illuminated a P) (k : Cut a) (d : Dialed a)
    {t} (solo : a.Solo t) :
    Litmus a (plan a.b s).haze := by
  apply Armor.litmus
  intro v e z hz
  have grooms : (a.half e v).Groom (a.gear t) := (solo.fit.broad e).groom v
  obtain ⟨-, c, b, -⟩ := h.ink e v (z := z) (by rw [ink grooms hz]; exact zero_lt_one)
  have ⟨grad, head⟩ := pointers grooms (h.bare e v) hz
  obtain ⟨env, pos⟩ := (h.seen.lights e v).shows hz
  change Viewer.Envelope _ _ _ (frame a e z) at env
  change see a.b v _ = (a.half e v).win.pos z at pos
  obtain ⟨p, px, -⟩ := g.exact (g.moor (envelope_porch env).canopy).depth
  dsimp only
  rw [h.band, ← pos]
  refine g.lit r env (m := model a.color) (e := e) rfl
    ?_ (clock_low k z) (tilt k e v z.1) px ?_ (transverse _ _)
  · rw [← head, d.head _ _ b, pose_ray g h env.good]
  · rw [← grad, pose_ray g h env.good]
    exact Cart.price_size.mp ((slack_price g k b.post px.price).of_le (Cart.size_nonneg _) (d.gradient _ _ b))

end

variable [Aperture] [Vista] [Bell] [Rider] [PiecerAll] [Show]
variable [Shuttle] [Fit] [Cash] [Lining]
variable [GenericTheory] [IntegrationTheory] [ShootAPI] [ArcTheory]
variable [Warden.LowTheory] [Bridle] [LensTheory]
variable [Desk] [Calendar] [RoundTheory] [AlmanacTables]

theorem clearance {p : Province} (hp : p.OK) {s : Stagebill} (hs : s.OK p)
    (g : Berth s.b) {r : Scope} (hr : Works s.b r)
    {a : Take} (fly : a.role = .fly) (plays : a.plays) (stage : a.b = s.b) :
    Litmus a (plan s.b r).haze := by
  have valid : a.Valid p := ⟨plays, s.i, s.w, by rwa [stage]⟩
  have runs : a.Solo (Toll.base s.b.slip.year) := Lining.runs hp hs fly
    ⟨plays, stage, by rw [stage]; exact (Cash.audit hp hs).base _ _⟩
  have loaded : Loaded a s :=
    ⟨stage, fly, by rwa [Take.plays, fly, Fit.eq, Show.colors] at plays⟩
  have pilot := Shuttle.pencils hp hs loaded
  obtain ⟨_, P⟩ := Lining.scene hp
  rw [← stage] at g hr ⊢
  exact g.litmus hr (P.lit valid fly) pilot.cut pilot.dialed runs

end

open Silo.Incidence Silo.Passport

omit [Block] in
private theorem wind_zero {s : Act.Scene} {j} (h : s.plan j = 0)
    (pos : 0 < s.y.B0) : s.Wind j := by
  constructor <;> rw [h]
  · exact permit_zero pos _
  · exact fun _ n => n.elim
  · exact fun _ _ _ n => n.elim
  · exact fun _ _ _ => ⟨le_rfl, zero_le_one⟩
  · exact fun _ => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  · exact fun _ _ _ _ => rfl

variable [T.Ridge] [Loop] [Cap] [FlightTheory] [Cinema]

def plans (y : Brochure) (r : Scope) (j : Year.Rank) : Plan :=
  if j = 4 then plan y r else 0

variable [Loom]

variable [Desk] [Calendar] [RoundTheory]

private theorem safe {y : Brochure}
    (g : Berth y) (s : Sighted y) {v z} (hz : z ∈ route y v) :
    (y.hall.Scan y.slip.X 0.03 z.1 ∧
        y.hall.Cone (y.hall.coneWidth y.slip.X 0.03) z.1 z.2) ∧
      0.99 * y.slip.dial.a ≤ y.hall.level z.1 ∧
      Hall.radius z.1 < 4 ∧ Gulf.Salvage y 31 (-7) v z.1 := by
  obtain ⟨c, u, m, e⟩ := hz
  rw [← e] at c ⊢
  obtain ⟨l, f, r, s⟩ := s.moor v m
  refine ⟨⟨⟨g.front.trans l, fun _ => f.trans ?_⟩, c⟩, l, r, s (by norm_num)⟩
  rw [Hall.rim, g.X]
  exact add_nonneg (by karith) (div_nonneg (by karith) (mon_pos _).le)

variable [D.Geo.Widget] [Press] [T.Disk.Engine] [Head] [Pen.Press]

omit [Desk] [Calendar] [RoundTheory] in
private theorem settled {y z : Brochure} (n : Sighted y) (call : Call y) {r : Scope}
    {v p} (h : p ∈ waste y v) :
    p.1 ∉ (troupe y z (plans y r)).test 4 v := by
  obtain ⟨u, m, e⟩ := h
  rw [← e]
  intro hn
  apply hn.2
  intro t ht
  exact le_trans (by rw [← map_one K.real]; exact K.real_strictMono.monotone (by karith [ht]))
    (call.settles _ _ (n.pay v m))

variable [GenericTheory] [IntegrationTheory] [ShootAPI] [ArcTheory] [ElemTheory] [Bridle]

private theorem wind {y z : Brochure} (n : Sighted y) (call : Call y)
    (g : Berth y) {r : Scope} (hr : Works y r) (j) :
    (troupe y z (plans y r)).Wind j := by
  by_cases e : j ≠ 4
  · have w : 0 < width y := by karith [handles y]
    exact wind_zero (ite_eq_right e) w
  rw [not_ne_iff.mp e]
  have chart : (troupe y z (plans y r)).plan 4 = plan y r := by exact rfl
  constructor <;> rw [chart]
  · exact g.permit hr
  · rw [plan, Radar.plan_route]
    have dec : K.real 0.03 = 0.03 := by rw [← Rat.cast_ofScientific, map_ratCast, Rat.cast_ofScientific]
    simp only [Act.Geography.scan, Act.Geography.cone, dec]
    exact fun _ _ _ hz => (safe g n hz).1
  · rw [plan, Radar.plan_waste]
    exact fun _ ht _ hz => settled n call hz ht
  · exact fun _ _ _ => (g.sound hr).range
  · exact fun h => g.holds hr h
  · exact fun ne => (ne call.order).elim

variable [Aperture] [Vista] [Bell] [Rider] [PiecerAll] [Show] [Spindle]
variable [Shuttle] [Fit] [Cash] [Lining]
variable [Warden.LowTheory] [LensTheory] [AlmanacTables]

theorem strategy {p : Province} (hp : p.OK) {s : Stagebill} (hs : s.OK p)
    (n : Sighted s.b) (call : Call s.b)
    (g : Berth s.b) {r : Scope} (hr : Works s.b r) (z) :
    Strategy s.b z (plans s.b r) where
  zero e := ite_eq_right e
  wind := wind n call g hr
  litmus fly plays stage _ := clearance hp hs g hr fly plays stage
  route j v Z _ := by
    unfold plans
    split
    · rw [plan, Radar.plan_route]
      exact fun hz => (safe g n hz).2
    · exact fun hz => hz.elim

end

/-! ## Installation -/

theorem provideLight
    [Request] [Design] [Forecast] [Block] [D.Geo.Widget] [Press] [T.Disk.Engine]
    [Head] [Loom] [Pen.Press] [PiecerAll]
    [Aperture] [Vista] [T.Bridge.Outlook] [Bell] [Rider]
    [T.Ridge] [Loop] [Cap] [FlightTheory] [Cinema] [RoundTheory]
    [Show] [Spindle] [Shuttle] [Fit] [Cash] [Lining] [Cellar] [Slide] [Nest]
    [Margin] [Province.Trust] [Forecast.Ready] [KinematicsTheory]
    [GenericTheory] [IntegrationTheory] [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory]
    [Geod.Theory] [LensTheory] [Warden.LowTheory] [Bridle] :
    Light where
  get := by
    intro _ _ _ _ p s hp hs i call z
    have g := Berth.current hp (w := s.w) (by rw [← i]; exact hs)
      call.wholesome call.period (Slide.floe hp hs)
    exact ⟨_, strategy hp hs (Nest.sighted hp hs) call g g.works z⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.Fly.Armor.provideLight

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Armor
