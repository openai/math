module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Seam.Reference
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEDefs
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.SeamAPI
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.CR
import all Mathlib.Basic.Complex.Basic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath

/-!
# Exact shooting

We shoot to solve the radial gauge conditions and give the
`recipe` (transition map, collar spacetime). `Ready`
packages sufficient conditions at regular-size angles for
the shot and transformation to work. First we extend
success to all angles by equivariance. Then we have the
shooting conditions on a strip, can invoke gauge covariance,
and obtain the solution and metric identification.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Seam

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching
open scoped AP.Reg

open Filter
open Complex (I)
open scoped ComplexConjugate ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

open AP hiding Pt
open AP.Bundle

/-! ## Shooting and landing regions -/

section Bands
open scoped SmoothBranching.RealArith

open Set

/-- Future shooting region, open to have room to apply the equations. -/
structure Runway (A : ℝ) (p : Pt) : Prop where
  t : 2 * A < sizeV p
  x : p.x ∈ Ioo (94 / 100) (101 / 100)
  q : p.q ≠ 0

/-- Past region, containing all landings. -/
structure Port (A : ℝ) (p : Pt) : Prop where
  t : A < sizeV p
  x : p.x ∈ Ioo (9 / 10) (6 / 5)
  q : p.q ≠ 0

def runway (A : ℝ) : Set Pt := Set.ofPred (Runway A)
def port (A : ℝ) : Set Pt := Set.ofPred (Port A)

variable {A : ℝ} {p : Pt} {c : ℂ}

private lemma ev_region (ht : A < sizeV p) {l r : ℝ} (hx : p.x ∈ Ioo l r) (hq : p.q ≠ 0) :
    ∀ᶠ z in 𝓝 p, A < sizeV z ∧ z.x ∈ Ioo l r ∧ z.q ≠ 0 :=
  (continuous_fst.fst.rexp.continuousAt.eventually (lt_mem_nhds ht)).and
    ((continuous_fst.snd.continuousAt.eventually (isOpen_Ioo.mem_nhds hx)).and
      (continuous_snd.continuousAt.eventually_ne hq))

namespace Port

variable (hp : Port A p)
include hp

lemma x_pos : 0 < p.x := lt_trans (by norm_num) hp.x.1

lemma valid : Valid p.x p.q := ⟨hp.x_pos.ne', hp.q⟩

lemma domain : Wing.past.domain A p :=
  ⟨hp.t.le, ⟨hp.x_pos.le, le_trans hp.x.2.le (by norm_num)⟩, hp.q⟩

lemma turn (hc : c ≠ 0) : Port A (swing c p) := ⟨hp.t, hp.x, smul_ne_zero hc hp.q⟩

lemma aperture (h : 1 ≤ A) : p.ap.w < 2 := by
  have hv := h.trans hp.t.le
  have hm : mass p ≤ 1 := by rw [mass_eq]; exact inv_le_one_of_one_le₀ hv
  rw [ap_w]
  exact lt_of_le_of_lt (mul_le_of_le_one_right hp.x_pos.le hm)
    (hp.x.2.trans (by norm_num))

lemma eventually_here : ∀ᶠ z in 𝓝 p, Port A z :=
  (ev_region hp.t hp.x hp.q).mono fun _ h => ⟨h.1, h.2.1, h.2.2⟩

end Port

namespace Runway

variable (hp : Runway A p)
include hp

lemma port_here : Port A p where
  t := by
    have hpos : 0 < sizeV p := Real.exp_pos _
    rarith [hp.t, hpos]
  x := ⟨lt_trans (by norm_num) hp.x.1, hp.x.2.trans (by norm_num)⟩
  q := hp.q

lemma turn (hc : c ≠ 0) : Runway A (swing c p) := ⟨hp.t, hp.x, smul_ne_zero hc hp.q⟩

lemma atX_here {x} (hx : x ∈ uIcc 1 p.x) : Runway A (atX p x) := by
  refine ⟨hp.t, ?_, hp.q⟩
  exact ordConnected_Ioo.uIcc_subset (show 1 ∈ Ioo (94 / 100 : ℝ) (101 / 100) from
    ⟨by norm_num, by norm_num⟩) hp.x hx

lemma eventually_here : ∀ᶠ z in 𝓝 p, Runway A z :=
  (ev_region hp.t hp.x hp.q).mono fun _ h => ⟨h.1, h.2.1, h.2.2⟩

end Runway

lemma runway_strip (A) : Strip (runway A) where
  isOpen := isOpen_iff_mem_nhds.mpr (fun _ => Runway.eventually_here)
  valid hp := (Runway.port_here hp).valid
  swing_mem := Runway.turn
  atX_mem hp hx := Runway.atX_here hp hx

lemma runway_of_band (hp : Wing.future.band A p) : Runway A p := by
  obtain ⟨⟨ht, ⟨_, hx⟩, hq⟩, hl⟩ := hp
  change 3 * A ≤ sizeV p at ht
  change 0.95 ≤ p.x at hl
  have hpos : 0 < sizeV p := Real.exp_pos _
  exact ⟨by rarith [ht, hpos], ⟨lt_of_lt_of_le (by norm_num) hl, by rarith [hx]⟩, hq⟩

lemma swing_band (hp : Wing.future.band A p) (hc : c ≠ 0) :
    Wing.future.band A (swing c p) :=
  ⟨⟨hp.1.1, hp.1.2.1, smul_ne_zero hc hp.1.2.2⟩, hp.2⟩

/-! Compact containment for stability under limits. -/

def harbor (p : Pt) : Set Pt :=
  (Icc (p.t - 1 / 4) (p.t + 1 / 4) ×ˢ Icc (93 / 100) (11 / 10)) ×ˢ
    {u | ‖u‖ ∈ Icc (‖p.q‖ / 2) (2 * ‖p.q‖)}

lemma compact_harbor (p) : IsCompact (harbor p) := by
  apply (isCompact_Icc.prod isCompact_Icc).prod
  apply (isCompact_closedBall (0 : Q) (2 * ‖p.q‖)).of_isClosed_subset
  · exact isClosed_Icc.preimage continuous_norm
  · intro u hu
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hu.2

lemma harbor_swing (c : ℂ) {q} (hq : q ∈ harbor p) :
    swing c q ∈ harbor (swing c p) := by
  refine ⟨hq.1, ?_⟩
  change ‖c • q.q‖ ∈ Icc (‖c • p.q‖ / 2) (2 * ‖c • p.q‖)
  rw [norm_smul, norm_smul, mul_div_assoc, mul_left_comm (2 : ℝ)]
  exact ⟨mul_le_mul_of_nonneg_left hq.2.1 (norm_nonneg _),
    mul_le_mul_of_nonneg_left hq.2.2 (norm_nonneg _)⟩

lemma Runway.harbor_t (hp : Runway A p) {q} (hq : q ∈ harbor p) : A < sizeV q := by
  have ht : p.t - 1 / 4 ≤ q.t := hq.1.1.1
  have hr : 1 / 2 < ratio p q := by
    unfold ratio
    rarith [Real.add_one_le_exp (q.t - p.t), ht]
  have hv : 0 < sizeV p := Real.exp_pos _
  rw [← sizeV_ratio p]
  rarith [hp.t, hv * hr]

lemma Runway.harbor_in (hp : Runway A p) : harbor p ⊆ port A := by
  intro q hq
  have hn : 0 < ‖q.q‖ :=
    lt_of_lt_of_le (half_pos (norm_pos_iff.mpr hp.q)) hq.2.1
  exact ⟨hp.harbor_t hq,
    ⟨lt_of_lt_of_le (by norm_num) hq.1.2.1, lt_of_le_of_lt hq.1.2.2 (by norm_num)⟩,
    norm_pos_iff.mp hn⟩

end Bands

/-! ## Shooting vector field

This local algebra solves the gauge formula for the radial
column of the differential of the change and gauge.
We allow arbitrary desired radial components in the target;
useful also to compare to an approximate solution.
-/

section Velocity
open scoped AP.CR

open AP.Bundle.Weight

/-- Invert the coframe change. -/
def undoN (r : ℝ) (g n : M2) := r⁻¹ • actN g.adj.cj n

breg cd_undoN [ℝ, M2, M2] : undoN if (fun r _ _ => r ≠ 0) := by
  intros; unfold undoN; ap_reg; assumption

variable {r x : ℝ} {g : M2} {u : Q} {s : Conn}

private lemma actN_actN (g h n : M2) :
    actN g (actN h n) = (g * h.cj) * n * (g * h.cj).star := by
  have hc (y : M2) : (-y).cj = -y.cj := M2.cjL.map_neg y
  rw [actN, actN, hc, M2.cj_mul, M2.cj_mul, M2.cj_star, M2.cj_cj, M2.star_mul,
    mul_neg, neg_mul, neg_neg]
  simp only [mul_assoc]

lemma actN_undoN (hg : g.det = 1) (hr : r ≠ 0) (n) :
    r • actN g (undoN r g n) = n := by
  rw [undoN, actN_smul, smul_smul, mul_inv_cancel₀ hr, one_smul]
  rw [actN_actN, M2.cj_cj, M2.adj_right_one hg]
  apring

lemma undoN_actN (hg : g.det = 1) (hr : r ≠ 0) (n) :
    undoN r g (r • actN g n) = n := by
  rw [undoN, actN_smul, smul_smul, inv_mul_cancel₀ hr, one_smul]
  rw [actN_actN, ← M2.cj_mul, M2.adj_left_one hg]
  apring

lemma star_undoN {n : M2} (hn : n.star = n) : (undoN r g n).star = undoN r g n := by
  apring [hn]

lemma undoN_twist (r g n) {c : ℂ} (hc : c * conj c = 1) :
    undoN r (twist c g) (act c n) = act c (undoN r g n) := by
  apring [hc]

lemma star_radialN (x) : (radialN x).star = radialN x := by apring
lemma act_radialN (c x) : act c (radialN x) = radialN x := by apring

/-- Kernel. Here x,u,s are past data, v the fiber phase,
a,n the desired radial components. -/
def velocity (r x : ℝ) (u : Q) (s : Conn) (g : M2) (v : ℂ) (a n : M2) : Pt × M2 :=
  let d := liftN x u s (undoN r g n) v
  (d, g * ((encode x u s).1 d).cj - a * g)

breg cd_velocity [ℝ, ℝ, Q, Conn, M2, ℂ, M2, M2] : velocity
    if (fun r x u s _ _ _ _ => r ≠ 0 ∧ Valid x u ∧ det x s ≠ 0) := by
  intros; rename_i h; unfold velocity
  ap_reg <;> first | exact h.1 | exact h.2.1 | exact h.2.2

lemma velocity_left (hr : r ≠ 0) (hv : Valid x u) (hd : det x s ≠ 0)
    (hg : g.det = 1) (d : Pt) (dg) (v) (he : vertForm u d.q = v) :
    velocity r x u s g v (actA g dg ((encode x u s).1 d))
      (r • actN g ((encode x u s).2 d)) = (d, dg) := by
  rw [velocity, undoN_actN hg hr, ← he, liftN_left hv hd]
  rw [actA, mul_assoc, M2.adj_left_one hg, mul_one, sub_sub_cancel]

lemma velocity_right (hr : r ≠ 0) (hv : Valid x u) (hd : det x s ≠ 0)
    (hg : g.det = 1) {n : M2} (hn : n.star = n) {a v d dg}
    (he : (d, dg) = velocity r x u s g v a n) :
    actA g dg ((encode x u s).1 d) = a ∧
    r • actN g ((encode x u s).2 d) = n := by
  cases he
  rw [liftN_right hv hd (star_undoN hn), actN_undoN hg hr, actA, sub_sub_cancel,
    mul_assoc, M2.adj_right_one hg, mul_one]
  exact ⟨rfl, rfl⟩

lemma velocity_swing (r) {c : ℂ} (hc : c ≠ 0) (hv : Valid x u) (hd : det x s ≠ 0)
    (g v x') :
    velocity r x (c • u) (s.turn c) (twist (rot c) g) v 0 (radialN x') =
      let w := velocity r x u s g v 0 (radialN x')
      (swing c w.1, twist (rot c) w.2) := by
  have ht : undoN r (twist (rot c) g) (radialN x') =
      act (rot c) (undoN r g (radialN x')) := by
    rw [← undoN_twist _ _ _ (rot_unit hc), act_radialN]
  simp only [velocity, zero_mul, sub_zero]
  rw [ht, liftN_swing hc hv hd (star_undoN (star_radialN _)), (turns_encode hc ..).1,
    act_cj, twist_act _ _ (rot_unit hc)]

lemma velocity_det (r x) (hu : u ≠ 0) (s g v n) :
    fderiv ℝ M2.det g (velocity r x u s g v 0 n).2 = 0 := by
  have h (a : M2) (ha : a.tr = 0) : (g * a.cj * g.adj).tr = 0 := by apring [ha]
  simp only [velocity, zero_mul, sub_zero, M2.fderiv_det]
  exact h _ ((adapted_encode x hu s).trace _)

end Velocity

/-! ## Shooting and successful legs

The ODE state contains both the future and past point.
The first simply moves with constant radial velocity.
-/

section Flight

/-- Shooting background: connection cylinder fields. -/
def backdrop (s : Raw) (q : Pt) := (cyl s q).conn

/-- State for the shot. -/
abbrev Vehicle := Pt × Pt × M2

variable (a : V 3) (s : Raw)

def padBoost (p : Pt) : ℝ :=
  let q := reference a p
  boost (red p) q.x (backdrop s q)

def pad (p : Pt) : Vehicle :=
  let q := reference a p
  (p, q, initialG (red p) q.x (backdrop s q))

/-- Initial condition. -/
def launch (p : Pt) : Vehicle := pad a s (atX p 1)

/-- ODE field. -/
def push (v : ℝ × Vehicle) : Vehicle :=
  let p := v.2.1
  let q := v.2.2.1
  let g := v.2.2.2
  (dw, velocity (ratio p q) q.x q.q (backdrop s q) g (phaseAt a p) 0 (radialN p.x))

@[irreducible] def flight (p : Pt) : Vehicle :=
  (odeC (push a s)).flow 1 (launch a s p) p.x

attribute [local semireducible] flight

def lives (p : Pt) : Prop :=
  (odeC (push a s)).Lives 1 (launch a s p) p.x

def landing (p : Pt) : Pt := (flight a s p).2.1
def gauge (p : Pt) : M2 := (flight a s p).2.2

open Set

lemma flight_atX (p x) :
    flight a s (atX p x) = (odeC (push a s)).flow 1 (launch a s p) x := rfl

lemma flight_start (p) : flight a s (atX p 1) = launch a s p :=
  Evolution.flow_self ..

variable {a s} {p : Pt}

variable (a s) in
lemma flight_pad (hx : p.x = 1) : flight a s p = pad a s p := by
  have h := flight_start a s p
  rw [launch, ← hx, atX_self] at h
  exact h

variable (a s) in
lemma landing_initial (hx : p.x = 1) : landing a s p = reference a p := by
  rw [landing, flight_pad a s hx]
  rfl

variable (a s) in
lemma gauge_initial (hx : p.x = 1) :
    gauge a s p = initialG (red p) (reference a p).x (backdrop s (reference a p)) := by
  rw [gauge, flight_pad a s hx]
  rfl

lemma flight_deriv (h : lives a s p) :
    HasDerivAt (fun x => flight a s (atX p x)) (push a s (p.x, flight a s p)) p.x :=
  (odeC_good _).hasDerivAt h

lemma flight_fst (h : lives a s p) : (flight a s p).1 = p := by
  let f (x) := (flight a s (atX p x)).1 - atX p x
  have hder (x) (hx : x ∈ uIcc 1 p.x) : HasDerivAt f 0 x := by
    have hl : lives a s (atX p x) := (odeC_good _).uIcc_life h hx
    rw [← sub_self dw]
    have hd : HasDerivAt (fun y => (flight a s (atX p y)).1) dw x :=
      (ContinuousLinearMap.fst ℝ Pt (Pt × M2)).hasFDerivAt.comp_hasDerivAt _ (flight_deriv hl)
    exact hd.sub (atX_deriv p x)
  have e := const_interval hder
  unfold f at e
  rw [atX_self, flight_start] at e
  exact sub_eq_zero.mp (e.trans (sub_self _))

end Flight

/-! ## Recipe and success conditions -/

section Recipe

/-- Resulting cylinder code field. -/
def crossed (a : V 3) (s : Raw) : CodeField :=
  transport (coded s) (landing a s) (gauge a s)

def recipe : SeamRecipe where
  collar a s := realize (crossed a s)
  transition a s := landing a s

variable (a : V 3) (s : Raw)

lemma coded_forms (p) : (coded s p).1 = encode p.x p.q (backdrop s p) := rfl

lemma collar_cyl (p) :
    cyl (recipe.collar a s) p = uncode p.x p.q (crossed a s p) :=
  cyl_realize _ _

lemma collar_conn (p) :
    backdrop (recipe.collar a s) p = decode p.x p.q (crossed a s p).1 := by
  rw [backdrop, collar_cyl]
  rfl

lemma collar_weyl (p) :
    (cyl (recipe.collar a s) p).psi = weigh p.x⁻¹ (crossed a s p).2 := by
  rw [collar_cyl]; rfl

lemma crossed_weyl (p) :
    let q := landing a s p
    (crossed a s p).2 = (ratio p q)⁻¹ ^ 2 •
      actW (gauge a s p) (weigh q.x (cyl s q).psi) := rfl

/-- Successful shot with margins. -/
structure Hit (a : V 3) (s : Raw) (p : Pt) : Prop where
  lit : Lit p
  lives : lives a s p
  t : |(landing a s p).t - p.t| < 1 / 4
  harbor : landing a s p ∈ harbor p
  norm : ‖gauge a s p‖ ≤ 4
  boost : p.x = 1 → 1 / 4 ≤ padBoost a s p

def Test (a : V 3) (s : Raw) (p : Pt) : Prop :=
  Hit a s p ∧ 0 < det p.x (backdrop (recipe.collar a s) p)

/-- Conditions for the exact construction. -/
structure Ready (A : ℝ) (a : V 3) (s : Raw) : Prop where
  aperture : 1 ≤ A
  past : Works (Wing.past.domain A) s
  past_det_regular {q : Pt} : Port A q → q.Regular → 1 / 2 ≤ det q.x (backdrop s q)
  test {p : Pt} : Runway A p → p.Regular → Test a s p

end Recipe

variable {A : ℝ} {a : V 3} {s : Raw} {p : Pt} {c : ℂ}

open Set AP.Bundle.Weight

lemma Hit.mem (h : Hit a s p) (hp : Runway A p) : Port A (landing a s p) :=
  hp.harbor_in h.harbor

lemma Hit.ref_mem (h : Hit a s p) (hp : Runway A p) (hx : p.x = 1) : Port A (reference a p) := by
  rw [← landing_initial a s hx]
  exact h.mem hp

lemma Hit.pos (h : Hit a s p) (hx : p.x = 1) : 0 < padBoost a s p :=
  lt_of_lt_of_le (by norm_num) (h.boost hx)

/-! ## Spin equivariance; extend success to all angles -/

lemma norm_matrix (g : M2) :
    ‖g‖ = max (max ‖g.a‖ ‖g.b‖) (max ‖g.c‖ ‖g.d‖) := rfl

lemma norm_twist {c : ℂ} (hc : c ≠ 0) (g) :
    ‖Weight.twist (rot c) g‖ = ‖g‖ := by
  have h : ‖rot c‖ = 1 := by simp [rot, norm_ne_zero_iff.mpr hc]
  rw [norm_matrix, norm_matrix]
  simp [Weight.twist, mat, M2.a, M2.b, M2.c, M2.d, h]

lemma regular_induct {U : Set Pt} (hv : ∀ q ∈ U, q.q ≠ 0)
    (hs : ∀ q ∈ U, ∀ c : ℂ, c ≠ 0 → swing c q ∈ U)
    {P : Pt → Prop}
    (h : ∀ p ∈ U, p.Regular → ∀ c : ℂ, c ≠ 0 → P (swing c p))
    (q) (hq : q ∈ U) : P q := by
  let c := (‖q.q‖ : ℂ)
  have hu := norm_ne_zero_iff.mpr (hv q hq)
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr hu
  have hn : ‖c‖ = ‖q.q‖ := by simp [c]
  let p := swing c⁻¹ q
  have hp : p.Regular := by
    change ‖c⁻¹ • q.q‖ ∈ Set.Icc _ _
    rw [norm_smul, norm_inv, hn, inv_mul_cancel₀ hu]
    constructor <;> norm_num
  have e : swing c p = q := Prod.ext rfl (smul_inv_smul₀ hc q.q)
  rw [← e]
  exact h p (hs q hq _ (inv_ne_zero hc)) hp c hc

lemma Strip.induct {U : Set Pt} (s : Strip U)
    {P : Pt → Prop}
    (h : ∀ p ∈ U, p.Regular → ∀ c : ℂ, c ≠ 0 → P (swing c p))
    (q) (hq : q ∈ U) : P q :=
  regular_induct (fun _ h => (s.valid h).u) (fun _ h _ => s.swing_mem h) h q hq

def bank (c : ℂ) : Vehicle →L[ℝ] Vehicle :=
  (swingL c).prodMap ((swingL c).prodMap (twistL (rot c)))

private lemma bank_apply (c v) :
    bank c v = (swing c v.1, swing c v.2.1, twist (rot c) v.2.2) := rfl

lemma Lit.turn (h : Lit p) (hc : c ≠ 0) : Lit (swing c p) :=
  ⟨h.x, smul_ne_zero hc h.q, h.red_pos, h.v⟩

attribute [local irreducible] push in
private lemma follows {v : ℝ → Vehicle}
    (h : (odeC (push a s)).Sol v (uIcc 1 p.x)) (he : v 1 = launch a s p) :
    lives a s p ∧ flight a s p = v p.x := by
  refine ⟨⟨v, h, he⟩, ?_⟩
  rw [flight, ← he]
  exact (odeC_good _).eq_of_sol isPreconnected_uIcc h left_mem_uIcc right_mem_uIcc

namespace Ready

variable (r : Ready A a s)
include r

lemma turns (hp : Port A p) (hc : c ≠ 0) :
    backdrop s (swing c p) = (backdrop s p).turn c := by
  unfold backdrop
  rw [cyl_turn hc (r.past.equiv _ hp.domain), State.turn_conn]

lemma past_det (hp : Port A p) : 1 / 2 ≤ det p.x (backdrop s p) := by
  refine regular_induct (U := port A) (P := fun q => 1 / 2 ≤ det q.x (backdrop s q))
    (fun _ => Port.q) (fun _ h _ => Port.turn h) ?_ p hp
  intro q hq hr c hc
  rw [r.turns hq hc, det_turn hc]
  exact r.past_det_regular hq hr

lemma det_ne (hp : Port A p) : det p.x (backdrop s p) ≠ 0 :=
  (lt_of_lt_of_le (by norm_num) (r.past_det hp)).ne'

lemma cd (hp : Port A p) : ContDiffAt ℝ ∞ (backdrop s) p := by
  have hc := contDiffAt_cyl (r.past.cd _ hp.domain).self_of_nhds
  unfold backdrop; ap_reg

lemma cd_push {v : ℝ × Vehicle}
    (hp : Lit v.2.1) (hq : Port A v.2.2.1) :
    ContDiffAt ℝ ∞ (push a s) v := by
  have hc := r.cd hq
  unfold push
  ap_reg
  · exact ⟨hp.red_pos.ne', hp.q⟩
  · exact hp.x.ne'
  · exact ⟨ratio_ne _ _, hq.valid, r.det_ne hq⟩

lemma boost_swing (hc : c ≠ 0) (h : Port A (reference a p)) :
    padBoost a s (swing c p) = padBoost a s p := by
  simp only [padBoost, ref_swing, r.turns h hc, boost_turn hc]
  rfl

lemma pad_swing (hc : c ≠ 0) (h : Port A (reference a p)) :
    pad a s (swing c p) = bank c (pad a s p) := by
  simp only [pad, ref_swing, r.turns h hc, initialG_turn hc]
  rfl

attribute [local irreducible] velocity in
lemma push_bank (hc : c ≠ 0) (v : Vehicle) (hv : Port A v.2.1) (x) :
    push a s (x, bank c v) = bank c (push a s (x, v)) := by
  simp only [push, bank_apply, r.turns hv hc, phaseAt_swing hc]
  have hw : swing c dw = dw := Prod.ext rfl (smul_zero c)
  refine Prod.mk.injEq .. |>.mpr ⟨hw.symm, ?_⟩
  exact velocity_swing _ hc hv.valid (r.det_ne hv) _ _ _

attribute [local irreducible] push

lemma swing_aux (hp : Runway A p) (along : ∀ {x}, x ∈ uIcc 1 p.x → Hit a s (atX p x))
    (hc : c ≠ 0) :
    Hit a s (swing c p) ∧
    landing a s (swing c p) = swing c (landing a s p) ∧
    gauge a s (swing c p) = twist (rot c) (gauge a s p) := by
  let v x := bank c (flight a s (atX p x))
  have he : v 1 = launch a s (swing c p) := by
    unfold v; rw [flight_start]
    exact (r.pad_swing hc ((along left_mem_uIcc).ref_mem
      (hp.atX_here left_mem_uIcc) rfl)).symm
  obtain ⟨hl, hf⟩ := follows (by
    intro x hx
    have h := along hx
    have hq := h.mem (hp.atX_here hx)
    have ht : Lit (flight a s (atX p x)).1 := by rw [flight_fst h.lives]; exact h.lit
    refine ⟨(r.cd_push (v := (x, v x)) (ht.turn hc) (hq.turn hc)).of_le (show 1 ≤ ∞ by simp), ?_⟩
    apply HasDerivAt.hasDerivWithinAt
    unfold v
    rw [r.push_bank hc _ hq x]
    exact (bank c).hasFDerivAt.comp_hasDerivAt _ (flight_deriv h.lives)) he
  have hq : landing a s (swing c p) = swing c (landing a s p) := by rw [landing, hf]; rfl
  have hg : gauge a s (swing c p) = twist (rot c) (gauge a s p) := by rw [gauge, hf]; rfl
  have h : Hit a s p := along right_mem_uIcc
  refine ⟨⟨h.lit.turn hc, hl, ?_, ?_, ?_, ?_⟩, hq, hg⟩
  · rw [hq]; exact h.t
  · rw [hq]; exact harbor_swing c h.harbor
  · rw [hg, norm_twist hc]; exact h.norm
  · intro hx
    rw [r.boost_swing hc (h.ref_mem hp hx)]
    exact h.boost hx

lemma hit (hp : Runway A p) : Hit a s p := by
  refine (runway_strip A).induct ?_ p hp
  intro q hq hr c hc
  exact (r.swing_aux hq (fun hx => (r.test (Runway.atX_here hq hx) hr).1) hc).1

/-! ## The gauge conditions -/

variable (hp : Runway A p)
include hp

lemma along {x} (hx : x ∈ uIcc 1 p.x) : Hit a s (atX p x) := r.hit (hp.atX_here hx)

lemma start : Hit a s (atX p 1) := r.along hp left_mem_uIcc

lemma mem : Port A (landing a s p) := (r.hit hp).mem hp

lemma cd_pad (hx : p.x = 1) : ContDiffAt ℝ ∞ (pad a s) p := by
  have h := r.hit hp
  have hq := h.ref_mem hp hx
  have hc := r.cd hq
  unfold pad
  ap_reg
  · exact h.lit
  · exact ⟨h.pos hx, h.lit.red_pos.ne', hq.valid.x, r.det_ne hq⟩

lemma cd_hit : ContDiffAt ℝ ∞ (push a s) (p.x, flight a s p) := by
  apply r.cd_push _ (r.mem hp)
  exact (flight_fst (r.hit hp).lives).symm ▸ (r.hit hp).lit

lemma cd_launch : ContDiffAt ℝ ∞ (launch a s) p := by
  have h := r.cd_pad (hp.atX_here left_mem_uIcc) rfl
  unfold launch
  ap_reg

attribute [local semireducible] flight in
lemma cd_flight : ContDiffAt ℝ ∞ (flight a s) p := by
  have hm := (odeC_good _).contDiffAt_flowMap (k := ∞) (r.hit hp).lives
    (by simp) (by simp) (fun _ hx => r.cd_hit (hp.atX_here hx))
  apply hm.comp p (f := fun q => (1, launch a s q, q.x))
  exact contDiffAt_const.prodMk ((r.cd_launch hp).prodMk (by ap_reg))

lemma cd_landing : ContDiffAt ℝ ∞ (landing a s) p := (r.cd_flight hp).snd.fst

lemma cd_gauge : ContDiffAt ℝ ∞ (gauge a s) p := (r.cd_flight hp).snd.snd

open ContinuousLinearMap in
lemma determinant : (gauge a s p).det = 1 := by
  let L : Vehicle →L[ℝ] M2 := (snd ℝ Pt M2).comp (snd ..)
  let g (x) := gauge a s (atX p x)
  have hd (x) (hx : x ∈ uIcc 1 p.x) :
      HasDerivAt (fun y => (g y).det) 0 x := by
    have h := r.along hp hx
    have hq := (h.mem (hp.atX_here hx)).valid
    let v := flight a s (atX p x)
    have hd : HasDerivAt g (push a s (x, v)).2.2 x :=
      L.hasFDerivAt.comp_hasDerivAt _ (flight_deriv h.lives)
    have hz : fderiv ℝ M2.det (g x) (push a s (x, v)).2.2 = 0 := by
      simp only [push]
      exact velocity_det _ _ hq.u _ _ _ _
    rw [← hz]
    exact (M2.contDiff_det.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt _ hd
  have e := const_interval hd
  calc
    (gauge a s p).det = (gauge a s (atX p 1)).det := e
    _ = 1 := by
      rw [gauge_initial a s rfl]
      exact det_gauss ((r.start hp).pos rfl) _

lemma radial_deriv :
    let q := landing a s p
    (fderiv ℝ (landing a s) p dw, fderiv ℝ (gauge a s) p dw) =
      velocity (ratio p q) q.x q.q (backdrop s q) (gauge a s p) (phaseAt a p) 0 (radialN p.x) := by
  have hd₁ := ((r.cd_landing hp).differentiableAt (by simp)).hasFDerivAt
  have hd₂ := ((r.cd_gauge hp).differentiableAt (by simp)).hasFDerivAt
  have hd : HasFDerivAt _ _ (atX p p.x) := hd₁.prodMk hd₂
  have he : HasDerivAt (fun x => (flight a s (atX p x)).2)
      (fderiv ℝ (landing a s) p dw, fderiv ℝ (gauge a s) p dw) p.x :=
    hd.comp_hasDerivAt (f := atX p) p.x (atX_deriv p p.x)
  have he' : HasDerivAt (fun x => (flight a s (atX p x)).2)
      (push a s (p.x, flight a s p)).2 p.x :=
    (ContinuousLinearMap.snd ℝ Pt (Pt × M2)).hasFDerivAt.comp_hasDerivAt _
      (flight_deriv (r.hit hp).lives)
  simp only [push, flight_fst (r.hit hp).lives] at he'
  exact he.unique he'

lemma radial :
    (crossed a s p).1.1 dw = 0 ∧ (crossed a s p).1.2 dw = radialN p.x := by
  have hq := r.mem hp
  rw [crossed, transport_A, transport_N, coded_forms]
  exact velocity_right (ratio_ne _ _) hq.valid (r.det_ne hq)
    (r.determinant hp) (star_radialN _) (r.radial_deriv hp)

lemma tangent (hx : p.x = 1) (d : Pt) (hd : d.x = 0) :
    fderiv ℝ (landing a s) p d = fderiv ℝ (reference a) p d := by
  let k (t : ℝ) := t • d + p
  have he : landing a s ∘ k = reference a ∘ k := by
    funext t
    have hk : (k t).x = 1 := by
      change t • d.x + p.x = 1
      rw [hd, hx, smul_zero, zero_add]
    exact landing_initial _ _ hk
  have hz : k 0 = p := by simp [k]
  have hk : HasDerivAt k d 0 := by
    simpa only [one_smul] using! (((hasDerivAt_id' (0 : ℝ)).smul_const d).add_const p)
  have hd' := ((r.cd_landing hp).differentiableAt (by simp)).hasFDerivAt
  have hd'' := ((r.hit hp).lit.diff_ref a).hasFDerivAt
  rw [← hz] at hd' hd'' ⊢
  have h := hd'.comp_hasDerivAt _ hk
  rw [he] at h
  exact h.unique (hd''.comp_hasDerivAt _ hk)

lemma initial (hx : p.x = 1) (d : Pt) (hd : d.x = 0) :
    ((crossed a s p).1.2 d).a = d.t := by
  have h := r.hit hp
  have hq := h.ref_mem hp hx
  have hr : refR p = (reference a p).x := by rw [ref_x, hx, mul_one]
  rw [crossed, transport_N, gauge_initial a s hx, landing_initial a s hx, r.tangent hp hx d hd,
    coded_forms, h.lit.ratio_ref, hr]
  obtain ⟨ht, he⟩ := h.lit.initial_tangent hx a d hd
  exact initialG_top hq.valid.x (r.det_ne hq) (h.pos hx) _ _ _ ht he

omit hp

lemma shoot : Shoot (runway A) (coded s) (landing a s) (gauge a s) where
  toStrip := runway_strip A
  past h := onShell_of_works r.past (r.mem h).domain (r.mem h).valid
  cdφ := r.cd_landing
  cdG := r.cd_gauge
  det := r.determinant
  turnφ h hc := (r.swing_aux h (r.along h) hc).2.1
  turnG h hc := (r.swing_aux h (r.along h) hc).2.2
  radialA h := (r.radial h).1
  radialN h := (r.radial h).2
  initial := r.initial

/-! ## Exact solution and identification -/

lemma region : Region (runway A) (crossed a s) := r.shoot.region

lemma future :
    Works (Wing.future.band A) (recipe.collar a s) := by
  apply r.region.works (fun _ h => runway_of_band h)
  intro q hq
  refine (runway_strip A).induct
    (P := fun z => 0 < det z.x (decode z.x z.q (crossed a s z).1)) ?_ q (runway_of_band hq)
  intro z h hr c hc
  change 0 < det z.x (decode z.x (c • z.q) _)
  rw [r.region.det_swing h hc, ← collar_conn]
  exact (r.test h hr).2

lemma ok {K : Crit} (h : K.Good) :
    Seed.Ok .future A (recipe.seed a s K) :=
  ⟨r.future, h, fun he => by cases he⟩

lemma seam [PhysicalAPI] {s' : Raw}
    (he : ∀ p, Wing.future.band A p → s' p.ap = recipe.collar a s p.ap)
    (hp : Wing.future.band A p) :
    SeamAt s s' (recipe.transition a s) p := by
  have hu := runway_of_band hp
  have h := r.hit hu
  have j := r.shoot
  have hq : Port A (recipe.transition a s p) := r.mem hu
  exact ⟨j.cdφ hu, fun _ => j.turnφ hu, hq.q, hq.x, h.t,
    j.metric hu (hu.port_here.aperture r.aperture) (hq.aperture r.aperture)
      (fun _ hc => he _ (swing_band hp hc))⟩

end Ready

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Seam
