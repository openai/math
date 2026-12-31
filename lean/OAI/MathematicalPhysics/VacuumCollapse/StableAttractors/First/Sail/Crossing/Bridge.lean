module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FloatPath
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthPoleLines
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFTC
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcMoves
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Linear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Cv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonCompare
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CvJet
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.SixthHorizonLinear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthScreen

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Sail.Crossing

set_option autoImplicit false

open Set Function Ray Cyl Filter Topology FloatPath
open scoped Accelerate FastAdditive

/-!
# A comparison criterion

We formulate tests of approximation by corrected ray dynamics, relating two cylinder
metrics: macro and actual. Then prove compactness along sequences with vanishing tolerance,
when the macro metrics converge up through second derivatives. Trajectories and first
variations converge, giving `WeakCmp` relative to that limit geometry; similarly for the
spin comparison.

See `Rides` for verification by averaging, `Compare` for geometric transfer.
-/

/-! ## The certificate
-/

@[expose] public section

abbrev Phase3 := Phase 3

/-- Specifies a trajectory in projective phase space (ambient coordinates). -/
structure Leg where
  a : ℝ
  b : ℝ
  z : Phase3

def Leg.J (l : Leg) := uIcc l.a l.b

/-- Compact test set. -/
def disc : Set Phase3 := {z | Ray.freq z = 1 ∧ z.1 ∈ ball 1}

def Regular (g : GField) := ∀ x ∈ tube 1, TemporalAt 2 g x

/-- We test all segments staying in the tube. -/
structure Valid (g : GField) (l : Leg) : Prop where
  unit : Ray.freq l.z = 1
  seg : Segment g l.a l.b l.z (tube 1)

def route (g : GField) (l : Leg) (r : ℝ) := dflow g l.a r l.z

def logF (g : GField) (l : Leg) (r : ℝ) := Real.log (factor g l.a r l.z)

def turn (g : GField) (l : Leg) (r : ℝ) := spinInc g l.a r l.z

def north (g : GField) (l : Leg) := ∀ r ∈ l.J, (route g l r).2 0 ≤ -0.8

def corrected (g : GField) (c : Corr) (l : Leg) (r : ℝ) :=
  Corr.act c (r, route g l r)

/-- First variation with end time fixed. -/
def vary (g : GField) (l : Leg) (w : ℝ × Phase3) (r : ℝ) :=
  dflowVar g l.a r l.z w.1 0 w.2

/-- Same in corrected coordinates. -/
def tangent (g : GField) (c : Corr) (l : Leg) (w : ℝ × Phase3) (r : ℝ) :=
  fderiv ℝ (Corr.act c) (r, route g l r) (0, vary g l w r)

/-- Corrected velocity. -/
def pushed (g : GField) (c : Corr) (r : ℝ) (z : Phase3) :=
  fderiv ℝ (Corr.act c) (r, z) (1, drhs g r z)

def lin (g : GField) (r : ℝ) (z v : Phase3) :=
  fderiv ℝ (uncurry (drhs g)) (r, z) (0, v)

/-- Path tests in a mean-value formulation (`Floats`).

* Log redshift and spin angle solve the macro equations approximately
  along the raw path. Spin test conditional on staying in a suitable chart.
* Normalized corrected variation solves the linearized macro equation
  approximately along the corrected path.
-/
@[mk_iff] structure Test (m g : GField) (c : Corr) (l : Leg) (ε : ℝ) : Prop where
  redshift : Floats l.J (logF g l) (fun r => rate m r (route g l r)) ε
  spin : north g l → Floats l.J (turn g l) (fun r => spin m r (route g l r)) ε
  linear (w : ℝ × Phase3) (small : ∀ r ∈ l.J, ‖tangent g c l w r‖ ≤ 1) :
    Floats l.J (tangent g c l w)
      (fun r => lin m r (corrected g c l r) (tangent g c l w r)) ε

/-- Pointwise tests on corrected coordinates, including vertical derivative
and instantaneous pushed-velocity error. -/
@[mk_iff] structure Sounding (m g : GField) (c : Corr) (B r : ℝ) (z : Phase3) : Prop where
  pos : dist (Corr.act c (r, z)) z ≤ B⁻¹
  push : dist (pushed g c r z) (drhs m r (Corr.act c (r, z))) ≤ B⁻¹
  vertical : ∀ v : X 3, ‖v‖ ≤ B →
    dist (fderiv ℝ (Corr.act c) (r, z) (0, 0, v)) (fderiv ℝ dir z (0, v)) ≤ B⁻¹

/-- On one cylinder, m is macro and g the actual geometry. Pointwise and
pathwise tests with error 1/B. Path tests for durations ≤B. -/
@[mk_iff] structure Sails (m g : GField) (c : Corr) (B : ℝ) : Prop where
  reg : Regular m
  corr : Corr.Regular 2 c
  val : ∀ x ∈ tube 1, dist (g x) (m x) ≤ B⁻¹
  point (r : ℝ) : ∀ z ∈ disc, Sounding m g c B r z
  test (l : Leg) : Valid g l → |l.b - l.a| ≤ B → Test m g c l B⁻¹

/-- Bridge actual geometries to a limit geometry G.

B → ∞, `Sails` holds, and macro metrics converge (centered at times o).
Conclusions: `Bridge.weak` and `Bridge.spin`.
-/
structure Bridge (m g : ℋ GField) (c : ℋ Corr) (B o : ℋ ℝ) (G : GField) : Prop where
  large : Tendsto @B curU atTop
  sails : Ev (Sails m g c B)
  limit : Regular G
  met : MetCmp 2 m o G

end

/-! ## Identification for an affine ODE

Use path compactness on moving intervals (`Calc.Floats`). In the case of
an affine limiting ODE we can identify the path by uniqueness.
-/

section

variable {s t o : ℋ ℝ} {a b : ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
variable {y f : ℋ (ℝ → E)} {ε : ℋ ℝ} {Y : ℝ → E}

-- Initial data converge; RHS bounded, passing to the affine RHS
-- D + A (Z - Y) in any limit with position Z.

lemma identify (h : Window s t o a b) (he : Cv ε 0)
    (hf : Ev (Floats (uIcc s t) y f ε))
    (hf' : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) → ∃ v, Cv (f r) v)
    (ha : Cv (y s) (Y a))
    {A : ℝ → E →L[ℝ] E} (c : Ode.Coeff A a b) {D : ℝ → E}
    (d : ∀ x ∈ uIcc a b, HasDerivWithinAt Y (D x) (uIcc a b) x)
    (hd : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) → ∀ x ∈ uIcc a b, Cv (r - o) x →
      ∀ z, Cv (y r) z → Cv (f r) (D x + A x (z - Y x))) :
    FollowsHere s t o a b y Y := by
  obtain ⟨Z, hZ⟩ := h.compact he hf hf' ⟨_, ha⟩
  have start : Z a = Y a := tendsto_nhds_unique
    (hZ (.all left_mem_uIcc) left_mem_uIcc h.a) ha
  have lin (x) (hx : x ∈ uIcc a b) :
      HasDerivWithinAt (Z-Y) (A x (Z x - Y x)) (uIcc a b) x := by
    have hz := h.deriv he hf hZ hx (fun r hr cr => hd r hr x hx cr _ (hZ hr hx cr))
    simpa using hz.sub (d x hx)
  intro r hr x hx cr
  have sub := uIcc_subset_uIcc left_mem_uIcc hx
  have eq := (c.mono left_mem_uIcc hx).eq_prop_apply (f := Z-Y)
    (fun x hx => (lin x (sub hx)).mono sub)
  have : Z x = Y x := sub_eq_zero.mp (by simpa [start] using eq)
  rw [← this]
  exact hZ hr hx cr

lemma primitive_limit (h : Window s t o a b) (he : Cv ε 0)
    (hf : Ev (Floats (uIcc s t) y f ε)) (ha : Cv (y s) (Y a))
    {D : ℝ → E} (d : ∀ x ∈ uIcc a b, HasDerivWithinAt Y (D x) (uIcc a b) x)
    (hd : FollowsHere s t o a b f D) :
    FollowsHere s t o a b y Y := by
  refine identify h he hf ?_ ha (A := fun _ => 0) (fun _ _ => contDiffAt_const) d ?_
  · intro r hr
    obtain ⟨x, hx, cr⟩ := h.extract hr
    exact ⟨_, hd hr hx cr⟩
  · intro r hr x hx cr z _
    simpa using hd hr hx cr

end

/-! ## Identities along one segment -/

section

lemma compact_disc : IsCompact disc := by
  have eq : disc = (ball 1) ×ˢ (shell 3) := ext fun _ => and_comm
  rw [eq]
  exact (ball_compact _).prod (isCompact_shell 3)

variable {g : GField} {c : Corr} {l : Leg} {r : ℝ} {z : Phase3}

public lemma disc_ne (h : z ∈ disc) : z.2 ≠ 0 := ne_of_freq_eq h.1
public lemma disc_mem (h : z ∈ disc) : event r z ∈ tube 1 := tube_mem_cons.mpr h.2

public lemma disc_act (h : z ∈ disc) (hc : Corr.Regular 2 c) :
    Corr.act c (r, z) ∈ disc := ⟨hc.freq_eq r h.2 (disc_ne h), h.2⟩

lemma Regular.good (h : Regular g) (hz : z ∈ disc) :
    Ray.Good g 0 r z := good_null.mpr ⟨h _ (disc_mem hz), disc_ne hz⟩

namespace Valid
open Extensions
variable (h : Valid g l)
include h

lemma flows (hr : r ∈ l.J) : Flows g 0 l.a r l.z := h.seg.flows.mono hr

lemma route_a : route g l l.a = l.z := dflow_self.trans (dir_of_freq h.unit)

public lemma route_mem (hr : r ∈ l.J) : route g l r ∈ disc :=
  ⟨(h.flows hr).freq_dflow, tube_mem_cons.mp (h.seg.stays _ hr)⟩

lemma start_mem : l.z ∈ disc := h.route_a ▸ (h.route_mem left_mem_uIcc)

public lemma route_deriv (hr : r ∈ l.J) :
    HasDerivAt (route g l) (drhs g r (route g l r)) r := (h.flows hr).deriv_dflow

lemma log_a : logF g l l.a = 0 := by
  rw [logF, factor_self (disc_ne h.start_mem), Real.log_one]

public lemma log_deriv (hr : r ∈ l.J) :
    HasDerivAt (logF g l) (rate g r (route g l r)) r := (h.flows hr).deriv_logFactor

public lemma field (hr : r ∈ l.J) : CAt 1 (uncurry (drhs g)) (r, route g l r) :=
  drhs_reg (k := 1) (good_null.mp (h.flows hr).dgood).1 (disc_ne (h.route_mem hr))

public lemma vary_deriv (w : ℝ × Phase3) (hr : r ∈ l.J) :
    HasDerivAt (vary g l w) (lin g r (route g l r) (vary g l w r)) r :=
  (h.flows hr).derd_dflow (w.1, 0, w.2)

public lemma vary_proj (w : ℝ × Phase3) (hr : r ∈ l.J) :
    fderiv ℝ dir (route g l r) (vary g l w r) = vary g l w r :=
  fderiv_dir_of_tangent (h.route_mem hr).1 ((h.flows hr).dflowVar_tangent ..)

public lemma turn_deriv (n : north g l) (hr : r ∈ l.J) :
    HasDerivWithinAt (turn g l) (spin g r (route g l r)) l.J r := by
  have c : ContinuousOn (fun t => spin g t (route g l t)) l.J := by
    intro t ht
    have tg := (good_null.mp (h.flows ht).dgood).1
    have np : (route g l t).2 0 ≠ 0 := ((n t ht).trans_lt (by norm_num)).ne
    have k := spin_cAt (k := 1) tg.smooth tg.eventually_temporal.self_of_nhds np
    exact (k.continuousAt.comp (f := fun x => (x, route g l x))
      (continuousAt_id.prodMk (h.route_deriv ht).continuousAt)).continuousWithinAt
  exact c.integral_hasDerivWithinAt ordConnected_uIcc left_mem_uIcc hr

-- Add back end-time variation; in particular, understand initial data
-- via the diagonal identity.

lemma split_end (w : ℝ × Phase3) (b : ℝ) (hr : r ∈ l.J) :
    dflowVar g l.a r l.z w.1 b w.2 =
      vary g l w r + b • drhs g r (route g l r) := by
  have dt : dflowVar g l.a r l.z 0 b 0 = b • drhs g r (route g l r) := by
    have t := Moves.id r b
    have start := (Moves.const r b l.a).pair (t.pair (Moves.const r b l.z))
    have seg := start.trans (.of_diff ((h.flows hr).dreg.diff le_rfl))
    exact seg.eq (t.deriv (h.route_deriv hr)) .rfl
  rw [← dt]
  unfold vary dflowVar
  rw [← map_add]
  congr 1
  simp

lemma diagonal (w : ℝ × Phase3) :
    dflowVar g l.a l.a l.z w.1 w.1 w.2 = fderiv ℝ dir l.z w.2 := by
  have i := Moves.id (l.a, l.z) w
  have seg := (i.fst.pair i).trans (.of_diff ((h.flows left_mem_uIcc).dreg.diff le_rfl))
  have start := i.snd.trans (.of_diff (diff_dir (disc_ne h.start_mem)))
  exact seg.eq start (.of_forall fun _ => dflow_self)

lemma vary_a (w : ℝ × Phase3) :
    vary g l w l.a = fderiv ℝ dir l.z w.2 - w.1 • drhs g l.a l.z := by
  rw [eq_sub_iff_add_eq, ← h.diagonal w, h.split_end _ _ left_mem_uIcc, h.route_a]

lemma corrected_split (w : ℝ × Phase3) (b : ℝ) (hr : r ∈ l.J) :
    fderiv ℝ (Corr.act c) (r, route g l r) (b, dflowVar g l.a r l.z w.1 b w.2) =
      tangent g c l w r + b • pushed g c r (route g l r) := by
  rw [h.split_end w b hr, tangent, pushed, ← map_smul, ← map_add]
  congr 1
  simp

variable (hc : Corr.Regular 2 c)
include hc

lemma tangent_a (w : ℝ × Phase3) :
    tangent g c l w l.a = fderiv ℝ (Corr.act c) (l.a, l.z) w - w.1 • pushed g c l.a l.z := by
  have d := h.corrected_split (c := c) w w.1 left_mem_uIcc
  rw [h.diagonal, h.route_a] at d
  rw [eq_sub_iff_add_eq, ← d]
  have := (hc.of_le (by decide : (1 : ℕ∞) ≤ 2)).diff_dir
    l.a h.start_mem.2 (disc_ne h.start_mem) w.1 w.2
  rwa [dir_of_freq h.unit] at this

public lemma act_reg (hr : r ∈ l.J) : CAt 2 (Corr.act c) (r, route g l r) :=
  hc.reg r (h.route_mem hr).2 (disc_ne (h.route_mem hr))

lemma corrected_deriv (hr : r ∈ l.J) :
    HasDerivAt (corrected g c l) (pushed g c r (route g l r)) r :=
  ((h.act_reg hc hr).diff (by decide)).hasFDerivAt.comp_hasDerivAt r
    (f := fun r => (r, route g l r)) ((hasDerivAt_id r).prodMk (h.route_deriv hr))

lemma tangent_cont (w : ℝ × Phase3) : ContinuousOn (tangent g c l w) l.J := by
  intro t ht
  have d := (h.act_reg hc ht).continuousAt_fderiv (by simp)
  have x := continuousAt_id.prodMk (h.route_deriv ht).continuousAt
  have y := (continuousAt_const (y := (0 : ℝ))).prodMk (h.vary_deriv w ht).continuousAt
  exact ((d.comp (f := fun t => (t, route g l t)) x).clm_apply y).continuousWithinAt

end Valid

lemma vary_smul (s : ℝ) (w : ℝ × Phase3) : vary g l (s • w) r = s • vary g l w r := by
  simp only [vary, dflowVar, ← map_smul, Prod.smul_mk, smul_zero, Prod.smul_fst, Prod.smul_snd]

public lemma tangent_smul (s : ℝ) (w : ℝ × Phase3) :
    tangent g c l (s • w) r = s • tangent g c l w r := by
  simp only [tangent, vary_smul, ← map_smul, Prod.smul_mk, smul_zero]

end

/-! ## Coefficient convergence -/

variable {m g : ℋ GField} {c : ℋ Corr} {B o : ℋ ℝ} {G : GField}

namespace Bridge

variable (h : Bridge m g c B o G)
include h

lemma zero : Cv B⁻¹ 0 := tendsto_inv_atTop_zero.comp h.large

lemma room {f : ℋ ℝ} {y : ℝ} (hf : Cv f y) : Ev (f ≤ B) := by
  evt [hf.ev (ge_mem_nhds (lt_add_one y)), h.large.eventually (eventually_ge_atTop (y + 1))]
    with h₁ h₂
  exact le_trans h₁ h₂

lemma close {E : Type} [MetricSpace E] {x y : ℋ E} {z : E}
    (d : Ev (dist x y ≤ B⁻¹)) : Cv x z ↔ Cv y z := by
  have t := squeeze_zero' (by evt []; exact dist_nonneg) d h.zero
  exact ⟨fun hx => hx.congr_dist t, fun hy => hy.congr_dist (t.congr fun _ => dist_comm ..)⟩

variable {r : ℋ ℝ} {t : ℝ} {z : ℋ Phase3} {Z : Phase3}

lemma pos (hz : Ev (z ∈ disc)) :
    Cv (Corr.act c (r, z)) Z ↔ Cv z Z :=
  h.close (by evt [h.sails, hz] with s hz; exact (s.point _ _ hz).pos)

lemma dynamics (hr : Cv (r - o) t) (hz : Cv z Z) (hd : Ev (z ∈ disc)) :
    CvJet 1 (uncurry (drhs m)) (r, z) (uncurry (drhs G)) (t, Z) ∧
    Cv (rate m r z) (rate G t Z) := by
  have ne := hz.mem_closed compact_disc.isClosed hd
  have metric := h.met hr hz.fst_nhds (hd.mono fun d => d.2)
  have rhs := cvJet_rhs (k := 1)
    (by evt [h.sails, hd] with s d; exact s.reg.good d) (h.limit.good ne)
    hz.snd_nhds metric (.const (a₀ := 0) cv_const)
  have zjet : CvJet 1 Prod.snd (r, z) Prod.snd (t, Z) := by
    have : Cv ((r, z) - (o, 0)) (t, Z) := by simpa using hr.prodMk_nhds hz
    simpa only [Prod.snd_sub, sub_zero] using (CvJet.sub_id (k := 1) this).snd
  let f (p : Phase3 × Phase3) := (p.1.2 ⬝ᵥ p.2.2) / Ray.freq p.1 ^ 2
  have df (v : Phase3) : CAt 1 f (Z, v) := by
    have nz := disc_ne ne
    have nz' := pow_ne_zero 2 (len_ne_zero.mpr nz)
    unfold CAt f Ray.freq
    fun_prop
  have rate := (zjet.prodMk rhs).smooth (df _)
  exact ⟨rhs.sub (rate.smul ((CvJet.const (a₀ := (0 : X 3)) cv_const).prodMk zjet.snd)), rate.val⟩

lemma push (hr : Cv (r - o) t) (hz : Cv z Z) (hd : Ev (z ∈ disc)) :
    Cv (pushed g c r z) (drhs G t Z) := by
  have dyn := h.dynamics hr ((h.pos (r := r) hd).mpr hz)
    (by evt [h.sails, hd] with s d; exact disc_act d s.corr)
  exact (h.close (by evt [h.sails, hd] with s d; exact (s.point _ _ d).push)).mpr dyn.1.val

lemma linear (hr : Cv (r - o) t) (hz : Cv z Z) (hd : Ev (z ∈ disc))
    {v : ℋ Phase3} {V} (hv : Cv v V) :
    Cv (lin m r z v) (lin G t Z V) :=
  Cv.clm_apply ((h.dynamics hr hz hd).1.fderiv_cv le_rfl) (cv_const.prodMk_nhds hv)

lemma spin_cv (hr : Cv (r - o) t) (hz : Cv z Z) (hd : Ev (z ∈ disc))
    (hne : Z.2 0 ≠ 0) : Cv (spin m r z) (spin G t Z) := by
  have ne := hz.mem_closed compact_disc.isClosed hd
  have dg := h.limit _ (disc_mem (r := t) ne)
  have eq (g : GField) (t : ℝ) (z : Phase3) (rg : Regular g) (ne : z ∈ disc) :
      spin g t z = spinTape (tape 1 g (event t z)) z.2 := by
    have d := rg _ (disc_mem (r := t) ne)
    exact spin_eq_tape
      (HamOK.temporal d.eventually_temporal.self_of_nhds (disc_ne ne))
      (d.smooth.lower (by decide))
  have metric := h.met hr hz.fst_nhds (hd.mono fun d => d.2)
  have ct : Cv (tape 1 m (event r z)) (tape 1 G (event t Z)) :=
    tendsto_pi_nhds.mpr fun w => metric.cv w.val (by exact_mod_cast w.property.trans (by decide))
  rw [eq G t Z h.limit ne]
  refine Cv.congr_ev (Cv.post (ct.prodMk_nhds hz.snd_nhds)
    (spinTape_cAt (J := tape 1 G (event t Z)) dg.eventually_temporal.self_of_nhds hne).continuousAt) ?_
  evt [h.sails, hd] with s d
  exact (eq _ _ _ s.reg d).symm

end Bridge

/-! ## Passage to the limit along one leg

In a `Bridge` with center o, leg l starts at convergent initial data and has
convergent relative times. Limit metric G, limit leg L. We have compactness by
the finite tests; first show convergence of paths and the redshift and spin scalar
primitives. Then tangents, removing a bound assumption by rescaling.
-/

structure Pass (m g : ℋ GField) (c : ℋ Corr) (B o : ℋ ℝ) (G : GField)
    (l : ℋ Leg) (L : Leg) : Prop extends Bridge m g c B o G, Window l.a l.b o L.a L.b where
  valid : Ev (Valid g l)
  start : Cv l.z L.z

namespace Pass

variable {l : ℋ Leg} {L : Leg} {r : ℋ ℝ} {t : ℝ}
variable (h : Pass m g c B o G l L)
include h

lemma test : Ev (Test m g c l B⁻¹) := by
  evt [h.sails, h.valid, h.room (Window.sub_cv h.b h.a).abs] with s v k
  exact s.test l v k

lemma mem (hr : Ev (r ∈ l.J)) : Ev (route g l r ∈ disc) := by
  evt [h.valid, hr] with v hr
  exact v.route_mem hr

lemma cmem (hr : Ev (r ∈ l.J)) : Ev (corrected g c l r ∈ disc) := by
  evt [h.sails, h.mem hr] with s d
  exact disc_act d s.corr

lemma position :
    Valid G L ∧ FollowsHere l.a l.b o L.a L.b (corrected g c l) (route G L) := by
  have ha : Cv (corrected g c l l.a) L.z :=
    (h.pos (h.mem (.all left_mem_uIcc))).mpr
      (h.start.congr_ev (h.valid.mono fun v => v.route_a.symm))
  have test : Ev (Floats l.J (corrected g c l) (fun t => pushed g c t (route g l t)) 0) := by
    evt [h.valid, h.sails] with v s
    exact .of_deriv fun _ hr => (v.corrected_deriv s.corr hr).hasDerivWithinAt
  obtain ⟨Y, hy⟩ := h.compact cv_const test (by
    intro r hr
    obtain ⟨t, -, ct⟩ := h.extract hr
    obtain ⟨_, -, cz⟩ := exists_cv_mem compact_disc (h.mem hr)
    exact ⟨_, h.push ct cz (h.mem hr)⟩) ⟨_, ha⟩
  have init : Y L.a = L.z := tendsto_nhds_unique
    (hy (.all left_mem_uIcc) left_mem_uIcc h.a) ha
  have stays {t} (ht : t ∈ L.J) : Y t ∈ disc := by
    obtain ⟨r, hr, ct⟩ := h.pull ht
    exact (hy hr ht ct).mem_closed compact_disc.isClosed (h.cmem hr)
  have deriv {t} (ht : t ∈ L.J) : HasDerivWithinAt Y (drhs G t (Y t)) L.J t :=
    h.deriv cv_const test hy ht
      (fun _ hr ct => h.push ct ((h.pos (h.mem hr)).mp (hy hr ht ct)) (h.mem hr))
  have eq {t} (ht : t ∈ L.J) : Flows G 0 L.a t L.z ∧ dflow G L.a t L.z = Y t := by
    have s := uIcc_subset_uIcc left_mem_uIcc ht
    rw [← init]
    exact dflow_eq (fun _ hr => h.limit.good (stays (s hr)))
      (fun _ hr => (deriv (s hr)).mono s) (stays left_mem_uIcc).1
  refine ⟨⟨?_, (eq right_mem_uIcc).1, ?_⟩, ?_⟩
  · exact init ▸ (stays left_mem_uIcc).1
  · intro t ht
    change event t (dflow G L.a t L.z) ∈ tube 1
    rw [(eq ht).2]
    exact disc_mem (stays ht)
  · intro r hr t ht cr
    rw [route, (eq ht).2]
    exact hy hr ht cr

lemma route_cv : FollowsHere l.a l.b o L.a L.b (route g l) (route G L) :=
  fun _ hr _ ht cr => (h.pos (h.mem hr)).mp (h.position.2 hr ht cr)

lemma redshift : Cv (factor g l.a l.b l.z) (factor G L.a L.b L.z) := by
  have endlog : FollowsHere l.a l.b o L.a L.b (logF g l) (logF G L) := by
    refine primitive_limit h.toWindow h.zero (h.test.mono fun t => t.redshift) ?_
      (fun _ ht => (h.position.1.log_deriv ht).hasDerivWithinAt) ?_
    · rw [h.position.1.log_a]
      exact cv_const.congr_ev (h.valid.mono fun v => v.log_a.symm)
    · intro r hr t ht cr
      exact (h.dynamics cr (h.route_cv hr ht cr) (h.mem hr)).2
  have cv := endlog (.all right_mem_uIcc) right_mem_uIcc h.b
  rw [← Real.exp_log h.position.1.seg.flows.factor_pos]
  exact Cv.congr_ev (cv.post Real.continuous_exp.continuousAt)
    (h.valid.mono fun v => Real.exp_log v.seg.flows.factor_pos)

lemma turn_cv (n : ∀ t ∈ L.J, (route G L t).2 0 < -0.9) :
    FollowsHere l.a l.b o L.a L.b (turn g l) (turn G L) := by
  have northL : north G L := fun t ht => (n t ht).le.trans (by norm_num)
  have northEv : Ev (north g l) := by
    refine Ev.forall_imp.mpr fun r hr => ?_
    obtain ⟨t, ht, cr⟩ := h.extract hr
    exact Cv.ev (tendsto_pi_nhds.mp (h.route_cv hr ht cr).snd_nhds 0)
      (ge_mem_nhds ((n t ht).trans (by norm_num)))
  refine primitive_limit h.toWindow h.zero (f := fun r => spin m r (route g l r)) ?_ ?_
    (fun _ ht => h.position.1.turn_deriv northL ht) ?_
  · evt [h.test, northEv] with test ne
    exact test.spin ne
  · simp [turn, spinInc]
  · intro r hr t ht cr
    exact h.spin_cv cr (h.route_cv hr ht cr) (h.mem hr) ((n t ht).trans (by norm_num)).ne

variable {w : ℋ (ℝ × Phase3)} {W : ℝ × Phase3}

lemma bounded_line (small : Ev (∀ r ∈ l.J, ‖tangent g c l w r‖ ≤ 1))
    (ha : Cv (tangent g c l w l.a) (vary G L W L.a)) :
    FollowsHere l.a l.b o L.a L.b (tangent g c l w) (vary G L W) := by
  let A (t : ℝ) := (fderiv ℝ (uncurry (drhs G)) (t, route G L t)).comp
    (ContinuousLinearMap.inr ℝ ℝ Phase3)
  have coe (t : ℝ) (v : Phase3) : A t v = lin G t (route G L t) v := rfl
  have ca : Ode.Coeff A L.a L.b := by
    intro t ht
    have cr : CAt 1 (route G L) t :=
      (h.position.1.flows ht).dreg.comp t (f := fun t => (L.a, t, L.z)) (by fun_prop)
    have cp : CAt 0 (fun t => (t, route G L t)) t :=
      contDiffAt_id.prodMk (cr.lower bot_le)
    have cf := (h.position.1.field ht).fderiv_right (m := 0) le_rfl
    exact (cf.comp t cp).clm_comp contDiffAt_const
  refine identify h.toWindow h.zero
    (f := fun r => lin m r (corrected g c l r) (tangent g c l w r))
    ?_ ?_ ha ca (fun _ ht => (h.position.1.vary_deriv W ht).hasDerivWithinAt) ?_
  · evt [h.test, small] with tst sm
    exact tst.linear w sm
  · intro r hr
    obtain ⟨t, ht, cr⟩ := h.extract hr
    have : Ev (tangent g c l w r ∈ Metric.closedBall 0 1) := by
      evt [small, hr]
      simpa using small r hr
    obtain ⟨z, -, cz⟩ := exists_cv_mem (isCompact_closedBall ..) this
    exact ⟨_, h.linear cr (h.position.2 hr ht cr) (h.cmem hr) cz⟩
  · intro r hr t ht cr z cz
    rw [← coe, map_sub, add_sub_cancel]
    exact h.linear cr (h.position.2 hr ht cr) (h.cmem hr) cz

/-- Remove `bounded_line`'s extra hypothesis by rescaling. -/
lemma line (ha : Cv (tangent g c l w l.a) (vary G L W L.a)) :
    FollowsHere l.a l.b o L.a L.b (tangent g c l w) (vary G L W) := by
  -- Peak on the moving interval; normalize to the bounded case.
  have : Ev (∃ r ∈ l.J, IsMaxOn (fun t => ‖tangent g c l w t‖) l.J r) := by
    evt [h.valid, h.sails] with v p
    exact isCompact_uIcc.exists_isMaxOn nonempty_uIcc (v.tangent_cont p.corr w).norm
  obtain ⟨r, hr, mx⟩ := Ev.exists_and.mp this
  let s : ℋ ℝ := (1 + ‖tangent g c l w r‖)⁻¹
  have eq : Ev (s + ‖tangent g c l (s • w) r‖ = 1) := by
    evt []
    rw [tangent_smul, norm_smul, Real.norm_of_nonneg (by unfold s; positivity)]
    unfold s; field_simp
  have hs : Ev (s ∈ Icc (0 : ℝ) 1) :=
    eq.mono fun e => ⟨by unfold s; positivity, (le_add_of_nonneg_right (norm_nonneg _)).trans_eq e⟩
  obtain ⟨S, -, cs⟩ := exists_cv_mem isCompact_Icc hs
  have hw : Ev (∀ t ∈ l.J, ‖tangent g c l (s • w) t‖ ≤ 1) := by
    evt [mx, hs, eq]
    intro t ht
    apply le_trans _ ((le_add_of_nonneg_left hs.1).trans_eq eq)
    rw [tangent_smul, tangent_smul, norm_smul, norm_smul]
    exact mul_le_mul_of_nonneg_left (mx ht) (norm_nonneg _)
  have f := h.bounded_line hw (W := S • W) (by
    rw [vary_smul]
    exact (cs.smul ha).congr' (by evt []; rw [tangent_smul]))
  have nz : S ≠ 0 := by
    -- Otherwise the rescaled peak has norm 1 in the limit,
    -- impossible since we would converge to a zero tangent.
    obtain ⟨t, ht, cr⟩ := h.extract hr
    have e := tendsto_nhds_unique (Cv.congr_ev (cs.add (f hr ht cr).norm) eq) cv_const
    intro h0
    rw [vary_smul] at e
    simp [h0] at e
  intro r hr t ht cr
  have d := (cs.inv₀ nz).smul (f hr ht cr)
  rw [vary_smul, inv_smul_smul₀ nz] at d
  refine d.congr' ?_
  evt [cs.eventually_ne nz] with ne
  rw [tangent_smul, inv_smul_smul₀ ne]

/-- Full variation (both endpoints varying).

Start with variations converging in corrected coordinates; the limit
variation must be tangent to the unit directions. Adjust for the time
variations and apply fixed-end convergence (no bound assumed). -/
lemma end_linear {b : ℋ ℝ} {b₀ : ℝ}
    (ha : Cv w.1 W.1) (hb : Cv b b₀)
    (hz : Cv (fderiv ℝ (Corr.act c) (l.a, l.z) w) W.2) :
    Cv (fderiv ℝ (Corr.act c) (l.b, route g l l.b)
        (b, dflowVar g l.a l.b l.z w.1 b w.2))
      (dflowVar G L.a L.b L.z W.1 b₀ W.2) := by
  have mem := h.valid.mono fun v => v.start_mem
  have pos := (h.pos (r := l.a) mem).mpr h.start
  have proj : fderiv ℝ dir L.z W.2 = W.2 := by
    apply fderiv_dir_of_tangent h.position.1.unit
    have dot : Continuous (fun p : Phase3 => p.1 ⬝ᵥ p.2) := (contDiff_dot (n := 0)).continuous
    have cv := Cv.post (pos.snd_nhds.prodMk_nhds hz.snd_nhds) dot.continuousAt
    refine tendsto_nhds_unique (cv.congr_ev ?_) cv_const
    evt [h.sails, mem] with s d
    exact (s.corr.of_le (by decide : (1 : ℕ∞) ≤ 2)).diff_tangent _ d.2 (disc_ne d) _ _
  have line := h.line (w := w) (W := W) (by
    rw [h.position.1.vary_a, proj]
    refine (hz.sub (ha.smul (h.push h.a h.start mem))).congr' ?_
    evt [h.valid, h.sails] with v s
    exact (v.tangent_a s.corr w).symm)
  rw [h.position.1.split_end W b₀ right_mem_uIcc]
  have endpos := h.route_cv (.all right_mem_uIcc) right_mem_uIcc h.b
  have push := h.push h.b endpos (h.mem (.all right_mem_uIcc))
  refine ((line (.all right_mem_uIcc) right_mem_uIcc h.b).add (hb.smul push)).congr' ?_
  evt [h.valid] with v
  exact (v.corrected_split w b right_mem_uIcc).symm

end Pass

namespace Bridge

variable (h : Bridge m g c B o G)
include h

variable {a b : ℋ ℝ} {z : ℋ Phase3} {t u : ℝ} {Z : Phase3}

lemma mkPass (ha : Cv (a - o) t) (hb : Cv (b - o) u) (hz : Cv z Z)
    (unit : Ev (Ray.freq z = 1)) (seg : Ev (Segment g a b z (tube 1))) :
    Pass m g c B o G ⟨a, b, z⟩ ⟨t, u, Z⟩ :=
  ⟨h, ⟨ha, hb⟩, by evt [unit, seg]; exact ⟨unit, seg⟩, hz⟩

public theorem weak : WeakCmp g c o G univ where
  val {_ _ _ _} ht hx mem := by
    have jet := h.met ht hx mem
    exact (h.close (by evt [h.sails, mem] with s d; exact s.val _ (tube_mem_cons.mpr d))).mpr jet.val
  ray ha hb hz unit seg := by
    have p := h.mkPass ha hb hz unit seg
    exact ⟨p.position.1.seg, p.route_cv (.all right_mem_uIcc) right_mem_uIcc hb, p.redshift⟩
  linear ha hb hz unit seg _ := by
    intro s r s₀ r₀ v v₀ hs hr hv
    exact (h.mkPass ha hb hz unit seg).end_linear
      (w := (s, v)) (W := (s₀, v₀)) hs hr hv
  corr {r _ z Z} _ hz unit mem := by
    have d : Ev (z ∈ disc) := Ev.and_iff.mpr ⟨unit, mem⟩
    refine ⟨(h.pos d).mpr hz, ?_⟩
    intro v v₀ hv
    have df := dir_reg (disc_ne (hz.mem_closed compact_disc.isClosed d))
    have cv := Cv.clm_apply ((CvJet.fixed df hz).fderiv_cv le_top) (cv_const.prodMk_nhds hv)
      (a₀ := (0, v₀))
    exact (h.close (by
      evt [h.sails, d, h.room hv.norm] with s d e
      exact (s.point _ _ d).vertical _ e)).mpr cv

public theorem spin {orb : Orbit} (ho : IsOrbit G 1 orb)
    (n : ∀ t, (dir (orb.p t)).2 0 < -0.9) : SpinCmp g o G orb := by
  intro a b t u z ha hb hz unit seg
  have p := h.mkPass ha hb hz unit seg
  refine p.turn_cv ?_ (.all right_mem_uIcc) right_mem_uIcc hb
  intro x _
  have s := ho.sol.mono (subset_univ (uIcc t x))
  change (dflow G t x (dir (orb.p t))).2 0 < _
  rw [s.flows.dflow_dir, dflow, s.flow_eq]
  exact n _

end Bridge

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Sail.Crossing
