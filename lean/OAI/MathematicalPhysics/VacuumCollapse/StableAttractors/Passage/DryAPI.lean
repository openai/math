module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage.Lanes
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdTransmitGeometry

-- begin internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage.Dawn
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.ZoomAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Convex
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Hamilton
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CvJet
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthMarkAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereDensity
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcMoves
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoRaySymbol
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds

-- end internal

/-!
# Dry dock

The local, geometry-only part of placing a cell site (Kit.2):
line/district, cone radii, and short print shot. No escape/aiming
prerequisites. Stability on a soft neighborhood.

Here `Dry` is just the
checkpoint before combining all the geometry into a `Tube`. The
construction (`dry_site`) works at *any* time t and for arbitrarily
small scale σ. Plan:

1. Find the site by tracing a ray backwards σ² from the mark (opposite
   momentum); place a periodic line through this site, at displacement
   σ² V to leading order.
2. Uniformly in time, its velocity sits just within the future cone.
   Prove via support slack; its variation at the mark is positive by
   Hamilton's equations.
3. Express the velocity on a chord, with both endpoint directions
   in our corridor: an annulus of inner radius proportional to σ.
4. For soft stability of printing: near our ray, the final meeting
   condition is an invertible system for time and aim.
5. Check the alignment-chart slope along such rays on a fixed short
   interval.
6. Wrap up. Choose a detector direction (fan) in the corridor. Put a tiny
   gate around the site to pass all strict tests.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage

open scoped Accelerate FastAdditive
set_option autoImplicit false

noncomputable section

open Set

open scoped Price
open Cyl Ray Lanes
variable {c : Source.Config}

@[expose] public section

/-- Dry-dock data for a tube. Some of the fields here are for the base geometry
only; those here also required robustly are collected in `robust`. We do *not*
yet need the shooting/separation tests along corridor rays, nor any ruling-ray
aiming tests: `l` simply supplies open cones of directions to declare as rulings,
and controls how narrowly we should choose the corridor. -/
structure Dry (S : Station c) (l : Lanes) (C b σ : ℝ) (d : Design) : Prop where
  radius : 0 < d.gateRadius
  fan : len d.fan = 1
  ink : len d.ink = 1
  gate {x} : dist x d.site ≤ d.gateRadius → x ∈ d.district.region
  periodic : d.district.Periodic S.L
  /-- Position offset order σ², strictly positive in the normal test. -/
  region {u x} : X.cons u x ∈ closure d.district.region →
    offset S u x ≤ C * σ ^ 2 ∧ σ ^ 2 / C ≤ (S.mark.z u).2 ⬝ᵥ (x - (S.mark.z u).1)
  /-- All guide directions miss by order σ or more. -/
  guide {u x p} : len p = 1 → d.Guide (X.cons u x) p →
    miss S u p ∈ Icc (σ / C) l.r
  rule {u x p} : d.Rule (X.cons u x) p → (u, p) ∈ closure l.Openings
  /-- Fan can be chosen separated independently of σ. -/
  fanCone {u x p} : len p = 1 → dist (X.cons u x) d.site ≤ d.gateRadius →
    dist p d.fan ≤ d.gateRadius →
    p ∈ d.district.corridor (X.cons u x) ∧ b ≤ miss S u p
  inkCone {u x p} : len p = 1 → dist (X.cons u x) d.site ≤ d.gateRadius →
    dist p d.ink ≤ d.gateRadius →
    (¬ d.Admits (X.cons u x) p) ∧ b ≤ miss S u p
  large : 2 ≤ d.B
  robust : ∃ ε > 0, ∀ T : Station c, T.Winds → Station.soft ε S T →
    d.district.Ok (T.G .inner) ∧ Short (T.G .inner) d ∧
    (∀ u z, freq z = 1 → dist (event u z) d.site ≤ d.gateRadius →
      dist z.2 d.ink ≤ d.gateRadius → Ink T.zoom d u z) ∧
    ∃ p w, Print (T.G .inner) T.zoom d p w

end

/-- The lane margin can't equal or exceed the aperture. -/
public lemma Lanes.Band.lt {S : Station c} {a : ℝ} {l : Lanes} (h : l.Band S a) :
    l.r < a := /-impl-/ by
  obtain ⟨p, hp⟩ := h.nonempty 0
  have hn : p ≠ 0 := fun e => h.ne 0 (e ▸ hp)
  have k := h.cone 0 p _ hp (inv_pos.mpr (len_pos.mpr hn))
  obtain ⟨b, c⟩ := h.bound 0 (ang p) (subset_closure k) (len_ang hn)
  exact b.trans c

-- begin internal

namespace Dock
open scoped Dominance

open Filter Topology

/-! ## 1. Line

Periodic impulse correction. x is the marked position, m the periodic marked
momentum, n its unit direction. Place the line by offsetting x to meet our
backtrace exactly. This offset is asymptotic to σ² times the velocity
discrepancy D (mark minus opposite heading at the mark). Add a periodic
correction, zero at the site, to make the leading displacement V have
*constant*, positive pairing with m through the period. -/

variable (S : Station c)

abbrev x (u : ℝ) := (S.mark.z u).1
abbrev m (u : ℝ) := (S.mark.z u).2
abbrev n (u : ℝ) := ang (m S u)
abbrev G := S.G .inner
abbrev g (u : ℝ) (y : X 3) := G S (X.cons u y)
abbrev ray := flow (G S) 0
abbrev v (u : ℝ) := heading (G S) u (S.mark.z u)
abbrev opposite (u : ℝ) := -n S u
abbrev launch (u : ℝ) := (x S u, opposite S u)

def D (t : ℝ) := v S t - heading (G S) t (launch S t)
def level (t : ℝ) := m S t ⬝ᵥ D S t

def bias (t u : ℝ) : X 3 :=
  ((level S t - m S u ⬝ᵥ D S t) / (m S u ⬝ᵥ m S u)) • m S u

def V (t u : ℝ) := D S t + bias S t u

def back (t σ : ℝ) := ray S (t + σ^2) t (launch S (t + σ^2))
def ink (t σ : ℝ) := ang (back S t σ).2
def line (t σ u : ℝ) : X 3 :=
  x S u + ((back S t σ).1 - x S t + σ ^ 2 • bias S t u)

variable {S} (h : Calm S)
include h

section Line

variable (t : ℝ)

lemma nz : m S t ≠ 0 := (h.gen t).snd
lemma unit : len (n S t) = 1 := h.freq_pole t
lemma opp_unit : len (opposite S t) = 1 := by rw [opposite, len_neg, unit h]
lemma opp_ne : opposite S t ≠ 0 := ne_zero_of_mem_shell (opp_unit h t)
lemma apart : n S t ≠ opposite S t :=
  (neg_ne_self.mpr (ne_zero_of_mem_shell (unit h t))).symm

lemma good : GoodAt 2 (G S) (X.cons t (x S t)) :=
  (h.world.side2 .inner).good _ (h.gen t).lt.le

lemma level_pos : 0 < level S t :=
  heading_strict (good h t) (nz h t) (opp_ne h t)
    (by rw [ang_of_mem (opp_unit h t)]; exact apart h t)

lemma mm : m S t ⬝ᵥ m S t ≠ 0 := mt dotProduct_self_eq_zero.mp (nz h t)

lemma height_V (u : ℝ) : m S u ⬝ᵥ V S t u = level S t := by
  rw [V, bias, dotProduct_add, dotProduct_smul, smul_eq_mul,
    div_mul_cancel₀ _ (mm h u), add_sub_cancel]

lemma smooth_mark : ContDiff ℝ 1 S.mark.z :=
  h.mark.smooth_z (k := 0) (fun u => (good h u).of_le (by decide))

lemma smooth_bias : ContDiff ℝ 1 (bias S t) := by
  have hm : ContDiff ℝ 1 (m S) := (smooth_mark h).snd
  exact ((contDiff_const.sub (contDiff_dot.comp (hm.prodMk contDiff_const))).div
    (contDiff_dot.comp (hm.prodMk hm)) (mm h)).smul hm

lemma periodic_bias : Function.Periodic (bias S t) S.L :=
  fun u => by simp only [bias, m, h.mark_period u]

lemma bias_deriv (u : ℝ) : HasDerivAt (bias S t) (deriv (bias S t) u) u :=
  ((smooth_bias h t).differentiable (by decide) u).hasDerivAt

lemma periodic_line (σ : ℝ) : Function.Periodic (line S t σ) S.L :=
  fun u => by simp only [line, x, periodic_bias h t u, h.mark_period u]

lemma smooth_line (σ : ℝ) : ContDiff ℝ 1 (line S t σ) :=
  (smooth_mark h).fst.add (contDiff_const.add ((smooth_bias h t).const_smul (σ ^ 2)))

lemma line_velocity (σ u : ℝ) :
    deriv (line S t σ) u = v S u + σ ^ 2 • deriv (bias S t) u :=
  ((h.deriv_pos u).add (((bias_deriv h t u).const_smul (σ ^ 2)).const_add
    ((back S t σ).1 - x S t))).deriv

omit h in
lemma at_site (σ : ℝ) : line S t σ t = (back S t σ).1 := by
  rw [line, bias, level, sub_self, zero_div, zero_smul, smul_zero, add_zero, add_sub_cancel]

def rate (S : Station c) (t u : ℝ) :=
  (len (m S u))⁻¹ * (S.v.κ * level S t)

lemma rate_pos (u : ℝ) : 0 < rate S t u :=
  mul_pos (inv_pos.mpr (h.gen u).freqPos) (mul_pos h.κ (level_pos h t))

/-- First variation of support slack at the marked direction.
Indeed m' = -∂xH + κ m, and d/du(m·V) = 0, so
  ∂xH·V - m·V' = κ m·V.
Divide by len m to use unit momentum. -/
lemma first_variation (u : ℝ) :
    fderiv ℝ (Ray.H (G S) 0 u) (pole S u) (V S t u, 0)
      - n S u ⬝ᵥ deriv (bias S t) u = rate S t u := by
  have dm : HasDerivAt (m S) ((rhs (G S) 0 u (S.mark.z u)).2 + S.v.κ • m S u) u :=
    (h.drive u).snd
  have dV : HasDerivAt (V S t) _ u := (bias_deriv h t u).const_add (D S t)
  have q := ((Moves.of_deriv dm).dot (Moves.of_deriv dV)).eq (Moves.const _ _ _)
    (Eventually.of_forall (height_V h t))
  rw [add_dotProduct, smul_dotProduct, height_V h, smul_eq_mul] at q
  unfold rate
  rw [← omega_hamil, ← rhs, pole, dir, rhs_dil _ (inv_pos.mpr (h.gen u).freqPos)]
  change 0 ⬝ᵥ _ - ((len (m S u))⁻¹ • _) ⬝ᵥ _ - ((len (m S u))⁻¹ • m S u) ⬝ᵥ _ = _
  rw [zero_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  linear_combination -(len (m S u))⁻¹ * q

end Line

section Back

variable (t : ℝ) {σ : ℋ ℝ} (hs : Cv σ 0)
include hs

omit h in
lemma sq_cv : Cv (σ ^ 2) 0 := by simpa only [sq, zero_mul] using hs.mulC hs

omit h in
lemma end_cv : Cv (t + σ^2) t := by simpa only [add_zero] using (sq_cv hs).const_add t

omit h hs in
lemma sub0 {u : ℋ ℝ} {r : ℝ} (hu : Cv u r) : Cv (u - 0) r := by
  simpa only [sub_zero] using hu

lemma end_pole : Cv (pole S (t + σ^2)) (pole S t) :=
  h.soft.zero.pole_base (sub0 (end_cv t hs))

lemma end_phase : Cv (launch S (t + σ^2)) (launch S t) :=
  (end_pole h t hs).fstC.pairC (end_pole h t hs).sndC.negC

lemma back_cv : Cv (back S t σ) (x S t, opposite S t) :=
  (h.soft.zero.local_flow (sub0 (end_cv t hs)) (sub0 cv_const)
    (end_phase h t hs) (h.gen t).lt (opp_ne h t)).val

lemma ink_cv : Cv (ink S t σ) (opposite S t) := by
  have q := (back_cv h t hs).sndC.angC (opp_ne h t)
  rwa [ang_of_mem (opp_unit h t)] at q

/-- The backtrace differs from tracing the mark itself by
σ² times (D + infinitesimal), in its position at t. -/
lemma site_offset (hp : Ev (0 < σ)) :
    Cv ((σ ^ 2)⁻¹ • ((back S t σ).1 - x S t)) (D S t) := by
  have hu := sub0 (end_cv t hs)
  have hk : Cv ((σ ^ 2)⁻¹ * (t - (t + σ^2))) (-1) := by
    apply (Cv.constC _).congr_ev
    evt [hp]
    rw [sub_add_cancel_left, mul_neg, inv_mul_cancel₀ (pow_ne_zero _ hp.ne')]
  have a := h.soft.zero.step hu (sub0 cv_const) (end_phase h t hs)
    (h.gen t).lt (opp_ne h t) hk
  have b := h.soft.zero.step hu (sub0 cv_const) (end_pole h t hs)
    (h.genPole t).lt (h.genPole t).snd hk
  have r := a.subC b
  rw [← smul_sub, neg_one_smul, neg_sub, show (rhs _ _ _ (pole S t)).1 = v S t from
    heading_dir (nz h t)] at r
  apply r.congr_ev
  evt []
  rw [h.pos_pole, ← smul_sub]
  exact congrArg _ (sub_sub_sub_cancel_right _ _ _)

end Back

omit h

/-! ## 2. Support-slack test

The future cone slice is the intersection of half-spaces with support
functions "ham ... 0" at unit momentum. We'll show positive slack
against *all* supports:

* At directions converging (relative to a period anchor) to other
  directions than the mark, this follows just by continuity.
* At those converging to the mark, slack increases by order σ² by
  first variation and C¹ comparisons. At the mark itself, where the
  old slack was zero, the new slack therefore has exact order σ².
-/

def slack (A : Mat 4) (w p : X 3) := ham A 0 p - p ⬝ᵥ w

/-- An open condition (at a temporal metric). All supports give
strict inequalities; any null endpoint on the n-level has the
required angular margin. Use Euclidean length for this accuracy test
(and later for the corridor annulus). -/
def Trim (A : Mat 4) (n w : X 3) (lo hi : ℝ) : Prop :=
  ∀ p, len p = 1 →
    0 < slack A w p ∧
    (n ⬝ᵥ speed A 0 p = n ⬝ᵥ w → len (p - n) ∈ Ioo lo hi)

def height (S : Station c) (u : ℝ) (y : X 3) := m S u ⬝ᵥ (y - x S u)

def zone (S : Station c) (C σ : ℝ) : Set (X 4) :=
  {e | offset S (e 0) (X.tail e) < C * σ ^ 2 ∧ σ ^ 2 / C < height S (e 0) (X.tail e)}

def low (C σ : ℝ) := 2 * (σ/C)

/-- Our line is suitably placed at every time, with trim ensured even if
checking the cone geometry on another station T. -/
def Placed (S T : Station c) (t C σ : ℝ) : Prop :=
  ∀ u, X.cons u (line S t σ u) ∈ zone S C σ ∧ len (line S t σ u) < 1 ∧
    Trim (g T u (line S t σ u)) (n S u) (deriv (line S t σ) u) (low C σ) (C * σ)

lemma compare (p q : X 3) :
    dist p q ≤ len (p-q) ∧ len (p-q) ≤ 2 * dist p q := by
  rw [dist_eq_norm]
  exact ⟨norm_le_len _, len_le_double _⟩

section Limits

variable {A : ℋ (Mat 4)} {A₀ : Mat 4}
  {w p : ℋ (X 3)} {w₀ p₀ : X 3}

lemma cv_slack (ha : Cv A A₀) (ht : Temporal A₀) (hw : Cv w w₀)
    (hp : Cv p p₀) (hne : p₀ ≠ 0) :
    Cv (slack A w p) (slack A₀ w₀ p₀) :=
  ((ha.pairC ((Cv.constC 0).pairC hp)).post
    (ham_reg ht ((radicand_zero_pos ht).mpr hne)).continuousAt).subC (hp.dotC hw)

lemma trim_ev (ha : Cv A A₀) (ht : Temporal A₀) (hw : Cv w w₀)
    (hp : Cv p p₀) {lo hi : ℝ} (h : Trim A₀ p₀ w₀ lo hi) :
    Ev (Trim A p w lo hi) := by
  simp only [Trim, Ev.forall_iff, Ev.imp_iff]
  intro q hq
  obtain ⟨q₀, h₀, cq⟩ := exists_cv_unit hq
  have ne := ne_zero_of_mem_shell h₀
  rw [Ev.and_iff, Ev.imp_iff]
  refine ⟨(cv_slack ha ht hw cq ne).gt_constC (h q₀ h₀).1, fun e => ?_⟩
  have cv := (ha.pairC ((Cv.constC 0).pairC cq)).post
    (speed_reg ht ((radicand_zero_pos ht).mpr ne)).continuousAt
  have m := (h q₀ h₀).2 ((hp.dotC cv).eqC (hp.dotC hw) e)
  exact (cq.subC hp).lenC.ev (Ioo_mem_nhds m.1 m.2)

/-- For an endpoint with direction q at the same p-level as w,
slack at p equals the support gap of q tested against p.
It's quadratically comparable to p-q distance by Hamilton convexity,
so if the slack has order σ² the distance has order σ. -/
lemma gap_window (ha : ordinary.Adm A)
    (hp : Ev (len p = 1)) {q : ℋ (X 3)} (hq : Ev (len q = 1))
    (eq : Ev (p ⬝ᵥ speed A 0 q = p ⬝ᵥ w)) {σ C : ℋ ℝ} {r : ℝ}
    (hs : Ev (0 < σ)) (big : ¬ordinary.Dom C 1) (pos : Ev (0 < C))
    (hr : Cv ((σ ^ 2)⁻¹ * slack A w p) r) (rp : 0 < r) :
    Ev (len (q - p) ∈ Ioo (low C σ) (C * σ)) := by
  have gap := ha.ham_gap (hp.and hq)
  have e : Ev (ham A 0 p - speed A 0 q ⬝ᵥ p = slack A w p) :=
    eq.mono fun e => by rw [slack, dotProduct_comm, e]
  have lower : Ev (2 * (σ/C) < dist p q) := by
    have pd : Ev (0 ≤ dist p q) := Ev.all dist_nonneg
    dominance only [gap.1, e, hr.lower_dom rp.ne', big, hs, pd]
  have upper : Ev (2 * dist p q < C * σ) := by
    dominance only [gap.2, e, hr.dom, big, hs, pos]
  evt [lower, upper]
  rw [dist_comm] at lower upper
  exact ⟨lower.trans_le (compare q p).1, (compare q p).2.trans_lt upper⟩

end Limits

include h in
lemma temp (u : ℝ) {y : X 3} (hy : len y < 1) : Temporal (g S u y) :=
  ((h.world.side2 .inner).good (X.cons u y) hy.le).temporal

include h in
lemma slack_base (u : ℝ) {p : X 3} (hp : len p = 1) :
    0 ≤ slack (g S u (x S u)) (v S u) p ∧
      (slack (g S u (x S u)) (v S u) p = 0 ↔ p = n S u) := by
  have hg : Ray.Good (G S) 0 u (x S u, p) :=
    good_null.mpr ⟨good h u, ne_zero_of_mem_shell hp⟩
  have e : slack (g S u (x S u)) (v S u) p =
      p ⬝ᵥ (heading (G S) u (x S u, p) - heading (G S) u (x S u, n S u)) := by
    rw [slack, dotProduct_sub]
    rw [show (x S u, n S u) = pole S u from rfl, pole, heading_dir (nz h u)]
    exact congrArg (· - _) hg.taut_rhs.symm
  rw [e]
  by_cases m : p = n S u
  · rw [m, sub_self, dotProduct_zero]
    exact ⟨le_rfl, iff_of_true rfl rfl⟩
  · have k := heading_angle (good h u) hp (unit h u) m
    exact ⟨k.le, iff_of_false k.ne' m⟩

lemma periodic_C1 {B u : ℋ ℝ} {a : ℝ} {T : ℋ (Station c)}
    (d : Drifts S T B) (hu : Cv (u - B) a)
    {f : ℝ → X 3} (hp : Function.Periodic f S.L) (hf : ContDiff ℝ 1 f) :
    Cv (f u) (f a) ∧ Cv (deriv f u) (deriv f a) := by
  refine ⟨d.periodic hu hp hf.continuous.continuousAt,
    d.periodic hu ?_ (hf.continuous_deriv (by decide)).continuousAt⟩
  intro u
  rw [← deriv_comp_add_const, show (fun v => f (v + S.L)) = f from funext hp]

/-- Data for the simultaneous limit σ → 0 and arbitrary times u.
We use a period anchor as in Drifts. -/
structure Trial (S : Station c) (σ B u : ℋ ℝ) (a : ℝ) : Prop where
  d : Drifts S S B
  time : Cv (u - B) a
  cv : Cv σ 0
  pos : Ev (0 < σ)

namespace Trial

variable {σ B u : ℋ ℝ} {a : ℝ} (s : Trial S σ B u a) (t : ℝ)
include s

lemma base : Calm S := s.d.base
lemma position : Cv (x S u) (x S a) := (s.d.mark_base s.time).fstC

lemma bias_cv : Cv (bias S t u) (bias S t a) ∧
    Cv (deriv (bias S t) u) (deriv (bias S t) a) :=
  periodic_C1 s.d s.time (periodic_bias s.base t) (smooth_bias s.base t)

lemma offset :
    Cv ((σ ^ 2)⁻¹ • (line S t σ u - x S u)) (V S t a) := by
  have one := site_offset s.base t s.cv s.pos
  apply (one.addC (s.bias_cv t).1).congr_ev
  evt [s.pos] with h
  rw [line, add_sub_cancel_left, smul_add, inv_smul_smul₀ (pow_ne_zero _ h.ne')]

lemma line_cv : Cv (line S t σ u) (x S a) := by
  have q := (sq_cv s.cv).smulC (s.offset t)
  rw [zero_smul] at q
  apply s.position.nearC (q.congr_ev _)
  evt [s.pos] with h
  rw [smul_inv_smul₀ (pow_ne_zero _ h.ne')]

lemma small : Ev (len (line S t σ u) < 1) :=
  (s.line_cv t).lenC.lt_constC (s.base.gen a).lt

lemma inside {C : ℋ ℝ} (big : ¬ordinary.Dom C 1) (pos : Ev (0 < C)) :
    Ev (X.cons u (line S t σ u) ∈ zone S C σ) := by
  have high : Cv ((σ ^ 2)⁻¹ * height S u (line S t σ u)) (level S t) := by
    rw [← height_V s.base t a]
    exact ((s.d.mark_base s.time).sndC.dotC (s.offset t)).congr_ev
      (Ev.all (dotProduct_smul _ _ _))
  have hp := level_pos s.base t
  simp only [zone, mem_ofPred, X.cons_zero, X.tail_cons, Lanes.offset, dist_eq_norm, Ev.and_iff]
  constructor
  · change Ev (‖line S t σ u - x S u‖ < C * σ ^ 2)
    dominance only [(s.offset t).dom, s.pos, big, pos]
  · have hn : Ev (0 < height S u (line S t σ u)) :=
      (high.posC hp).mono fun h => pos_of_mul_pos_right h (by positivity)
    dominance only [high.lower_dom hp.ne', hn, s.pos, big]

lemma metric : Cv (g S u (line S t σ u)) (g S a (x S a)) :=
  (s.d.metric .inner s.time (s.line_cv t) ((s.small t).mono fun h => h.le)).val

lemma temporal : Temporal (g S a (x S a)) := temp s.base a (s.base.gen a).lt

lemma direction : Cv (n S u) (n S a) :=
  (s.d.pole_base s.time).sndC

lemma velocity : Cv (deriv (line S t σ) u) (v S a) := by
  have base := (s.d.velocity .inner s.time (s.d.mark_base s.time)
    (Ev.all (s.base.gen _).lt.le) (nz s.base a)).val
  have k := base.addC ((sq_cv s.cv).smulC (s.bias_cv t).2)
  rw [zero_smul, add_zero] at k
  exact k.congr_ev (by evt []; rw [line_velocity s.base])

lemma jet {z : ℋ (Phase 3)} (hz : Cv z (pole S a)) :
    CvJet 1 (Ray.H (G S) 0 u) z (Ray.H (G S) 0 a) (pole S a) := by
  have m := s.d.metric .inner s.time hz.fstC
    ((hz.fstC.lenC.lt_constC (s.base.genPole a).lt).mono fun h => h.le)
  have i := CvD.id z (pole S a)
  -- We only have convergence with the period shift, so compose at
  -- derivative level (event map e), upgrading with metric value.
  have e := ((CvD.const u a).pair i.fst).map
    (X.consEquiv 3).toContinuousLinearEquiv.toContinuousLinearMap
  have j := ((e.post m.toCvD).jet m.val).prodMk
    ((CvJet.const (Cv.constC (0 : ℝ))).prodMk (i.snd.jet hz.sndC))
  have r := ham_reg s.temporal ((radicand_zero_pos s.temporal).mpr (s.base.genPole a).snd)
  exact j.smooth (r.lower le_top)

/-- Compare slack against *the same test direction* for the line and
the mark. Apply the secant lemma to the Hamiltonian term. -/
lemma gain {q : ℋ (X 3)} (hq : Cv q (n S a)) :
    Cv ((σ ^ 2)⁻¹ * (slack (g S u (line S t σ u)) (deriv (line S t σ) u) q -
      slack (g S u (x S u)) (v S u) q)) (rate S t a) := by
  have k : Cv ((σ ^ 2)⁻¹ • ((line S t σ u, q) - (x S u, q))) (V S t a, 0) := by
    simpa only [Prod.mk_sub_mk, Prod.smul_mk, sub_self, smul_zero]
      using! (s.offset t).pairC (Cv.constC 0)
  have j := CvJet.secant (fun _ => s.jet) (s.position.pairC hq)
    ((s.line_cv t).pairC hq) k
  rw [← first_variation s.base]
  apply (j.subC (hq.dotC (s.bias_cv t).2)).congr_ev
  evt [s.pos] with h
  change (σ ^ 2)⁻¹ * (ham (g S u (line S t σ u)) 0 q - ham (g S u (x S u)) 0 q) - _ = _
  rw [line_velocity s.base, slack, slack, dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [sub_add_eq_sub_sub, sub_right_comm _ (σ ^ 2 * _), sub_sub_sub_cancel_right,
    mul_sub _ _ (σ ^ 2 * _), inv_mul_cancel_left₀ (pow_ne_zero _ h.ne')]

lemma trim {C : ℋ ℝ} (big : ¬ordinary.Dom C 1) (pos : Ev (0 < C)) :
    Ev (Trim (g S u (line S t σ u)) (n S u) (deriv (line S t σ) u)
      (low C σ) (C * σ)) := by
  have rp := rate_pos s.base t a
  simp only [Trim, Ev.forall_iff, Ev.imp_iff]
  intro q hq
  rw [Ev.and_iff, Ev.imp_iff]
  constructor
  · obtain ⟨p, hp, cq⟩ := exists_cv_unit hq
    by_cases e : p = n S a
    · subst p
      evt [(s.gain t cq).gt_constC rp, s.pos, hq] with h pos hq
      rw [lt_inv_mul_iff₀ (pow_pos pos 2), mul_zero, sub_pos] at h
      exact (slack_base s.base u hq).1.trans_lt h
    · have k := slack_base s.base a hp
      exact (cv_slack (s.metric t) s.temporal (s.velocity t) cq
        (ne_zero_of_mem_shell hp)).gt_constC (k.1.lt_of_ne' (k.2.not.mpr e))
  · intro e
    have ht := (s.small t).mono fun h => temp s.base u h
    have size := ((s.metric t).post s.temporal.temporalSize_cont).dom
    refine gap_window ⟨ht, size⟩ (Ev.all (unit s.base _)) hq e s.pos big pos ?_ rp
    apply (s.gain t s.direction).congr_ev
    evt []
    rw [(slack_base s.base u (unit s.base u)).2.mpr rfl, sub_zero]

end Trial

include h in
/-- Uniform placement including velocity trim. To handle arbitrary test
times, center on a period anchor and use the Trial lemmas. -/
lemma place (t : ℝ) :
    ∃ C > (2 : ℝ), ∀ σ, 0 < σ → σ ≤ C⁻¹ → Placed S S t C σ := by
  apply Ev.const_iff.mp
  obtain ⟨C, big, hi⟩ := Gauge.Dom.exists_big ordinary
  have pos := hi.mono fun h => one_pos.trans_le h
  refine Ev.exists_iff.mpr ⟨C, Ev.and_iff.mpr ⟨by dominance only [big, pos], ?_⟩⟩
  simp only [Placed, Ev.forall_iff, Ev.imp_iff, Ev.and_iff]
  intro σ sp small u
  obtain ⟨B, a, d, hu⟩ := h.soft.anchor u
  have cv : Cv σ 0 := cv_zero_iff.mpr (by dominance only [big, sp, small])
  have s : Trial S σ B u a := ⟨d, hu, cv, sp⟩
  exact ⟨s.inside t big pos, s.small t, s.trim t big pos⟩

/-- With σ now fixed, perturb the background while keeping our line.
The strict velocity test transfers by soft convergence (also after
centering anywhere along the line). -/
lemma Placed.ev {t C σ : ℝ} (hw : Placed S S t C σ)
    {T : ℋ (Station c)} (k : SoftLimit S T) :
    Ev (Placed S T t C σ) := by
  simp only [Placed, Ev.forall_iff, Ev.and_iff]
  intro u
  obtain ⟨_, a, d, hu⟩ := k.anchor u
  obtain ⟨y, w⟩ := periodic_C1 d hu (periodic_line k.base t σ) (smooth_line k.base t σ)
  have m := d.metric .inner hu y (Ev.all (hw _).2.1.le)
  exact ⟨Ev.all (hw _).1, Ev.all (hw _).2.1,
    trim_ev m.val (temp k.base a (hw a).2.1) w (d.pole_base hu).sndC (hw a).2.2⟩

/-! ## 3. Corridor and chord

Our corridor is a spherical annulus (conically extended). Connectedness
follows by rotating n from the north pole; in latitude coordinates
the annulus simply restricts the height to an open interval.

To keep a polygon near the line one needs its velocity as a convex
combination of null velocities from this corridor. We supply it on
a chord. Move in both directions from the given line velocity w along
a vector tangent to the n-level. The Trim condition ensures we start
in the interior, and ensures both endpoints reached on this n-level
have directions in the corridor.
-/

def apron (n : X 3) (a b : ℝ) : Set (X 3) :=
  {p | p ≠ 0 ∧ len (ang p - n) ∈ Ioo a b}

lemma mem_apron {p n : X 3} {a b : ℝ} (hp : len p = 1)
    (h : len (p-n) ∈ Ioo a b) : p ∈ apron n a b :=
  ⟨ne_zero_of_mem_shell hp, by rwa [ang_of_mem hp]⟩

lemma latitude_surj (q : X 3) (h : len q = 1) :
    ∃ w ∈ shell 2, latitude (q 0) w = q := by
  have e : 1 - q 0 ^ 2 = len (X.tail q) ^ 2 := by price! only [X.len_sq_tail q, h]
  simp only [latitude, e, Real.sqrt_sq (len_nonneg _)]
  by_cases z : X.tail q = 0
  · obtain ⟨w, hw⟩ := nonempty_shell (by decide : 0 < 2)
    exact ⟨w, hw, by rw [z, len_zero, zero_smul, ← z, X.cons_tail]⟩
  exact ⟨_, ang_mem z, by rw [len_smul_ang, X.cons_tail]⟩

lemma connected {n : X 3} (hn : len n = 1) {a b : ℝ} (h : 0 ≤ a ∧ a < b ∧ b ≤ 2) :
    IsConnected (apron n a b) := by
  obtain ⟨U, hU, e⟩ := exists_map_of_len ((len_of_mem_shell (stereoPole_mem true)).trans hn.symm)
  let I := Ioo (1 - b ^ 2 / 2) (1 - a ^ 2 / 2)
  have into : I ⊆ Icc (-1) 1 := by unfold I; intro z hz; price only [h, hz]
  have key {q} (hq : len q = 1) : len (U q - n) ∈ Ioo a b ↔ q 0 ∈ I := by
    have l := len_nonneg (q - stereoPole true)
    rw [← e, ← map_sub, hU, mem_Ioo, ← sq_lt_sq₀ h.1 l, ← sq_lt_sq₀ l (h.1.trans h.2.1.le),
      len_sub_stereoPole _ hq, poleSign_true]
    unfold I
    price +props only
  have form : apron n a b = (fun x => x.1 • U (latitude x.2.1 x.2.2)) ''
      (Ioi (0 : ℝ) ×ˢ (I ×ˢ shell 2)) := by
    ext p
    constructor
    · rintro ⟨ne, hp⟩
      obtain ⟨q, hall⟩ := (bijective_of_len U hU).2 (ang p)
      have hq : len q = 1 := by rw [← hU, hall, len_ang ne]
      rw [← hall, key hq] at hp
      obtain ⟨w, hw, eq⟩ := latitude_surj q hq
      refine ⟨(len p, q 0, w), ⟨len_pos.mpr ne, hp, hw⟩, ?_⟩
      dsimp only
      rw [eq, hall, len_smul_ang]
    · rintro ⟨⟨r, z, w⟩, ⟨hr, hz, hw⟩, rfl⟩
      have m := len_of_mem_shell (latitude_mem (into hz) hw)
      have ne := ne_zero_of_mem_shell ((hU _).trans m)
      refine ⟨smul_ne_zero (mem_Ioi.mp hr).ne' ne, ?_⟩
      rwa [ang_smul hr, ang_of_mem ((hU _).trans m), key m, latitude_head]
  have c : IsConnected I := isConnected_Ioo (by price only [h])
  rw [form]
  exact (isConnected_Ioi.prod (c.prod (isPathConnected_shell (by decide)).isConnected)).image _
    (Continuous.continuousOn (by fun_prop))

section Chord

variable {A : Mat 4} {n w v : X 3} {lo hi : ℝ}

lemma supports (ht : Temporal A)
    (h : ∀ p, len p = 1 → p ⬝ᵥ w ≤ ham A 0 p) :
    Future A dtCov (X.cons 1 w) := by
  rw [future_iff_support ht]
  intro p
  have e := ham_dil A 0 (len_nonneg p) (ang p)
  rw [mul_zero] at e
  rw [← len_smul_ang p, smul_dotProduct, smul_eq_mul, e]
  by_cases ne : p = 0
  · rw [ne, len_zero, zero_mul, zero_mul]
  exact mul_le_mul_of_nonneg_left (h _ (len_ang ne)) (len_nonneg p)

/-- Move from w along v to support boundary
(maximize pairing to slack ratio). -/
lemma endpoint (ht : Temporal A) (h : Trim A n w lo hi)
    (hv : len v = 1) (hd : n ⬝ᵥ v = 0) :
    ∃ p, len p = 1 ∧ len (p - n) ∈ Ioo lo hi ∧
      ∃ a > (0 : ℝ), speed A 0 p = w + a • v := by
  let f (p : X 3) := (p ⬝ᵥ v) / slack A w p
  have c : ContinuousOn f (shell 3) := fun p hp =>
    ContinuousAt.continuousWithinAt <| tendsto_of_follows fun _ hx =>
      (Cv.dotC hx cv_const).divC
        (cv_slack cv_const ht cv_const hx (ne_zero_of_mem_shell hp)) (h p hp).1.ne'
  obtain ⟨p, hp, maxi⟩ := (isCompact_shell 3).exists_isMaxOn ⟨v, hv⟩ c
  have pos : 0 < f p := by
    refine lt_of_lt_of_le ?_ (maxi hv)
    apply div_pos _ (h v hv).1
    rw [dot_of_mem_shell hv]
    exact one_pos
  have fut : Future A dtCov (X.cons 1 (w + (f p)⁻¹ • v)) := by
    apply supports ht
    intro q hq
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul,
      ← le_sub_iff_add_le', inv_mul_le_iff₀ pos]
    exact (div_le_iff₀ (h q hq).1).mp (maxi hq)
  have e : speed A 0 p = w + (f p)⁻¹ • v := by
    symm
    apply (ham_support_eq ht fut (ne_zero_of_mem_shell hp)).mp
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul, ← eq_sub_iff_add_eq',
      inv_mul_eq_iff_eq_mul₀ pos.ne']
    exact (div_mul_cancel₀ _ (h p hp).1.ne').symm
  refine ⟨p, hp, (h p hp).2 ?_, _, inv_pos.mpr pos, e⟩
  rw [e, dotProduct_add, dotProduct_smul, hd, smul_zero, add_zero]

lemma distinct {p q : X 3} (hp : len p = 1) (hq : len q = 1) (ne : p ≠ q)
    (h₁ : len (p - n) < 1) (h₂ : len (q - n) < 1) (c : ℝ) :
    q ≠ c • p := by
  rintro rfl
  rw [len_smul, hp, mul_one, abs_eq (by norm_num : (0 : ℝ) ≤ 1)] at hq
  rcases hq with rfl | rfl
  · exact ne (one_smul _ _).symm
  rw [neg_one_smul] at h₂
  have k := lt_of_le_of_lt (len_sub_le (p-n) (-p-n)) (add_lt_add h₁ h₂)
  rw [sub_sub_sub_cancel_right, sub_neg_eq_add, ← two_smul ℝ, len_smul, hp] at k
  norm_num at k

lemma tangent (hn : len n = 1) : ∃ v, len v = 1 ∧ n ⬝ᵥ v = 0 :=
  (isPathConnected_shell (by decide : 2 ≤ 3)).isConnected.isPreconnected.intermediate_value
    (neg_mem_shell.mpr hn) hn
    ((continuous_const (y := n)).dotProduct continuous_id').continuousOn
    (by rw [dotProduct_neg, dot_of_mem_shell hn]; exact ⟨neg_nonpos.mpr zero_le_one, zero_le_one⟩)

lemma chord {r : ℝ} (hn : len n = 1) (ht : Temporal A)
    (h : Trim A n w lo hi) (hr : hi ≤ r) (hr' : r ≤ 1) :
    ∃ p ∈ apron n lo r, ∃ q ∈ apron n lo r, (∀ c : ℝ, q ≠ c • p) ∧
      ∃ a ∈ Ioo (0 : ℝ) 1, a • speed A 0 p + (1-a) • speed A 0 q = w := by
  obtain ⟨v, hv, d⟩ := tangent hn
  obtain ⟨p, hp, ip, a, ha, ep⟩ := endpoint ht h hv d
  obtain ⟨q, hq, iq, b, hb, eq⟩ := endpoint (v := -v) ht h (by rwa [len_neg])
    (by rw [dotProduct_neg, d, neg_zero])
  have ne : p ≠ q := by
    rintro rfl
    rw [eq, smul_neg, ← neg_smul, add_right_inj] at ep
    have := smul_left_injective ℝ (ne_zero_of_mem_shell hv) ep
    price only [this, ha, hb]
  refine ⟨p, mem_apron hp ⟨ip.1, ip.2.trans_le hr⟩,
    q, mem_apron hq ⟨iq.1, iq.2.trans_le hr⟩,
    distinct hp hq ne (ip.2.trans_le (hr.trans hr')) (iq.2.trans_le (hr.trans hr')),
    b/(a+b), by price only [ha, hb], ?_⟩
  rw [ep, eq]
  match_scalars <;> price only [ha, hb]

end Chord

/-! ## 4. Printing

Meeting the mark is an invertible system for (time, aim): no conjugate
point on a short shot, and the ray meets the moving target at a nonzero
angle. More precisely: varying the initial direction gives final position
variation annihilated by arrival momentum (contact); varying time adds
the difference in velocities to the residual, which pairs strictly.

Here we package one exact shot and show how to solve for the shot for
a perturbed geometry. -/

structure Shot (S : Station c) (t τ : ℝ) (y p : X 3) (w : ℝ) : Prop where
  short : w ∈ Ioo t (t + τ / 5)
  small : len y < 1
  unit : len p = 1
  seg : Segment (G S) t w (y, p) (tube 1)
  hit : dflow (G S) t w (y, p) = (x S w, opposite S w)
  sky : Projects 2 (prop (G S) t w (y, p) vertPlane)

include h in
lemma shots (t : ℝ) {τ : ℝ} (ht : 0 < τ) {σ : ℋ ℝ}
    (hs : Cv σ 0) (hp : Ev (0 < σ)) :
    Ev (Shot S t τ (line S t σ t) (ink S t σ) (t + σ^2)) := by
  have hu := end_cv t hs
  have a : Ev (t < t + σ^2) := hp.mono fun h => lt_add_of_pos_right _ (pow_pos h 2)
  have seg := h.soft.zero.local_seg (sub0 hu) (sub0 cv_const)
    (end_phase h t hs) (h.gen t).lt (opp_ne h t)
  have y := (back_cv h t hs).fstC
  have sky := h.soft.zero.local_vert (sub0 cv_const) (sub0 hu)
    (y.pairC (ink_cv h t hs)) (h.gen t).lt (opp_ne h t) (a.mono fun h => h.ne')
  evt [a, hu.lt_constC (show t < t + τ / 5 by price only [ht]),
       y.lenC.lt_constC (h.gen t).lt, seg, sky]
    with a b ny seg sky
  rw [at_site]
  exact ⟨⟨a, b⟩, ny, seg.flows.freq_dflow, seg.dsymm,
    seg.flows.dflow_symm.trans (dir_of_freq (opp_unit h _)), sky⟩

def residual (S : Station c) (t : ℝ) (y : X 3) (q : ℝ × X 3) : ℝ × X 3 :=
  (len q.2, (ray S t q.1 (y, q.2)).1 - x S q.1)

namespace Shot

variable {t τ w : ℝ} {y p : X 3} (s : Shot S t τ y p w)
include s

lemma nz : p ≠ 0 := ne_zero_of_mem_shell s.unit

lemma end_pos : (ray S t w (y, p)).1 = x S w := (congrArg Prod.fst s.hit :)

lemma value : residual S t y (w, p) = (1, 0) :=
  Prod.ext s.unit (sub_eq_zero.mpr s.end_pos)

include h in
lemma angle :
    let z := ray S t w (y, p)
    0 < z.2 ⬝ᵥ (heading (G S) w z - v S w) := by
  intro z
  have ne : ang z.2 ≠ n S w := by
    rw [show ang z.2 = opposite S w from congrArg Prod.snd s.hit]
    exact (apart h w).symm
  have a := heading_strict (good h w) s.seg.flows.good.snd_ne (Dock.nz h w) ne
  rwa [show (x S w, z.2) = z from Prod.ext s.end_pos.symm rfl] at a

include h in
lemma formula (a : ℝ) (q : X 3) :
    fderiv ℝ (residual S t y) (w, p) (a, q) =
      (p ⬝ᵥ q,
       a • (heading (G S) w (ray S t w (y, p)) - v S w)
         + (fderiv ℝ (ray S t w) (y, p) (0, q)).1) := by
  have i := Moves.id (w, p) (a, q)
  have data := (Moves.const _ _ t).pair (i.fst.pair ((Moves.const _ _ y).pair i.snd))
  have f := data.trans (Moves.of_diff s.seg.flows.reg.diff1)
  refine (((i.snd.len s.nz).pair (f.fst.sub (i.fst.deriv (h.deriv_pos w)))).velocity.trans ?_ :)
  dsimp only
  rw [s.seg.flows.fderiv_all, zero_smul, sub_zero, Prod.fst_add, s.unit, div_one,
    add_sub_right_comm, smul_sub]
  rfl

include h in
lemma surj : Function.Surjective (fderiv ℝ (residual S t y) (w, p)) := by
  apply (LinearMap.injective_iff_surjective
    (f := (fderiv ℝ (residual S t y) (w, p)).toLinearMap)).mp
  rw [injective_iff_map_eq_zero]
  rintro ⟨a, q⟩ e
  change (fderiv ℝ (residual S t y) (w, p)) (a, q) = (0, 0) at e
  rw [s.formula h, Prod.mk.injEq] at e
  have k := congrArg ((ray S t w (y, p)).2 ⬝ᵥ ·) e.2
  have c : (ray S t w (y, p)).2 ⬝ᵥ (fderiv ℝ (ray S t w) (y, p) (0, q)).1 = 0 :=
    (s.seg.flows.contact (0, q)).trans (dotProduct_zero _)
  rw [dotProduct_add, c, add_zero, dotProduct_zero, dotProduct_smul,
    smul_eq_mul, mul_eq_zero] at k
  have ea := k.resolve_right (s.angle h).ne'
  rw [ea, zero_smul, zero_add] at e
  exact Prod.ext ea ((vert_iff s.seg.flows).mp s.sky q e.1 e.2)

lemma jet {T : ℋ (Station c)} (k : SoftLimit S T)
    (z : ℋ (ℝ × X 3)) (hz : Cv z (w, p)) :
    CvJet 1 (residual T t y) z (residual S t y) (w, p) := by
  have ht := sub0 (Cv.constC t)
  have hw := sub0 hz.fstC
  have hy := (Cv.constC y).pairC hz.sndC
  have small : len (ray S t w (y, p)).1 < 1 := s.end_pos.symm ▸ (k.base.gen w).lt
  have seg := k.zero.frost.segment_ev .inner ht hy hw s.seg s.small small
  have f := k.zero.flow_jet .inner ht hy hw s.nz seg
  have i := CvJet.id (k := 1) hz
  have j := i.fst.prodMk ((CvJet.const (Cv.constC y)).prodMk i.snd)
  have e := f.right.comp (x := z) j
  have m := (k.zero.mark_pos hw).comp i.fst
  exact (i.snd.smooth (contDiffAt_len s.nz)).prodMk (e.fst.sub m)

end Shot

lemma printing {d : Design} {w : ℝ}
    (s : Shot S d.time d.τ (X.tail d.site) d.ink w)
    (hr : 0 < d.gateRadius) {T : ℋ (Station c)} (k : SoftLimit S T) :
    Ev (∃ p u, Print (T.G .inner) T.zoom d p u) := by
  obtain ⟨z, hz, e⟩ := CvJet.exists_cv_preimage (s.jet k) (s.surj k.base) cv_const
  rw [s.value] at e
  evt [e, k.calm, hz.sndC.ev (Metric.closedBall_mem_nhds _ (half_pos hr)),
    hz.fstC.ev (Ioo_mem_nhds s.short.1 s.short.2)] with e calm near time
  rw [residual, Prod.mk.injEq, sub_eq_zero] at e
  refine ⟨_, z.1, e.1, near, ⟨time.1, time.2.le⟩, ?_⟩
  rw [calm.chart_pole]
  exact congrArg (X.cons _) e.2

/-! ## 5. Ink slope

Back at σ=0, the ray from the site is launched at the mark with
opposite momentum. Compute its velocity in the alignment chart
by subtracting the velocity of the mark (zero there); the contact
identity gives a strict sign. This gives the uniform secant
inequalities needed for Ink by the C¹ convergence.
-/

lemma ink_jet {T : ℋ (Station c)} (k : SoftLimit S T)
    {t : ℝ} {u r : ℋ ℝ} (hu : Cv u t) (hr : Cv r t) {z : ℋ (Phase 3)}
    (hz : Cv z (launch S t)) :
    CvJet 1 (inkPos T.zoom u z) r (inkPos S.zoom t (launch S t)) t := by
  have seg := k.zero.local_seg (sub0 hu) (sub0 hr) hz
    (k.base.gen t).lt (opp_ne k.base t)
  have f := (k.zero.flow_jet .inner (sub0 hu) hz (sub0 hr)
    (opp_ne k.base t) seg).right.left
  have i := CvJet.id (k := 1) hr
  have m := k.zero.read (sub0 hr) (sub0 hr) f.val
  have j := m.comp (x := r) (i.prodMk (i.prodMk f))
  apply j.fst.congr
  · evt []
    exact Eventually.of_forall fun a => (read_self T.zoom a _).symm
  · exact Eventually.of_forall fun a => (read_self S.zoom a _).symm

def slope (S : Station c) (t : ℝ) := fderiv ℝ (inkPos S.zoom t (launch S t)) t 1

include h in
lemma slope_eq (t : ℝ) :
    slope S t = (fderiv ℝ (S.zoom.read t t) (pole S t) (-D S t, 0)).1 := by
  have R := (h.charted.read_reg (t, t, pole S t) trivial).diff (by decide)
  have pass {f : ℝ → X 3} {b} (m : Moves f t 1 (x S t) b) :=
    let i := Moves.id t 1
    ((i.pair (i.pair (m.pair (Moves.const t 1 (n S t))))).trans (Moves.of_diff R)).fst
  have a := pass (Moves.of_deriv (h.deriv_pos t))

  have good' : Ray.Good (G S) 0 t (launch S t) :=
    good_null.mpr ⟨good h t, opp_ne h t⟩
  have r := Moves.of_deriv good'.flows.hasDerivAt
  rw [flow_self] at r
  have d := pass r.fst
  have v := (d.sub a).congr (g := inkPos S.zoom t (launch S t)) (Eventually.of_forall
    fun w => by
      dsimp only
      have k : (S.zoom.read w w (x S w, n S t)).1 = 0 := h.read_zero_iff.mpr rfl
      rw [k, sub_zero, read_self]
      rfl)
  -- Only the spatial velocity difference survives in d-a.
  have e := (((Moves.const _ _ t).pair ((Moves.const _ _ t).pair
    (Moves.id (pole S t) (-D S t, 0)))).trans (Moves.of_diff R)).velocity
  rw [slope, v.velocity, e, ← Prod.fst_sub, ← map_sub]
  simp only [Prod.mk_sub_mk, sub_self, D, neg_sub]
  rfl

include h in
lemma slope_pos (t : ℝ) : 0 < slope S t 0 := by
  rw [← not_le, slope_eq h, h.read_mark_sign, not_le]
  change n S t ⬝ᵥ -D S t < 0
  rw [dotProduct_neg, neg_lt_zero, n, ang, smul_dotProduct]
  exact mul_pos (inv_pos.mpr (h.gen t).freqPos) (level_pos h t)

lemma tiny_ball {E : Type} [NormedAddCommGroup E] {r : ℋ ℝ} (hr : Cv r 0)
    {y : ℋ E} {a : E} (hy : Cv y a) {x : ℋ E} (hx : Ev (dist x y ≤ r)) : Cv x a :=
  hy.dist_zeroC (squeeze_zero' (Ev.all dist_nonneg) hx hr)

lemma stable_ink {T : ℋ (Station c)} (k : SoftLimit S T)
    {t : ℝ} {u : ℋ ℝ} (hu : Cv u t)
    {z : ℋ (Phase 3)} (hz : Cv z (launch S t))
    {d : ℋ Design} {τ : ℋ ℝ} (he : Cv τ 0) (ep : Ev (0 < τ))
    (time : Ev (d.τ = τ)) (b : Ev (d.B = τ⁻¹))
    {n : ℝ} (hn : 0 < n) (en : Ev (d.near = n)) :
    Ev (Ink T.zoom d u z) := by
  have close {r : ℋ ℝ} (m : Ev (|r-u| ≤ d.τ)) : Cv r t :=
    tiny_ball (he.congr_ev (time.mono Eq.symm)) hu m
  have both := Ev.all (fun [i : Cur] => @Ink.mk T.zoom d u z)
  simp only [Ev.imp_iff, Ev.forall_iff] at both
  apply both
  · intro r m
    have hr := close m
    have cv := (k.zero.local_flow (sub0 hu) (sub0 hr) hz
      (k.base.gen t).lt (opp_ne k.base t)).val
    have q : Cv (dist (event r (ray T u r z)) (T.mark.x r)) 0 := by
      rw [← dist_self (S.mark.x t)]
      exact (hr.consC cv.fstC).distC (hr.consC (k.zero.mark_pos (sub0 hr)).val)
    evt [en, k.calm, q.lt_constC hn] with en calm small
    rw [Near, en, event, X.cons_zero, calm.chart_pole]
    exact small
  intro r w mr mw le
  by_cases e : Ev (r = w)
  · evt [e]
    rw [e, sub_self, sub_self, X.tail_zero, norm_zero, Pi.zero_apply, mul_zero]
    exact ⟨le_rfl, le_rfl⟩
  have pos : Ev (0 < w - r) := by
    evt [le, Ev.not_iff.mpr e] with le ne; exact sub_pos.mpr (le.lt_of_ne ne)
  -- The secant stays in a strict cone: its leading coordinate beats
  -- both τ and τ times its tail norm.
  have cv := CvJet.secant (fun _ h => ink_jet k hu h hz)
    (close mr) (close mw) (cv_inv_span (pos.mono fun h => (sub_pos.mp h).ne'))
  have o := cv.coordC 0
  have p := slope_pos k.base t
  evt [b, ep, pos, he.ltC o p, (he.mulC cv.tailC.normC).ltC o (by rw [zero_mul]; exact p)]
    with b ep pos a l
  rw [Pi.smul_apply, smul_eq_mul, lt_inv_mul_iff₀ pos, mul_comm] at a
  rw [X.tail_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr pos),
    mul_left_comm, Pi.smul_apply, smul_eq_mul, mul_lt_mul_iff_right₀ (inv_pos.mpr pos)] at l
  rw [b, le_inv_mul_iff₀ ep, le_inv_mul_iff₀ ep]
  exact ⟨a.le, l.le⟩

/-- Safe scale for the uniform short-time tests: τ, with bounds τ⁻¹.
This needs to be chosen before σ. -/
def Safe (S : Station c) (t near τ : ℝ) : Prop :=
  2 ≤ τ⁻¹ ∧ ∀ T : Station c, T.Winds → Station.soft τ S T →
    ∀ d : Design, d.τ = τ → d.near = near → d.B = τ⁻¹ →
    Short (T.G .inner) d ∧
    ∀ u z, dist (event u z) (S.mark.x t) ≤ τ →
      dist z.2 (opposite S t) ≤ τ → Ink T.zoom d u z

include h in
lemma safety (t : ℝ) {r near : ℝ} (hr : 0 < r) (hn : 0 < near) :
    ∃ τ > 0, τ ≤ r ∧ Safe S t near τ := by
  apply exists_small
  intro τ he ep
  simp only [Safe, Ev.and_iff, Ev.forall_iff, Ev.imp_iff]
  refine ⟨he.ev (Iic_mem_nhds hr), ?_, ?_⟩
  · dominance only [cv_zero_iff.mp he, ep]
  intro T w hs d e en b
  have k := SoftLimit.of_soft he h w hs
  constructor
  · evt [k.early he ep, e, b] with early e b
    exact early.short e.le b.ge
  intro u z dx dp
  have cx := tiny_ball he cv_const dx
  have cy : Cv z.1 (x S t) := by
    simpa only [event, Mark.x, X.tail_cons, x] using cx.tailC
  exact stable_ink k (cx.coordC 0) (cy.pairC (tiny_ball he cv_const dp)) he ep e b hn en

/-! ## 6. Assembly

Our corridor fills the apron up to the margin r of the given lanes.
The fan direction sits between radii r/2 and r, while ink points off
well beyond the lanes. To ensure all the tests at once:

* fix C by “place”, before receiving lanes;
* fix τ by “safety” and pick the fan;
* now take σ as small as desired: we get a Shot, the corridor is
  wide enough (so we can use “ok”), and the fan/ink tests “Fit”
  pass by continuity;
* “finish” puts in a gate and takes the soft neighborhood.

Distances in the interface use sup norm rather than Euclidean
length; we've allowed a factor of two.
-/

def district (S : Station c) (t C σ : ℝ) (l : Lanes) : Transmit.District where
  line := line S t σ
  region := zone S C σ
  corridor e := apron (n S (e 0)) (low C σ) l.r
  rulings e := l.lane (e 0)

def site (S : Station c) (t σ : ℝ) := X.cons t (line S t σ t)

def design (S : Station c) (t C σ : ℝ) (l : Lanes) (near τ : ℝ) (fan : X 3) (r : ℝ) :
    Design where
  district := district S t C σ l
  time := t
  fan := fan
  ink := ink S t σ
  gateRadius := r
  τ := τ
  δ := 1
  B := τ⁻¹
  near := near

variable {t C σ : ℝ} {l : Lanes} {near τ a : ℝ}

include h

lemma cont_n : Continuous (n S) :=
  continuous_iff_continuousAt.mpr fun u =>
    (continuousAt_ang (nz h u)).comp h.mark_cont.snd.continuousAt

lemma cont_offset : Continuous (fun e : X 4 => offset S (e 0) (X.tail e)) :=
  X.continuous_tail.dist (h.mark_cont.fst.comp (continuous_apply 0))

lemma cont_height : Continuous (fun e : X 4 => height S (e 0) (X.tail e)) :=
  (h.mark_cont.snd.comp (continuous_apply 0)).dotProduct
    (X.continuous_tail.sub (h.mark_cont.fst.comp (continuous_apply 0)))

lemma zone_open : IsOpen (zone S C σ) :=
  (isOpen_lt (cont_offset h) continuous_const).inter (isOpen_lt continuous_const (cont_height h))

lemma zone_close {u : ℝ} {y : X 3} (hy : X.cons u y ∈ closure (zone S C σ)) :
    offset S u y ≤ C * σ^2 ∧ σ^2 / C ≤ height S u y := by
  rw [← X.tail_cons u y]
  refine closure_minimal ?_ ((isClosed_le (cont_offset h) continuous_const).inter
    (isClosed_le continuous_const (cont_height h))) hy
  exact fun _ m => ⟨m.1.le, m.2.le⟩

def aperture (S : Station c) (q : X 4 × X 3) :=
  len (ang q.2 - n S (q.1 0))

lemma cont_ap {q : X 4 × X 3} (hne : q.2 ≠ 0) :
    ContinuousAt (aperture S) q :=
  continuous_len.continuousAt.comp (((continuousAt_ang hne).comp continuousAt_snd).sub
    ((cont_n h).comp ((continuous_apply 0).comp continuous_fst)).continuousAt)

omit h in
lemma view : Continuous (fun q : X 4 × X 3 => (q.1 0, q.2)) :=
  ((continuous_apply 0).comp continuous_fst).prodMk continuous_snd

lemma periodic (b : l.Band S a) : (district S t C σ l).Periodic S.L := by
  refine ⟨periodic_line h t σ, fun e => ?_, fun e => ?_, fun e => ?_⟩
  · simp only [district, zone, mem_ofPred, Pi.add_apply, X.cons_zero, X.tail_add, X.tail_cons,
      add_zero, offset, height, x, m, h.mark_period (e 0)]
  · simp only [district, n, m, Pi.add_apply, X.cons_zero, h.mark_period (e 0)]
  · exact b.periodic _

lemma ok (b : l.Band S a)
    (lo : low C σ ∈ Ioo 0 (l.r/2)) (hi : C*σ ≤ l.r) (narrow : l.r ≤ 1)
    {T : Station c} (ht : Calm T) (hw : Placed S T t C σ) :
    (district S t C σ l).Ok (G T) := by
  have conn (e : X 4) : IsConnected ((district S t C σ l).corridor e) :=
    connected (unit h _) (by price only [lo, narrow])
  refine ⟨smooth_line h _ _, fun u => (hw u).1, zone_open h, ?_, ?_, fun e _ => (conn e).2, ?_⟩
  · refine ⟨isOpen_iff_mem_nhds.mpr ?_, fun e _ => (conn e).nonempty,
      fun _ _ hp => hp.1 rfl, ?_⟩
    · rintro q ⟨hx, hn, hq⟩
      exact inter_mem (continuous_fst.continuousAt ((zone_open h).mem_nhds hx))
        (inter_mem (continuous_snd.continuousAt (isOpen_ne.mem_nhds hn))
          ((cont_ap h hn) (isOpen_Ioo.mem_nhds hq)))
    · rintro e p r _ ⟨hn, hp⟩ hr
      exact ⟨smul_ne_zero hr.ne' hn, by rwa [ang_smul hr]⟩
  · exact ⟨((zone_open h).preimage continuous_fst).inter (b.isOpen.preimage view),
      fun _ _ => b.nonempty _, fun _ _ => b.ne _, fun _ => b.cone _ _ _⟩
  · exact fun u => chord (unit h u) (temp ht u (hw u).2.1) (hw u).2.2 hi narrow

variable {fan : X 3} {r : ℝ}

omit h in
lemma sep {p : X 3} {u b : ℝ} (h : 2*b ≤ len (p - n S u)) :
    b ≤ miss S u p :=
  le_of_mul_le_mul_left (h.trans (compare ..).2) two_pos

lemma guide {e : X 4} {p : X 3} (hp : len p = 1)
    (hg : (design S t C σ l near τ fan r).Guide e p) :
    miss S (e 0) p ∈ Icc (σ / C) l.r := by
  have z := mem_closure_image (cont_ap h (q := (e, p)) (ne_zero_of_mem_shell hp)) hg
  have m : aperture S (e, p) ∈ Icc (low C σ) l.r := by
    refine closure_minimal ?_ isClosed_Icc z
    rintro _ ⟨_, ⟨_, _, hq⟩, rfl⟩
    exact Ioo_subset_Icc_self hq
  simp only [aperture, ang_of_mem hp] at m
  exact ⟨sep m.1, (compare ..).1.trans m.2⟩

omit h in
lemma rule {e : X 4} {p : X 3} (hr : (design S t C σ l near τ fan r).Rule e p) :
    (e 0, p) ∈ closure l.Openings :=
  MapsTo.closure (fun _ hx => hx.2) view hr

lemma admits (b : l.Band S a) {e : X 4} {p : X 3} (hp : len p = 1)
    (m : (design S t C σ l near τ fan r).Admits e p) :
    miss S (e 0) p < a := by
  rcases m with m | m
  · exact (guide h hp m).2.trans_lt b.lt
  · exact (b.bound _ _ (rule m) hp).2

/-- Fan/ink tests on σ-balls around the site and center directions.
We'll take the actual gate smaller still to stay inside the zone. -/
def Fit (S : Station c) (t σ : ℝ) (l : Lanes) (τ : ℝ) (fan : X 3) : Prop :=
  ∀ e, dist e (site S t σ) ≤ σ →
    dist e (S.mark.x t) < τ ∧
    (∀ p, dist p fan ≤ σ → len (p - n S (e 0)) ∈ Ioo (l.r/2) l.r) ∧
    (∀ p, dist p (ink S t σ) ≤ σ →
      1 < len (p - n S (e 0)) ∧ dist p (opposite S t) < τ)

lemma pick (hr : l.r ∈ Ioc 0 1) :
    ∃ p, len p = 1 ∧ len (p - n S t) ∈ Ioo (l.r/2) l.r := by
  have c : IsConnected (apron (n S t) (l.r/2) l.r) :=
    connected (unit h t) (by price only [hr])
  obtain ⟨q, ne, m⟩ := c.nonempty
  exact ⟨ang q, len_ang ne, m⟩

lemma fit {σ : ℋ ℝ} (hs : Cv σ 0)
    (tp : 0 < τ) (hf : len (fan - n S t) ∈ Ioo (l.r/2) l.r) :
    Ev (Fit S t σ l τ fan) := by
  have cx : Cv (site S t σ) (S.mark.x t) := by
    simp only [site, at_site]
    exact (Cv.constC t).consC (back_cv h t hs).fstC
  simp only [Fit, Ev.forall_iff, Ev.imp_iff, Ev.and_iff]
  intro e he
  have ce := tiny_ball hs cx he
  have cn : Cv (n S (e 0)) (n S t) := (ce.coordC 0).post (cont_n h).continuousAt
  refine ⟨ce.ev (Metric.ball_mem_nhds _ tp), ?_, ?_⟩
  · exact fun p hp => ((tiny_ball hs cv_const hp).subC cn).lenC.ev (Ioo_mem_nhds hf.1 hf.2)
  intro p hp
  have cp := tiny_ball hs (ink_cv h t hs) hp
  refine ⟨(cp.subC cn).lenC.gt_constC ?_, cp.ev (Metric.ball_mem_nhds _ tp)⟩
  rw [opposite, sub_eq_add_neg, ← two_smul ℝ, len_smul, len_neg, unit h]
  norm_num

lemma finish (b : l.Band S a) (narrow : a ≤ 1/2)
    (sp : 0 < σ) (lo : low C σ ∈ Ioo 0 (l.r/2)) (hi : C*σ ≤ l.r)
    (tp : 0 < τ) (safe : Safe S t near τ)
    (pl : Placed S S t C σ)
    (shot : Shot S t τ (line S t σ t) (ink S t σ) (t + σ^2))
    (unit : len fan = 1) (f : Fit S t σ l τ fan) :
    ∃ d : Design, d.time = t ∧ d.τ = τ ∧ d.near = near ∧
      Dry S l C (l.r/4) σ d := by
  obtain ⟨w, wp, gate⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((zone_open h).mem_nhds (pl t).1)
  let d := design S t C σ l near τ fan (min w σ)
  have rs : d.gateRadius ≤ σ := min_le_right ..
  have rp : 0 < d.gateRadius := lt_min wp sp
  have nb : l.r ≤ 1 := by price only [b.lt, narrow]
  refine ⟨d, rfl, rfl, rfl, rp, unit, shot.unit, ?_, periodic h b, fun m => zone_close h m,
    fun hp m => (guide h hp m :), fun m => (rule m :), ?_, ?_, safe.1, ?_⟩
  · exact fun hx => gate (hx.trans (min_le_left ..))
  · intro u y p hp hx m
    obtain ⟨low, v⟩ := (f _ (hx.trans rs)).2.1 p (m.trans rs)
    refine ⟨mem_apron hp ⟨lo.2.trans low, v⟩, sep ?_⟩
    rw [X.cons_zero] at low
    price only [low]
  · intro u y p hp hx m
    have far := ((f _ (hx.trans rs)).2.2 p (m.trans rs)).1
    rw [X.cons_zero] at far
    have j : 1/2 ≤ miss S u p := sep (by price only [far])
    refine ⟨fun hm => ?_, by price only [j, nb]⟩
    exact (admits h b hp hm).not_ge (narrow.trans j)

  -- Robust fields: now perturb the station, re-solving the print shot.
  have exact_shot : Shot S d.time d.τ (X.tail d.site) d.ink (t + σ^2) := by
    rw [show d.site = X.cons t (line S t σ t) from rfl, X.tail_cons]
    exact shot
  apply exists_small
  intro ε he _
  rw [Ev.forall_iff]
  intro T
  rw [Ev.imp_iff, Ev.imp_iff]
  intro winds hs
  have k := SoftLimit.of_soft he h winds hs
  evt [winds, k.soft τ tp, k.calm, pl.ev k, printing (d := d) exact_shot rp k]
    with winds soft calm placed print
  obtain ⟨short, ink⟩ := safe.2 T winds soft d rfl rfl rfl
  refine ⟨ok h b lo hi nb calm placed, short, ?_, print⟩
  intro u z _ hx hp
  have g := f _ (hx.trans rs)
  exact ink u z g.1.le (g.2.2 _ (hp.trans rs)).2.le

end Dock
open Dock

-- end internal

/-- For any narrow lanes at any requested time, construct the district
at arbitrarily small scales with uniform displacement bounds. -/
public theorem dry_site {c : Source.Config}
    (tiny : c.α < 1 / (10 ^ 9 * c.M)) {S : Station c}
    (hs : S.Winds) (t : ℝ) {near : ℝ} (hn : 0 < near) :
    ∃ C > 1, ∀ (a : ℝ), 0 < a → a < C⁻¹ → ∀ l : Lanes, l.Band S a →
      ∃ b > 0, ∃ τ ∈ Ioc (0 : ℝ) (min near l.r), ∀ e > (0 : ℝ),
        ∃ σ ∈ Ioc (0 : ℝ) e, ∃ d : Design,
          d.time = t ∧ d.τ = τ ∧ d.near = near ∧ Dry S l C b σ d := /-impl-/ by
  have h : Calm S := ⟨tiny, hs⟩
  obtain ⟨C, big, ok⟩ := place h t
  refine ⟨C, by price only [big], ?_⟩
  intro a _ small l b
  obtain ⟨τ, tp, tle, safe⟩ := safety h t (lt_min hn b.pos) hn
  refine ⟨l.r/4, by price only [b.pos], τ, ⟨tp, tle⟩, ?_⟩
  intro e he
  have narrow : a ≤ 1/2 := by price only [small, big]
  obtain ⟨fan, unit, gap⟩ := pick (t := t) (l := l) h (by price only [b.pos, b.lt, narrow])
  simp only [mem_Ioc, and_assoc]
  apply exists_small
  intro σ cv pos
  evt [pos, cv.lt_constC he, cv.lt_constC (show 0 < l.r / C by price only [b.pos, big]),
       fit h cv tp gap, shots h t tp cv pos]
    with pos se sc fit shot
  refine ⟨se.le, finish h b narrow pos ?_ ?_ tp safe (ok _ pos ?_) shot unit fit⟩
  · unfold low
    price +logs only [sc, pos, big, b.pos]
  · price only [sc, big]
  · price only [sc, big, b.lt, narrow]

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage
