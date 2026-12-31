module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.TwinDefect.API
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveReduced
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveResidual
import OAI.MathematicalPhysics.VacuumCollapse.VIPulseAPSolveSmooth
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveSpin
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Entropy.Calculus
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Entropy.Stokes
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Unzoom

/-!
# Matching of spatial secants

We prove `TwinDefect.Tool`: zero secant defect propagates from the
incoming data to the full strict interior, on either wing. This is the
compactness-to-linearized-uniqueness argument; compare manuscript VI,
the secant reasoning in s:JN1a. Here it is carried out on raw solutions
of AP. See also `Quad.Field` for general tools.

**Law.** Local in cylinder time, this argument needs neither field
rescaling nor critical-profile subtraction. We pull back the AP reduced
system in cylinder coordinates, in the form
`P ∂ₓ u + rest(p, u, Z u) = 0`
for a fixed projector `P` and regular `rest` depending on position,
state and *conormal* derivatives. Thus the projected fields have
controlled full depth derivative.

**Compactness.** Ordinary jets in the strict interior give secant
limits via Ascoli; strict differentiability yields the linearized
homogeneous equation for the resulting defect. Approaching past scri,
we only have conormal estimates. But as above, we control the projected
depth derivative. Thus in the sense needed by the flux estimate, the
defect takes on the right (zero) data at past scri too.
See `Variation` for the properties of the limit used for uniqueness.

**Uniqueness.** The defect satisfies a linear symmetric system. By the
form of the depth matrix, in the divergence of the associated energy
current the error depends on only conormal derivatives of the base,
even near depth zero. We can absorb it with an exponential weight,
using strict positivity of the symbol at dt+dx up to depth zero.
We check signs at boundaries, in particular that the depth flux
vanishes linearly at past scri. Stokes uses the same slicing as for
the global entropy argument, but with truncated boxes so as to work
only in the strict interior (no slices right at depth zero).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false

noncomputable section
section
namespace Pulse.Spatial.TwinDefect
open scoped SmoothBranching.RealArith

open AP hiding Pt Box
open Entropy Set Filter
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

-- Work abstractly with the state space (cuts defeq costs).

attribute [local irreducible] AP.State AP.instNormedAddCommGroupState
  AP.instNormedSpaceRealState AP.apLaw

/-! ## Law -/

section Law
open AP.Extensions

abbrev Field := Pt → State
abbrev Mat := State →L[ℝ] State

def dir := quad Dir.T Dir.H₁ Dir.H₂ Dir.X

def factor (i : Fin 4) (p : Pt) : ℝ := if i = 3 then p.x else 1

def con (i : Fin 4) (p : Pt) : Pt := factor i p • (dir i).val p

abbrev Row4 := Fin 4 → State

/-- Conormal derivative tuple. -/
def Z (u : Field) (p : Pt) : Row4 := fun i => fderiv ℝ u p (con i p)

abbrev Cell := Pt × State
abbrev Pack := Cell × Row4

def pack (u : Field) (p : Pt) : Pack := ((p, u p), Z u p)

def invTime (c : Cell) := Real.exp (-c.1.t)
def arg (c : Cell) := (((1 : ℝ), c.1.ap.w, (1 : ℝ)), c.2) -- parameters (scale, depth, lapse); state

/-- Depth matrix at scri: projection away from last Weyl component. -/
def P : Mat := State.symBlock 1 0 0

/-- Coefficients of the conormal derivatives in `rest`. -/
def B (i : Fin 4) (c : Cell) : Mat :=
  let t := invTime c ^ 2 • apLaw.A 0 (arg c)
  if i = 3 then t + invTime c • c.2.conRad c.1.ap.w 1
  else if i = 0 then t
  else invTime c • apLaw.A i (arg c)

/-- Full matrices (coefficients on the `dir` frame). -/
def principal (i : Fin 4) (c : Cell) : Mat :=
  (if i = 3 then P else 0) + factor i c.1 • B i c

def rest (z : Pack) : State :=
  (∑ i, B i z.1 (z.2 i)) + invTime z.1 • apLaw.F (arg z.1)

/-- Zeroth-order term of the linearization. -/
def reaction (z : Pack) : Mat :=
  (fderiv ℝ rest z).comp ((ContinuousLinearMap.inr ℝ Pt State).prod 0)

/-- Closed region of cells with strict regularity and speed margins. -/
def Apt (c : Cell) : Prop :=
  0 ≤ c.1.x ∧
  1 / 2 ≤ c.2.det c.1.ap.w ∧
  -(3 / 4) * c.1.x * invTime c ^ 2 ≤ c.2.speed c.1.ap.w 1

lemma Apt.good {c : Cell} (h : Apt c) : c.2.Good c.1.ap.w 1 :=
  ⟨zero_lt_one, lt_of_lt_of_le (by norm_num) h.2.1⟩

def pull (s : Raw) (p : Pt) := s p.ap

/-- A radial segment to depth zero. -/
def ray (p : Pt) (x : ℝ) : Pt := ((p.t, x), p.q)

structure Window (w : Wing) (a : ℝ) (K : Set Pt) : Prop where
  compact : IsCompact K
  sub (p) : p ∈ K → p ∈ w.core a ∨ Scri w a p
  radial (p) : p ∈ K → w = .past → ∀ x ∈ Icc 0 p.x, ray p x ∈ K

/-- The properties we use of the limiting base `u` and defect `v`. -/
structure Variation (w : Wing) (a : ℝ) (u v : Field) : Prop where
  base (p) : p ∈ w.core a → ContDiffAt ℝ 1 u p
  delta (p) : p ∈ w.core a → ContDiffAt ℝ 1 v p
  apt (p) : p ∈ w.core a → Apt (p, u p)
  eqn (p) : p ∈ w.core a →
    (∑ i, principal i (p, u p) ((dir i).D v p)) + reaction (pack u p) (v p) = 0
  collar (p) : p ∈ w.core a → (w = .past → Real.exp p.t < 2 * a) →
    (w = .future → 0.95 < p.x) → v p = 0
  radial_spin (p) : p ∈ w.core a → ∀ r : ℝ, 0 < r → v (p.1, r • p.q) = v p
  envelope {K} : Window w a K → ∃ C, ∀ p ∈ K ∩ w.core a,
    ‖pack u p‖ ≤ C ∧ ‖v p‖ ≤ C ∧ (w = .past → ‖P (v p)‖ ≤ C * p.x)

/-! ### Regularity -/

variable {c : Cell} {z : Pack}

lemma factor_cd (i) : ContDiff ℝ 1 (factor i) := by
  unfold factor
  split <;> [exact contDiff_fst.snd; exact contDiff_const]

lemma Apt.dom (h : Apt c) : arg c ∈ apLaw.dom :=
  (apLaw_dom ..).mpr h.good

lemma depth_cd : ContDiff ℝ 1 (fun c : Cell => c.1.ap.w) :=
  (contDiff_ap.comp contDiff_fst).fst.snd

lemma arg_cd : ContDiff ℝ 1 arg :=
  (contDiff_const.prodMk (depth_cd.prodMk contDiff_const)).prodMk contDiff_snd

lemma invTime_cd : ContDiff ℝ 1 invTime := contDiff_fst.fst.fst.neg.exp

lemma con_cd (i) : ContDiff ℝ 1 (con i) :=
  (factor_cd i).smul (dir i).contDiff

lemma apt_closed : IsClosed {c | Apt c} := by
  refine (isClosed_le continuous_const continuous_fst.fst.snd).inter ?_
  refine (isClosed_le continuous_const (continuous_iff_continuousAt.mpr
    (fun _ => (contDiffAt_snd.state_det depth_cd.contDiffAt).continuousAt))).isClosed_le
    (((continuous_const.mul continuous_fst.fst.snd).mul (invTime_cd.continuous.pow 2)).continuousOn) ?_
  intro c hc
  exact (contDiffAt_snd.ap_speed depth_cd.contDiffAt contDiffAt_const
    ⟨zero_lt_one, lt_of_lt_of_le (by norm_num) hc⟩).continuousAt.continuousWithinAt

lemma B_cd (h : Apt c) (i) : ContDiffAt ℝ 1 (B i) c := by
  have hm := invTime_cd.contDiffAt (x := c)
  have ha (j) : ContDiffAt ℝ 1 (fun y => apLaw.A j (arg y)) c :=
    (((apLaw_sound.cd_A j).contDiffAt (apLaw_sound.op.mem_nhds h.dom)).of_le
      (by simp)).comp c arg_cd.contDiffAt
  have ht := (hm.pow 2).smul (ha 0)
  unfold B
  split
  · exact ht.add (hm.smul (contDiffAt_snd.ap_conRad
      depth_cd.contDiffAt contDiffAt_const h.good))
  split
  · exact ht
  · exact hm.smul (ha i)

lemma principal_cd (h : Apt c) (i) : ContDiffAt ℝ 1 (principal i) c :=
  contDiffAt_const.add (((factor_cd i).comp contDiff_fst).contDiffAt.smul (B_cd h i))

lemma rest_cd (h : Apt z.1) : ContDiffAt ℝ 1 rest z := by
  refine (ContDiffAt.sum (fun i _ => ((B_cd h i).comp z contDiffAt_fst).clm_apply
    (((ContinuousLinearMap.proj i : Row4 →L[ℝ] State).contDiff.comp contDiff_snd).contDiffAt))).add ?_
  exact ((invTime_cd.comp contDiff_fst).contDiffAt.smul
    (((apLaw_sound.cd_F.contDiffAt (apLaw_sound.op.mem_nhds h.dom)).of_le
      (by simp)).comp z (arg_cd.comp contDiff_fst).contDiffAt))

lemma reaction_cont (h : Apt z.1) : ContinuousAt reaction z :=
  ((rest_cd h).continuousAt_fderiv one_ne_zero).clm_comp continuousAt_const

lemma frechet (h : Apt z.1) (v : State) (y : Row4) :
    fderiv ℝ rest z ((0, v), y) =
      (∑ i, B i z.1 (y i)) + reaction z v := by
  let L : Row4 →L[ℝ] State :=
    ∑ i, (B i z.1).comp (ContinuousLinearMap.proj i)
  have r : HasFDerivAt (fun y => rest (z.1, y)) L z.2 :=
    (L.hasFDerivAt.add_const _).congr_of_eventuallyEq (.of_forall fun y => by
      simp only [rest, L, sum_apply]; rfl)
  have e := (((rest_cd h).differentiableAt one_ne_zero).hasFDerivAt.comp
    (f := fun y => (z.1, y)) z.2
    ((hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id _))).unique r
  have e' : fderiv ℝ rest z (0, y) = L y := DFunLike.congr_fun e y
  rw [show (((0, v), y) : Pack) = (0, y) + ((0, v), 0) from
    Prod.ext (zero_add _).symm (add_zero _).symm, map_add, e']
  unfold L
  rw [sum_apply]
  rfl

lemma principal_sum (u : Field) (p : Pt) (a : State) :
    (∑ i, principal i (p, a) ((dir i).D u p)) =
      P (Dir.X.D u p) + ∑ i, B i (p, a) (Z u p i) := by
  simp only [principal, Z, con, Dir.D, add_apply, smul_apply, map_smul,
    Finset.sum_add_distrib]
  congr 1
  rw [Fin.sum_univ_four]
  simp [dir]

lemma linearize (u v : Field) (p : Pt) (h : Apt (p, u p)) :
    P (Dir.X.D v p) + fderiv ℝ rest (pack u p) ((0, v p), Z v p) =
    (∑ i, principal i (p, u p) ((dir i).D v p)) + reaction (pack u p) (v p) := by
  rw [frechet h, principal_sum, add_assoc]
  rfl

/-! ### Symbol signs -/

lemma time (c : Cell) :
    principal 0 c = invTime c ^ 2 • apLaw.A 0 (arg c) := by
  simp [principal, B, factor]

lemma angular (c : Cell) {i : Fin 4} (ht : i ≠ 0) (hx : i ≠ 3) :
    principal i c = invTime c • apLaw.A i (arg c) := by
  simp [principal, B, factor, ht, hx]

lemma depth (c : Cell) :
    principal 3 c = apLaw.A 3 (arg c) + c.1.x • principal 0 c := by
  rw [time, arg, apLaw_A3]
  change P + c.1.x • (_ + _) = _
  rw [smul_add, add_comm (c.1.x • (_ ^ 2 • _)), smul_smul c.1.x (invTime c), ← add_assoc]
  rfl

lemma sym (h : Apt c) (i : Fin 4) (v w : State) :
    apLaw.H (principal i c v) w = apLaw.H (principal i c w) v := by
  rw [apLaw_sound.energy.1 _ v]
  have e (j) := apLaw_sound.sym j (arg c) h.dom v w
  rcases eq_or_ne i 0 with rfl | ht
  · simp only [time, smul_apply, map_smul, e]
  rcases eq_or_ne i 3 with rfl | hx
  · simp only [depth, time, add_apply, smul_apply, map_add, map_smul, e]
  · simp only [angular _ ht hx, smul_apply, map_smul, e]

lemma time_nonneg (c : Cell) (v : State) :
    0 ≤ apLaw.H (principal 0 c v) v := by
  rw [time, smul_apply, map_smul, smul_apply, smul_eq_mul]
  exact mul_nonneg (sq_nonneg _) (apLaw_A0_nonneg 1 _ _ zero_lt_one _)

/-- Positivity for normals in an open cone. -/
lemma cone_pos (h : Apt c) {d : ℝ} (hd : -c.1.x / 4 < d)
    {v : State} (hv : v ≠ 0) :
    0 < apLaw.H (principal 3 c v) v + d * apLaw.H (principal 0 c v) v := by
  let slope := -(c.1.x + d) * invTime c ^ 2
  have cut : slope < c.2.speed c.1.ap.w 1 :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_right (by rarith [hd])
      (pow_pos (Real.exp_pos _) _)) h.2.2
  have e : apLaw.graph slope (arg c) = principal 3 c + d • principal 0 c := by
    rw [Law.graph, depth, add_assoc, ← add_smul, time, smul_smul]
    unfold slope
    rw [neg_mul, neg_smul, sub_neg_eq_add]
  have hp : 0 < apLaw.H (apLaw.graph slope (arg c) v) v :=
    (apLaw_timely 1 h.good cut).2 _ hv
  rwa [e, add_apply, smul_apply, map_add, map_smul, add_apply, smul_apply,
    smul_eq_mul] at hp

/-! ### Pullback of the law -/

variable {s : Raw} {p : Pt}

lemma coord (hs : DifferentiableAt ℝ s p.ap) (d : Pt) :
    fderiv ℝ (pull s) p d = fderiv ℝ s p.ap
      ((Real.exp p.t * d.t, p.x * (Real.exp (-p.t) * -d.t) + d.x * Real.exp (-p.t)),
        d.q) := by
  have h := hasFDerivAt_id (𝕜 := ℝ) p
  have ht := h.fst.fst
  have hp := (ht.exp.prodMk (h.fst.snd.mul ht.neg.exp)).prodMk h.snd
  rw [mul_comm d.x]
  exact DFunLike.congr_fun (hs.hasFDerivAt.comp (f := Pt.ap) p hp).fderiv d

lemma time_coord (hs : DifferentiableAt ℝ s p.ap) :
    Dir.T.D (pull s) p + p.x • Dir.X.D (pull s) p =
    Real.exp p.t • fderiv ℝ s p.ap (leg p.ap 0) := by
  rw [Dir.D, Dir.D, coord hs, coord hs, ← map_smul, ← map_add, ← map_smul]
  change fderiv ℝ s p.ap (((_ * 1, _ * (_ * -1) + 0 * _), 0) +
    p.x • ((_ * 0, _ * (_ * -0) + 1 * _), 0)) =
    fderiv ℝ s p.ap (_ • ((1, 0), 0))
  simp

lemma depth_coord (hs : DifferentiableAt ℝ s p.ap) (a : State) :
    Dir.X.D (pull s) p = invTime (p, a) • fderiv ℝ s p.ap (leg p.ap 3) := by
  rw [Dir.D, coord hs, ← map_smul]
  change fderiv ℝ s p.ap ((_ * 0, _ * (_ * -0) + 1 * _), 0) =
    fderiv ℝ s p.ap (Real.exp (-p.t) • ((0, 1), 0))
  simp

lemma angular_coord (hs : DifferentiableAt ℝ s p.ap) :
    Dir.H₁.D (pull s) p = fderiv ℝ s p.ap (leg p.ap 1) ∧
    Dir.H₂.D (pull s) p = fderiv ℝ s p.ap (leg p.ap 2) := by
  simp only [Dir.D, Dir.H₁_val, Dir.H₂_val, coord hs]
  have e (q : Q) :
      ((Real.exp p.t * 0, p.x * (Real.exp (-p.t) * -0) + 0 * Real.exp (-p.t)), q) =
      (0, q) := by simp
  exact ⟨congrArg (fderiv ℝ s p.ap) (e _), congrArg (fderiv ℝ s p.ap) (e _)⟩

lemma pull_sum (hs : DifferentiableAt ℝ s p.ap) (a : State) :
    (∑ i, principal i (p, a) ((dir i).D (pull s) p)) =
    invTime (p, a) • ∑ i, apLaw.A i (arg (p, a)) (fderiv ℝ s p.ap (leg p.ap i)) := by
  have et :
      principal 0 (p, a) (Dir.T.D (pull s) p) =
        invTime (p, a) • apLaw.A 0 (arg (p, a)) (fderiv ℝ s p.ap (leg p.ap 0))
        - p.x • principal 0 (p, a) (Dir.X.D (pull s) p) := by
    rw [eq_sub_iff_add_eq, ← map_smul, ← map_add, time_coord hs,
      time, smul_apply, map_smul, smul_smul, sq, mul_assoc]
    rw [show invTime (p, a) * Real.exp p.t = 1 from
      (Real.exp_add _ _).symm.trans (by rw [neg_add_cancel, Real.exp_zero]), mul_one]
  simp only [Fin.sum_univ_four, dir, quad_0, quad_1, quad_2, quad_3]
  rw [et, (angular_coord hs).1, (angular_coord hs).2, depth_coord hs a, depth,
    angular _ (by decide : (1 : Fin 4) ≠ 0) (by decide),
    angular _ (by decide : (2 : Fin 4) ≠ 0) (by decide)]
  simp only [add_apply, smul_apply]
  simp only [map_smul, smul_add]
  abel

lemma pull_eq {S : Pt → Prop} (h : Works S s) (g : Safe S s)
    (hp : S p) (hx : 0 ≤ p.x) :
    Apt (p, pull s p) ∧ DifferentiableAt ℝ (pull s) p ∧
    P (Dir.X.D (pull s) p) + rest (pack (pull s) p) = 0 := by
  have hs := (h.cd p hp).self_of_nhds.differentiableAt (by simp)
  refine ⟨⟨hx, (g p hp).1, ?_⟩, hs.comp p
    ((contDiffAt_ap (k := 1) p).differentiableAt one_ne_zero), ?_⟩
  · have e : invTime (p, pull s p) ^ 2 = Real.exp (-2 * p.t) := by
      rw [sq, invTime, ← Real.exp_add]
      exact congrArg Real.exp (show -p.t + -p.t = _ by ring)
    rw [e]
    exact (g p hp).2
  · unfold rest pack
    rw [← add_assoc, ← principal_sum, pull_sum hs, ← smul_add]
    change _ • apRes 1 (fun _ => 1) s p.ap = 0
    rw [((h.full p hp).reduced hs).res, smul_zero]

end Law

/-! ## Compactness -/

section Compactness
open SmoothBranching.Ultra Quad

variable {k : ℕ} {θ : Quad}

section
variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Twin bounds around the quadruple. -/
def AllPairs (θ : Quad) (k : ℕ) (f : Hy (Four → E → F)) (x : Hy E) : Prop :=
  ∀ i j, ∃ d : Hy ℝ, θ.Pace i j d ∧ Twin d k 1 (fun b => f (cond b j i)) x

variable {f : Hy (Four → E → F)} {x : Hy E}

lemma AllPairs.loose [ProperSpace F] (h : AllPairs θ k f x) :
    θ.Loose (fun i => f i x) := by
  let i : Four := (false, false)
  obtain ⟨_, _, h0⟩ := h i i
  obtain ⟨C, _, hC⟩ := Budget.bound_base.mp h0.left.val
  obtain ⟨z, hz⟩ := exists_near_of_norm_le (x := f i x) (C := C)
    (hC.mono fun h => by simpa using h)
  apply Loose.of_bound (x := z)
  · intro j
    obtain ⟨_, hd, h⟩ := h i j
    apply hz.trans_dist
    simpa only [dist_eq_norm, near_zero_iff] using!
      (Budget.bound_base.mp h.pair.val).trans_strict hd.small
  · intro b
    obtain ⟨_, hd, h⟩ := h (b, true) (b, false)
    exact (Budget.bound_base.mp h.pair.val).trans (hd.same rfl)

lemma AllPairs.diff (h : AllPairs θ (k + 1) f x) :
    AllPairs θ k (fun i => fderiv ℝ (f i)) x := by
  intro i j
  obtain ⟨d, hd, h⟩ := h i j
  exact ⟨_, hd, h.fderiv⟩

lemma fieldBounds {z : E} (h : ∀ y : Hy E, Near (𝓝 z) y → AllPairs θ k f y) :
    θ.FieldBounds k f z where
  base i y hy := by
    obtain ⟨_, _, h⟩ := h y hy i i
    exact ⟨h.left.cd, Budget.bound_base.mp h.left.bound⟩
  rate i y hy := by
    obtain ⟨_, hd, h⟩ := h y hy (i, true) (i, false)
    exact (Budget.bound_base.mp h.pair.sub_jet.bound).trans (hd.same rfl)

end

/-! ### Interior -/

namespace Input
open SmoothBranching.Ultra.Extensions

variable {w : Wing} {a : ℝ} {s : Hy (Four → Raw)} {p : Pt}

lemma chart_near {y : Hy AP.Pt} (hy : Near (𝓝 p.ap) y) :
    Near (𝓝 p) (fromAP y) ∧ Ev ((fromAP y).ap = y) :=
  ⟨by simpa only [fromAP_ap] using hy.map_nhds (continuousAt_fromAP p.ap_v_pos),
    ((hy.fst.fst.ev_pos p.ap_v_pos).mono fun hy => ap_fromAP hy)⟩

lemma chart (hp : p ∈ w.core a) :
    ∀ᶠ y in 𝓝 p.ap, ∃ z ∈ w.core a, z.ap = y := by
  refine eventually_iff_near.mpr fun y hy => ?_
  obtain ⟨hz, e⟩ := chart_near hy
  exact ((hz.open (w.isOpen_core a) hp).and e).mono fun h => ⟨_, h⟩

def u (s : Hy (Four → Raw)) := pull (limitFn s)
def v (θ : Quad) (s : Hy (Four → Raw)) := pull (θ.deltaFn s)

variable (h : Input w a k θ s)
include h

lemma round (hp : p ∈ w.core a) (y : Hy AP.Pt) (hy : Near (𝓝 p.ap) y) :
    AllPairs θ (k + 1) s y := by
  intro i j
  obtain ⟨d, hd, h⟩ := h.bounds i j
  obtain ⟨hz, e⟩ := chart_near hy
  refine ⟨d, hd, (Twin.unzoom ?_ hz hp.2.1.1.ne').congr_point e⟩
  exact h _ (.inl hp) _ hz (hz.open (w.isOpen_core a) hp)

lemma raw (hp : p ∈ w.core a) :
    θ.HasDefectAt k s (limitFn s) (θ.deltaFn s) p.ap := by
  apply (fieldBounds (h.round hp)).ascoli_of_near
  filter_upwards [chart hp]
  rintro _ ⟨z, hz, rfl⟩
  exact (h.round hz _ (.const _)).loose.near

lemma defect (hp : p ∈ w.core a) :
    θ.HasDefectAt 1 (fun i => pull (s i)) (u s) (v θ s) p :=
  ((h.raw hp).of_le h.order).pre (contDiffAt_ap p)

lemma apt (hp : p ∈ w.core a) : Apt (p, u s p) := by
  let i : Four := (false, false)
  exact ((Near.const p).prodMk ((h.defect hp).near i)).closed apt_closed
    (h.works.mono fun g => (pull_eq (g i).1 (g i).2 (Wing.core_domain hp)
      hp.2.1.1.le).1)

/-- Interior linearization. For the jet computation at a point we can
freeze the conormal frame. -/
lemma interior (hp : p ∈ w.core a) :
    (∀ i, Near (𝓝 (pack (u s) p)) (pack (pull (s i)) p)) ∧
    (∑ i, principal i (p, u s p) ((dir i).D (v θ s) p))
      + reaction (pack (u s) p) (v θ s p) = 0 := by
  have hu := h.defect hp
  have hd := hu.fderiv_right (m := 0) le_rfl
  let Y : (Pt →L[ℝ] State) →L[ℝ] Row4 :=
    .pi (fun i => ContinuousLinearMap.apply ℝ State (con i p))
  have hk := (((HasDefectAt.fixed contDiffAt_id).hasDefectAt.prodMk
    (hu.of_le (Nat.zero_le _))).prodMk (hd.clm Y))
  refine ⟨hk.near, ?_⟩
  have hr := hk.post (rest_cd (z := pack (u s) p) (h.apt hp)) (by simp)
  have hx := hd.clm ((-P).comp (ContinuousLinearMap.apply ℝ State (Dir.X.val p)))
  rw [← linearize _ _ _ (h.apt hp), ← neg_eq_iff_add_eq_zero]
  refine hx.delta_eq.symm.trans (Eq.trans (hx.loose.delta_congr ?_) hr.delta_eq)
  intro i
  exact h.works.mono fun g => neg_eq_iff_add_eq_zero.mpr
    (pull_eq (g i).1 (g i).2 (Wing.core_domain hp) hp.2.1.1.le).2.2

/-! ### Conormal estimates -/

omit h

lemma center (p : Pt) : p.zoom p = p := by simp [Pt.zoom]

def rows (z : Pt × (Pt →L[ℝ] State)) : Row4 :=
  fun i => z.2 ((dir i).val z.1)

lemma rows_cd : ContDiff ℝ 1 rows :=
  contDiff_pi.mpr fun i =>
    contDiff_snd.clm_apply ((dir i).contDiff.comp contDiff_fst)

lemma zoom_rows (f : Field) (hf : DifferentiableAt ℝ f p) :
    rows (p, fderiv ℝ (f ∘ p.zoom) p) = Z f p := by
  have hf' : HasFDerivAt f (fderiv ℝ f p) (p.zoom p) := by
    rw [center]; exact hf.hasFDerivAt
  have hi := hasFDerivAt_id (𝕜 := ℝ) p
  have hx := (((hi.fst.snd.const_add 1).sub_const p.x).const_mul p.x)
  have hy := hf'.comp p ((hi.fst.fst.prodMk hx).prodMk hi.snd)
  funext i
  let d := (dir i).val p
  refine (DFunLike.congr_fun hy.fderiv d).trans (congrArg (fderiv ℝ f p) ?_)
  change ((d.t, p.x * d.x), d.q) = con i p
  rcases eq_or_ne i 3 with rfl | hi
  · change (((0 : ℝ), p.x * 1), (0 : Q)) = p.x • (((0 : ℝ), (1 : ℝ)), (0 : Q))
    simp
  · have dx : d.x = 0 := by fin_cases i <;> first | rfl | exact absurd rfl hi
    rw [con, factor, ite_eq_right hi, one_smul]
    exact Prod.ext (Prod.ext rfl (show p.x * d.x = d.x by rw [dx, mul_zero])) rfl

include h

def force (s : Raw) (p : Pt) := -rest (pack (pull s) p)

/-- Pack and projected depth force are loose on approach to past scri. -/
lemma conormal {z : Pt} (hz : z ∈ w.core a ∨ Scri w a z)
    {p : Hy Pt} (hp : Near (𝓝 z) p) (hc : Ev (p ∈ w.core a)) :
    θ.Loose (fun i => pull (s i) p) ∧
    θ.Loose (fun i => pack (pull (s i)) p) ∧
    θ.Loose (fun i => force (s i) p) := by
  have g (i) : Ev (Apt (p, pull (s i) p) ∧ DifferentiableAt ℝ (pull (s i)) p) := by
    filter_upwards [h.works, hc] with _ hg hp
    obtain ⟨h₁, h₂, _⟩ := pull_eq (hg i).1 (hg i).2 (Wing.core_domain hp) hp.2.1.1.le
    exact ⟨h₁, h₂⟩
  have lp : θ.Loose (fun _ => p) :=
    (Smooth.of_trivial (fun _ => hp) (fun _ => .of_forall rfl)).toLoose
  have r : AllPairs θ (k + 1) (fun i => pull (s i) ∘ p.zoom) p := by
    intro i j
    obtain ⟨d, hd, h⟩ := h.bounds i j
    exact ⟨d, hd, h _ hz _ hp hc⟩
  have lu : θ.Loose (fun i => pull (s i) p) := by
    simpa only [Function.comp_apply, center] using r.loose
  have lz : θ.Loose (fun i => Z (pull (s i)) p) :=
    ((lp.prod r.diff.loose).post rows_cd.contDiffAt).congr fun i =>
      (g i).mono fun hi => zoom_rows _ hi.2
  have lk : θ.Loose (fun i => pack (pull (s i)) p) := (lp.prod lu).prod lz
  refine ⟨lu, lk, lk.post (rest_cd ?_).neg⟩
  exact (lk.near (false, false)).fst.closed apt_closed ((g _).mono fun hi => hi.1)

/-! ### Past trace -/

omit h

/-- Difference of the two slopes (before passing to standard part). -/
def jump (e : ℝ) (q : Four → State) :=
  e⁻¹ • (q (true, true) - q (true, false))
  - e⁻¹ • (q (false, true) - q (false, false))

lemma jump_near {q : Hy (Four → State)} (hq : θ.Loose q) :
    Near (𝓝 (θ.delta q)) (jump θ.ε q) :=
  (hq.secant true).sub (hq.secant false)

def amp (s : Four → Raw) (e : ℝ) (p : Pt) := jump e (fun i => pull (s i) p)

def rhs (s : Four → Raw) (e : ℝ) (p : Pt) := jump e (fun i => force (s i) p)

variable {K : Set Pt}

include h in
lemma uniform (hw : Window w a K) :
    ∃ C, Ev (∀ p ∈ K ∩ w.core a, ‖pack (pull (s (false, false))) p‖ ≤ C ∧
      ‖amp s θ.ε p‖ ≤ C ∧ ‖rhs s θ.ε p‖ ≤ C) := by
  let m : Hy (Pt → ℝ) := fun p =>
    max ‖pack (pull (s (false, false))) p‖ (max ‖amp s θ.ε p‖ ‖rhs s θ.ε p‖)
  have b (p : Hy Pt) (hp : Ev (p ∈ K ∩ w.core a)) : m p ≲ 1 := by
    obtain ⟨z, hz, n⟩ := hw.compact.exists_near (hp.mono fun h => h.1)
    obtain ⟨hu, hp, hf⟩ := h.conormal (hw.sub z hz) n (hp.mono fun h => h.2)
    obtain ⟨C, _, hC⟩ := ((hp.near (false, false)).norm.max
      ((jump_near hu).norm.max (jump_near hf).norm)).bounded
    exact Bound.of_at C (hC.mono fun h => by rw [abs_one, mul_one]; exact h.le)
  obtain ⟨C, _, hC⟩ := uniformizeBound _ m (fun _ => 1) b
  refine ⟨C, hC.mono fun h p hp => ?_⟩
  have h := h p hp
  rw [abs_one, mul_one] at h
  simpa only [m, max_le_iff] using ((le_abs_self _).trans h)

/-- Compare to the jump at past scri. Reversing depth so we only
need the force bound down to (but excluding) depth zero. -/
lemma past_mvt (hw : Window .past a K) {s : Four → Raw}
    (hs : ∀ i, Works (Wing.past.domain a) (s i) ∧ Safe (Wing.past.domain a) (s i))
    {e C : ℝ} (hb : ∀ p ∈ K ∩ Wing.past.core a, ‖rhs s e p‖ ≤ C)
    (hp : p ∈ K ∩ Wing.past.core a) :
    ‖P (amp s e (ray p 0)) - P (amp s e p)‖ ≤ C * p.x := by
  have xpos := hp.2.2.1.1
  let f := fun x => P (amp s e (ray p x))
  let g := fun x => rhs s e (ray p x)
  have hd (x : ℝ) (hx : x ∈ Icc 0 p.x) : HasDerivAt f (g x) x := by
    have hz : Wing.past.domain a (ray p x) :=
      ⟨hp.2.1.le, ⟨hx.1, hx.2.trans hp.2.2.1.2.le⟩, hp.2.2.2⟩
    have dr : HasDerivAt (ray p) (Dir.X.val (ray p x)) x :=
      ((hasDerivAt_const x p.t).prodMk (hasDerivAt_id x)).prodMk (hasDerivAt_const x p.q)
    have d (i) : HasDerivAt (fun x => P (pull (s i) (ray p x)))
        (force (s i) (ray p x)) x := by
      obtain ⟨_, hc, he⟩ := pull_eq (hs i).1 (hs i).2 hz hx.1
      rw [force, ← eq_neg_iff_add_eq_zero.mpr he]
      exact P.hasFDerivAt.comp_hasDerivAt _ (hc.hasFDerivAt.comp_hasDerivAt _ dr)
    simp only [f, amp, jump, map_sub, map_smul]
    exact (((d _).sub (d _)).const_smul e⁻¹).sub (((d _).sub (d _)).const_smul e⁻¹)
  have mvt : ‖f (p.x - p.x) - f (p.x - 0)‖ ≤ C * (p.x - 0) := by
    refine norm_image_sub_le_of_norm_deriv_le_segment'
      (f := fun x => f (p.x - x)) (f' := fun x => -g (p.x - x))
      ?_ ?_ p.x (right_mem_Icc.mpr xpos.le)
    · intro x hx
      exact ((hd _ ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩).comp_const_sub p.x x).hasDerivWithinAt
    · intro x hx
      have lt := sub_pos.mpr hx.2
      have le := sub_le_self p.x hx.1
      rw [norm_neg]
      exact hb _ ⟨hw.radial _ hp.1 rfl _ ⟨lt.le, le⟩, hp.2.1,
        ⟨lt, le.trans_lt hp.2.2.1.2⟩, hp.2.2.2⟩
  rw [sub_self, sub_zero] at mvt
  exact mvt

include h

lemma envelope (hw : Window w a K) :
    ∃ C, ∀ p ∈ K ∩ w.core a, ‖pack (u s) p‖ ≤ C ∧ ‖v θ s p‖ ≤ C ∧
      (w = .past → ‖P (v θ s p)‖ ≤ C * p.x) := by
  obtain ⟨C, hC⟩ := h.uniform hw
  refine ⟨C, fun p hp => ?_⟩
  have lv : Near (𝓝 (v θ s p)) (amp s θ.ε p) := jump_near (h.defect hp.2).loose
  refine ⟨((h.interior hp.2).1 (false, false)).norm.le (.const _) (hC.mono fun g => (g p hp).1),
    lv.norm.le (.const _) (hC.mono fun g => (g p hp).2.1), ?_⟩
  rintro rfl
  have l0 : Near (𝓝 0) (amp s θ.ε (ray p 0)) := by
    have hs := h.scri (ray p 0) ⟨rfl, hp.2.1, rfl, hp.2.2.2⟩
    rw [← hs.zero]
    exact jump_near hs.toLoose
  rw [← norm_neg, ← zero_sub, ← map_zero P]
  exact (((Near.const P).clm_apply l0).sub ((Near.const P).clm_apply lv)).norm.le (.const _)
    ((h.works.and hC).mono fun g => past_mvt hw g.1 (fun _ hp => (g.2 _ hp).2.2) hp)

lemma variation : Variation w a (u s) (v θ s) where
  base p hp := by simpa only [Nat.cast_one] using (h.defect hp).cd
  delta p hp := by simpa only [Nat.cast_one] using (h.defect hp).cd_defect
  apt _ hp := h.apt hp
  eqn _ hp := (h.interior hp).2
  collar p hp h₁ h₂ := (h.collar p hp h₁ h₂).zero
  radial_spin p hp r hr := by
    refine ((h.defect hp).loose.delta_congr ?_).symm
    intro i
    refine h.works.mono fun g => Eq.symm ?_
    rw [← Complex.coe_smul]
    exact ((g i).1.equiv p (Wing.core_domain hp) r (by exact_mod_cast hr.ne')).trans
      (State.turn_real_eq hr.ne' _)
  envelope := h.envelope

end Input

end Compactness

/-! ## Uniqueness -/

section Uniqueness

variable {p : Pt} {u v : Field} {w : Wing} {a : ℝ} {z : Pack}

/-! ### Derivative of principal coefficient -/

/-- Derivative along the corresponding direction. -/
def along (i : Fin 4) (z : Pack) : Mat :=
  fderiv ℝ (B i) z.1 (con i z.1.1, z.2 i) +
  (dir i).D (factor i) z.1.1 • B i z.1

/-- Error coefficient in the divergence identity. -/
def drift (z : Pack) : Mat :=
  (∑ i, along i z) - (2 : ℝ) • reaction z

lemma along_cont (h : Apt z.1) (i) : ContinuousAt (along i) z := by
  have fd : ContinuousAt ((dir i).D (factor i)) z.1.1 :=
    ((dir i).cd_D (k := 0) (by rw [zero_add]; exact (factor_cd i).contDiffAt)).continuousAt
  have hb := B_cd h i
  exact (((hb.continuousAt_fderiv one_ne_zero).comp continuousAt_fst).clm_apply
    (((con_cd i).continuous.continuousAt.comp continuousAt_fst.fst).prodMk
      ((continuousAt_apply i _).comp continuousAt_snd))).add
    (((fd.comp continuousAt_fst).comp continuousAt_fst).smul (hb.continuousAt.comp continuousAt_fst))

lemma drift_cont (h : Apt z.1) : ContinuousAt drift z := by
  refine ContinuousAt.sub ?_ ((continuousAt_const (y := (2 : ℝ))).smul (reaction_cont h))
  exact tendsto_finsetSum _ (fun i _ => along_cont h i)

lemma along_eq (h : Apt (p, u p)) (hu : DifferentiableAt ℝ u p) (i) :
    (dir i).D (fun q => principal i (q, u q)) p = along i (pack u p) := by
  have hb := ((B_cd h i).differentiableAt one_ne_zero).hasFDerivAt.comp
    (f := fun q => (q, u q)) p ((hasFDerivAt_id _).prodMk hu.hasFDerivAt)
  have hf := ((factor_cd i).contDiffAt.differentiableAt (x := p) one_ne_zero).hasFDerivAt
  unfold Dir.D principal
  rw [fderiv_const_add]
  have e := DFunLike.congr_fun (hf.smul hb).fderiv ((dir i).val p)
  refine e.trans ?_
  simp only [along, pack, Z, con, map_smul]
  rw [← Prod.smul_mk, map_smul]
  rfl

/-! ### Raw energy divergence -/

def qform (M : Mat) (v : State) := apLaw.H (M v) v

def flux (u v : Field) (i) (p : Pt) := qform (principal i (p, u p)) (v p)

namespace Variation

variable (V : Variation w a u v) (hp : p ∈ w.core a)
include V hp

lemma pm_cd (i : Fin 4) : ContDiffAt ℝ 1 (fun q => principal i (q, u q)) p :=
  (principal_cd (V.apt p hp) i).comp (f := fun q => (q, u q)) p (contDiffAt_id.prodMk (V.base p hp))

lemma flux_cd (i) : ContDiffAt ℝ 1 (flux u v i) p :=
  (apLaw.H.contDiff.contDiffAt.comp p
    ((V.pm_cd hp i).clm_apply (V.delta p hp))).clm_apply (V.delta p hp)

lemma flux_eq (i) :
    (dir i).D (flux u v i) p =
      2 * apLaw.H (principal i (p, u p) ((dir i).D v p)) (v p)
        + qform (along i (pack u p)) (v p) := by
  have hv := (V.delta p hp).differentiableAt one_ne_zero
  have hm := (V.pm_cd hp i).differentiableAt one_ne_zero
  unfold flux qform
  have hg := apLaw.H.differentiableAt.comp p (hm.clm_apply hv)
  simp only [Function.comp_def] at hg
  rw [(dir i).D_apply hg hv,
    (dir i).D_map _ (hm.clm_apply hv), (dir i).D_apply hm hv,
    along_eq (V.apt p hp) ((V.base p hp).differentiableAt one_ne_zero),
    map_add, add_apply, ← add_assoc, sym (V.apt p hp), ← two_mul]

lemma flux_sum :
    (∑ i, (dir i).D (flux u v i) p) = qform (drift (pack u p)) (v p) := by
  simp only [V.flux_eq hp, Finset.sum_add_distrib, qform]
  rw [← Finset.mul_sum, ← sum_apply, ← map_sum, ← sum_apply, ← map_sum, ← sum_apply,
    eq_neg_of_add_eq_zero_left (V.eqn p hp)]
  simp only [drift, sub_apply, smul_apply, map_neg, map_sub, map_smul, neg_apply, smul_eq_mul]
  ring

end Variation

/-! ### Weighted current -/

def tau : Pt →L[ℝ] ℝ :=
  ((.fst ℝ _ _ : ℝ × ℝ →L[ℝ] ℝ) + .snd ℝ _ _).comp (.fst ℝ _ _)

def rho (m : ℝ) (p) := Real.exp (-m * tau p)

lemma rho_cd (m) : ContDiff ℝ 1 (rho m) :=
  (contDiff_const.mul tau.contDiff).exp

def weighted (u v : Field) (m : ℝ) (i) (p : Pt) := rho m p * flux u v i p

def current (u v : Field) (m : ℝ) : Current
  | .time => weighted u v m 0
  | .one => weighted u v m 1
  | .two => weighted u v m 2
  | .depth => weighted u v m 3

lemma tau_sum (p : Pt) (f : Fin 4 → ℝ) :
    (∑ i, tau ((dir i).val p) * f i) = f 3 + f 0 := by
  simp only [Fin.sum_univ_four, dir, quad_0, quad_1, quad_2, quad_3, Dir.H₁_val, Dir.H₂_val]
  change (1 + 0) * f 0 + (0 + 0) * f 1 + (0 + 0) * f 2 + (0 + 1) * f 3 = _
  simp [add_comm]

namespace Variation

variable (V : Variation w a u v) (hp : p ∈ w.core a)
include V hp

lemma regular (m) : (current u v m).Regular p := by
  have h (i) := (rho_cd m).contDiffAt.mul (V.flux_cd hp i)
  rintro (_|_|_|_) <;> exact h _

lemma weighted_eq (m : ℝ) (i) :
    (dir i).D (weighted u v m i) p =
      rho m p * ((dir i).D (flux u v i) p - m * (tau ((dir i).val p) * flux u v i p)) := by
  have hr := ((tau.hasFDerivAt (x := p)).const_mul (-m)).exp
  have hf := (V.flux_cd hp i).differentiableAt one_ne_zero
  have e := DFunLike.congr_fun (hr.mul hf.hasFDerivAt).fderiv ((dir i).val p)
  refine e.trans ?_
  simp only [add_apply, smul_apply, smul_eq_mul, rho, Dir.D]
  ring

lemma divergence (m : ℝ) :
    (current u v m).div p =
      rho m p * (qform (drift (pack u p)) (v p) - m * (flux u v 3 p + flux u v 0 p)) := by
  have e : (current u v m).div p = ∑ i, (dir i).D (weighted u v m i) p := by
    rw [Fin.sum_univ_four, Current.div, add_assoc (Dir.X.D _ _), add_assoc (Dir.X.D _ _)]
    exact add_comm ..
  rw [e]
  simp only [V.weighted_eq hp, ← Finset.mul_sum, Finset.sum_sub_distrib, tau_sum, V.flux_sum hp]

end Variation

/-! ### Absorption on compact ranges -/

def bulk (z : Pack) (d : State) :=
  qform (principal 3 z.1) d + qform (principal 0 z.1) d

lemma bulk_pos (h : Apt z.1) {d : State} (hd : d ≠ 0) : 0 < bulk z d := by
  have e := cone_pos h (d := 1) (by rarith [h.1]) hd
  rw [one_mul] at e
  exact e

lemma qform_smul (M : Mat) (r : ℝ) (d : State) :
    qform M (r • d) = r ^ 2 * qform M d := by
  simp only [qform, map_smul, smul_apply, smul_eq_mul, sq, mul_assoc]

def rangePack (C : ℝ) : Set Pack :=
  Metric.closedBall 0 C ∩ {z | Apt z.1}

lemma compact_rangePack (C) : IsCompact (rangePack C) :=
  (isCompact_closedBall _ _).inter_right (apt_closed.preimage continuous_fst)

lemma absorb (w : Wing) (C : ℝ) :
    ∃ m, ∀ z ∈ rangePack C, ∀ d,
      orientation w * (qform (drift z) d - m * bulk z d) ≤ 0 := by
  let F (x : Pack × State) := orientation w * qform (drift x.1) x.2 / bulk x.1 x.2
  have ht : ContinuousOn F (rangePack C ×ˢ Metric.sphere 0 1) := by
    intro x hx
    have hc := hx.1.2
    have q (M : Pack → Mat) (hm : ContinuousAt M x.1) :
        ContinuousAt (fun y : Pack × State => qform (M y.1) y.2) x :=
      (apLaw.H.continuous.continuousAt.comp
        ((hm.comp continuousAt_fst).clm_apply continuousAt_snd)).clm_apply continuousAt_snd
    have p i := q _ ((principal_cd hc i).continuousAt.comp continuousAt_fst)
    exact ((continuousAt_const.mul (q _ (drift_cont hc))).div ((p 3).add (p 0))
      (bulk_pos hc (fun he => by have := hx.2; simp [he] at this)).ne').continuousWithinAt
  obtain ⟨M, hm⟩ := ((compact_rangePack C).prod (isCompact_sphere _ _)).bddAbove_image ht
  refine ⟨orientation w * M, fun z hz d => ?_⟩
  rcases eq_or_ne d 0 with rfl | hd
  · simp [bulk, qform]
  let r := ‖d‖⁻¹
  have hr : 0 < r := inv_pos.mpr (norm_pos_iff.mpr hd)
  have h : r • d ∈ Metric.sphere 0 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    exact norm_smul_inv_norm (𝕜 := ℝ) hd
  have hf : F (z, r • d) ≤ M := hm ⟨(z, r • d), ⟨hz, h⟩, rfl⟩
  have e := (div_le_iff₀ (bulk_pos hz.2 (smul_ne_zero hr.ne' hd))).mp hf
  apply nonpos_of_mul_nonpos_right _ (pow_pos hr 2)
  unfold bulk at e ⊢
  simp only [qform_smul] at e
  cases w <;> rw [orientation] at e ⊢ <;> rarith [e]

/-- Depth flux tends to zero at least linearly when the projected field
does. -/
lemma depth_rate (m C : ℝ) :
    ∃ R, ∀ z ∈ rangePack C, 0 < z.1.1.x → ∀ d, ‖d‖ ≤ C → ‖P d‖ ≤ C * z.1.1.x →
      rho m z.1.1 * qform (principal 3 z.1) d ≤ z.1.1.x * R := by
  let F (y : (Pack × State) × State) :=
    rho m y.1.1.1.1 * apLaw.H (y.2 + B 3 y.1.1.1 y.1.2) y.1.2
  let S := Metric.closedBall (0 : State) C
  have hc : IsCompact S := isCompact_closedBall ..
  have hf : ContinuousOn F ((rangePack C ×ˢ S) ×ˢ S) := by
    intro y hy
    have hB := (B_cd hy.1.1.2 3).continuousAt
    have h := ((hB.comp continuousAt_fst).comp continuousAt_fst).comp continuousAt_fst
    exact (((rho_cd m).continuous.continuousAt.comp continuousAt_fst.fst.fst.fst).mul
      ((apLaw.H.continuous.continuousAt.comp
        (continuousAt_snd.add (h.clm_apply continuousAt_fst.snd))).clm_apply
        continuousAt_fst.snd)).continuousWithinAt
  obtain ⟨R, hR⟩ := (((compact_rangePack C).prod hc).prod hc).bddAbove_image hf
  refine ⟨R, fun z hz hx d hd hP => ?_⟩
  have h : z.1.1.x⁻¹ • P d ∈ S := by
    unfold S
    rw [mem_closedBall_zero_iff, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hx.le), inv_mul_le_iff₀ hx]
    rwa [mul_comm]
  have bound : F ((z, d), z.1.1.x⁻¹ • P d) ≤ R :=
    hR ⟨((z, d), z.1.1.x⁻¹ • P d), ⟨⟨hz, mem_closedBall_zero_iff.mpr hd⟩, h⟩, rfl⟩
  have e : principal 3 z.1 d = z.1.1.x • (z.1.1.x⁻¹ • P d + B 3 z.1 d) := by
    rw [smul_add, smul_inv_smul₀ hx.ne']
    rfl
  rw [qform, e, map_smul, smul_apply, smul_eq_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left bound hx.le

/-! ### Summary for use in Stokes' formula -/

structure Dissipative (w : Wing) (R : ℝ) (j : Current) (v : Field) (p : Pt) : Prop where
  cd : j.Regular p
  div : orientation w * j.div p ≤ 0
  time : 0 ≤ j .time p
  depth : 0 ≤ j .depth p
  edge : j .time p ≤ 10 * p.x⁻¹ * j .depth p
  pos : v p ≠ 0 → 0 < j .depth p
  zero : v p = 0 → ∀ c, j c p = 0
  past : w = .past → j .depth p ≤ p.x * R

lemma Variation.dissipative (V : Variation w a u v) {K} (h : Window w a K) :
    ∃ R j, ∀ p ∈ K ∩ w.core a, Dissipative w R j v p := by
  obtain ⟨C, hc⟩ := V.envelope h
  obtain ⟨m, hm⟩ := absorb w C
  obtain ⟨R, hR⟩ := depth_rate m C
  refine ⟨R, current u v m, ?_⟩
  intro p hp
  have hb := hc p hp
  have ha := V.apt p hp.2
  have hz : pack u p ∈ rangePack C :=
    ⟨mem_closedBall_zero_iff.mpr hb.1, ha⟩
  have hx := hp.2.2.1.1
  have hr : 0 < rho m p := Real.exp_pos _
  have cone {d : ℝ} (hd : -p.x / 4 < d) (hv : v p ≠ 0) :
      0 < current u v m .depth p + d * current u v m .time p := by
    change 0 < rho m p * _ + d * (rho m p * _)
    rw [mul_left_comm d, ← mul_add]
    exact mul_pos hr (cone_pos ha hd hv)
  have pos (hv : v p ≠ 0) : 0 < current u v m .depth p := by
    simpa using cone (d := 0) (by rarith [hx]) hv
  have zero (hv : v p = 0) (c) : current u v m c p = 0 := by
    have g i : weighted u v m i p = 0 := by simp [weighted, flux, qform, hv]
    cases c <;> exact g _
  refine ⟨V.regular hp.2 m, ?_, mul_nonneg hr.le (time_nonneg _ _),
    ?_, ?_, pos, zero, fun hw => hR _ hz hx _ hb.2.1 (hb.2.2 hw)⟩
  · rw [V.divergence hp.2, mul_left_comm]
    exact mul_nonpos_of_nonneg_of_nonpos hr.le (hm _ hz _)
  · exact (eq_or_ne (v p) 0).elim (fun h => (zero h _).ge) (fun h => (pos h).le)
  · rcases eq_or_ne (v p) 0 with hv | hv
    · rw [zero hv, zero hv, mul_zero]
    rw [mul_comm 10, mul_assoc, le_inv_mul_iff₀ hx]
    rarith [cone (d := -p.x / 10) (by rarith [hx]) hv]

/-! ### Stokes consequences -/

open MeasureTheory

variable {b : Box} {R : ℝ} {j : Current} {x : ℝ}

def energy (w : Wing) (b : Box) (j : Current) (x : ℝ) :=
  slice w b x (j .depth)

/-- A depth slice obeying all the pointwise conditions,
with boundary condition in the past on the left edge. -/
structure Slice (w : Wing) (b : Box) (R : ℝ) (j : Current) (v : Field) (x : ℝ) : Prop where
  ok : b.Ok w
  depth : x ∈ b.depths w
  rate (z : Tang) (hz : z ∈ slab w b x) : Dissipative w R j v (atLayer x z)
  left : w = .past → ∀ q ∈ shell, v ((b.lo, x), q) = 0

namespace Slice

variable (s : Slice w b R j v x)
include s

lemma le : b.lo ≤ b.right w x := (s.ok.right_gt s.depth).le

lemma diff : DifferentiableAt ℝ (energy w b j) x :=
  slice_diff s.ok s.depth (fun z hz => (s.rate z hz).cd .depth)

lemma sums : SumsTo w b x (j .depth) (energy w b j x) :=
  .of_cont s.le (fun z hz => ((s.rate z hz).cd .depth).continuousAt)

lemma derivative : orientation w * deriv (energy w b j) x ≤ 0 := by
  have hleft (hw : w = .past) (q) (hq : q ∈ shell) :
      j .time ((b.lo, x), q) ≤ 0 :=
    ((s.rate (b.lo, q) ⟨left_mem_Icc.mpr s.le, hq⟩).zero (s.left hw q hq) .time).le
  refine (j.deriv_le s.ok s.depth (fun z hz => (s.rate z hz).cd)
    (fun z hz => (s.rate z hz).time) (fun _ z hz => (s.rate z hz).edge)
    le_rfl hleft).trans ?_
  rw [mul_zero, add_zero]
  have sum := (SumsTo.of_cont s.le
    (fun z hz => (s.rate z hz).cd.continuous_div)).mul (orientation w)
  rw [← sum.eq]
  exact setIntegral_nonpos slab_compact.measurableSet (fun z hz => (s.rate z hz).div)

/-- Vanishing field at this slice (used for the future initial slice). -/
lemma zero (h : ∀ z ∈ slab w b x, v (atLayer x z) = 0) :
    energy w b j x = 0 := by
  rw [← s.sums.eq, setIntegral_eq_zero_of_forall_eq_zero
    (fun z hz => (s.rate z hz).zero (h z hz) .depth)]

lemma vanish (h : energy w b j x ≤ 0) {z : Tang} (hz : slab w b x ∈ 𝓝 z) :
    v (atLayer x z) = 0 := by
  by_contra hv
  have hz' := mem_of_mem_nhds hz
  apply (not_lt_of_ge h)
  rw [← s.sums.eq]
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ s.sums.integrable).mpr ?_
  · exact (ae_restrict_mem slab_compact.measurableSet).mono (fun y hy => (s.rate y hy).depth)
  · have hc : ContinuousAt (fun y => j .depth (atLayer x y)) z :=
      ((s.rate z hz').cd .depth).continuousAt.comp
        (layer_cd x (n := 1)).continuous.continuousAt
    exact volume.measure_pos_of_mem_nhds (inter_mem
      (hc (compl_singleton_mem_nhds ((s.rate z hz').pos hv).ne')) hz)

lemma past (hw : w = .past) :
    energy w b j x ≤ volume.real (slab w b 0) * (x * R) := by
  subst w
  rw [← s.sums.eq, ← smul_eq_mul, ← setIntegral_const]
  exact setIntegral_mono_on s.sums.integrable
    (continuousOn_const.integrableOn_compact slab_compact)
    slab_compact.measurableSet (fun z hz => (s.rate z hz).past rfl)

end Slice

lemma from_past (hs : 0 < b.stop)
    (s : ∀ x ∈ Ioc 0 b.stop, Slice .past b R j v x) :
    energy .past b j b.stop ≤ 0 := by
  have hd : DifferentiableOn ℝ (energy .past b j) (Ioc 0 b.stop) :=
    fun x hx => (s x hx).diff.differentiableWithinAt
  have ht := antitoneOn_of_deriv_nonpos (convex_Ioc _ _) hd.continuousOn
    (hd.mono interior_subset) (fun x hx => by
      simpa [orientation] using (s x (interior_subset hx)).derivative)
  have h : Tendsto (fun x => volume.real (slab .past b 0) * (x * R)) (𝓝[>] 0) (𝓝 0) := by
    have hx : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (hx.mul_const R).const_mul (volume.real (slab .past b 0))
  exact ge_of_tendsto h ((eventually_mem_set.mpr (Ioc_mem_nhdsGT hs)).mono fun x hx =>
    (ht hx (right_mem_Ioc.mpr hs) hx.2).trans ((s x hx).past rfl))

lemma from_future {r : ℝ} (hr : b.stop ≤ r)
    (s : ∀ x ∈ Icc b.stop r, Slice .future b R j v x)
    (h : ∀ z ∈ slab .future b r, v (atLayer r z) = 0) :
    energy .future b j b.stop ≤ 0 := by
  have hd : DifferentiableOn ℝ (energy .future b j) (Icc b.stop r) :=
    fun x hx => (s x hx).diff.differentiableWithinAt
  have ht := monotoneOn_of_deriv_nonneg (convex_Icc _ _) hd.continuousOn
    (hd.mono interior_subset) (fun x hx => by
      simpa [orientation] using (s x (interior_subset hx)).derivative)
  exact (ht ⟨le_rfl, hr⟩ ⟨hr, le_rfl⟩ hr).trans ((s r ⟨hr, le_rfl⟩).zero h).le

/-! ### The defect vanishes -/

namespace Variation

variable (V : Variation w a u v)
include V

-- Applying the estimate with truncated depth range.

lemma in_box (hb : b.Ok w) (hl : w.start a < Real.exp b.lo)
    (hleft : w = .past → Real.exp b.lo < 2 * a) (hs : b.stop < w.high)
    (z₀ : Tang) (hz₀ : slab w b b.stop ∈ 𝓝 z₀) :
    v (atLayer b.stop z₀) = 0 := by
  have hhigh : 0.95 < w.high := by cases w <;> norm_num [Wing.high]
  obtain ⟨r, hr, htop⟩ := exists_between (max_lt hs hhigh)
  obtain ⟨hr, hr'⟩ := max_lt_iff.mp hr
  let K : Set Pt := (Icc b.lo b.hi ×ˢ (b.depths w ∩ Iic r)) ×ˢ shell
  have win : Window w a K := by
    refine ⟨(isCompact_Icc.prod (isCompact_uIcc.inter_right isClosed_Iic)).prod compact_shell, ?_, ?_⟩
    · intro p hp
      have q : p.q ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (regular_shell hp.2).1)
      have t := hl.trans_le (Real.exp_le_exp.mpr hp.1.1.1)
      rcases (hb.depth_mem hp.1.2.1).1.lt_or_eq with h | h
      · exact .inl ⟨t, ⟨h, hp.1.2.2.trans_lt htop⟩, q⟩
      · cases w
        · exact .inr ⟨rfl, t, h.symm, q⟩
        · exact False.elim ((hb.future_pos hp.1.2.1).ne h)
    · rintro p hp rfl x hx
      have h := hp.1.2.1
      rw [hb.past_depths] at h
      exact ⟨⟨hp.1.1, ⟨by rw [hb.past_depths]; exact ⟨hx.1, hx.2.trans h.2⟩,
        hx.2.trans hp.1.2.2⟩⟩, hp.2⟩
  have sub (y) (hy : y ∈ b.depths w) (yr : y ∈ Ioc 0 r) (z) (hz : z ∈ slab w b y) :
      atLayer y z ∈ K ∩ w.core a := by
    have hi : b.right w y ≤ b.hi := by
      cases w with
      | past => exact le_of_eq (add_zero _)
      | future =>
        rw [hb.future_depths] at hy
        exact add_le_of_nonpos_right
          (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (Real.log_nonpos yr.1.le hy.2))
    have h : atLayer y z ∈ K := ⟨⟨⟨hz.1.1, hz.1.2.trans hi⟩, hy, yr.2⟩, hz.2⟩
    exact ⟨h, (win.sub _ h).resolve_right (fun ex => yr.1.ne' ex.2.2.1)⟩
  obtain ⟨N, J, hJ⟩ := V.dissipative win
  have slice (y) (hy : y ∈ b.depths w) (yr : y ∈ Ioc 0 r) : Slice w b N J v y := by
    refine ⟨hb, hy, fun z hz => hJ _ (sub y hy yr z hz), ?_⟩
    rintro rfl q hq
    exact V.collar _ (sub _ hy yr (b.lo, q)
      ⟨left_mem_Icc.mpr (hb.right_gt hy).le, hq⟩).2 hleft nofun
  refine (slice _ right_mem_uIcc ⟨hb.1, hr.le⟩).vanish ?_ hz₀
  cases w with
  | past =>
    exact from_past hb.1 (fun y hy =>
      slice y (by rw [hb.past_depths]; exact ⟨hy.1.le, hy.2⟩) ⟨hy.1, hy.2.trans hr.le⟩)
  | future =>
    have cr : r ∈ b.depths .future := by rw [hb.future_depths]; exact ⟨hr.le, htop.le⟩
    refine from_future hr.le (fun y hy => slice y
      (by rw [hb.future_depths]; exact ⟨hy.1, hy.2.trans htop.le⟩)
      ⟨hb.1.trans_le hy.1, hy.2⟩) ?_
    exact fun z hz => V.collar _
      (sub _ cr ⟨hb.1.trans hr, le_rfl⟩ z hz).2 nofun (fun _ => hr')

lemma zero (ha : 0 < a) (p) (hp : p ∈ w.core a) : v p = 0 := by
  obtain ⟨r, hr, hunit⟩ := radial_unit hp.2.2
  have in_shell := mem_interior_iff_mem_nhds.mp (open_unit_shell hunit)
  have hs := w.start_pos ha
  obtain ⟨cut, hcut, ht⟩ := exists_between
    (lt_min hp.1 (show w.start a < 2 * w.start a by rarith [hs]))
  obtain ⟨ht, hleft⟩ := lt_min_iff.mp ht
  let b : Box := ⟨Real.log cut, p.t + 1 - w.offset p.x, p.x⟩
  have er : b.right w b.stop = p.t + 1 := sub_add_cancel ..
  have hl : b.lo < p.t := (Real.log_lt_iff_lt_exp (hs.trans hcut)).mpr ht
  have hb : b.Ok w := by
    refine ⟨hp.2.1.1, ?_, ?_, (add_le_add_left hl.le (1 : ℝ)).trans er.ge⟩
    · rintro rfl; exact hp.2.1.2.le
    · rintro rfl; exact hp.2.1.2
  have el : Real.exp b.lo = cut := Real.exp_log (hs.trans hcut)
  rw [← V.radial_spin p hp r hr]
  refine V.in_box hb (by rwa [el]) ?_ hp.2.1.2 (p.t, r • p.q)
    (prod_mem_nhds (Icc_mem_nhds hl (er.symm ▸ lt_add_one _)) in_shell)
  rintro rfl
  rw [el]; exact hleft

end Variation

end Uniqueness

/-! ## Conclusion -/

public theorem proof : Tool where
  smoothAt h p hp := by
    apply (h.raw hp).congr_lim .rfl
    filter_upwards [Input.chart hp]
    rintro _ ⟨z, hz, rfl⟩
    exact h.variation.zero h.a z hz

end Pulse.Spatial.TwinDefect
end

namespace Assembly.Main
attribute [scoped instance] BlackHoleFormation.Pulse.Spatial.TwinDefect.proof
end Assembly.Main

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
