module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Shell.SolveCorrection
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveCauchyAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveSolveAPI
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveBoxProtection
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveDifference
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SystemDTurn
import Mathlib.Analysis.Calculus.Deriv.Mul
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SpinBasic
import OAI.MathematicalPhysics.VacuumCollapse.VIPulseAPSolveMask
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps

/-!
# Cauchy and Goursat evolution

We deduce `CauchyAPI` and `SolveAPI` from shell solvability,
also using energy uniqueness in the latter case.

For both problems we can shift by a preparant:
to solve `resid (u + h) = g`, build a new law with the jet of h
and the desired residual g as additional parameters. Then u may be
found as a perturbation of zero, if `resid h = g` at the reference.

For Goursat:
* Work with a larger shell and a system blended with pure transport.
* If the shifted problem is homogeneous outside the quadrant,
  then (using incoming signs) the solution of the blended problem
  vanishes in the exterior by energy uniqueness (`Data.goursat`).
* To arrange this homogeneity, modify g outside the quadrant:
  mask the preparant error (flat to high order along incoming faces).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Shell

set_option autoImplicit false

noncomputable section

open Filter Set
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

open Mask.Extensions SmoothBranching.Extensions
open SmoothBranching.PDE Function AP.Localization

variable {P E Y ι : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {S : Law P E} {R : ℂ → E →L[ℝ] E}

/-!
## Compatibility
-/

lemma compatible {a} (h : S.Descends R a) : Compatible S R a where
  radial := h.inv.radialSpin
  cov u p c cov nz ne h₁ h₂ :=
    h.cov u p c cov nz ne (by
      rintro q (rfl | rfl)
      · exact ⟨h₁.ca, h₁.cu, h₁.dom⟩
      · exact ⟨h₂.ca, h₂.cu, h₂.dom⟩)

lemma cov_add {u v} (h : Covaries R u) (g : Covaries R v) :
    Covaries R (u + v) := by
  intro p nz c ne
  rw [Pi.add_apply, h p nz c ne, g p nz c ne, ← map_add]
  rfl

/-- Even before assuming any regularity, positive radial
invariance propagates through leg derivatives. -/
lemma radial_leg {u : Pt → E} (h : RadialSpin u) : RadialSpin (legD u) := by
  intro p _ r hr
  funext i
  have e : leg (p.turn r) i = (leg p i).turn r := by
    cases i using quadCases <;>
      simp [leg, dv, dw, horiz_real_smul, smul_comm Complex.I r, Pt.turn, Pt.u]
  rw [legD, e, ← fderiv_comp_turn u (Complex.ofReal_ne_zero.mpr hr.ne'), radial_eq h hr]
  rfl

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
lemma radial_resid {a u} (ra : RadialSpin a) (ru : RadialSpin u) :
    RadialSpin (S.resid a u) := by
  intro p nz r hr
  rw [Law.resid_eq, Law.resid_eq, ra p nz r hr, ru p nz r hr, radial_leg ru p nz r hr]

/-!
## Law for the correction
-/

namespace Shift

abbrev Param (P E : Type) := (P × E) × (Fin 4 → E) × E

def move (z : Param P E × E) : P × E :=
  (z.1.1.1, z.2 + z.1.1.2)

/-- The shifted law. Require domain membership for *both* the
preparant and the moved state, so the regularity hypotheses needed
for compatibility at the preparant follow from regularity for this
new law. -/
def law (S : Law P E) : Law (Param P E) E where
  dom := {z | move z ∈ S.dom ∧ z.1.1 ∈ S.dom}
  A i z := S.A i (move z)
  F z := S.eval (move z, z.1.2.1) - z.1.2.2
  H := S.H

def pack (a : Pt → P) (h g : Pt → E) (p : Pt) : Param P E :=
  ((a p, h p), legD h p, g p)

lemma sound (s : S.Sound) : (law S).Sound := by
  have c : ContDiff ℝ ∞ (move (P := P) (E := E)) :=
    contDiff_fst.fst.fst.prodMk (contDiff_snd.add contDiff_fst.fst.snd)
  refine ⟨(s.op.preimage c.continuous).inter (s.op.preimage continuous_fst.fst),
    fun i z m => ((s.cdA i m.1).comp z c.contDiffAt).contDiffWithinAt,
    fun z m => ?_, s.energy, fun i _ m => s.sym i _ m.1⟩
  exact (((s.cd_eval m.1 _).comp z (c.contDiffAt.prodMk contDiffAt_fst.snd.fst)).sub
    contDiffAt_fst.snd.snd).contDiffWithinAt

section Slice

variable {a : Pt → P} {u h g : Pt → E} {p : Pt} {m : ℕ∞ω}

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
lemma move_zero : move (pack a h g p, 0) = (a p, h p) :=
  Prod.ext rfl (zero_add _)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
lemma quiet (e : S.resid a h p = g p) : (law S).F (pack a h g p, 0) = 0 := by
  change S.eval (move _, _) - _ = 0
  rw [move_zero]
  exact sub_eq_zero.mpr e

lemma base (r : Regular (law S) m (pack a h g) u p) : Regular S m a h p :=
  ⟨r.ca.fst.fst, r.ca.fst.snd, r.dom.2⟩

lemma regular (r : Regular (law S) m (pack a h g) u p) :
    Regular S m a (u + h) p :=
  ⟨(base r).ca, r.cu.add (base r).cu, r.dom.1⟩

/-- The shifted residual measures the error in the target. -/
lemma resid (r : Regular (law S) 1 (pack a h g) u p) :
    (law S).resid (pack a h g) u p = S.resid a (u + h) p - g p := by
  have e : legD (u + h) p = fun i => legD u p i + legD h p i := by
    funext i
    rw [legD, fderiv_add (r.cu.differentiableAt one_ne_zero)
      ((base r).cu.differentiableAt one_ne_zero)]
    rfl
  rw [S.resid_eq, e, eval_add, add_sub_assoc]
  rfl

/-- Compatibility. Besides radial invariance on g we need
covariance only where the preparant is regular. -/
lemma compat (spin : SpinAction R) (ca : Compatible S R a)
    (ch : Covaries R h) (rg : RadialSpin g)
    (cg : ∀ p c, p.u ≠ 0 → c ≠ 0 → Regular S 1 a h p → Regular S 1 a h (p.turn c) →
      g (p.turn c) = R c (g p)) :
    Compatible (law S) R (pack a h g) where
  radial p nz r hr := by
    have rh := radial spin ch
    rw [pack, ca.radial _ nz _ hr, rh _ nz _ hr, radial_leg rh _ nz _ hr, rg _ nz _ hr]
    rfl
  cov u p c cu nz ne r s := by
    rw [resid s, resid r, ca.cov _ p c (cov_add cu ch) nz ne (regular r) (regular s),
      cg p c nz ne (base r) (base s), map_sub]

end Slice

variable {d : ℝ} {flag : Prop} {n : ℕ} {l : Filter ι}
  {a₀ : Y → Pt → P} {h₀ g₀ : Y → Pt → E}
  {a : ι → Y → Pt → P} {h g : ι → Y → Pt → E} {x : Y × Pt}

lemma strong_leg (th : Joint flag (n + 1) l h h₀ x) :
    Joint flag n l (fun i y => legD (h i y)) (fun y => legD (h₀ y)) x :=
  ⟨th.conv.mono (fun _ t => tends_joint_legD t (by simp)),
    fun b => (th.smooth b).mono fun _ c => cd_joint_legD c (by simp)⟩

/-- Suitability for perturbation of zero. Costs an
extra derivative on h. -/
lemma fit
    (ta : Joint flag n l a a₀ x)
    (th : Joint flag (n + 1) l h h₀ x)
    (tg : Joint flag n l g g₀ x)
    (tm : S.Timely d (uncurry a₀ x, uncurry h₀ x))
    (e : ∀ᶠ y in 𝓝 x, S.resid (a₀ y.1) (h₀ y.1) y.2 = g₀ y.1 y.2) :
    Fit (law S) d flag n l (fun i y => pack (a i y) (h i y) (g i y))
      (fun y => pack (a₀ y) (h₀ y) (g₀ y)) x where
  conv := (ta.prodMk (th.of_le n.le_succ)).prodMk ((strong_leg th).prodMk tg)
  timely := by
    have t : S.Timely d (move (pack (a₀ x.1) (h₀ x.1) (g₀ x.1) x.2, 0)) := by
      rw [move_zero]; exact tm
    exact ⟨⟨t.1, tm.1⟩, t.2⟩
  quiet := e.mono fun _ g => quiet g

end Shift

/-!
## Smooth Cauchy problem
-/

open Shift in
public theorem cauchy (solve : Solvable) : CauchyAPI := by
  constructor
  intro P E ι _ _ _ _ _ _ S R B d l a₀ h₀ a h s spin hb ta th tm quiet cov t
  have data : Data (law S) R B {(0 : ℝ)} d True 1 l
      (fun i _ => pack (a i) (h i) 0) (fun _ => pack a₀ h₀ 0) := by
    refine ⟨sound s, spin, hb, isCompact_singleton, le_rfl, fun x hx => ?_, ?_⟩
    · have m := unit_sub hx.2
      exact fit (g := fun _ _ => 0) (g₀ := fun _ => 0) (a := fun i _ => a i) (h := fun i _ => h i)
        (a₀ := fun _ => a₀) (h₀ := fun _ => h₀)
        ((ta _ m).pre contDiff_snd) ((th _ m).pre contDiff_snd)
        (StrongAt.fixed (.of_forall fun _ => contDiffAt_const))
        (tm _ m) (continuousAt_snd.eventually (quiet _ m))
    · filter_upwards [tendsto_fst.eventually cov] with _ c
      exact compat spin (compatible c.1) c.2 (fun _ _ _ _ => rfl)
        (fun _ _ _ _ _ _ => (map_zero _).symm)
  obtain ⟨δ, pos, data⟩ := data.fatten
  obtain ⟨u, shrink, sol⟩ := solve data t
  refine ⟨fun i => u i 0 + h i, fun p hp => ?_, δ, pos, ?_⟩
  · have tu := (shrink (0, p) ⟨rfl, B.subset_fatten pos.le hp⟩).self_of_nhds.tendsto.comp
      (tendsto_fst.prodMk (tendsto_const_nhds.prodMk_nhds tendsto_snd))
    simpa only [zero_add] using! tu.add (th p hp).tends.tendsto
  · rw [nhdsSet_singleton, tier_eq trivial] at sol
    filter_upwards [cov, (tendsto_id.prodMk tendsto_const_nhds).eventually sol] with i c e
    refine ⟨cov_add e.1 c.2, fun p hp => ?_⟩
    obtain ⟨r, eq, _, trace⟩ := e.2 p hp
    have reg := regular r
    rw [resid (r.of_le (by simp)), Pi.zero_apply, sub_zero] at eq
    exact ⟨reg.ca, reg.cu, reg.dom, eq, fun b => add_eq_right.mpr (trace b)⟩

section Blending

/-!
## Exterior geometry

For a Goursat problem, we will use a Cauchy problem on a
larger shell. Outside the quadrant, show the solution vanishes
by energy uniqueness. We track the geometry of this exterior
region, verifying the boundary barriers needed by the
uniqueness theorem.
-/

/-- Geometry: an outer box extending a little in v, as far
as needed in depth, to apply ordinary shell evolution. -/
structure Outer (B C : Box) (d t : ℝ) : Prop where
  tidy : C.Tidy
  length : C.lo < C.hi
  left : C.lo < B.lo
  diff (v) : v ∈ Icc C.lo C.hi → DifferentiableAt ℝ B.bot v
  slope (v) : v ∈ Icc C.lo C.hi → deriv C.top v = d
  lower (v) : v ∈ Icc C.lo C.hi → C.bot v - d * v = t

variable {B C : Box} {d t : ℝ}

/-- Allowed footprint for the support of the transition. -/
def room (C : Box) : Set (ℝ × ℝ) :=
  {x ∈ C.footprint | x.1 ∈ Ioo C.lo C.hi}

lemma outer_exists (hb : B.Tidy) (d : ℝ) :
    ∃ C t, Outer B C d t ∧ room C ∈ 𝓝ˢ B.footprint := by
  obtain ⟨δ, hδ, diff⟩ := (eventually_mem_nhdsWithin.and (Box.collar_Icc hb.cd_bot)).exists
  change 0 < δ at hδ
  obtain ⟨M, hM⟩ := hb.compact.exists_bound_of_continuousOn
    (continuous_snd.sub (continuous_fst.const_mul d)).continuousOn
  obtain ⟨H, hH⟩ := exists_gt M
  let C : Box := ⟨B.lo - δ, B.hi + δ, fun v => -H + d * v, fun v => H + d * v⟩
  have l : C.lo < B.lo := sub_lt_self _ hδ
  have r : B.hi < C.hi := lt_add_of_pos_right _ hδ
  have lr := (l.trans_le hb.time).trans r
  have s (b : ℝ) : ContDiff ℝ ∞ (fun v => b + d * v) :=
    contDiff_const.add (contDiff_const.mul contDiff_id)
  refine ⟨C, -H, ⟨⟨lr.le, fun _ _ => .of_forall fun _ => (s _).contDiffAt,
    fun _ _ => .of_forall fun _ => (s _).contDiffAt⟩, lr, l,
    fun v hv => (diff v hv).differentiableAt (by simp), ?_, ?_⟩, ?_⟩
  · intro v _
    simpa only [mul_one] using HasDerivAt.deriv (((hasDerivAt_id' v).const_mul d).const_add H)
  · intro v _; exact add_sub_cancel_right ..
  · rw [mem_nhdsSet_iff_forall]
    intro x hx
    have u : |x.2 - d * x.1| < H := (hM x hx).trans_lt hH
    filter_upwards [continuousAt_fst (Ioo_mem_nhds (l.trans_le hx.1.1) (hx.1.2.trans_lt r)),
      (continuousAt_snd.sub (continuousAt_fst.const_mul d)).abs
        (ge_mem_nhds u)] with y hy hw
    exact ⟨⟨⟨hy.1.le, hy.2.le⟩, le_sub_iff_add_le.mp (abs_le.mp hw).1,
      sub_le_iff_le_add.mp (abs_le.mp hw).2⟩, hy⟩

/-- The uniqueness domain: exterior side, faces included,
intersected with the outer shell. -/
def exterior (B C : Box) : Set Pt := C.set ∩ B.behind

namespace Outer
variable {p : Pt} (h : Outer B C d t)
include h

lemma compact : RingCompact (exterior B C) := by
  refine ⟨fun _ hp => hp.1.2.2, fun a b ha => ?_⟩
  have k := h.tidy.ringCompact.compact a b ha
  have c : ContinuousOn (fun p => B.bot p.v) (restrictQ C.set a b) := fun p hp =>
    ((h.diff _ hp.1.1).continuousAt.comp continuousAt_fst.fst).continuousWithinAt
  have e : restrictQ (exterior B C) a b =
      {p ∈ restrictQ C.set a b | min (p.v - B.lo) (p.w - B.bot p.v) ≤ 0} := by
    ext p
    simp only [restrictQ, exterior, Box.behind, mem_ofPred_eq, mem_inter_iff, min_le_iff, sub_nonpos]
    exact and_right_comm
  rw [e]
  apply k.of_isClosed_subset (k.isClosed.isClosed_le _ continuousOn_const) (fun _ => And.left)
  exact (continuousOn_fst.fst.sub continuousOn_const).inf (continuousOn_fst.snd.sub c)

lemma outside (hp : p ∈ interior (exterior B C)) : p ∉ B.quadrant := by
  intro q
  -- Approach through strict inequalities.
  have x : Tendsto id (𝓝[>] p.v) (𝓝 p.v) := nhdsWithin_le_nhds
  have y := (h.diff _ (interior_subset hp).1.1).continuousAt.tendsto.comp x
  have w := (y.add (x.sub_const p.v)).add_const (p.w - B.bot p.v)
  rw [sub_self, add_zero, add_sub_cancel] at w
  obtain ⟨v, lt, e⟩ := (eventually_mem_nhdsWithin.and (((x.prodMk_nhds w).prodMk_nhds
    tendsto_const_nhds).eventually (mem_interior_iff_mem_nhds.mp hp))).exists
  apply not_lt_of_ge (e.2.resolve_left (q.1.trans_lt lt).not_ge)
  exact lt_add_of_lt_of_nonneg (lt_add_of_pos_right _ (sub_pos.mpr lt)) (sub_nonneg.mpr q.2.1)

/-- Verify protection from the trace and planar normal tests. -/
lemma barriers {T : (Pt → ℝ) → Prop} (hp : p ∈ exterior B C)
    (time : p.w - d * p.v ≠ t)
    (side : p.1 ∉ room C → ∀ a φ, PlaneAt φ p a 0 → T φ)
    (upper : ∀ φ, PlaneAt φ p (-d) 1 → T φ)
    (front : p ∈ B.front → ∀ φ, PlaneAt φ p 1 0 → T φ)
    (bottom : p ∈ B.bottom → ∀ φ, PlaneAt φ p (-deriv B.bot p.v) 1 → T φ) :
    Protected (exterior B C) p T := by
  obtain ⟨⟨hv, ⟨hl, hu⟩, nz⟩, bh⟩ := hp
  -- Choose a joint inward direction: in v, move left
  -- (except at the outer left boundary); in w, move
  -- sufficiently far below both upper slopes.
  let x : ℝ := if C.lo = p.v then 1 else -1
  have left (e : C.lo = p.v) : 0 < x := by simp [x, e]
  have right {r} (hr : C.lo < r) (e : p.v = r) : x < 0 := by simp [x, e, hr.ne]
  obtain ⟨y, hy⟩ := exists_lt (min (d * x) (deriv B.bot p.v * x))
  have dtop := (h.tidy.cd_top _ hv).self_of_nhds.differentiableAt (by simp)
  apply Protected.of_shield ((x, y), 0)
  refine Shield.and (P := fun q => q ∈ C.set) ?_ (Q' := fun q => q.v ≤ B.lo ∨ q.w ≤ B.bot q.v) ?_
  · -- Outer boundaries. The lower time face is inactive.
    change Shield _ _ _ (fun q =>
      (C.lo ≤ q.v ∧ q.v ≤ C.hi) ∧ (C.bot q.v ≤ q.w ∧ q.w ≤ C.top q.v) ∧ q.u ≠ 0)
    refine .and (.and ?_ ?_) (.and (.and ?_ ?_) (.spin_ne nz))
    · exact .plane_le .const_sub_v hv.1 (fun e => by simpa using left e)
        (fun e => side (fun m => m.2.1.ne e) _)
    · exact .plane_le .v_sub_const hv.2 (fun e => by simpa using right h.length e)
        (fun e => side (fun m => m.2.2.ne e) _)
    · have i := hl.lt_of_ne fun e => time (e ▸ h.lower _ hv)
      exact .of_eventually ((((h.tidy.cont_bot hv).comp continuousAt_fst.fst).eventually_lt
        continuousAt_fst.snd i).mono fun _ z => z.le)
    · have pl := PlaneAt.graph (p := p) dtop
      rw [h.slope _ hv] at pl
      refine .plane_le pl hu (fun _ => ?_) (fun _ => upper)
      rw [neg_mul, one_mul, add_comm, ← sub_eq_add_neg]
      exact sub_neg.mpr (lt_min_iff.mp hy).1
  · -- Inner boundaries. At the nonconvex corner,
    -- either boundary alone works.
    rcases lt_or_ge p.v B.lo with lt | ge
    · exact .of_eventually ((continuousAt_fst.fst.eventually (ge_mem_nhds lt)).mono
        fun _ => Or.inl)
    rcases lt_or_ge p.w (B.bot p.v) with lt | gw
    · exact .of_eventually ((continuousAt_fst.snd.eventually_lt
        ((h.diff _ hv).continuousAt.comp continuousAt_fst.fst) lt).mono fun _ z => .inr z.le)
    have q : p ∈ B.quadrant := ⟨ge, gw, nz⟩
    rcases bh with b | b
    · exact (Shield.plane_le .v_sub_const b (fun e => by simpa using right h.left e)
        (fun e => front ⟨q, e⟩)).mono fun _ => Or.inl
    · refine (Shield.plane_le (.graph (h.diff _ hv)) b (fun _ => ?_)
        (fun e => bottom ⟨q, e⟩)).mono fun _ => Or.inr
      rw [neg_mul, one_mul, add_comm, ← sub_eq_add_neg]
      exact sub_neg.mpr (lt_min_iff.mp hy).2

variable {a : Pt → P} {u : Pt → E} {m : ℕ∞ω}

/-- For homogeneous exterior, incoming faces at zero, and
no lateral flux, a solution with zero trace vanishes in
the exterior. We use energy for the background operator,
not the slightly perturbed one. -/
lemma vanish [FiniteDimensional ℝ E]
    (s : S.Sound) (hm : 1 ≤ m)
    (sol : ∀ p ∈ C.set, Regular S m a u p ∧ S.resid a u p = 0 ∧
      S.Timely d (a p, 0) ∧ (tau d p = t → u p = 0))
    (zero : ∀ p, p ∉ B.quadrant → S.F (a p, 0) = 0)
    (inc : ∀ p ∈ C.set, S.Incoming B p (a p, 0))
    (side : ∀ p : Pt, p.1 ∉ room C → S.A 0 (a p, 0) = 0) :
    EqOn 0 u (exterior B C) := by
  have scene : S.Scene (exterior B C) a 0 :=
    ⟨fun p hp => (sol p hp.1).1.ca.of_le hm, fun _ _ => contDiffAt_const,
      fun p hp => (sol p hp.1).2.2.1.1, fun _ _ _ => ⟨d, fun p hp => (sol p hp.1.1).2.2.1⟩⟩
  refine scene.unique s h.compact one_ne_zero
    (fun p hp => (sol p hp.1).1.cu.of_le hm) (fun p hp => (sol p hp.1).1.dom) ?_ ?_
  · intro p hp
    rw [(sol p (interior_subset hp).1).2.1]
    simp [Law.resid, zero p (h.outside hp)]
  · intro p hp
    refine or_iff_not_imp_left.mpr fun ne => h.barriers hp
      (fun e => ne ((sol p hp.1).2.2.2 e).symm) ?_ ?_ ?_ ?_
    · intro out x φ pl
      rw [one_mul, pl.symbol, zero_smul, add_zero, Law.matrix, Pi.zero_apply, side p out]
      rw [smul_zero, zero_apply, map_zero, zero_apply]
    · intro φ pl
      rw [one_mul, pl.symbol_graph]
      exact ((sol p hp.1).2.2.1.2 _ (sub_ne_zero.mpr ne)).le
    · intro e φ pl
      rw [one_mul, pl.symbol, zero_smul, add_zero, one_smul]
      exact (inc p hp.1).front e _
    · intro e φ pl
      rw [one_mul, pl.symbol_graph]
      exact (inc p hp.1).bottom e _

end Outer

/-!
## Blending with pure transport

Use two cutoffs on the footprint:
* Outer `θ`: shields the parameter fields, so they can be
  used with the Cauchy theorem on a larger shell.
* Inner `χ`: blends the law with pure w-transport, preserving
  symmetry, strict time and the two incoming signs by convexity.
-/

structure Blend where
  θ : ℝ × ℝ → ℝ
  χ : ℝ × ℝ → ℝ
  cθ : ContDiff ℝ ∞ θ
  cχ : ContDiff ℝ ∞ χ
  range (x) : χ x ∈ Icc 0 1
  one : ∀ x ∈ tsupport χ, θ x = 1

variable {K : Set Y} {flag : Prop} {k : ℕ} {l : Filter ι}
  {a : ι → Y → Pt → P} {a₀ : Y → Pt → P}

namespace Blend
variable (b : Blend)

def transport (i : Fin 4) : E →L[ℝ] E :=
  if i = 3 then ContinuousLinearMap.id ℝ E else 0

/-- Use the footprint coordinates as extra parameters.
Let the original domain restriction apply only over
the closed support of the inner cutoff. -/
def law (S : Law P E) : Law ((ℝ × ℝ) × P) E where
  dom := {z | z.1.1 ∈ tsupport b.χ → (z.1.2, z.2) ∈ S.dom}
  A i z := b.χ z.1.1 • S.A i (z.1.2, z.2) + (1 - b.χ z.1.1) • transport i
  F z := b.χ z.1.1 • S.F (z.1.2, z.2)
  H := S.H

/-- Extended parameters. -/
def pack (a : Pt → P) (p : Pt) :=
  (p.1, b.θ p.1 • a p)

lemma sym {H : E →L[ℝ] E →L[ℝ] ℝ} {i : Fin 4} {t : ℝ} {A : E →L[ℝ] E}
    (h : t ≠ 0 → IsSym H A) : IsSym H (t • A + (1 - t) • transport i) := by
  intro v w
  have s : H (transport i v) w = H v (transport i w) := by
    unfold transport; split
    · rfl
    · simp
  rcases eq_or_ne t 0 with rfl | ne
  · simpa using s
  · simp only [add_apply, smul_apply, map_add, map_smul, h ne v w, s]

lemma sound (s : S.Sound) : (b.law S).Sound := by
  have c : ContDiff ℝ ∞ (fun z : ((ℝ × ℝ) × P) × E => b.χ z.1.1) :=
    b.cχ.comp contDiff_fst.fst
  refine ⟨?_, fun i z m => ?_, fun z m => ?_, s.energy,
    fun i z m => sym fun ne => s.sym i _ (m (subset_tsupport _ ne))⟩
  · simp only [law, imp_iff_not_or]
    exact ((isClosed_tsupport _).isOpen_compl.preimage continuous_fst.fst).union
      (s.op.preimage (continuous_fst.snd.prodMk continuous_snd))
  · refine ((cd_cut c.contDiffAt fun h => (s.cdA i ?_).comp z
      (contDiffAt_fst.snd.prodMk contDiffAt_snd)).add
      ((contDiffAt_const.sub c.contDiffAt).smul contDiffAt_const)).contDiffWithinAt
    exact m (tsupport_comp_subset_preimage _ continuous_fst.fst h)
  · refine (cd_cut c.contDiffAt fun h => (s.cdF ?_).comp z
      (contDiffAt_fst.snd.prodMk contDiffAt_snd)).contDiffWithinAt
    exact m (tsupport_comp_subset_preimage _ continuous_fst.fst h)

lemma nested : tsupport b.χ ⊆ tsupport b.θ :=
  fun x h => subset_tsupport _ (show b.θ x ≠ 0 from (b.one _ h).symm ▸ one_ne_zero)

lemma smul_eq {X : Type} [AddCommGroup X] [Module ℝ X] {t : ℝ} {v w : X} (h : t ≠ 0 → v = w) :
    t • v = t • w := by
  rcases eq_or_ne t 0 with rfl | ne
  · rw [zero_smul, zero_smul]
  · rw [h ne]

section Slice
variable {a : Pt → P} {u : Pt → E} {p : Pt} {m : ℕ∞ω}

lemma pack_eq (h : p.1 ∈ tsupport b.χ) : (b.pack a p).2 = a p := by
  change b.θ _ • _ = _
  rw [b.one _ h, one_smul]

lemma A (i) (e) :
    (b.law S).A i (b.pack a p, e) = b.χ p.1 • S.A i (a p, e) + (1 - b.χ p.1) • transport i := by
  refine (add_left_inj _).mpr (smul_eq fun n => ?_)
  rw [b.pack_eq (subset_tsupport _ n)]

lemma F (e) : (b.law S).F (b.pack a p, e) = b.χ p.1 • S.F (a p, e) := by
  refine smul_eq fun n => ?_
  rw [b.pack_eq (subset_tsupport _ n)]

lemma quiet (z : S.F (a p, 0) = 0) : (b.law S).F (b.pack a p, 0) = 0 := by
  rw [b.F, z, smul_zero]

lemma lateral :
    (b.law S).A 0 (b.pack a p, 0) = b.χ p.1 • S.A 0 (a p, 0) := by
  simp [b.A, transport]

lemma graph (v) :
    (b.law S).H ((b.law S).graph d (b.pack a p, 0) v) v =
      b.χ p.1 * S.H (S.graph d (a p, 0) v) v + (1 - b.χ p.1) * S.H v v := by
  change S.H _ _ = _
  rw [Law.graph, b.lateral, b.A]
  rw [add_sub_right_comm, smul_comm d, ← smul_sub]
  simp only [add_apply, smul_apply, map_add, map_smul]
  rfl

/-- The blended operator is exactly the convex combination
of the original one and w-transport: the outer cutoff
in the parameters has no effect here. -/
lemma resid :
    (b.law S).resid (b.pack a) u p =
      b.χ p.1 • S.resid a u p + (1 - b.χ p.1) • fderiv ℝ u p dw := by
  have tr (i) (v : E) : transport i v = if i = 3 then v else 0 := by
    unfold transport; split <;> rfl
  simp only [Law.resid, b.A, b.F, add_apply, smul_apply, tr, Finset.sum_add_distrib,
    ← Finset.smul_sum, smul_add, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact add_right_comm ..

lemma timely (s : S.Sound) (h : p.1 ∈ tsupport b.χ → S.Timely d (a p, 0)) :
    (b.law S).Timely d (b.pack a p, 0) := by
  refine ⟨fun m => ?_, fun v hv => ?_⟩
  · rw [b.pack_eq m]
    exact (h m).1
  · rw [b.graph]
    rcases (b.range p.1).1.eq_or_lt with z | pos
    · rw [← z, zero_mul, zero_add, sub_zero, one_mul]
      exact s.energy.2 v hv
    · exact add_pos_of_pos_of_nonneg (mul_pos pos ((h (subset_tsupport _ pos.ne')).2 v hv))
        (mul_nonneg (sub_nonneg.mpr (b.range _).2) (s.energy.nonneg v))

lemma incoming (s : S.Sound) (h : p.1 ∈ tsupport b.χ → S.Incoming B p (a p, 0)) :
    (b.law S).Incoming B p (b.pack a p, 0) := by
  have nn (r) (hr : p.1 ∈ tsupport b.χ → 0 ≤ r) : 0 ≤ b.χ p.1 * r := by
    rcases eq_or_ne (b.χ p.1) 0 with z | ne
    · rw [z, zero_mul]
    · exact mul_nonneg (b.range _).1 (hr (subset_tsupport _ ne))
  refine ⟨fun f v => ?_, fun g v => ?_⟩
  · change 0 ≤ S.H _ _
    rw [b.lateral, smul_apply, map_smul, smul_apply]
    exact nn _ fun m => (h m).front f v
  · rw [b.graph]
    exact add_nonneg (nn _ fun m => (h m).bottom g v)
      (mul_nonneg (sub_nonneg.mpr (b.range _).2) (s.energy.nonneg v))

/-- Can test in the original system where the inner cutoff is nonzero. -/
lemma regular (ne : b.χ p.1 ≠ 0) (h : Regular (b.law S) m (b.pack a) u p) :
    Regular S m a u p := by
  have s := subset_tsupport _ ne
  refine ⟨h.ca.snd.congr_of_eventuallyEq ?_, h.cu, ?_⟩
  · filter_upwards [continuousAt_fst.eventually (b.cχ.continuous.continuousAt.eventually_ne ne)]
      with _ n using (b.pack_eq (subset_tsupport _ n)).symm
  · rw [← b.pack_eq (a := a) s]
    exact h.dom s

lemma compat (h : Compatible S R a) : Compatible (b.law S) R (b.pack a) where
  radial p nz r hr := by rw [pack, h.radial _ nz _ hr]; rfl
  cov u p c cu nz nc r t := by
    have e : (fun q => u (q.turn c)) =ᶠ[𝓝 p] R c ∘ u :=
      (continuousAt_snd.eventually_ne nz).mono fun _ n => cu _ n _ nc
    have f := (fderiv_comp_turn u nc p dw).symm
    rw [Pt.turn_dw, e.fderiv_eq, fderiv_comp p (R c).differentiableAt
      (r.cu.differentiableAt one_ne_zero), (R c).fderiv] at f
    rw [b.resid, b.resid, f, map_add, map_smul, map_smul]
    refine (add_left_inj _).mpr (smul_eq fun n => ?_)
    exact h.cov _ p c cu nz nc (b.regular n r) (b.regular n t)

end Slice

/-- Global fitness on unit spinors will only require original
fitness within the outer cutoff. -/
lemma fit {x} (s : S.Sound) (h : x.2.1 ∈ tsupport b.θ → Fit S d flag k l a a₀ x) :
    Fit (b.law S) d flag k l (fun i y => b.pack (a i y)) (fun y => b.pack (a₀ y)) x where
  conv :=
    (StrongAt.fixed (.of_forall fun _ => contDiffAt_snd.fst)).prodMk
      (strong_cut (b.cθ.comp contDiff_snd.fst) fun m =>
        (h (tsupport_comp_subset_preimage _ continuous_snd.fst m)).conv)
  timely := b.timely s fun m => (h (b.nested m)).timely
  quiet := by
    by_cases m : x.2.1 ∈ tsupport b.χ
    · exact (h (b.nested m)).quiet.mono fun _ => b.quiet
    · filter_upwards [continuousAt_snd.fst.eventually (notMem_tsupport_iff_eventuallyEq.mp m)]
        with y z
      rw [uncurry, b.F, z, Pi.zero_apply, zero_smul]

lemma get {U : Set (ℝ × ℝ)} (hb : B.Tidy) (m : U ∈ 𝓝ˢ B.footprint) :
    ∃ b : Blend, tsupport b.θ ⊆ U ∧
      ∃ δ > 0, ∀ x ∈ (B.fatten δ).footprint, b.χ x = 1 ∧ x ∈ U := by
  obtain ⟨θ, c, _, one, sub⟩ := cut hb.compact.isClosed m
  obtain ⟨χ, f, range, e, nested⟩ := cut hb.compact.isClosed one
  obtain ⟨δ, pos, cover⟩ := (eventually_mem_nhdsWithin.and (hb.collar (inter_mem e m))).exists
  exact ⟨⟨θ, χ, c, f, range, nested⟩, sub, δ, pos, fun _ h => cover h⟩

end Blend

/-!
## Goursat with homogeneous exterior
-/

lemma turn_iff {p : Pt} {c : ℂ} (nc : c ≠ 0) :
    p.turn c ∈ B.quadrant ↔ p ∈ B.quadrant :=
  ⟨fun h => ⟨h.1, h.2.1, right_ne_zero_of_smul h.2.2⟩,
    fun h => ⟨h.1, h.2.1, smul_ne_zero nc h.2.2⟩⟩

/-- Suppose zero solves off the quadrant, and the incoming
signs hold locally. Then the small solutions may be taken
zero in the exterior. -/
theorem Data.goursat
    [FiniteDimensional ℝ P] [FiniteDimensional ℝ E] [FiniteDimensional ℝ Y]
    (solve : Solvable) (h : Data S R B K d flag k l a a₀)
    (zero : ∀ i y p, p ∉ B.quadrant → S.F (a i y p, 0) = 0)
    (inc : ∀ x ∈ K ×ˢ B.set, ∀ᶠ z in l ×ˢ 𝓝 x,
      S.Incoming B z.2.2 (uncurry (a z.1) z.2, 0)) :
    ∃ u : ι → Y → Pt → E, Shrinks k l u K B ∧
      ∃ δ > 0, ∀ᶠ y in l ×ˢ 𝓝ˢ K, Covaries R (u y.1 y.2) ∧ ∀ p ∈ (B.fatten δ).set,
        Regular S (tier flag k) (a y.1 y.2) (u y.1 y.2) p ∧
        S.resid (a y.1 y.2) (u y.1 y.2) p = 0 ∧
        (p ∈ B.behind → u y.1 y.2 p = 0) := by
  -- Find room for blending.
  obtain ⟨C, t, out, c⟩ := outer_exists h.tidy d
  obtain ⟨U, hU, fit⟩ := h.room
  obtain ⟨V, hV, sign⟩ : ∃ V ∈ 𝓝ˢ B.footprint, ∀ᶠ y in l ×ˢ 𝓝ˢ K, ∀ p ∈ V ×ˢ {u | u ≠ 0},
      S.Incoming B p (a y.1 y.2 p, 0) := by
    refine uniform_spin (P := fun i y p => S.Incoming B p (a i y p, 0)) h.compact h.tidy.compact ?_
    rw [← B.set_eq]
    intro x hx
    have j : Tendsto (fun z => (z.1, z.2.1)) (l ×ˢ 𝓝 x) (l ×ˢ 𝓝ˢ K) :=
      tendsto_fst.prodMk ((continuousAt_fst.tendsto.comp tendsto_snd).mono_right
        (nhds_le_nhdsSet hx.1))
    filter_upwards [inc x hx, j.eventually h.compat] with z i g r hr
    rw [congrFun (radial_eq g.radial hr)]
    have ne := Complex.ofReal_ne_zero.mpr hr.ne'
    exact ⟨fun q => i.front ⟨(turn_iff ne).mp q.1, q.2⟩,
      fun q => i.bottom ⟨(turn_iff ne).mp q.1, q.2⟩⟩
  -- Blend and solve.
  obtain ⟨b, sub, δ, pos, cover⟩ := Blend.get h.tidy (inter_mem hU (inter_mem hV c))
  have data : Data (b.law S) R C K d flag k l (fun i y => b.pack (a i y))
      (fun y => b.pack (a₀ y)) :=
    ⟨b.sound h.sound, h.spin, out.tidy, h.compact, h.order,
      fun x hx => b.fit h.sound (fun m => fit x hx.1 (sub m).1 hx.2.2),
      h.compat.mono fun _ => b.compat⟩
  obtain ⟨u, shrink, sol⟩ := solve data t
  have inside : (B.fatten δ).set ⊆ C.set := by
    rw [Box.set_eq, Box.set_eq]
    exact prod_mono (fun x hx => (cover x hx).2.2.2.1) Subset.rfl
  refine ⟨u, fun x hx => shrink x ⟨hx.1, inside (B.subset_fatten pos.le hx.2)⟩, δ, pos, ?_⟩
  -- Energy in the exterior.
  filter_upwards [sol, sign] with y s i
  have van : EqOn 0 (u y.1 y.2) (exterior B C) := by
    refine out.vanish data.sound (one_tier h.order) s.2 (fun p n => b.quiet (zero _ _ p n))
      (fun p hp => b.incoming h.sound fun m => i p ⟨(sub (b.nested m)).2.1, hp.2.2⟩)
      (fun p n => ?_)
    have m : p.1 ∉ tsupport b.χ := fun e => n (sub (b.nested e)).2.2
    rw [b.lateral, image_eq_zero_of_notMem_tsupport m, zero_smul]
  -- Return to the unblended region.
  refine ⟨s.1, fun p hp => ?_⟩
  obtain ⟨r, eq, _⟩ := s.2 p (inside hp)
  have e := (cover p.1 ⟨hp.1, hp.2.1⟩).1
  rw [b.resid, e, one_smul, sub_self, zero_smul, add_zero] at eq
  exact ⟨b.regular (by rw [e]; exact one_ne_zero) r, eq, fun bh => (van ⟨inside hp, bh⟩).symm⟩

end Blending

/-!
## Masking the residual

Shift by the preparant h. Set the target residual to g in
the quadrant, and elsewhere agree with the residual of h,
so that the shifted problem has homogeneous exterior. The
high-order vanishing hypothesis on the incoming faces allows
us to pass to this masked target while retaining convergence
and smoothness.
-/

open Shift
variable {B : Box}

def target (S : Law P E) (B : Box) (a : Pt → P) (h g : Pt → E) : Pt → E :=
  S.resid a h - B.quadrant.indicator (S.resid a h - g)

section Slice
variable {a : Pt → P} {h g : Pt → E} {p : Pt}

section
omit [NormedAddCommGroup P] [NormedSpace ℝ P]

lemma target_in (m : p ∈ B.quadrant) : target S B a h g p = g p := by
  rw [target, Pi.sub_apply, indicator_of_mem m, Pi.sub_apply, sub_sub_cancel]

lemma target_out (m : p ∉ B.quadrant) : target S B a h g p = S.resid a h p := by
  rw [target, Pi.sub_apply, indicator_of_notMem m, sub_zero]

lemma incoming (t : S.Incoming B p (a p, h p)) : (law S).Incoming B p (pack a h g p, 0) := by
  rw [← move_zero (g := g)] at t
  exact ⟨t.front, t.bottom⟩

end

lemma compat_target (spin : SpinAction R) (ca : Compatible S R a)
    (ch : Covaries R h) (cg : Covaries R g) :
    Compatible (law S) R (pack a h (target S B a h g)) := by
  refine compat spin ca ch (fun p nz r hr => ?_) (fun p c nz nc x y => ?_)
  · have ne := Complex.ofReal_ne_zero.mpr hr.ne'
    by_cases m : p ∈ B.quadrant
    · rw [target_in ((turn_iff ne).mpr m), target_in m]
      exact radial spin cg _ nz _ hr
    · rw [target_out (mt (turn_iff ne).mp m), target_out m]
      exact radial_resid ca.radial (radial spin ch) _ nz _ hr
  · by_cases m : p ∈ B.quadrant
    · rw [target_in ((turn_iff nc).mpr m), target_in m, cg p nz c nc]
    · rw [target_out (mt (turn_iff nc).mp m), target_out m, ca.cov h p c ch nz nc x y]

end Slice

def mask (B : Box) : Set (Y × Pt) := Prod.snd ⁻¹' B.quadrant

omit [NormedSpace ℝ Y] in
lemma face {x : Y × Pt} (nz : x.2.u ≠ 0) (ct : ContinuousAt B.bot x.2.v)
    (hx : x ∈ frontier (mask B)) : x.2 ∈ B.front ∪ B.bottom := by
  have v : ContinuousAt (fun z => z.2.v) x := continuousAt_snd.fst.fst
  have w : ContinuousAt (fun z => z.2.w) x := continuousAt_snd.fst.snd
  have b : ContinuousAt (fun z => B.bot z.2.v) x := ct.comp (f := fun z : Y × Pt => z.2.v) v
  have h := mem_closure_iff_frequently.mp hx.1
  have q : x.2 ∈ B.quadrant :=
    ⟨ge_of_tendsto_of_frequently v.tendsto (h.mono fun _ r => r.1),
     le_of_tendsto_of_tendsto_of_frequently b.tendsto w.tendsto (h.mono fun _ r => r.2.1),
     nz⟩
  rcases q.1.eq_or_lt with e | i
  · exact .inl ⟨q, e.symm⟩
  rcases q.2.1.eq_or_lt with e | j
  · exact .inr ⟨q, e.symm⟩
  exfalso
  apply hx.2
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [v.eventually (le_mem_nhds i), b.eventually_lt w j,
    continuousAt_snd.snd.eventually_ne nz] with z t u nz using ⟨t, u.le, nz⟩

variable {flag : Prop} {n : ℕ} {l : Filter ι}

lemma strong_sub {f g : ι → Y → E} {f₀ g₀ : Y → E} {x}
    (hf : StrongAt flag n l f f₀ x) (hg : StrongAt flag n l g g₀ x) :
    StrongAt flag n l (fun i => f i - g i) (f₀ - g₀) x :=
  (hf.prodMk hg).post (contDiff_fst.sub contDiff_snd)

lemma strong_indicator [l.NeBot] {f : ι → Y → E} {f₀ : Y → E} {U : Set Y} {x}
    (hf : StrongAt flag n l f f₀ x)
    (van : ∀ᶠ z in l ×ˢ 𝓝 x, z.2 ∈ frontier U →
      ∀ j, j ≤ n ∨ flag → iteratedFDeriv ℝ j (f z.1) z.2 = 0) :
    StrongAt flag n l (fun i => U.indicator (f i)) (U.indicator f₀) x := by
  refine ⟨Mask.eventually_indicator hf.conv (van.mono fun _ e m j hj => e m j (.inl hj)),
    fun b => ?_⟩
  filter_upwards [hf.smooth b, van.eventually_snd] with z c v
  exact c.indicator_flat_infty (v.mono fun _ e m j => e m j (.inr b))

variable {K : Set Y} {d : ℝ}
  {a₀ : Y → Pt → P} {h₀ g₀ : Y → Pt → E}
  {a : ι → Y → Pt → P} {h g : ι → Y → Pt → E}

lemma fit_target [l.NeBot] (s : S.Sound) (hb : B.Tidy)
    (prep : S.Prepared R B K n flag l a₀ h₀ g₀ a h g)
    {x} (hx : x ∈ K ×ˢ B.set) (tm : S.Timely d (uncurry a₀ x, uncurry h₀ x)) :
    Fit (law S) d flag n l
      (fun i y => pack (a i y) (h i y) (target S B (a i y) (h i y) (g i y)))
      (fun y => pack (a₀ y) (h₀ y) (target S B (a₀ y) (h₀ y) (g₀ y))) x := by
  have ta : Joint flag n l a a₀ x :=
    StrongAt.of_le ⟨prep.conv_a x hx, fun b => (prep.smooth b x hx).mono fun _ c => c.1⟩ n.le_succ
  have th : Joint flag (n + 1) l h h₀ x :=
    ⟨prep.conv_h x hx, fun b => (prep.smooth b x hx).mono fun _ c => c.2.1⟩
  have tg : Joint flag n l g g₀ x :=
    ⟨prep.conv_g x hx, fun b => (prep.smooth b x hx).mono fun _ c => c.2.2⟩
  have tr : Joint flag n l (fun i y => S.resid (a i y) (h i y))
      (fun y => S.resid (a₀ y) (h₀ y)) x :=
    ((ta.prodMk (th.of_le n.le_succ)).prodMk (strong_leg th)).andThen (StrongAt.fixed
      ((continuousAt_fst.eventually (s.op.eventually_mem tm.1)).mono fun _ dm => s.cd_eval dm _))
  refine fit ta th (strong_sub tr (strong_indicator (U := mask B) (strong_sub tr tg) ?_)) tm ?_
  · filter_upwards [prep.prepared x hx,
      tendsto_snd.eventually (continuousAt_snd.snd.eventually_ne hx.2.2.2),
      tendsto_snd.eventually (continuousAt_snd.fst.fst.eventually (hb.cd_bot _ hx.2.1))]
      with z e nz c hz using e (face nz c.continuousAt hz)
  · filter_upwards [prep.exact₀ x hx] with y e
    by_cases m : y.2 ∈ B.quadrant
    · rw [target_in m, e m]
    · rw [target_out m]

/-!
## Conclusion: solving with prepared data
-/

public theorem goursat (solve : Solvable) : SolveAPI := by
  constructor
  intro P E Y ι _ _ _ _ _ _ _ _ _ S R B K k flag l a₀ h₀ g₀ a h g s spin hb hk prep
  have ch : StrongNear k l (fun i => uncurry (h i)) (uncurry h₀) (K ×ˢ B.set) :=
    fun x hx => (prep.conv_h x hx).mono fun _ t => t.of_le (Nat.cast_le.mpr (by omega))
  rcases l.eq_or_neBot with rfl | ne
  · exact ⟨h, ch, 1, one_pos, by simp⟩
  obtain ⟨d, tm⟩ := prep.timely
  have data : Data (law S) R B K d flag (k + 10) l
      (fun i y => pack (a i y) (h i y) (target S B (a i y) (h i y) (g i y)))
      (fun y => pack (a₀ y) (h₀ y) (target S B (a₀ y) (h₀ y) (g₀ y))) := by
    refine ⟨sound s, spin, hb, hk, by omega, fun x hx => ?_, prep.spin.mono fun _ c =>
      compat_target spin (compatible c.1) c.2.1 c.2.2⟩
    have m : x ∈ K ×ˢ B.set := ⟨hx.1, unit_sub hx.2⟩
    exact fit_target s hb prep m (tm x m)
  obtain ⟨u, shrink, δ, pos, sol⟩ := data.goursat solve
    (fun _ _ _ n => quiet (target_out n).symm)
    (fun x hx => (prep.incoming x hx).mono fun _ => incoming)
  have le : (k : ℕ∞ω) ≤ (k + 10 : ℕ) := Nat.cast_le.mpr (by omega)
  refine ⟨fun i y => u i y + h i y, fun x hx => ?_, δ, pos, ?_⟩
  · filter_upwards [shrink x hx, ch x hx] with _ tu th
    simpa only [zero_add] using! (tu.of_le le).add th
  · filter_upwards [sol, prep.spin] with y s c
    refine ⟨cov_add s.1 c.2.1, fun p hp => ?_⟩
    obtain ⟨r, eq, z⟩ := s.2 p hp
    have reg := regular r
    rw [resid (r.of_le (one_tier data.order)), sub_eq_zero] at eq
    exact ⟨reg.cu.of_le (le.trans le_tier), fun b => reg.cu.of_le (tier_eq b).ge,
      reg.dom, fun q => eq.trans (target_in q), fun e => add_eq_right.mpr (z e)⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Shell
