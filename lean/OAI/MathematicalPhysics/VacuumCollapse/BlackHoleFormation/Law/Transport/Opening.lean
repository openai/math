module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Transport.BridgeCorridor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# An opening variation

To shift a successful signal in a family of slabs, we want strict control:
given a path through the slab close to the axis, we should be able to
*slightly* decrease final depth (on the scale of the parameter change)
relative to the shifted null face and still get through to there. Even
when the path is barely timelike, even for arbitrarily small parameter
changes: this is how we'll get an **exact** visibility threshold for each
point in a continuum of experiments.

For this we construct a variation opening all cones strictly (see
`exists_opener`). In the null generator direction the calculation
to achieve this takes advantage of the optical condition *on* the
moving face; in other directions we can freely adjust transverse
derivatives.

So here we work at the limit of such a process (on the axis), constructing
an infinitesimal variation with prescribed endpoint data. The actual
shifting is in the next files.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Transport.Opening

set_option autoImplicit false
noncomputable section

open SmoothBranching SmoothBranching.Extensions
open _root_.Filter _root_.Set SmoothBranching.Ultra
open scoped Topology _root_.Matrix Matrix.Norms.Elementwise

variable (C : ℝ → Corridor)

@[expose] public def G (p : Pair) := (C p.1).g.mat p.2
@[expose] public def Q (p : Pair) := (C p.1).q p.2

/-- Derivative of the pulled back metric on vector `v`. -/
@[expose] public def rate (d : ℝ) (W : Pair → V 4) (p : Pair) (v : V 4) :=
  bil (fderiv ℝ (G C) p (d, W p)) v v + 2 * bil (G C p) v (fderiv ℝ W p (0, v))

def n (p : Pair) := (C p.1).normal p.2
def u (p : Pair) := (C p.1).up p.2
def dq (p : Pair) := fderiv ℝ (Q C) p
def speed (d : ℝ) (W : Pair → V 4) (p : Pair) := dq C p (d, W p)

def normSq (p : Pair) := bil (G C p) (n C p) (n C p)

/-- Eikonal defect, written in stationary form. -/
def defect (p : Pair) := 2 * speed C 0 (n C) p - normSq C p

def coeff (p : Pair) := fderiv ℝ (defect C) p (0, u C p) / speed C 0 (u C) p

variable {C} {I : Set ℝ} {p : Pair}

structure Point (I : Set ℝ) (C : ℝ → Corridor) (p : Pair) : Prop where
  reg : Regular I C
  mem : p ∈ axis I C

namespace Point

variable (h : Point I C p) {W : Pair → V 4}

include h

lemma regAt : RegularAt I C p := h.reg.regular h.mem
lemma lor : Lorentz (G C p) := (h.regAt.here h.mem).lor

lemma q : ContDiffAt ℝ 2 (Q C) p := h.regAt.q
lemma mat : ContDiffAt ℝ 1 (G C) p := h.regAt.mat
lemma cd_n : ContDiffAt ℝ 1 (n C) p := h.regAt.normal h.mem

lemma cd_dq : ContDiffAt ℝ 1 (dq C) p := h.q.fderiv_right le_rfl

lemma cd_u : ContDiffAt ℝ 1 (u C) p :=
  (h.mat.matrix_inv h.lor.det_ne).matrix_mulVec contDiffAt_const

lemma cd_speed (d) (c : ContDiffAt ℝ 1 W p) : ContDiffAt ℝ 1 (speed C d W) p :=
  h.cd_dq.clm_apply (contDiffAt_const.prodMk c)

lemma cd_norm : ContDiffAt ℝ 1 (normSq C) p :=
  h.mat.bil h.cd_n h.cd_n

lemma cd_defect : ContDiffAt ℝ 1 (defect C) p :=
  (contDiffAt_const.mul (h.cd_speed _ h.cd_n)).sub h.cd_norm

lemma advance : 0 < n C p 0 := h.regAt.advance

lemma partial_eq (v) : dq C p (0, v) = fderiv ℝ (C p.1).q p.2 v :=
  slice_deriv (h.q.differentiableAt (by decide)) _

lemma grad (v) : bil (G C p) (n C p) v = dq C p (0, v) :=
  ((C p.1).bil_normal h.lor _).trans (h.partial_eq _).symm

lemma null : dq C p (0, n C p) = 0 := (h.partial_eq _).trans h.regAt.null

lemma defect_zero : defect C p = 0 := by
  rw [defect, speed, normSq, h.grad, h.null, mul_zero, sub_self]

lemma positive : 0 < speed C 0 (u C) p := by
  rw [speed, h.partial_eq, u, (h.regAt.here h.mem).deriv_up]
  exact h.advance

lemma cont_coeff : ContinuousAt (coeff C) p :=
  ((h.cd_defect.continuousAt_fderiv one_ne_zero).clm_apply
    (continuousAt_const.prodMk h.cd_u.continuousAt)).div
      (h.cd_speed 0 h.cd_u).continuousAt h.positive.ne'

lemma proportional (i : I ∈ 𝓝 p.1) (w : Pair) :
    fderiv ℝ (defect C) p w = coeff C p * dq C p w := by
  let v : Pair := (0, u C p)
  have nz : dq C p v ≠ 0 := h.positive.ne'
  have k : dq C p (w - (dq C p w / dq C p v) • v) = 0 := by
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ nz, sub_self]
  have z := h.regAt.tangent h.mem i h.cd_defect (fun _ m => defect_zero ⟨h.reg, m⟩) k
  rw [map_sub, map_smul, smul_eq_mul] at z
  rw [sub_eq_zero.mp z, coeff, speed]; dsimp only [v]; ring

lemma dspeed (d) (cw : ContDiffAt ℝ 1 W p) (v) :
    fderiv ℝ (speed C d W) p v =
      dq C p (0, fderiv ℝ W p v) + fderiv ℝ (dq C) p v (d, W p) := by
  have dw := (hasFDerivAt_const (𝕜 := ℝ) d p).prodMk (cw.differentiableAt one_ne_zero).hasFDerivAt
  unfold speed
  rw [fderiv_clm_apply (h.cd_dq.differentiableAt one_ne_zero) dw.differentiableAt, dw.fderiv]
  rfl

lemma ddefect (v) : fderiv ℝ (defect C) p v =
    2 * fderiv ℝ (dq C) p v (0, n C p) - bil (fderiv ℝ (G C) p v) (n C p) (n C p) := by
  have ds := (h.cd_speed 0 h.cd_n).differentiableAt one_ne_zero
  have dn := h.cd_n.differentiableAt one_ne_zero
  unfold defect
  rw [fderiv_fun_sub (ds.const_mul _) (h.cd_norm.differentiableAt one_ne_zero),
    fderiv_const_mul ds, sub_apply, smul_apply, smul_eq_mul,
    h.dspeed _ h.cd_n]
  unfold normSq
  rw [fderiv_bil (h.mat.differentiableAt one_ne_zero) dn dn,
    h.lor.bil_comm (fderiv ℝ (n C) p v), h.grad]
  ring

/-- The only obstruction: infinitesimal cone opening on the generator
is equivalent to a differential inequality along it on the speed (relative
normal variation). Both the speed and its derivative include contributions
from parameter variation of geometry. -/
lemma identity (i : I ∈ 𝓝 p.1) (d) (cw : ContDiffAt ℝ 1 W p) :
    rate C d W p (n C p) =
      2 * fderiv ℝ (speed C d W) p (0, n C p) - coeff C p * speed C d W p := by
  have hs : IsSymmSndFDerivAt ℝ (Q C) p := h.q.isSymmSndFDerivAt (by simp)
  have e (v w) : fderiv ℝ (dq C) p v w = fderiv ℝ (dq C) p w v := hs v w
  rw [rate, h.grad, h.dspeed _ cw, speed, ← h.proportional i, h.ddefect, e]
  ring

end Point

/-! ## Speed choice and lift -/

/-- Solve a strict differential inequality along all generators,
zero at the bottom and given negative value at specified later event. -/
lemma solution (h : Regular I C) (v : ℝ) (t : Pair)
    (lt : v < t.2 0) {b : ℝ} (hb : b < 0) :
    ∃ f : Pair → ℝ, ContDiff ℝ 1 f ∧ (∀ p : Pair, p.2 0 = v → f p = 0) ∧
      f t = b ∧ ∀ p ∈ axis I C, v ≤ p.2 0 →
        2 * fderiv ℝ f p (0, n C p) < coeff C p * f p := by
  let s : Pair →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.snd ℝ ℝ (V 4))
  have c : ContinuousOn (fun p => coeff C p / (2 * n C p 0)) (axis I C) := by
    intro p m
    have g : Point I C p := ⟨h, m⟩
    exact (g.cont_coeff.div (continuousAt_const.mul
      (continuousAt_pi.mp g.cd_n.continuousAt 0)) (mul_pos zero_lt_two g.advance).ne').continuousWithinAt
  obtain ⟨A, bnd⟩ := h.compact.bddAbove_image c
  obtain ⟨M, pos, high⟩ := ((eventually_gt_atTop 0).and (eventually_gt_atTop A)).exists
  let E (p : Pair) := Real.exp (M * (s p - v))
  have pe : 0 < E t - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos pos (sub_pos.mpr lt)))
  let a := b / (E t - 1)
  have na : a < 0 := div_neg_of_neg_of_pos hb pe
  let f (p : Pair) := a * (E p - 1)
  refine ⟨f, contDiff_const.mul ((contDiff_const.mul
    (s.contDiff.sub contDiff_const)).exp.sub contDiff_const), ?_,
      div_mul_cancel₀ _ pe.ne', ?_⟩
  · intro p e
    change s p = v at e
    simp [f, E, e]
  intro p m low
  have df : fderiv ℝ f p (0, n C p) = a * (E p * (M * n C p 0)) := by
    rw [show fderiv ℝ f p = _ from
      (((((s.hasFDerivAt (x := p)).sub_const v).const_mul M).exp.sub_const 1).const_mul a).fderiv]
    rfl
  have p0 := mul_pos zero_lt_two (Point.advance ⟨h, m⟩)
  have k : coeff C p ≤ M * (2 * n C p 0) :=
    (div_le_iff₀ p0).mp ((bnd (mem_image_of_mem _ m)).trans high.le)
  have nf : f p ≤ 0 := mul_nonpos_of_nonpos_of_nonneg na.le
    (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg pos.le (sub_nonneg.mpr low))))
  rw [df]
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonpos_right k nf)
  calc
    _ = M * (2 * n C p 0) * (a * E p) := by ring
    _ < _ := mul_lt_mul_of_pos_left
      (mul_lt_mul_of_neg_left (sub_lt_self _ zero_lt_one) na) (mul_pos pos p0)

lemma lift (h : Regular I C) (s t : Pair) (lt : s.2 0 < t.2 0)
    (d : ℝ) (v : V 4)
    (start : dq C s (d, 0) = 0) (finish : dq C t (d, v) < 0) :
    ∃ W : Pair → V 4, W s = 0 ∧ W t = v ∧
      ∀ p ∈ axis I C, I ∈ 𝓝 p.1 → s.2 0 ≤ p.2 0 →
        ContDiffAt ℝ 1 W p ∧ rate C d W p (n C p) < 0 := by
  obtain ⟨f, cf, bot, top, good⟩ := solution h (s.2 0) t lt finish
  let B (p : Pair) := (f p / f t) • v
  let a (p : Pair) := (f p - speed C d B p) / speed C 0 (u C) p
  let W (p : Pair) := B p + a p • u C p
  refine ⟨W, ?_, ?_, ?_⟩
  · simp [W, B, a, speed, bot s rfl, start]
  · simp [W, B, a, speed, top, finish.ne]
  intro p m i low
  have g : Point I C p := ⟨h, m⟩
  have cb : ContDiffAt ℝ 1 B p := (cf.contDiffAt.div_const _).smul contDiffAt_const
  have cu := g.cd_speed 0 g.cd_u
  have cw : ContDiffAt ℝ 1 W p := cb.add
    (((cf.contDiffAt.sub (g.cd_speed d cb)).div cu g.positive.ne').smul g.cd_u)
  have e : speed C d W =ᶠ[𝓝 p] f := by
    filter_upwards [cu.continuousAt.eventually_ne g.positive.ne'] with z nz
    have k : (d, W z) = (d, B z) + a z • ((0, u C z) : Pair) := Prod.ext (by simp) rfl
    rw [speed, k, map_add, map_smul, smul_eq_mul]
    change speed C d B z + (_ / speed C 0 (u C) z) * speed C 0 (u C) z = _
    rw [div_mul_cancel₀ _ nz, add_sub_cancel]
  refine ⟨cw, ?_⟩
  rw [g.identity i _ cw, e.fderiv_eq, e.self_of_nhds]
  exact sub_neg.mpr (good _ m low)

/-! ## Opening off the generators -/

variable {d : ℝ} {W : Pair → V 4}

lemma rate_smul (v) (r : ℝ) : rate C d W p (r • v) = r^2 * rate C d W p v := by
  have e : (0, r • v) = r • ((0, v) : Pair) := Prod.ext (by simp) rfl
  rw [rate, rate, e, map_smul, bil_smul_smul, bil_smul_smul]
  ring

lemma Point.along (h : Point I C p) (neg : rate C d W p (n C p) < 0)
    {v : V 4} (nz : v ≠ 0) (b : bil (G C p) v v ≤ 0) (t : dq C p (0, v) = 0) :
    rate C d W p v < 0 := by
  obtain ⟨r, rfl⟩ := h.lor.collinear ((h.grad _).trans h.null).le
    (fun e => h.advance.ne' (congrFun e 0)) b ((h.grad _).trans t)
  rw [rate_smul]
  exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (left_ne_zero_of_smul nz)) neg

def adjust (C : ℝ → Corridor) (W : Pair → V 4) (K : ℝ) :=
  fun p => W p - Q C p • K • n C p

lemma adjust_eq (hp : p ∈ axis I C) (K) : adjust C W K p = W p := by
  rw [adjust, show Q C p = 0 from hp.2, zero_smul, sub_zero]

lemma Point.adjustment (h : Point I C p) (cw : ContDiffAt ℝ 1 W p) (K d : ℝ) :
    ContDiffAt ℝ 1 (adjust C W K) p ∧
    ∀ v, rate C d (adjust C W K) p v =
      rate C d W p v - K * (2 * (dq C p (0, v))^2) := by
  have cq : ContDiffAt ℝ 1 (Q C) p := h.q.of_le (by decide)
  have cn : ContDiffAt ℝ 1 (fun p => K • n C p) p := (contDiffAt_const (c := K)).smul h.cd_n
  refine ⟨cw.sub (cq.smul cn), fun v => ?_⟩
  have sub : ContDiffAt ℝ 1 (fun p => Q C p • K • n C p) p := cq.smul cn
  have e (w) : fderiv ℝ (adjust C W K) p w =
      fderiv ℝ W p w - dq C p w • K • n C p := by
    unfold adjust
    rw [fderiv_fun_sub (cw.differentiableAt one_ne_zero)
      (sub.differentiableAt one_ne_zero),
      fderiv_fun_smul (cq.differentiableAt one_ne_zero) (cn.differentiableAt one_ne_zero),
      show Q C p = 0 from h.mem.2, zero_smul, zero_add]
    rfl
  rw [rate, rate, adjust_eq h.mem, e, bil_sub_right, bil_smul_right, bil_smul_right,
    h.lor.bil_comm v (n C p), h.grad]
  ring

lemma dominate {X : Type} [TopologicalSpace X] {S : Set X} (k : IsCompact S)
    (a b q : X → ℝ)
    (h : ∀ x ∈ S, ContinuousAt a x ∧ ContinuousAt b x ∧ ContinuousAt q x ∧
      (b x ≤ 0 → q x = 0 → a x < 0)) :
    ∃ K : ℝ, ∀ x ∈ S, b x ≤ 0 → a x < K * (2 * (q x)^2) := by
  let U (K : ℝ) := {x | b x ≤ 0 → a x < K * (2 * (q x)^2)}
  have m : Monotone (fun K => interior (U K)) := fun _ _ l => interior_mono fun _ g p =>
    (g p).trans_le (mul_le_mul_of_nonneg_right l (mul_nonneg zero_le_two (sq_nonneg _)))
  suffices S ⊆ ⋃ K, interior (U K) from
    let ⟨K, sub⟩ := k.elim_directed_cover _ (fun _ => isOpen_interior) this m.directed_le
    ⟨K, fun _ hx => interior_subset (sub hx)⟩
  intro x hx
  obtain ⟨ca, cb, cq, g⟩ := h x hx
  rcases lt_or_ge 0 (b x) with l | l
  · exact mem_iUnion.mpr ⟨0, mem_interior_iff_mem_nhds.mpr
      (mem_of_superset (cb (Ioi_mem_nhds l)) (fun _ m p => (p.not_gt m).elim))⟩
  have ex : ∃ K, a x < K * (2 * (q x)^2) := by
    rcases eq_or_ne (q x) 0 with e | n
    · exact ⟨0, (g l e).trans_eq (zero_mul _).symm⟩
    · obtain ⟨K, lt⟩ := exists_gt (a x / (2 * (q x)^2))
      exact ⟨K, (div_lt_iff₀ (mul_pos zero_lt_two (sq_pos_of_ne_zero n))).mp lt⟩
  obtain ⟨K, lt⟩ := ex
  refine mem_iUnion.mpr ⟨K, mem_interior_iff_mem_nhds.mpr ?_⟩
  filter_upwards [ca.eventually_lt
    (continuousAt_const.mul (continuousAt_const.mul (cq.pow 2))) lt] with _ lt _
  exact lt

/-- A variation fixing one endpoint, taking another with prescribed velocity,
and strictly opening cones on the whole intervening axis (even on the
generators themselves). -/
public theorem exists_opener (h : Regular I C) (c) (i : I ∈ 𝓝 c)
    (s t : Pair) (hs : s ∈ axis I C) (ht : t ∈ axis I C)
    (lt : s.2 0 < t.2 0)
    (low : ∀ p ∈ axis I C, p.1 = c → s.2 0 ≤ p.2 0)
    (d : ℝ) (v : V 4)
    (start : fderiv ℝ (Q C) s (d, 0) = 0)
    (finish : fderiv ℝ (Q C) t (d, v) < 0) :
    ∃ W : Pair → V 4, W s = 0 ∧ W t = v ∧
      ∀ p ∈ axis I C, p.1 = c →
        ContDiffAt ℝ 1 W p ∧ ∀ w, ‖w‖ = 1 → bil (G C p) w w ≤ 0 →
          rate C d W p w < 0 := by
  obtain ⟨W, bot, top, g⟩ := lift h s t lt d v start finish
  let S := (axis I C ∩ {p | p.1 = c}) ×ˢ Metric.sphere (0 : V 4) 1
  have k : IsCompact S :=
    (h.compact.inter_right (isClosed_eq continuous_fst continuous_const)).prod
      (isCompact_sphere _ _)
  obtain ⟨K, dom⟩ := dominate k (fun z => rate C d W z.1 z.2)
    (fun z => bil (G C z.1) z.2 z.2) (fun z => dq C z.1 (0, z.2)) (by
      intro z m
      have a : Point I C z.1 := ⟨h, m.1.1⟩
      have e : z.1.1 = c := m.1.2
      obtain ⟨cw, neg⟩ := g _ a.mem (e.symm ▸ i) (low _ a.mem e)
      have nz : z.2 ≠ 0 := fun e => by simpa [e] using m.2
      have cg := a.mat.continuousAt.comp (continuousAt_fst (p := z))
      have cv : ContinuousAt (fun z => ((0, z.2) : Pair)) z :=
        continuousAt_const.prodMk continuousAt_snd
      refine ⟨?_, cg.bil continuousAt_snd continuousAt_snd,
        (a.cd_dq.continuousAt.comp continuousAt_fst).clm_apply cv, a.along neg nz⟩
      exact ((((a.mat.continuousAt_fderiv one_ne_zero).comp continuousAt_fst).clm_apply
        (continuousAt_const.prodMk (cw.continuousAt.comp continuousAt_fst))).bil
          continuousAt_snd continuousAt_snd).add (continuousAt_const.mul
            (cg.bil continuousAt_snd (((cw.continuousAt_fderiv one_ne_zero).comp
              continuousAt_fst).clm_apply cv))))
  refine ⟨adjust C W K, (adjust_eq hs K).trans bot, (adjust_eq ht K).trans top, ?_⟩
  intro p hp e
  have a : Point I C p := ⟨h, hp⟩
  obtain ⟨cd, eq⟩ := a.adjustment (g p hp (e.symm ▸ i) (low p hp e)).1 K d
  refine ⟨cd, fun w hw b => ?_⟩
  rw [eq]
  exact sub_neg.mpr (dom (p, w) ⟨⟨hp, e⟩, mem_sphere_zero_iff_norm.mpr hw⟩ b)

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Transport.Opening
