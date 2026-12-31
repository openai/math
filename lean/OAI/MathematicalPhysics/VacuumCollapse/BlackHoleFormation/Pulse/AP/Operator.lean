module

import Mathlib.Analysis.Calculus.Deriv.Mul
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveEnergyAPI
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveLawCalc
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.PlaneAt
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SpinAngle
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Propagation.PropagateDivergence

/-!
# Energy vanishing on spin domains

Cut to compact sets by restricting the fiber radius. Weight the
field to make it vanish on that cutoff; radius is constant in all four
directions so no extra terms arise. For the actual energy argument on
these pieces, apply `Propagation.Divergence.symmetric`.

This handles rather general, possibly nonsmooth domains. Only need
local barriers with strict entry (hence nearby interior) and outflow,
wherever the solution might be nonzero.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Operator

set_option autoImplicit false

noncomputable section

open Filter Set
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

open SmoothBranching.PDE.Propagation.Divergence

variable {a b d : ℝ} {p : Pt}

def clock (d : ℝ) (p : Pt) : ℝ := p.w - d * p.v

lemma plane : PlaneAt (clock d) p (-d) 1 := by
  have h := PlaneAt.graph (p := p) ((hasDerivAt_id' p.v).const_mul d).differentiableAt
  rwa [((hasDerivAt_id' p.v).const_mul d).deriv, mul_one] at h

def shell (a b : ℝ) (p : Pt) : ℝ := (qsq p.u - a) * (b - qsq p.u)

lemma shell_pos (p : Pt) (hp : qsq p.u ∈ Ioo a b) :
    0 < shell a b p :=
  mul_pos (sub_pos.mpr hp.1) (sub_pos.mpr hp.2)

lemma cd_shell : ContDiffAt ℝ 1 (shell a b) p := by
  have q : ContDiffAt ℝ 1 (fun p : Pt => qsq p.u) p :=
    contDiff_qsq.contDiffAt.comp p contDiffAt_snd
  exact (q.sub contDiffAt_const).mul (contDiffAt_const.sub q)

lemma fd_leg (i) :
    fderiv ℝ (shell a b) p (leg p i) = 0 := by
  let f (x : ℝ) := (x - a) * (b - x)
  have df : DifferentiableAt ℝ f (qsq p.u) :=
    (differentiableAt_id.sub_const a).mul (differentiableAt_id.const_sub b)
  have dq := contDiff_qsq.contDiffAt (x := p.u) |>.differentiableAt one_ne_zero
  change fderiv ℝ ((f ∘ qsq) ∘ Prod.snd) p _ = _
  rw [((df.hasFDerivAt.comp _ dq.hasFDerivAt).comp p hasFDerivAt_snd).fderiv]
  change fderiv ℝ f _ (fderiv ℝ qsq p.u (leg p i).u) = 0
  suffices fderiv ℝ qsq p.u (leg p i).u = 0 by rw [this, map_zero]
  fin_cases i
  · exact map_zero _
  · simpa only [one_smul] using! fderiv_qsq_horiz p.u 1
  · exact fderiv_qsq_horiz p.u Complex.I
  · exact map_zero _

lemma ring_local (hp : qsq p.u ∈ Icc a b) (nz : shell a b p ≠ 0) :
    ∀ᶠ q in 𝓝 p, qsq q.u ∈ Icc a b := by
  have h := mul_ne_zero_iff.mp nz
  have lo := lt_of_le_of_ne hp.1 (sub_ne_zero.mp h.1).symm
  have hi := lt_of_le_of_ne hp.2 (sub_ne_zero.mp h.2).symm
  exact ((contDiff_qsq (m := 1)).continuous.continuousAt.comp continuousAt_snd)
    (Icc_mem_nhds lo hi)

def L (i : Fin 4) (p : Pt) := leg p i

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (H : E →L[ℝ] E →L[ℝ] ℝ) (M : Fin 4 → Pt → E →L[ℝ] E)

def coeff (i : Fin 4) (p : Pt) := H.comp (M i p)

/-- Modified solution, vanishing at both ends of the ring. -/
def taper (u : Pt → E) (a b : ℝ) (p : Pt) := shell a b p • u p

lemma symbol_eq (φ) (v) :
    kinetic L (coeff H M) φ p v v = H (symbol M p φ v) v := by
  simp only [kinetic, symbol, sum_apply, map_sum, smul_apply, map_smul]
  rfl

lemma fd_eq (φ) (u : Pt → E) :
    fderiv ℝ φ p (current L (coeff H M) (taper u a b) p) =
      shell a b p ^ 2 * H (symbol M p φ (u p)) (u p) := by
  rw [fd_current, symbol_eq]
  simp [taper, sq, mul_assoc]

lemma apply_taper {u : Pt → E} (du : DifferentiableAt ℝ u p) :
    apply M (taper u a b) p = shell a b p • apply M u p := by
  unfold apply taper
  rw [fderiv_fun_smul (cd_shell.differentiableAt one_ne_zero) du]
  simp [fd_leg, Finset.smul_sum]

lemma test_taper {u : Pt → E} (du : DifferentiableAt ℝ u p) {C : ℝ}
    (h : ∃ v, H (apply M u p) (u p) = H v (u p) ∧ ‖v‖ ≤ C * ‖u p‖) :
    |test L (coeff H M) (taper u a b) p| ≤ ‖H‖ * C * ‖taper u a b p‖ ^ 2 := by
  obtain ⟨v, e, low⟩ := h
  have eq (w) : test L (coeff H M) w p = H (apply M w p) (w p) := by
    rw [apply, map_sum, sum_apply]
    rfl
  have t : test L (coeff H M) (taper u a b) p = H (shell a b p • v) (taper u a b p) := by
    rw [eq, apply_taper _ du]
    simp [taper, e]
  rw [t, sq, ← mul_assoc, mul_assoc ‖H‖ C]
  refine (H.le_opNorm₂ ..).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) (norm_nonneg _))
  rw [taper, norm_smul, norm_smul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left low (norm_nonneg _)

variable {H M}

/-- Energy uniqueness. In the interior, the operator applied
to u may have zeroth-order errors with locally bounded
coefficients (up to the boundary). More precisely, it
should agree with such an error when paired against u;
this permits zero padding.

At each point either u vanishes
or we have local barriers, all active ones outflowing
(nonnegative signed normal energy of u). The sign σ
allows choice of time orientation. -/
public theorem vanish [FiniteDimensional ℝ E] {D : Set Pt} {σ : ℝ} {u : Pt → E}
    (hs : σ ≠ 0) (hk : RingCompact D) (r : Regular D H M)
    (cu : ∀ p ∈ D, ContDiffAt ℝ 1 u p)
    (bd : ∀ p ∈ D, ∃ C : ℝ, ∀ᶠ q in 𝓝 p, q ∈ interior D →
      ∃ v, H (apply M u q) (u q) = H v (u q) ∧ ‖v‖ ≤ C * ‖u q‖)
    (hb : ∀ p ∈ D, u p = 0 ∨ Protected D p (fun φ => 0 ≤ σ * H (symbol M p φ (u p)) (u p))) :
    ∀ p ∈ D, u p = 0 := by
  intro p hp
  obtain ⟨a, ha, lo⟩ := exists_between (qsq_pos (hk.nonzero p hp))
  obtain ⟨b, hi⟩ := exists_gt (qsq p.u)
  obtain ⟨d, pos⟩ := r.timely a b ha
  suffices taper u a b p = 0 from
    (smul_eq_zero_iff_right (shell_pos p ⟨lo, hi⟩).ne').mp this
  refine symmetric (τ := clock d) (L := L) (A := coeff H M) (u := taper u a b)
    (neg_ne_zero.mpr hs) (hk.compact a b ha) ?_ (fun _ _ i => contDiffAt_leg i)
    (fun q hq i => contDiffAt_const.clm_comp (r.mats q hq.1 i))
    (fun q hq => cd_shell.smul (cu q hq.1)) (fun q hq => r.sym q hq.1)
    ?_ ?_ ?_ p ⟨hp, lo.le, hi.le⟩
  · exact fun _ _ => contDiffAt_fst.snd.sub (contDiffAt_const.mul contDiffAt_fst.fst)
  · intro q hq v hv
    rw [symbol_eq, plane.symbol_graph]
    exact pos q hq v hv
  · intro q hq
    obtain ⟨C, h⟩ := bd q hq.1
    refine ⟨‖H‖ * C, h.mono fun y hy k => ?_⟩
    exact test_taper H M ((cu y (interior_subset k).1).differentiableAt one_ne_zero)
      (hy (interior_mono (fun _ h => h.1) k))
  · intro q hq n
    obtain ⟨nz, u_ne⟩ := smul_ne_zero_iff.mp n
    obtain ⟨barr, w, loc, h⟩ := (hb q hq.1).resolve_left u_ne
    refine barriers (w := w) barr.finite_toSet ?_ ?_
    · filter_upwards [loc, ring_local hq.2 nz] with y h k c using ⟨h c, k⟩
    · intro φ hφ
      obtain ⟨df, base, k⟩ := h φ hφ
      refine ⟨df, base, fun z => ⟨(k z).1, ?_⟩⟩
      rw [map_smul, smul_eq_mul, fd_eq, neg_mul, neg_nonpos, mul_left_comm]
      exact mul_nonneg (sq_nonneg _) (k z).2

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Operator
