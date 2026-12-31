module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.Backend.LawPDE
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Local.Continue
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanBridgeAlgebra
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Symmetric system for secant uniqueness

Treat the threading component `A(X)` as known. Directly combine

* transport for the whole connection (from curvature),
* the spin-2 reduction of Bianchi.

We don't need this system to imply restoration; it's enough that every
solution in our threading gauge satisfies it. This lets us prove
linearized uniqueness without tracking reduction variables used in the
local existence proof.

For Bianchi we reuse the symbol constructed in the far-field estimate.
Here everything is local through ordinary points with positive conformal
factor; no conormal rescalings or special projections are needed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Outer.System

set_option autoImplicit false

noncomputable section

open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix SmoothBranching.PolyFamily

open SmoothBranching.CEFE Far.Backend SmoothBranching.PDE
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise SmoothBranching.FastCLM
sb_fix_matrix

public abbrev State := Conn × Spin
public abbrev Dual := State →L[ℝ] ℝ

private def G := (exists_isEnergy Conn).choose
private lemma energy : IsEnergy G := (exists_isEnergy Conn).choose_spec

open ContinuousLinearMap in
private def lower : State →L[ℝ] Dual :=
  G.bilinearComp (fst ℝ ..) (fst ℝ ..) + g.bilinearComp (snd ℝ ..) (snd ℝ ..)

private def diag (t : ℝ) (q : V 4) : State →L[ℝ] State :=
  (t • ContinuousLinearMap.id ℝ Conn).prodMap (C q)

private lemma cd_diag : ContDiff ℝ ∞ (Function.uncurry diag) :=
  contDiff_clm_apply_iff.mpr fun _ =>
    (contDiff_fst.smul contDiff_const).prodMk ((C.contDiff.comp contDiff_snd).clm_apply contDiff_const)

public def sym (i : Fin 4) (z : V 4) (u : State) : State →L[ℝ] Dual :=
  lower.comp (diag (Thread.X z i) ((legsOf u.1)⁻¹ i))

private lemma sym_apply (i z u v w) :
    sym i z u v w = Thread.X z i * G v.1 w.1 + g (C ((legsOf u.1)⁻¹ i) v.2) w.2 := by
  change G (Thread.X z i • v.1) w.1 + _ = _
  rw [map_smul]
  rfl

public lemma symm (i z u v w) : sym i z u v w = sym i z u w v := by
  rw [sym_apply, sym_apply, energy.1, C_symm, g_symm]

/-! ## Positivity on temporal covectors -/

private lemma C_pos {q : V 4} (hq : timelike q) {y} (hy : y ≠ 0) :
    0 < g y (C q y) := by
  rcases hq with ⟨hp, hm⟩
  rw [C_apply]
  by_cases h : tail q = 0
  · rw [h, map_zero, zero_apply, smul_zero, sub_zero, map_smul, smul_eq_mul]
    exact mul_pos (half_pos hp) (g_pos y hy)
  let r := rad (tail q)
  let n := dir (tail q)
  have hlt : r < q 0 := by
    rw [mdot, ← dot_eq, ← rad_sq] at hm
    unfold r
    nlinarith
  have hn : dot n n = 1 := (dot_eq ..).symm.trans (rad_eq_one.mp (rad_dir h))
  have e : (q 0 / 2) • y - (1/4 : ℝ) • H (tail q) y =
      ((q 0 - r)/2) • y + (2*r) • A n y := by
    rw [← show r • n = tail q from rad_smul_dir _, map_smul, smul_apply, A_apply]
    module
  rw [e, map_add, map_smul, map_smul]
  exact add_pos_of_pos_of_nonneg (mul_pos (half_pos (sub_pos.mpr hlt)) (g_pos y hy))
    (mul_nonneg (mul_nonneg (by norm_num) (rad_nonneg _)) (A_nn hn y))

variable {z : V 4} {u : State}

private lemma pos (h : CEFE.Thread (legsOf u.1) (Local.vel z)) (v : State) (hv : v ≠ 0)
    {p} (hp : (Cone.ofSlice (pull (eta 4) (legsOf u.1))).temporal p) :
    0 < p ⬝ᵥ fun i => sym i z u v v := by
  let F := (legsOf u.1)⁻¹
  have ht : timelike (p ᵥ* F) := by
    rwa [← h.temporal_iff, Matrix.mulVec_transpose, Matrix.vecMul_vecMul,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h.det), Matrix.vecMul_one]
  have hx : 0 < p ⬝ᵥ Thread.X z := by
    have ht' := (h.time_iff _).mpr h.time
    rw [Local.join_vel] at ht'
    have hg := h.sliced.good
    exact hp _ (hg.causal_of_time ht') (hg.ne_zero ht')
  have e : (p ⬝ᵥ fun i => sym i z u v v) =
      (p ⬝ᵥ Thread.X z) * G v.1 v.1 + g v.2 (C (p ᵥ* F) v.2) := by
    simp only [dotProduct, sym_apply, C_symm, Matrix.vecMul_eq_sum, map_sum, map_smul,
      sum_apply, smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.sum_mul,
      mul_assoc, F]
  rw [e]
  by_cases h : v.2 = 0
  · rw [h, map_zero, zero_apply, add_zero]
    exact mul_pos hx (energy.2 _ (fun h' => hv (Prod.ext h' h)))
  exact add_pos_of_nonneg_of_pos (mul_nonneg hx.le (energy.nonneg _)) (C_pos ht h)

public lemma causal (h : CEFE.Thread (legsOf u.1) (Local.vel z)) (v : State) :
    (Cone.ofSlice (pull (eta 4) (legsOf u.1))).causal (fun i => sym i z u v v) := by
  refine h.sliced.good.causal_iff_forall_temporal.mpr fun p hp => ?_
  rcases eq_or_ne v 0 with rfl|hv
  · simp [dotProduct]
  · exact (pos h v hv hp).le

public lemma time_pos (h : CEFE.Thread (legsOf u.1) (Local.vel z)) (v : State) (hv : v ≠ 0) :
    0 < sym 0 z u v v := by
  have hp := pos h v hv h.sliced.temporal
  rwa [single_dotProduct, one_mul] at hp

/-! ## Equation -/

@[expose] public def encode (r : Raw) : State := (r.A, spin r)

@[expose] public def driver (z : V 4) (a : Conn) : TAlg := eval (Thread.X z) a

private def curl (I : Tcr) (u : State) (i j : Fin 4) :=
  insertJ I (on₂ (Spin.toTwo u.2) (u.1 i).e (u.1 j).e) - (u.1 i).br (u.1 j)

private def tr (I : Tcr) (X : V 4) (dX : Frm (V 4)) (u : State) (dk : Conn) : Conn :=
  fun j => dk j - eval (dX j) u.1 + eval X (fun i => curl I u i j)

public def source (z : V 4) (u : State) (dk : Conn) : Dual :=
  lower (tr (Model.I z) (Thread.X z) (fun i => pd i Thread.X z) u dk,
    -contract (legsOf u.1)⁻¹ (pot u.1 u.2))

variable {r : V 4 → Raw}

private lemma transport [CartanAPI] (h : RawVac r z) (hx : x z < 2) (hI : (r z).I = Model.I z) :
    ∑ i, Thread.X z i • pd i (fun y => (r y).A) z =
    tr (Model.I z) (Thread.X z) (parts Thread.X z) (encode (r z))
      (parts (fun y => driver y (r y).A) z) := by
  have da : DifferentiableAt ℝ (fun y => (r y).A) z := h.diff.snd.fst
  have dx := (Thread.contDiffAt_X (n := ∞) hx).differentiableAt (by simp)
  funext j
  have hc (i) : pd i (fun y => (r y).A) z j =
      pd j (fun y => (r y).A) z i + curl (Model.I z) (encode (r z)) i j := by
    have e := CartanAPI.curvature h i j
    rw [pd_apply da, pd_apply da, ← toTwo_spin h, hI,
      ← eq_sub_iff_add_eq, sub_eq_iff_eq_add'] at e
    exact e
  let f : V 4 →L[ℝ] Conn →L[ℝ] TAlg := bilin eval (by poly_fam)
  have e : pd j (fun y => driver y (r y).A) z =
      eval (pd j Thread.X z) (r z).A + eval (Thread.X z) (pd j (fun y => (r y).A) z) :=
    pd_bilinear f dx da
  simp only [Finset.sum_apply, Pi.smul_apply, hc, smul_add, Finset.sum_add_distrib,
    tr, parts, e, encode, add_sub_cancel_left]
  rfl

public lemma cd_encode {r : Raw} (hd : r.cof.det ≠ 0) : ContDiffAt ℝ ∞ encode r :=
  contDiffAt_snd.fst.prodMk (cd_spin hd)

public lemma equation [CartanAPI] {D : Set (V 4)}
    (h : ∀ y ∈ D, RawVac r y) (hz : z ∈ D) (hd : UniqueDiffWithinAt ℝ D z)
    (hx : x z < 2) (hI : (r z).I = Model.I z) :
    ∑ i, sym i z (encode (r z)) (pd i (encode ∘ r) z) =
      source z (encode (r z)) (parts (fun y => driver y (r y).A) z) := by
  have hv := h z hz
  have d := ((cd_encode hv.det).differentiableAt (by simp)).comp z hv.diff
  have dd (t q v) : diag t q v = (t • v.1, C q v.2) := rfl
  simp only [sym, ContinuousLinearMap.comp_apply, ← map_sum]
  refine congrArg lower (Prod.ext ?_ ?_)
  · simp only [Prod.fst_sum, dd, ← pd_fst d]
    exact transport hv hx hI
  · simp only [Prod.snd_sum, dd, ← pd_snd d]
    have e := evolution hz hd (Filter.mem_of_superset self_mem_nhdsWithin h)
    rw [cov, map_add] at e
    exact eq_neg_of_add_eq_zero_left e

/-! ## Regularity -/

private lemma cd_tr : ContDiff ℝ ∞ (fun a : Tcr × V 4 × Frm (V 4) × State × Conn =>
    tr a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) := by poly_fam

public lemma cd_driver (hx : x z < 2) (a) :
    ContDiffAt ℝ ∞ (Function.uncurry driver) (z,a) := by
  let f : V 4 →L[ℝ] Conn →L[ℝ] TAlg := bilin eval (by poly_fam)
  have x := (Thread.contDiffAt_X (n := ∞) hx).comp (z,a) contDiffAt_fst
  have h := (f.contDiff.comp_contDiffAt _ x).clm_apply contDiffAt_snd
  exact h

private lemma cd_fr (hd : (legsOf u.1).det ≠ 0) :
    ContDiffAt ℝ ∞ (fun u : State => (legsOf u.1)⁻¹) u := by poly_fam; exact hd

public lemma cd_sym (hx : x z < 2) (hd : (legsOf u.1).det ≠ 0) (i) :
    ContDiffAt ℝ ∞ (Function.uncurry (sym i)) (z,u) := by
  have x := contDiffAt_pi.mp (Thread.contDiffAt_X (n := ∞) hx) i
  have f := contDiffAt_pi.mp (cd_fr hd) i
  have d := cd_diag.comp_contDiffAt (z,u)
    ((x.comp (z,u) contDiffAt_fst).prodMk (f.comp (z,u) contDiffAt_snd))
  exact contDiffAt_const.clm_comp d

public lemma cd_source (hx : x z < 2) (hd : (legsOf u.1).det ≠ 0) (dk) :
    ContDiffAt ℝ ∞ (fun y : V 4 × State × Conn => source y.1 y.2.1 y.2.2) (z,u,dk) := by
  let y := (z,u,dk)
  have x := Thread.contDiffAt_X (n := ∞) hx
  have dx := contDiffAt_pi.mpr (fun i => x.pd (m := ∞) i (by simp))
  have a := cd_tr.comp_contDiffAt y (((Model.contDiffAt_I hx).comp y contDiffAt_fst).prodMk
    ((x.comp y contDiffAt_fst).prodMk ((dx.comp y contDiffAt_fst).prodMk contDiffAt_snd)))
  have p := (pot.contDiff (n := ∞) |>.comp_contDiffAt y contDiffAt_snd.fst.fst).clm_apply
    contDiffAt_snd.fst.snd
  have b := (contract.contDiff.comp_contDiffAt y
    ((cd_fr hd).comp y contDiffAt_snd.fst)).clm_apply p
  exact lower.contDiff.comp_contDiffAt y (a.prodMk b.neg)

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Outer.System
