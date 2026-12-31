module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Distinguish.GaugeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Distinguish.Host
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Distinguish.Proof
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.East.Device
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.East.MarkerAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Obstruction.Basic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.IVPairTemporal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManKillingTransport
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Distinguish

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Gauge erasure proof

We prove that a periodic gauge variation cannot affect the matrix to
first order at an identity reading. Indeed, truncate the vector field
to the chamber interior and integrate the variation by actual
diffeomorphisms there (`Deform`). Two uses of exact invariance:

* Intertwining proves the matrix is still identity along this
  deformation (both endpoints vacuum).
* Locality proves that correcting the deformation near and beyond
  the rim to get the prescribed tangent doesn't affect the reading
  either (no need for the corrected deformation to be vacuum).
-/

set_option autoImplicit false

noncomputable section

section
open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching
open _root_.Set _root_.Filter SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Ground Stabilization.Branching.Ground Stabilization.IsoChamber Stabilization.Obstruction
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "M" => V 4
local notation "G" => Ten ℝ

section

/-!
## A pair of deformations

A gauge variation of a periodic metric on the east window can be
integrated (without solving any PDEs) into:

* A path through isometric metrics, after truncating the vector
  field to the chamber interior;
* A second path, which has the prescribed variation exactly and
  which agrees with the first in the inner observation window.

This is for `GaugeAPI`: our return matrix only looks at the inner
window; we use the exact isometry to prove gauge insensitivity at an
identity reading.
-/

open SmoothBranching.Stab Stabilization.Branching.Stab SmoothBranching.Bichar
open scoped SmoothBranching.FastInstances.Normed

namespace Deform

/-- From periodic representative to expanding metric. -/
def scale (g : Met) (z : M) := Real.exp (2 * z 0) • g z

structure Related (P : ℝ) (g h : Met) (f : M ≃ M) : Prop where
  cd : ContDiff ℝ 257 f
  cd' : ContDiff ℝ 257 f.symm
  fixed : ∀ z ∉ inside R, f z = z
  echo (z) : f (z + tx P 0) = f z + tx P 0
  pulls : Coord.pullback f (scale g) = scale h

structure Path (n : ℕ) (P : ℝ) (g : Met) (p : ℝ → Met) : Prop where
  zero : p 0 = g
  cd : ContDiff ℝ n (Function.uncurry p)
  symm (t z) : (p t z).IsSymm
  per (t) : Function.Periodic (p t) (tx P 0)

variable {n : ℕ} {P : ℝ} {g h : Met} {X : M → M}

def move (X : M → M) (t : ℝ) : M → M := id + t • X

lemma move_zero : move X 0 = id := by rw [move, zero_smul, add_zero]

def deform (X : M → M) (g : Met) (t : ℝ) (z : M) :=
  Real.exp (t * (2 * X z 0)) • Coord.pullback (move X t) g z

lemma scaled (t : ℝ) :
    Coord.pullback (move X t) (scale g) = scale (deform X g t) := by
  funext z
  rw [Coord.pullback, scale, smul_pull, scale, deform, smul_smul, ← Real.exp_add,
    show 2 * move X t z 0 = 2 * z 0 + t * (2 * X z 0) from by
      show 2 * (z 0 + t * X z 0) = _
      rw [mul_add, mul_left_comm 2 t]]
  rfl

lemma echo (per : Function.Periodic X (tx P 0)) (t z) :
    move X t (z + tx P 0) = move X t z + tx P 0 := by
  show z + tx P 0 + t • X (z + tx P 0) = _
  rw [per, add_right_comm]
  rfl

lemma jac (d : Differentiable ℝ X) (t z) :
    jacmat (move X t) z = 1 + t • jacmat X z := by
  apply (matCL _ _).injective
  rw [matCL_jacmat, map_add, map_smul, matCL_one, matCL_jacmat]
  exact ((hasFDerivAt_id z).add ((d z).hasFDerivAt.const_smul t)).fderiv

lemma line {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (a b : E) :
    HasDerivAt (fun t : ℝ => a + t • b) b 0 := by
  simpa only [one_smul] using! ((hasDerivAt_id' (0 : ℝ)).smul_const b).const_add a

-- As in KillingLie

lemma deriv (d : Differentiable ℝ X) (dg : Differentiable ℝ g) (z) :
    HasDerivAt (fun t => deform X g t z)
      (Coord.lieDeriv X g z + (2 * X z 0) • g z) 0 := by
  have u : HasDerivAt (fun t => jacmat (move X t) z) (jacmat X z) 0 := by
    simp only [jac d]
    exact line _ _
  have v := (dg _).hasFDerivAt.comp_hasDerivAt 0
    (show HasDerivAt (fun t => move X t z) (X z) 0 from line _ _)
  have D := u.differentiableAt
  have hd : DifferentiableAt ℝ (fun t => pull ((g ∘ fun t => move X t z) t)
      (jacmat (move X t) z)) 0 :=
    (D.matrix_transpose.matrix_mul v.differentiableAt).matrix_mul D
  have e := hd.hasFDerivAt.hasDerivAt
  rw [Coord.Killing.fderiv_pull v.differentiableAt D, fderiv_apply_one_eq_deriv,
    fderiv_apply_one_eq_deriv, u.deriv, v.deriv,
    Function.comp_apply, move_zero, id_eq, jacmat_id, Matrix.transpose_one, one_mul,
    mul_one, one_mul, add_assoc, add_left_comm] at e
  have e' : HasDerivAt (fun t => Coord.pullback (move X t) g z) (Coord.lieDeriv X g z) 0 := e
  simpa [move_zero, Coord.pullback_id] using!
    ((hasDerivAt_id' (0 : ℝ)).mul_const (2 * X z 0)).exp.smul e'

lemma cd (h : MR.Form n univ P g) : ContDiff ℝ n g :=
  contDiff_iff_contDiffAt.mpr fun z => h.cd z trivial

lemma symm (h : MR.Form n univ P g) (z) : (g z).IsSymm :=
  (h.symm z trivial).self_of_nhds

lemma diff (hX : ContDiff ℝ (n+1 : ℕ) X) : Differentiable ℝ X :=
  hX.differentiable (by simp)

lemma deformPath (hX : ContDiff ℝ (n+1 : ℕ) X)
    (per : Function.Periodic X (tx P 0)) (hg : MR.Form n univ P g) :
    Path n P g (deform X g) where
  zero := by funext z; simp [deform, move_zero, Coord.pullback_id]
  symm t z := by
    rw [deform]
    refine Matrix.IsSymm.smul ?_ _
    rw [Coord.pullback, Matrix.IsSymm, ← pull_transpose_metric, symm hg]
  per t z := by
    have j : jacmat X (z + tx P 0) = jacmat X z := by
      apply (matCL _ _).injective
      rw [matCL_jacmat, matCL_jacmat, periodic_fderiv per z]
    simp only [deform, Coord.pullback, jac (diff hX), per z, j, echo per, hg.periodic _]
  cd := by
    have cj : ContDiff ℝ n (fun p : ℝ × M => jacmat (move X p.1) p.2) := by
      have c : ContDiff ℝ n (jacmat X) := contDiff_iff_contDiffAt.mpr fun _ =>
        hX.contDiffAt.jacmat (by rw [Nat.cast_add_one])
      simp only [jac (diff hX)]
      exact contDiff_const.add (contDiff_fst.smul (c.comp contDiff_snd))
    have cx : ContDiff ℝ n (fun p : ℝ × M => X p.2) :=
      (hX.of_le (by simp)).comp contDiff_snd
    have cm : ContDiff ℝ n (Function.uncurry (move X)) :=
      contDiff_snd.add (contDiff_fst.smul cx)
    exact (contDiff_fst.mul (contDiff_const.mul
      ((contDiff_apply ℝ ℝ 0).comp cx))).exp.smul
        ((cj.matrix_transpose.matrix_mul ((cd hg).comp cm)).matrix_mul cj)

/-! ### Diffeomorphism for small parameter -/

lemma dBound (hp : 0 < P) (per : Function.Periodic X (tx P 0))
    (c : Continuous (fderiv ℝ X)) (sup : ∀ z ∉ inside R, X z = 0) :
    ∃ C, ∀ z, ‖fderiv ℝ X z‖ ≤ C := by
  obtain ⟨C,b⟩ := ((isCompact_Icc (a := 0) (b := 0 + P)).prod (isCompact_rad_le R)
    |>.image (continuous_fst.tx continuous_snd)).exists_bound_of_continuousOn c.continuousOn
  refine ⟨max C 0, fun z => ?_⟩
  rcases le_or_gt (rad (sp z)) R with hz | hz
  · have per' : Function.Periodic (fun t => fderiv ℝ X (tx t (sp z))) P := by
      intro t
      simpa only [← tx_add, add_zero] using periodic_fderiv per (tx t (sp z))
    obtain ⟨t,ht,e⟩ := (per'.image_Icc hp 0).symm.subset (mem_range_self (z 0))
    rw [tx_sp] at e
    rw [← e]
    exact (b _ ⟨(t, sp z), ⟨ht,hz⟩,rfl⟩).trans (le_max_left ..)
  · have e : X =ᶠ[𝓝 z] 0 :=
      ((continuous_rad.comp continuous_sp).continuousAt.eventually (lt_mem_nhds hz)).mono
        fun w h => sup w (not_lt.mpr h.le)
    rw [e.fderiv_eq, fderiv_zero, Pi.zero_apply, norm_zero]
    exact le_max_right ..

lemma related (hp : 0 < P) (per : Function.Periodic X (tx P 0))
    (c : ContDiff ℝ 257 X) (sup : ∀ z ∉ inside R, X z = 0) :
    ∀ᶠ t in 𝓝 0, ∃ f, Related P g (deform X g t) f := by
  obtain ⟨C,b⟩ := dBound hp per (c.continuous_fderiv (by decide)) sup
  filter_upwards [((continuous_norm.mul continuous_const).tendsto (0 : ℝ)).eventually
    (gt_mem_nhds (by simp : ‖(0 : ℝ)‖ * C < 1/2))] with t ht
  let d := t • X
  have D := c.differentiable (by decide)
  have b' (z) : ‖fderiv ℝ d z‖ ≤ 1/2 := by
    rw [((D z).hasFDerivAt.const_smul t).fderiv, norm_smul]
    exact (mul_le_mul_of_nonneg_left (b z) (norm_nonneg _)).trans ht.le
  have diff : Differentiable ℝ d := D.const_smul t
  have al : ApproximatesLinearOn (id + d)
      (ContinuousLinearEquiv.refl ℝ M).toContinuousLinearMap univ (1/2) := by
    apply LipschitzOnWith.approximatesLinearOn
    change LipschitzOnWith _ (id + d - id) _
    rw [add_sub_cancel_left]
    exact (lipschitzWith_of_nnnorm_fderiv_le diff
      (by intro z; exact_mod_cast b' z)).lipschitzOnWith
  let f := al.toHomeomorph _ (.inr (by norm_num))
  have cf : ContDiff ℝ 257 f := contDiff_id.add (contDiff_const.smul c)
  let F z := ContinuousLinearEquiv.ofUnit (Units.add 1 (fderiv ℝ d z)
    ((b' z).trans_lt (by norm_num)))
  refine ⟨f.toEquiv, cf, f.contDiff_symm (f₀' := F)
    (fun z => (hasFDerivAt_id z).add (diff z).hasFDerivAt) cf, ?_, echo per t, scaled t⟩
  intro z hz
  show z + t • X z = z
  rw [sup z hz, smul_zero, add_zero]

/-! ### Truncate and blend -/

def patch (a : M → ℝ) (p : ℝ → Met) (g h : Met) (t : ℝ) (z : M) :=
  let v := g z + t • h z
  v + a z • (p t z - v)

lemma patchPath {p} (hp : Path n P g p)
    (hg : MR.Form n univ P g) (hh : MR.Form n univ P h)
    {a} (ca : ContDiff ℝ n a) (per : Function.Periodic a (tx P 0)) :
    Path n P g (patch a p g h) where
  zero := by funext z; simp [patch, hp.zero]
  symm t z :=
    let hs := (symm hg z).add ((symm hh z).smul t)
    hs.add (((hp.symm t z).sub hs).smul _)
  per t z := by
    simp only [patch, hg.periodic z, hh.periodic z, per z, hp.per t z]
  cd := by
    have cv : ContDiff ℝ n (fun x : ℝ × M => g x.2 + x.1 • h x.2) :=
      ((cd hg).comp contDiff_snd).add (contDiff_fst.smul ((cd hh).comp contDiff_snd))
    exact cv.add ((ca.comp contDiff_snd).smul (hp.cd.sub cv))

lemma cutoff (n : ℕ) {l r : ℝ} (hl : l < r) :
    ∃ a : M → ℝ, ContDiff ℝ n a ∧ Function.Periodic a (tx P 0) ∧
      (∀ z, radF (sp z) ≤ l → a z = 0) ∧ (∀ z, r ≤ radF (sp z) → a z = 1) := by
  have pos := sub_pos.mpr hl
  refine ⟨fun z => Real.smoothTransition ((radF (sp z) - l) / (r - l)), ?_,
    fun z => by dsimp; rw [sp_add, sp_tx, add_zero],
    fun _ h => Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) pos.le),
    fun _ h => Real.smoothTransition.one_of_one_le
      ((one_le_div pos).mpr (sub_le_sub h le_rfl))⟩
  exact Real.smoothTransition.contDiff.comp (((contDiff_radF.of_le (WithTop.coe_le_coe.mpr le_top)).comp
    contDiff_sp).sub contDiff_const |>.div_const _)

lemma paths (hn : 257 ≤ n) (hp : 0 < P)
    (hg : MR.Form n univ P g) (hh : MR.Form n univ P h)
    (per : Function.Periodic X (tx P 0)) (c : ContDiff ℝ (n+1 : ℕ) X)
    (lie : ∀ z ∈ interior eastWindow,
      h z = Coord.lieDeriv X g z + (2 * X z 0) • g z) :
    ∃ p q, Path n P g p ∧ Path n P g q ∧
      (∀ᶠ t in 𝓝 0, ∃ f, Related P g (p t) f) ∧
      (∀ t z, 0.136 ≤ radF (sp z) → q t z = p t z) ∧
      ∀ z, HasDerivAt (fun t => q t z) (h z) 0 := by
  obtain ⟨a,ca,pa,al,ar⟩ := cutoff (P := P) (n+1) (l := 0.131) (r := 0.133) (by norm_num)
  obtain ⟨b,cb,pb,bl,br⟩ := cutoff (P := P) n (l := 0.133) (r := 0.136) (by norm_num)
  let Y z := a z • X z
  have cy : ContDiff ℝ (n+1 : ℕ) Y := ca.smul c
  have py : Function.Periodic Y (tx P 0) := fun z => by unfold Y; rw [pa, per]
  have hp' := deformPath cy py hg
  have high : (257 : ℕ∞ω) ≤ n := by exact_mod_cast hn
  refine ⟨_, _, hp', patchPath hp' hg hh cb pb,
    related hp py (cy.of_le (high.trans (by simp))) ?_, ?_, fun z => ?_⟩
  · intro z hz
    rw [mem_inside, not_lt] at hz
    unfold Y
    rw [al z (hz.trans (by norm_num)), zero_smul]
  · intro t z hz
    rw [patch, br z hz, one_smul, add_sub_cancel]
  rcases le_or_gt (radF (sp z)) 0.133 with hz|hz
  · simpa only [patch, bl z hz, zero_smul, add_zero] using line (g z) (h z)
  have near := (continuous_radF.comp continuous_sp).continuousAt.eventually (lt_mem_nhds hz)
  have mem : z ∈ interior eastWindow := mem_interior_iff_mem_nhds.mpr
    (near.mono fun _ h => le_trans (by norm_num) h.le)
  have eq : Y =ᶠ[𝓝 z] X := near.mono fun w hw => by unfold Y; rw [ar w hw.le, one_smul]
  have d := deriv (diff cy) (((cd hg).of_le high).differentiable (by decide)) z
  rw [Coord.Killing.lieDeriv_congr eq (EventuallyEq.refl _ _), eq.self_of_nhds, ← lie z mem] at d
  have d' := line (g z) (h z)
  simpa only [sub_self, smul_zero, add_zero] using! d'.add ((d.sub d').const_smul (b z))

end Deform

end

section
open scoped SmoothBranching.Ultra.UPar

/-! ## The gauge erasure argument -/

open Stabilization.East SmoothBranching.Bichar Stabilization.Regauge SmoothBranching.Stab Stabilization.Branching.Stab

variable {P : ℝ} {g h : Met}

def Vac (g : Met) : Prop :=
  ∀ z, Coord.IsMetricAt 2 (Deform.scale g) z ∧ Coord.ricci (Deform.scale g) z = 0

namespace Deform.Related

variable {f : M ≃ M} (r : Related P g h f)
include r

lemma symm : Related P h g f.symm where
  cd := r.cd'
  cd' := r.cd
  fixed z hz := (f.symm_apply_eq.mpr (r.fixed z hz).symm)
  echo z := f.injective (by rw [r.echo, f.apply_symm_apply, f.apply_symm_apply])
  pulls := by
    rw [← r.pulls]
    funext z
    rw [← Coord.pullback_comp (r.cd.differentiable (by decide) _)
      (r.cd'.differentiable (by decide) _), Equiv.self_comp_symm, Coord.pullback_id]

lemma vac [CurvatureAPI] (hg : Vac g) : Vac h := by
  intro z
  have ne : (jacmat f z).det ≠ 0 := by
    have e := jacmat_comp (r.cd'.differentiable (by decide) _) (r.cd.differentiable (by decide) z)
    rw [Equiv.symm_comp_self, jacmat_id] at e
    exact Matrix.det_ne_zero_of_left_inverse e.symm
  have cf := (r.cd.of_le (by decide : (3 : ℕ∞ω) ≤ 257)).contDiffAt (x := z)
  rw [← r.pulls, (hg _).1.ricci_pullback cf ne, Coord.pullback, (hg _).2, zero_pull]
  exact ⟨(hg _).1.pullback cf ne, rfl⟩

lemma room (z) : f z ∈ cylinder R ↔ z ∈ cylinder R := by
  constructor
  · intro hz
    by_contra hd
    exact hd (r.fixed z (fun hw => hd (inside_sub hw)) ▸ hz)
  · intro hz
    by_contra hd
    exact hd ((f.injective (r.fixed (f z) (fun hw => hd (inside_sub hw)))).symm ▸ hz)

lemma ext : Extends 257 P R f :=
  ⟨fun _ _ => r.cd.contDiffAt,
    fun _ _ => .of_forall fun _ => (r.room _).mp,
    fun _ _ => r.echo _⟩

lemma preserves {u v}
    (eu : EqOn (met u) g eastWindow) (ev : EqOn (met v) h eastWindow) :
    Preserves R (physical v) (physical u) f where
  maps _ hz := (r.room _).mpr hz
  edge z hz := by rw [r.fixed z (not_lt.mpr (ge_of_eq hz))]; exact hz
  regular _ _ := r.cd.contDiffAt.of_le (by decide)
  pulls z hz := by
    have sub : cylinder R ⊆ eastWindow := fun _ hx =>
      le_trans (by norm_num) (mem_room.mp hx)
    rw [Coord.pullback, physical, physical, eu (sub ((r.room z).mpr hz)), ev (sub hz)]
    exact congrFun r.pulls z

end Deform.Related

variable {θ : Turf} {d : ℕ} {c : Config d}

section
variable [GeometryAPI] [CurvatureAPI] [ClipAPI]

omit [CurvatureAPI] in
lemma live_core (live : c.Live θ P g) (vac : Vac g)
    (e : EqOn (met (c.u P g)) g eastWindow) :
    ∀ z, sp z ∈ core → weft .e (c.u P g) z = 0 :=
  vac_core (fun z _ => (vac z).2) (fun _ _ _ =>
    live.frame.hall.profile.cd.contDiffAt.of_le (by decide))
    (fun _ => ClipAPI.safe_good (live.frame.ready _ _ trivial)) e

lemma neutral [Obstruction.API] [CovarianceAPI]
    (lg : c.Live θ P g) (lh : c.Live θ P h)
    (eg : EqOn (met (c.u P g)) g eastWindow) (eh : EqOn (met (c.u P h)) h eastWindow)
    {f} (r : Deform.Related P g h f) (vac : Vac g) (neut : c.mat P g = 1) :
    c.mat P h = 1 := by
  have pair : Pair R (physical (c.u P h)) (physical (c.u P g)) f f.symm :=
    ⟨r.preserves eg eh, r.symm.preserves eh eg,
      fun _ _ => f.apply_symm_apply _, fun _ _ => f.symm_apply_apply _⟩
  obtain ⟨L,hL⟩ := intertwine lg.frame lh.frame (c.C _ _) (c.C _ _)
    (live_core lg vac eg) (live_core lh (r.vac vac) eh) (n := 1) Nat.one_pos pair
    (by simpa using r.ext) (by simpa using r.symm.ext)
  simp only [pow_one] at hL
  change ∀ x, L (c.mat P g x) = c.mat P h (L x) at hL
  rw [neut] at hL
  refine ContinuousLinearMap.ext fun x => ?_
  obtain ⟨y,rfl⟩ := L.surjective x
  exact (hL y).symm

end

/-! ### Differentiation -/

lemma lower {m n} (h : MR.Form m univ P g) (le : n ≤ m) (s) :
    MR.Form n s P g where
  cd _ _ := (h.cd _ trivial).of_le (by exact_mod_cast le)
  symm _ _ := h.symm _ trivial
  periodic := h.periodic

variable [MarkerAPI] [Bank.LoadAPI]

omit [Bank.LoadAPI] in
lemma persists (lg : c.Live θ P g) {p} (hp : Deform.Path 600101 P g p) :
    ∀ᶠ t in 𝓝 0, c.Live θ P (p t) := by
  rw [← hp.zero] at lg
  refine (lg.persists (gi := p) ?_).1
  exact fun z _ => ((tendsCAt_const tendsto_id).prodMk tendsCAt_id).andThen
    (((hp.cd.of_le (by decide)).contDiffAt (x := (0,z))).tendsCAt)

lemma silent (lg : c.Live θ P g) (hg : MR.Form 600101 univ P g)
    (hh : MR.Form 600101 univ P h)
    {q} (hq : Deform.Path 600101 P g q)
    (dq : ∀ z, HasDerivAt (fun t => q t z) (h z) 0)
    (zero : ∀ᶠ t in 𝓝 0, c.mat P (q t) = 1) (i) (hi : i ∈ East.rows d) :
    (c.device θ P).dval g 0 h 0 i = 0 := by
  have sliced z hz := ((c.clear_iff hg.periodic).mp lg.clear z hz).1
    (hg.symm z trivial).self_of_nhds
  have stable := (c.works θ P (n := 600100) le_rfl).stable
    (k := 0) (l := 𝓝[≠] (0 : ℝ)) (by decide) lg (lower hg (by decide) _) sliced hi
  have e : (fun t => (c.device θ P).val (q t) 0 i) =ᶠ[𝓝 0] fun _ => 0 :=
    zero.mono fun _ h => (c.zero ..).mpr h i hi
  rw [← hq.zero] at stable ⊢
  exact (stable.along (z := fun _ => 0) (d := 0)
    (lower hh (by decide) _) (fun _ _ => hq.cd.contDiffAt)
    (fun _ _ => .of_forall fun _ => hq.symm ..) (.of_forall hq.per)
    (fun _ _ => .of_forall dq)
    (fun _ _ => hasDerivAt_const ..)).unique
      ((hasDerivAt_const _ _).congr_of_eventuallyEq e)

variable [GeometryAPI] [CurvatureAPI] [CovarianceAPI] [ClipAPI] [Obstruction.API]

lemma gauge {n} (hn : 600102 ≤ n)
    (lg : c.Live θ P g) (neut : c.mat P g = 1) (hg : MR.Form 600101 univ P g) (vac : Vac g) :
    (c.device θ P).Gauge n P g 0 := by
  intro h X hh per cd lie
  have hh' := lower hh (show 600101 ≤ n from Nat.le_trans (by decide) hn) univ
  obtain ⟨p,q,hp,hq,r,eq,dq⟩ := Deform.paths (by decide) (zero_lt_one.trans_le lg.frame.one)
    hg hh' per (cd.of_le (by exact_mod_cast hn)) lie
  refine ⟨0, silent lg hg hh' hq dq ?_⟩
  filter_upwards [persists lg hp, persists lg hq, r] with t lp lq ⟨f,hr⟩
  refine (lq.radial lp (hq.per t) (hp.per t) (fun _ h => eq t _ h)).trans
    (neutral lg lp ?_ ?_ hr vac neut)
  · exact lg.clear.agrees hg.periodic (fun z _ => (hg.symm z trivial).self_of_nhds)
  · exact lp.clear.agrees (hp.per t) (fun z _ => hp.symm t z)

public lemma gaugeProof [Cal.SiteCore] [Cal.SiteBridge] : GaugeAPI where
  gauge {d k c φ s} h cd holds := by
    have hi : 1000000 ≤ φ.θ.S := by upar at h.header.farm.turf.tower
    intro h' X
    refine gauge (n := 75 * φ.θ.S / 100) (by omega) holds.live holds.neutral ?_ (hostVac h)
    refine ⟨fun z _ => ?_, fun _ _ => .of_forall (Cyl.back_symm .f s.g), h.header.echo.back .f⟩
    exact Cyl.contDiffAt_back (c := .f) (n := 600101) (by decide)
      ((cd.contDiffAt (Cyl.place_ne _ _)).of_le (by exact_mod_cast
        (show 600101 ≤ 96 * φ.θ.S / 100 by omega)))

end

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Distinguish.gaugeProof

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Distinguish
