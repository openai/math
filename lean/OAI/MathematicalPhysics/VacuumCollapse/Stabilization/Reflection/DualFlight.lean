module

public import OAI.MathematicalPhysics.VacuumCollapse.IVDualStrands
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Reflection.DualShuttle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Weak.Weak
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Reflection.Loom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Machine.IVDualShiny
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Reflection

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Ward argument: twists and target

## Geometry for physical reflection

Change of scale from the chamber to the physical variables.
This module keeps track of the twists of the various objects:

* field and gauge vector: unshifted;
* physical variation: shifted by twice the scale step;
* tester against reduced equation: also shifted;
* tester against constraint wave: also shifted.
-/

set_option autoImplicit false
noncomputable section

open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching

open _root_.Set _root_.Filter SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.WJ Stabilization.Branching.WJ SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Cyl Stabilization.IBP
open scoped Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "U" => Ground (Ten ℝ)
local notation "W" => Ground (Vec ℝ)

variable {l : Loom} {s : Side} {P : ℝ}
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {S : Z ≃ₗ[ℝ] Z}

namespace Loom

def fabric (l : Loom) (s : Side) : U := Ground.curry (gland s.ch l.u)

def stretch (l : Loom) (s : Side) (h : U) : U := Ground.curry (dGland s.ch l.u h)

def lin (l : Loom) (s : Side) (k : U) : U :=
  Ground.curry (Weak.lin 0 (gland s.ch l.u) k.uncurry)

def tug (l : Loom) (s : Side) (b : W) : U :=
  fun t x => lie ((l.fabric s).j1 t x) (b.j1 t x)

/-- Test reduced equation. -/
def foil (l : Loom) (k : U) : U :=
  fun t x => (Reduced.normE (l.u t x))ᵀ *ᵥ k t x

/-- Covector to pair with stress divergence. -/
def latch (l : Loom) (s : Side) (b : W) : W :=
  fun t x => (2:ℝ) • (mat (l.fabric s t x) *ᵥ b t x)

/-- Corresponding tester for the constraint wave. -/
def clutch (l : Loom) (s : Side) (b : W) : W :=
  fun t x => (Reduced.normC (l.u t x))ᵀ *ᵥ l.latch s b t x

variable {h k : U} {b : W}

lemma fab_unc : (l.fabric s).uncurry = gland s.ch l.u := Ground.uncurry_curry _

lemma stretch_unc : (l.stretch s h).uncurry = dGland s.ch l.u h := Ground.uncurry_curry _

lemma lin_unc : (l.lin s k).uncurry = Weak.lin 0 (gland s.ch l.u) k.uncurry :=
  Ground.uncurry_curry _

lemma tug_unc x : (l.tug s b).uncurry x =
    lie (j1 (gland s.ch l.u) x) (j1 b.uncurry x) := by
  rw [← fab_unc, ← Ground.uncurry_j1, ← Ground.uncurry_j1 b]
  rfl

lemma lin_stretch : (l.lin s (l.stretch s h)).uncurry = dWeft s.ch l.u h := by
  funext x
  rw [lin_unc, stretch_unc, dWeft, Weak.lin]

namespace Silver

variable (r : l.Silver s P)
include r

lemma gland_ok (x) : ContDiffAt ℝ 200 (gland s.ch l.u) x :=
  gland_cd _ r.profile.cd.contDiffAt

lemma det (x) : (mat (gland s.ch l.u x)).det ≠ 0 := gland_det _ (r.good x)

lemma fabric_ok : Profile 200 (l.fabric s) where
  cd := by rw [fab_unc]; exact contDiff_iff_contDiffAt.mpr r.gland_ok
  per t x i := by
    simp [fabric, Ground.curry, gland, seam, scaleLog, r.profile.per t x i]

lemma fabric_shift t : l.fabric s (t+P) = Real.exp (s.step P) • l.fabric s t := by
  funext x
  simpa only [Mantle.plus_tx, tx_zero, sp_tx, Pi.smul_apply, ← mul_assoc] using!
    congrFun (gland_shift s.ch r.periodic) (tx t x)

lemma stretch_ok (hh : Profile 120 h) : Profile 120 (l.stretch s h) where
  cd := by
    rw [stretch_unc]
    exact contDiff_iff_contDiffAt.mpr fun _ => dGland_cd _
      (r.profile.cd.contDiffAt.of_le (by decide)) hh.cd.contDiffAt
  per t x i := by
    simp [stretch, Ground.curry, dGland, seam, scaleLog, r.profile.per t x i, hh.per t x i]

lemma stretch_probe {p} (hh : Probe p 120 h) : Probe p 120 (l.stretch s h) :=
  ⟨r.stretch_ok hh.profile, fun hx => by
    rw [stretch_unc]
    exact (hh.off hx).mono fun _ hy => by simp [dGland, hy]⟩

lemma stretch_yarn {u : Z → U} (y : Yarn s P 120 S u) :
    Yarn s P 120 (turnBy (s.step P) S) (fun z => l.stretch s (u z)) where
  add _ _ := by rw [y.add]; funext t x; exact dGland_add ..
  smul _ _ := by rw [y.smul]; funext t x; exact dGland_smul ..
  shift z t := by
    funext x
    rw [turnBy_apply, y.smul, stretch, stretch, Ground.curry, Ground.curry, dGland_smul]
    simpa only [Mantle.plus_tx, tx_zero, sp_tx, Pi.smul_apply, ← mul_assoc] using!
      congrFun (dGland_shift s.ch r.periodic (y.shift z)) (tx t x)
  fine z := ⟨r.stretch_ok (y.fine z).profile, by
    intro t x hx
    simp [stretch, Ground.curry, dGland, (y.fine z).bound t x hx]⟩

variable {t : Side}

lemma tug_yarn {u : Z → W} (y : Yarn t P 60 S u) :
    Yarn t P 40 (turnBy (s.step P) S) (fun z => l.tug s (u z)) := by
  have j := (y.lower (by decide : 40+1 ≤ 60)).jet
  apply j.through ((r.fabric_ok.of_le (by decide)).j1) lie
    (fun _ _ => lie_cd contDiffAt_fst contDiffAt_snd) lie_add lie_smul
  intro z a x
  have e := jet_shift (g := Real.exp (s.step P) • l.fabric s) r.fabric_shift a
  rw [e, jet_smul, Pi.smul_apply, Pi.smul_apply, lie_smul_left, turnBy_apply, j.smul,
    Pi.smul_apply, Pi.smul_apply, lie_smul]

lemma foil_yarn {u : Z → U} (y : Yarn t P 40 S u) :
    Yarn t P 40 S (fun z => l.foil (u z)) := by
  apply y.through (r.profile.of_le (by decide)) (fun d v => (Reduced.normE d)ᵀ *ᵥ v)
  · intro x a
    exact (Reduced.normE_cd contDiffAt_fst (r.good x)).matrix_transpose.matrix_mulVec
      contDiffAt_snd
  · exact fun _ _ _ => Matrix.mulVec_add ..
  · exact fun _ _ _ => Matrix.mulVec_smul ..
  · intro _ a _
    rw [r.periodic a]

lemma latch_ok (h : Profile 1 b) : Profile 1 (l.latch s b) where
  cd := by
    have a : Profile 1 (l.fabric s) := r.fabric_ok.of_le (by decide)
    exact (contDiff_const (c := (2:ℝ))).smul ((mat.contDiff.comp a.cd).matrix_mulVec h.cd)
  per a x i := by simp only [latch, r.fabric_ok.per a x i, h.per a x i]

lemma tug_neg (h : Profile 1 b) (x) :
    killing (j1 (gland s.ch l.u) x) (j1 (l.latch s b).uncurry x) =
      -(l.tug s b).uncurry x := by
  have e : (l.latch s b).uncurry =
      (2:ℝ) • (fun y => mat (gland s.ch l.u y) *ᵥ b.uncurry y) := by
    rw [← fab_unc]; rfl
  rw [e, j1_smul, tug_unc, lie_killing_j1 ((r.gland_ok x).differentiableAt (by decide))
    (r.det x) (h.diff_one x), neg_smul, neg_neg]
  simp only [killing, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Matrix.mulVec_smul,
    smul_sub, Finset.smul_sum]

lemma normC_det x : (Reduced.normC (l.u.uncurry x))ᵀ.det ≠ 0 := by
  rw [Matrix.det_transpose]
  exact (r.good x).normC_det

lemma mat_det x : (mat ((l.fabric s).uncurry x)).det ≠ 0 := by
  rw [fab_unc]
  exact r.det x

lemma det' t x : (mat (l.fabric s t x)).det ≠ 0 := by
  simpa only [Ground.uncurry_tx] using r.mat_det (tx t x)

/-- The gauge-vector coefficient is obtained *with an inverse metric*;
this puts it back at the unshifted twist. -/
lemma unclutch {u : Z → W} (h : Yarn t P 60 (turnBy (s.step P) S) u) :
    ∃ b : Z → W, Yarn t P 60 S b ∧ ∀ z, l.clutch s (b z) = u z := by
  let v z : W := fun a x =>
    (2:ℝ)⁻¹ • ((Reduced.normC (l.u a x))ᵀ⁻¹ *ᵥ u z a x)
  have y : Yarn t P 60 (turnBy (s.step P) S) v := by
    apply h.through (r.profile.of_le (by decide))
      (fun d w => (2:ℝ)⁻¹ • ((Reduced.normC d)ᵀ⁻¹ *ᵥ w))
    · intro x w
      have hg := Reduced.normC_cd (n := 60) (x := (l.u.uncurry x, w)) contDiffAt_fst (r.good x)
      exact (contDiffAt_const (c := (2:ℝ)⁻¹)).smul <|
        (hg.matrix_transpose.matrix_inv (r.normC_det x)).matrix_mulVec contDiffAt_snd
    · intros; rw [Matrix.mulVec_add, smul_add]
    · intros; rw [Matrix.mulVec_smul, smul_comm]
    · intro _ a _; rw [r.periodic a]
  refine ⟨fun z a x => (mat (l.fabric s a x))⁻¹ *ᵥ v z a x, ?_, ?_⟩
  · apply y.through (r.fabric_ok.of_le (by decide)) (fun g w => (mat g)⁻¹ *ᵥ w)
    · intro x w
      have hg : ContDiffAt ℝ 60 (fun z => mat z.1) ((l.fabric s).uncurry x, w) :=
        (mat.contDiff.comp contDiff_fst).contDiffAt
      exact (hg.matrix_inv (r.mat_det x)).matrix_mulVec contDiffAt_snd
    · exact fun _ _ _ => Matrix.mulVec_add ..
    · exact fun _ _ _ => Matrix.mulVec_smul ..
    · intro z a x
      apply mv_inj (r.det' (a+P) x)
      rw [mv_inv (r.det' _ x), turnBy_apply, y.smul, r.fabric_shift]
      simp only [Pi.smul_apply, map_smul, Matrix.smul_mulVec, mv_inv (r.det' a x)]
  · intro z
    funext a x
    have d : (Reduced.normC (l.u a x))ᵀ.det ≠ 0 := by
      simpa only [Ground.uncurry_tx] using r.normC_det (tx a x)
    simp only [clutch, latch, v]
    rw [mv_inv (r.det' a x), smul_inv_smul₀ (by norm_num : (2:ℝ) ≠ 0), mv_inv d]

lemma tug_solution [GeometryAPI]
    (hb : Profile 4 b) (ht : Profile 2 (l.tug s b))
    (hk : Profile 2 k) (hv : Clear (l.lin s k)) :
    Clear (l.lin s (k+l.tug s b)) := by
  intro x hx
  have a := hv hx
  rw [lin_unc, Weak.lin, Pi.zero_apply] at a
  rw [lin_unc, Weak.lin, unc_add, j2_add hk.cd.contDiffAt ht.cd.contDiffAt,
    map_add, a, zero_add, funext tug_unc]
  refine fderiv_ein_lie ((r.gland_ok x).of_le (by decide)) hb.cd.contDiffAt
    (r.det x) ((lens_open.eventually_mem hx).mono fun y hy => ?_)
  rw [← weft]; exact r.vacuum.2 hy

end Silver

/-! ## Twin change of clock -/

def see (k : U) : U := fun t x => pullMat revM *ᵥ k.rev t x

def go (b : W) : W := fun t x => revM *ᵥ b.rev t x

lemma rev_unc {E : Type} (f : Ground E) x :
    f.rev.uncurry x = f.uncurry (revT x) := by simp [Ground.uncurry, Ground.rev]

lemma see_unc x :
    (see k).uncurry x = pullMat revM *ᵥ k.uncurry (revT x) := by
  rw [← rev_unc]; rfl

lemma go_unc x :
    (go b).uncurry x = revM *ᵥ b.uncurry (revT x) := by
  rw [← rev_unc]; rfl

lemma see_yarn {u : Z → U} (h : Yarn s P 120 S u) :
    Yarn s P 120 S.symm (fun z => see (u z)) :=
  h.rev.post (fun d => pullMat revM *ᵥ d)
    (contDiff_const.matrix_mulVec contDiff_id) (fun _ _ => Matrix.mulVec_add ..)
    (fun _ _ => Matrix.mulVec_smul ..)

lemma go_yarn {u : Z → W} (h : Yarn s P 60 S u) :
    Yarn s P 60 S.symm (fun z => go (u z)) :=
  h.rev.post (fun d => revM *ᵥ d)
    (contDiff_const.matrix_mulVec contDiff_id) (fun _ _ => Matrix.mulVec_add ..)
    (fun _ _ => Matrix.mulVec_smul ..)

namespace Twins

variable {n : Loom} (q : l.Twins n)
include q

lemma cloth :
    EqOn (gland s.other.ch n.u)
      (fun y => pullMat (jacmat revT y) *ᵥ gland s.ch l.u (revT y)) lens := by
  intro x hx
  simp only [jac_revT, q.gland_rev s hx]

variable [CovarianceAPI] (r : l.Silver s P) (c : n.Silver s.other P)
include r c

lemma see_solution (hk : Profile 2 k) (ht : Profile 2 (see k)) (hv : Clear (l.lin s k)) :
    Clear (n.lin s.other (see k)) := by
  intro x hx
  have e := hv (rev_lens hx)
  rw [lin_unc, Weak.lin, Pi.zero_apply] at e
  rw [lin_unc, Weak.lin,
    ein_lin_overlap (contDiff_revT.contDiffAt.of_le (by decide))
      (by rw [jac_revT]; exact det_revM_ne)
      ((r.gland_ok _).of_le (by decide)) ((c.gland_ok _).of_le (by decide)) (r.det _)
      (by rw [lens_open.interior_eq]; exact subset_closure hx) q.cloth
      hk.cd.contDiffAt ht.cd.contDiffAt (fun y _ => by simp only [see_unc, jac_revT]),
    e, Matrix.mulVec_zero]
  rfl

omit q r c [CovarianceAPI] in
lemma edge {x} (hx : rad (sp x) ≤ radius) : x ∈ closure (interior lens) := by
  rw [lens_open.interior_eq]
  let f (a : ℝ) := tx (x 0) (a • sp x)
  have m : MapsTo f (Ico 0 1) lens := by
    intro a ha
    change rad (sp (tx _ _)) < radius
    rw [sp_tx, rad_smul, abs_of_nonneg ha.1]
    exact (mul_le_mul_of_nonneg_left hx ha.1).trans_lt
      (mul_lt_of_lt_one_left Bay.small.pos ha.2)
  have t : Continuous f := continuous_const.tx (continuous_id.smul continuous_const)
  have e : (1:ℝ) ∈ closure (Ico 0 1) := by rw [closure_Ico zero_ne_one]; simp
  simpa [f] using m.closure t e

lemma thread (h : U) (hb : Profile 1 b) (ha : Profile 1 (go b)) :
    ThreadEq s.ch l.u n.u h
      (n.foil (see (l.stretch s h) + n.tug s.other b)) (go b) := by
  intro x hx
  have cloth' := q.symm.cloth (s := s.other)
  rw [Side.other_other] at cloth'
  rw [lie_overlap (contDiff_revT.contDiffAt.of_le (by decide))
      (by rw [jac_revT]; exact det_revM_ne)
      ((c.gland_ok _).of_le (by decide)) ((r.gland_ok _).of_le (by decide))
      (c.det _) (edge hx) cloth' hb.cd.contDiffAt ha.cd.contDiffAt
      (fun y _ => by simp only [go_unc, jac_revT, inv_revM]), jac_revT]
  have e : (Reduced.normE (n.u.uncurry (revT x)))ᵀ.det ≠ 0 := by
    rw [Matrix.det_transpose]; exact (c.good _).normE_det
  have q' (d) : (n.foil d).uncurry (revT x) =
      (Reduced.normE (n.u.uncurry (revT x)))ᵀ *ᵥ d.uncurry (revT x) := rfl
  rw [q', inv_mv e, unc_add, Pi.add_apply, see_unc, stretch_unc, revT_revT, tug_unc,
    Matrix.mulVec_add, Matrix.mulVec_mulVec, ← pullMat_mul, mul_revM_sq, pullMat_one,
    Matrix.one_mulVec]

end Twins
end Loom

/-!
## The target of the reflection

We turn a physical variation `k` into an adjoint solution using
the transpose of the auxiliary constraint equation. A key property
is `kills`: modulo an infinitesimal gauge, the variation kills the
whole range of the constraint correction `B`. Here this is done
in integral form, pane by pane, using smooth probes supported on
the open disk. The solution of the adjoint reduced equation then follows
from Einstein-Hilbert symmetry and `kills`.

Together with the gauge-removal and matching lemmas this completes
the proof of `Shuttle`.
-/

namespace Loom

/-! ## Physical currents -/

namespace Silver

variable (r : l.Silver s P)
include r

omit r in
lemma congr {p : ℝ} {k : ℕ} {n : ℤ} {I : Type} [Fintype I]
    {u v w : Ground (I → ℝ)} (h : Probe p k u)
    (e : EqOn v.uncurry w.uncurry lens) : clasp p n v u = clasp p n w u := by
  refine clasp_congr (fun x hx => ?_)
  by_cases hl : x ∈ lens
  · rw [e hl]
  · rw [h.zero hx hl, dotProduct_zero, dotProduct_zero]

lemma spin {k h : U} (hk : Profile 2 k) (hv : Clear (l.lin s k))
    (hh : Probe l.span 2 h) (n) : clasp l.span n k (l.lin s h) = 0 := by
  suffices clasp l.span n k (l.lin s h) = clasp l.span n h (l.lin s k) by
    rw [this, clasp_comm, congr hh (w := 0) hv, map_zero, LinearMap.zero_apply]
  have g x : ContDiffAt ℝ 2 (gland s.ch l.u) x := (r.gland_ok x).of_le (by decide)
  refine clasp_div r.span_pos (m := fun i =>
    Ground.curry (Weak.green 0 (gland s.ch l.u) k.uncurry h.uncurry i)) ?_ ?_ ?_
  · refine fun i => ⟨?_, ?_⟩
    · rw [Ground.uncurry_curry]
      exact contDiff_iff_contDiffAt.mpr fun x => Weak.green_cd (r.det x) (g x)
        hk.cd.contDiffAt hh.profile.cd.contDiffAt _
    · intro t x j
      simp only [Ground.curry, Weak.green, Pi.sub_apply, Weak.fluxM, Weak.momentum, ← fab_unc,
        ← Ground.uncurry_j1, Ground.uncurry_tx, hk.per t x j, hh.profile.per t x j,
        tper_j1 r.fabric_ok.per t x j, tper_j1 hk.per t x j, tper_j1 hh.profile.per t x j]
  · intro m
    funext x
    exact Weak.green_zero_at (.inr (hh.off (.inr ⟨m, tx_zero ..⟩))) _
  · intro x
    simp only [lin_unc, Ground.uncurry_curry]
    exact Weak.current_lin (r.det x) (g x) hk.cd.contDiffAt hh.profile.cd.contDiffAt

variable [WardAPI]

lemma grip {b u : W} (hb : Profile 1 b) (hu : Probe l.span 100 u) (n) :
    clasp l.span n (l.clutch s b) ((l.aux .c).raw u) =
      clasp l.span n (-l.tug s b) (l.correct u) := by
  let m (i) : Ground ℝ := fun t x =>
    q i *ᵥ l.correct u t x ⬝ᵥ l.latch s b t x
  have w := (r.correct_probe hu).lower (by decide : 1 ≤ 2)
  have v := r.latch_ok hb
  rw [clasp_comm, clasp_comm _ _ (-l.tug s b)]
  refine clasp_div r.span_pos (m := m) ?_ ?_ ?_
  · refine fun i => ⟨(contDiff_const.matrix_mulVec w.profile.cd).dotProduct v.cd, ?_⟩
    intro t x j
    simp only [m, w.profile.per t x j, v.per t x j]
  · intro i
    funext x
    simp only [m, w.quiet.eq, Matrix.mulVec_zero, zero_dotProduct, Pi.zero_apply]
  · intro x
    have e := Weak.current_D (gland s.ch l.u) (w.profile.diff_one x) (v.diff_one x)
    rw [Weak.K, r.tug_neg hb, Weak.D, ← rip,
      r.correct_div (hu.profile.of_le (by decide))] at e
    have c : (l.clutch s b).uncurry x =
        (Reduced.normC (l.u.uncurry x))ᵀ *ᵥ (l.latch s b).uncurry x := rfl
    rw [c, ← mv_dot]
    exact e

/-! ## Testing the reduced equation -/

omit [WardAPI] in
lemma raw_off {h : U} (hh : Probe l.span 120 h)
    {x} (hx : sp x ∈ cube) (hl : x ∉ lens) :
    (l.red.raw h).uncurry x = 0 := by
  rw [r.raw]
  change fderiv ℝ _ _ ((l.scene.denv l.u h).uncurry x, h.j2.uncurry x) = 0
  have a : (l.scene.denv l.u h).uncurry x = 0 :=
    (eventually_zero_of_notMem_footprint hx (fun he => hl
      (r.senders (orthodox.denvξ_subset _ _ _ _ he)))).eq_of_nhds
  have j : j2 (0 : V 4 → G) x = 0 := by
    simpa only [zero_smul] using (j2_smul (0:ℝ) (0 : V 4 → G) x)
  rw [a, Ground.uncurry_j2, j2_congr (hh.off (.inl ⟨hx, hl⟩)), j, Prod.mk_zero_zero, map_zero]

lemma tensile {h : U} (hh : Probe l.span 120 h) (k : U) (n) :
    clasp l.span n (l.foil k) (l.red.raw h) =
      clasp l.span n k (l.lin s (l.stretch s h) + l.correct (l.gauge h)) := by
  have st := r.stretch_probe hh
  refine clasp_congr (fun x hx => ?_)
  rw [unc_add, Pi.add_apply]
  by_cases hl : x ∈ lens
  · rw [lin_stretch, ← r.dward (hh.profile.of_le (by decide)) hl]
    exact (dot_mv _ (Reduced.normE (l.u.uncurry x)) _).symm
  rw [r.raw_off hh hx hl, (r.correct_probe (r.gauge_probe hh)).zero hx hl,
    lin_unc, Weak.lin_zero_at (st.off (.inl ⟨hx, hl⟩)), add_zero,
    dotProduct_zero, dotProduct_zero]

lemma tester {k : U} (hk : Profile 2 k) (hv : Clear (l.lin s k))
    (hw : Profile 2 (l.foil k))
    (kill : ∀ n u, Probe l.span 100 u → clasp l.span n k (l.correct u) = 0) :
    Clear (l.red.dual.raw (l.foil k).rev) := by
  have hp : 0 < l.red.delay.span := r.span_pos
  have sh := r.shiny.of_le (by decide : 2 ≤ 200)
  have c : Continuous (l.red.formal (l.foil k)).uncurry :=
    continuous_iff_continuousAt.mpr fun x =>
      ((cont_formal sh hw.class).at (mem_univ (x 0))).continuousAt
  have he : Clear (l.red.formal (l.foil k)) := by
    refine separated (k := 120) r.span_pos c (fun h hh n => ?_)
    rw [← clasp_swap sh r.span_pos rfl (hh.lower (by decide)) hw,
      r.tensile hh, map_add, kill n _ (r.gauge_probe hh),
      r.spin hk hv ((r.stretch_probe hh).lower (by decide)), add_zero]
  rw [← literal sh hp hw] at he
  intro x hx
  simpa [Ground.uncurry, Ground.rev_apply] using he (rev_lens hx)

lemma kills {k : U} {f b : W} (hb : Profile 1 b)
    (hc : Profile 2 (l.clutch s b))
    (hf : ∀ n (u : W), Probe l.span 1 u → clasp l.span n k (l.correct u) = clasp l.span n f u)
    (he : EqOn ((l.aux .c).formal (l.clutch s b)).uncurry f.uncurry lens)
    (n u) (hu : Probe l.span 100 u) :
    clasp l.span n (k+l.tug s b) (l.correct u) = 0 := by
  have sh := (r.aux_shiny .c).of_le (by decide : 2 ≤ 200)
  rw [map_add, LinearMap.add_apply, hf n u (hu.lower (by decide)), ← congr hu he,
    ← clasp_swap sh r.span_pos rfl (hu.lower (by decide)) hc, r.grip hb hu,
    map_neg, LinearMap.neg_apply, neg_add_cancel]

end Silver

/-! ## Producing testers -/

namespace Tailored

open Stabilization.Return

variable [FiniteDimensional ℝ Z]

/-- Invoke the constraint-adjoint solver; convert back to the
formal transpose (without reversing). -/
lemma formal_solution (t : l.Tailored s P) {f : Z → W}
    (hf : Yarn s.other P 100 S f) (g : Grows S.symm (-P)) :
    ∃ y : Z → W, Yarn s.other P 60 S y ∧
      ∀ z, EqOn ((l.aux .c).formal (y z)).uncurry (f z).uncurry lens := by
  obtain ⟨v, hv, e⟩ := t.solve g hf.rev
  refine ⟨_, hv.rev, fun z x hx => ?_⟩
  rw [← literal ((t.aux_shiny .c).of_le (by decide)) t.toSilver.span_pos
    ((hv.rev.fine z).profile.of_le (by decide)), Ground.rev_rev]
  simpa [Ground.uncurry, Ground.rev_apply] using e z (rev_lens hx)

variable [WardAPI] [GeometryAPI]

local notation "T" => turnBy (s.step P) S

lemma target (t : l.Tailored s P) {k : Z → U} (g : Grows (T).symm (-P))
    (h : Yarn s.other P 120 T k) (hv : ∀ z, Clear (l.lin s (k z))) :
    ∃ (w : Z → U) (b : Z → W), Yarn s.other P 40 T w ∧
      Yarn s.other P 60 S b ∧ (∀ z, Clear (l.red.dual.raw (w z).rev)) ∧
      ∀ z, w z = l.foil (k z + l.tug s (b z)) := by
  have r := t.toSilver
  obtain ⟨f, hf, ef⟩ := r.adjoint h
  obtain ⟨y, hy, ey⟩ := t.formal_solution hf g
  obtain ⟨b, hb, eb⟩ := r.unclutch hy
  have ht := r.tug_yarn hb
  have q := (h.lower (by decide)).plus ht
  have hw := r.foil_yarn q
  refine ⟨_, _, hw, hb, fun z => ?_, fun _ => rfl⟩
  have c := r.tug_solution ((hb.fine z).profile.of_le (by decide))
    ((ht.fine z).profile.of_le (by decide)) ((h.fine z).profile.of_le (by decide)) (hv z)
  exact r.tester ((q.fine z).profile.of_le (by decide)) c
    ((hw.fine z).profile.of_le (by decide))
    (r.kills ((hb.fine z).profile.of_le (by decide))
      (by rw [eb]; exact (hy.fine z).profile.of_le (by decide))
      (ef z) (by rw [eb]; exact ey z))

end Tailored
end Loom

open Loom Stabilization.Return

public theorem shuttle [WardAPI] [GeometryAPI] [CovarianceAPI] : Shuttle := by
  intro Z _ _ _ S h s P l n t d q grow g y eqn
  have r := t.toSilver
  have c := d.toSilver
  have u := r.stretch_yarn y
  have k := see_yarn u
  have hv z := q.see_solution r c
    ((u.fine z).profile.of_le (by decide))
    ((k.fine z).profile.of_le (by decide))
    (by unfold Clear; rw [lin_stretch]; exact t.physical grow y eqn z)
  have e : turnBy (s.other.step P) S.symm = (turnBy (s.step P) S).symm := by
    rw [turnBy_symm]
    simp [Side.step]
  have target := d.target (S := S.symm) (k := fun z => see (l.stretch s (h z)))
  rw [e, Side.other_other] at target
  obtain ⟨w, b, hw, hb, he, hom⟩ := target g k hv
  have ha := go_yarn hb
  have thread z : ThreadEq s.ch l.u n.u (h z) ((w z).rev).rev (go (b z)) := by
    rw [Ground.rev_rev, hom]
    exact q.thread r c _ ((hb.fine z).profile.of_le (by decide))
      ((ha.fine z).profile.of_le (by decide))
  exact ⟨_, _, hw.rev, he,
    t.reflects grow y eqn hw.rev (ha.lower (by decide)) thread,
    ha.lower (by decide), thread⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Reflection
