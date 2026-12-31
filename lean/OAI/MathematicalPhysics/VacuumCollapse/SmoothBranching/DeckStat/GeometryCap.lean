module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStatGeometrySeam
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Eikonal.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Lens
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.DrawRay
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GeometryHorizonWindow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Contact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIFT
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Division.ManDivision
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Coord.ManConformalBridge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan.CapAPI

/-!
# Corner stability

Rg3 horizon continuation. Three parts:
* the horizon pencil (first-jet convergence for positions),
* continuing the gap (a defining function and its optical replacement),
* final corner stability (the quiet certificate).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat

set_option autoImplicit false

noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

/-!
# The horizon pencil

Through the outgoing quiet slab we need differential convergence for
positions **of the horizon rays**. Below we prove this

* at short times using the overlap passage to the chamber, where we
  have the corrected sheet and flow, and
* at long times by switching to the corrected flow in the interior of
  the slab. To start the latter we don't have to transition corrections:
  two short-time positions determine corrected momentum (up to scale).

Cf. Rg3 horizon continuation.
-/

section

open Ultra _root_.Filter _root_.Set Function
open Geometry Bichar Cyl Attach.Door
open scoped Topology _root_.Matrix Matrix.Norms.Elementwise _root_.ContDiff
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-- Data for the pencil argument. -/
structure Beam where
  /-- Quiet-cap metric. -/
  g : Met
  P : Pattern
  /-- Chamber metric. -/
  h : Met
  H : Sheet

namespace Beam

variable (b : Beam)

def r := b.P.sectionAt b.H.radGraph

/-- Eikonal slice label. -/
def A : V 3 → ℝ := -b.P.marker b.r

def π := b.P.project b.r

def seed (y : V 3) : Phase := (b.π y, grad b.A (b.π y))

def pos (p : ℝ × V 3) := (ray b.g 0 (b.seed p.2) p.1).1

structure Good : Prop where
  pat : b.P.Good
  valid : b.H.Valid b.h
  shell : b.H.InShell 0.136 0.183

variable {b} {n : ℕ∞ω} {y : V 3}

lemma cd_r (hr : b.H.Reg n) (hy : y ≠ 0) : ContDiffAt ℝ n (b.r ∘ angle) y :=
  ((hr _ (rad_angle y)).comp y
    (contDiffAt_const.prodMk (contDiffAt_angle hy))).fst

lemma marker_zero : b.P.marker b.r y = 0 ↔ b.A y = 0 := neg_eq_zero.symm

lemma ne (hy : b.A y = 0) : y ≠ 0 := Pattern.ne_of_nonneg (marker_zero.mpr hy).ge

namespace Good

variable (h : b.Good)
include h

lemma band : InBand b.r := fun _ _ => h.shell.bounds _ _

lemma π_eq (hy : b.A y = 0) : b.π y = y :=
  h.pat.project_eq (marker_zero.mpr hy)

lemma A_π (y : V 3) : b.A (b.π y) = 0 :=
  marker_zero.mp (h.pat.marker_project h.band y)

lemma π_ne (y : V 3) : b.π y ≠ 0 := ne (h.A_π y)

lemma cd_A_of_reg (hn : n ≤ ∞) (hr : b.H.Reg n) (hy : y ≠ 0) :
    ContDiffAt ℝ n b.A y :=
  (h.pat.cd_marker hn hy (cd_r hr hy)).neg

lemma cd_A (hy : y ≠ 0) : ContDiffAt ℝ 2 b.A y :=
  h.cd_A_of_reg (by decide) h.valid.reg hy

lemma grad_ne (hy : y ≠ 0) : grad b.A y ≠ 0 := by
  have hd := (h.cd_A hy).differentiableAt (by decide)
  have hm : DifferentiableAt ℝ (b.P.marker b.r) y := by
    simpa only [A, neg_neg] using hd.neg
  intro hz
  have e := grad_dot b.A y y
  rw [hz, zero_dotProduct, A, fderiv_neg, neg_apply] at e
  exact (h.pat.marker_fderiv_pos hy hm).ne' (neg_eq_zero.mp e.symm)

lemma cd_π (hy : y ≠ 0) : ContDiffAt ℝ 2 b.π y :=
  (contDiffAt_const (c := b.P.Q)).smul
    (((contDiffAt_toDisk (Pattern.profile_ne h.band y)).of_le (by decide)).comp y
      ((cd_r h.valid.reg hy).smul (contDiffAt_angle hy)))

lemma cd_seed (hy : y ≠ 0) : ContDiffAt ℝ 1 b.seed y := by
  have d := (h.cd_π hy).of_le (m := 1) (by decide)
  have e : ContDiffAt ℝ 1 (grad b.A) (b.π y) :=
    contDiffAt_pi.mpr fun i => (h.cd_A (h.π_ne y)).pd i (by decide)
  exact d.prodMk (e.comp y d)

lemma cd_pos {p : ℝ × V 3} (hy : p.2 ≠ 0)
    (hl : Lives b.g 0 (b.seed p.2) p.1) :
    ContDiffAt ℝ 1 b.pos p := by
  have d : ContDiffAt ℝ 1 (fun q : ℝ × V 3 => ((0 : ℝ), b.seed q.2, q.1)) p :=
    contDiffAt_const.prodMk (((h.cd_seed hy).comp p contDiffAt_snd).prodMk contDiffAt_fst)
  exact (hl.cd1.comp p d).fst

lemma cont_ray {s : ℝ} (hy : y ≠ 0) (l : Lives b.g 0 (b.seed y) s) :
    ContinuousAt (fun z => ray b.g 0 (b.seed z) s) y :=
  l.cd1.continuousAt.comp (f := fun z => (0, b.seed z, s))
    (continuousAt_const.prodMk ((h.cd_seed hy).continuousAt.prodMk continuousAt_const))

end Good

lemma pos_zero (b : Beam) (y : V 3) : b.pos (0, y) = b.π y := by
  simp [pos, seed]

/-! ## Transferring to chamber -/

/-- Chamber description of position. -/
def Y (b : Beam) (q : ℝ × V 3) :=
  (ray b.h b.P.T (b.H.phase b.P.T (angle q.2)) q.1).1

abbrev At (b : Beam) := Corner.Passage b.P b.g b.h

namespace Good

variable (h : b.Good) {E : Change} (a : b.At E (tx 0 (b.π y)))
include h a

omit h in
lemma slice : E.f ∘ tx 0 =ᶠ[𝓝 (b.π y)] (fun z => toE (tx (b.P.plus z) z)) := by
  simpa [Function.comp_def, Pattern.plus_bottom] using a.slice (by simp)

lemma start : E.f (tx 0 (b.π y)) = b.H.pt b.P.T (angle y) := by
  have pr := h.pat.project_toE h.band y
  refine (slice a).eq_of_nhds.trans ?_
  rw [π, h.pat.plus_inner pr.1.le]
  refine pr.2.trans ?_
  simp only [Pattern.profile, Sheet.pt, Sheet.phase_fst, angle_angle]
  rfl

lemma trace : ∀ᶠ z in 𝓝 (b.π y),
    b.A z = b.H.gap (E.f (tx 0 z)) ∧ E.time (tx 0 z) = b.P.T := by
  have hn := h.π_ne y
  have hl : -0.001 < b.A (b.π y) := by rw [h.A_π]; norm_num
  filter_upwards [eventually_ne_nhds hn, (h.cd_A hn).continuousAt.eventually
    (eventually_gt_nhds hl), slice a] with z hz hl e
  have r := h.pat.high_of_marker h.band hz (neg_le_neg_iff.mp hl.le)
  have r' := (show (0.126 : ℝ) ≤ 0.135 by norm_num).trans r.le
  simp only [Function.comp_apply] at e
  rw [Change.time, e]
  constructor
  · exact neg_eq_iff_eq_neg.mpr (h.pat.marker_gap hz r' b.H.radGraph)
  · rw [(h.pat.plus_high hz r').2, tx_zero]

lemma back : E.back b.h (tx 0 (b.π y)) (b.H.phase b.P.T (angle y)).2 =
    b.H.facing b.P.T (angle y) • grad b.A (b.π y) := by
  let L := (txCLE 3).toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ (V 3))
  have dg : ContDiffAt ℝ 2 b.H.gap (E.f (tx 0 (b.π y))) := by
    rw [h.start a]
    exact h.valid.radGraph_reg.cd_gap_zero (mem_univ _) (h.valid.gap_pt ..)
  have de := (a.at_point.cd.differentiableAt (by decide)).hasFDerivAt
  have e : b.A =ᶠ[𝓝 (b.π y)] (b.H.gap ∘ E.f) ∘ tx 0 :=
    (h.trace a).mono fun _ he => he.1
  have d := (((dg.differentiableAt (by decide)).hasFDerivAt.comp _ de).comp _
    (show HasFDerivAt (tx 0) L (b.π y) from L.hasFDerivAt)).congr_of_eventuallyEq e
  refine dotProduct_eq_iff.mp fun v => ?_
  rw [Change.back, a.sign, one_smul, ← dot_tx_zero, dotProduct_comm, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, Change.jac, jacmat_mulVec, smul_dotProduct, grad_dot, d.fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h.start a, dotProduct_comm]
  exact h.valid.conormal _ _ _

variable [ChangeAPI]

lemma scaled_phase :
    rescale (b.H.facing b.P.T (angle y)) (E.phase b.g 0 (b.seed y)) =
      b.H.phase b.P.T (angle y) := by
  apply Prod.ext
  · change sp (E.f (tx 0 (b.π y))) = _
    rw [h.start a, Sheet.sp_pt]
  · change _ • E.push b.g (tx 0 (b.π y)) (grad b.A (b.π y)) = _
    rw [← a.at_point.push_smul (h.shell.face ..).le, ← h.back a, a.at_point.push_back]

omit a in
lemma position {t : ℝ}
    (ht : Through b.g {z | b.At E z} 0 (b.seed y) t) :
    sp (E.f (tx t (b.pos (t, y)))) = b.Y (E.time (tx t (b.pos (t, y))), y) := by
  have a : b.At E (tx 0 (b.π y)) := ht.start
  have eq : E.time (tx 0 (b.seed y).1) = b.P.T := (h.trace a).self_of_nhds.2
  have r := ChangeAPI.ray_map ht (fun _ hz => hz.at_point)
  rw [eq] at r
  unfold Y pos
  simp only
  rw [← h.scaled_phase a, ray_rescale (h.shell.face ..), r]
  rfl

end Good

lemma open_at [ChangeAPI] (b : Beam) (E : Change) : IsOpen {z | b.At E z} := by
  apply isOpen_iff_mem_nhds.mpr
  intro z (h : b.At E z)
  by_cases ht : z 0 = 0
  · filter_upwards [h.at_point.eventually, continuous_sp.continuousAt.eventually
      (h.slice ht).eventuallyEq_nhds] with x hx e
    exact ⟨h.sign, hx, fun _ => e⟩
  · filter_upwards [h.at_point.eventually,
      (continuous_apply 0).continuousAt.eventually (eventually_ne_nhds ht)] with x hx ht
    exact ⟨h.sign, hx, fun e => (ht e).elim⟩

abbrev Label := ℝ × V 3
abbrev Pair := Label × V 3

def graph (b : Beam) (p : Label) : Pair := (p, b.pos p)

/-- Implicit system for the position. -/
def F (b : Beam) (E : Change) (q : Pair) : Pair :=
  let x := E.f (tx q.1.1 q.2)
  (q.1, sp x - b.Y (x 0, q.1.2))

lemma Good.through {U} (h : b.Good) (ho : IsOpen U) {p : Label} (hn : p.2 ≠ 0)
    (ht : Through b.g U 0 (b.seed p.2) p.1) :
    ∀ᶠ q in 𝓝 p, Through b.g U 0 (b.seed q.2) q.1 := by
  have c : ContinuousAt (fun q : Label => ((0 : ℝ), b.seed q.2, q.1)) p :=
    continuousAt_const.prodMk
      (((h.cd_seed hn).continuousAt.comp continuousAt_snd).prodMk continuousAt_fst)
  exact c.eventually (ht.eventually ho)

theorem block_injective {X Y Z W : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : X × Y → X × Z} {x : X} {y : Y} (df : DifferentiableAt ℝ f (x, y))
    (fst : ∀ p, (f p).1 = p.1)
    {g : X × Z → W} (dg : DifferentiableAt ℝ g (f (x, y)))
    (hi : Injective (fderiv ℝ (fun z => g (f (x, z))) y)) :
    Injective (fderiv ℝ f (x, y)) := by
  have dz := df.hasFDerivAt.fst
  simp only [fst] at dz
  have e := dz.unique hasFDerivAt_fst
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨u, v⟩ huv
  have hu : u = 0 := by
    have ez := DFunLike.congr_fun e (u, v)
    simpa [huv] using ez.symm
  subst u
  suffices v = 0 by simp [this]
  apply hi
  rw [map_zero]
  have d := (dg.hasFDerivAt.comp _ df.hasFDerivAt).comp y
    ((hasFDerivAt_const x y).prodMk (hasFDerivAt_id y))
  change fderiv ℝ ((g ∘ f) ∘ Prod.mk x) y v = 0
  rw [d.fderiv]
  simp [huv]

variable [ChangeAPI] {E : Change}

lemma Good.implicit {p : Label} (h : b.Good) (hn : p.2 ≠ 0)
    (ht : Through b.g {z | b.At E z} 0 (b.seed p.2) p.1) :
    b.F E ∘ b.graph =ᶠ[𝓝 p] (fun q => (q, 0)) := by
  filter_upwards [h.through (open_at ..) hn ht] with q hq
  exact Prod.ext rfl (sub_eq_zero.mpr (h.position hq))

lemma Good.inj (h : b.Good) (a : b.At E (tx 0 (b.π y)))
    (df : DifferentiableAt ℝ (b.F E) (b.graph (0, y))) :
    Injective (fderiv ℝ (b.F E) (b.graph (0, y))) := by
  rw [graph, pos_zero] at df ⊢
  let g (q : Pair) := tx b.P.T (q.2 + b.Y (b.P.T, y))
  have dg : Differentiable ℝ g := (txCLE 3).differentiable.comp
    ((differentiable_const _).prodMk (differentiable_snd.add_const _))
  refine block_injective df (fun _ => rfl) (dg _) ?_
  have eq : (fun z => g (b.F E ((0, y), z))) =ᶠ[𝓝 (b.π y)] E.f ∘ tx 0 := by
    filter_upwards [h.trace a] with z hz
    simp only [g, F, Function.comp_apply]
    rw [← hz.2, Change.time, sub_add_cancel, tx_sp]
  let L := (txCLE 3).toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ (V 3))
  rw [eq.fderiv_eq, ((a.at_point.cd.differentiableAt (by decide)).hasFDerivAt.comp _
    (show HasFDerivAt (tx 0) L (b.π y) from L.hasFDerivAt)).fderiv]
  intro v w e
  have : tx 0 v = tx 0 w := by
    apply Matrix.mulVec_injective_of_isUnit
      ((Matrix.isUnit_iff_isUnit_det _).mpr a.at_point.jac_unit)
    rw [Change.jac, jacmat_mulVec, jacmat_mulVec]
    exact e
  simpa using congrArg sp this

end Beam

/-! ## Tracking the marker, and Y -/

namespace Corner

open Beam

variable (C : Corner) {y₀ : V 3} {y : Hy (V 3)}

def B₀ : Beam := ⟨C.cap₀.g, C.pat₀, ge C.g₀, C.H₀⟩

def B : Hy Beam := ⟨C.d.c.g, C.pat, ge C.g, C.H⟩

lemma base : C.B₀.Good := ⟨C.ready.good, C.valid₀, C.shell₀⟩

lemma beams : Ev C.B.Good := by
  filter_upwards [C.pat_good, C.valid, C.shell] with i p v s using ⟨p, v, s⟩

lemma Q : Near (𝓝 C.B₀.P.Q) C.B.P.Q := C.offset.add (.const 1)

lemma T : Near (𝓝 C.B₀.P.T) C.B.P.T := C.Q.tendsto.log C.base.pat.Q_pos.ne'

lemma r (hy : y₀ ≠ 0) :
    TendsCAt 1 uf (fun _ => C.B.r ∘ angle) (C.B₀.r ∘ angle) y₀ := by
  have h := C.tracks.at_sphere C.B₀.P.T (rad_angle y₀)
  simp only [add_zero] at h
  exact (((tendsCAt_const C.T.tendsto).prodMk (contDiffAt_angle hy).tendsCAt).andThen h).fst

lemma tendsA (hy : y₀ ≠ 0) :
    TendsCAt 1 uf (fun _ => C.B.A) C.B₀.A y₀ := by
  have hm := C.base.pat.tends_marker (by decide) hy (C.r hy)
  have hs : TendsCAt 1 uf (fun _ z => C.B₀.P.Q • C.B.P.Q⁻¹ • z) id y₀ := by
    have hs := (tendsCAt_const (tendsto_const_nhds (x := C.B₀.P.Q))).smul
      ((tendsCAt_const (C.Q.tendsto.inv₀ C.base.pat.Q_pos.ne')).smul
        (tendsCAt_id (x := y₀) (n := 1)))
    simpa [smul_inv_smul₀ C.base.pat.Q_pos.ne'] using! hs
  refine (hs.andThen hm).neg.uf_congr fun z _ => ?_
  filter_upwards [C.beams] with i b
  exact congrArg Neg.neg (b.pat.marker_rescale C.base.pat _ z).symm

lemma π (hy : y₀ ≠ 0) :
    TendsCAt 1 uf (fun _ => C.B.π) C.B₀.π y₀ :=
  (tendsCAt_const C.Q.tendsto).smul
    (((C.r hy).smul (contDiffAt_angle hy).tendsCAt).andThen
      ((contDiffAt_toDisk (Pattern.profile_ne C.base.band y₀)).of_le (by decide)).tendsCAt)

lemma gradA (hy : y₀ ≠ 0) (cy : Near (𝓝 y₀) y) :
    Near (𝓝 (SmoothBranching.grad C.B₀.A y₀)) (SmoothBranching.grad C.B.A y) := by
  have j := (C.tendsA hy).nearJet (n := 1) cy
  exact tendsto_pi_nhds.mpr fun i => (j.pd (m := 0) i le_rfl).near.tendsto

lemma seed (hy : y₀ ≠ 0) (cy : Near (𝓝 y₀) y) :
    Near (𝓝 (C.B₀.seed y₀)) (C.B.seed y) := by
  have c := (C.π hy).uf_near cy
  exact c.prodMk (C.gradA (C.base.π_ne y₀) c)

lemma base_pc {g : Met} {c : Corr} {s : ℝ} {e : Phase}
    (h : c.Fiber (tx s e.1)) (t : ℝ) :
    (pcRay g c s (normed (c.dress s e)) t).1 = (ray g s e t).1 := by
  obtain ⟨r, hr, eq⟩ := exists_rescale (c.dress s e)
  have b : c.undress s (rescale r (c.dress s e)) = rescale r e := by
    refine Prod.ext rfl ?_
    change c.bwd _ (r • c.fwd (tx s e.1) e.2) = _
    rw [← h.smul hr.le]
    exact h.left _
  rw [pcRay, cRay, eq, b, ray_rescale hr]
  rfl

lemma stays (s t : ℝ) (x : V 3) :
    Through (ge C.g₀) C.region s (C.H₀.phase s x) t := by
  refine ⟨C.valid₀.lives .., fun u _ => ?_⟩
  change tx u (pRay (ge C.g₀) s (C.H₀.phase s x) u).1 ∈ C.region
  rw [C.valid₀.invariant]
  exact C.inside _ _ (C.H₀.rad_step ..)

lemma Y {q : Label} (hy : q.2 ≠ 0) : TendsCAt 1 uf (fun _ => C.B.Y) C.B₀.Y q := by
  have tr := C.tracks.phase C.B₀.P.T (rad_angle q.2)
  simp only [add_zero] at tr
  have t := tendsCAt_const (x := q) (n := 1) C.T.tendsto
  have ps := (t.prodMk (tendsCAt_snd.andThen (contDiffAt_angle hy).tendsCAt)).andThen tr
  have ht := C.stays C.B₀.P.T q.1 (angle q.2)
  have hf := (t.prodMk (ps.prodMk tendsCAt_fst)).andThen (C.weak.proj _ ht)
  refine hf.fst.uf_congr fun p cp => ?_
  have c := near_tx C.T (ps.fst.uf_near cp)
  filter_upwards [c.index_pair.ev (C.weak.corr.eventually_regular _ ht.start)] with i h
  exact base_pc (e := C.H.phase C.B.P.T (angle p.2)) h.self_of_nhds.1 _

/-! ## Short-time argument -/

theorem cancel {D F G : Type}
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {f : Hy (D → F)} {f₀ : D → F} {g : Hy (F → G)} {g₀ : F → G}
    {x : Hy D} {x₀ : D}
    (hg : NearJet 1 g g₀ (f x) (f₀ x₀))
    (hi : Injective (fderiv ℝ g₀ (f₀ x₀)))
    (cf : Ev (ContinuousAt f x)) (cf₀ : ContinuousAt f₀ x₀)
    (h : NearJet 1 (g ∘ f) (g₀ ∘ f₀) x x₀) :
    NearJet 1 f f₀ x x₀ := by
  refine ⟨h.point, hg.tendsJet.cancel le_rfl ?_ cf cf₀ hg.point.tendsto h.tendsJet⟩
  obtain ⟨L, l⟩ := (fderiv ℝ g₀ (f₀ x₀)).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  refine ⟨L.toContinuousLinearMap, ContinuousLinearEquiv.refl ℝ _, ?_⟩
  exact ContinuousLinearMap.ext fun v => (DFunLike.congr_fun l v).symm

/-- Convergence of positions through first derivatives, at p. -/
def Tracks (p : Label) : Prop :=
  ∀ q : Hy Label, Near (𝓝 p) q → Ev (0 ≤ q.1) →
    NearJet 1 C.B.pos C.B₀.pos q p

variable {E : Hy Change} {p : Label} {q : Hy Label}

lemma nearF (hn : p.2 ≠ 0) (cg : Near (𝓝 (C.B₀.graph p)) (C.B.graph q))
    (ce : NearJet 1 E.f C.E₀.f (tx q.1 (C.B.pos q)) (tx p.1 (C.B₀.pos p))) :
    NearJet 1 (C.B.F E) (C.B₀.F C.E₀) (C.B.graph q) (C.B₀.graph p) := by
  have i := NearJet.id (n := 1) cg
  have x := ((i.fst.fst.prodMk i.snd).post (txCLE 3).contDiff.contDiffAt).andThen ce
  have y := (x.apply 0).prodMk i.fst.snd
  exact i.fst.prodMk ((x.post contDiff_sp.contDiffAt).sub
    (y.andThen ((C.Y (q := (_, p.2)) (by exact hn)).nearJet y.near)))

abbrev Raw := RawLite C.U C.B.g C.B₀.g

lemma flow (r : C.Raw) (hn : p.2 ≠ 0)
    (hp : Through C.B₀.g C.U 0 (C.B₀.seed p.2) p.1)
    (cq : Near (𝓝 p) q) (ht : Ev (0 ≤ q.1)) :
    Ev (Lives C.B.g 0 (C.B.seed q.2) q.1) ∧
    Near (𝓝 (ray C.B₀.g 0 (C.B₀.seed p.2) p.1)) (ray C.B.g 0 (C.B.seed q.2) q.1) :=
  r.flow hp (.const _) (C.seed hn cq.snd) cq.fst (ev_const.mpr le_rfl) ht

lemma round (x : V 3) : C.B₀.π x = C.P.a • angle x := by
  have ha := C.ready.radius.1
  have eq : angle (ofDisk (C.P.a • angle x)) = angle x := by
    rw [ofDisk, angle_smul (Real.exp_pos _), angle_smul ha, angle_angle]
  have e := rad_smul_angle (ofDisk (C.P.a • angle x))
  rw [eq] at e
  have er : C.B₀.r (angle x) = rad (ofDisk (C.P.a • angle x)) := C.plate _ (rad_angle x)
  have q : C.B₀.P.Q = 1 := zero_add _
  rw [Beam.π, Pattern.project, Pattern.profile, er, q, one_smul, e, toDisk_ofDisk]

lemma rad_round (x : V 3) : rad (C.B₀.π x) = C.P.a := by
  rw [C.round, rad_smul, rad_angle, mul_one, abs_of_pos C.ready.radius.1]

lemma short [ChangeAPI] [CurvatureAPI] [SecondAPI] [Overlap.API]
    (r : C.Raw) (hn : y₀ ≠ 0) :
    ∀ᶠ t in 𝓝 0, C.Tracks (t, y₀) := by
  have ha := C.rad_round y₀
  obtain ⟨E, hp⟩ := C.passage ha r
  obtain ⟨U, hu, ho, hz⟩ := mem_nhds_iff.mp
    (inter_mem (C.collar.op.mem_nhds (C.a_U ha)) hp)
  have self : Through C.B₀.g U 0 (C.B₀.seed y₀) 0 :=
    through_refl ⟨r.regular (C.a_U ha), C.base.grad_ne (C.base.π_ne y₀)⟩ hz
  have sub : U ⊆ C.U := hu.trans inter_subset_left
  have jet {t : ℝ} (ht : Through C.B₀.g U 0 (C.B₀.seed y₀) t)
      {q : Hy Label} (cq : Near (𝓝 (t, y₀)) q) (hnn : Ev (0 ≤ q.1)) :
      NearJet 1 (C.B.F E) (C.B₀.F C.E₀) (C.B.graph q) (C.B₀.graph (t, y₀)) := by
    have c := (C.flow r (p := (t, y₀)) hn (ht.mono sub) cq hnn).2.fst
    exact C.nearF hn (cq.prodMk c)
      ((hu ht.finish).2.2 (near_tx cq.fst c) (by simpa using hnn)).2
  have d := (jet self (.const _) (ev_const.mpr le_rfl)).cd₀
  have hi := C.base.inj (hu hz).2.1 (d.differentiableAt (by decide))
  have cg {t} (h : Through C.B₀.g U 0 (C.B₀.seed y₀) t) :
      ContinuousAt C.B₀.graph (t, y₀) :=
    continuousAt_id.prodMk (C.base.cd_pos (p := (t, y₀)) hn h.lives).continuousAt
  have ct : Tendsto (fun t => (t, y₀)) (𝓝 0) (𝓝 ((0 : ℝ), y₀)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [ct.eventually (C.base.through ho (p := (0, y₀)) hn self),
    (((d.continuousAt_fderiv (by decide)).comp (cg self)).tendsto.comp ct).eventually
      (ContinuousLinearMap.isOpen_injective.eventually_mem hi)] with t ht i
  intro q cq hnn
  have pass : Ev (Through C.B.g {z | C.B.At E z} 0 (C.B.seed q.2) q.1) :=
    r.through (ht.mono sub) (.const _) (C.seed hn cq.snd) cq.fst (ev_const.mpr le_rfl) hnn
      fun u hul _ cx nn => ((hu (ht.mem u hul)).2.2 cx nn).1
  refine (cancel (jet ht cq hnn) i ?_ (cg ht) ?_).snd
  · filter_upwards [pass, C.beams, cq.snd.ev_ne (.const 0) hn] with j h b n
    exact continuousAt_id.prodMk (b.cd_pos n h.lives).continuousAt
  · refine ((NearJet.id cq).prodMk (.fixed (c := 0) cq)).congr ?_
      (C.base.implicit (p := (t, y₀)) hn (ht.mono (fun _ h => (hu h).2.1))).symm
    filter_upwards [pass, C.beams, cq.snd.ev_ne (.const 0) hn] with j h b n
    exact (b.implicit n h).symm

/-! ## Continuing the pencil -/

def insideSlab : Set (V 4) := {z ∈ C.U | 0 < z 0}

structure RayLimits (C : Corner) where
  raw : C.Raw
  corr : Hy Corr
  interior : Bichar.Weak uf (fun _ => C.B.g) (@corr) C.B₀.g C.insideSlab

/-- A positive interior time at a fixed angular parameter. -/
structure Slot (y₀ : V 3) (s : ℝ) : Prop where
  ne : y₀ ≠ 0
  pos : 0 < s
  path : Through C.B₀.g C.U 0 (C.B₀.seed y₀) s

variable {C} {s t : ℝ}

lemma Slot.track (hs : C.Slot y₀ s) (ht : C.Tracks (s, y₀)) :
    TendsCAt 1 uf (fun _ => C.B.pos) C.B₀.pos (s, y₀) :=
  TendsCAt.of_nearJet (n := 1) fun q cq => ht q cq ((cq.fst.ev_pos hs.pos).mono fun h => h.le)

namespace RayLimits

variable (R : C.RayLimits)

def jump (s : ℝ) : Hy (V 3 → Phase) :=
  fun y => normed (R.corr.dress s (ray C.B.g 0 (C.B.seed y) s))

end RayLimits

def jump₀ (C : Corner) (s : ℝ) (y : V 3) :=
  normed (ray C.B₀.g 0 (C.B₀.seed y) s)

namespace Slot

variable (R : C.RayLimits) (hs : C.Slot y₀ s)
include hs

lemma info (cy : Near (𝓝 y₀) y) :
    Near (𝓝 (C.jump₀ s y₀)) (R.jump s y) ∧
    Ev (ContinuousAt (R.jump s) y ∧ rad (R.jump s y).2 = 1 ∧
      Lives C.B.g 0 (C.B.seed y) s ∧
      R.corr.Fiber (tx s (C.B.pos (s, y)))) := by
  obtain ⟨l, f⟩ := C.flow R.raw (p := (s, y₀)) hs.ne hs.path
    ((Near.const s).prodMk cy) (ev_const.mpr hs.pos.le)
  have cx := near_tx (Near.const s) f.fst
  have hx : tx s (C.B₀.pos (s, y₀)) ∈ C.insideSlab :=
    ⟨hs.path.finish, hs.pos⟩
  have n : (ray C.B₀.g 0 (C.B₀.seed y₀) s).2 ≠ 0 := hs.path.lives.finish.2
  have d : Near (𝓝 (ray C.B₀.g 0 (C.B₀.seed y₀) s))
      (R.corr.dress s (ray C.B.g 0 (C.B.seed y) s)) :=
    f.fst.prodMk ((cx.prodMk f.snd).index_pair.map (R.interior.corr.value _ hx _ n))
  refine ⟨d.map_nhds (cd_normed (n := 1) n).continuousAt, ?_⟩
  filter_upwards [C.beams, cy.ev_ne (.const 0) hs.ne, l,
    cx.index_pair.ev (R.interior.corr.eventually_regular _ hx), d.snd.ev_ne (.const 0) n]
    with i b hy l reg n
  refine ⟨?_, rad_normed n, l, reg.self_of_nhds.1⟩
  have cr := b.cont_ray hy l
  have ct : ContinuousAt (fun z => tx s (ray C.B.g 0 (C.B.seed z) s).1) y :=
    (txCLE 3).continuous.continuousAt.comp (continuousAt_const.prodMk cr.fst)
  have cf := (reg.self_of_nhds.2 _ l.finish.2).1.continuousAt.tendsto.comp
    (ct.prodMk cr.snd).tendsto
  exact (cd_normed (n := 1) n).continuousAt.tendsto.comp (cr.fst.tendsto.prodMk_nhds cf)

lemma steps (ht : C.Slot y₀ t) :
    Through C.B₀.g C.insideSlab s (C.jump₀ s y₀) t := by
  have h := hs.path.changeStart ht.path
  exact through_normed.mpr ⟨h.lives, fun u hu =>
    ⟨h.mem _ hu, lt_of_lt_of_le (lt_min hs.pos ht.pos) hu.1⟩⟩

lemma position (ht : C.Slot y₀ t) (cq : Near (𝓝 (t, y₀)) q) :
    Ev ((pcRay C.B.g R.corr s (R.jump s q.2) q.1).1 = C.B.pos q) := by
  filter_upwards [(hs.info R cq.snd).2,
    (C.flow R.raw (p := (t, y₀)) ht.ne ht.path cq ((cq.fst.ev_pos ht.pos).mono fun h => h.le)).1]
    with i e l
  rw [RayLimits.jump, base_pc e.2.2.2, e.2.2.1.comp l]
  rfl

lemma local_path : ∀ᶠ p in 𝓝 (s, y₀), Lives C.B₀.g 0 (C.B₀.seed p.2) p.1 :=
  (C.base.through C.collar.op (p := (s, y₀)) hs.ne hs.path).mono fun _ h => h.lives

lemma local_y : ∀ᶠ y in 𝓝 y₀, Lives C.B₀.g 0 (C.B₀.seed y) s :=
  (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hs.local_path

lemma position₀ (ht : C.Slot y₀ t) : ∀ᶠ p in 𝓝 (t, y₀),
    (pRay C.B₀.g s (C.jump₀ s p.2) p.1).1 = C.B₀.pos p := by
  filter_upwards [continuousAt_snd.eventually hs.local_y, ht.local_path] with p l k
  rw [jump₀, pRay_normed, pRay_fst, l.comp k]
  rfl

lemma cont : ContinuousAt (C.jump₀ s) y₀ := by
  have c := C.base.cont_ray hs.ne hs.path.lives
  have n : ContDiffAt ℝ 1 normed (ray C.B₀.g 0 (C.B₀.seed y₀) s) :=
    cd_normed hs.path.lives.finish.2
  exact n.continuousAt.tendsto.comp c.tendsto

lemma unit : rad (C.jump₀ s y₀).2 = 1 := rad_normed hs.path.lives.finish.2

end Slot

/-- Two positions and the radius. -/
def echo (flow : Phase → Phase) (e : Phase) :=
  (e.1, (flow e).1, rad e.2)

lemma echo_inj [LensAPI] {g : Met} {e : Phase} (hl : Lives g s e t)
    (hn : Lens g s e t) (hu : rad e.2 = 1)
    (d : DifferentiableAt ℝ (echo (fun p => pRay g s p t)) e) :
    Injective (fderiv ℝ (echo (fun p => pRay g s p t)) e) := by
  refine block_injective (x := e.1) (y := e.2) d (fun _ => rfl)
    differentiableAt_snd ((injective_iff_map_eq_zero _).mpr fun v hv => ?_)
  have dd : DifferentiableAt ℝ (fun p => (echo (fun p => pRay g s p t) (e.1, p)).2) e.2 :=
    d.snd.comp (f := Prod.mk e.1) e.2 ((differentiableAt_const _).prodMk differentiableAt_id)
  have dd := dd.hasFDerivAt
  refine (hl.lens_fderiv_iff.mp hn) v ?_ ?_
  · have df := dd.snd.fderiv
    change fderiv ℝ rad _ = _ at df
    have z := fderiv_rad hl.start.2 v
    rw [df, dir, hu, inv_one, one_smul, ContinuousLinearMap.comp_apply, hv, map_zero] at z
    exact z.symm
  · have df := dd.fst.fderiv
    change fderiv ℝ (fun p => (ray g s (e.1, p) t).1) e.2 = _ at df
    rw [df, ContinuousLinearMap.comp_apply, hv, map_zero]

namespace RayLimits

variable (R : C.RayLimits)

lemma launch [LensAPI] (hs : C.Slot y₀ s) (ht : C.Slot y₀ t)
    (ss : C.Tracks (s, y₀)) (st : C.Tracks (t, y₀))
    (hl : Lens C.B₀.g s (C.jump₀ s y₀) t) :
    TendsCAt 1 uf (fun _ => R.jump s) (C.jump₀ s) y₀ := by
  let f : Hy (Phase → _) := echo (fun p => pcRay C.B.g R.corr s p t)
  let f₀ := echo (fun p => pRay C.B₀.g s p t)
  have h := hs.steps ht
  have hf : TendsCAt 1 uf @f f₀ (C.jump₀ s y₀) :=
    tendsCAt_fst.prodMk
      ((((tendsCAt_const tendsto_const_nhds).prodMk
        (tendsCAt_id.prodMk (tendsCAt_const tendsto_const_nhds))).andThen
          (R.interior.proj _ h)).fst.prodMk
        (tendsCAt_snd.andThen (contDiffAt_rad h.lives.start.2).tendsCAt))
  have hz : TendsCAt 1 uf (fun _ => f ∘ R.jump s) (f₀ ∘ C.jump₀ s) y₀ := by
    have a := ((tendsCAt_const tendsto_const_nhds).prodMk tendsCAt_id).andThen (hs.track ss)
    have b := ((tendsCAt_const tendsto_const_nhds).prodMk tendsCAt_id).andThen (ht.track st)
    refine (a.prodMk (b.prodMk (tendsCAt_const (tendsto_const_nhds (x := (1 : ℝ)))))).congr
      (ev_prod_iff.mpr fun y cy => ?_) ?_
    · filter_upwards [(hs.info R cy).2, hs.position R ht ((Near.const t).prodMk cy)] with i hi p
      exact Prod.ext rfl (Prod.ext p.symm hi.2.1.symm)
    · filter_upwards [hs.local_y, (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
        (hs.position₀ ht)] with y hy p
      exact Prod.ext rfl (Prod.ext p.symm (rad_normed hy.finish.2).symm)
  refine TendsCAt.of_nearJet (n := 1) fun y cy => ?_
  obtain ⟨c, k⟩ := hs.info R cy
  have j := hf.nearJet (n := 1) c
  exact cancel j (echo_inj h.lives hl hs.unit (j.cd₀.differentiableAt (by decide)))
    (k.mono fun e => e.1) hs.cont (hz.nearJet cy)

lemma continue_pencil (hs : C.Slot y₀ s) (ht : C.Slot y₀ t)
    (k : TendsCAt 1 uf (fun _ => R.jump s) (C.jump₀ s) y₀) :
    C.Tracks (t, y₀) := by
  have f := ((tendsCAt_const tendsto_const_nhds).prodMk
    ((tendsCAt_snd.andThen (x := (t, y₀)) k).prodMk tendsCAt_fst)).andThen
      (R.interior.proj _ (hs.steps ht))
  have h : TendsCAt 1 uf (fun _ => C.B.pos) C.B₀.pos (t, y₀) :=
    f.fst.congr (ev_prod_iff.mpr fun _ => hs.position R ht) (hs.position₀ ht)
  exact fun q cq _ => h.nearJet cq

/-- Tracking for as long as the effective ray stays in the comparison zone. -/
theorem track [ChangeAPI] [CurvatureAPI] [SecondAPI] [Overlap.API] [LensAPI]
    (ht : 0 ≤ t) (hn : y₀ ≠ 0)
    (hp : Through C.B₀.g C.U 0 (C.B₀.seed y₀) t)
    (limits : C.RayLimits) :
    C.Tracks (t, y₀) := by
  have h := C.short limits.raw hn
  rcases ht.eq_or_lt with rfl | ht
  · exact h.self_of_nhds
  have cap : C.Slot y₀ t := ⟨hn, ht, hp⟩
  obtain ⟨U, sub, o, z⟩ := mem_nhds_iff.mp h
  have e : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo 0 t ∩ U :=
    inter_mem (Ioo_mem_nhdsGT ht) (mem_nhdsWithin_of_mem_nhds (o.mem_nhds z))
  have slot {s} (hs : s ∈ Ioo 0 t ∩ U) : C.Slot y₀ s :=
    ⟨hn, hs.1.1, hp.sub (Icc_subset_uIcc ⟨hs.1.1.le, hs.1.2.le⟩)⟩
  obtain ⟨s, hs⟩ := e.exists
  have lens := ((slot hs).steps cap).lives.start
  have ls := (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_id)).eventually
    lens.1.allLens_short
  have near := ((isOpen_Ioo.inter o).eventually_mem hs).and ls
  obtain ⟨u, ⟨hu, l⟩, n⟩ := ((near.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi s))).exists
  exact limits.continue_pencil (slot hs) cap (limits.launch (slot hs) (slot hu)
    (sub hs.2) (sub hu.2) ((l (ne_of_lt n)).lens lens.2))

end RayLimits
end Corner
end

/-!
# Continuing the gap across the cap

There is no C¹ convergence for the entire position map of the vacuum
optical solution, so we first arrange an **auxiliary** (fake) position
map agreeing on the horizon rays. We invert it to produce a gap.
At its zeros the true rays are non-focal, so we can also get the true
optical solution. We will patch it in without changing signs.
-/

section

open Ultra Bichar Eikonal _root_.Filter _root_.Set Metric Beam Function
open scoped Topology _root_.Matrix Matrix.Norms.Elementwise _root_.ContDiff
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-! ## One-sided stability of inversion

Convergence hypotheses at nonnegative times give full germ statements
through time zero. -/

namespace Local

def send (F : Label → V 3) (p : Label) := tx p.1 (F p)

def pull (b : V 4 → V 3) (x : V 4) : Label := (x 0, b x)

/-- Closest preimage. -/
def foot (F : Label → V 3) (b : V 4 → V 3) (x : V 4) : V 3 :=
  Classical.epsilon fun y =>
    send F (x 0, y) = x ∧
    ∀ z, send F (x 0, z) = x → dist y (b x) ≤ dist z (b x)

structure Pairing (F : Label → V 3) (b : V 4 → V 3) (p : Label) : Prop where
  left : ∀ᶠ q in 𝓝 p, pull b (send F q) = q
  right : ∀ᶠ x in 𝓝 (send F p), send F (pull b x) = x

@[simp] lemma send_time (F : Label → V 3) (p : Label) : send F p 0 = p.1 := tx_zero ..

lemma foot_pairing {F : Label → V 3} {b : V 4 → V 3} {p : Label}
    {y₀ : V 3} {r : ℝ} (d : ContDiffAt ℝ 1 (send F) p)
    (i : (fderiv ℝ (send F) p).IsInvertible)
    (c : ∀ z ∈ closedBall y₀ r, ContinuousAt F (p.1, z))
    (un : InjOn (fun z => F (p.1, z)) (closedBall y₀ r))
    (near : dist p.2 (b (send F p)) + dist (b (send F p)) y₀ < r)
    (cb : ContinuousAt b (send F p)) :
    Pairing F (foot F b) p := by
  obtain ⟨A, ha⟩ := i
  have h := d.hasStrictFDerivAt (by decide)
  rw [← ha] at h
  have hp : p.2 ∈ closedBall y₀ r := (dist_triangle ..).trans near.le
  have u : ∀ᶠ q in 𝓝 p, ∀ z ∈ closedBall y₀ r,
      send F (q.1, z) = send F q → z = q.2 := by
    apply (isCompact_closedBall ..).eventually_forall_of_forall_eventually
    intro z hz
    have pair : Tendsto (fun a : Label × V 3 => (a.1.1, a.2)) (𝓝 (p, z)) (𝓝 (p.1, z)) :=
      continuousAt_fst.fst.prodMk continuousAt_snd
    by_cases e : z = p.2
    · subst z
      have il := h.eventually_left_inverse
      filter_upwards [pair.eventually il, continuousAt_fst.eventually il] with a h₁ h₂ eq
      rw [eq, h₂] at h₁
      exact congrArg Prod.snd h₁.symm
    · have cs : ContinuousAt (send F) (p.1, z) :=
        (txCLE 3).continuous.continuousAt.comp (continuousAt_fst.prodMk (c _ hz))
      have ne : send F (p.1, z) ≠ send F p := by
        intro he
        apply e
        apply un hz hp
        simpa [send] using congrArg sp he
      have hnot := ((cs.tendsto.comp pair).sub
        (d.continuousAt.tendsto.comp (continuous_fst.tendsto (p, z)))).eventually_ne
          (sub_ne_zero.mpr ne)
      exact hnot.mono fun _ n e => ((sub_ne_zero.mp n) e).elim
  have vb := cb.comp d.continuousAt
  have near' := ((continuousAt_snd.dist vb).add (vb.dist continuousAt_const)).eventually
    (eventually_lt_nhds near)
  have l : ∀ᶠ q in 𝓝 p, pull (foot F b) (send F q) = q := by
    filter_upwards [u, near'] with q uq nq
    let x := send F q
    have alg (z) (e : send F (x 0, z) = x)
        (hz : dist z (b x) ≤ dist q.2 (b x)) : z = q.2 :=
      uq z ((dist_triangle _ (b x) _).trans ((add_le_add_left hz _).trans nq.le)) e
    have a : ∃ y, send F (x 0, y) = x ∧
        ∀ z, send F (x 0, z) = x → dist y (b x) ≤ dist z (b x) :=
      ⟨q.2, rfl, fun z e => le_of_not_gt fun lt => lt.ne (alg z e lt.le ▸ rfl)⟩
    obtain ⟨e, k⟩ := Classical.epsilon_spec a
    exact Prod.ext rfl (alg _ e (k q.2 rfl))
  refine ⟨l, ?_⟩
  rw [← h.map_nhds_eq_of_equiv]
  exact eventually_map.mpr (l.mono fun _ e => congrArg _ e)

def Nonfocal (F : Label → V 3) (p : Label) :=
  (fderiv ℝ (fun y => F (p.1, y)) p.2).IsInvertible

lemma Nonfocal.send_inv {F : Label → V 3} {p : Label}
    (h : Nonfocal F p) (hf : DifferentiableAt ℝ F p) :
    (fderiv ℝ (send F) p).IsInvertible := by
  have dz : HasFDerivAt (Prod.mk p.1) (ContinuousLinearMap.inr ℝ ℝ (V 3)) p.2 :=
    (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id _)
  change (fderiv ℝ (F ∘ Prod.mk p.1) p.2).IsInvertible at h
  rw [(hf.hasFDerivAt.comp p.2 dz).fderiv] at h
  have d := (txCLE 3).hasFDerivAt.comp p (hasFDerivAt_fst.prodMk hf.hasFDerivAt)
  change (fderiv ℝ (txCLE 3 ∘ fun z => (z.1, F z)) p).IsInvertible
  rw [d.fderiv]
  exact .comp ⟨_, rfl⟩ (invertible_triangular h)

theorem stable {F : Hy (Label → V 3)} {F₀ : Label → V 3} {b : V 4 → V 3}
    {x : Hy (V 4)} {p : Label} (cx : Near (𝓝 (send F₀ p)) x)
    (hF : ∀ y : Hy (V 3), Near (𝓝 p.2) y → NearJet 1 F F₀ (x 0, y) p)
    (i₀ : Nonfocal F₀ p)
    (l₀ : ∀ᶠ q in 𝓝 p, b (send F₀ q) = q.2)
    (cb : ContDiffAt ℝ 1 b (send F₀ p)) :
    NearJet 1 (foot F b) b x (send F₀ p) ∧
      Ev (Nonfocal F (pull (foot F b) x) ∧
        ∀ᶠ z in 𝓝 x, F (pull (foot F b) z) = sp z) := by
  have t : Near (𝓝 p.1) (x 0) := cx.apply 0
  have s : Near (𝓝 (F₀ p)) (sp x) := by simpa [send] using near_sp cx
  have w : TendsCAt 1 uf (fun _ y => F (x 0, y)) (fun y => F₀ (p.1, y)) p.2 :=
    TendsCAt.of_nearJet (n := 1) fun y cy =>
      ((NearJet.const t cy).prodMk (.id cy)).andThen (hF _ cy)
  obtain ⟨g, _, hg, -, l, r, -⟩ := w.exists_inverse le_rfl i₀
  let y : Hy (V 3) := g inferInstance (sp x)
  have cy : Near (𝓝 p.2) y := l.self_of_nhds ▸ s.index_pair.map hg.tendsto
  have e : Ev (send F (x 0, y) = x) := by
    filter_upwards [s.index_pair.ev r] with i h
    change F (_, y) = sp x at h
    rw [send, h, tx_sp]
  have i : Ev (Nonfocal F (x 0, y)) :=
    cy.index_pair.ev (w.eventually_invertible le_rfl i₀)
  have j := hF y cy
  have z : NearJet 1 (send F) (send F₀) (x 0, y) p :=
    (((NearJet.id j.point).fst.prodMk j).post (txCLE 3).contDiff.contDiffAt)
  have pair : Ev (Pairing F (foot F b) (x 0, y)) := by
    obtain ⟨s₁, h₁, u⟩ := w.eventually_injOn le_rfl i₀
    obtain ⟨s₂, h₂, c⟩ : ∃ s₂ ∈ 𝓝 p.2, Ev (∀ z ∈ s₂, ContinuousAt F (x 0, z)) := by
      have h := (eventually_prod_near (fun z : V 3 => ContinuousAt F (x 0, z))).mpr
        fun z cz => (hF z cz).cd.mono fun a => a.continuousAt
      obtain ⟨a, ha, b, hb, h⟩ := mem_prod_iff.mp h
      exact ⟨b, hb, mem_of_superset ha fun i hi z hz => h (a := (i, z)) ⟨hi, hz⟩⟩
    obtain ⟨δ, pos, sub⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem h₁ h₂)
    have vb : Near (𝓝 p.2) (b x) := l₀.self_of_nhds ▸ cx.map_nhds cb.continuousAt
    have n := ((cy.tendsto.dist vb.tendsto).add (vb.tendsto.dist tendsto_const_nhds)).eventually
      (eventually_lt_nhds (by simpa using pos : dist p.2 p.2 + dist p.2 p.2 < δ))
    filter_upwards [u, c, i, j.cd, z.cd, n, e, cx.ev (cb.eventually (by decide))]
      with k u c i d ds n e b
    exact foot_pairing ds (i.send_inv (d.differentiableAt (by decide)))
      (fun _ hz => c _ (sub hz).2) (u.mono (fun _ hz => (sub hz).1))
      (by rwa [e]) (by rw [e]; exact b.continuousAt)
  constructor
  · have inv := z.inverse (g := pull (foot F b)) (g₀ := pull b) le_rfl
      (i₀.send_inv (j.cd₀.differentiableAt (by decide))) (pair.mono fun p => p.left)
      (l₀.mono fun _ l => Prod.ext rfl l)
    exact (inv.congr_point e rfl).snd
  filter_upwards [pair, e, i] with k p e i
  have l := p.left.self_of_nhds
  have r := p.right
  rw [e] at l r
  refine ⟨by rwa [l], ?_⟩
  filter_upwards [r] with z hz
  simpa only [send, sp_tx] using congrArg sp hz

end Local

open Quiet Coord

lemma up_neg (g : Met) (u : V 4 → ℝ) (x : V 4) :
    gradUp g (-u) x = - gradUp g u x := by
  simp only [gradUp, pd_neg]
  exact Matrix.mulVec_neg ..

lemma optical_iff {c : Cartan.Cap} {u : V 4 → ℝ} {x : V 4} (hs : Sliced (c.g x)) :
    Optical c.g (-u) x ↔ Outflow c u x := by
  have e (f : V 4 → ℝ) :
      bil (c.g x) (gradUp c.g f x) (gradUp c.g f x) =
        bil (c.g x)⁻¹ (grad f x) (grad f x) :=
    bil_raise_left hs.isSymm hs.det_ne _ _
  rw [Optical, ← e]
  change (_ ∧ gradUp c.g (-u) x 0 < 0) ↔ _
  rw [up_neg, bil_neg_left, bil_neg_right, neg_neg, Pi.neg_apply, neg_lt_zero]
  exact and_comm

namespace Gap

/-- Positive multiples. -/
def Same (x y : ℝ) := ∃ c : ℝ, 0 < c ∧ y = c * x

def Cross (c : Cartan.Cap) (u : V 4 → ℝ) (x : V 4) : Prop :=
  c.Ω x = 0 →
    0 < x 0 ∧ bil (c.g x) (gradUp c.g c.Ω x) (gradUp c.g u x) < 0

/-- Can replace the gap near this zero by u. -/
structure Replace (c : Cartan.Cap) (k : ℕ) (f u : V 4 → ℝ) (x : V 4) : Prop where
  cd : ContDiffAt ℝ k u x
  opt : ∀ᶠ z in 𝓝 x, Outflow c u z
  sign : ∀ᶠ z in 𝓝 x, Same (f z) (u z)
  cross : Cross c u x

variable {c : Cartan.Cap} {k : ℕ} {x : V 4} {f u : V 4 → ℝ}

lemma replace (hk : 1 ≤ (k : ℕ∞ω))
    (cf : ContDiffAt ℝ 1 f x) (cu : ContDiffAt ℝ k u x)
    (hf : f x = 0) (pos : 0 < gradUp c.g f x 0) (tr : Cross c f x)
    (ho : ∀ᶠ z in 𝓝 x, Outflow c u z)
    (he : ∀ᶠ z in 𝓝 x, f z = 0 → u z = 0) :
    Replace c k f u x := by
  have hn : fderiv ℝ f x ≠ 0 := by
    intro e
    have h : gradUp c.g f x = 0 := by
      simp only [gradUp, pd, e, zero_apply]
      exact Matrix.mulVec_zero _
    rw [h] at pos
    exact (lt_irrefl _ pos)
  have d := Division.fderiv_eq_quot_smul cf hf hn
    ((cu.of_le hk).differentiableAt (by decide)) he
  have e : gradUp c.g u x = Division.quot f u x • gradUp c.g f x := by
    simp only [gradUp, pd, d, ← Matrix.mulVec_smul]
    rfl
  have p := ho.self_of_nhds.1
  rw [e, Pi.smul_apply, smul_eq_mul] at p
  have hp := pos_of_mul_pos_left p pos.le
  refine ⟨cu, ho, Division.eventually_pos_mul cf (cu.of_le hk) hn hf he hp d, fun h => ?_⟩
  rw [e, bil_smul_right]
  exact ⟨(tr h).1, mul_neg_of_pos_of_neg hp (tr h).2⟩

end Gap

namespace Beam

def phase (b : Beam) (y : V 3) : Phase := (y, grad b.A y)

def position (b : Beam) (p : Label) : V 3 :=
  Eikonal.position b.g 0 b.A p.1 p.2

/-- Auxiliary position map relative to an effective model. -/
def fake (b b₀ : Beam) (p : Label) : V 3 :=
  b₀.position p - b₀.position (p.1, b.π p.2) + b.pos p

variable {b : Beam} {y : V 3} {t : ℝ}

lemma cd_phase (h : b.Good) (hy : y ≠ 0) : ContDiffAt ℝ 1 b.phase y := by
  have cg : ContDiffAt ℝ 1 (grad b.A) y :=
    contDiffAt_pi.mpr fun i => (h.cd_A hy).pd i (by decide)
  exact contDiffAt_id.prodMk cg

lemma cd_position (h : b.Good) {p : Label} (hy : p.2 ≠ 0)
    (l : Lives b.g 0 (b.phase p.2) p.1) :
    ContDiffAt ℝ 1 b.position p := by
  have d : ContDiffAt ℝ 1 (fun q : Label => ((0 : ℝ), b.phase q.2, q.1)) p :=
    contDiffAt_const.prodMk (((cd_phase h hy).comp p contDiffAt_snd).prodMk contDiffAt_fst)
  exact (l.cd1.comp p d).fst

lemma seed_eq (h : b.Good) (hy : b.A y = 0) : b.seed y = b.phase y := by
  rw [seed, h.π_eq hy]
  rfl

lemma fake_true (h : b.Good) (b₀ : Beam) (hy : b.A y = 0) (t : ℝ) :
    b.fake b₀ (t, y) = b.position (t, y) := by
  simp only [fake, pos, h.π_eq hy, sub_self, zero_add, seed_eq h hy]
  rfl

lemma fake_base (b : Beam) : b.fake b = b.position :=
  funext fun _ => sub_add_cancel ..

lemma fake_bottom (b b₀ : Beam) (y : V 3) : b.fake b₀ (0, y) = y := by
  simp [fake, pos_zero, Beam.position, Eikonal.position]

lemma shot [Eikonal.API] {b₀ : Beam} {x : V 4}
    (h : b.Good) (hy : b.A y = 0) (l : Lives b.g 0 (b.seed y) (x 0))
    (d : DifferentiableAt ℝ (b.fake b₀) (x 0, y))
    (i : Local.Nonfocal (b.fake b₀) (x 0, y))
    (e : b.fake b₀ (x 0, y) = sp x) :
    Shot b.g 0 b.A y x := by
  rw [seed_eq h hy] at l
  have ha := h.cd_A (ne hy)
  refine API.shot_of_tangent ha l ((fake_true h b₀ hy _).symm.trans e) ?_
  have dz : DifferentiableAt ℝ (Prod.mk (x 0)) y :=
    (differentiableAt_const _).prodMk differentiableAt_id
  have ds := d.comp y dz
  have dt := ((cd_position h (p := (x 0, y)) (ne hy) l).differentiableAt (by decide)).comp y dz
  have an : fderiv ℝ b.A y ≠ 0 := by
    intro e
    exact h.grad_ne (ne hy) (funext fun j => by simp [grad, pd, e])
  intro v hv hz
  change fderiv ℝ (b.position ∘ Prod.mk (x 0)) y v = 0 at hz
  have add := Division.fderiv_eq_smul_quot (ha.of_le (by decide)) hy an (ds.sub dt)
    (.of_forall fun _ hz => sub_eq_zero.mpr (fake_true h b₀ hz _)) v
  rw [hv, zero_smul, fderiv_sub ds dt, sub_apply, hz, sub_zero] at add
  exact ContinuousLinearMap.IsInvertible.injective i (add.trans (map_zero _).symm)

/-- The true gap. -/
def solution (b : Beam) (g : V 4 → V 3) :=
  -(b.A ∘ foot b.g 0 b.A g)

/-- Auxiliary gap. -/
def gap (b : Beam) (g : V 4 → V 3) := -(b.A ∘ g)

lemma solution_eq {g : V 4 → V 3} {x : V 4}
    (e : b.position (x 0, g x) = sp x) : b.solution g x = b.gap g x := by
  suffices foot b.g 0 b.A g x = g x by simp [solution, gap, this]
  have a : ∃ z, Eikonal.position b.g 0 b.A (x 0) z = sp x ∧
      ∀ y, Eikonal.position b.g 0 b.A (x 0) y = sp x → dist z (g x) ≤ dist y (g x) :=
    ⟨g x, e, fun _ _ => by rw [dist_self]; exact dist_nonneg⟩
  exact dist_le_zero.mp ((Classical.epsilon_spec a).2 _ e |>.trans_eq (dist_self _))

lemma replace [Eikonal.API] {b₀ : Beam} {g : V 4 → V 3} {x : V 4} {c : Cartan.Cap} {k : ℕ}
    (hk : 1 ≤ (k : ℕ∞ω)) (h : b.Good) (reg : b.H.Reg (k + 1))
    (cap : c.g = b.g)
    (cg : ContDiffAt ℝ 1 g x)
    (hz : b.gap g x = 0)
    (d : DifferentiableAt ℝ (b.fake b₀) (Local.pull g x))
    (i : Local.Nonfocal (b.fake b₀) (Local.pull g x))
    (right : ∀ᶠ z in 𝓝 x, b.fake b₀ (Local.pull g z) = sp z)
    (path : Through b.g {z | ContDiffAt ℝ (k + 1) b.g z} 0 (b.seed (g x)) (x 0))
    (pos : 0 < gradUp c.g (b.gap g) x 0) (tr : Gap.Cross c (b.gap g) x) :
    Gap.Replace c k (b.gap g) (b.solution g) x := by
  have a : b.A (g x) = 0 := neg_eq_zero.mp hz
  have ca := h.cd_A_of_reg (by rw [← Nat.cast_add_one]; exact WithTop.coe_le_coe.mpr le_top)
    reg (ne a)
  have ca' := ca.of_le (show (k : ℕ∞ω) ≤ k + 1 from le_self_add)
  have cf : ContDiffAt ℝ 1 (b.gap g) x := ((ca'.of_le hk).comp x cg).neg
  have s := shot h a path.lives d i right.self_of_nhds
  rw [seed_eq h a] at path
  obtain ⟨e, cu, l⟩ := API.solve hk (WithTop.coe_le_coe.mpr le_top) s rfl cg.continuousAt ca
    path.mem
  rw [← e] at ca'
  refine Gap.replace hk cf ((ca'.comp x cu).neg) hz pos tr ?_ ?_
  · filter_upwards [l] with z l
    have r : Sliced (c.g z) := by
      have r : Sliced (b.g (tx (z 0) (Eikonal.position _ _ _ _ _))) := l.lives.finish.1.sliced
      rw [l.eq, tx_sp] at r
      exact cap ▸ r
    apply (optical_iff r).mp
    rw [cap, solution, neg_neg]
    exact l.optical
  · filter_upwards [right] with z rz hz
    have az : b.A (g z) = 0 := neg_eq_zero.mp hz
    exact (solution_eq ((fake_true h b₀ az (z 0)).symm.trans rz)).trans hz

lemma bottom {b₀ : Beam} {g : V 4 → V 3} (y : V 3)
    (r : b.fake b₀ (Local.pull g (tx 0 y)) = sp (tx 0 y)) :
    b.gap g (tx 0 y) = - b.A y ∧ b.solution g (tx 0 y) = - b.A y := by
  rw [Local.pull, tx_zero, fake_bottom, sp_tx] at r
  have a : b.gap g (tx 0 y) = - b.A y := congrArg (fun z => - b.A z) r
  refine ⟨a, (solution_eq ?_).trans a⟩
  rw [tx_zero, r, sp_tx]
  simp [Beam.position, Eikonal.position]

end Beam

/-! ## Reach in the effective cap -/

namespace Corner

open Attach.Door

variable (C : Corner)

abbrev K := C.P.K .future

structure Limit (h : V 4 → ℝ) : Prop where
  shape : FutureShape 2 C.cap₀ C.K h 0
  cont {x} : x ∈ C.K → ContinuousAt h x
  bottom (y) : h (tx 0 y) = -C.B₀.A y

lemma limit_exists : ∃ h, C.Limit h := by
  have q : C.B₀.P.Q = 1 := zero_add _
  obtain ⟨h, s, c, b⟩ := Pattern.future_round q (r := C.B₀.r) C.plate C.ready.radius.1
    C.ready.future (fun _ _ => C.P.continuous_h.continuousAt)
    (by simp [Plan.h])
  exact ⟨h, s, fun hx => c _ hx, by simp [b, A]⟩

def bck (h : V 4 → ℝ) := back C.B₀.g (-h) 0

/-- Zone in the effective cap where we can invert the fake position map. -/
structure Zone (h : V 4 → ℝ) (x : V 4) : Prop where
  foot : Foot C.B₀.g 0 C.B₀.A (C.bck h) x
  level : C.B₀.A ∘ C.bck h =ᶠ[𝓝 x] -h
  ne : C.bck h x ≠ 0
  path : Through C.B₀.g C.U 0 (C.B₀.seed (C.bck h x)) (x 0)

variable {C} {h : V 4 → ℝ}

lemma Limit.zone [FlowAPI] [Eikonal.API] (l : C.Limit h)
    {x : V 4} (hx : x ∈ C.K) (hz : h x = 0) :
    ∀ᶠ z in 𝓝 x, C.Zone h z := by
  have reg {z} (h : z ∈ C.K) := C.collar.regular (C.collar.sub h)
  obtain ⟨T, γ, a, -⟩ := FlowAPI.band le_rfl l.shape
    (fun _ h => ⟨(reg h).cd_g.of_le (by decide), (reg h).cd_Ω.of_le (by decide),
      (reg h).sliced.self_of_nhds⟩) hx hz.le
  have w : uIcc 0 (x 0) ⊆ Icc 0 T :=
    (uIcc_of_le a.span.1).symm ▸ Icc_subset_Icc_right a.span.2
  have reach : Reach C.B₀.g (-h) 0 x γ := by
    refine ⟨a.hit, fun t ht => ?_, fun t ht => a.time _ (w ht), fun t ht => ?_⟩
    · have mem := a.stays _ (w ht)
      have s := (reg mem).sliced
      have o := l.shape.optical mem ((a.level _ (w ht)).trans hz).le
      refine ⟨⟨(reg mem).cd_g.of_le (by decide), s⟩, o.self_of_nhds.1.neg, ?_⟩
      filter_upwards [o, s] with y o s using (optical_iff s).mpr o.2
    · let v := gradUp C.B₀.g (-h) (γ t)
      change HasDerivAt γ ((v 0)⁻¹ • v) t
      dsimp [v]
      rw [up_neg, Pi.neg_apply, inv_neg, neg_smul_neg]
      exact a.deriv _ (w ht)
  have bot : (-h) ∘ tx 0 = C.B₀.A := by ext; simp [l.bottom]
  obtain ⟨e, f, b, pos⟩ := API.back_info reach (Eventually.of_forall (congrFun bot))
  have hz : C.B₀.A (C.bck h x) = 0 :=
    b.eq_of_nhds.trans (neg_eq_zero.mpr hz)
  have n := Beam.ne hz
  have p : Through C.B₀.g C.U 0 (C.B₀.seed (C.bck h x)) (x 0) := by
    rw [seed_eq C.base hz]
    refine ⟨f.lives, fun t ht => ?_⟩
    change tx _ (Eikonal.position _ _ C.B₀.A t (back _ _ _ x)) ∈ C.U
    rw [e, pos _ ht]
    exact C.collar.sub (a.stays _ (w ht))
  have cp : ContinuousAt (fun z : V 4 => (z 0, C.bck h z)) x :=
    (continuous_apply _).continuousAt.prodMk f.cd.continuousAt
  have re := API.reach_eventually reach (fun _ _ => univ_mem) univ_mem
  filter_upwards [re, cp.snd.eventually (eventually_ne_nhds n),
    cp.eventually (C.base.through C.collar.op (p := (x 0, C.bck h x)) n p)]
    with z rz n p
  obtain ⟨_, reach, -⟩ := rz
  obtain ⟨-, f, b, -⟩ := API.back_info reach (Eventually.of_forall (congrFun bot))
  exact ⟨f, b, n, p⟩

variable (C)

def fake : Hy (Label → V 3) := C.B.fake C.B₀

def foot (h : V 4 → ℝ) : Hy (V 4 → V 3) :=
  Local.foot C.fake (C.bck h)

def gap (h : V 4 → ℝ) : Hy (V 4 → ℝ) :=
  C.B.gap (C.foot h)

def sol (h : V 4 → ℝ) : Hy (V 4 → ℝ) :=
  C.B.solution (C.foot h)

namespace Zone
open Ultra.NearJet.Extensions

variable {C} {x₀ : V 4} (z : C.Zone h x₀)
variable [ChangeAPI] [CurvatureAPI] [SecondAPI] [Overlap.API] [LensAPI] (R : C.RayLimits)
variable {x : Hy (V 4)} (cx : Near (𝓝 x₀) x) (xt : Ev (0 ≤ x 0))

include z R cx xt

lemma position {y : Hy (V 3)} (cy : Near (𝓝 (C.bck h x₀)) y) :
    NearJet 1 C.fake C.B₀.position (x 0, y) (Local.pull (C.bck h) x₀) := by
  have cp := (cx.apply 0).prodMk cy
  have nn : 0 ≤ x₀ 0 := ge_of_tendsto (cx.apply 0).tendsto xt
  have a := (cd_position C.base (p := Local.pull (C.bck h) x₀)
    z.ne z.foot.lives).nearJet (n := 1) cp
  have j := NearJet.id (n := 1) cp
  have b := (j.fst.prodMk (j.snd.andThen ((C.π z.ne).nearJet cy))).post
    (cd_position C.base (p := (x₀ 0, _)) (C.base.π_ne _) z.path.lives)
  have c := R.track nn z.ne z.path _ cp xt
  rw [← C.B₀.fake_base]
  exact (a.sub b).add c

lemma inverse :
    NearJet 1 (C.foot h) (C.bck h) x x₀ ∧
    Ev (Local.Nonfocal C.fake (Local.pull (C.foot h) x) ∧
      ∀ᶠ p in 𝓝 x, C.fake (Local.pull (C.foot h) p) = sp p) := by
  have e : Local.send C.B₀.position (Local.pull (C.bck h) x₀) = x₀ :=
    (congrArg (tx (x₀ 0)) z.foot.eq).trans (tx_sp _)
  have j := Local.stable (by rwa [e]) (fun _ cy => z.position R cx xt cy)
    z.foot.inv z.foot.left (by rw [e]; exact z.foot.cd)
  rwa [e] at j

lemma value : NearJet 1 (C.gap h) h x x₀ := by
  have j := (z.inverse R cx xt).1
  refine (j.andThen ((C.tendsA z.ne).nearJet j.near)).neg.congr
    (Eventually.of_forall fun _ => EventuallyEq.rfl) ?_
  filter_upwards [z.level] with x e using neg_eq_iff_eq_neg.mpr e

lemma bottom : Ev (x 0 = 0 →
    C.gap h ∘ tx 0 =ᶠ[𝓝 (sp x)] - C.B.A ∧
    C.sol h ∘ tx 0 =ᶠ[𝓝 (sp x)] - C.B.A) := by
  filter_upwards [(z.inverse R cx xt).2] with i d hx
  have t : Tendsto (tx 0) (𝓝 (sp x)) (𝓝 x) := by
    have c : ContinuousAt (tx (x 0)) (sp x) :=
      (txCLE 3).continuous.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
    unfold ContinuousAt at c
    rwa [tx_sp, hx] at c
  exact (t.eventually d.2).mono (fun _ r => Beam.bottom _ r) |> eventually_and.mp

end Zone

lemma low_order : 1 ≤ (C.k : ℕ∞ω) := by
  exact_mod_cast (show 1 ≤ C.k from le_trans (by decide) C.low)

lemma draw_more :
    Ev (C.d.Valid (C.k + 1) C.P C.U (Cyl.met C.g) C.M C.s) :=
  C.draw.mono fun d => d.of_le (le_max_left ..)

variable {C} {x₀ : V 4} {x : Hy (V 4)}

lemma up (R : C.RayLimits) (hx : x₀ ∈ C.U)
    (xt : Ev (0 ≤ x 0)) {f : Hy (V 4 → ℝ)} {f₀ : V 4 → ℝ}
    (j : NearJet 1 f f₀ x x₀) :
    Near (𝓝 (gradUp C.cap₀.g f₀ x₀)) (gradUp C.d.c.g f x) :=
  ((R.raw.metric hx j.point xt).2.tendsto.matrix_inv
    (R.raw.regular hx).sliced.det_ne).matrix_mulVec
      (tendsto_pi_nhds.mpr fun i => (j.pd (m := 0) i le_rfl).near.tendsto)

lemma cross (R : C.RayLimits) (hx : x₀ ∈ C.U)
    (xt : Ev (0 ≤ x 0)) {f : Hy (V 4 → ℝ)} {f₀ : V 4 → ℝ}
    (j : NearJet 1 f f₀ x x₀) (tr : Gap.Cross C.cap₀ f₀ x₀) :
    Ev (Gap.Cross C.d.c f x) := by
  have k := C.Ω hx j.point xt
  by_cases e : C.cap₀.Ω x₀ = 0
  · have b := (R.raw.metric hx j.point xt).2.tendsto.bil
      (up R hx xt k).tendsto (up R hx xt j).tendsto
    filter_upwards [b.eventually (eventually_lt_nhds (tr e).2),
      (j.point.apply 0).ev_pos (tr e).1] with i bn t _ using ⟨t, bn⟩
  · exact (k.near.ev_ne (.const 0) e).mono fun n eq => (n eq).elim

theorem Limit.replace [FlowAPI] [Eikonal.API] [ChangeAPI]
    [CurvatureAPI] [SecondAPI] [Overlap.API] [LensAPI]
    (l : C.Limit h) (R : C.RayLimits)
    (hx : x₀ ∈ C.K) (hz : h x₀ = 0)
    (cx : Near (𝓝 x₀) x) (xt : Ev (0 ≤ x 0)) :
    Ev (C.gap h x = 0 → Gap.Replace C.d.c C.k (C.gap h) (C.sol h) x) := by
  have z := (l.zone hx hz).self_of_nhds
  obtain ⟨j, inv⟩ := z.inverse R cx xt
  have g := z.value R cx xt
  have path : Ev (Through C.B.g {w | ContDiffAt ℝ (C.k + 1) C.B.g w}
      0 (C.B.seed (C.foot h x)) (x 0)) := by
    refine R.raw.through z.path (.const _) (C.seed z.ne j.near)
      (cx.apply 0) (ev_const.mpr le_rfl) xt ?_
    intro t ht w cw wt
    filter_upwards [cw.open C.collar.op (z.path.mem t ht), wt, C.draw_more] with i mem wt d
    simpa using! (d.future.vacuum ⟨mem, wt⟩).self_of_nhds.cd_g
  have u := C.collar.sub hx
  have p := (up R u xt g).apply 0
  filter_upwards [j.cd, inv, (z.position R cx xt j.near).cd, path, C.beams, C.reg,
    cross R u xt g (l.shape.transverse hx hz.le),
    p.ev_pos (l.shape.optical hx hz.le).self_of_nhds.2.1]
    with i cg inv d path b reg tr p e
  exact Beam.replace C.low_order b reg rfl cg e (d.differentiableAt (by decide))
    inv.1 inv.2 path p tr

end Corner

end

/-!
# Final corner stability

Last step of Rg3 on the future quiet cap. Splice a defining function from
the optical label germs, then carve out an actual compact cap using locality
of all the tests; scri nullity is automatic from vacuum. This gives the
width-zero certificate. Widening (Quiet) concludes.
-/

section
namespace Corner

open Ultra Bichar _root_.Filter _root_.Set Metric Function Quiet Coord
open Attach.Door
open scoped Topology _root_.Matrix Matrix.Norms.Elementwise _root_.ContDiff
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open Gap

open Classical in
def splice (D : Set (V 4)) (f u : V 4 → ℝ) (x : V 4) : ℝ :=
  if x ∈ D then if Same (f x) (u x) then u x else f x else 1

namespace splice

variable {D : Set (V 4)} {f u : V 4 → ℝ} {x : V 4}

lemma sign (hx : x ∈ D) : Same (f x) (splice D f u x) := by
  rw [splice, ite_eq_left hx]
  split
  · assumption
  · exact ⟨1, one_pos, (one_mul _).symm⟩

lemma pos (h : x ∈ D → 0 < f x) : 0 < splice D f u x := by
  by_cases hx : x ∈ D
  · obtain ⟨c, hc, e⟩ := sign (f := f) (u := u) hx
    exact e.symm ▸ mul_pos hc (h hx)
  · rw [splice, ite_eq_right hx]
    exact one_pos

lemma neg (hx : x ∈ D) (h : f x < 0) : splice D f u x < 0 := by
  obtain ⟨c, hc, e⟩ := sign (f := f) (u := u) hx
  rw [e]
  exact mul_neg_of_pos_of_neg hc h

end splice

structure Signed (c : Cartan.Cap) (k : ℕ) (g : V 4 → ℝ) (x : V 4) : Prop where
  pos : 0 < g x → ∀ᶠ y in 𝓝 x, 0 < g y
  neg : g x < 0 → ∀ᶠ y in 𝓝 x, g y < 0
  zero : g x = 0 → (∀ᶠ y in 𝓝 x, ContDiffAt ℝ k g y ∧ Outflow c g y) ∧ Cross c g x

namespace Signed

variable {c : Cartan.Cap} {k : ℕ} {g f u : V 4 → ℝ} {x : V 4}

lemma of_pos (h : ∀ᶠ y in 𝓝 x, 0 < g y) : Signed c k g x :=
  ⟨fun _ => h, fun l => (l.asymm h.self_of_nhds).elim,
    fun e => (h.self_of_nhds.ne' e).elim⟩

lemma of_splice {D : Set (V 4)}
    (hx : ∀ᶠ y in 𝓝 x, y ∈ D) (cf : ContinuousAt f x)
    (r : f x = 0 → Replace c k f u x) :
    Signed c k (splice D f u) x := by
  obtain ⟨w, p, e⟩ := splice.sign (f := f) (u := u) hx.self_of_nhds
  constructor
  · rw [e, mul_pos_iff_of_pos_left p]
    exact fun h => (cf.eventually (eventually_gt_nhds h)).mono fun _ h =>
      splice.pos fun _ => h
  · have m : w * f x < 0 ↔ f x < 0 := by
      simpa using (mul_lt_mul_iff_right₀ p (b := f x) (c := 0))
    rw [e, m]
    exact fun h => (hx.and (cf.eventually (eventually_lt_nhds h))).mono fun _ h =>
      splice.neg h.1 h.2
  rw [e, mul_eq_zero_iff_left p.ne']
  intro h
  have r := r h
  have eq : splice D f u =ᶠ[𝓝 x] u := by
    filter_upwards [hx, r.sign] with y m s
    rw [splice, ite_eq_left m, ite_eq_left s]
  have a : ∀ᶠ y in 𝓝 x, gradUp c.g (splice D f u) y = gradUp c.g u y := by
    filter_upwards [eq.fderiv (𝕜 := ℝ)] with y e
    simp [gradUp, pd, e]
  refine ⟨?_, ?_⟩
  · filter_upwards [(r.cd.congr_of_eventuallyEq eq).eventually (by simp), r.opt, a]
      with y cd op e
    exact ⟨cd, by rw [Outflow, e]; exact op⟩
  · rw [Cross, a.self_of_nhds]
    exact r.cross

end Signed

structure Patch (C : Corner) where
  h : V 4 → ℝ
  limit : C.Limit h
  D : Set (V 4)
  op : IsOpen D
  cover {x} : x ∈ C.K → h x = 0 → x ∈ D
  zone {x} : x ∈ closure D → C.Zone h x

lemma patch [FlowAPI] [Eikonal.API] (C : Corner) : Nonempty (Patch C) := by
  obtain ⟨h, l⟩ := C.limit_exists
  have hc : ContinuousOn h C.K := fun _ hx => (l.cont hx).continuousWithinAt
  obtain ⟨D, op, mem, sub⟩ := normal_exists_closure_subset
    (hc.preimage_isClosed_of_isClosed l.shape.compact.isClosed isClosed_singleton)
    (isOpen_interior (s := {x | C.Zone h x}))
    (fun _ hx => mem_interior_iff_mem_nhds.mpr (l.zone hx.1 hx.2))
  exact ⟨h, l, D, op, fun hx e => mem ⟨hx, e⟩, fun hx => interior_subset (sub hx)⟩

namespace Patch

variable {C : Corner} (P : Patch C)

def gap : Hy (V 4 → ℝ) := splice P.D (C.gap P.h) (C.sol P.h)

def test : Hy (V 4 → Prop) := fun x => 0 ≤ x 0 ∧ 0 ≤ C.d.c.Ω x ∧ 0 ≤ P.gap x

variable {x₀ : V 4} {x : Hy (V 4)}

lemma nn (hx : x₀ ∈ C.K) : 0 ≤ P.h x₀ :=
  ((P.limit.shape.local_iff hx).self_of_nhds.mp hx).2.2

variable [ChangeAPI] [CurvatureAPI] [SecondAPI] [Overlap.API] [LensAPI]
    (R : C.RayLimits)
include R

lemma pos (h : 0 < P.h x₀)
    (cx : Near (𝓝 x₀) x) (xt : Ev (0 ≤ x 0)) :
    Ev (∀ᶠ y in 𝓝 x, 0 < P.gap y) := by
  by_cases m : x₀ ∈ closure P.D
  · have j := (P.zone m).value R cx xt
    filter_upwards [j.cd, j.near.ev_pos h] with i d p
    exact (d.continuousAt.eventually (eventually_gt_nhds p)).mono fun _ p =>
      splice.pos fun _ => p
  · filter_upwards [cx.open isClosed_closure.isOpen_compl m] with i e
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds e] with y hy
    exact splice.pos fun m => (hy (subset_closure m)).elim

lemma upper (hx : x₀ ∈ C.K) :
    ∀ᶠ y in 𝓝 x₀, ∀ z : Hy (V 4), Near (𝓝 y) z → Ev (P.test z) → y ∈ C.K := by
  have a : ∀ᶠ y in 𝓝 x₀, y ∈ P.D ∨ 0 < P.h y := by
    rcases (P.nn hx).eq_or_lt with e | p
    · filter_upwards [P.op.mem_nhds (P.cover hx e.symm)] with y hy using Or.inl hy
    · exact (P.limit.shape.outside hx p).mono fun _ => Or.inr
  filter_upwards [a, P.limit.shape.local_iff hx, C.collar.op.mem_nhds (C.collar.sub hx)]
    with y a iff u z cz hz
  have t := hz.mono fun h => h.1
  refine iff.mpr ⟨ge_of_tendsto (cz.apply 0).tendsto t,
    ge_of_tendsto (C.Ω u cz t).near.tendsto (hz.mono fun h => h.2.1), ?_⟩
  rcases a with m | p
  · refine ge_of_tendsto ((P.zone (subset_closure m)).value R cz t).near.tendsto ?_
    filter_upwards [cz.open P.op m, hz] with i d h
    exact le_of_not_gt fun neg => h.2.2.not_gt (splice.neg d neg)
  · exact p.le

variable [FlowAPI] [Eikonal.API]

lemma signed (hx : x₀ ∈ C.K) (cx : Near (𝓝 x₀) x) (xt : Ev (0 ≤ x 0)) :
    Ev (Signed C.d.c C.k P.gap x) := by
  rcases (P.nn hx).eq_or_lt with e | p
  · have m := P.cover hx e.symm
    filter_upwards [cx.open P.op m, ((P.zone (subset_closure m)).value R cx xt).cd,
      P.limit.replace R hx e.symm cx xt] with i m d r
    exact Signed.of_splice (P.op.mem_nhds m) d.continuousAt r
  · exact (P.pos R p cx xt).mono fun a => Signed.of_pos a

lemma closed (hx : x₀ ∈ C.K) (cx : Near (𝓝 x₀) x) :
    Ev (¬ P.test x → ∀ᶠ y in 𝓝 x, ¬ P.test y) := by
  by_cases t : Ev (0 ≤ x 0)
  · filter_upwards [t, P.signed R hx cx t, (C.Ω (C.collar.sub hx) cx t).cd]
      with i t s d n
    by_cases h : 0 ≤ C.d.c.Ω x
    · exact (s.neg (lt_of_not_ge fun p => n ⟨t, h, p⟩)).mono fun _ a b => a.not_ge b.2.2
    · filter_upwards [d.continuousAt.eventually (eventually_lt_nhds (lt_of_not_ge h))]
        with y a b using a.not_ge b.2.1
  filter_upwards [ev_not.mpr t] with i t _
  filter_upwards [((continuous_apply (0 : Fin 4)).tendsto x).eventually
    (eventually_lt_nhds (lt_of_not_ge t))] with y a b using a.not_ge b.1

abbrev Carve (S : Hy (Set (V 4))) := Carved uf C.K (@P.test) (@S)

lemma carve_exists : ∃ S : Hy (Set (V 4)), P.Carve S := by
  apply carve P.limit.shape.compact
  · intro x hx
    filter_upwards [P.upper R hx] with y a n
    exact (eventually_prod_near (fun z => ¬ P.test z)).mpr fun z cz =>
      ev_not.mpr fun h => n (a z cz h)
  · intro x hx
    exact (eventually_prod_near (fun z => ¬ P.test z → ∀ᶠ y in 𝓝 z, ¬ P.test y)).mpr
      fun _ cz => P.closed R hx cz

end Patch

/-! ## Nullity of Scri -/

lemma slot [CurvatureAPI] {c : Cartan.Cap} {x : V 4} (v : c.Vacuum 2 x) (n : c.Ω x ≠ 0) :
    bil (c.g x) (gradUp c.g c.Ω x) (gradUp c.g c.Ω x) • c.g x =
      (2 * c.Ω x) • (hessian c.g c.Ω x + c.Ω x • schouten c.g x) := by
  have g := v.isMetricAt
  have p := v.physical_isMetricAt n
  have e : ∀ᶠ y in 𝓝 x, c.g y = c.Ω y ^ 2 • c.physical y := by
    filter_upwards [v.cd_Ω.continuousAt.eventually_ne n] with y hy
    simp [Cartan.Cap.physical, smul_smul, hy]
  have h := (g.conformal_ricci_iff p v.cd_Ω n e 0).mp (by rw [v.ricci.self_of_nhds n, zero_smul])
  rw [h, sub_add_cancel, smul_smul, scaleSlot_eq c.g n, zero_div, zero_add]
  congr 1
  exact bil_raise_left g.isSymm g.det_ne _ _

lemma null [CurvatureAPI] {c : Cartan.Cap} {x : V 4}
    (v : c.Vacuum 2 x) (e : c.Ω x = 0) :
    bil (c.g x) (gradUp c.g c.Ω x) (gradUp c.g c.Ω x) = 0 := by
  have g := v.isMetricAt
  have g1 : IsMetricAt 1 c.g x := g.of_le (by decide)
  have w := v.cd_Ω.continuousAt
  have m := v.cd_g.continuousAt
  have u := (g1.gradUp_contDiffAt v.cd_Ω).continuousAt
  have l := (m.bil u u).smul m
  have d := (IsMetricAt.hessian_contDiffAt (r := 0) g1 v.cd_Ω).continuousAt
  have k := (g.schouten_contDiffAt (s := 0) (by decide)).continuousAt
  have a : ContinuousAt (fun y => 2 * c.Ω y) x := continuousAt_const.mul w
  have b := a.smul (d.add (w.smul k))
  have f := mem_closure_iff_frequently.mp v.dense.self_of_nhds
  have h := tendsto_nhds_unique_of_frequently_eq l.tendsto b.tendsto
    ((f.and_eventually (v.eventually (by decide))).mono fun _ p => slot p.2 p.1)
  change _ = (2 * c.Ω x) • (_ : Mat 4 4) at h
  rw [e, mul_zero, zero_smul] at h
  exact (smul_eq_zero.mp h).resolve_right fun n => g.det_ne (by rw [n]; simp)

lemma draw_low (C : Corner) :
    Ev (C.d.Valid C.k C.P C.U (Cyl.met C.g) C.M C.s) :=
  C.draw_more.mono fun d => d.of_le (Nat.le_succ _)

namespace Patch

variable {C : Corner} (P : Patch C)

include P in
lemma scri [CurvatureAPI] (R : C.RayLimits)
    {x₀ : V 4} {x : Hy (V 4)}
    (hx : x₀ ∈ C.K) (cx : Near (𝓝 x₀) x) (xt : Ev (0 ≤ x 0)) :
    Ev (C.d.c.Ω x = 0 → Outflow C.d.c C.d.c.Ω x) := by
  have m := C.collar.sub hx
  have j := C.Ω m cx xt
  by_cases e : C.cap₀.Ω x₀ = 0
  · have k : 2 ≤ (C.k : ℕ∞ω) := by exact_mod_cast (le_trans (by decide : 2 ≤ 3) C.low)
    filter_upwards [C.draw_low, cx.open C.collar.op m, xt,
      ((up R m xt j).apply 0).ev_pos (P.limit.shape.scri hx e).1]
      with i d m t p z
    exact ⟨p, null ((d.future.vacuum ⟨m, t⟩).self_of_nhds.of_le k) z⟩
  · exact (j.near.ev_ne (.const 0) e).mono fun n z => (n z).elim

variable {P} {S : Hy (Set (V 4))}

lemma Carve.iff_ {x₀ : V 4} (W : P.Carve S)
    (hx : x₀ ∈ C.K) {x : Hy (V 4)} (cx : Near (𝓝 x₀) x) :
    Ev (x ∈ S ↔ P.test x) :=
  cx.index_pair.ev (W.iff hx)

lemma Carve.tight_ (W : P.Carve S) (q : Hy (V 4 → Prop))
    (h : ∀ x₀ ∈ C.K, ∀ x : Hy (V 4), Near (𝓝 x₀) x → Ev (P.test x) → Ev (q x)) :
    Ev (∀ x ∈ S, q x) := by
  have e : Ev (∀ x ∈ S, P.test x → q x) :=
    W.tight (q := fun _ x => P.test x → q x) fun _ hx =>
      (eventually_prod_near (fun x => P.test x → q x)).mpr fun _ cx =>
        ev_imp.mpr (h _ hx _ cx)
  filter_upwards [e, W.local_iff] with i e l x m
  exact e x m ((l x m).self_of_nhds.mp m)

lemma Carve.leg (W : P.Carve S) :
    Ev (Leg C.k C.P.m C.P.R C.d.legs.plus C.d.c S) := by
  have b := W.tight_ (fun x => x ∈ above C.U) fun _ hx _ cx t =>
    ev_and.mpr ⟨cx.open C.collar.op (C.collar.sub hx), t.mono fun h => h.1⟩
  filter_upwards [b, C.draw_low] with i b d using d.future.restrict b

lemma Carve.shape [FlowAPI] [Eikonal.API] [ChangeAPI] [CurvatureAPI]
    [SecondAPI] [Overlap.API] [LensAPI]
    (W : P.Carve S) (R : C.RayLimits) :
    Ev (FutureShape C.k C.d.c S P.gap 0) := by
  have s := W.tight_ (fun x => 0 ≤ P.gap x ∧ Signed C.d.c C.k P.gap x)
    fun _ hx _ cx t => ev_and.mpr
      ⟨t.mono (fun h => h.2.2), P.signed R hx cx (t.mono fun h => h.1)⟩
  have c := W.tight_ (fun x => C.d.c.Ω x = 0 → Outflow C.d.c C.d.c.Ω x)
    fun _ hx _ cx t => P.scri R hx cx (t.mono fun h => h.1)
  filter_upwards [s, c, W.compact, W.local_iff] with i s c k l
  exact {
    compact := k
    local_iff := l _
    scri := c _
    nonneg := le_rfl
    outside := fun hx => (s _ hx).2.pos
    optical := fun hx le => ((s _ hx).2.zero (le.antisymm (s _ hx).1)).1
    transverse := fun hx le => ((s _ hx).2.zero (le.antisymm (s _ hx).1)).2
  }

end Patch

/-! ## Bottom edge -/

def marker (C : Corner) : Hy (V 3 → ℝ) := C.B.P.marker C.B.r

def Disk (C : Corner) : Hy (V 3 → Prop) :=
  fun y => rad y ≤ 10 * C.P.R ∧ 0 ≤ C.marker y

section
open Ultra.Extensions

variable (C : Corner) {y₀ : V 3} {y : Hy (V 3)}

lemma marker_near (n : y₀ ≠ 0) (cy : Near (𝓝 y₀) y) :
    Near (𝓝 (C.B₀.P.marker C.B₀.r y₀)) (C.marker y) := by
  simpa [marker, Beam.A] using ((C.tendsA n).nearJet cy).near.neg

lemma disk_near (h : Ev (C.Disk y)) :
    ∃ y₀, tx 0 y₀ ∈ C.K ∧ Near (𝓝 y₀) y := by
  obtain ⟨z, r, cz⟩ := (isCompact_rad_le _).exists_near (h.mono fun h => h.1)
  have n : z ≠ 0 := by
    rintro rfl
    have hy : Near (𝓝 0) (C.B₀.P.Q • C.B.P.Q⁻¹ • y) := by
      simpa using! (Near.const C.B₀.P.Q).tendsto.smul
        ((C.Q.tendsto.inv₀ C.base.pat.Q_pos.ne').smul cz.tendsto)
    obtain ⟨i, h, b, s⟩ := (h.and (C.beams.and (hy.ev C.base.pat.marker_small))).exists
    exact (show ¬ (0 : ℝ) ≤ -1 by norm_num)
      (h.2.trans ((b.pat.marker_rescale C.base.pat _ _).le.trans (s _ b.band)))
  refine ⟨z, Plan.tx_mem_K.mpr ⟨r, fun _ => ?_⟩, cz⟩
  have q : C.B₀.P.Q = 1 := zero_add _
  apply (Pattern.marker_nonneg q (r := C.B₀.r) C.plate C.ready.radius.1 z).mp
  exact ge_of_tendsto (C.marker_near n cz).tendsto (h.mono fun h => h.2)

lemma marker_outer : Ev (∀ z, C.P.R ≤ rad z → 0 < C.marker z) := by
  have br : C.P.B ≤ C.P.R := by
    have a := C.ready.D_lt
    unfold Plan.D at a
    linarith only [a, C.ready.B_pos]
  exact C.beams.mono fun b _ hz =>
    (by norm_num : (0 : ℝ) < 0.001).trans (b.pat.marker_outer b.band (br.trans hz))

lemma disk_Ω (hy : tx 0 y₀ ∈ C.K) (cy : Near (𝓝 y₀) y) :
    Ev (0 ≤ C.d.c.Ω (tx 0 y) ↔ rad y ≤ 10 * C.P.R) := by
  have sg (t : ℝ) : 0 ≤ t ↔ 0 ≤ Real.sign t := by
    rcases lt_trichotomy t 0 with n | e | p
    · rw [Real.sign_of_neg n]; exact iff_of_false n.not_ge (by norm_num)
    · simp [e]
    · rw [Real.sign_of_pos p]; exact iff_of_true p.le zero_le_one
  have cx := near_tx (.const 0) cy
  filter_upwards [cx.ev ((C.ready.works .future).sign hy), cx.open C.collar.op (C.collar.sub hy),
    C.draw_low] with i s m d
  rw [d.bottom m, sg, s ⟨le_rfl, (C.ready.finish_pos _).le⟩, ← sg,
    sp_tx, tx_zero, sub_zero, sub_nonneg]

end

namespace Patch

variable {C : Corner} {P : Patch C} {S : Hy (Set (V 4))} {y : Hy (V 3)}

lemma Carve.bottom_near (W : P.Carve S) (h : Ev (tx 0 y ∈ S)) :
    ∃ y₀, tx 0 y₀ ∈ C.K ∧ Near (𝓝 y₀) y := by
  have m : ∃ x₀ ∈ C.K, Near (𝓝 x₀) (tx 0 y) := by
    by_contra n
    have a := W.tight_ (fun x => x ≠ tx 0 y) fun x₀ hx _ cx _ =>
      ev_not.mpr fun e => n ⟨x₀, hx, cx.congr e⟩
    obtain ⟨i, a, h⟩ := (a.and h).exists
    exact a _ h rfl
  obtain ⟨x, hx, cx⟩ := m
  have t : x 0 = 0 := tendsto_nhds_unique (cx.apply 0).tendsto tendsto_const_nhds
  exact ⟨sp x, by rwa [← t, tx_sp], by simpa using near_sp cx⟩

variable [ChangeAPI] [CurvatureAPI] [SecondAPI] [Overlap.API] [LensAPI]

def Match (P : Patch C) : Hy (V 3 → Prop) := fun y =>
  P.gap ∘ tx 0 =ᶠ[𝓝 y] C.marker ∨
    0 < P.gap (tx 0 y) ∧ 0 < C.marker y

lemma matches_ (P : Patch C) (R : C.RayLimits) {y₀ : V 3}
    (hy : tx 0 y₀ ∈ C.K) (cy : Near (𝓝 y₀) y) :
    Ev (P.Match y) := by
  have cx := near_tx (.const 0) cy
  have xt : Ev (0 ≤ tx 0 y 0) := ev_const.mpr le_rfl
  rcases (P.nn hy).eq_or_lt with e | p
  · have m := P.cover hy e.symm
    filter_upwards [cx.open P.op m, (P.zone (subset_closure m)).bottom R cx xt]
      with i m a
    left
    obtain ⟨g, s⟩ := a rfl
    rw [sp_tx, Beam.A, neg_neg] at g s
    have ct : ContinuousAt (tx 0) y :=
      (txCLE 3).continuous.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
    filter_upwards [g, s, ct.eventually (P.op.mem_nhds m)] with z g s mz
    change tx 0 z ∈ P.D at mz
    rw [comp_apply, gap, splice, ite_eq_left mz]
    split
    · exact s
    · exact g
  · have b : 0 < C.B₀.P.marker C.B₀.r y₀ := by simpa [P.limit.bottom, Beam.A] using p
    have n := Pattern.ne_of_nonneg b.le
    filter_upwards [P.pos R p cx xt, (C.marker_near n cy).ev_pos b]
      with i p b using Or.inr ⟨p.self_of_nhds, b⟩

lemma Carve.bottom (W : P.Carve S) (R : C.RayLimits) :
    Ev (∀ z, (tx 0 z ∈ S ↔ C.Disk z) ∧ (tx 0 z ∈ S → P.Match z)) := by
  apply ev_forall.mpr
  intro y
  by_cases h : ∃ y₀, tx 0 y₀ ∈ C.K ∧ Near (𝓝 y₀) y
  · obtain ⟨_, hy, cy⟩ := h
    filter_upwards [W.iff_ hy (near_tx (.const 0) cy), C.disk_Ω hy cy,
      P.matches_ R hy cy] with i a b m
    refine ⟨?_, fun _ => m⟩
    have e : 0 ≤ P.gap (tx 0 y) ↔ 0 ≤ C.marker y :=
      m.elim (fun h => by rw [← h.eq_of_nhds]; rfl)
        (fun p => iff_of_true p.1.le p.2.le)
    rw [a, test, b, e]
    exact and_iff_right le_rfl
  filter_upwards [ev_not.mpr (mt W.bottom_near h), ev_not.mpr (mt C.disk_near h)]
    with i n m using ⟨iff_of_false n m, fun e => (n e).elim⟩

lemma future [FlowAPI] [Eikonal.API] (C : Corner) (R : C.RayLimits) :
    Ev (∃ S g, Future C.k C.P.m C.P.R C.d.legs.plus C.marker 0 C.d.c S g) := by
  obtain ⟨P⟩ := C.patch
  obtain ⟨S, W⟩ := P.carve_exists R
  filter_upwards [W.shape R, W.leg, W.bottom R, C.marker_outer]
    with i s l b o
  refine ⟨S, P.gap, l, s, (b _).1, ?_, ?_, o _⟩
  · intro x nn le
    have r : rad x < C.P.R := lt_of_not_ge fun ge => (o x ge).not_ge le
    have m := (b x).1.mpr ⟨by linarith only [r, C.ready.R_pos], nn⟩
    exact ((b x).2 m).elim id fun p => (p.2.not_ge le).elim
  · intro x m p
    exact ((b x).2 m).elim (fun e => p.trans_eq e.eq_of_nhds.symm) And.left

end Patch

/-! ## The front -/

open Attach Cyl Geometry.Kernel

public theorem provide
    [ChangeAPI] [CurvatureAPI] [SecondAPI] [Overlap.API] [LensAPI]
    [FlowAPI] [Eikonal.API] [Widen] [Geometry.Kernel.API] [PointAPI] :
    CornerAPI := by
  refine ⟨max (max Geometry.Kernel.order pointOrder) 2, fun C hs => ?_⟩
  obtain ⟨raw, q, interior⟩ := draw_ray C.collar (le_max_right ..) C.bigM C.bigK hs C.draw
  filter_upwards [Patch.future C ⟨raw, q, interior⟩, C.draw_low, C.beams, C.upright, C.reg]
    with i future d b u reg
  have w : Door.Weak C.k (met C.g) C.B.P C.d.legs C.B.r 0 (2 * C.B.P.D) := {
    toCommon := d.common
    past := by rw [d.mass, d.radius]; exact d.past
    future := by
      rw [d.mass, d.radius, Pattern.alpha_zero]
      exact ⟨_, future⟩
    minus := fun _ h => d.seam .past h
    plus := fun _ h _ => d.seam .future h
  }
  have cd : ∀ y, y ≠ 0 → ContDiffAt ℝ C.k (C.B.r ∘ angle) y :=
    fun _ n => (Beam.cd_r (b := C.B) reg n).of_le (by simp)
  have l : 3 ≤ (C.k : ℕ∞ω) := by exact_mod_cast C.low
  obtain ⟨a, ma, wa⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT (show (0 : ℝ) < 0.0001 by norm_num))
    (w.widen l b.pat b.band (fun y n => (cd y n).continuousAt))).exists
  let f : Front := ⟨C.B.P, C.B.r, a⟩
  exact ⟨f, ⟨⟨b.pat, u, ma, _, wa⟩, b.band, cd⟩, rfl⟩

end Corner
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.DeckStat.Corner.provide

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat
