module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CoreModel.SecondEPrimitive
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Background.SecondERaw
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEMove
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
-- begin internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondELinear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEOpticAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Phone.SecondECalibration
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.LinearBlock.CylValid.FIRPeriod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRSliceEst
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRCylinderExtension
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthGauge
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthVariationAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthPersist
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEMargin
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondESmooth
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SecondERegBase
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPullEq
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPullOp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSymbolAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinFieldAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Settings.SecondETailCap
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcJEqOn
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EO

-- end internal

/-!
# Planting a background (V E4 and Stock.1)

Two results:

* `Good.smoothMove`: smooth a background's reduction settings,
  respecting overlap and support conditions.
* `Primitive.reduce` (main): starting with the primitive metric,
  build a background with all the decay properties and deduce
  low-order *reduced* surjectivity, via a gauge/constraint splitting.

For the latter:

1. Construct seed settings (`Plant.plant`) solving gauge, calibrated
   to the given metric, with damping. Uses smooth patching again.
2. Apply FIR stabilization (`Seed.install`). Now the two auxiliary
   equations (on gauge and constraint) are both stable.
3. Prove `Transverse`:
   - solve the constraint equation to decompose any required forcing
     into divergence-free stress plus constraint correction (`solve_c`);
   - use the input hypothesis to solve linearized Einstein for the
     former, simultaneously prescribing the four rate outputs;
   - correct by a diffeomorphism (`solve_x`, `correct`) to realize
     the desired constraint, hence the entire forcing.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open scoped Accelerate FastAdditive

open Set Filter Topology Cyl ER

namespace Background
open StableAttractors.Extensions
open scoped EO

variable {c : Source.Config} {b : Background}

-- begin internal

/-- Unstabilized settings for the primitive model. -/
structure Seed (c : Source.Config) (b : Background) : Prop where
  primitive : b.Primitive c
  setup : Setup b.L b.H b.par
  base : ∀ s, b.frozen s = (b.par s).base
  reg : b.RegPar ↑(74*c.r/100 : ℕ)
  solved : b.Solved
  gauge : ∀ s, (b.par s).base.C (b.g s) = 0
  time : ∀ s, ∀ x ∈ tube 1, Timelike (b.G s x) dtCov ((b.par s).T x)
  damp : ∀ s, ∃ n, COn ⊤ n (tube 1) ∧ Periodic n b.L ∧
    ∀ x ∈ tube 1, (b.frozen s).Damped (b.g s) n x

/-! ## Smooth coherent patching on the overlap

`blend`: given a field in each chart, replace it there by a convex
combination with the pullback from the opposite chart, preserving
already-coherent fields.

Used to build:

* a smooth global approximation to a covector pair (the gauge source),
  by independently smoothing and then blending;
* a smooth timelike vector, blending smooth approximations to the two
  future normals (no assumption the normals themselves agree).
-/

variable {s : Side} {L : ℝ}

namespace Patch

inductive Kind
  | vec | cov

def pull : Kind → Side → VecF → VecF
  | .vec, s => pullVec (cross s)
  | .cov, s => pullCov (cross s)

def χ (x : X 4) : ℝ :=
  Real.smoothTransition (4 * rad x - 2.5)

def blend (k : Kind) (f : Side → VecF) (s : Side) (x : X 4) : X 4 :=
  (1 - χ x) • f s x + χ x • pull k s (f s.other) x

variable {x : X 4} {n : ℕ∞}

lemma bounds (x : X 4) : χ x ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma flip (hx : x ∈ over) :
    χ (cross s x) = 1 - χ x := by
  have sym (t : ℝ) : Real.smoothTransition (1 - t) = 1 - Real.smoothTransition t := by
    rw [eq_sub_iff_add_eq', Real.smoothTransition, Real.smoothTransition,
      sub_sub_cancel, add_comm (expNegInvGlue (1 - t)), ← add_div]
    exact div_self (Real.smoothTransition.pos_denom t).ne'
  unfold χ
  rw [rad_cross (over_rad hx), show 4 * (1.5 - rad x) - 2.5 = 1 - (4*rad x - 2.5) by ring, sym]

lemma χ_reg (hx : x ∈ over) : CAt n χ x :=
  Real.smoothTransition.contDiffAt.comp x
    ((contDiffAt_const.mul (rad_cAt (over_rad hx).1)).sub contDiffAt_const)

lemma cover (x : X 4) : rad x < 0.6 ∨ 0.5 < rad x :=
  (lt_or_ge _ _).imp_right (lt_of_lt_of_le (by norm_num))

variable (k : Kind)

lemma pull_flip (hx : x ∈ over) (u : VecF) :
    pull k s (pull k s.other u) x = u x := by
  cases k
  · exact pullVec_cross hx u
  · exact pullCov_cross hx u

lemma pull_per {u : VecF} (hp : Periodic u L) :
    Periodic (pull k s u) L := by
  have e : shift (-L) u = u := funext hp.neg
  cases k
  · exact congrFun ((shift_pullVec (cross_tick s L) u).trans (by rw [e]; rfl))
  · exact congrFun ((shift_pullCov (cross_tick s L) u).trans (by rw [e]; rfl))

lemma pull_pull_sum {u v w : VecF} {a b : ℝ}
    (h : u (cross s x) = a • v (cross s x) + b • w (cross s x)) :
    pull k s u x = a • pull k s v x + b • pull k s w x := by
  cases k
  · simp only [pull, pullVec, h, Mat.mv_add, Mat.mv_smul]
  · simp only [pull, pullCov, h, Mat.mv_add, Mat.mv_smul]

lemma pull_reg {u : VecF} (hx : x ∈ over) (hu : CAt n u (cross s x)) :
    CAt n (pull k s u) x := by
  cases k
  · exact cAt_pullVec (cross_cAt (over_rad hx).1) (cross_det (over_rad hx)) hu
  · exact cAt_pullCov (cross_cAt (over_rad hx).1) hu

variable {f : Side → VecF}

lemma near (hx : rad x < 0.6) : blend k f s =ᶠ[𝓝 x] f s := by
  filter_upwards [continuous_rad.continuousAt.eventually (gt_mem_nhds hx)] with y hy
  have e : χ y = 0 := Real.smoothTransition.zero_of_nonpos (by linarith only [hy])
  simp [blend, e]

lemma reg (hf : ∀ s, COn n (f s) (tube 1)) :
    COn n (blend k f s) (tube 1) := by
  intro x hx
  rcases cover x with hr | hr
  · exact (hf s x hx).congr_of_eventuallyEq (near k hr)
  · have ho : x ∈ over := ⟨hr.le, hx⟩
    have hc := χ_reg (n := n) ho
    exact ((contDiffAt_const.sub hc).smul (hf s x hx)).add (hc.smul
      (pull_reg k ho (hf _ _ (cross_over ho).2)))

lemma per (hp : ∀ s, Periodic (f s) L) :
    Periodic (blend k f s) L := by
  have hχ : Periodic χ L := by
    intro x
    rw [χ, χ, periodic_rad_add (L := L)]
  intro x
  rw [blend, blend, hχ, hp, pull_per k (hp _)]

lemma agree (f : Side → VecF) (hx : x ∈ over) :
    blend k f s x = pull k s (blend k f s.other) x := by
  have he : blend k f s.other (cross s x) = χ x • f s.other (cross s x) +
      (1-χ x) • pull k s.other (f s) (cross s x) := by
    rw [blend, Side.other_other, flip hx, sub_sub_cancel]
  rw [pull_pull_sum k he, pull_flip k hx]
  exact add_comm ..

lemma fixed (hf : EqOn (f s) (pull k s (f s.other)) over) :
    EqOn (blend k f s) (f s) (tube 1) := by
  intro x hx
  rcases cover x with hr | hr
  · exact (near k hr).self_of_nhds
  · have ho : x ∈ over := ⟨hr.le, hx⟩
    rw [blend, ← hf ho, ← add_smul, sub_add_cancel, one_smul]

lemma cv_cov {v : ℋ (Side → VecF)}
    (hc : ∀ s, TubeCv n (v s) (f s)) :
    TubeCv n (blend .cov v s) (blend .cov f s) := by
  intro x y cv hx
  have j := hc s x y cv hx
  rcases cover y with hr | hr
  · refine j.congr ?_ (near .cov hr)
    evt [cv.ev (continuous_rad.continuousAt.eventually (gt_mem_nhds hr))] with hn
    exact near .cov hn
  have ho : y ∈ over := ⟨hr.le, (tube_closed _).mem_of_tendsto cv hx⟩
  have hov : Ev (x ∈ over) := by
    evt [hx, (cv.post continuous_rad.continuousAt).ev (le_mem_nhds hr)] with hx hlo
    exact ⟨hlo, hx⟩
  have cx : CvJet n (cross s) x (cross s) y :=
    CvJet.fixed (cross_cAt (over_rad ho).1) cv
  have ja : CAt n (jac (cross s)) y := jac_reg (cross_cAt (over_rad ho).1)
  have jc := CvJet.fixed ja.tp cv
  have cr := (hc s.other _ _ cx.val (hov.mono fun hx => (cross_over hx).2)).comp cx
  have cn := (jc.prodMk cr).smooth (Mat.smooth_mv.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
  have ch := CvJet.fixed (k := n) (χ_reg ho) cv
  exact (((CvJet.const cv_const).sub ch).smul j).add (ch.smul cn)

/-- Smooth each component, then restore compatibility. The limit on
the tube has the original jets even at its boundary. -/
lemma cov {n : ℕ} (hl : 0 < L)
    (hf : ∀ s, COn n (f s) (tube 1)) (hp : ∀ s, Periodic (f s) L)
    (ha : ∀ s, EqOn (f s) (pull .cov s (f s.other)) over) :
    ∃ v : ℋ (Side → VecF),
      (∀ s, TubeCv n (v s) (f s)) ∧
      Ev (∀ s, COn ⊤ (v s) (tube 1) ∧ Periodic (v s) L ∧
        EqOn (v s) (pull .cov s (v s.other)) over) := by
  choose v hc hs using fun s => periodic_smooth hl (hp s) (hf s)
  let u : ℋ (Side → VecF) := fun s => v s
  refine ⟨blend .cov u, ?_, ?_⟩
  · intro s x y cv hx
    have hy := (tube_closed _).mem_of_tendsto cv hx
    exact (cv_cov (v := u) hc x y cv hx).eqOn_limit (hf s y hy)
      (tube_thick (by norm_num) hy) (fixed .cov (ha s))
  · evt [hs .inner, hs .outer] with i o
    have r : ∀ s, COn ⊤ (u s) (tube 1)
      | .inner => fun _ _ => i.2.contDiffAt
      | .outer => fun _ _ => o.2.contDiffAt
    have p : ∀ s, Periodic (u s) L
      | .inner => i.1
      | .outer => o.1
    exact fun _ => ⟨reg _ r, per _ p, fun _ hx => agree _ _ hx⟩

variable {g : Pair}

def time (g : Pair) (s : Side) (u : VecF) :=
  ∀ x ∈ tube 1, Timelike (g s x) dtCov (u x)

lemma blend_time (h : Cyl.Good n g) (ht : ∀ s, time g s (f s)) :
    time g s (blend .vec f s) := by
  intro x hx
  rcases cover x with hr | hr
  · rw [(near _ hr).self_of_nhds]
    exact ht s x hx
  have ho : x ∈ over := ⟨hr.le, hx⟩
  have there : Timelike (g s x) dtCov (pull .vec s (f s.other) x) := by
    have him := h.timelike (cross_over (s := s) ho) (ht s.other _ (cross_over ho).2)
    rw [cross_cross (over_rad ho), Side.other_other] at him
    rw [pull, pullVec]
    rwa [cross_inv (over_rad ho)]
  have bnd := bounds x
  unfold blend
  rcases bnd.2.lt_or_eq with hlt | he
  · exact (h.good s x hx).temporal.timelike_add ((ht s x hx).smul (sub_pos.mpr hlt))
      (there.future.smul bnd.1)
  · simpa only [he, sub_self, zero_smul, one_smul, zero_add] using there

lemma arrow (h : Cyl.Good n g) (hl : 0 < L) (hp : ∀ s, Periodic (g s) L) (s : Side) :
    ∃ v : VecF, COn ⊤ v (tube 1) ∧ Periodic v L ∧ time g s v := by
  let u x := (g s x).normal
  have ur : COn 0 u (tube 1) := by
    intro x hx
    have hg := h.good s x hx
    exact (hg.temporal.normal_reg.of_le (by decide)).comp x (hg.of_le bot_le).smooth
  have up : Periodic u L := fun x => congrArg Mat.normal (hp s x)
  obtain ⟨v, cv, pv⟩ := periodic_smooth (k := 0) hl up ur
  have ti : Ev (time g s v) := by
    unfold time
    refine ev_tube hl ?_ ?_
    · evt [pv]
      intro x
      beta_reduce
      rw [hp, pv.1]
    intro x hx y hy hc
    have hg := h.good s y hy
    have cv' : Cv (g s x, (dtCov : X 4), v x) (g s y, dtCov, u y) :=
      (hc.post hg.smooth.continuousAt).prodMk_nhds
        (tendsto_const_nhds.prodMk_nhds (cv x y hc hx).val)
    exact cv'.eventually hg.temporal.normal_timelike.eventually
  obtain ⟨_, ⟨hp', hs⟩, ht⟩ := (pv.and ti).exists
  exact ⟨_, fun _ _ => hs.contDiffAt, hp', ht⟩

structure Clock (g : Pair) (L : ℝ) (u : Side → VecF) : Prop where
  reg : ∀ s, COn ⊤ (u s) (tube 1)
  per : ∀ s, Periodic (u s) L
  tm : ∀ s, time g s (u s)
  cross_eq : EqOn (u .outer) (pullVec (cross .outer) (u .inner)) over

lemma clock (h : Cyl.Good n g) (hl : 0 < L) (hp : ∀ s, Periodic (g s) L) :
    ∃ u, Clock g L u := by
  choose v vr vp vt using arrow h hl hp
  exact ⟨blend .vec v, fun _ => reg _ vr, fun _ => per _ vp, fun _ => blend_time h vt,
    fun _ hx => agree _ v hx⟩

lemma Clock.smul (h : Clock g L f) {r : ℝ} (hr : 0 < r) : Clock g L (r • f) where
  reg s x hx := (contDiffAt_const (c := r)).smul (h.reg s x hx)
  per s x := congrArg (r • ·) (h.per s x)
  tm s x hx := (h.tm s x hx).smul hr
  cross_eq := by
    change EqOn (r • f .outer) (pullVec _ (r • _)) over
    rw [pullVec_smul]
    exact fun _ hx => congrArg (r • ·) (h.cross_eq hx)

end Patch

/-! ## Regularizing settings on a station -/

def repaint (b : Background) (u : Side → VecF) (v : TenF) (s : Side) :=
  { b.par s with
    b := u s
    f := match s with
      | .inner => (b.par .inner).f
      | .outer => v }

lemma Good.repaint_ok (h : b.Good c)
    {u : Side → VecF} (bu : ∀ s,
      COn ⊤ (u s) (tube 1) ∧ Periodic (u s) b.L ∧
      EqOn (u s) (Patch.pull .cov s (u s.other)) over)
    {v : TenF} (vp : Periodic v b.L) (vr : COn ⊤ v (tube 1))
    (vs : tsupport v ⊆ {x | gap (b.H .outer) x < 0}) :
    Setup b.L b.H (repaint b u v) ∧
      ∀ s, (repaint b u v s).RegBase ⊤ (tube 1) := by
  have hi := h.setup.inner
  have ho := h.setup.cap
  have same (s) : SameChannels (repaint b u v s) (b.par s) := ⟨rfl, rfl, rfl, rfl⟩
  have hs : Setup b.L b.H (repaint b u v) := {
    inner := { hi with
      periodic := { hi.periodic with b := funext (bu _).2.1 }
      channels := (same _).channels hi.channels }
    cap := { ho with
      periodic := { ho.periodic with b := funext (bu _).2.1, f := funext vp }
      supported := vs
      channels := (same _).channels ho.channels }
    compatible := { h.setup.compatible with b := fun _ hx => (bu .outer).2.2 hx }
    ell := h.setup.ell
    conn := h.setup.conn
    smooth := h.setup.smooth }
  refine ⟨hs, fun s => {
    ell := by rw [hs.ell]; exact fun x _ => ell_cAt s x
    conn := by rw [hs.conn]; exact fun _ _ => (fixConn_smooth _).contDiffAt
    T := hs.smooth s
    b := (bu s).1
    f := ?_ }⟩
  cases s with
  | inner =>
    rw [hs.inner.f]
    exact fun _ _ => contDiffAt_const
  | outer => exact vr

-- end internal

/-- Regularize a background's settings keeping channels fixed and
preserving a uniform margin in the cap support. -/
public theorem Good.smoothMove (h : b.Good c) {k : ℕ} (hs : b.RegPar k) :
    ∃ p : ℋ (Side → Settings), b.SmoothMove k p := /-impl-/ by
  have hi := h.setup.inner
  have ho := h.setup.cap
  have geo := h.geometry.geo
  have bp : ∀ s, Periodic (b.par s).b b.L
    | .inner => congrFun hi.periodic.b
    | .outer => congrFun ho.periodic.b
  obtain ⟨u, cu, hu⟩ := Patch.cov geo.pos (fun s => (hs s).b) bp
    (fun
      | .inner => fun _ hx => h.setup.compatible.b_inner hx
      | .outer => fun _ hx => h.setup.compatible.b _ hx)
  obtain ⟨v, cv, δ, hd, hv⟩ := ho.f_smooth (geo.horizon _) geo.pos (geo.horPeriodic _) (hs .outer).f
  have ok : Ev (Setup b.L b.H (repaint b u v) ∧
      ∀ s, (repaint b u v s).RegBase ⊤ (tube 1)) := by
    evt [hu, hv]
    exact h.repaint_ok hu hv.1 (fun _ _ => hv.2.1.contDiffAt) fun _ hx =>
      (hv.2.2 _ hx).trans_lt (neg_neg_of_pos hd)
  exact ⟨repaint b u v, {
    setup := ok.mono fun h => h.1
    smooth := ok.mono fun h => h.2
    fixed := by evt []; exact fun _ => rfl
    margin := ⟨δ, hd, hv.mono fun hv => hv.2.2⟩
    cv_b := cu
    cv_f := fun | .inner => TubeCv.fixed (hs .inner).f | .outer => cv }⟩

-- begin internal

/-! ## Choosing the damping field -/

variable {m : CoreModel}

namespace Plant

lemma per_z (s : Side) : Periodic (grad4 (ell s)) L := by
  suffices shift L (grad4 (ell s)) = grad4 (ell s) from congrFun this
  have ef : shift L (ell s) = fun x => ell s x + s.sign * L := funext (ell_shift s L)
  rw [← grad4_shift, ef]
  funext x i
  simp [grad4, pd]

lemma per_grad {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X 4 → E}
    (hp : Periodic f L) : Periodic (grad4 f) L :=
  fun x => funext fun i => hp.pd i x

-- Strict damping even before setting the gauge source (last aux slot).

def target (m : CoreModel) (s : Side) (T : VecF) (n : X 4 → Norms) (x : X 4) :=
  ∀ v, let a := Raw.aux (grad4 (ell s) x) (fixConn s x) (T x) v
       Strict (m.g s x) a
         (Raw.C (m.g s x) (invTen (m.g s x)) (grad4 (m.g s) x) a)
         (n x) (grad4 n x)

def Prepared (m : CoreModel) (s : Side) (T : VecF) :=
  ∃ n, COn ⊤ n (tube 1) ∧ Periodic n m.L ∧ ∀ x ∈ tube 1, target m s T n x

variable [c.EReady] (h : m.Primitive c) {T : Side → VecF}

include h

/-- The rest norms (depending on metric and timelike field) may not
be smooth. Amplify while approximating them in C¹; test at converging
points. -/
lemma prep (ht : Patch.Clock m.G m.L T) (s : Side)
    {r : ℋ ℝ} (hr : Follows r atTop) :
    Ev (Prepared m s (r • T s)) := by
  let N := (Function.uncurry rest) ∘ (fun x => (m.g s x, T s x))
  have hg : COn 1 (m.g s) (tube 1) :=
    (h.geometry.metric s).lower (le_trans (by decide) size_200)
  have tm (x) (hx : x ∈ tube 1) := (h.geometry.geo.good.good s x hx).temporal
  have gp := h.geometry.periodic s
  have nr : COn 1 N (tube 1) := fun x hx =>
    ((rest_smooth (g := m.g s x) (tm x hx) (ht.tm s x hx)).of_le (by decide)).comp x
      ((hg x hx).prodMk ((ht.reg s).lower le_top x hx))
  have np : Periodic N m.L := by
    intro x; simp only [N, Function.comp_apply]; rw [gp, ht.per s]
  obtain ⟨n, cv, pn⟩ := periodic_smooth (k := 1) h.geometry.geo.pos np nr
  suffices Ev (∀ x ∈ tube 1, target m s (r • T s) n x) by
    evt [pn, this]
    exact ⟨n, fun _ _ => pn.2.contDiffAt, pn.1, this⟩
  refine ev_tube h.geometry.geo.pos ?_ ?_
  · evt [pn]
    intro x
    unfold target
    simp only [Pi.smul_apply]
    rw [per_z (L := m.L), fixConn_periodic s m.L, ht.per s, per_grad gp, gp,
      per_grad pn.1, pn.1]
  intro x hx y hy cx
  have j := cv x y cx hx
  have dn : Cv (grad4 n x) (grad4 N y) :=
    tendsto_pi_nhds.mpr fun i => (j.pd (l := 0) i (by decide)).val
  have dataCV :=
    (cx.post (hg y hy).continuousAt).prodMk_nhds (
    (cx.post (grad4_cAt (k := 0) (hg y hy)).continuousAt).prodMk_nhds (
    (cx.post (grad4_cAt (k := 0) (ell_cAt s y)).continuousAt).prodMk_nhds (
    (cx.post (fixConn_smooth s).continuous.continuousAt).prodMk_nhds (
    (cx.post (ht.reg s y hy).continuousAt).prodMk_nhds (
    j.val.prodMk_nhds dn)))))
  exact (hr.prodMk dataCV).eventually (amplify (tm y hy) (ht.tm s y hy) _ _ _ _)

lemma clock : ∃ T, Patch.Clock m.G m.L T ∧ ∀ s, Prepared m s (T s) := by
  obtain ⟨u, hu⟩ := Patch.clock h.geometry.geo.good h.geometry.geo.pos h.geometry.geo.periodic
  have hr : Follows (fun [Cur] => (Cur.n : ℝ)) atTop := tendsto_natCast_atTop_atTop.comp follows_n
  obtain ⟨_, hp, hi, ho⟩ := (Ev.and (hr.ev (eventually_gt_atTop 0))
    ((prep h hu .inner hr).and (prep h hu .outer hr))).exists
  exact ⟨_, hu.smul hp, fun | .inner => hi | .outer => ho⟩

end Plant

/-! ## Calibration

Channel-free settings (`paper`). Start with no forcing and zero gauge
source (`draft`); then adjust that source to annihilate the constraint
(`calibrated`); lastly insert an exterior stress.
-/

namespace Plant

def paper (T b : Side → VecF) (q : Side → TenF) (s : Side) : Settings where
  ell := ell s
  Lambda := 0
  conn := fixConn s
  T := T s
  b := b s
  f := q s
  gauge := []
  constraint := []
  cap := []
  scale := []

variable {T v : Side → VecF} {q : Side → TenF}

lemma paper_freeze (s : Side) (L : ℝ) (g : TenF) :
    ((paper T v q s).repeated 0 L).freeze g = (paper T v q s).base := by
  have e (p : Law) (ha : p.ia g = 0) (il : p.ilog g = 0)
      (ic : p.ic (p.C g) = 0) (cp : p.cap g = 0) :
      p.freeze g = p.base := by
    unfold Law.freeze Law.pre
    simp only [ha, il, ic, cp, add_zero, sub_zero, Pi.zero_apply, mul_zero, Real.exp_zero, mul_one]
  exact e ((paper T v q s).repeated 0 L) rfl rfl rfl rfl

lemma paper_channels (s : Side) (D) :
    ∃ d > 0, (paper T v 0 s).Channels ⊤ D d :=
  ⟨1, zero_lt_one, by constructor <;> simp [paper]⟩

lemma paper_reg (ht : Patch.Clock m.G m.L T) {n : ℕ∞}
    (hv : COn n (v s) (tube 1)) :
    (paper T v 0 s).RegBase n (tube 1) :=
  ⟨fun _ _ => ell_cAt _ _, fun _ _ => (fixConn_smooth s).contDiffAt.of_le
    (WithTop.coe_le_coe.mpr le_top), (ht.reg s).lower le_top, hv, fun _ _ => contDiffAt_const⟩

lemma paper_per (ht : Patch.Clock m.G m.L T) (hv : Periodic (v s) m.L) :
    (paper T v 0 s).Periodic m.L :=
  ⟨rfl, ⟨_, ell_shift s m.L⟩, funext (fixConn_periodic _ _), funext (ht.per s), funext hv, rfl⟩

lemma paper_setup (ht : Patch.Clock m.G m.L T)
    (hv : ∀ s, Periodic (v s) m.L)
    (cross : EqOn (v .outer) (pullCov (cross .outer) (v .inner)) over) :
    Setup m.L m.H (paper T v 0) where
  inner := ⟨paper_per ht (hv _), rfl, rfl, rfl, paper_channels _ _⟩
  cap := ⟨paper_per ht (hv _), rfl, rfl, rfl, by simp [paper], paper_channels _ _⟩
  compatible := ⟨fun _ hx => fixConn_over hx, fun _ hx => ht.cross_eq hx, fun _ hx => cross hx⟩
  ell _ := rfl
  conn _ := rfl
  smooth := ht.reg

abbrev draft (T : Side → VecF) := paper T 0 0

def calibration (m : CoreModel) (T : Side → VecF) (s : Side) : VecF :=
  -(draft T s).base.C (m.g s)

abbrev calibrated (m : CoreModel) (T : Side → VecF) :=
  paper T (calibration m T) 0

lemma calibrated_C (s : Side) :
    (calibrated m T s).base.C (m.g s) = 0 := by
  funext x
  let g := m.g s x
  let u := invTen g
  let main := Raw.lorenz u (Raw.physD g (grad4 (m.g s) x) (grad4 (ell s) x))
  let source := Raw.mv g (Raw.gSourceUpper u ((draft T s).base.a x))
  change main + (-(main + (0 - source)) - source) = 0
  abel

lemma draft_setup (ht : Patch.Clock m.G m.L T) :
    Setup m.L m.H (draft T) :=
  paper_setup ht (fun _ _ => rfl) (by simp [pullCov_zero, EqOn])

lemma draft_reg (ht : Patch.Clock m.G m.L T) (s : Side) :
    (draft T s).RegBase ⊤ (tube 1) :=
  paper_reg ht (fun _ _ => contDiffAt_const)

local notation "W" => ((74*c.r/100 : ℕ) : ℕ∞)

variable [c.EReady]

lemma high : 4*c.M ≤ W := by
  have hm := Source.Config.EReady.large (c := c)
  have hr := Source.Config.EReady.M_lt c
  have : 1000*c.M ≤ c.r := by nlinarith only [hm, hr]
  exact_mod_cast (show 4*c.M ≤ 74*c.r/100 by omega)

variable (h : m.Primitive c) (ht : Patch.Clock m.G m.L T)
include h

lemma reg (s : Side) : COn (W + 2) (m.g s) (tube 1) := by
  have hm := Source.Config.EReady.large (c := c)
  have : 4*c.M ≤ 74*c.r/100 := by exact_mod_cast high (c := c)
  exact (h.reg s).lower (by enat_omega)

omit [c.EReady] in
lemma met (s : Side) (x) (hx : x ∈ tube 1) : Temporal (tensor (m.g s) x) :=
  (h.geometry.geo.good.good s x hx).temporal

include ht

omit [c.EReady] in
lemma link (s : Side) :
    FrozenLink univ m.L (draft T s).base (draft T s).base := by
  have hp : (draft T s).Periodic m.L := paper_per ht (fun _ => rfl)
  exact (hp.rep_link 0 h.geometry.geo.pos).base

omit [c.EReady] in
lemma cal_per (s : Side) : Periodic (calibration m T s) m.L :=
  fun x => congrArg Neg.neg (congrFun ((link h ht s).C
    (.of_eq (funext (h.geometry.periodic s)))).shift_eq x)

lemma cal_reg (s : Side) : COn (W + 1) (calibration m T s) (tube 1) :=
  fun x hx => (Frozen.C_cAt ((reg h s).lower (by enat_omega) x hx)
    (met h s x hx) (((draft_reg ht s).lower le_top).cOn_a x hx)).neg

lemma cal_agree : EqOn (calibration m T .outer)
    (pullCov (cross .outer) (calibration m T .inner)) over := by
  have r2 s : COn 2 (m.g s) over := fun _ hx => (reg h s).lower (by enat_omega) _ hx.2
  have geo := h.geometry.geo
  have corr := (draft_setup ht).corresponds_over geo.pos
    (fun s => (geo.horizon s).lt_half_univ)
    (fun s => (draft_reg ht s).mono over_subset) le_top
    (r2 _) (fun _ hx => met h _ _ hx.2)
    (r2 _) (fun _ hx => met h _ _ hx.2)
    (CoreModel.pull geo.good _)
  rw [draft, paper_freeze, paper_freeze] at corr
  intro x hx
  unfold calibration
  have e := corr.C hx
  change (draft T _).base.C _ x = pullCov _ ((draft T _).base.C _) x at e
  rw [Pi.neg_apply, e]
  simp [pullCov, Mat.mv_neg, Side.other]

lemma setup : Setup m.L m.H (calibrated m T) :=
  paper_setup ht (cal_per h ht) (cal_agree h ht)

lemma settings (s : Side) : (calibrated m T s).RegBase (W + 1) (tube 1) :=
  paper_reg ht (cal_reg h ht s)

lemma solved (s : Side) {x} (hx : x ∈ tube 1)
    (vac : einPhys (ell s) (m.g s) x = 0) :
    (calibrated m T s).base.F (m.g s) x = 0 := by
  let p := (calibrated m T s).base
  change p.F _ x = 0
  have hg : CAt 2 (m.g s) x := (reg h s).lower (by enat_omega) x hx
  have ha : CAt 1 p.a x := (settings h ht s).cOn_a.lower (by enat_omega) x hx
  have C : p.C (m.g s) = 0 := calibrated_C _
  have dc := grad4_zero_tube (f := p.C (m.g s)) hx (by rw [C])
  have hl : p.lam x = 0 := zero_mul _
  have hf : p.f x = 0 := rfl
  have mtx := met h s x hx
  rw [Frozen.F_zero_iff _ mtx, Frozen.stress_eq hg mtx.lorentz.det ha,
    Frozen.ein_eq ha (ell_cAt s x) .rfl, vac,
    Frozen.B_zero (congrFun C x) dc, hl, zero_smul, hf, add_zero, add_zero, sub_zero]

omit ht in
theorem plant :
    ∃ b : Background, b.toCoreModel = m ∧ b.Seed c := by
  obtain ⟨T, ht, hp⟩ := clock h
  have hs := setup h ht
  obtain ⟨δ, hd, room⟩ := h.outer
  obtain ⟨f, cap, rg, sol⟩ := Settings.insert_cap 0 hs.cap.periodic rfl
    (settings h ht .outer) (h.geometry.geo.horizon _) (reg h .outer)
    (met h .outer) (h.geometry.periodic _)
    ⟨δ, hd, fun x hx hg => solved h ht _ hx (room x hx hg)⟩
  let q : Side → TenF
    | .inner => 0
    | .outer => f
  let b : Background := ⟨m, paper T (calibration m T) q⟩
  have freeze (s) : b.frozen s = (b.par s).base := paper_freeze _ _ _
  refine ⟨b, rfl, {
    primitive := h
    setup := { hs with cap := cap, compatible := { hs.compatible with } }
    base := freeze
    reg := fun
      | .inner => (settings h ht .inner).lower le_self_add
      | .outer => rg
    solved := ?_
    gauge := fun s => calibrated_C (m := m) (T := T) s
    time := ht.tm
    damp := ?_ }⟩
  · intro s x hx
    change (b.frozen s).F _ x = 0
    rw [freeze]
    cases s with
    | inner => exact solved h ht _ hx (h.vacuum x hx)
    | outer => exact sol x hx
  · intro s
    obtain ⟨n, r, p, hp⟩ := hp s
    refine ⟨n, r, p, ?_⟩
    rw [freeze]
    exact fun x hx => hp x hx (calibration m T s x)

end Plant

/-! ## Stabilizing seeded backgrounds -/

variable [c.EReady]

structure Planted (c : Source.Config) (b : Background) : Prop extends b.Good c where
  primitive : b.Primitive c
  enhanced : b.Enhanced
  high : b.RegPar ↑(74*c.r/100 : ℕ)

open Phone

lemma largeM : 1000 ≤ c.M := le_trans (by decide) Source.Config.EReady.large

lemma largeWM : (500 : ℕ∞) ≤ 4*c.M := by
  have := largeM (c := c)
  exact_mod_cast show 500 ≤ 4*c.M by omega

lemma largeR : 1000000 ≤ c.r := by
  nlinarith [largeM (c := c), Source.Config.EReady.M_lt c]

namespace Seed
variable (h : Seed c b)
include h

omit [c.EReady] in
lemma st : StationGeo c.M c.α b.L b.G b.H b.mark := h.primitive.geometry.geo

def site (s : Side) : Site s where
  a := 0
  P := b.L
  pos := h.st.pos
  g := b.g s
  h := b.H s
  k₀ := ↑(c.M-10 : ℕ)
  f := (h.st.cert s).choose
  c := (h.st.cert s).choose_spec.choose
  cert := (h.st.cert s).choose_spec.choose_spec.1
  fp := (h.st.cert s).choose_spec.choose_spec.2
  hor := { h.st.horizon s with
    reg := fun x i r => ((h.st.horizon s).reg x i r).lower (by enat_omega) }
  hp := h.st.horPeriodic s
  gp := h.primitive.geometry.periodic s
  good := (h.st.good.of_le largeWM).side s
  lev := by have := largeM (c := c); enat_omega
  p := b.par s
  k := ↑(74*c.r/100 : ℕ)
  high := largeWM.trans Plant.high
  pp := by cases s with
    | inner => exact h.setup.inner.periodic
    | outer => exact h.setup.cap.periodic
  scale := by cases s with
    | inner => exact h.setup.inner.scale
    | outer => exact h.setup.cap.scale
  base := h.reg s

lemma piece (s) : Piece 500 s.boundary 1 0 b.L b.L (b.par s) (b.g s) := by
  have hn := h.st.horizon s
  have hg := h.st.good.side s
  have hp := h.primitive.geometry.periodic s
  have hf := (h.primitive.geometry.metric s).lower largeWM
  have hb := (h.reg s).lower (largeWM.trans Plant.high)
  cases s
  · exact h.setup.inner.piece (zero_add _) h.st.pos hn hg hp hf hb
  · exact h.setup.cap.piece (zero_add _) h.st.pos hn hg hp hf hb

omit h in
lemma step (c : Source.Config) [c.EReady] {ι : Type} [Fintype ι] [DecidableEq ι]
    {L : Wave.LinearEq ι}
    (hs : ∀ {j : ℝ}, 1/2 < j → j ≤ 2*c.r → Wave.UpperRate L j 0) : Site.Rates L := by
  have hr := size_10 (c := c)
  exact ⟨@hs 1 (by norm_num) (le_trans (by norm_num) hr), @hs 10 (by norm_num) hr⟩

lemma rates :
    Site.Rates ((b.par .inner).base.xWave (b.g .inner)) ∧
    Site.Rates ((b.par .inner).base.cWave (b.g .inner)) ∧
    Site.Rates ((b.par .outer).base.eWave (b.g .outer)) := by
  rw [← h.base, ← h.base]
  have r := red_of (b := b) h.st.toStationOpt h.primitive.geometry.rates (by decide)
    (h.piece .inner) (h.setup.ell _) h.setup.inner.scale (h.damp _)
  have o := blue_of (b := b) h.st.toStationOpt h.primitive.geometry.rates (by decide)
    (h.piece .outer) (h.setup.ell _) (h.damp _)
  refine ⟨step c ?_, step c ?_, step c ?_⟩
  · exact fun p _ => (r.gauge r.x_like p).mono (by norm_num)
  · exact fun p _ => (r.constraint r.c_like p).mono (by norm_num)
  · exact fun p q => (o.reduced o.e_like p q).mono (by norm_num)

lemma witness : ∃ x ∈ Cyl.room 0 b.L (b.H .inner),
    HasWitness (tensor (physical (ell .inner) (b.g .inner))) x := by
  obtain ⟨t, ht, _, x, rfl, hg, hp, w⟩ := h.st.witness largeM
  exact ⟨x, ⟨(zero_add b.L).symm ▸ ht, hg, hp⟩, w⟩

/-- Install both feedback systems without changing either frozen
operator (inner: re-calibrate the gauge source; outer: reset the
cap stress). -/
lemma install : ∃ a : Background, a.toCoreModel = b.toCoreModel ∧ Planted c a := by
  obtain ⟨rx, rc, re⟩ := h.rates
  have i := (h.site .inner).inner h.setup.inner (h.setup.ell _) h.witness (h.gauge _) rx rc
  have o := (h.site .outer).cap h.setup.cap re
  simp only [site, zero_add] at i o
  obtain ⟨p, el, conn, t, ag, i, rp, fi, dx, dc⟩ := i
  obtain ⟨q, eqn, o, rq, fo, de⟩ := o
  let a : Background := ⟨b.toCoreModel, fun s => match s with | .inner => p | .outer => q⟩
  have ht (s) : (a.par s).T = (b.par s).T := by
    cases s with
    | inner => exact t
    | outer => exact (congrArg Settings.T eqn).trans rfl
  have setup : Setup b.L b.H a.par := by
    refine ⟨i, o, ?_, ?_, ?_, fun s => ht s ▸ h.setup.smooth s⟩
    · change Compatible p q
      rw [eqn]
      have old := h.setup.compatible
      refine ⟨conn.symm ▸ old.conn, t.symm ▸ old.T, fun x hx => ?_⟩
      exact (old.b x hx).trans (by
        unfold pullCov
        rw [ag (cross_over (s := .outer) hx)])
    · intro s
      cases s
      · exact el.trans (h.setup.ell _)
      · exact (congrArg Settings.ell eqn).trans (h.setup.ell _)
    · intro s
      cases s
      · exact conn.trans (h.setup.conn _)
      · exact (congrArg Settings.conn eqn).trans (h.setup.conn _)
  have high : a.RegPar ↑(74*c.r/100 : ℕ) := fun
    | .inner => rp
    | .outer => rq
  have fr (s) : a.frozen s = b.frozen s := by
    rw [h.base]
    cases s with
    | inner => exact fi
    | outer => exact fo
  refine ⟨a, rfl, {
    primitive := h.primitive
    enhanced := ⟨h.primitive.central, dx⟩
    high := high
    geometry := h.primitive.geometry
    setup := setup
    reg := fun s => (high s).lower Plant.high
    solved := ?_
    time := ?_
    damp := ?_
    inner := dc
    outer := de
  }⟩
  · intro s x hx
    change (a.frozen s).F (b.g s) x = _
    rw [fr]
    exact h.solved s x hx
  · intro s
    rw [ht]
    exact h.time s
  · intro s
    obtain ⟨n, r, pn, d⟩ := h.damp s
    exact ⟨n, r, pn, show ∀ x ∈ tube 1, (a.frozen s).Damped (b.g s) n x from (fr s).symm ▸ d⟩

end Seed

/-! ## Linear transversality via the two stable auxiliary systems -/

section
open Wave

variable {ι : Type} [Fintype ι]

/-- Auxiliary equation solve seeing the repeated FIR law. -/
lemma solve_periodic [DecidableEq ι] {L : ℝ} {m k : ℕ}
    {B : LinearBlock ι} {A F}
    (h : Compiled k .out 1 0 L B A F)
    (hk : 200 ≤ k) (hm : 2 ≤ m) (hm' : m+30 ≤ k)
    (hs : B.Stable 1 .out (ball 1) 0 L)
    (hd : B.CylDecay 100 (ball 1) 0 L (m+10))
    {f} (hf : COn (m+20) f (Cyl.tube 1)) (hp : Periodic f L) :
    ∃ u, COn m u (Cyl.tube 1) ∧ Periodic u L ∧ EqOn (F u) f (Cyl.tube 1) := by
  have le : (m : ℕ∞) ≤ k := by enat_omega
  have seam : B.Seam m (ball 1) 0 L :=
    ⟨fun w hw => h.seam.eqn w (hw.trans le),
      fun b hb w hw => h.seam.act b hb w (hw.trans le)⟩
  have st := h.valid.stable_of_stable hk (by linarith only [hm])
    (by exact_mod_cast show m+10+10 ≤ k by omega) hd le_rfl
    (by exact_mod_cast show 1+10 ≤ k by omega) hs
  obtain ⟨_, _, solve⟩ := h.valid.periodic hk hm hm' st seam
  have r : CylReg (m+20) .out (ball 1) 0 L f :=
    ⟨fun x hx => hf x hx.2, nofun⟩
  have cp := unit_cylDomain.compact_cyl 0 L
  obtain ⟨C, hC, b⟩ : ∃ C, 0 ≤ C ∧ JetsBd (m+20) f (cyl (ball 1) 0 L) C := by
    have u := r.smooth
    rw [show (m : ℕ∞)+20 = ↑(m+20 : ℕ) by norm_cast] at u ⊢
    exact ((eventually_ge_atTop 0).and (JetsBd.eventually_compact u cp)).exists
  have seamf : JetsSeam m (ball 1) 0 L f := by
    intro w _ x _
    simpa only [← X.cons_add, zero_add, add_zero] using (hp.pds w (X.cons 0 x)).symm
  obtain ⟨u, d, _, eqn, p⟩ := solve hC r b seamf
  rw [sub_zero] at p
  have all : ∀ x ∈ Cyl.tube 1, CAt m u x ∧ F u x = f x := by
    refine (PeriodCompact.tube h.valid.lt 1).all_of_block ?_ ?_
    · intro x _
      have e : shift L u = u := funext p
      have q : Periodic (F u) L := congrFun (show shift L (F u) = F u by
        simpa only [Int.cast_one, sub_zero, one_mul, e] using h.comm 1 u)
      rw [q, hp, ← shift_cAt_iff, e]
    · intro x hx
      have base : x ∈ cyl (ball 1) 0 L := ⟨hx.2, hx.1⟩
      exact ⟨d.smooth _ base,
        (h.resid (d.smooth.lower (by exact_mod_cast hm)) base).symm.trans (eqn base)⟩
  exact ⟨u, fun x hx => (all x hx).1, p, fun x hx => (all x hx).2⟩

end

lemma lin_add (l : ScalF) (g : TenF) {u v : TenF} {x} (hu : CAt 2 u x) (hv : CAt 2 v x) :
    linEinPhys l g (u+v) x = linEinPhys l g u x + linEinPhys l g v x := by
  unfold linEinPhys Frozen.linEin Frozen.varEin
  rw [Frozen.input_add _ hu hv, (Inp.linEin_linear ..).map_add]

local notation "g" => b.g Side.inner
local notation "S" => b.law Side.inner
local notation "D" => Cyl.tube 1
local notation "l" => ell Side.inner

namespace Planted
local notation "N" => (c.r / 10 : ℕ)
local notation "W" => ((74*c.r/100 : ℕ) : ℕ∞)

lemma sizes : 1000 ≤ N ∧ (N : ℕ∞)+202 ≤ W := by
  have := largeR (c := c)
  exact ⟨by omega, by enat_omega⟩

variable (h : Planted c b)
include h

lemma field : COn W g D := (Plant.reg h.primitive .inner).lower le_self_add

lemma piece : Piece W .out 1 0 b.L b.L (b.par .inner) g :=
  h.toGood.piece_of_reg _ h.field (h.high _)

lemma studio : Studio W .inner (b.par .inner) (room 0 b.L (b.H .inner)) b.L g :=
  h.toGood.studio h.field (h.high _)

omit [c.EReady] in
lemma per : Periodic g b.L := h.geometry.periodic _

omit [c.EReady] in
lemma law : LawLink univ b.L S S :=
  h.setup.inner.periodic.rep_link _ h.geometry.geo.pos

omit [c.EReady] in
lemma bridge : Match univ b.L g g :=
  Match.of_eq (funext h.per)

lemma div_per {p : TenF} (hp : Periodic p b.L) : Periodic (divPhys l g p) b.L := by
  have e : ((S).freeze g).div g p = divPhys l g p :=
    funext fun x => Frozen.div_eq (congrFun h.studio.z x)
  rw [← e]
  exact congrFun ((h.law.freeze h.bridge).div h.bridge (.of_eq (funext hp))).shift_eq

lemma temp {x} (hx : x ∈ D) : Temporal (unpack (g x)) := h.piece.temporal x hx

/-- Extract the part of the requested stress compensating the constraint. -/
lemma solve_c {p : TenF} (hp : COn W p D) (ep : Periodic p b.L) :
    ∃ a, COn (N+5 : ℕ∞) a D ∧ Periodic a b.L ∧
      EqOn (divPhys l g ((S).B g a)) (divPhys l g p) D := by
  obtain ⟨lo, hi⟩ := sizes (c := c)
  let f := fun x => (-2 * normalizer (g x)) • divPhys l g p x
  have per_d := h.div_per ep
  have e : Periodic f b.L := by
    intro x
    unfold f; rw [h.per x, per_d x]
  have r : COn (↑(N+5 : ℕ)+20) f D := by
    intro x hx
    refine (contDiffAt_const.mul
      (((normalizer_reg (h.temp hx)).lower le_top).comp x ?_)).smul ?_
    · exact h.field.lower (by enat_omega) x hx
    · exact divPhys_reg (h.field.lower (by enat_omega) x hx) (h.temp hx).lorentz.det
        (ell_cAt _ _) (hp.lower (by enat_omega) x hx)
  obtain ⟨a, ra, ea, eqn⟩ := solve_periodic (k := N+200)
    (h.piece.c (by enat_omega)) (by omega) (by omega) (by omega)
    h.toGood.c_stable (h.toGood.c_decay (by linarith only [lo])) r e
  push_cast at ra
  refine ⟨a, ra, ea, fun x hx => ?_⟩
  have eq := (h.studio.c_eq (by enat_omega) (ra.lower (by enat_omega)) hx).symm.trans (eqn hx)
  exact smul_right_injective _ (mul_ne_zero (by norm_num) (normalizer_ne (h.temp hx))) eq

lemma solve_x {a : VecF} (ha : COn 120 a D) (ea : Periodic a b.L) :
    ∃ v, COn 100 v D ∧ Periodic v b.L ∧
      EqOn ((S).linC g ((S).J g v)) a D := by
  obtain ⟨lo, hi⟩ := sizes (c := c)
  have r : COn (↑(100 : ℕ)+20) (xRaise g a) D := fun x hx =>
    xRaise_cAt (h.field.lower (by enat_omega) x hx) (h.temp hx) (ha x hx)
  have e : Periodic (xRaise g a) b.L := by
    intro x
    unfold xRaise; rw [h.per x, ea x]
  obtain ⟨v, rv, ev, eqn⟩ := solve_periodic (k := 200) (h.piece.x (by enat_omega))
    le_rfl (by decide) (by decide)
    (h.toGood.x_stable h.enhanced) (h.toGood.x_decay (by norm_num)) r e
  exact ⟨v, rv, ev, fun x hx => xRaise_inj (h.temp hx)
    ((h.studio.x_eq (by enat_omega) (rv.lower (by decide)) hx).symm.trans (eqn hx))⟩

lemma gauge_rates {u : TenF} (hu : COn 2 u D) {v : VecF} (hv : COn 4 v D)
    (per : Periodic v b.L) :
    linRates (tensor g) b.L b.mark (tensor (u + (S).J g v)) =
    linRates (tensor g) b.L b.mark (tensor u) := by
  obtain ⟨lo, hi⟩ := sizes (c := c)
  have sub : tube 0.3 ⊆ D := fun _ hx => le_trans hx (by norm_num : (0.3 : ℝ) ≤ 1)
  have geo := h.geometry.geo
  have dom : MarkDomain (tensor g) b.L :=
    ⟨geo.pos, geo.periodic _, fun x hx =>
      tensor_temporalAt (h.field.lower (by enat_omega) x (sub hx)) (h.temp (sub hx))⟩
  have r {u : TenF} (hr : COn 2 u D) : COn 2 (tensor u) (tube 0.3) := fun x hx =>
    (hr x (sub hx)).tensor
  have j : COn 2 ((S).J g v) D :=
    h.studio.reg_J (by enat_omega) (hv.lower (by decide))
  refine (linRates_add geo.mark dom (r hu) (r j)).trans (add_eq_left.mpr ?_)
  have el : COn 3 l (tube 0.3) := fun _ _ => ell_cAt _ _
  refine (linRates_congrOn geo.mark ?_).trans
    (linRates_phys_lie geo.mark dom el (fun x hx => hv x (sub hx)) per)
  rw [h.studio.J_eq]
  intro x hx
  change _ = _ • lie v (tensor (physical l g)) x
  rw [← JPhys_eq_lie (h.field.lower (by enat_omega) x (sub hx)) (ell_cAt _ _) v,
    neg_mul, Real.exp_neg]
  exact (inv_smul_smul₀ (Real.exp_ne_zero _) _).symm

/-- Add linearized diffeomorphism to match the prescribed constraint;
this leaves the Einstein variation and the four measured outputs unchanged. -/
lemma correct {u : TenF} (hu : COn 1000 u D) (eu : Periodic u b.L)
    {a : VecF} (ha : COn 120 a D) (ea : Periodic a b.L) :
    ∃ w : TenF, COn 60 w D ∧ Periodic w b.L ∧
      (∀ x ∈ D, (S).linStress g w x = linEinPhys l g u x + (S).B g a x) ∧
      linRates (tensor g) b.L b.mark (tensor w) = linRates (tensor g) b.L b.mark (tensor u) := by
  obtain ⟨lo, hi⟩ := sizes (c := c)
  have r : COn 120 (a - (S).linC g u) D := by
    have j : COn 120 ((S).linC g u) D :=
      h.studio.reg_linC (by enat_omega) (hu.lower (by decide))
    exact fun x hx => (ha x hx).sub (j x hx)
  have per : Periodic ((S).linC g u) b.L :=
    congrFun (h.law.linC h.bridge (.of_eq (funext eu))).shift_eq
  obtain ⟨v, hv, ev, eqn⟩ := h.solve_x r (ea.sub per)
  have j : COn 60 ((S).J g v) D :=
    h.studio.reg_J (by enat_omega) (hv.lower (by decide))
  have ej : Periodic ((S).J g v) b.L :=
    congrFun (h.law.J h.bridge (.of_eq (funext ev))).shift_eq
  have ru : COn 2 u D := hu.lower (by decide)
  have rw' : COn 60 (u + (S).J g v) D :=
    fun x hx => (hu.lower (by decide : (60 : ℕ∞) ≤ 1000) x hx).add (j x hx)
  refine ⟨_, rw', eu.add ej, ?_, h.gauge_rates ru (hv.lower (by decide)) ev⟩
  have rw2 := rw'.lower (by decide : (2 : ℕ∞) ≤ 60)
  have j2 := j.lower (by decide : (2 : ℕ∞) ≤ 60)
  have e : EqOn ((S).linC g (u + (S).J g v)) a D := by
    intro x hx
    rw [h.studio.linC_add (ru.lower (by decide)) (j2.lower (by decide)) hx,
      eqn hx, Pi.sub_apply, add_sub_cancel]
  have eb := h.studio.B_congr (h.studio.reg_linC (by enat_omega) rw2)
    (ha.lower (by decide)) e
  intro x hx
  rw [h.toGood.lin_eq rw2 hx, eb hx, lin_add _ _ (ru x hx) (j2 x hx),
    h.toGood.ein_J (hv.lower (by decide)) hx, add_zero]

/-- Resolve a reduced-equation force: write the corresponding stress as
`q + B a` with divergence-free `q`, solve the Einstein part, correct gauge. -/
lemma transverse : b.Transverse := by
  intro f hf ef v
  let p := fun x => unaccel (g x) (f x)
  have hp : COn W p D := fun x hx =>
    ContDiffAt.comp («g» := Function.uncurry unaccel) (f := fun x => (g x, f x)) x
      ((unaccel_cAt (h.temp hx).lorentz.det (f x)).lower le_top)
      ((h.field x hx).prodMk (hf.lower le_top x hx))
  have ep : Periodic p b.L := by intro x; unfold p; rw [h.per x, ef x]
  obtain ⟨a, ha, ea, div⟩ := h.solve_c hp ep
  obtain ⟨lo, hi⟩ := sizes (c := c)
  let q := p - (S).B g a
  have rb : COn (N : ℕ∞) ((S).B g a) D :=
    h.studio.reg_B (by enat_omega) (ha.lower (by enat_omega))
  have eb : Periodic ((S).B g a) b.L :=
    congrFun (h.law.B h.bridge (.of_eq (funext ea))).shift_eq
  have rq : COn (N : ℕ∞) q D := fun x hx =>
    (hp.lower (by enat_omega : (N : ℕ∞) ≤ W) x hx).sub (rb x hx)
  have dq x (hx : x ∈ D) : divPhys l g q x = 0 := by
    have e := divPhys_plus l g (rq.lower (by enat_omega) x hx)
      (rb.lower (by enat_omega) x hx)
    rw [show q + (S).B g a = p from sub_add_cancel _ _, div hx] at e
    exact add_eq_right.mp e.symm
  obtain ⟨u, hu, eu, ein, r⟩ := h.primitive.lin q rq (ep.sub eb) dq v
  obtain ⟨w, hw, ew, s, rw'⟩ := h.correct hu eu (ha.lower (by enat_omega)) ea
  refine ⟨w, hw, ew, fun x hx => ?_, rw'.trans r⟩
  rw [h.toGood.accel_eq _ hx, s x hx, ein x hx]
  change accel _ ((p x - _) + _) = _
  rw [sub_add_cancel]
  exact accel_unaccel (h.temp hx) _

end Planted

-- end internal

end Background

/-- From a primitive model construct a raw background on the same
geometry (stable auxiliary systems and reduced transversality). -/
public theorem CoreModel.Primitive.reduce {c : Source.Config} {m : CoreModel}
    [c.EReady] (h : m.Primitive c) :
    ∃ b : Background, b.toCoreModel = m ∧ b.Raw c := /-impl-/ by
  obtain ⟨_, rfl, s⟩ := Background.Plant.plant h
  obtain ⟨b, e, h⟩ := s.install
  exact ⟨b, e, h.toGood, h.enhanced, h.primitive.reg, h.high, h.transverse⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
