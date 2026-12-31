module
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import Mathlib.LinearAlgebra.Matrix.DotProduct -- internal
import Mathlib.MeasureTheory.Function.Jacobian -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Crossing.Lab
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Crossing.Lab.PastLens -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Crossing.Readback -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.ShellLead -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.CuspAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Root -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PoseAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Raw.WaveEinsteinSymbolRing -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchySlice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections

-- internal

/-!
# Pulse tests and vanishing

Work at a fixed trial. An obstruction W
invariant for the physical model reads seam pairings up to smoother
error (`Reads`). If the incoming-pulse flux vanishes, W must be zero.

First construct complete tests under the limiting lens, modulo axial
derivatives. Check the polarization rank at the pole. Read the seam data
of actual incoming pulses using the shell-leading theorem, then the
Laplacian shift and `view`. Move the resulting test from the past to the
present, taking a limit. By flux, W vanishes on these limiting tests.
Then use axial translations and density to free all profiles; the
polarizations suffice for all tests modulo fast.

## Making matched tests

Notation. Past echo minus n periods, depth h (= 1/λ).
Smooth compact input φ in the field of view. Use M moments and
write `∂` for profile axial derivative, `steps k` its kth power.

* Present x off pole rays; sent past by `send n`. Evaluate there
  ("listen from x"). Read n → ∞ along Cur, allowing also x to drift.
* `leaf α`: seam data for spacetime derivative α. Actual pulses for
  α empty or [0]; generally use `mock`. Heard value times
  `weight |α| = h^(|α| − m)` has a limit (`leaf_cv`).
  It is `echo |α| = beam ∂^(M+|α|) φ (lens x)`, times the α-monomial
  in the normal covector; `beam` = spin then screen lift.
* `stem α`: shifted leaf. Shift adds r−1 to derivative order and
  multiplies leading symbol by a constant (`lapFactor`).
  `tone = weight r` is the scale after one more derivative.
* `whistle`: past test, combining all singleton stems by `view`.
  Thus with N=M+r (`order`), heard value times `tone` tends to
  `rose ∂^N φ (lens x)`, with `rose` a nonzero scalar
  times `beam`. Same for radial derivative after accounting for log
  slope and lens pitch (`whistle_D`).
* `sound`: resulting present test by model transport. The combined
  volume/matrix gain provides `tone` exactly; what remains tends
  to factors `viewWeight` (from volume) and `signal` (matrix).
  Hence tests converge through radial derivative. The limit is
  `receptor (steps N φ)`, where receptor = lens pullback times
  `viewWeight * signal * rose`. And W has to kill these tests
  (`matched_test`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Crossing.Lab

set_option autoImplicit false
set_option synthInstance.maxSize 512

noncomputable section

open Set
variable (m : Lab)

-- begin internal

section
open scoped Est
open Filter Topology Cyl ER Wave
open Source (Profile)
open scoped Matrix.Norms.Elementwise Accelerate

/-! ### Polarization at the pole

The beam is a rotated pair of Lorenz lifts. It projects onto slow:
indeed for slow u, lift its screen projection. Both u and the lift
satisfy symbolic Lorenz; their difference therefore is pure gauge,
killed by the slow projection. -/

private lemma center_mem : m.center ∈ ball 1 :=
  mem_of_mem_nhds m.center_ball

private lemma pole_mem : Ray.event 0 m.pole ∈ Cyl.tube 1 := by
  simpa [Cyl.tube, Ray.event, rad] using! m.center_mem

private lemma pole_metric :
    m.T.atPole 0 = m.T.metric (Ray.event 0 m.pole) := by
  rw [Render.Trial.atPole, Source.Pose.event, Source.Pose.center, m.fwd_center]; rfl

private lemma temporal : Temporal (unpack (m.T.atPole 0)) := by
  rw [m.pole_metric]
  exact (m.side.good _ m.pole_mem).eventually_temporal.self_of_nhds

private lemma north_tt :
    LiftsTT (m.T.atPole 0) ((m.T.frame 0).cov (m.T.atPole 0)) (m.P m.north) := by
  have eq : m.q (Ray.event 0 m.pole) = wpOf (unpack (m.T.atPole 0)) := by
    rw [m.pole_metric]; exact m.q_eq m.pole_mem
  have ec : cov (m.q (Ray.event 0 m.pole)) true m.pole.2 =
      (m.T.frame 0).cov (m.T.atPole 0) := by
    rw [eq, cov, m.temporal.root_wpOf, pole, m.pose_ray]; rfl
  have hp : m.A 0 m.pole = m.P m.north := by
    rw [← m.north_pole]
    exact (m.split_lift 0 m.north_ne).dil _ m.mass_pos
  have ht : Trapped m.q true 0 m.pole := by
    obtain ⟨y, hy, h⟩ := m.Z_pole
    rw [← h]; exact m.trapped_Z _ _ hy
  rw [← hp, ← ec, m.pole_metric]
  exact (m.split.choose_spec.at_trap _ _ ht).tt

private def col : X 2 →L[ℝ] Ten ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := Source.liftColumn (m.T.atPole 0) (m.T.slots 0)
    map_add' x y := by simp [Source.liftColumn, add_smul, Finset.sum_add_distrib]
    map_smul' a x := by simp [Source.liftColumn, smul_smul] }

private def extract : Ten ℝ →L[ℝ] X 2 :=
  LinearMap.toContinuousLinearMap ((m.T.frame 0).project_linear (m.T.atPole 0)).mk'

private lemma col_lift {u : Ten ℝ} (hu : (m.P m.north).mulVec u = u) :
    (m.P m.north).mulVec (m.col (m.extract u)) = u := by
  have hc : Raw.symC (invTen (m.T.atPole 0)) ((m.T.frame 0).cov (m.T.atPole 0))
      (m.col (m.extract u) - u) = 0 := by
    rw [(Raw.symC_linear (invTen (m.T.atPole 0)) _).map_sub, sub_eq_zero]
    have hl := m.north_tt.lorenz u
    rw [hu] at hl
    rw [hl]
    exact Source.symC_liftColumn (m.valid_pose 0) m.temporal _
  have hp : m.extract (m.col (m.extract u) - u) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact Source.project_liftColumn (m.valid_pose 0) m.temporal _
  have he := Source.Frame.is_gauge (m.valid_pose 0) m.temporal hc hp
  have hs := congrArg (m.P m.north).mulVec he
  rwa [Matrix.mulVec_sub, hu, m.north_tt.kill, sub_eq_zero] at hs

-- Local CLM definitionally equal (as function) to the pulse rotation.

private def swirl (t : ℝ) : X 2 →L[ℝ] X 2 :=
  LinearMap.toContinuousLinearMap {
    toFun := Source.rot t
    map_add' x y := by ext i; fin_cases i <;> simp [Source.rot] <;> ring
    map_smul' a x := by ext i; fin_cases i <;> simp [Source.rot] <;> ring }

private lemma swirl_inv (t : ℝ) (x : X 2) : swirl t (swirl (-t) x) = x := by
  change Source.rot _ (Source.rot _ _) = _
  ext i
  fin_cases i <;> simp [Source.rot]
  · linear_combination x 0 * Real.sin_sq_add_cos_sq t
  · linear_combination x 1 * Real.sin_sq_add_cos_sq t

private def twirl :=
  (Source.exists_spin (2*m.T.v.ω*m.past Cur.n)).choose

private def beam := m.col.comp (swirl m.twirl)

private def jumps : ℕ := m.ready.odd.choose

private lemma jumps_eq : m.c.r = 2*m.jumps + 1 := m.ready.odd.choose_spec

private def lapFactor := (-(m.normal ⬝ᵥ m.normal)) ^ m.jumps

/-- Pulse polarization including limiting spin and the nonzero scalar
from the Laplacian shift and seam reconstruction. -/
private def rose : X 2 →L[ℝ] Ten ℝ := (m.lapFactor * m.mass) • m.beam

/-- Right inverse after projection to slow. -/
private def key : Ten ℝ →L[ℝ] X 2 :=
  (m.lapFactor * m.mass)⁻¹ • ((swirl (-m.twirl)).comp m.extract)

private lemma rose_key {u : Ten ℝ} (hu : (m.P m.north).mulVec u = u) :
    (m.P m.north).mulVec (m.rose (m.key u)) = u := by
  have hv : m.normal ≠ 0 := neg_ne_zero.mpr m.pole_ne
  have hs : m.lapFactor * m.mass ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr ((dotProduct_self_eq_zero.not).mpr hv)))
      m.mass_pos.ne'
  simp only [rose, key, smul_apply, ContinuousLinearMap.comp_apply]
  rw [map_smul, smul_inv_smul₀ hs, beam, ContinuousLinearMap.comp_apply, swirl_inv]
  exact m.col_lift hu

/-! ### The two test fields and high derivatives

Work with an artificial pulse `mock` in which the slot inputs and value
of metric at pole are replaced by their first order Taylor polynomials
in time. This gives unrestricted finite orders in the leading-profile
computation, but agrees exactly for the purposes of displacement and
velocity: the slices at time zero and their first time derivatives agree
on all space.
-/

private abbrev Panel := Ten ℝ × Source.Slots m.c

private def panel (t : ℝ) : m.Panel := (m.T.atPole t, m.T.slots t)

private lemma panel_diff : DifferentiableAt ℝ m.panel 0 := by
  have h : CAt 1 m.T.metric (m.pose.event 0) :=
    m.metric_reg (by rw [Source.Pose.event, Source.Pose.center, m.fwd_center]; exact m.pole_mem)
  have h' : CAt 1 (fun t => (m.T.pose t).event t) 0 := by
    have hc : CAt 1 (fun t => (m.T.pose t).center) 0 :=
      (((m.valid_pose 0).smooth_fwd focus).lower le_top).comp
        (f := fun t => (m.T.pose t, focus)) 0 ((m.pose_reg 0).prodMk contDiffAt_const)
    unfold Source.Pose.event
    est
  exact ((h.diff le_rfl).comp (f := fun t => (m.T.pose t).event t) _ (h'.diff le_rfl)).prodMk
    ((m.slots_reg 0).diff le_rfl)

section
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ℝ → P} {g : P × X 4 → E} {x : X 3}

/-- Linearize a parameter input in time. -/
private def line (f : ℝ → P) (q : X 4) :=
  (f 0 + fderiv ℝ f 0 (q 0), q)

private lemma line_here : line f (X.cons 0 x) = (f 0, X.cons 0 x) := by simp [line]

private lemma line_reg (f : ℝ → P) (q : X 4) : CAt ⊤ (line f) q := by
  unfold line CAt; fun_prop

private lemma on_line (hg : CAt ⊤ g (f 0, X.cons 0 x)) : CAt ⊤ (g ∘ line f) (X.cons 0 x) := by
  rw [← line_here] at hg
  exact hg.comp _ (line_reg f _)

private lemma line_pd (hf : DifferentiableAt ℝ f 0) (hg : CAt ⊤ g (f 0, X.cons 0 x)) (i) :
    pd i (g ∘ line f) (X.cons 0 x) = pd i (fun q => g (f (q 0), q)) (X.cons 0 x) := by
  let v := axis (X 4) i
  have id := Moves.id (X.cons 0 x) v
  have h := id.apply 0
  rw [X.cons_zero] at h
  have hr := h.trans (Moves.of_diff hf)
  have hl := (Moves.const _ _ (f 0)).add (h.trans (Moves.clm (fderiv ℝ f 0)))
  rw [map_zero, add_zero, zero_add] at hl
  have tail := Moves.of_diff (v := (fderiv ℝ f 0 (v 0), v)) (hg.diff le_top)
  exact ((hl.pair id).trans tail).velocity.trans ((hr.pair id).trans tail).velocity.symm

end

-- Aligned position and pulse, using free panel inputs.

private def pad (q : m.Panel × X 4) :=
  q.1.2.pose.back (X.tail q.2)

private def lantern (φ : Profile) (n : ℕ) (q : m.Panel × X 4) :=
  Source.cut (m.pad q) • Source.shell q.1.1 q.1.2 m.T.v φ (q.2 0 - (n:ℤ)*m.L) (m.pad q)

-- After linearizing the inputs.

private def markUp := m.pad ∘ line m.panel
private def mock (φ : Profile) (n : ℕ) := m.lantern φ n ∘ line m.panel

private lemma pad_reg (x) : CAt ⊤ m.pad (m.panel 0, X.cons 0 x) :=
  ((m.valid_pose 0).smooth_back _).comp
    (f := fun q => (q.1.2.pose, X.tail q.2)) (m.panel 0, X.cons 0 x)
    (by change CAt ⊤ _ _; unfold Source.Slots.pose; est)

private lemma markUp_reg (x) : CAt ⊤ m.markUp (X.cons 0 x) :=
  on_line (m.pad_reg x)

private lemma markUp_here (x) : m.markUp (X.cons 0 x) = m.pose.back x := by
  simp only [markUp, Function.comp_apply, line_here, pad, X.tail_cons]
  rfl

variable {φ : Profile}

private lemma lantern_reg (hφ : Source.Valid φ) (n : ℕ) (x) :
    CAt ⊤ (m.lantern φ n) (m.panel 0, X.cons 0 x) := by
  refine ((Source.cut_reg _).comp _ (m.pad_reg x)).smul ?_
  refine Source.shell_reg (p := (m.panel 0, X.cons 0 x))
    (g := fun q => q.1.1) (s := fun q => q.1.2)
    (t := fun q => q.2 0 - (n:ℤ)*m.L)
    (φ := fun _ => φ) m.temporal (m.valid_pose 0)
    m.good.source contDiffAt_fst.fst contDiffAt_fst.snd contDiffAt_const
    (((hφ.smooth _ trivial).lower le_top).comp _ contDiffAt_snd) ?_ (m.pad_reg x)
  est

private lemma mock_reg (hφ : Source.Valid φ) (n : ℕ) (x) :
    CAt ⊤ (m.mock φ n) (X.cons 0 x) :=
  on_line (m.lantern_reg hφ n x)

/-- Spacetime derivative sampled on the seam. -/
private def leaf (φ : Profile) (n : ℕ) (α : List (Fin 4)) : Probe :=
  slice (pds α (m.mock φ n)) 0

private lemma leaf_reg (hφ : Source.Valid φ) (n α) : COn ⊤ (m.leaf φ n α) univ :=
  fun x _ => cAt_slice ((m.mock_reg hφ n x).pds α le_top)

private lemma sliced (hφ : Source.Valid φ) (n) :
    m.leaf φ n [] = slice (m.T.pulse φ n) 0 ∧
    m.leaf φ n [0] = slice (pd 0 (m.T.pulse φ n)) 0 := by
  refine ⟨funext fun x => ?_, funext fun x => line_pd m.panel_diff (m.lantern_reg hφ n x) 0⟩
  change m.lantern φ n (line m.panel (X.cons 0 x)) = m.lantern φ n (m.panel _, X.cons 0 x)
  rw [line_here, X.cons_zero]

private lemma stamp (n : ℕ) (x : X 3) :
    Source.locate m.T.v ((X.cons 0 x) 0 - ((n:ℤ):ℝ)*m.L) (m.markUp (X.cons 0 x)) =
      m.locate n x := by
  rw [X.cons_zero, zero_sub, Int.cast_natCast, m.markUp_here]; rfl

private def grounds (φ : Profile) (n : ℕ) := m.locate n ⁻¹' tsupport φ

private lemma leaf_support (φ : Profile) (n α) :
    tsupport (m.leaf φ n α) ⊆ m.grounds φ n := by
  intro x hx
  change m.locate n x ∈ tsupport φ
  rw [← m.stamp]
  by_contra hm
  have hc : ContinuousAt (fun q : X 4 =>
      Source.locate m.T.v (q 0 - ((n:ℤ):ℝ)*m.L) (m.markUp q)) (X.cons 0 x) := by
    have h := (m.markUp_reg x).continuousAt
    unfold Source.locate Wedge.dil
    refine continuousAt_pi.mpr fun i =>
      ContinuousAt.mul ?_ (continuousAt_pi.mp (h.sub continuousAt_const) i)
    exact (((continuousAt_pi.mp continuousAt_id 0).sub continuousAt_const).const_mul _
      |>.rexp |>.inv₀ (Real.exp_ne_zero _)).rpow_const (.inl (by simp))
  have hz : m.mock φ n =ᶠ[𝓝 (X.cons 0 x)] (fun _ => 0) := by
    filter_upwards [hc.eventually ((isClosed_tsupport φ).isOpen_compl.mem_nhds hm)] with q hq
    change _ • Source.shell _ _ _ _ _ _ = 0
    exact smul_eq_zero.mpr (.inr (Source.shell_eq_zero hq))
  have hs : ContinuousAt (X.cons (0:ℝ)) x := (show CAt 1 _ _ by est).continuousAt
  refine (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
  filter_upwards [hs.eventually hz.eventuallyEq_nhds] with y hy
  rw [leaf, slice, pds_congr α hy]
  simp

/-! ### Listening through the lens -/

private def co := X.cons m.normalTime m.normal

private lemma co_pd (i : Fin 4) :
    pd i m.markUp (X.cons 0 m.center) 0 = m.co i := by
  rw [markUp, line_pd m.panel_diff (m.pad_reg _)]
  let v := axis (X 4) i
  have h := Moves.id (X.cons 0 m.center) v
  have h₁ := (h.apply 0).pair h.tail
  rw [X.cons_zero, X.tail_cons] at h₁
  have hd := (h₁.trans (Moves.of_diff (m.align_reg.diff le_rfl))).velocity
  refine (congrFun hd 0).trans ?_
  unfold v co
  induction i using Fin.cases with
  | zero => simp [Wave.axis_zero, m.dTime]
  | succ i =>
    rw [Wave.axis_succ, X.cons_zero, X.tail_cons, m.dSpace]
    simp [axis_pi]

private def steps (k : ℕ) (φ : Profile) := pds (List.replicate k 0) φ

private def echo (φ : Profile) (x : X 3) (k : ℕ) :=
  m.beam (steps (m.c.moments + k) φ (m.lens x))

variable {x : X 3} {y : ℋ (X 3)}

local notation "ν" => (Cur.n)

private def send (n : ℕ) := m.move 0 (m.past n)

private def weight (n k : ℕ) := m.h n ^ k / m.h n ^ Source.m m.T.v

private lemma weight_add (n k j : ℕ) :
    m.weight n (k+j) = m.h n ^ k * m.weight n j := by
  rw [weight, weight, pow_add, mul_div_assoc]

private lemma leaf_cv (hφ : Source.Valid φ)
    (hx : x ∈ m.sky) (hy : Cv y x) (w : List (Fin 4)) :
    Cv (m.weight ν w.length • m.leaf φ ν w (m.send ν y))
      ((w.map m.co).prod • m.echo φ x w.length) := by
  have ht := (Source.exists_spin (2*m.T.v.ω*m.past ν)).choose_spec
  have hp : Cv (X.cons 0 (m.send ν y)) (X.cons 0 m.center) :=
    Cv.post (m.move_cv follows_n hx hy) (show CAt 1 _ _ by est).continuousAt
  have hd : Ev (m.h ν = Wedge.depth m.T.v (((ν:ℤ):ℝ)*m.L) ((X.cons 0 (m.send ν y)) 0)) := by
    evt []
    simp only [Wedge.depth, X.cons_zero, zero_sub, Int.cast_natCast]; rfl
  have he := m.lens_cv follows_n hx hy
  have h := Source.shell_lead
    (g := fun q => (line m.panel q).1.1) (s := fun q => (line m.panel q).1.2)
    (t := fun q => q 0) (x := m.markUp)
    (b := ((ν:ℤ):ℝ)*m.L) (y := m.lens x) (θ := m.twirl)
    w m.good.source hφ hp hd (m.h_cv follows_n)
    (by simpa only [m.stamp] using! he.val)
    (by simpa only [X.cons_zero, Int.cast_natCast, zero_sub] using! ht.1)
    (by simpa only [X.cons_zero, Int.cast_natCast, zero_sub] using! ht.2)
    (by rw [line_here]; exact m.temporal)
    (by rw [line_here]; exact m.valid_pose 0)
    ((line_reg m.panel _).lower (l := w.length) le_top).fst.fst
    ((line_reg m.panel _).lower (l := w.length) le_top).fst.snd
    (by est)
    ((m.markUp_reg _).lower le_top)
  have hstep : pds (List.replicate w.length 0) (Source.data m.c φ 0) =
      steps (m.c.moments + w.length) φ := by
    rw [Nat.add_comm m.c.moments]
    rw [Source.data, ite_eq_right (by simp), Nat.sub_zero, steps, List.replicate_add, pds_append]
  simp only [m.co_pd, line_here, hstep] at h
  exact h

/-! ### Shifted data

After the Laplacian shift the displacement gradient and velocity
probes have a common scale, with leading coefficients the spatial and
temporal components of `co`, respectively.
-/

private def stem (φ : Profile) (n : ℕ) (α : List (Fin 4)) :=
  lap m.jumps (m.leaf φ n α)

private lemma stem_reg (hφ : Source.Valid φ) (n α) : COn ⊤ (m.stem φ n α) univ :=
  lap_reg _ (m.leaf_reg hφ _ _)

private lemma stem_support (φ : Profile) (n α) :
    tsupport (m.stem φ n α) ⊆ m.grounds φ n :=
  (lap_support ..).trans (m.leaf_support ..)

private lemma pd_lap {f : Probe} (hf : COn ⊤ f univ) (i j) :
    pd i (lap j f) = lap j (pd i f) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [lap, ← ih]
    funext x
    have h := lap_reg j hf x trivial
    have hd (k) : DifferentiableAt ℝ (pd k (pd k (lap j f))) x :=
      ((h.pd k le_top).pd k le_top).diff le_top
    rw [pd_sub _ (h.diff le_top) (DifferentiableAt.fun_sum (fun k _ => hd k)),
      pd_sum _ (fun k _ => hd k)]
    congr 1
    refine Finset.sum_congr rfl (fun k _ => ?_)
    exact pds_perm (u := [i, k, k]) (v := [k, k, i])
      (.trans (.swap ..) (.cons _ (.swap ..))) (h.lower le_top)

private lemma pd_stem (hφ : Source.Valid φ) (n α i) :
    pd i (m.stem φ n α) = m.stem φ n (i.succ :: α) := by
  unfold stem
  rw [pd_lap (m.leaf_reg hφ _ _)]
  congr 1
  exact funext fun z => pd_slice i (((m.mock_reg hφ n z).pds α le_top).diff le_top)

private lemma stem_cv (hφ : Source.Valid φ) (hx : x ∈ m.sky) (hy : Cv y x) (α : List (Fin 4)) :
    Cv (m.weight ν (2*m.jumps + α.length) • m.stem φ ν α (m.send ν y))
      (m.lapFactor • (α.map m.co).prod • m.echo φ x (2*m.jumps + α.length)) := by
  let g k := (α.map m.co).prod • m.echo φ x (k + α.length)
  have hl (v : List (Fin 3)) :
      Cv ((m.h ν ^ v.length * m.weight ν α.length) •
        pds v (m.leaf φ ν α) (m.send ν y)) ((v.map m.normal).prod • g v.length) := by
    have h := m.leaf_cv hφ hx hy (v.map Fin.succ ++ α)
    have he : m.co ∘ Fin.succ = m.normal := funext fun i => X.cons_succ m.normalTime m.normal i
    rw [List.length_append, List.length_map, List.map_append, List.map_map,
      he, List.prod_append, mul_smul] at h
    refine Cv.congr_ev h ?_
    evt []
    rw [weight_add, leaf, leaf, pds_slice _ ((m.mock_reg hφ ν _).pds α le_top),
      pds_append]; rfl
  simpa only [List.length_nil, List.map_nil, List.prod_nil, zero_add, mul_one, ← weight_add]
    using! lap_lead (by evt []; exact m.leaf_reg hφ _ _) (m.h_cv follows_n) _ _ _ g hl m.jumps []

private def tone (n : ℕ) := m.weight n m.c.r

private def lead (φ : Profile) (x : X 3) (k : ℕ) :=
  m.lapFactor • m.echo φ x (m.c.r+k)

private lemma stem_val (hφ : Source.Valid φ) (hx : x ∈ m.sky) (hy : Cv y x) (i) :
    Cv (m.tone ν • m.stem φ ν [i] (m.send ν y)) (m.co i • m.lead φ x 0) := by
  simp only [tone, lead, m.jumps_eq, smul_comm (m.co i) m.lapFactor]
  simpa using! m.stem_cv hφ hx hy [i]

private lemma stem_pd (hφ : Source.Valid φ) (hx : x ∈ m.sky) (hy : Cv y x) (i j) :
    Cv ((m.h ν * m.tone ν) • pd j (m.stem φ ν [i]) (m.send ν y))
      (m.co i • m.normal j • m.lead φ x 1) := by
  have hw (n) : m.h n * m.tone n = m.weight n (m.c.r+1) := by
    rw [Nat.add_comm, weight_add, pow_one]; rfl
  rw [smul_comm, ← mul_smul, lead, smul_comm _ m.lapFactor]
  simp only [hw, pd_stem _ hφ, m.jumps_eq]
  simpa [co] using! m.stem_cv hφ hx hy [j.succ, i]

/-! ### The past test

View is multiplication by the "tip" after taking the shifted first
derivatives. When listening for derivatives (lemma `whistle_pd`),
only differentiations landing on the pulse contribute in the limit.
-/

private def whistle (φ : Profile) (n : ℕ) : Probe :=
  m.view (m.stem φ n []) (m.stem φ n [0])

private lemma whistle_fine (hφ : Source.Valid φ) (n) : FineTest (m.whistle φ n) :=
  m.view_test ((m.stem_reg hφ n _).lower le_top) ((m.stem_reg hφ n _).lower le_top)

private def tip (i : Fin 4) (x : X 3) := X.cons (m.u m.L x) (m.vec m.L x) i

private lemma tip_reg (i x) : CAt 1 (m.tip i) x := by
  unfold tip; est

private lemma tip_dot : ∑ i, m.tip i m.center * m.co i = m.mass := by
  rw [← m.symbol, Fin.sum_univ_succ]
  simp only [tip, co, X.cons_zero, X.cons_succ]
  rw [add_comm, dotProduct_comm]
  rfl

private lemma whistle_eq (hφ : Source.Valid φ) (n) :
    m.whistle φ n = fun y => ∑ i, m.tip i y • m.stem φ n [i] y := by
  funext y
  rw [whistle, view, fderiv_eq_sum, add_comm, Fin.sum_univ_succ (n := 3)]
  simp only [tip, X.cons_zero, X.cons_succ, m.pd_stem hφ]
  rfl

private lemma whistle_cv (hφ : Source.Valid φ) (hx : x ∈ m.sky) (hy : Cv y x) :
    Cv (m.tone ν • m.whistle φ ν (m.send ν y)) (m.mass • m.lead φ x 0) := by
  simp only [m.whistle_eq hφ, Finset.smul_sum]
  rw [← m.tip_dot, Finset.sum_smul]
  refine tendsto_finsetSum _ fun i _ => ?_
  rw [mul_smul]
  refine Cv.congr_ev ((Cv.post (m.move_cv follows_n hx hy)
    (m.tip_reg i _).continuousAt).smul (m.stem_val hφ hx hy i)) ?_
  evt []
  exact smul_comm ..

private lemma whistle_pd (hφ : Source.Valid φ) (hx : x ∈ m.sky) (hy : Cv y x) (j) :
    Cv ((m.h ν * m.tone ν) • pd j (m.whistle φ ν) (m.send ν y))
      (m.mass • m.normal j • m.lead φ x 1) := by
  have hz : Cv (m.send ν y) m.center := m.move_cv follows_n hx hy
  have sd (n i z) := (m.stem_reg hφ n [i] z trivial).diff le_top
  have he (n z) : pd j (m.whistle φ n) z =
      ∑ i, pd j (fun w => m.tip i w • m.stem φ n [i] w) z := by
    rw [m.whistle_eq hφ]
    exact pd_sum _ (fun i _ => ((m.tip_reg i z).diff le_rfl).smul (sd ..))
  simp_rw [he, Finset.smul_sum]
  rw [← m.tip_dot, Finset.sum_smul]
  refine tendsto_finsetSum _ fun i _ => ?_
  have hav := Cv.post hz (m.tip_reg i m.center).continuousAt
  have had := Cv.post hz (((m.tip_reg i m.center).pd (l := 0) j le_rfl)).continuousAt
  have h := (((m.h_cv follows_n).mul had).smul (m.stem_val hφ hx hy i)).add
    (hav.smul (m.stem_pd hφ hx hy i j))
  rw [zero_mul, zero_smul, zero_add, smul_smul] at h
  refine Cv.congr_ev h ?_
  evt []
  rw [pd_smul _ ((m.tip_reg i _).diff le_rfl) (sd ..)]
  simp only [smul_add, smul_smul, mul_assoc]
  ac_rfl

private lemma whistle_D (hφ : Source.Valid φ) (hx : x ∈ m.sky) (hy : Cv y x) :
    Cv ((m.scale 0 (m.past ν) y * m.tone ν) • D (m.whistle φ ν) (m.send ν y))
      (m.pitch x • m.mass • m.lead φ x 1) := by
  have ha : Cv ((m.h ν * m.tone ν) • dilDer (m.whistle φ ν) (m.send ν y))
      ((m.normal ⬝ᵥ m.center) • m.mass • m.lead φ x 1) := by
    have he (n z) : dilDer (m.whistle φ n) z =
        ∑ j, z j • pd j (m.whistle φ n) z := by
      rw [dilDer_eq ((m.whistle_fine hφ n).diff z), fderiv_eq_sum]; rfl
    simp_rw [he, Finset.smul_sum]
    rw [dotProduct_comm, dotProduct, Finset.sum_smul]
    refine tendsto_finsetSum _ fun j _ => ?_
    have hz : Cv ((m.send ν y) j) (m.center j) :=
      tendsto_pi_nhds.mp (m.move_cv follows_n hx hy) j
    rw [mul_smul, smul_comm (m.normal j)]
    refine Cv.congr_ev (hz.smul (m.whistle_pd hφ hx hy j)) ?_
    evt []
    exact smul_comm ..
  have h := (m.logSlope_cv follows_n hx hy).val.smul
    (ha.add (((m.h_cv follows_n).mul_const (3/2)).smul (m.whistle_cv hφ hx hy)))
  rw [zero_mul, zero_smul, add_zero, smul_smul] at h
  refine Cv.congr_ev h ?_
  evt []
  simp only [D, smul_add, smul_smul, ← mul_assoc, div_mul_cancel₀ _ (m.hpos _).ne']
  ac_rfl

/-! ### Transport: getting the present tests -/

private lemma cancellation (n : ℕ) (x : X 3) :
    m.h n ^ m.d * (m.h n ^ (-m.μ) * halfJac (m.send n) x) * m.tone n =
    halfJac (m.send n) x := by
  rw [← mul_assoc, mul_right_comm]
  have h := m.hpos n
  have e : m.d + -m.μ + ((m.c.r:ℝ) + -Source.m m.T.v) = 0 := by
    unfold d μ Source.m
    change m.T.v.s - _ + _ + _ = _
    ring
  rw [tone, weight, div_eq_mul_inv, ← Real.rpow_natCast, ← Real.rpow_neg h.le,
    ← Real.rpow_add h, ← Real.rpow_add h, ← Real.rpow_add h, e, Real.rpow_zero, one_mul]

private lemma cv_mv {A : ℋ EndR} {A₀ : EndR} {v : ℋ (Ten ℝ)} {v₀ : Ten ℝ}
    (ha : Cv A A₀) (hv : Cv v v₀) :
    Cv (A.mulVec v) (A₀.mulVec v₀) :=
  (ha.post actL.continuous.continuousAt).clm_apply hv

private lemma carry (hx : x ∈ m.sky) (hy : Cv y x)
    {r : ℋ ℝ} {v : ℋ (Ten ℝ)} {u : Ten ℝ} (hv : Cv ((r * m.tone ν) • v) u) :
    Cv (r • halfJac (m.send ν) y • (m.U (m.past ν) 0 (m.send ν y)).mulVec v)
      (m.viewWeight x • (m.signal x).mulVec u) := by
  refine Cv.congr_ev
    ((m.viewWeight_cv follows_n hx hy).smul (cv_mv (m.signal_cv hx hy) hv)) ?_
  evt []
  rw [Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, smul_smul, smul_smul]
  conv => rhs; rw [← m.cancellation ν y]
  unfold send
  ac_rfl

private def sound (φ : Profile) (n : ℕ) := m.forth n (m.whistle φ n)

private def order := m.c.moments + m.c.r

private def receptor (φ : Profile) (x : X 3) :=
  m.viewWeight x • (m.signal x).mulVec (m.rose (φ (m.lens x)))

private lemma flower (φ : Profile) (x : X 3) (k : ℕ) :
    m.rose (steps (m.order + k) φ (m.lens x)) = m.mass • m.lead φ x k := by
  rw [rose, order, Nat.add_assoc, lead, echo, smul_smul, mul_comm m.mass, smul_apply]

private lemma sound_cv (hφ : Source.Valid φ) (hx : x ∈ m.sky) (hy : Cv y x) :
    Cv (m.sound φ ν y) (m.receptor (steps m.order φ) x) := by
  have hc := m.carry hx hy (v := m.whistle φ ν (m.send ν y)) (r := 1)
    (u := m.mass • m.lead φ x 0) (by
      simpa only [one_mul] using m.whistle_cv hφ hx hy)
  rw [receptor, ← add_zero m.order, m.flower]
  refine Cv.congr_ev hc ?_
  evt [hy.ev (eventually_ne_nhds hx.1)] with hne
  rw [one_smul, sound, forth, push, ite_eq_right hne]; rfl

private lemma sound_D (hφ : Source.Valid φ) (hx : x ∈ m.sky) (hy : Cv y x) :
    Cv (D (m.sound φ ν) y) (m.pitch x • m.receptor (pd 0 (steps m.order φ)) x) := by
  rw [receptor, show pd 0 (steps m.order φ) = steps (m.order+1) φ from rfl, m.flower]
  have hc := m.carry hx hy (m.whistle_D hφ hx hy)
  rw [Matrix.mulVec_smul, smul_comm (m.viewWeight x)] at hc
  refine Cv.congr_ev hc ?_
  evt [hy.ev (eventually_ne_nhds hx.1)] with hne
  rw [sound, forth, m.D_push _ _ (m.whistle_fine hφ ν).test, push, ite_eq_right hne]; rfl

/-! ### Killing the matched tests

`wane` is the counterpart of `carry` without the matrix gain; then
the depth factor with the gap exponent d gives actual smallness.
Hence for shifted data through first derivatives the L² error to pay
in `Reads` becomes negligible, as required for `reads_flux`.
-/

private lemma wane (hx : x ∈ m.sky) (hy : Cv y x) {v : ℋ (Ten ℝ)} {u}
    (hv : Cv (m.tone ν • v) u) :
    Cv (halfJac (m.send ν) y • v) 0 := by
  have hd : 0 < m.d := (by norm_num : (0:ℝ) < 0.4).trans m.gap.1
  have h := ((m.h_decay follows_n hd).mul (m.viewWeight_cv follows_n hx hy)).smul hv
  rw [zero_mul, zero_smul] at h
  refine Cv.congr_ev h ?_
  evt []
  rw [smul_smul]
  congr 1
  exact m.cancellation ν y

private structure Reach (φ : Profile) (K : Set (X 3)) : Prop where
  compact : IsCompact K
  sub : K ⊆ m.sky
  echo : Ev (∀ x ≠ 0, m.send ν x ∈ m.grounds φ ν → x ∈ K)
  ground : Ev (m.grounds φ ν ⊆ ball 1)

private lemma reach (hφ : Source.Valid φ) (hs : tsupport φ ⊆ m.fieldOfView) :
    ∃ K, m.Reach φ K := by
  obtain ⟨K, hc, hK, _, h⟩ := m.confine follows_n hφ.compact hs m.center_ball
  refine ⟨K, hc, hK, ?_, ?_⟩
  · evt [h]
    intro z hz hg
    rw [← m.move_inv 0 (m.past ν) hz]
    exact (h _ hg).2
  · evt [h]
    intro z hz
    exact (h _ hz).1

variable {K : Set (X 3)}

private lemma confine_test (hr : m.Reach φ K)
    {F : ℕ → Probe} {G : ℕ → Probe}
    (hf : ∀ n, tsupport (F n) ⊆ m.grounds φ n)
    (zero : ∀ n, G n 0 = 0)
    (hg : ∀ n z, z ≠ 0 → F n (m.send n z) = 0 → G n z = 0) :
    Ev (Function.support (G ν) ⊆ K) := by
  evt [hr.echo] with he
  intro z hz
  have hne : z ≠ 0 := ne_of_apply_ne (G ν) (by rw [zero]; exact hz)
  exact he _ hne (hf _ (subset_closure (mt (hg _ _ hne) hz)))

/-- Scalar half-density transport back to the present preserves L²
size; there, support stays confined and the field is uniformly small. -/
private lemma wane_size (hφ : Source.Valid φ) (hr : m.Reach φ K)
    (α : List (Fin 4)) (hα : α.length ≤ 1) : Cv (size (m.stem φ ν α)) 0 := by
  let F (n : ℕ) := m.stem φ n α
  have h (x) (hx : x ∈ m.sky) (y : ℋ (X 3)) (hy : Cv y x) :
      ∃ u, Cv (m.tone ν • F ν (m.send ν y)) u := by
    have he := ((m.h_cv follows_n).pow (1 - α.length)).smul (m.stem_cv hφ hx hy α)
    refine ⟨_, Cv.congr_ev he ?_⟩
    evt []
    rw [smul_smul, ← weight_add, show 1 - α.length + (2*m.jumps + α.length) = m.c.r by
      rw [m.jumps_eq]; omega]
    rfl
  let G (n : ℕ) : Probe := fun z =>
    if z = 0 then 0 else halfJac (m.send n) z • F n (m.send n z)
  have hs' : Ev (Function.support (G ν) ⊆ K) :=
    m.confine_test hr (F := F) (fun n => m.stem_support ..) (by simp [G])
      (fun n z hz he => by simp [G, hz, he])
  have hc := cv_size hr.compact hs' (by
    intro z hz y hy
    obtain ⟨_, hu⟩ := h z (hr.sub hz) y hy
    refine Cv.congr_ev (m.wane (hr.sub hz) hy hu) ?_
    evt [hy.ev (eventually_ne_nhds (hr.sub hz).1)] with hy'
    simp [G, hy'])
  refine hc.congr_ev ?_
  evt []
  exact m.move_size 0 (m.past ν) (fun z hz => ite_eq_right hz)

variable {W : Probe → ℂ} {f g : FVec}

private lemma flux_cv (ho : m.Obstruction W) (hw : m.Reads f g W) (hf : Flux m.T f g)
    (hφ : Source.Valid φ) (hr : m.Reach φ K) :
    Cv (W (m.sound φ ν)) 0 := by
  have hp (α) : Ev (COn ⊤ (m.leaf φ ν α) univ ∧ tsupport (m.leaf φ ν α) ⊆ ball 1) := by
    evt [hr.ground] with hg
    exact ⟨m.leaf_reg hφ _ _, (m.leaf_support ..).trans hg⟩
  refine Cv.congr_ev (x := W (m.whistle φ ν)) ?_ ?_
  · refine m.reads_flux hw hf hφ follows_n
      (by evt []; exact m.sliced hφ ν) (hp []) (hp [0]) m.jumps_eq
      (m.wane_size hφ hr [] (by simp)) ?_ (m.wane_size hφ hr [0] (by simp))
    intro i
    change Cv (size (pd i (m.stem φ ν []))) 0
    simpa only [m.pd_stem hφ] using m.wane_size hφ hr [i.succ] (by simp)
  · evt []
    exact (ho.invariant ν _ (m.whistle_fine hφ ν).test).symm

private lemma sound_support (hr : m.Reach φ K) :
    Ev (Function.support (m.sound φ ν) ⊆ K) := by
  refine m.confine_test hr (F := m.whistle φ) (fun _ => (m.view_support ..).trans
    (union_subset (m.stem_support ..) (m.stem_support ..))) (by simp [sound, forth, push]) ?_
  intro n z hz he
  unfold send at he
  simp [sound, forth, push, hz, he]

/-- The obstruction vanishes on tests matched to an axial derivative
(of order `order`) of a valid profile. -/
private lemma matched_test (ho : m.Obstruction W) (hw : m.Reads f g W) (hf : Flux m.T f g)
    (hφ : Source.Valid φ) (hs : tsupport φ ⊆ m.fieldOfView)
    {ψ : Probe} (hp : Test ψ) (ht : tsupport ψ ⊆ m.sky)
    (hv : ∀ x ∈ m.sky,
      ψ x = m.receptor (steps m.order φ) x ∧
      D ψ x = m.pitch x • m.receptor (pd 0 (steps m.order φ)) x) :
    W ψ = 0 := by
  obtain ⟨K, hr⟩ := m.reach hφ hs
  have hd : Ev (Test (m.sound φ ν)) := by
    evt []
    exact m.forth_test ν (m.whistle_fine hφ ν).test
  refine tendsto_nhds_unique (ho.toFunctional.cv hd hp ?_) (m.flux_cv ho hw hf hφ hr)
  refine cv_bound_of_uniform hd hp (hr.compact.union hp.compact) ?_
    (subset_closure.trans subset_union_right) ?_
  · evt [m.sound_support hr] with he
    exact he.trans subset_union_left
  · intro x hx y hy
    have h := union_subset hr.sub ht hx
    rw [(hv x h).1, (hv x h).2]
    exact ⟨m.sound_cv hφ h hy, m.sound_D hφ h hy⟩

/-! ## Profiles in the field of view

We transfer compactly supported profiles in the lens image to tests.
The axial derivative corresponds to the radial derivative divided by
the pitch. Work on the same class in both charts: continuous and
compactly supported with continuous axial (respectively radial)
derivative.

For smooth profiles we can release the high axial derivative required in
`matched_test`, one order at a time; then use density. Finally we exploit
full polarization rank, transferring tests back to profiles.
-/

section

variable {E : Type} [NormedAddCommGroup E] {p : X 3 → E} {s : Set (X 3)}

private structure Localized (s : Set (X 3)) (p : X 3 → E) : Prop extends CC p where
  sub : tsupport p ⊆ s

private lemma localized (hc : IsCompact K) (hs : K ⊆ s)
    (hp : Function.support p ⊆ K) (h : ∀ z ∈ s, ContinuousAt p z) :
    Localized s p := by
  have ht : tsupport p ⊆ K := closure_minimal hp hc.isClosed
  refine ⟨⟨continuous_iff_continuousAt.mpr ?_,
    hc.of_isClosed_subset (isClosed_tsupport _) ht⟩, ht.trans hs⟩
  intro z
  by_cases hz : z ∈ tsupport p
  · exact h z (hs (ht hz))
  exact continuousAt_const.congr (notMem_tsupport_iff_eventuallyEq.mp hz).symm

private lemma Localized.smul [NormedSpace ℝ E] (h : Localized s p)
    {a : X 3 → ℝ} (ha : ∀ z ∈ s, ContinuousAt a z) :
    Localized s (fun z => a z • p z) :=
  localized h.compact h.sub (fun z hz => subset_closure (fun he =>
    hz (by simp [he]))) (fun z hz => (ha z hz).smul h.cont.continuousAt)

end

local notation "e₀" => (axis (X 3) 0)

/-- Full profile class: φ and its axial derivative δ. -/
private structure Plays (φ δ : Profile) : Prop where
  val : Localized m.fieldOfView φ
  slope : Localized m.fieldOfView δ
  step (z : X 3) : HasDerivAt (fun t : ℝ => φ (z + t • e₀)) (δ z) 0

/-- Smooth profile class. -/
private structure Clean (φ : Profile) : Prop where
  reg : COn ⊤ φ univ
  compact : HasCompactSupport φ
  sub : tsupport φ ⊆ m.fieldOfView

section
open StableAttractors.Extensions
variable {m}

private lemma Clean.valid (h : m.Clean φ) : Source.Valid φ := by
  refine ⟨h.reg, h.compact, fun z hz => ?_⟩
  obtain ⟨x, hx, rfl⟩ := h.sub hz
  exact m.lens_tail_ne hx

private lemma Clean.loc (h : m.Clean φ) : Localized m.fieldOfView φ :=
  ⟨⟨continuous_iff_continuousAt.mpr (fun z => (h.reg z trivial).continuousAt), h.compact⟩, h.sub⟩

private lemma Clean.next (h : m.Clean φ) : m.Clean (pd 0 φ) := by
  have hs : tsupport (pd 0 φ) ⊆ tsupport φ := tsupport_fderiv_apply_subset ℝ _
  exact ⟨h.reg.pd 0 le_top, h.compact.of_isClosed_subset (isClosed_tsupport _) hs, hs.trans h.sub⟩

private lemma Clean.plays (h : m.Clean φ) : m.Plays φ (pd 0 φ) :=
  ⟨h.loc, h.next.loc, fun z => ((h.reg z trivial).diff le_top).along_line e₀⟩

private lemma Clean.iterate (h : m.Clean φ) (k : ℕ) : m.Clean (steps k φ) := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih.next

end

/-- Transfer a profile to a probe. -/
private def play (φ : Profile) : Probe :=
  m.sky.indicator (m.receptor φ)

private lemma play_at (hx : x ∈ m.sky) : m.play φ x = m.receptor φ x :=
  indicator_of_mem hx _

private lemma play_sub (φ q : Profile) : m.play (φ - q) = m.play φ - m.play q := by
  funext x
  by_cases hx : x ∈ m.sky
  · simp [m.play_at hx, receptor, Matrix.mulVec_sub, smul_sub]
  · simp [play, hx]

private lemma play_support (hs : tsupport φ ⊆ K) :
    Function.support (m.play φ) ⊆ m.unproject '' K := by
  intro x hx
  by_cases h : x ∈ m.sky
  · exact ⟨_, hs (subset_closure (fun he =>
      hx (by simp [m.play_at h, receptor, he]))), m.lens_left h⟩
  · exact (hx (indicator_of_notMem h _)).elim

private lemma play_loc (h : Localized m.fieldOfView φ) :
    Localized m.sky (m.play φ) := by
  refine localized (m.back_compact h.compact h.sub) (m.back_mem h.sub)
    (m.play_support subset_rfl) ?_
  intro x hx
  have hc : ContinuousAt (m.receptor φ) x :=
    (m.viewWeight_cont hx).smul ((actL.continuous.continuousAt.comp (m.signal_cont hx)).clm_apply
      ((m.rose.continuous.comp h.cont).continuousAt.comp (m.lens_reg hx).continuousAt))
  exact hc.congr (by
    filter_upwards [m.sky_open.mem_nhds hx] with _ hy using (m.play_at hy).symm)

variable {δ : Profile}

private lemma play_test (h : m.Plays φ δ) :
    Test (m.play φ) ∧ D (m.play φ) = fun z => m.pitch z • m.play δ z := by
  have hv := m.play_loc h.val
  refine test_of_scan hv.toCC (fun hz => (hv.sub hz).1 rfl)
    ((m.play_loc h.slope).smul (fun _ hz => (m.pitch_reg hz).continuousAt)).cont ?_
  intro x
  by_cases hx : x ∈ m.sky
  · let F := m.viewWeight x • ((actL (m.signal x)).comp m.rose)
    have eq : scan (m.play φ) x = F ∘ (fun t : ℝ => φ (m.lens x + (m.pitch x * t) • e₀)) := by
      funext t
      rw [scan, m.play_at (m.sky_scale hx _), receptor, m.viewWeight_scale hx,
        m.signal_scale, m.lens_scale hx, smul_smul, ← mul_assoc,
        neg_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      rfl
    have hd := (h.step (m.lens x)).scomp_of_eq (0:ℝ)
      ((hasDerivAt_id' _).const_mul (m.pitch x)) (mul_zero _).symm
    have hh := F.hasFDerivAt.comp_hasDerivAt 0 hd
    rw [mul_one, map_smul] at hh
    rw [eq, m.play_at hx]
    exact hh
  · have he : scan (m.play φ) x = fun _ => 0 := by
      funext t
      have ht : Real.exp t • x ∉ m.sky := fun ht =>
        hx (by simpa [smul_smul, ← Real.exp_add] using m.sky_scale ht (-t))
      simp [scan, play, ht]
    rw [he, play, indicator_of_notMem hx, smul_zero]
    exact hasDerivAt_const _ _

/-! ### Translation and derivative peeling

If W kills axial derivatives of order k+1, its value on those of order
k is invariant under axial translations. Choose translations with
disjoint supports and uniformly bounded norm for their playback (in
fact equal norms, by changing variables to lens coordinates, then using
that all other factors are axially constant). With the bound on W this
forces the value to vanish; cf. `Functional.of_disjoint`. -/

private def scroll (a : ℝ) (φ : Profile) : Profile :=
  fun z => φ (z + a • e₀)

private lemma pd_scroll (a : ℝ) (φ : Profile) : pd 0 (scroll a φ) = scroll a (pd 0 φ) :=
  pd_comp_add_right 0 _ _

private lemma scroll_support {a : ℝ} {z} (hz : z ∈ tsupport (scroll a φ)) :
    z + a • e₀ ∈ tsupport φ := by
  refine closure_minimal (t := (fun z => z + a • e₀) ⁻¹' tsupport φ)
    (fun _ hz => subset_closure hz) ((isClosed_tsupport _).preimage (by fun_prop)) hz

private lemma clean_scroll (a : ℝ) (h : m.Clean φ) : m.Clean (scroll a φ) := by
  refine ⟨fun z _ => (h.reg _ trivial).comp _ (contDiffAt_id.add contDiffAt_const), ?_, ?_⟩
  · refine (h.compact.image (f := fun z => z - a • e₀) (by fun_prop)).of_isClosed_subset
      (isClosed_tsupport _) ?_
    exact fun _ hz => ⟨_, scroll_support hz, add_sub_cancel_right ..⟩
  · intro z hz
    simpa using m.field_translate (h.sub (scroll_support hz)) (-a)

private lemma steps_scroll (a : ℝ) (φ : Profile) (k : ℕ) :
    steps k (scroll a φ) = scroll a (steps k φ) :=
  pds_comp_add_right (List.replicate k 0) _ _

private lemma differences (h : m.Clean φ) (k : ℕ) (a : ℝ) :
    ∃ q, m.Clean q ∧ steps (k+1) q = scroll a (steps k φ) - steps k φ := by
  obtain ⟨q, hr, hc, hs, hp⟩ := axial_primitive h.reg h.compact h.sub
    (fun _ hz => m.field_translate hz) a
  refine ⟨q, ⟨hr, hc, hs⟩, ?_⟩
  have e : pd 0 q = scroll a φ - φ := funext hp
  have hd : steps (k+1) q = steps k (pd 0 q) := by
    rw [steps, List.replicate_add, pds_append]
    rfl
  rw [hd, e, ← steps_scroll]
  exact funext fun z => pds_sub _
    (((m.clean_scroll a h).reg z trivial).lower le_top)
    ((h.reg z trivial).lower le_top)

private lemma play_tsupport (h : m.Clean φ) (hx : x ∈ tsupport (m.play φ)) :
    m.lens x ∈ tsupport φ := by
  obtain ⟨z, hz, rfl⟩ := closure_minimal (m.play_support subset_rfl)
    (m.back_compact h.compact h.sub).isClosed hx
  obtain ⟨y, hy, rfl⟩ := h.sub hz
  rwa [m.lens_left hy]

private lemma separate (h : m.Clean φ) :
    ∃ a : ℕ → ℝ, ∀ i j, i ≠ j →
      Disjoint (tsupport (m.play (scroll (a i) φ))) (tsupport (m.play (scroll (a j) φ))) := by
  obtain ⟨B, hB⟩ := (h.compact.image (continuous_apply 0)).isBounded.exists_pos_norm_le
  refine ⟨fun i => i * (3*B), fun i j hne => ?_⟩
  wlog hij : i < j generalizing i j
  · exact (this j i hne.symm (by omega)).symm
  have hij' : (i:ℝ)+1 ≤ j := by exact_mod_cast hij
  refine disjoint_left.mpr (fun x hi hj => ?_)
  have hb (n : ℕ) (hn : x ∈ tsupport (m.play (scroll (n*(3*B)) φ))) :
      |m.lens x 0 + n*(3*B)| ≤ B := by
    have := scroll_support (m.play_tsupport (m.clean_scroll _ h) hn)
    simpa using hB.2 _ ⟨_, this, rfl⟩
  linarith only [mul_le_mul_of_nonneg_right hij' hB.1.le, hB.1,
    (abs_le.mp (hb i hi)).1, (abs_le.mp (hb j hj)).2]

open MeasureTheory

/-- Sizes can be computed in the field of view itself,
translating the axial coordinate by any constant. -/
private lemma size_field (a : ℝ) (F G : Probe)
    (hon : ∀ x ∈ m.sky, F x = halfJac m.lens x • G (m.lens x + a • e₀))
    (hoff : ∀ x ∉ m.sky, F x = 0) :
    size F = Real.sqrt (∫ z in m.fieldOfView, ‖G z‖ ^ 2) := by
  let L := fun x => m.lens x + a • e₀
  have hi : InjOn L m.sky :=
    fun _ hx _ hy he => m.lens_inj hx hy (add_right_cancel he)
  have him : L '' m.sky = m.fieldOfView := by
    apply subset_antisymm
    · exact image_subset_iff.mpr (fun _ hx => m.field_translate (m.lens_mem hx) a)
    · intro z hz
      obtain ⟨x, hx, e⟩ := m.field_translate hz (-a)
      exact ⟨x, hx, by simp [L, e]⟩
  have hm := m.sky_open.measurableSet
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume hm
    (fun _ hx => (((m.lens_reg hx).diff le_rfl).hasFDerivAt.add_const _).hasFDerivWithinAt)
    hi (fun z => ‖G z‖ ^ 2)
  rw [← him, h]
  unfold size
  congr 1
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => by simp [hoff x hx])]
  refine setIntegral_congr_fun hm (fun x hx => ?_)
  rw [hon x hx, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, halfJac,
    Real.sq_sqrt (abs_nonneg _), smul_eq_mul]

private def fieldProbe (φ : Profile) : Probe :=
  fun z => (halfJac m.pose.back m.center)⁻¹ •
    (m.signal (m.unproject z)).mulVec (m.rose (φ z))

private lemma back_scroll (hx : x ∈ m.sky) (a : ℝ) :
    m.unproject (m.lens x + a • e₀) = Real.exp (a/m.pitch x) • x := by
  rw [← m.lens_translate hx a, m.lens_left (m.sky_scale hx _)]

private lemma play_field (a : ℝ) (φ : Profile) (hx : x ∈ m.sky) :
    m.play (scroll a φ) x = halfJac m.lens x • m.fieldProbe φ (m.lens x + a • e₀) := by
  rw [m.play_at hx, receptor, viewWeight, div_eq_mul_inv, fieldProbe, smul_smul,
    m.back_scroll hx, m.signal_scale]; rfl

private lemma bound_scroll (h : m.Clean φ) :
    ∃ B, ∀ a, bound (m.play (scroll a φ)) = B := by
  let G := fun z => m.pitch (m.unproject z) • m.fieldProbe (pd 0 φ) z
  refine ⟨_, fun a => congrArg₂ (· + ·) (m.size_field a _ (m.fieldProbe φ)
    (fun _ => m.play_field a φ)
    (fun _ hx => indicator_of_notMem hx _)) (m.size_field a _ G ?_ ?_)⟩
  · rw [(m.play_test (m.clean_scroll a h).plays).2, pd_scroll]
    intro x hx
    dsimp only
    rw [m.play_field _ _ hx, smul_comm]
    simp only [G, m.back_scroll hx, m.pitch_scale]
  · rw [(m.play_test (m.clean_scroll a h).plays).2]
    intro x hx; simp [play, hx]

private lemma kill_orders (ho : m.Obstruction W) (hw : m.Reads f g W) (hf : Flux m.T f g)
    (k : ℕ) (hk : k ≤ m.order) :
    ∀ φ, m.Clean φ → W (m.play (steps k φ)) = 0 := by
  induction hk using Nat.decreasingInduction with
  | self =>
    intro φ h
    have hn := (h.iterate m.order).plays
    refine m.matched_test ho hw hf h.valid h.sub (m.play_test hn).1
      (m.play_loc hn.val).sub ?_
    rw [(m.play_test hn).2]
    intro x hx
    simp only [m.play_at hx, and_self]
  | @of_succ k _ ih =>
    intro φ h
    have hr := h.iterate k
    obtain ⟨a, ha⟩ := m.separate hr
    obtain ⟨_, hb⟩ := m.bound_scroll hr
    have ht := fun i => (m.play_test (m.clean_scroll (a i) hr).plays).1
    refine ho.toFunctional.of_disjoint ht ha (fun i => (hb (a i)).le) ?_
    intro i
    obtain ⟨q, hq, e⟩ := m.differences h k (a i)
    have hv := ih q hq
    rwa [e, m.play_sub, ho.toFunctional.sub (ht i) (m.play_test hr.plays).1,
      sub_eq_zero] at hv

/-! ### To the full test class -/

private lemma play_cv {q : ℋ Profile} (h : Continuous φ)
    (hx : x ∈ m.sky) (hy : Cv y x)
    (hq : Ev (∀ z, ‖q z - φ z‖ ≤ m.h ν)) :
    Cv (m.play q y) (m.play φ x) := by
  have hz := hy.post (m.lens_reg hx).continuousAt
  have ht : Cv (q (m.lens y)) (φ (m.lens x)) := by
    refine (hz.post h.continuousAt).congr_dist ?_
    refine squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) ?_
      (m.h_cv follows_n)
    change Ev (dist (φ (m.lens y)) (q (m.lens y)) ≤ m.h ν)
    evt [hq]
    rw [dist_comm, dist_eq_norm]
    exact hq _
  rw [m.play_at hx]
  refine Cv.congr_ev ((hy.post (m.viewWeight_cont hx)).smul
    (cv_mv (hy.post (m.signal_cont hx)) (ht.post m.rose.continuous.continuousAt))) ?_
  evt [hy.ev (m.sky_open.mem_nhds hx)] with hy'
  exact (m.play_at hy').symm

private lemma silence (ho : m.Obstruction W) (hw : m.Reads f g W) (hf : Flux m.T f g)
    (h : m.Plays φ δ) :
    W (m.play φ) = 0 := by
  obtain ⟨K, hc, hs, hK, hp⟩ := axial_approx m.field_open h.val.toCC h.val.sub
    h.slope.cont h.step
  choose q hq hs' hd using fun n => hp _ (m.hpos n)
  have clean (n) : m.Clean (q n) :=
    ⟨hq n, hc.of_isClosed_subset (isClosed_tsupport _) (hs' n), (hs' n).trans hK⟩
  have ht : Ev (Test (m.play (q ν))) := by
    evt []; exact (m.play_test (clean ν).plays).1
  have hv : Cv (W (m.play (q ν))) 0 := by
    refine cv_const.congr_ev ?_
    evt []
    exact (m.kill_orders ho hw hf 0 (Nat.zero_le _) _ (clean ν)).symm
  have hall := (m.play_test h).1
  refine tendsto_nhds_unique (ho.toFunctional.cv ht hall ?_) hv
  refine cv_bound_of_uniform ht hall (m.back_compact hc hK)
    (by evt []; exact m.play_support (hs' ν)) (m.play_support hs) ?_
  intro x hx y hy
  have hx' := m.back_mem hK hx
  refine ⟨m.play_cv h.val.cont hx' hy (by evt []; exact fun z => (hd _ z).1), ?_⟩
  rw [(m.play_test h).2]
  have hp' := m.play_cv (q := pd 0 (q ν)) h.slope.cont hx' hy
    (by evt []; exact fun z => (hd _ z).2)
  refine Cv.congr_ev ((hy.post (m.pitch_reg hx').continuousAt).smul hp') ?_
  evt []
  rw [(m.play_test (clean ν).plays).2]

/-- Convert a test back to a profile. Only needs to work modulo fast,
so we can first project onto slow as part of `transmit`. -/
private def write (ψ : Probe) : Profile := m.fieldOfView.indicator fun z =>
  let x := m.unproject z
  (m.viewWeight x)⁻¹ • m.key ((m.transmit x).mulVec (ψ x))

private def writeSlope (ψ : Probe) : Profile := fun z =>
  (m.pitch (m.unproject z))⁻¹ • m.write (D ψ) z

variable {ψ : Probe}

private lemma write_lens (hx : x ∈ m.sky) (ψ : Probe) :
    m.write ψ (m.lens x) = (m.viewWeight x)⁻¹ • m.key ((m.transmit x).mulVec (ψ x)) := by
  simp [write, m.lens_mem hx, m.lens_left hx]

private lemma write_loc (h : CC ψ) (hs : tsupport ψ ⊆ m.sky) :
    Localized m.fieldOfView (m.write ψ) := by
  refine localized (h.compact.image_of_continuousOn (f := m.lens)
    (fun _ hx => (m.lens_reg (hs hx)).continuousAt.continuousWithinAt))
    (image_mono hs) ?_ ?_
  · intro z hz
    by_cases he : z ∈ m.fieldOfView
    · obtain ⟨x, hx, rfl⟩ := he
      exact ⟨x, subset_closure (fun h => hz (by simp [m.write_lens hx, h])), rfl⟩
    · exact (hz (indicator_of_notMem he _)).elim
  intro z hz
  have hx := m.unproject_mem hz
  refine ContinuousAt.congr ((((m.viewWeight_cont hx).inv₀ (m.viewWeight_pos hx).ne').smul
    (m.key.continuous.continuousAt.comp ((actL.continuous.continuousAt.comp
      (m.transmit_cont hx)).clm_apply h.cont.continuousAt))).comp (m.unproject_cont hz)) ?_
  filter_upwards [m.field_open.mem_nhds hz] with y hy
  exact (indicator_of_mem hy _).symm

private lemma write_plays (h : Test ψ) (hs : tsupport ψ ⊆ m.sky) :
    m.Plays (m.write ψ) (m.writeSlope ψ) := by
  have hd := m.write_loc h.ccD ((closure_minimal (D_support ψ)
    (isClosed_tsupport _)).trans hs)
  refine ⟨m.write_loc h.cc hs, hd.smul (fun z hz =>
    ((m.pitch_reg (m.unproject_mem hz)).continuousAt.comp (m.unproject_cont hz)).inv₀
      (m.pitch_ne (m.unproject_mem hz))), ?_⟩
  intro z
  by_cases hz : z ∈ m.fieldOfView
  · obtain ⟨x, hx, rfl⟩ := hz
    let F := (m.viewWeight x)⁻¹ • m.key.comp (actL (m.transmit x))
    have eq : (fun t : ℝ => m.write ψ (m.lens x + t • e₀)) =
        (F ∘ scan ψ x) ∘ (fun t => t/m.pitch x) := by
      funext t
      rw [← m.lens_translate hx, m.write_lens (m.sky_scale hx _),
        m.viewWeight_scale hx, m.transmit_scale, mul_inv_rev, neg_mul, Real.exp_neg, inv_inv,
        Function.comp_apply, Function.comp_apply, scan, map_smul, mul_comm, mul_smul]
      rfl
    rw [eq, writeSlope, m.lens_left hx, m.write_lens hx]
    have hp := F.hasFDerivAt.comp_hasDerivAt 0 (h.has x)
    have hi := (hasDerivAt_id' (0:ℝ)).div_const (m.pitch x)
    rw [one_div] at hi
    exact hp.scomp_of_eq _ hi (zero_div _).symm
  · have he : (fun t : ℝ => m.write ψ (z + t • e₀)) = fun _ => 0 := by
      funext t
      exact indicator_of_notMem
        (fun h => hz (by simpa using m.field_translate h (-t))) _
    rw [he, writeSlope, write, indicator_of_notMem hz, smul_zero]
    exact hasDerivAt_const _ _

private lemma play_write (hs : tsupport ψ ⊆ m.sky) :
    m.proj (m.play (m.write ψ)) = m.proj ψ := by
  funext x
  by_cases hx : x ∈ m.sky
  · have hv := m.rose_key (u := (m.transmit x).mulVec (ψ x)) (by
      rw [Matrix.mulVec_mulVec, m.proj_transmit hx])
    rw [proj, proj, m.play_at hx, receptor, m.write_lens hx,
      map_smul, Matrix.mulVec_smul (m.signal x), smul_inv_smul₀ (m.viewWeight_pos hx).ne',
      Matrix.mulVec_mulVec, m.proj_signal hx, ← Matrix.mulVec_mulVec, hv,
      Matrix.mulVec_mulVec, m.signal_right hx]
  · have he : ψ x = 0 :=
      by_contra fun h => hx (hs (subset_closure h))
    simp [proj, play, hx, he]

end

-- end internal

/-- Under vanishing incoming-pulse flux,
the invariant obstruction from seam data is zero. -/
public theorem vanishing {f h : FVec} {W}
    (ho : m.Obstruction W) (hr : m.Reads f h W)
    (hf : Flux m.T f h) :
    ∀ ψ, Test ψ → W ψ = 0 := /-impl-/ by
  refine ho.toFunctional.cut ((finite_singleton m.north).insert (m.south.ang 0)) ?_
  intro ψ ht hs
  have hk : tsupport ψ ⊆ m.sky := by
    intro x hx
    refine ⟨ne_of_mem_of_not_mem hx ht.off, ?_⟩
    simpa using hs x hx
  have hp := m.write_plays ht hk
  rw [← ho.slow _ ht, ← m.play_write hk, ho.slow _ (m.play_test hp).1]
  exact m.silence ho hr hf hp

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Crossing.Lab
