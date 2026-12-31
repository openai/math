module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Waves.Focus.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignRayDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Auction.Price
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# Solving transport on an open set

A regular situation with prescribed starting slice, and local estimates
(no rates at the boundary). Our estimates use the open set's standard
points and their monads. All operations are retarded in the sense that
a point depends only on the ray from the slice to it. We also keep track
of *exact* support and periodicity. This applies equally to a region
in spacetime or (with extra parameters) a region of the WKB integrand.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Waves.Focus

set_option genSizeOf false
set_option genInjectivity false
set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra.Extensions
open scoped Extensions.Matrix Ultra.Auction Ultra.Grow

open Set Filter WJ Ultra
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open MeasureTheory Micro

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-! ## Halo conventions -/

/-- Points near a standard point of U. -/
def InRegion {X : Type*} [TopologicalSpace X] (U : Set X) (z : Hy X) :=
  ∃ x ∈ U, Near (𝓝 x) z

section
variable {X : Type*} [TopologicalSpace X] {U V : Set X} {z : Hy X}

lemma InRegion.mem (h : InRegion U z) (ho : IsOpen U) : Ev (z ∈ U) := by
  obtain ⟨x, hx, h⟩ := h
  exact h.ev (ho.mem_nhds hx)

lemma InRegion.mono (h : InRegion U z) (sub : U ⊆ V) : InRegion V z :=
  h.imp fun _ h => ⟨sub h.1, h.2⟩

lemma InRegion.germ [FirstCountableTopology X] (hz : InRegion U z) {p : Hy (X → Prop)}
    (hp : ∀ y : Hy X, InRegion U y → Ev (p y)) : Ev (∀ᶠ y in 𝓝 z, p y) := by
  obtain ⟨x, hx, h⟩ := hz
  obtain ⟨s, hs, he⟩ := exists_set_of_near p (fun y hy => hp y ⟨x, hx, hy⟩)
  filter_upwards [he, h.ev (eventually_eventually_nhds.mpr hs)] with i he hy
  exact hy.mono he

end

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Local jet estimate on a region at fixed order. -/
def Slow (U : Set X) (n : ℕ) (B : Hy ℝ) (f : Hy (X → F)) :=
  ∀ z : Hy X, InRegion U z → JetAt .base n B f z

namespace Slow

variable {U : Set X} {f g : Hy (X → F)} {B B' : Hy ℝ} {m n : ℕ}

lemma weaken (h : Slow U n B f) (hle : m ≤ n) : Slow U m B f :=
  fun z hz => (h z hz).of_le (.of_forall hle)

lemma mono (h : Slow U n B f) (hle : B ≲ B') : Slow U n B' f :=
  fun z hz => (h z hz).mono (by ugrow [hle])

lemma congr (h : Slow U n B f) (he : ∀ z : Hy X, InRegion U z → Ev (g z = f z)) :
    Slow U n B g :=
  fun z hz => (h z hz).congr (hz.germ he)

lemma add (hf : Slow U n B f) (hg : Slow U n B g) : Slow U n B (f+g) :=
  fun z hz => (hf z hz).add (hg z hz)

lemma neg (hf : Slow U n B f) : Slow U n B (-f) :=
  fun z hz => (hf z hz).neg

lemma sub (hf : Slow U n B f) (hg : Slow U n B g) : Slow U n B (f-g) :=
  fun z hz => (hf z hz).sub (hg z hz)

lemma zero : Slow U n B (fun _ => (0:F)) := fun _ _ => .zero

lemma cd (hf : Slow U n B f) {z : Hy X} (hz : InRegion U z) : Ev (ContDiffAt ℝ n f z) :=
  (hf z hz).cd

lemma cont (hf : Slow U n B f) {z : Hy X} (hz : InRegion U z) : Ev (ContinuousAt f z) :=
  (hf.cd hz).mono fun hc => hc.continuousAt

lemma diff (hf : Slow U n B f) {z : Hy X} (hz : InRegion U z) (hn : 1 ≤ n) :
    Ev (DifferentiableAt ℝ f z) :=
  (hf.cd hz).mono fun hc => hc.differentiableAt (by exact_mod_cast (show n ≠ 0 by omega))

lemma of_cd {f : X → F} (hc : ∀ x ∈ U, ContDiffAt ℝ n f x) : Slow U n 1 f :=
  fun _ ⟨x, hx, h⟩ => JetAt.of_near (hc x hx) h

lemma iff_local : Slow U n B f ↔ LocalJet U n B f :=
  ⟨fun h x hx z hz => h z ⟨x, hx, hz⟩, fun h z ⟨x, hx, hz⟩ => h x hx z hz⟩

end Slow

/-! ## Transport geometry -/

variable {ι : Type}

structure Current (X ι : Type) where
  U : Set X
  age : X → ℝ
  vel : X → X
  rate : X → Matrix ι ι ℝ
  track : X → ℝ → X

namespace Current

open Matrix

variable [Fintype ι] (c : Current X ι)

structure Live (n : ℕ) : Prop where
  order : 1 ≤ n
  open' : IsOpen c.U
  age (x) : x ∈ c.U → ContDiffAt ℝ n c.age x
  vel (x) : x ∈ c.U → ContDiffAt ℝ n c.vel x
  rate (x) : x ∈ c.U → ContDiffAt ℝ n c.rate x
  speed (x) : x ∈ c.U → fderiv ℝ c.age x (c.vel x) = 1
  here (x) : x ∈ c.U → c.track x (c.age x) = x
  back (x) : x ∈ c.U → ∀ t ∈ uIcc 0 (c.age x), c.track x t ∈ c.U ∧
    HasDerivWithinAt (c.track x) (c.vel (c.track x t)) (uIcc 0 (c.age x)) t

def O := ode (univ ×ˢ c.U) (fun z => c.vel z.2)
def life (x) := c.O.life (c.age x) x
def ray (x) := c.O.flow (c.age x) x

variable [DecidableEq ι]

/-- Homogeneous transport frame. -/
def frame (x) := ampAlong (c.rate ∘ c.ray x) 0 (c.age x)
def invFrame (x) := ampAlong (c.rate ∘ c.ray x) (c.age x) 0

namespace Live

section

omit [DecidableEq ι]

variable {c} [CompleteSpace X] {n : ℕ} (h : c.Live n) {x : X} {t u : ℝ}
include h

omit [CompleteSpace X] in
lemma one : (1:ℕ∞ω) ≤ n := by exact_mod_cast h.order

omit [CompleteSpace X] in
lemma nz : (n:ℕ∞ω) ≠ 0 := (zero_lt_one.trans_le h.one).ne'

lemma good : c.O.Good :=
  ode_good_of_contDiffOn (isOpen_univ.prod h.open')
    fun z hz => ((h.vel _ hz.2).of_le h.one |>.comp z contDiffAt_snd).contDiffWithinAt

omit [CompleteSpace X] in
lemma sol (hx : x ∈ c.U) : c.O.Sol (c.track x) (uIcc 0 (c.age x)) :=
  fun t ht => ⟨⟨trivial, (h.back x hx t ht).1⟩, (h.back x hx t ht).2⟩

lemma start (hx : x ∈ c.U) : 0 ∈ c.life x := by
  have g := h.good.lives_of_sol isPreconnected_uIcc (h.sol hx) right_mem_uIcc left_mem_uIcc
  rw [h.here x hx] at g
  exact g

lemma segment (hx : x ∈ c.U) : uIcc 0 (c.age x) ⊆ c.life x := by
  rw [uIcc_comm]
  exact h.good.uIcc_life (h.start hx)

lemma matches_track (hx : x ∈ c.U) (ht : t ∈ uIcc 0 (c.age x)) :
    c.ray x t = c.track x t := by
  have e := h.good.eq_of_sol isPreconnected_uIcc (h.sol hx) right_mem_uIcc ht
  rw [h.here x hx] at e
  exact e

lemma here_life (hx : x ∈ c.U) : c.age x ∈ c.life x :=
  h.segment hx right_mem_uIcc

lemma mem (ht : t ∈ c.life x) : c.ray x t ∈ c.U :=
  (h.good.finish ht).2

lemma deriv (ht : t ∈ c.life x) : HasDerivAt (c.ray x) (c.vel (c.ray x t)) t :=
  h.good.hasDerivAt ht

lemma cd (ht : t ∈ c.life x) : ContDiffAt ℝ n (Function.uncurry c.ray) (x, t) := by
  refine ContDiffAt.comp (g := c.O.flowMap) (f := fun p : X × ℝ => (c.age p.1, p.1, p.2)) (x, t)
    (h.good.contDiffAt_flowMap ht h.one (by simp) ?_) ?_
  · exact fun u hu => (h.vel _ (h.mem (h.good.uIcc_life ht hu))).comp (f := Prod.snd) (u, _) contDiffAt_snd
  · exact ((h.age _ (h.good.start ht).2).comp (f := Prod.fst) (x, t) contDiffAt_fst).prodMk
      (contDiffAt_fst.prodMk contDiffAt_snd)

lemma conn (x) : IsPreconnected (c.life x) := h.good.isPreconnected_life _ _
lemma op (x) : IsOpen (c.life x) := h.good.isOpen_life _ _

lemma ray_age (ht : t ∈ c.life x) : c.age (c.ray x t) = t := by
  have hd : ∀ u ∈ c.life x, HasDerivAt (fun u => c.age (c.ray x u) - u) 0 u := by
    intro u hu
    have da := ((h.age _ (h.mem hu)).differentiableAt h.nz).hasFDerivAt.comp_hasDerivAt u
      (h.deriv hu)
    rw [h.speed _ (h.mem hu)] at da
    simpa using! da.sub (hasDerivAt_id u)
  have e := (h.op x).is_const_of_deriv_eq_zero (h.conn x)
    (fun u hu => (hd u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => (hd u hu).deriv) ht (h.here_life (h.good.start ht).2)
  simpa [ray, sub_eq_zero, Evolution.flow_self] using e

lemma continue_ray (ht : t ∈ c.life x) (hu : u ∈ c.life x) :
    c.ray (c.ray x t) u = c.ray x u := by
  rw [ray, h.ray_age ht]
  exact h.good.flow_flow ht hu

lemma along : ContinuousOn (c.rate ∘ c.ray x) (c.life x) :=
  fun _ ht => ((h.rate _ (h.mem ht)).continuousAt.comp (h.deriv ht).continuousAt).continuousWithinAt

lemma along_cd (ht : t ∈ c.life x) :
    ContDiffAt ℝ n (Function.uncurry (fun x => c.rate ∘ c.ray x)) (x, t) :=
  (h.rate _ (h.mem ht)).comp (f := Function.uncurry c.ray) (x, t) (h.cd ht)

end

variable {c} [CompleteSpace X] {n : ℕ} (h : c.Live n) {x : X} {t : ℝ}
include h

lemma cd_frame (hx : x ∈ c.U) : ContDiffAt ℝ n c.frame x :=
  contDiffAt_ampAlong h.one (by simp) contDiffAt_const (h.age _ hx)
    fun t ht => h.along_cd (h.segment hx ht)

lemma cd_inv (hx : x ∈ c.U) : ContDiffAt ℝ n c.invFrame x :=
  contDiffAt_ampAlong h.one (by simp) (h.age _ hx) contDiffAt_const
    fun t ht => h.along_cd (h.segment hx (uIcc_comm (c.age x) 0 ▸ ht))

lemma mul_inv (hx : x ∈ c.U) : c.frame x * c.invFrame x = 1 :=
  (ampAlong_cocycle (h.conn x) h.along (h.here_life hx) (h.start hx) (h.here_life hx)).trans
    (ampAlong_self _ _)

lemma frame_eq (ht : t ∈ c.life x) :
    c.frame (c.ray x t) = ampAlong (c.rate ∘ c.ray x) 0 t := by
  rw [frame, h.ray_age ht]
  exact (ampAlong_congr (h.conn x) h.along
    (fun u hu => congrArg c.rate (h.continue_ray ht hu).symm)
    (h.start (h.good.start ht).2) ht).symm

lemma frame_deriv (ht : t ∈ c.life x) :
    HasDerivAt (fun u => c.frame (c.ray x u)) (c.rate (c.ray x t) * c.frame (c.ray x t)) t := by
  rw [h.frame_eq ht]
  have hd := (ampAlong_hasDerivWithinAt (h.conn x) h.along
    (h.start (h.good.start ht).2) ht).hasDerivAt ((h.op x).mem_nhds ht)
  exact hd.congr_of_eventuallyEq (Eventually.mono ((h.op x).mem_nhds ht) fun _ hu => h.frame_eq hu)

end Live

/-! ## Solving -/

abbrev SectionC (X ι : Type) := X → ι → ℂ

def up : Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => M.map Complex.ofReal
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }

@[simp] lemma up_one : up (1 : Matrix ι ι ℝ) = 1 :=
  map_one (Complex.ofRealHom.mapMatrix (m := ι))

omit [DecidableEq ι] in
lemma up_mul (A B : Matrix ι ι ℝ) : up (A*B) = up A * up B :=
  Matrix.ext (Complex.ofRealHom.map_matrix_mul A B)

def red (f : SectionC X ι) (z : X) := up (c.invFrame z) *ᵥ f z

def reduceSol (g f : SectionC X ι) (x : X) :=
  g (c.ray x 0) + ∫ t in (0:ℝ)..c.age x, c.red f (c.ray x t)

def solve (g f : SectionC X ι) (x : X) :=
  up (c.frame x) *ᵥ c.reduceSol g f x

def T (a : SectionC X ι) (x : X) :=
  fderiv ℝ a x (c.vel x) - up (c.rate x) *ᵥ a x

lemma solve_zero_source (g : SectionC X ι) (x : X) :
    c.solve g 0 x = up (c.frame x) *ᵥ g (c.ray x 0) := by
  simp [solve, reduceSol, red]

omit [Fintype ι] [DecidableEq ι] in
@[simp] lemma ray_here (x : X) : c.ray x (c.age x) = x := Evolution.flow_self ..

lemma seed (g f : SectionC X ι) (x : X) (hx : c.age x = 0) :
    c.solve g f x = g x := by
  have hr := c.ray_here x
  rw [hx] at hr
  simp [solve, reduceSol, frame, hx, hr, ampAlong_self]

lemma solve_mute (g f : SectionC X ι) (x : X) (hg : g (c.ray x 0) = 0)
    (hf : ∀ t ∈ uIcc 0 (c.age x), f (c.ray x t) = 0) :
    c.solve g f x = 0 := by
  rw [solve, reduceSol, hg, zero_add, intervalIntegral.integral_congr
    (g := fun _ => 0), intervalIntegral.integral_zero, mulVec_zero]
  intro t ht
  simp [red, hf _ ht]

private lemma ftc [CompleteSpace F] (a : ℝ) (p : ℝ → F) (b : F)
    (hc : ∀ u ∈ uIcc 0 a, ∀ᶠ t in 𝓝 u, ContinuousAt p t)
    (f : ℝ → F) (he : f =ᶠ[𝓝 a] fun t => b + ∫ u in (0:ℝ)..t, p u) :
    HasDerivAt f (p a) a := by
  obtain ⟨s, hs, ho, hm⟩ := mem_nhds_iff.mp (hc a right_mem_uIcc)
  have hon : ContinuousOn p s := fun _ ht => (hs ht).continuousWithinAt
  have hj : ContinuousOn p (uIcc 0 a) := fun _ ht => (hc _ ht).self_of_nhds.continuousWithinAt
  have hd := intervalIntegral.integral_hasDerivAt_right hj.intervalIntegrable
    (hon.stronglyMeasurableAtFilter ho _ hm) (hc a right_mem_uIcc).self_of_nhds
  exact (hd.const_add b).congr_of_eventuallyEq he

namespace Live
open Micro.Extensions

variable {c} [CompleteSpace X] {n : ℕ} (h : c.Live n)
include h

lemma reduce_along {x : X} (hx : x ∈ c.U) {t} (ht : t ∈ c.life x) (g f : SectionC X ι) :
    c.reduceSol g f (c.ray x t) = g (c.ray x 0) +
      ∫ u in (0:ℝ)..t, c.red f (c.ray x u) := by
  rw [reduceSol, h.ray_age ht, h.continue_ray ht (h.start hx)]
  congr 1
  exact intervalIntegral.integral_congr fun u hu =>
    congrArg _ (h.continue_ray ht ((h.conn x).ordConnected.uIcc_subset (h.start hx) ht hu))

lemma reduce_deriv {x : X} (hx : x ∈ c.U) (g f : SectionC X ι)
    (hf : ∀ t ∈ uIcc 0 (c.age x),
      ∀ᶠ z in 𝓝 (c.ray x t), ContinuousAt (c.red f) z) :
    HasDerivAt (fun t => c.reduceSol g f (c.ray x t)) (c.red f x) (c.age x) := by
  have ev := (h.op x).mem_nhds (h.here_life hx)
  suffices HasDerivAt (fun t => c.reduceSol g f (c.ray x t)) (c.red f (c.ray x (c.age x))) (c.age x) by
    simpa only [ray_here]
  refine ftc _ (fun t => c.red f (c.ray x t)) (g (c.ray x 0)) (fun u hu => ?_) _
    (Eventually.mono ev fun _ ht => h.reduce_along hx ht g f)
  have live := h.segment hx hu
  filter_upwards [(h.op x).mem_nhds live, (h.deriv live).continuousAt.eventually (hf u hu)]
    with t ht hc
  exact hc.comp (h.deriv ht).continuousAt

lemma transport {x : X} (hx : x ∈ c.U) (g f : SectionC X ι)
    (hf : ∀ t ∈ uIcc 0 (c.age x), ∀ᶠ z in 𝓝 (c.ray x t), ContinuousAt (c.red f) z)
    (hs : DifferentiableAt ℝ (c.solve g f) x) :
    c.T (c.solve g f) x = f x := by
  have d := h.reduce_deriv hx g f hf
  have here := h.here_life hx
  have dm := up.hasFDerivAt.comp_hasDerivAt _ (h.frame_deriv here)
  have ds := dm.cmat_vec d
  have hmv : up (c.frame x) *ᵥ c.red f x = f x := by
    rw [red, mulVec_mulVec, ← up_mul, h.mul_inv hx, up_one, one_mulVec]
  simp only [Function.comp_apply, ray_here, hmv] at ds
  have dx : HasDerivAt (c.solve g f ∘ c.ray x) (fderiv ℝ (c.solve g f) x (c.vel x)) (c.age x) := by
    have ht : DifferentiableAt ℝ (c.solve g f) (c.ray x (c.age x)) := by rwa [ray_here]
    simpa only [ray_here] using ht.hasFDerivAt.comp_hasDerivAt _ (h.deriv here)
  rw [T, dx.unique ds, up_mul, ← mulVec_mulVec, ← solve, add_sub_cancel_left]

lemma uniq {x : X} (hx : x ∈ c.U) (a : SectionC X ι) (ha : a (c.ray x 0) = 0)
    (ht : ∀ t ∈ uIcc 0 (c.age x), DifferentiableAt ℝ a (c.ray x t) ∧ c.T a (c.ray x t) = 0) :
    a x = 0 := by
  let p := fun t => up (c.rate (c.ray x t))
  have e := ampAlong_mulVec isPreconnected_uIcc (b := p)
    ((up.continuous.comp_continuousOn h.along).mono (h.segment hx))
    (g := a ∘ c.ray x) (fun t hw => by
      have d := (ht t hw).1.hasFDerivAt.comp_hasDerivAt t (h.deriv (h.segment hx hw))
      have et := sub_eq_zero.mp (ht t hw).2
      rw [et] at d
      exact d.hasDerivWithinAt) left_mem_uIcc right_mem_uIcc
  simpa [ha] using e.symm

/-! ### Estimates on halos -/

variable {m : ℕ} {B : Hy ℝ} {f g : Hy (SectionC X ι)}

omit h in
lemma seg (a : ℝ) : uIcc 0 a = (fun t => a * t) '' Icc (0:ℝ) 1 := by
  rw [← segment_eq_uIcc, segment_eq_image]
  simp [mul_comm a]

def part (c : Current X ι) (p : X × ℝ) := c.ray p.1 (c.age p.1 * p.2)

omit [DecidableEq ι] in
lemma cd_part {x : X} (hx : x ∈ c.U) {t} (ht : t ∈ Icc (0:ℝ) 1) :
    ContDiffAt ℝ n (part c) (x, t) ∧ part c (x, t) ∈ c.U := by
  have hl := h.segment hx (show c.age x * t ∈ _ by rw [seg]; exact ⟨t, ht, rfl⟩)
  exact ⟨(h.cd hl).comp (f := fun p : X × ℝ => (p.1, c.age p.1*p.2)) (x, t)
    (contDiffAt_fst.prodMk (((h.age x hx).comp (f := Prod.fst) (x, t) contDiffAt_fst).mul
      contDiffAt_snd)), h.mem hl⟩

omit [DecidableEq ι] in
lemma along_segment {z : Hy X} (hz : InRegion c.U z) {p : Hy (X → Prop)}
    (hp : ∀ y : Hy X, InRegion c.U y → Ev (p y)) :
    Ev (∀ t ∈ uIcc 0 (c.age z), p (c.ray z t)) := by
  simp only [seg, forall_mem_image]
  obtain ⟨x, hx, hz⟩ := hz
  refine ev_forall.mpr fun u => ev_imp.mpr fun hu => ?_
  obtain ⟨t, ht, hu⟩ := isCompact_Icc.exists_near hu
  obtain ⟨hc, hm⟩ := h.cd_part hx ht
  exact hp (part c (z, u)) ⟨_, hm, (hz.prodMk hu).map hc.continuousAt⟩

lemma red_slow (mn : m ≤ n) (hf : Slow c.U m B f) :
    Slow c.U m B (c.red f) := by
  have j : Slow c.U m 1 c.invFrame := (Slow.of_cd (fun _ => h.cd_inv)).weaken mn
  exact fun z hz =>
    (((j z hz).map up).bilinear cmatVecL (hf z hz) (.const _)).mono (by ugrow [])

end Live

def slice := {x ∈ c.U | c.age x = 0}

namespace Live

variable {c} [CompleteSpace X] {n m : ℕ} (h : c.Live n)
  {B : Hy ℝ} {f g : Hy (SectionC X ι)}
include h

omit [DecidableEq ι] in
lemma foot {z : Hy X} (hz : InRegion c.U z) : InRegion c.slice (c.ray z 0) := by
  obtain ⟨x, hx, hz⟩ := hz
  have n0 : Near (𝓝 (0:ℝ)) 0 := tendsto_const_nhds
  exact ⟨_, ⟨h.mem (h.start hx), h.ray_age (h.start hx)⟩,
    (hz.prodMk n0).map (h.cd (h.start hx)).continuousAt⟩

lemma reduce_slow (mn : m ≤ n) (hg : Slow c.slice m B g) (hf : Slow c.U m B f) :
    Slow c.U m B (c.reduceSol g f) := by
  intro z hz
  have jr : Slow c.U n 1 (fun y => c.ray y 0) :=
    Slow.of_cd fun x hx => (h.cd (h.start hx)).comp (f := fun y => (y, 0)) _
      (contDiffAt_id.prodMk contDiffAt_const)
  refine ((jr.weaken mn z hz).comp_left (hg _ (h.foot hz)) (.const _)).add ?_
  have ji : JetAt .base m B
      (fun y => ∫ t in Icc (0:ℝ) 1, c.red f (part c (y, t))) z := by
    refine (JetAt.setIntegral_compact (.of_forall fun [_] => isCompact_Icc) (A := B) ?_).mono (by ugrow [])
    intro u hu
    obtain ⟨x, hx, hz⟩ := hz
    obtain ⟨t, ht, hu⟩ := isCompact_Icc.exists_near hu
    obtain ⟨hc, hm⟩ := h.cd_part hx ht
    have near := hz.prodMk hu
    exact ((JetAt.of_near hc near).of_le (.of_forall mn)).comp_left
      (h.red_slow mn hf _ ⟨_, hm, near.map hc.continuousAt⟩) (.const _)
  have ja : Slow c.U m 1 c.age := (Slow.of_cd h.age).weaken mn
  refine (((ja z hz).smul ji (.const _)).mono (by ugrow [])).congr ?_
  exact .of_forall <| Eventually.of_forall fun y => by
    have e := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
      (fun t => c.red f (c.ray y t)) (c.age y)
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
        mul_one, mul_zero] at e
    exact e.symm

lemma solve_slow (mn : m ≤ n) (hg : Slow c.slice m B g) (hf : Slow c.U m B f) :
    Slow c.U m B (c.solve g f) := by
  have j : Slow c.U m 1 c.frame := (Slow.of_cd (fun _ => h.cd_frame)).weaken mn
  exact fun z hz =>
    (((j z hz).map up).bilinear cmatVecL (h.reduce_slow mn hg hf z hz)
      (.const _)).mono (by ugrow [])

lemma eq_sol (hg : Slow c.slice 1 B g) (hf : Slow c.U 1 B f) {z : Hy X}
    (hz : InRegion c.U z) : Ev (c.T (c.solve g f) z = f z) := by
  have jr := h.red_slow h.order hf
  filter_upwards [hz.mem h.open', (h.solve_slow h.order hg hf).diff hz le_rfl,
    h.along_segment hz (p := fun x => ∀ᶠ y in 𝓝 x, ContinuousAt (c.red f) y)
      (fun _ hx => hx.germ (fun _ hy => jr.cont hy))]
    with i hz hs hc
  exact h.transport hz g f hc hs

end Live

omit [DecidableEq ι] in
lemma T_sub {a b : SectionC X ι} {x : X}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) :
    c.T (a-b) x = c.T a x - c.T b x := by
  simp only [T, fderiv_sub ha hb, _root_.sub_apply, Pi.sub_apply, mulVec_sub]
  abel

/-- Transport estimate. The seed condition is only tested on points of
the slice, whereas its extension has the local jet bound. -/
lemma Live.estimate {c : Current X ι} [CompleteSpace X] {n m : ℕ} (h : c.Live n)
    (mp : 1 ≤ m) (mn : m ≤ n) {B : Hy ℝ} {g a : Hy (SectionC X ι)}
    (hg : Slow c.slice m B g)
    (seed : ∀ z : Hy X, InRegion c.U z → Ev (c.age z = 0 → a z = g z))
    (reg : ∀ z : Hy X, InRegion c.U z → Ev (DifferentiableAt ℝ a z))
    (ht : Slow c.U m B (c.T a)) :
    Slow c.U m B a := by
  have js := h.solve_slow mn hg ht
  let b : Hy (SectionC X ι) := c.solve g (c.T a)
  have hz0 (z : Hy X) (hz : InRegion c.U z) :
      Ev (DifferentiableAt ℝ (a-b) z ∧ c.T (a-b) z = 0) := by
    filter_upwards [reg z hz, js.diff hz mp, h.eq_sol (hg.weaken mp) (ht.weaken mp) hz]
      with i ha hb he
    exact ⟨ha.sub hb, (c.T_sub ha hb).trans (sub_eq_zero.mpr he.symm)⟩
  apply js.congr
  intro z hz
  filter_upwards [hz.mem h.open', h.along_segment hz
      (p := fun z => DifferentiableAt ℝ (a-b) z ∧ c.T (a-b) z = 0) hz0,
    seed _ ((h.foot hz).mono (fun _ hx => hx.1))]
    with i hz hseg he
  have ha := h.ray_age (h.start hz)
  exact sub_eq_zero.mp (h.uniq hz (a-b)
    (sub_eq_zero.mpr ((he ha).trans (c.seed g (c.T a) _ ha).symm)) hseg)

/-! ## Exact support and periodicity -/

structure Quiet (Z : Set X) : Prop where
  op : IsOpen Z
  sub : Z ⊆ c.U
  track : ∀ x ∈ Z, ∀ t ∈ uIcc 0 (c.age x), c.track x t ∈ Z

lemma Live.quiet {c : Current X ι} [CompleteSpace X] {n} (h : c.Live n) {Z : Set X} (hz : c.Quiet Z)
    {g f : SectionC X ι} (hg : ∀ x ∈ Z, c.age x = 0 → g x = 0) (hf : ∀ x ∈ Z, f x = 0) :
    ∀ x ∈ Z, c.solve g f x = 0 := by
  intro x hx
  have hu := hz.sub hx
  have r (t) (ht : t ∈ uIcc 0 (c.age x)) : c.ray x t ∈ Z := by
    rw [h.matches_track hu ht]
    exact hz.track x hx t ht
  exact c.solve_mute g f x (hg _ (r _ left_mem_uIcc) (h.ray_age (h.start hu)))
    fun t ht => hf _ (r _ ht)

def Repeats {F : Type*} (p : X) (f : X → F) := ∀ x ∈ c.U, f (x+p) = f x

structure Period (p : X) : Prop where
  shift : ∀ x, x+p ∈ c.U ↔ x ∈ c.U
  age : c.Repeats p c.age
  vel : c.Repeats p c.vel
  rate : c.Repeats p c.rate

namespace Live

variable {c} [CompleteSpace X] {n} (h : c.Live n) {p : X} (hp : c.Period p)
include h hp

omit [DecidableEq ι] in
lemma ray_add {x : X} {t} (hx : x ∈ c.U) (ht : t ∈ c.life x) :
    c.ray (x+p) t = c.ray x t + p := by
  have hs : c.O.Sol (fun t => c.ray x t + p) (c.life x) := by
    intro u hu
    refine ⟨⟨trivial, (hp.shift _).mpr (h.mem hu)⟩, ?_⟩
    change HasDerivWithinAt _ (c.vel (_ + p)) _ _
    rw [hp.vel _ (h.mem hu)]
    exact ((h.deriv hu).add_const p).hasDerivWithinAt
  rw [ray, hp.age _ hx]
  simpa only [ray_here] using h.good.eq_of_sol (h.conn x) hs (h.here_life hx) ht

lemma frame_add (x : X) (hx : x ∈ c.U) :
    c.frame (x+p) = c.frame x ∧ c.invFrame (x+p) = c.invFrame x := by
  have e : EqOn (c.rate ∘ c.ray x) (c.rate ∘ c.ray (x+p)) (c.life x) := by
    intro t ht
    simp only [Function.comp_apply, h.ray_add hp hx ht, hp.rate _ (h.mem ht)]
  rw [frame, invFrame, hp.age _ hx]
  exact ⟨(ampAlong_congr (h.conn x) h.along e (h.start hx) (h.here_life hx)).symm,
    (ampAlong_congr (h.conn x) h.along e (h.here_life hx) (h.start hx)).symm⟩

lemma repeats {g f : SectionC X ι} (hg : c.Repeats p g) (hf : c.Repeats p f) :
    c.Repeats p (c.solve g f) := by
  intro x hx
  rw [solve, solve, (h.frame_add hp _ hx).1, reduceSol, reduceSol, hp.age _ hx,
    h.ray_add hp hx (h.start hx), hg _ (h.mem (h.start hx))]
  congr 2
  apply intervalIntegral.integral_congr
  intro t ht
  have hl := h.segment hx ht
  simp only [h.ray_add hp hx hl, red, (h.frame_add hp _ (h.mem hl)).2, hf _ (h.mem hl)]

end Live
end Current

/-! ## Adding a small term

This applies to the WKB residual: its order-two part after demodulation
and normalization has size 1/K on the amplitude scale. Iterating loses
two derivatives per step. In the smooth case saturate, solving to a
rapidly decreasing error on every compact subset.
-/

namespace Current

variable [Fintype ι]

def Op (c : Current X ι) (L : SectionC X ι → SectionC X ι) (a : SectionC X ι) :=
  c.T a + L a

structure Small (c : Current X ι) (n : ℕ) (L : Hy (SectionC X ι → SectionC X ι)) : Prop where
  bound {m : ℕ} {B : Hy ℝ} {a : Hy (SectionC X ι)}
    (hm : m ≤ n) (ha : Slow c.U (m+2) B a) : Slow c.U m (B/K) (L a)
  linear : Ev (∀ x ∈ c.U, ∀ a b, ContDiffAt ℝ 2 a x → ContDiffAt ℝ 2 b x →
    L (a-b) x = L a x - L b x)

variable [DecidableEq ι] (c : Current X ι)

/-- Truncate series at the indicated number of corrections. (One
transport solve for the main term and one per correction.) -/
def series (L : SectionC X ι → SectionC X ι) : ℕ → SectionC X ι → SectionC X ι → SectionC X ι
  | 0, g, f => c.solve g f
  | j+1, g, f =>
    let a := c.solve g f
    a - series L j 0 (L a)

lemma series_seed (L j g f x) (hx : c.age x = 0) :
    c.series L j g f x = g x := by
  induction j generalizing g f with
  | zero => exact c.seed g f x hx
  | succ j ih => rw [series, Pi.sub_apply, c.seed g f x hx, ih, Pi.zero_apply, sub_zero]

namespace Live
variable {c} [CompleteSpace X] {n} (h : c.Live n)
include h

lemma quiet_series (L j g f) {Z} (hz : c.Quiet Z)
    (hL : ∀ a : SectionC X ι, (∀ x ∈ Z, a x = 0) → ∀ x ∈ Z, L a x = 0)
    (hg : ∀ x ∈ Z, c.age x = 0 → g x = 0)
    (hf : ∀ x ∈ Z, f x = 0) :
    ∀ x ∈ Z, c.series L j g f x = 0 := by
  induction j generalizing g f with
  | zero => exact h.quiet hz hg hf
  | succ j ih =>
    intro x hx
    have hs := h.quiet hz hg hf
    rw [series, Pi.sub_apply, hs x hx, ih 0 _ (fun _ _ _ => rfl) (hL _ hs) x hx, sub_zero]

lemma repeats_series (L j g f) {p} (hp : c.Period p)
    (hL : ∀ a : SectionC X ι, c.Repeats p a → c.Repeats p (L a))
    (hg : c.Repeats p g) (hf : c.Repeats p f) :
    c.Repeats p (c.series L j g f) := by
  induction j generalizing g f with
  | zero => exact h.repeats hp hg hf
  | succ j ih =>
    intro x hx
    have hs := h.repeats hp hg hf
    rw [series, Pi.sub_apply, hs x hx, ih _ _ (fun _ _ => rfl) (hL _ hs) x hx]
    rfl

variable {L : Hy (SectionC X ι → SectionC X ι)} (p : c.Small n L)
  {B : Hy ℝ} {g f : Hy (SectionC X ι)}
include p

lemma series_estimate {k} (j : ℕ) (hm : k+2+2*j ≤ n)
    (hg : Slow c.slice (k+2+2*j) B g) (hf : Slow c.U (k+2+2*j) B f) :
    Slow c.U (k+2) B (c.series L j g f) ∧
    Slow c.U (k+2) (B/K) (c.series L j g f - c.solve g f) ∧
    Slow c.U k (B / K^(j+1)) (c.Op L (c.series L j g f) - f) := by
  induction j generalizing B g f with
  | zero =>
    have js := h.solve_slow hm hg hf
    refine ⟨js, Slow.zero.congr (fun _ _ => .of_forall (sub_self _)), ?_⟩
    simp only [zero_add, series, pow_one]
    refine (p.bound (by omega) js).congr fun z hz => ?_
    filter_upwards [h.eq_sol (hg.weaken (by omega)) (hf.weaken (by omega)) hz] with i he
    rw [Pi.sub_apply, Op, Pi.add_apply, he]
    abel
  | succ j ih =>
    have js := h.solve_slow hm hg hf
    have jc : Slow c.U (k+2+2*j) (B/K) (L (c.solve g f)) :=
      p.bound (by omega) (js.weaken (by omega))
    obtain ⟨jt, _, je⟩ := ih (by omega) (g := 0) Slow.zero jc
    simp only [series]
    refine ⟨(js.weaken (by omega)).sub (jt.mono ?_), jt.neg.congr ?_, ?_⟩
    · ugrow [huge_K.one_lt]
    · exact fun _ _ => .of_forall (by intro; simp)
    · simp only [pow_succ' _ (j+1), div_mul_eq_div_div]
      refine je.neg.congr fun z hz => ?_
      filter_upwards [h.eq_sol (hg.weaken (by omega)) (hf.weaken (by omega)) hz,
        (js.weaken (m := 2) (by omega)).cd hz, (jt.weaken (m := 2) (by omega)).cd hz,
        p.linear, hz.mem h.open'] with i he hs ht lin hz
      simp only [Nat.cast_ofNat] at hs ht
      simp only [Pi.sub_apply, Op, Pi.add_apply, Pi.neg_apply]
      rw [lin _ hz _ _ hs ht,
        c.T_sub (hs.differentiableAt (by decide)) (ht.differentiableAt (by decide)), he]
      abel

end Live
end Current

/-! ## Smooth version -/

lemma K_one : Ev (1 ≤ K) := .of_forall one_le_K

lemma K_big : 1 ≺ K := by
  rintro ⟨C, hC, h⟩
  aprice [h, huge_K.const_lt C]

lemma rapid {a : Hy ℝ} : a ≺[poly] 1 ↔ ∀ n : ℕ, a ≲[Budget.base] (K^n)⁻¹ := by
  rw [poly, huge_K.strict_poly_iff]
  constructor
  · intro h n
    have e := h n (.const _)
    simp only [Real.rpow_natCast] at e
    aprice [K_one, e]
  · intro h d hd
    obtain ⟨d₀, e⟩ := std_zero_iff.mp hd
    obtain ⟨m, hm⟩ := exists_nat_gt d₀
    have hp : Ev (0 ≤ K^d ∧ K^d ≤ K^m) := by
      filter_upwards [e] with i hi
      rw [hi, ← Real.rpow_natCast]
      exact ⟨Real.rpow_nonneg K_pos.le _, Real.rpow_le_rpow_of_exponent_le one_le_K hm.le⟩
    aprice [K_one, K_big, h (m+1), hp]

lemma quick {f : Hy (X → F)} {z : Hy X} :
    Quick f z ↔ ∀ d : ℕ, AllJetAt .base ((K ^ d)⁻¹) f z :=
  ⟨fun h d n => ⟨(h n).1, rapid.mp (h n).2 d⟩, fun h n =>
    ⟨(h 0 n).cd, rapid.mpr fun d => (h d n).bound⟩⟩

def Amp (U : Set X) (B : Hy ℝ) (f : Hy (X → F)) :=
  ∀ z : Hy X, InRegion U z → AllJetAt .base B f z

def Dust (U : Set X) (f : Hy (X → F)) :=
  ∀ z : Hy X, InRegion U z → Quick f z

section

variable {U : Set X} {B : Hy ℝ} {f g : Hy (X → F)}

lemma amplitude : Amp U B f ↔ ∀ n, Slow U n B f :=
  ⟨fun h n z hz => h z hz n, fun h z hz n => h n z hz⟩

lemma dust : Dust U f ↔ ∀ d : ℕ, Amp U ((K^d)⁻¹) f :=
  ⟨fun h d z hz => quick.mp (h z hz) d, fun h z hz => quick.mpr fun d => h d z hz⟩

lemma Amp.slow (h : Amp U B f) (n : ℕ) : Slow U n B f := amplitude.mp h n
lemma Amp.add (hf : Amp U B f) (hg : Amp U B g) : Amp U B (f+g) :=
  fun z hz => (hf z hz).add (hg z hz)

lemma Amp.sub (hf : Amp U B f) (hg : Amp U B g) : Amp U B (f-g) :=
  fun z hz => (hf z hz).sub (hg z hz)

lemma Amp.zero : Amp U B (fun _ => (0:F)) := fun _ _ => .zero

lemma Amp.mono (h : Amp U B f) {B' : Hy ℝ} (hb : B ≲ B') : Amp U B' f :=
  amplitude.mpr fun n => (h.slow n).mono hb

lemma Amp.congr (hf : Amp U B f) (he : ∀ z : Hy X, InRegion U z → Ev (g z = f z)) :
    Amp U B g :=
  amplitude.mpr fun n => (hf.slow n).congr he

lemma Dust.amp (h : Dust U f) (d : ℕ) : Amp U ((K^d)⁻¹) f :=
  dust.mp h d

lemma Dust.zero : Dust U (fun _ => (0:F)) := dust.mpr fun _ => .zero

lemma Dust.add (hf : Dust U f) (hg : Dust U g) : Dust U (f+g) :=
  dust.mpr fun _ => (hf.amp _).add (hg.amp _)

lemma Dust.sub (hf : Dust U f) (hg : Dust U g) : Dust U (f-g) :=
  dust.mpr fun _ => (hf.amp _).sub (hg.amp _)

lemma Dust.congr (hf : Dust U f) (he : ∀ z : Hy X, InRegion U z → Ev (g z = f z)) :
    Dust U g := dust.mpr fun _ => (hf.amp _).congr he

end

private lemma exhaust {U : Set X} [FiniteDimensional ℝ X] (ho : IsOpen U) :
    ∃ Q : ℕ → Set X, (∀ n, IsCompact (Q n) ∧ Q n ⊆ U) ∧
      ∀ (N : Hy ℕ), Near atTop N → ∀ z : Hy X, InRegion U z → Ev (z ∈ Q N) := by
  have := ho.locallyCompactSpace
  let C := CompactExhaustion.choice U
  refine ⟨fun n => Subtype.val '' C n,
    fun n => ⟨(C.isCompact n).image continuous_subtype_val, by rintro _ ⟨x, _, rfl⟩; exact x.2⟩, ?_⟩
  rintro N hN z ⟨x, hx, hz⟩
  obtain ⟨n, hn⟩ := C.exists_mem ⟨x, hx⟩
  have h := ho.isOpenMap_subtype_val.image_mem_nhds
    (mem_interior_iff_mem_nhds.mp (C.subset_interior_succ n hn))
  have mono : Monotone C := monotone_nat_of_le_succ fun n =>
    subset_trans (C.subset_interior_succ n) interior_subset
  filter_upwards [hz.ev h, hN.ev (eventually_ge_atTop (n+1))] with i hz hn
  exact image_mono (mono hn) hz

private def fitness (n : ℕ) (B : ℝ) (f : X → F) (z : X) :=
  ContDiffAt ℝ n f z ∧ jnorm n f z ≤ B

private lemma fit {z : Hy X} {n : ℕ} {B : Hy ℝ} {f : Hy (X → F)}
    (h : JetAt .base n (B/K) f z) (hb : Ev (0 < B)) :
    Ev (fitness n B f z) :=
  h.cd.and (by aprice [hb, h.bound, K_one, K_big])

private lemma diagonal [FiniteDimensional ℝ X] {U : Set X} (ho : IsOpen U)
    {B : Hy ℝ} (hb : Ev (0 < B)) (f g : Hy (ℕ → X → F))
    (hf : ∀ n : ℕ, Slow U n (B/K) (f n))
    (hg : ∀ n : ℕ, Slow U n ((K^n)⁻¹/K) (g n)) :
    ∃ N : Hy ℕ, Amp U B (f N) ∧ Dust U (g N) := by
  obtain ⟨Q, hQ, hE⟩ := exhaust ho
  let p : Hy (ℕ → Prop) := fun n => ∀ z ∈ Q n,
    fitness n B (f n) z ∧ fitness n ((K^n)⁻¹) (g n) z
  have hp (n : ℕ) : Ev (p n) := by
    refine ev_forall.mpr fun z => ev_imp.mpr fun hz => ?_
    obtain ⟨x, hx, hz⟩ := (hQ n).1.exists_near hz
    have hm : InRegion U z := ⟨x, (hQ n).2 hx, hz⟩
    exact (fit (hf n z hm) hb).and (fit (hg n z hm) (by aprice [K_one]))
  obtain ⟨N, hN, hp⟩ := overspill p hp
  refine ⟨N, fun z hz k => ?_, dust.mpr (fun d z hz k => ?_)⟩
  · refine JetAt.of_le (JetAt.of_bound .rfl ?_) (hN.ev (eventually_ge_atTop k))
    filter_upwards [hp, hE N hN z hz] with i hp hz
    exact (hp z hz).1
  · refine JetAt.of_le (JetAt.of_bound (B := (K^N)⁻¹)
      (by aprice [K_one, hN.ev (eventually_ge_atTop d)]) ?_) (hN.ev (eventually_ge_atTop k))
    filter_upwards [hp, hE N hN z hz] with i hp hz
    exact (hp z hz).2

namespace Current

variable [Fintype ι] [DecidableEq ι]

structure SmallAll (c : Current X ι) (L : Hy (SectionC X ι → SectionC X ι)) : Prop where
  live (n : ℕ) : 1 ≤ n → c.Live n
  small (n : ℕ) : c.Small n L

variable {c : Current X ι} {L : Hy (SectionC X ι → SectionC X ι)}

namespace SmallAll

variable (h : c.SmallAll L) {r : ℕ} {g f : Hy (SectionC X ι)}
include h

lemma solve [FiniteDimensional ℝ X]
    (hg : Amp c.slice (K^r) g) (hf : Amp c.U (K^r) f) :
    ∃ j : Hy ℕ, Amp c.U (K^r) (c.series L j g f) ∧
      Dust c.U (c.Op L (c.series L j g f) - f) := by
  let a : Hy (ℕ → SectionC X ι) := fun n => c.series L (n+r) g f
  have est (n : ℕ) : Slow c.U n (K^r / K) (a n - c.solve g f) ∧
      Slow c.U n ((K^n)⁻¹/K) (c.Op L (a n) - f) := by
    obtain ⟨_, hb, he⟩ := (h.live _ (by omega)).series_estimate (h.small _)
      (k := n) (n+r) le_rfl (hg.slow _) (hf.slow _)
    exact ⟨hb.weaken (by omega), he.mono (by aprice [K_one])⟩
  obtain ⟨N, hj, he⟩ := diagonal (h.live 1 le_rfl).open' (B := K^r) (by aprice [K_one])
    (fun n => a n - c.solve g f) (fun n => c.Op L (a n) - f)
    (fun n => (est n).1) (fun n => (est n).2)
  have hs : Amp c.U (K^r) (c.solve g f) := amplitude.mpr fun k =>
    (h.live (k+1) (by omega)).solve_slow (by omega) (hg.slow _) (hf.slow _)
  refine ⟨(fun [_] => N+r), ?_, he⟩
  simpa only [sub_add_cancel] using hj.add hs

variable [CompleteSpace X]

lemma unique {a : Hy (SectionC X ι)} (ha : Amp c.U (K^r) a)
    (hs : ∀ z : Hy X, InRegion c.U z → Ev (c.age z = 0 → a z = 0))
    (he : Dust c.U (c.Op L a)) : Dust c.U a := by
  have gain (d : ℕ) : Amp c.U (K^r / K^d) a := by
    induction d with
    | zero => simpa using ha
    | succ d ih =>
      have lo : Amp c.U (K^r / K^(d+1)) (L a) := by
        simp only [pow_succ, div_mul_eq_div_div]
        exact amplitude.mpr fun m => (h.small m).bound le_rfl (ih.slow _)
      have t : Amp c.U (K^r / K^(d+1)) (c.T a) := by
        simpa only [Op, add_sub_cancel_right] using
          (((he.amp (d+1)).mono (by aprice [K_one])).sub lo)
      exact amplitude.mpr fun m =>
        ((h.live (m+1) (by omega)).estimate (by omega) le_rfl Slow.zero hs
          (fun _ hz => (ha.slow 1).diff hz le_rfl) (t.slow _)).weaken (by omega)
  exact dust.mpr fun d => (gain (r+d)).mono (by aprice [K_one])

lemma leading {a : Hy (SectionC X ι)} (ha : Amp c.U 1 a) (hg : Amp c.slice 1 g)
    (hs : ∀ z : Hy X, InRegion c.U z → Ev (c.age z = 0 → a z = g z))
    (he : Dust c.U (c.Op L a)) {z : Hy X} (hz : InRegion c.U z) :
    ‖a z - up (c.frame z) *ᵥ g (c.ray z 0)‖ ≲ K⁻¹ := by
  have hi := h.live 1 le_rfl
  have jg := hg.slow 1
  have j0 : Slow c.U 1 1 (0 : Hy (SectionC X ι)) := Slow.zero
  have da (y : Hy X) (hy : InRegion c.U y) := (ha.slow 1).diff hy le_rfl
  have db (y : Hy X) (hy : InRegion c.U y) := (hi.solve_slow le_rfl jg j0).diff hy le_rfl
  have jl : Slow c.U 1 (K⁻¹) (L a) := by
    simpa only [one_div] using (h.small 1).bound le_rfl (ha.slow _)
  have jt : Slow c.U 1 (K⁻¹) (c.T (a - c.solve g 0)) := by
    refine ((((he.amp 1).slow 1).mono (by ugrow [])).sub jl).congr fun y hy => ?_
    filter_upwards [hi.eq_sol jg j0 hy, da y hy, db y hy] with i e da db
    rw [c.T_sub da db, e]
    simp [Op]
  have js : Slow c.U 1 (K⁻¹) (a - c.solve g 0) := by
    refine hi.estimate le_rfl le_rfl Slow.zero ?_ ?_ jt
    · intro y hy
      filter_upwards [hs y hy] with i hy h
      rw [Pi.sub_apply, c.seed _ _ _ h, hy h, sub_self]
    · intro y hy
      filter_upwards [da y hy, db y hy] with i da db
      exact da.sub db
  have q := (js _ hz).val
  simp only [Pi.sub_apply, solve_zero_source] at q
  ugrow [q]

end SmallAll
end Current

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Waves.Focus
