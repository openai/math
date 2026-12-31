module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Steer.Jet
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Resonance
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Motion
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PoseAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Canonical
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondStationGood
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthFocus
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTapeJets
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcJetOp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpaceSlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Ret
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Pose.Valid
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Read
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.BracketAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.VelocityAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Contact
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Winds.ThirdWedgeWindsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.ThirdWedgeGoodWinds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMist
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.BranchAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugSpectral
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Steer.Voice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondKernelConstraint
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondTailArbor
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailUpgrade

/-!
# The ray jet solution and the slots

Here we complete the abstract part of the ray steering theorem (V H4):
for a Null at a smooth model, with damping and neutral-speed
witnesses, solve simultaneously with all slots.

* The Jacobian records dependence through finite tapes.
* For the frame equation use infinitesimal precomposition
  coordinates (`action`) and apply the resonance criterion.
* For damped slots use a retarded solution.

Finally we furnish these conditions at good controlled stations.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Steer

set_option autoImplicit false
open scoped Accelerate FastAdditive

open scoped ContDiff
open Filter Topology

open ER Aug
open Cyl (Rates)
open Source hiding velocity
open ContinuousLinearMap

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ## Retarded solution -/

/-- Twisted forcing with unstable multiplier is bounded to the past. -/
private lemma Hue.past [NormedSpace ℂ E] (D : Dye E F) {L : ℝ} {z : ℂ}
    (hL : 0 < L) (hz : 1 ≤ ‖z‖)
    {f : Bool → ℝ → F} (hf : Hue L z f) (i t) :
    Ode.Past (f i) t := by
  let y r := D.both fun j => f j r
  obtain ⟨C, hc⟩ := (isCompact_Icc (a := t-L) (b := t)).exists_bound_of_continuousOn
    (f := y) (hf.both D).cd.continuous.continuousOn
  refine ⟨fun _ _ => ((hf.cd i).of_le zero_le).contDiffAt, ‖D.part i‖ * C,
    fun r hr => ?_⟩
  rw [show f i r = D.part i (y r) from (D.read i (fun j => f j r)).symm]
  apply ((D.part i).le_opNorm _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  obtain ⟨n, hn⟩ := Archimedean.arch (t-r) hL
  induction n generalizing r with
  | zero =>
    rw [zero_smul] at hn
    exact hc _ ⟨(sub_le_self _ hL.le).trans (sub_nonpos.mp hn), hr⟩
  | succ n ih =>
    by_cases h : t-L ≤ r
    · exact hc _ ⟨h, hr⟩
    rw [succ_nsmul] at hn
    refine le_trans ?_ (ih (r+L) (by linarith only [h]) (by linarith only [hn]))
    rw [show y (r+L) = z • y r from (hf.both D).shift r, norm_smul]
    exact le_mul_of_one_le_left (norm_nonneg _) hz

open PBH (spin)

private lemma spin_past {x : Bool → ℝ → E} {t : ℝ}
    (hx : ∀ i, Ode.Past (x i) t) (z) (i) : Ode.Past (spin z x i) t := by
  refine ⟨fun r hr => (((hx false).1 r hr).const_smul _).add
    (((hx true).1 r hr).const_smul _), ?_⟩
  choose C hC using fun j => (hx j).2
  let c := PBH.row z i
  refine ⟨‖c false‖ * C false + ‖c true‖ * C true, fun r hr => ?_⟩
  rw [PBH.spin_apply, spin]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul, norm_smul]
  apply add_le_add <;> exact mul_le_mul_of_nonneg_left (hC _ _ hr) (norm_nonneg _)

lemma spin_der {x : Bool → ℝ → E} {y : Bool → E} {t}
    (hx : ∀ i, HasDerivAt (x i) (y i) t) (z) (i) :
    HasDerivAt (spin z x i) (spin z y i) t :=
  ((hx false).const_smul _).add ((hx true).const_smul _)

/-- Solve the forced voice-type system by retarded evolution.
The twist follows from uniqueness among solutions bounded to the past. -/
private lemma retarded [NormedSpace ℂ E] [CompleteSpace F] (D : Dye E F)
    {A : ℝ → F →L[ℝ] F} {L : ℝ} {z : ℂ}
    (h : ContDiff ℝ ∞ A) (hp : Function.Periodic A L) (hs : ∀ t, Ode.Stable A t)
    (hL : 0 < L) (hz : 1 ≤ ‖z‖)
    {f : Bool → ℝ → F} (hf : Hue L z f) :
    ∃ x, Hue L z x ∧ ∀ i t, HasDerivAt (x i) (A t (x i t) + f i t) t := by
  let x i := Ode.ret A (f i)
  have bound := hf.past D hL hz
  have dx i t : HasDerivAt (x i) (A t (x i t) + f i t) t :=
    (hs t).hasDerivAt (bound i t)
  refine ⟨x, ⟨?_, ?_⟩, dx⟩
  · intro i
    have cd : ContDiff ℝ ∞ (Function.uncurry (fun t v => A t v + f i t)) :=
      ((h.comp contDiff_fst).clm_apply contDiff_snd).add ((hf.cd i).comp contDiff_fst)
    exact contDiff_iff_contDiffAt.mpr fun t =>
      (ODE.contDiffOn_enat_Icc_of_hasDerivWithinAt cd.contDiffOn
        (fun _ _ => (dx i _).hasDerivWithinAt) (Set.mapsTo_univ _ _)).contDiffAt
          (Icc_mem_nhds (sub_one_lt t) (lt_add_one t))
  intro i t
  refine (Ode.ret_shift (A := A) (g := spin z f i)
    (fun r _ => ⟨hp r, hf.shift i r⟩) t (lt_add_one t)).trans ?_
  symm
  refine (hs t).eq_ret (y := spin z x i) (spin_past (bound · t) z i) ?_
    (spin_past (fun j => (hs t).past (bound j t)) z i).2
  intro r _
  rw [PBH.spin_apply, PBH.spin_apply, PBH.map_spin, ← PBH.spin_add]
  exact (spin_der (dx · r) z i).hasDerivWithinAt

/-! ## The tangent system

A smooth model which sees the actual velocity tapes. We work with
the slot system expressed through the tape Jacobian at the model.
-/

variable {c : Config} {p : Play c} {g : TenF}
variable {n : ℕ} {z : ℂ}

lemma tape_spin {f : Bool → X 4 → E} {x} (h : ∀ j, CAt n (f j) x) (z) (i) :
    tape n (fun y => spin z (fun j => f j y) i) x =
      spin z (fun j => tape n (f j) x) i := by
  have ht j (a : ℝ) : CAt n (fun y => a • f j y) x := contDiffAt_const.smul (h j)
  unfold spin
  rw [tape_add (ht false _) (ht true _), tape_smul _ (h _), tape_smul _ (h _)]

namespace Scene

variable (s : Scene p)
include s

lemma tape_cd (n) {f : X 4 → E} (hf : AtRay p f) :
    ContDiff ℝ ∞ (fun t => tape n f (p.ray t)) :=
  contDiff_iff_contDiffAt.mpr fun t =>
    CAt.thenPost s.ray_cd.contDiffAt ((hf t).tape n le_top)

lemma tape_per (n) {f : X 4 → E} (hf : Cyl.Periodic f p.L) :
    Function.Periodic (fun t => tape n f (p.ray t)) p.L := by
  intro t
  dsimp only
  rw [s.ray_shift_one, ← tape_comp_add_right, funext hf]

lemma tape_hue (n) {f : Bool → X 4 → E} (hf : Hue (X.cons p.L 0) z f) :
    Hue p.L z (fun i t => tape n (f i) (p.ray t)) := by
  refine ⟨fun i => s.tape_cd _ (fun _ => (hf.cd i).contDiffAt), fun i t => ?_⟩
  rw [s.ray_shift_one, ← tape_comp_add_right, funext (hf.shift i)]
  exact tape_spin (fun j => CAt.lower (hf.cd j).contDiffAt le_top) z i

end Scene

def jacobian (p : Play c) (g : TenF) (t : ℝ) :=
  velJac (tape _ p.par.base.data (p.ray t)) (tape _ g (p.ray t)) p.rates (p.slots t)

/-- Velocity linearization computed with the tape Jacobian. -/
def respond (p : Play c) (g h : TenF) (dv : Rates) (t : ℝ) (x : Slots c) :=
  jacobian p g t (0, tape _ h (p.ray t), dv, 0, x)

/-- Tangent setup includes alignment (frames follow their ODE)
and stability for voices. -/
structure Tangent (p : Play c) (g : TenF) : Prop extends Null p g where
  jets : ∀ t, JEq (p.ray t) (c.arity+1) g p.g
  good : Good c p.rates
  large : 2 ≤ c.N
  slots_per : Function.Periodic p.slots p.L
  slots_der : ∀ t, HasDerivAt p.slots (p.velocity t) t
  slots_cd : ContDiff ℝ ∞ p.slots
  stable : VoiceStable p.par.base p.g p.rates p.frame

lemma event (p : Play c) (t) : (p.pose t).event t = p.ray t := rfl

variable {L : ℝ}

lemma Hue.zero : Hue L z (fun _ _ => (0 : E)) := ⟨fun _ => contDiff_const, by simp [spin]⟩

lemma Hue.prod {x : Bool → ℝ → E} {y : Bool → ℝ → F}
    (hx : Hue L z x) (hy : Hue L z y) :
    Hue L z (fun i t => (x i t, y i t)) :=
  ⟨fun i => (hx.cd i).prodMk (hy.cd i), fun i t => Prod.ext (hx.shift i t) (hy.shift i t)⟩

lemma post {f : ℝ → E} (hf : ContDiff ℝ ∞ f)
    {q : E → F} (hq : ∀ t, CAt ⊤ q (f t)) :
    ContDiff ℝ ∞ (fun t => q (f t)) :=
  contDiff_iff_contDiffAt.mpr fun t => CAt.thenPost hf.contDiffAt (hq t)

namespace Tangent
open StableAttractors.Extensions

variable (s : Tangent p g) {t : ℝ} {h h' : TenF}
include s

local notation "Low" => ((c.arity : ℕ∞)+1)

lemma valid t : (p.frame t).Valid := s.pose_valid t

lemma jac_cd : ContDiff ℝ ∞ (jacobian p g) := by
  have h := (s.tape_cd (c.arity+1) s.data).prodMk
    ((s.tape_cd (c.arity+1) s.smooth).prodMk ((contDiff_const (c := p.rates)).prodMk s.slots_cd))
  exact post h (fun t => smooth_velJac (b := tape _ g (p.ray t)) (s := p.slots t)
    (tape _ p.par.base.data (p.ray t)) s.good (s.tem t) (s.valid t))

lemma jac_per : Function.Periodic (jacobian p g) p.L := by
  intro t
  unfold jacobian
  rw [s.slots_per]
  exact congrArg₂ (fun a b => velJac a b _ _) (s.tape_per _ s.data_per t)
    (s.tape_per _ s.per t)

lemma usable t : Usable ⊤ p.par.base g p.rates t (p.slots t) := by
  refine ⟨s.good, s.valid t, ?_, ?_, ?_⟩ <;> rw [event]
  exact s.tem t
  exact s.smooth t
  exact s.data t

lemma usable_actual t : Usable (c.arity+1) p.par.base p.g p.rates t (p.slots t) := by
  refine ⟨s.good, s.valid t, ?_, ?_, ?_⟩ <;> rw [event]
  · unfold tensor; rw [← (s.jets t).value]; exact s.tem t
  · exact (s.jets t).right
  · exact (s.data t).lower le_top

lemma follows t :
    HasDerivAt p.slots (Source.velocity p.par.base g p.rates t (p.slots t)) t := by
  have h := s.slots_der t
  rw [Play.velocity, velocity_eq ((s.usable_actual t).of_le le_self_add)] at h
  rw [velocity_eq ((s.usable t).of_le le_top)]
  rw [event] at h ⊢
  rwa [(s.jets t).tape le_self_add]

lemma frame_der t :
    HasDerivAt p.frame (frameVel (tensor g) p.rates t (p.frame t)) t :=
  (s.follows t).fst

lemma frame_per : Function.Periodic p.frame p.L := fun t => congrArg Prod.fst (s.slots_per t)

lemma frame_cd : ContDiff ℝ ∞ p.frame := s.slots_cd.fst

/-- The actual velocity response on any run agrees with our Jacobian-based one
for any representative sharing enough metric jets. -/
lemma velocity_actual (u : Feed ℝ) (x : Aug.Run c ℝ)
    (he : JEq (p.ray t) Low h x.g) :
    p.linVelocity u x t = respond p g h u.rates t (x.slots t) := by
  change linVelocity p.par.base p.g x.g p.rates u.rates t (p.slots t) (x.slots t) = _
  unfold respond jacobian
  rw [linVelocity_eq (s.usable_actual t) (by rw [event]; exact he.right), event,
    (s.jets t).tape (by simp), he.tape le_self_add]

omit s in
lemma respond_add (hh : AtRay p h) (hk : AtRay p h') (t : ℝ) (x y) :
    respond p g (h+h') 0 t (x+y) = respond p g h 0 t x + respond p g h' 0 t y := by
  have e : tape c.arity (h+h') (p.ray t) = tape _ h (p.ray t) + tape _ h' (p.ray t) :=
    tape_add ((hh t).lower le_top) ((hk t).lower le_top)
  simp only [respond, ← map_add, Prod.mk_add_mk, add_zero, e]

lemma respond_twist {f : Bool → TenF} {x : Bool → ℝ → Slots c}
    (hf : Hue (X.cons p.L 0) z f) (hx : Hue p.L z x) :
    Hue p.L z (fun i t => respond p g (f i) 0 t (x i t)) := by
  exact (Hue.zero.prod ((s.tape_hue c.arity hf).prod (.prod .zero (.prod .zero hx)))).app
    s.jac_cd s.jac_per

-- Frame component of the response is a derivative of frame velocity.

lemma frame (hh : CAt ⊤ h (p.ray t)) (a x) :
    (respond p g h a t x).1 =
      linFrameVel (tensor g) (tensor h) p.rates a t (p.frame t) x.1 := by
  rw [respond, jacobian, ← event]
  exact (hasDerivAt_velocity ((s.usable t).of_le le_top)
    (dg := h) (by rw [event]; exact hh.lower le_top) a x).fst_val.deriv.symm

def vox (p : Play c) := voiceA p.par.base p.g p.rates p.frame

lemma voice t y : respond p g 0 0 t (0, y) = (0, vox p t y) := by
  have h := s.usable_actual t
  have v := linVelocity_voice (h.of_le le_self_add) y
  rw [linVelocity_eq h (dg := 0) contDiffAt_const, event,
    ← (s.jets t).tape (by simp)] at v
  exact v

lemma vox_eq t y : vox p t y = (jacobian p g t (0, 0, 0, 0, 0, y)).2 := by
  have e := s.voice t y
  have h0 : tape c.arity (0 : TenF) (p.ray t) = 0 := tape_zero
  rw [respond, h0] at e
  exact congrArg Prod.snd e.symm

lemma vox_cd : ContDiff ℝ ∞ (vox p) := by
  apply contDiff_clm_apply_iff.mpr
  intro y
  simp only [s.vox_eq]
  exact (s.jac_cd.clm_apply contDiff_const).snd

lemma vox_per : Function.Periodic (vox p) p.L := fun _ =>
  ContinuousLinearMap.ext fun y => by rw [s.vox_eq, s.vox_eq, s.jac_per]

end Tangent

/-! ## Precomposition coordinates -/

def coeff (p : Play c) (g : TenF) (t : ℝ) :=
  (p.frame t).coeff (tensor g) p.rates t

def drive (p : Play c) (g h : TenF) (t : ℝ) :=
  (p.frame t).drive (tensor g) (tensor h) t

def act (p : Play c) t := (p.frame t).action

namespace Tangent
variable (s : Tangent p g)
include s

lemma act_twist {x : Bool → ℝ → Frame c} (hx : Hue p.L z x) :
    Hue p.L z (fun i t => act p t (x i t)) := by
  refine ⟨fun i => post (s.frame_cd.prodMk (hx.cd i))
    (fun t => (s.valid t).smooth_frameAction _), fun i t => ?_⟩
  unfold act
  rw [s.frame_per, hx.shift]
  simp only [← (s.valid t).frameIso_apply, PBH.map_spin]

lemma preimage {x : Bool → ℝ → Frame c} (hx : Hue p.L z x) :
    ∃ y, Hue p.L z y ∧ ∀ i t, act p t (y i t) = x i t := by
  refine ⟨fun i t => (p.frame t).unaction (x i t), ⟨fun i =>
    post (s.frame_cd.prodMk (hx.cd i))
      (fun t => (s.valid t).smooth_frameUnaction _), fun i t => ?_⟩,
    fun i t => (s.valid t).frameAction_unaction _⟩
  rw [s.frame_per, hx.shift]
  simp only [← (s.valid t).frameIso_symm_apply, PBH.map_spin]

lemma tensor_at : AtRay p (tensor g) := fun t => (s.smooth t).tensor

lemma temporal (t : ℝ) (k : ℕ∞) : TemporalAt k (tensor g) ((p.pose t).event t) := by
  rw [event]
  exact ⟨(s.tensor_at t).lower le_top, s.tem_ev t⟩

lemma coeff_eq (t) :
    coeff p g t = coeffTape (tape _ (tensor g) (p.ray t)) p.rates (p.frame t) := by
  rw [← event]
  exact Frame.coeff_eq (s.valid t) _ (s.temporal t _)

lemma coeff_per : Function.Periodic (coeff p g) p.L := by
  intro t
  rw [s.coeff_eq, s.coeff_eq, s.frame_per]
  exact congrArg (fun b => coeffTape b _ _)
    (s.tape_per _ (f := tensor g) (fun _ => congrArg unpack (s.per _)) t)

lemma coeff_cd : ContDiff ℝ ∞ (coeff p g) := by
  rw [funext s.coeff_eq]
  have h := (s.tape_cd (c.N+2) s.tensor_at).prodMk
    ((contDiff_const (c := p.rates)).prodMk s.frame_cd)
  exact post h fun t =>
    smooth_coeffTape (s.valid t) (b := tape _ (tensor g) (p.ray t)) (s.tem t) p.rates

lemma coeff_mat t :
    ∃ P, FrameMatrix p.rates P (coeff p g t) ∧ ∀ i, P i i < 0 :=
  ⟨_, (Frame.aligned (s.valid t) _ (s.temporal t _)).matrix s.large,
    Frame.pp_neg (s.valid t) _ (s.temporal t _)⟩

/-- The P read off from coefficients (momentum-ratio Hessian)
can be recovered smoothly just by testing the action-coordinate equation coefficients. -/
lemma matrix_path :
    ∃ P, ContDiff ℝ ∞ P ∧ Function.Periodic P p.L ∧
      (∀ t, FrameMatrix p.rates (P t) (coeff p g t)) ∧ ∀ t i, P t i i < 0 := by
  choose P h hn using s.coeff_mat
  classical
  let a : AM c.N := ⟨0, 0, by omega⟩
  let v (j) : Frame c := (fun key => if key = .pure (a.inc j) then 1 else 0, 0)
  have f (j k) : (v j).1 (.pure (a.inc k)) = if k = j then 1 else 0 := by
    fin_cases j <;> fin_cases k <;> simp [v, a, AM.inc]
  have e t i j : P t i j = -(coeff p g t (v j)).1 (.angular i a) := by
    have ha : a.deg < c.N := show 0 < c.N from lt_of_lt_of_le (by decide) s.large
    rw [(h t).angular i a ha]
    · simp only [f]
      simp [v]
    · intro b hb
      have ne : b ≠ a.inc j := by
        rintro rfl
        fin_cases j <;> simp [a, AM.inc, AM.deg] at hb
      simp [v, ne]
  refine ⟨P, contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_, fun t =>
    funext fun i => funext fun j => by rw [e, e, s.coeff_per], h, hn⟩
  simp only [e]
  exact (contDiff_pi.mp (s.coeff_cd.clm_apply contDiff_const).fst _).neg

/-- Rewrite the frame equation in action coordinates; `b` is an extra forcing. -/
lemma change_frame {h : TenF} (hh : AtRay p h) (t : ℝ)
    (x : ℝ → Frame c) (a : Rates) (y : Voices c) (b : Frame c) :
    HasDerivAt (fun t => act p t (x t))
      (coeff p g t (act p t (x t)) + drive p g h t - target c a + act p t b) t ↔
    HasDerivAt x ((respond p g h a t (x t, y)).1 + b) t := by
  rw [s.frame (hh t)]
  exact hasDerivAt_action_iff (g := tensor g) (dg := tensor h) (s.valid t)
    s.large (s.temporal _ _) (by
      rw [show (p.frame t).1.event t = p.ray t from event p t]
      exact (hh t).tensor.lower le_top)
    (Eventually.of_forall fun _ => unpack_swap _) (s.frame_der t) b

lemma act_zero (t : ℝ) : act p t 0 = 0 := by
  unfold act
  rw [← (s.valid t).frameIso_apply, map_zero]

-- Test with zero slot solution to recover drive algebraically;
-- handy for twist and smoothness of drives.

lemma drive_eq {h : TenF} (hh : AtRay p h) (t : ℝ) :
    drive p g h t = act p t (respond p g h 0 t 0).1 := by
  have e := s.change_frame hh t (fun _ => 0) 0 0 (-(respond p g h 0 t 0).1)
  simp only [s.act_zero, map_zero, zero_add, ← targetL_apply, sub_zero] at e
  have hz : HasDerivAt (fun _ => (0 : Frame c)) 0 t := hasDerivAt_const _ _
  have e' := (e.mpr (by rw [Prod.mk_zero_zero, add_neg_cancel]; exact hz)).unique hz
  unfold act at *
  rw [← (s.valid t).frameIso_apply, map_neg, (s.valid t).frameIso_apply] at e'
  exact sub_eq_zero.mp e'

end Tangent

/-! ## Reduction to drives -/

def shape (c : Config) : Dye (Resonance.CVec c) (Frame c) :=
  (scalar.rows _).prod scalar

lemma part_act (A : Frame c → Frame c) (x : Resonance.CVec c) (i) :
    (shape c).part i (Resonance.act A x) = A ((shape c).part i x) := by
  cases i <;> rfl

open Source.Resonance (CVec Controlled Controls)

def driveC (p : Play c) (g : TenF) (h : Tensor ℂ) (t : ℝ) :=
  (shape c).both fun i => drive p g (ten.part i ∘ h) t

/-- Available frame controls arising from metric variations. -/
def drives (p : Play c) (g : TenF) (z : ℂ) : Set (ℝ → CVec c) :=
  driveC p g '' {h | Mute p g z h}

namespace Tangent
variable (s : Tangent p g)
include s

lemma drive_twist {h : Tensor ℂ} (hh : Mute p g z h) :
    SmoothTw p.L z (driveC p g h) := by
  have hw := hh.twist.hue ten
  apply Hue.both
  rw [funext (fun i => funext (s.drive_eq (fun _ => (hw.cd i).contDiffAt)))]
  exact s.act_twist ((s.respond_twist hw .zero).clm (fst _ _ _))

lemma fix_frame (hz : 1 ≤ ‖z‖)
    (hd : Controls p.L z (coeff p g) (drives p g z))
    {b : Bool → ℝ → Frame c} (hb : Hue p.L z b) :
    ∃ h x, Mute p g z h ∧ Hue p.L z x ∧
      ∀ i t y, HasDerivAt (x i)
        ((respond p g (ten.part i ∘ h) 0 t (x i t, y)).1 + b i t) t := by
  obtain ⟨P, Ps, Pp, mat, neg⟩ := s.matrix_path
  obtain ⟨_, ⟨h, hh, rfl⟩, w, hw, dw⟩ := Resonance.steer s.good s.pos hz s.coeff_cd
    s.coeff_per Ps Pp mat neg hd ((s.act_twist hb).both (shape c))
  obtain ⟨x, hx, ex⟩ := s.preimage (hw.hue (shape c))
  change Mute _ _ _ _ at hh
  refine ⟨h, x, hh, hx, fun i t y => ?_⟩
  apply (s.change_frame (fun _ => ((hh.twist.hue ten).cd i).contDiffAt) _ _ _ _ _).mp
  rw [← targetL_apply, map_zero, sub_zero, funext (ex i), ex, add_right_comm]
  have dw' := ((shape c).part i).hasFDerivAt.comp_hasDerivAt t
    (hw.cd.differentiable (by simp) t).hasDerivAt
  rw [dw, map_add, map_add, part_act, driveC, Dye.read, Dye.read] at dw'
  exact dw'

lemma fix_slots (hz : 1 ≤ ‖z‖)
    (hd : Controls p.L z (coeff p g) (drives p g z))
    {b : Bool → ℝ → Slots c} (hb : Hue p.L z b) :
    ∃ h x, Mute p g z h ∧ Hue p.L z x ∧
      ∀ i t, HasDerivAt (x i)
        (respond p g (ten.part i ∘ h) 0 t (x i t) + b i t) t := by
  obtain ⟨h, x, hh, hx, dx⟩ := s.fix_frame hz hd (hb.clm (fst _ _ _))
  have w := hh.twist.hue ten
  -- Solve remaining (voice) system by stability.
  have hf := ((s.respond_twist w (hx.prod .zero)).add hb).clm (snd _ _ _)
  have hs t : Ode.Stable (vox p) t := by
    obtain ⟨δ, hδ, C, hc⟩ := s.stable.decay
    exact ⟨fun _ _ => (s.vox_cd.of_le zero_le).contDiffAt, δ, hδ, C, fun _ _ _ => hc _ _⟩
  obtain ⟨v, hv, dv⟩ := retarded (scalar.rows _) s.vox_cd s.vox_per hs s.pos hz hf
  refine ⟨h, _, hh, hx.prod hv, fun i t => (dx i t (v i t)).prodMk ?_⟩
  have add := respond_add (p := p) (g := g) (h := 0) (fun _ => contDiffAt_const)
    (fun _ => (w.cd i).contDiffAt) t (0, v i t) (x i t, 0)
  rw [zero_add, Prod.mk_add_mk, zero_add, add_zero, s.voice] at add
  change HasDerivAt (v i)
    (respond p g _ _ t (x i t, v i t) + b i t).2 t
  rw [add, add_assoc]
  exact dv i t

/-- Reduce steering both frame and voices to the frame-controls criterion. -/
lemma steer (hz : 1 ≤ ‖z‖)
    (hd : Controls p.L z (coeff p g) (drives p g z))
    {h : Tensor ℂ} (hh : SmoothTw (X.cons p.L 0) z h)
    {b : ℝ → Desk c ℂ} (hb : SmoothTw p.L z b) :
    ∃ j x, Mute p g z j ∧ SmoothTw p.L z x ∧
      ∀ t, HasDerivAt x (velocity p (h + j, x) t + b t) t := by
  -- Absorb response to given metric into slot forcing, solve, reassemble.
  obtain ⟨j, x, hj, hx, dx⟩ := s.fix_slots hz hd
    ((s.respond_twist (hh.hue ten) .zero).add (hb.hue (desk c)))
  let y t := (desk c).both fun i => x i t
  have hy : SmoothTw p.L z y := hx.both (desk c)
  refine ⟨j, y, hj, hy, fun t =>
    (dye_der (desk c)).mpr fun i => ?_⟩
  have a : AtRay p (ten.part i ∘ h) := fun _ => ((hh.hue ten).cd i).contDiffAt
  have b' : AtRay p (ten.part i ∘ j) := fun _ => ((hj.twist.hue ten).cd i).contDiffAt
  have e : ten.part i ∘ (h+j) = ten.part i ∘ j + ten.part i ∘ h :=
    funext fun _ => (map_add ..).trans (add_comm ..)
  have h_at : CAt ((c.arity : ℕ∞)+1) (ten.part i ∘ (h+j)) (p.ray t) := by
    rw [e]; exact CAt.lower ((b' t).add (a t)) le_top
  rw [map_add, velocity_part, s.velocity_actual _ _ (JEq.refl h_at)]
  change HasDerivAt (fun t => (desk c).part i (y t))
    (respond p g (ten.part i ∘ (h+j)) 0 t ((desk c).part i (y t)) + _) t
  simp only [y, Dye.read]
  have add := respond_add (g := g) b' a t (x i t) 0
  rw [add_zero] at add
  rw [e, add, add_assoc]
  exact dx i t

end Tangent

/-! ## Neutral directions -/

/-- Formal homogeneous solutions at arbitrary varying speeds (pair of rates: real/imaginary),
with unit twist everywhere. They witness cancellation between mute drives and speed responses. -/
def Speed (p : Play c) (g : TenF) :=
  ∀ v : Bool → Rates, ∃ h x, Mute p g 1 h ∧ Hue p.L 1 x ∧
    ∀ i t, HasDerivAt (x i) (respond p g (ten.part i ∘ h) (v i) t (x i t)) t

namespace Tangent
variable (s : Tangent p g)
include s

lemma unit (hv : Speed p g) (u v : Rates) :
    Controlled p.L 1 (coeff p g) (drives p g 1)
      (fun _ => Resonance.join (target c u) (target c v)) := by
  let w (i : Bool) := if i then v else u
  obtain ⟨h, x, hh, hx, dx⟩ := hv (fun i => -w i)
  let y i t := act p t (x i t).1
  let d i := drive p g (ten.part i ∘ h)
  have dy i t : HasDerivAt (y i) (coeff p g t (y i t) + target c (w i) + d i t) t := by
    have he := (s.change_frame (fun _ => ((hh.twist.hue ten).cd i).contDiffAt) t
      (fun t => (x i t).1) (-w i) (x i t).2 0).mpr (by rw [add_zero]; exact (dx i t).fst)
    rw [s.act_zero, add_zero, ← targetL_apply, map_neg, sub_neg_eq_add, targetL_apply,
      add_right_comm] at he
    exact he
  have hy : Hue p.L 1 y := s.act_twist (hx.clm (fst _ _ _))
  refine ⟨_, ⟨h, hh, rfl⟩, _, hy.both (shape c), fun t => HasDerivAt.deriv ?_⟩
  apply (dye_der (shape c)).mpr
  intro i
  simp only [driveC, Function.comp_def, map_add, part_act, Dye.read]
  cases i
  · exact dy false t
  · exact dy true t

end Tangent

/-! ## Angular pulses

Read the Hamiltonian drive as a coefficient applied to the
Eulerian metric variation in fixed alignment coordinates.
-/

namespace Pulse

local notation "o" => Cyl.focus
def axisKey (a : AM n) : Steer.Key := ⟨0, a.l, a.r⟩
lemma axis_deg (a : AM n) : (axisKey a).deg = a.deg := by simp [axisKey, Key.deg, AM.deg]

def node (t : ℝ) (θ : X 2) := X.cons t (here 0 θ)
lemma node_zero (t) : node t 0 = X.cons t o := by simp [node, here]
lemma node_cd (t) : ContDiff ℝ ∞ (node t) := by unfold node here; fun_prop

lemma node_pd (t) (i) (θ) : pd i (node t) θ = axis (X 4) i.succ.succ := by
  unfold pd node here
  rw [X.fderiv_cons, fderiv_const_apply, fderiv_const_add,
    X.fderiv_cons, fderiv_const_apply, fderiv_fun_id]
  · change X.cons 0 (X.cons 0 (axis (X 2) i)) = _
    rw [← X.axis_succ, ← X.axis_succ]
  all_goals fun_prop

lemma angle {f : X 4 → E} (hf : Along o f) (a : AM n) (t) :
    pds a.list (fun θ => f (node t θ)) 0 = jet o (axisKey a) f t := by
  let σ := fun i : Fin 2 => i.succ.succ
  rw [pds_axes σ ((node_cd t).differentiable (by simp)) (fun _ i => node_pd t i _),
    node_zero, show a.list.map σ = (axisKey a).word by simp [AM.list, Key.word, axisKey, σ]]
  · rfl
  · rw [node_zero]; exact (hf t).lower le_top

def test (x : X 4) : Ten ℝ →L[ℝ] ℝ :=
  ∑ i, ∑ j, (x i * x j) • proj s(i, j)

lemma test_eq (x : X 4) (h : Ten ℝ) :
    test x h = Mat.bil (unpack h) x x := by
  simp [test, Mat.bil, unpack, mul_comm, mul_left_comm, mul_assoc]

def tick : Ten ℝ := pack (fun i j => (if i = 0 then 1 else 0) * (if j = 0 then 1 else 0))

lemma tick_eval (x : X 4) : test x tick = x 0 * x 0 := by
  rw [test_eq, tick, unpack_pack_eq (fun _ _ => mul_comm ..)]
  simp [Mat.bil]

lemma test_cd : ContDiff ℝ ∞ test := by unfold test; fun_prop

def scan (p : Play c) (g : TenF) (x : X 4 × X 2) :=
  (tensor g (p.phi x.1), (0 : ℝ), ((p.pose (x.1 0)).cot (lift (X.tail x.1, x.2))).2)

def exam (q : Mat 4 × ℝ × X 3) : Ten ℝ →L[ℝ] ℝ :=
  (Ray.clock q.1 q.2.1 q.2.2 / 2) • test (Ray.vel q.1 q.2.1 q.2.2)

/-- Hamiltonian response coefficient (metric variation, pointwise). -/
def tap (p : Play c) (g : TenF) := exam ∘ scan p g

lemma exam_good (q : Mat 4 × ℝ × X 3) (ht : Temporal q.1)
    (hr : 0 < Ray.radicand q.1 q.2.1 q.2.2) :
    CAt ⊤ exam q ∧ 0 < exam q tick := by
  refine ⟨((Ray.clock_reg ht hr).div_const _).smul
    (CAt.thenPost (Ray.vel_reg ht hr) test_cd.contDiffAt), ?_⟩
  rw [exam, smul_apply, tick_eval]
  exact mul_pos (div_pos (Ray.clock_pos ht hr) (by norm_num))
    (mul_pos (Ray.vel_pos ht hr) (Ray.vel_pos ht hr))

end Pulse

namespace Tangent
open Pulse
variable (s : Tangent p g)
include s
local notation "o" => Cyl.focus

omit s in
lemma scan_eq (t) :
    scan p g (X.cons t o, 0) = (tensor g (p.ray t), 0, (p.pose t).ray.2) := by
  simp only [scan, X.cons_zero, X.tail_cons]; rfl

lemma scan_cd (t) : CAt ⊤ (scan p g) (X.cons t o, 0) := by
  have hp : ContDiff ℝ ∞ p.pose := s.frame_cd.fst
  have h : ContDiff ℝ ∞ (fun x : X 4 × X 2 => (p.pose (x.1 0), lift (X.tail x.1, x.2))) := by
    apply ContDiff.prodMk
    · exact hp.comp (by fun_prop)
    simp only [lift]
    fun_prop
  exact (CAt.thenPost (g := tensor g ∘ p.phi) contDiffAt_fst
    (s.tensor_at.along s.toScene t)).prodMk (contDiffAt_const.prodMk
      (CAt.thenPost (g := Function.uncurry Pose.cot) h.contDiffAt
        ((s.pose_valid _).smooth_cot _)).snd)

lemma tap_good (t) :
    CAt ⊤ (tap p g) (X.cons t o, 0) ∧ 0 < tap p g (X.cons t o, 0) tick := by
  obtain ⟨hx, hy⟩ := exam_good (scan p g (X.cons t o, 0))
    (by rw [scan_eq]; exact s.tem t)
    (by
      rw [scan_eq]
      apply (Ray.radicand_zero_pos (s.tem t)).mpr
      intro e
      exact (s.pose_valid t).ray_neg.ne (congrFun e 0))
  exact ⟨CAt.thenPost (s.scan_cd t) hx, hy⟩

lemma tap_period (t) :
    tap p g (X.cons (t+p.L) o, 0) = tap p g (X.cons t o, 0) := by
  have ep : p.pose (t+p.L) = p.pose t := congrArg Prod.fst (s.frame_per t)
  unfold tap
  simp only [Function.comp_apply, scan_eq, tensor, s.ray_shift_one, ep]
  rw [s.per]

def blast (p : Play c) (g h : TenF) (t : ℝ) (y : Source.Stage) :=
  tap p g (X.cons t y.1, y.2) (h (p.phi (X.cons t y.1)))

lemma drive_tap (h : TenF) (t : ℝ) :
    (drive p g h t).1 = Source.read c (blast p g h t) := by
  unfold drive
  rw [Frame.drive_pose (dg := tensor h) (s.valid t) (s.temporal t _)
    (Eventually.of_forall fun _ => unpack_swap _)]
  congr 1
  funext y
  simp only [blast, tap, Function.comp_apply, scan, X.cons_zero, X.tail_cons,
    exam, smul_apply, test_eq, Play.phi, chart]
  rfl

variable {h : TenF} {d : ℕ}

lemma pure (hh : Vanish o d (h ∘ p.phi)) (a : AM (c.N+1)) (ha : a.deg ≤ d) (t) :
    (drive p g h t).1 (.pure a) = tap p g (X.cons t o, 0) (read p (axisKey a) h t) := by
  have ht : Along o (fun x => tap p g (x, 0)) := fun t =>
    CAt.thenPost (contDiffAt_id.prodMk contDiffAt_const) (s.tap_good t).1
  rw [s.drive_tap, Source.read]
  exact (angle (ht.app hh.along) a t).trans (hh.jet_app ht _ (by rwa [axis_deg]) t)

lemma blast_cd (hh : Along o (h ∘ p.phi)) (t) :
    CAt ⊤ (blast p g h t) pole := by
  have h1 : CAt ⊤ (fun y : Source.Stage => X.cons t y.1) pole :=
    (show ContDiff ℝ ∞ _ by fun_prop).contDiffAt
  exact (CAt.thenPost (h1.prodMk contDiffAt_snd) (s.tap_good t).1).clm_apply
    (CAt.thenPost h1 (hh t))

lemma angular (hh : Vanish o d (h ∘ p.phi)) (a : AM c.N) (ha : a.deg < d) (t i) :
    (drive p g h t).1 (.angular i a) = 0 := by
  -- This component reads momentum derivative before angular derivatives;
  -- only the coefficient sees the momentum. Thus vanishing degree isn't reduced.
  let T x := pd (.inr i) (tap p g) (x, 0)
  have ht : Along o T := fun t => CAt.thenPost (contDiffAt_id.prodMk contDiffAt_const)
    ((s.tap_good t).1.pd _ le_top)
  have v := hh.app ht
  rw [s.drive_tap, Source.read]
  refine (pds_congr _ ?_).trans ((angle v.along a t).trans (v.eq_zero (by rwa [axis_deg]) _))
  have ta : Tendsto (fun θ => (here 0 θ, (0 : X 2))) (𝓝 0) (𝓝 pole) := by
    have : Continuous (fun θ => (here 0 θ, (0 : X 2))) := by unfold here; fun_prop
    simpa [here, pole] using this.tendsto 0
  have tb : Tendsto (fun θ => (node t θ, (0 : X 2))) (𝓝 0) (𝓝 (X.cons t o, 0)) := by
    rw [← node_zero t]
    exact ((node_cd t).continuous.prodMk continuous_const).tendsto _
  filter_upwards [
    ta.eventually (((s.blast_cd hh.along t).lower (l := 1) le_top).ev (by simp)),
    tb.eventually (((s.tap_good t).1.lower (l := 1) le_top).ev (by simp))] with θ hb hk
  unfold T
  rw [pd_inr _ hb.diff1, pd_inr _ hk.diff1]
  exact pd_clm i (apply ℝ ℝ (h (p.phi (node t θ))))
    ((CAt.thenPost (contDiffAt_const.prodMk contDiffAt_id) hk).diff1)

/-- Normalize the free time-time component to deliver the desired Hamiltonian. -/
lemma prescribed {f : ℝ → ℂ} (hf : SmoothTw p.L z f) :
    ∃ u, SmoothTw p.L z u ∧ ∀ t i,
      tap p g (X.cons t o, 0) (ten.part i (u t)) = scalar.part i (f t) := by
  let b t := tap p g (X.cons t o, 0) tick
  have hcd : ContDiff ℝ ∞ b := by
    have h : ContDiff ℝ ∞ (fun t => tap p g (X.cons t o, 0)) :=
      post (show ContDiff ℝ ∞ (fun t => (X.cons t o, (0 : X 2))) by fun_prop)
        (fun t => (s.tap_good t).1)
    exact h.clm_apply contDiff_const
  have hn t : b t ≠ 0 := (s.tap_good t).2.ne'
  let L t := (b t)⁻¹ • toSpanSingleton ℝ tick
  have hl : ContDiff ℝ ∞ L := (hcd.inv hn).smul contDiff_const
  have hp : Function.Periodic L p.L := by
    intro t; unfold L b; rw [s.tap_period]
  refine ⟨_, ((hf.hue scalar).app hl hp).both ten, fun t i => ?_⟩
  rw [Dye.read]
  unfold L
  rw [smul_apply, toSpanSingleton_apply, map_smul, map_smul]
  change (b t)⁻¹ * (_ * b t) = _
  rw [mul_comm _ (b t), inv_mul_cancel_left₀ (hn t)]
  rfl

/-- Pulse of arbitrary degree, prescribing the adjacent chosen pure positions
and with angular and pure components vanishing below. The free pair in the wave jet solution
is crucial here. -/
lemma pulse (r d : ℕ) {f : Steer.Key → ℝ → ℂ}
    (hf : ∀ k, SmoothTw p.L z (f k)) :
    ∃ y ∈ drives p g z, SmoothTw p.L z y ∧
      (∀ t (a : AM (c.N+1)), a.deg < d → (y t).1 (.pure a) = 0) ∧
      (∀ t (a : AM c.N) i, a.deg < d → (y t).1 (.angular i a) = 0) ∧
      (∀ t (a : AM (c.N+1)), a.deg = d → a.l = r ∨ a.l = r+1 →
        (y t).1 (.pure a) = f (axisKey a) t) := by
  choose u hu eu using fun k => s.prescribed (hf k)
  obtain ⟨h, hh, v, e⟩ := s.toNull.solve r d
    (f := 0) (q := 0) (fun _ => .zero) (fun _ => .zero)
    (fun _ _ => rfl) (fun _ _ => rfl) hu
  have vi i : Vanish o d ((ten.part i ∘ h) ∘ p.phi) := v.clm _
  have ei t i k : scalar.part i ((driveC p g h t).1 k) =
      (drive p g (ten.part i ∘ h) t).1 k := by
    change ((shape c).part i (driveC p g h t)).1 k = _
    rw [driveC, Dye.read]
  refine ⟨_, ⟨h, hh, rfl⟩, s.drive_twist hh, fun t a ha => scalar.ext fun i => ?_,
    fun t a j ha => scalar.ext fun i => ?_, fun t a ha hr => scalar.ext fun i => ?_⟩
  · rw [ei, s.pure (vi i) a ha.le, map_zero, read, (vi i).eq_zero (by rwa [axis_deg]), map_zero]
  · rw [ei, s.angular (vi i) a ha, map_zero]
  · have q : read p (axisKey a) (ten.part i ∘ h) t =
        ten.part i (read p (axisKey a) h t) :=
      congrFun (jet_clm v.along (ten.part i) _) t
    rw [ei, s.pure (vi i) a ha.le, q, e _ (by rwa [axis_deg]) rfl hr, eu]

/-- The pulse supplies the pair and pure cases; speed supplies the neutral case. -/
lemma controls (hv : Speed p g) :
    Controls p.L z (coeff p g) (drives p g z) where
  zero := by
    refine ⟨0, Mute.zero s.toNull, ?_⟩
    funext t; apply (shape c).ext; intro i
    rw [driveC, Dye.read, Pi.zero_apply, map_zero, show ten.part i ∘ (0 : Tensor ℂ) = (0 : TenF) from
      funext fun _ => map_zero _]
    exact Frame.drive_zero ..
  neutral h := by subst z; exact s.unit hv
  pure _ a _ f hf := by
    obtain ⟨y, m, smooth, v, _, e⟩ := s.pulse a.l a.deg (f := fun _ => f) (fun _ => hf)
    exact ⟨y, m, smooth, v, fun t => e t a rfl (Or.inl rfl)⟩
  pair _ a i _ f hf := by
    let q (k : Steer.Key) := if k.a = (a.inc i).l then f else 0
    have hq k : SmoothTw p.L z (q k) := by
      unfold q; split
      · exact hf
      · exact .zero
    obtain ⟨y, m, smooth, v, u, e⟩ := s.pulse a.l (a.deg+1) hq
    refine ⟨y, m, smooth, fun t b hb => v t b (by omega), fun t j => ?_,
      fun t => u t a i (by omega)⟩
    have hd : (a.inc j).deg = a.deg + 1 := by
      fin_cases j <;> simp [AM.inc, AM.deg] <;> omega
    have hr : (a.inc j).l = a.l ∨ (a.inc j).l = a.l + 1 := by
      fin_cases j <;> simp [AM.inc]
    rw [e t _ hd hr]
    fin_cases i <;> fin_cases j <;> simp [q, axisKey, AM.inc]

end Tangent

/-! ## At the station -/

namespace AtStation
open scoped Source.Config

open Set
open Cyl (tube focus)

variable [c.Ready]

lemma arity_limit (c : Config) [c.Ready] :
    (c.arity : ℕ∞)+1+2 ≤ ((c.W / 10 : ℕ) : ℕ∞) := by budget c []

lemma arity_slack (c : Config) [c.Ready] :
    (c.arity : ℕ∞)+1+2 ≤ c.W := by budget c []

variable {s : Station c} (h : s.Good)
include h

lemma jets (hg : Model s.orbit g) t :
    JEq (s.orbit.ray t) (c.arity+1+2) g s.orbit.g :=
  ⟨(hg.smooth t).lower le_top,
   (h.inner _ (h.ray_tube t)).lower ((arity_slack c).trans (Nat.cast_le.mpr c.W_mid)),
   fun w hw => hg.jets w (by exact_mod_cast hw.trans (arity_limit c)) t⟩

open Wedge

omit [c.Ready] h in
private lemma skew {m : Mat 4} (ht : Temporal m) (hv : axialV m = 0) :
    (∀ i, (Wave.wpOf m).c 0 i = 0) ∧
    (∀ i, (Wave.wpOf m).c i 0 = 0) ∧
    (∀ i : Fin 2, (Wave.wpOf m).c i.succ i.succ ≠ 0) := by
  have row i : (Wave.wpOf m).c 0 i = 0 := by
    have h := ell_1succ ht i
    rw [hv, show (1 : Fin 4) = Fin.succ 0 from rfl] at h
    simpa only [Wave.WP.ell, Fin.cons_succ, X.cons_succ, Pi.neg_apply, Pi.zero_apply,
      zero_mul, mul_zero, add_zero, neg_eq_zero] using h
  refine ⟨row, fun i => (ht.wpOf_good.1 ..).trans (row i), ?_⟩
  intro i
  have hn : axis (X 2) i ≠ 0 := fun e => by simpa using congrFun e i
  have hd := (wing_ell_pos ht hv).pos _ hn
  rw [Mat.bil_axis_axis] at hd
  simpa [wing, Wave.WP.ell] using hd.ne'

/-- Axial symbol conditions come from alignment, slots
regularity from the upgraded station deck. -/
lemma tangent (hg : Model s.orbit g) : Tangent s.orbit g := by
  have axial t :
      (∀ i, (onRay s.orbit g t).c 0 i = 0) ∧
      (∀ i, (onRay s.orbit g t).c i 0 = 0) ∧
      (∀ i : Fin 2, (onRay s.orbit g t).c i.succ i.succ ≠ 0) := by
    have e : onRay s.orbit g t = Wave.wpOf (s.orbit.aligned (X.cons t focus)) := by
      rw [onRay, (jets h hg t).value]; rfl
    have h0 := h.winds.aligned_temporal (X.cons t focus) (by
      -- Axis at radius 0.25
      change Cyl.rad _ ≤ _
      norm_num [Cyl.rad, Cyl.len_focus])
    have h1 := h0.eventually_temporal.self_of_nhds
    rw [e]
    refine skew h1 (axialV_zero (g := fun x => s.orbit.aligned (X.cons t x)) ?_ h1 (h.winds.skew_zero t))
    have he : 1 ≤ (8 * c.N : ℕ∞) := by budget c []
    exact CAt.thenPost (show CAt 1 (X.cons t) focus from
      (show ContDiff ℝ (↑(1 : ℕ∞)) _ by fun_prop).contDiffAt) (h0.smooth.lower he)
  obtain ⟨D, deck, _⟩ := h.exists_deck
  have slots_cd : ContDiff ℝ ∞ s.slots :=
    contDiff_iff_contDiffAt.mpr fun t => deck.slots t (mem_univ _)
  exact {
    toCharts := deck.charts
    pos := h.pos
    data := fun t => Voice.base_reg h _ (h.ray_tube t)
    data_per := Voice.periodic_base h
    smooth := hg.smooth
    per := hg.periodic
    tem := fun t => by rw [(jets h hg t).value]; exact h.temporal_inner (h.ray_tube t)
    row := fun t => (axial t).1
    col := fun t => (axial t).2.1
    nonzero := fun t => (axial t).2.2
    jets := fun t => (jets h hg t).lower le_self_add
    good := h.source
    large := by budget c []
    slots_per := h.solves.periodic.slots
    slots_der := fun t => h.solves.sol.slots t trivial
    slots_cd := slots_cd
    stable := Voice.voiceStable h }

private lemma adjusts (hc : s.Controlled) (v : Rates) :
    ∃ (u : Feed ℝ) (x : Run c ℝ), s.orbit.LinOrbit u x ∧ u.force = 0 ∧ Valid u.profile ∧ u.rates = v := by
  obtain ⟨n, a, ha⟩ := Play.Controlled.grid hc h.host
  have he : Box ∅ := ⟨isCompact_empty, fun _ => False.elim⟩
  obtain ⟨b⟩ := h.host.branch (move := true) ha (fun _ => h.tune) he
  let e : Param s.orbit n ∅ := ((v, 0, 0), 0)
  obtain ⟨x, hx, _⟩ := b.deriv h.host ha (fun _ => h.tune) he e
  let z := fderiv ℝ b.knob 0 e
  have hs : Dose.send true e.1 = Feed.ofSpeed v := rfl
  rw [hs] at hx
  refine ⟨_, x, hx, add_zero _, ?_, add_zero _⟩
  change Valid (0 + a.knob z)
  rw [zero_add]
  exact ha.valid z

/-- Vary rates arbitrarily. Correct higher jets without affecting slot equations. -/
lemma speed (hg : Model s.orbit g) (hc : s.Controlled) : Speed s.orbit g := by
  intro v
  choose u x hx hf hp v_eq using (fun i => adjusts h hc (v i))

  -- Smooth periodic representatives.
  have rep i := h.jets_linOrbit (hp i) (hf i) (hx i)
  choose a cd per ea using fun i => (rep i).2
  let H y := ten.both fun i => (x i).g y
  let A y := ten.both fun i => a i y
  have ei i : ten.part i ∘ H = (x i).g := funext fun _ => ten.read i _
  have hA : SmoothTw (X.cons s.L 0) 1 A :=
    ⟨ten.both.contDiff.comp (contDiff_pi.mpr cd), fun y => by
      rw [one_smul]; exact congrArg ten.both (funext fun i => per i y)⟩
  have e t : JEq (s.orbit.ray t) (c.arity+1+2) A H := by
    refine jeq_clm (JEq.pi fun i => ?_) ten.both
    have hr := (hx i).lin.reg.g
    rw [h.lab_univ] at hr
    exact ⟨CAt.lower (cd i).contDiffAt le_top,
      (hr _ (h.ray_tube t)).lower (arity_slack c),
      fun w hw => (ea i w (by exact_mod_cast hw.trans (arity_slack c)) t).symm⟩

  -- Wave and Lorenz equations near ray; Lorenz uses constraint stability.
  have near t : tube 1 ∈ 𝓝 (s.orbit.ray t) :=
    mem_interior_iff_mem_nhds.mp ((h.solves.charts.pose_valid t).event_inside t)
  have mist := h.host.settings.mist h.solves.periodic.slots
  have we t : wave s.orbit s.orbit.g H =ᶠ[𝓝 (s.orbit.ray t)] 0 := by
    have h2 : CAt 2 H (s.orbit.ray t) := (e t).right.lower le_add_self
    filter_upwards [near t, (mist t).ev, h2.ev (by simp)] with y hy my h2
    apply ten.ext
    intro i
    rw [wave_part _ (h.temporal_inner hy) h2, ei, Pi.zero_apply, map_zero]
    have hw := (hx i).lin.wave
    rw [h.lab_univ, hf] at hw
    exact (my.linF _ _).symm.trans (hw hy)
  have lo t : lorenz s.orbit s.orbit.g H =ᶠ[𝓝 (s.orbit.ray t)] 0 := by
    filter_upwards [near t, (mist t).ev] with y hy my
    apply vec.ext
    intro i
    rw [← Function.comp_apply (f := vec.part i), lorenz_part, ei, Pi.zero_apply, map_zero]
    have hw := h.linOrbit_linC (hx i) (by rw [hf]; exact fun _ _ => rfl)
    exact (my.linC _ _).symm.trans (hw hy)

  -- Now correct.
  have tan := tangent h hg
  have jets := jets h hg
  rw [← Nat.cast_add_one] at jets e
  obtain ⟨j, hj, ej⟩ := tan.neutral jets ⟨A, hA, e⟩ we lo
  refine ⟨j, _, hj, ⟨fun i => (rep i).1, fun i t => ?_⟩, fun i t => ?_⟩
  · rw [(hx i).slots, PBH.spin_one]
  · have q : JEq (s.orbit.ray t) (c.arity+1) (ten.part i ∘ j) (x i).g := by
      rw [← ei, ← Nat.cast_add_one]
      exact jeq_clm (ej t) _
    rw [← v_eq, ← tan.velocity_actual _ _ q]
    exact (hx i).lin.slots t trivial

theorem strong (hc : s.Controlled) : Strong s.orbit := by
  intro g hg z hz f b q hf hb hq
  have tan := tangent h hg
  have controls := tan.controls (z := z) (speed h hg hc)
  -- First solve the wave/constraint jet problem.
  obtain ⟨i, hi⟩ := tan.toNull.plays hf hq
  -- Then solve for slots by adding a homogeneous solution.
  obtain ⟨j, x, hj, hx, dx⟩ := tan.steer hz controls hi.twist hb
  have sol := hi.add hj tan.toNull
  exact ⟨(i+j, x), ⟨sol.twist, hx⟩, sol.plays, dx, sol.constraint⟩

end AtStation

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Steer
