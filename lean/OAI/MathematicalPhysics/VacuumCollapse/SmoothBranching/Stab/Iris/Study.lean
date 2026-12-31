module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.ComoveAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Iris.Fuse
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.IVPigmentPhase
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.IVIrisTriFlow
import Mathlib.MeasureTheory.Function.JacobianOneDim
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEBanach
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Sky.Flight
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Zoom.Flow
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Iris

open Stabilization

/-! # Comparing the phase integrals -/

set_option autoImplicit false

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching Stabilization.Branching.Stab

open Ultra Filter Set
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

/-!
## Ray dictionary under reciprocal compactification

* A labeled physical ray gives a folded solution right up to past
  infinity when the folded vector field is C¹ at the label.
* Conversely a folded solution, with physical domain checked at
  finite times, gives a physical ray over the whole interval.
* The past phase integral of a wave is also read off from the
  compactified flow.
-/

section Dictionary

namespace Fold

variable {T s u x : ℝ}

lemma pos (h : s < T) : 0 < b T s := inv_pos.mpr (sub_pos.mpr h)
lemma t_b : t T (b T s) = s := by simp [b, t]

lemma t_mono : MonotoneOn (t T) (Ioi 0) := fun _ hx _ _ h =>
  sub_le_sub_left (inv_anti₀ hx h) _

lemma b_le (h : s ≤ u) (hu : u < T) : b T s ≤ b T u :=
  inv_anti₀ (sub_pos.mpr hu) (sub_le_sub_left h T)

lemma t_le (hs : s < T) (hx : x ∈ Ioc 0 (b T s)) : t T x ≤ s :=
  (t_mono hx.1 (pos hs) hx.2).trans_eq t_b

lemma t_deriv (hx : 0 < x) : HasDerivAt (t T) (x⁻¹ ^ 2) x := by
  simpa [div_eq_mul_inv] using! ((hasDerivAt_id' x).inv hx.ne').const_sub T

open MeasureTheory in
lemma integral {F G : ℝ → ℝ} (hs : s < T)
    (hg : ContinuousOn G (Icc 0 (b T s)))
    (he : ∀ x ∈ Ioc 0 (b T s), G x = x⁻¹ ^ 2 • F (t T x)) :
    IntegrableOn F (Iic s) ∧ (∫ x in Iic s, F x) = ∫ y in 0..b T s, G y := by
  have him : t T '' Ioc 0 (b T s) = Iic s :=
    Set.Subset.antisymm (image_subset_iff.mpr fun _ hx => t_le hs hx)
      (fun u hu => ⟨_, ⟨pos (lt_of_le_of_lt hu hs), b_le hu hs⟩, t_b⟩)
  have hd : ∀ x ∈ Ioc 0 (b T s),
      HasDerivWithinAt (t T) ((fun y : ℝ => y⁻¹ ^ 2) x) (Ioc 0 (b T s)) x :=
    fun _ hx => (t_deriv hx.1).hasDerivWithinAt
  have hm : MonotoneOn (t T) (Ioc 0 (b T s)) := t_mono.mono Ioc_subset_Ioi_self
  rw [← him, integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn measurableSet_Ioc hd hm,
    integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioc hd hm,
    intervalIntegral.integral_of_le (pos hs).le]
  exact ⟨(hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun he measurableSet_Ioc,
    (setIntegral_congr_fun measurableSet_Ioc he).symm⟩

end Fold

open Bichar SmoothBranching.Stab.Port Stabilization.Branching.Stab.Port SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Frame Ultra.Frame

local notation "Q" => Ten ℝ

variable {a : ℕ}

def sharp : ((ℝ × Phase) →L[ℝ] ℝ) →L[ℝ] Phase :=
  Zoom.Stage.vecL.comp
    (ContinuousLinearMap.precomp ℝ (ContinuousLinearMap.inr ℝ ℝ Phase))

def drive (H : ℝ × Phase → ℝ) (p : ℝ × Phase) := sharp (fderiv ℝ H p)

lemma drive_cd {H : ℝ × Phase → ℝ} {p : ℝ × Phase} (h : ContDiffAt ℝ 2 H p) :
    ContDiffAt ℝ 1 (drive H) p :=
  sharp.contDiff.contDiffAt.comp p (h.fderiv_right (by norm_num))

open Fold

variable {T x : ℝ}

lemma slice {x : ℝ} {l : Phase} {H : ℝ × Phase → ℝ}
    (h : DifferentiableAt ℝ H (x, l)) :
    drive H (x, l) = Zoom.Stage.vecL (fderiv ℝ (fun q => H (x, q)) l) := by
  have hp : HasFDerivAt (fun q => (x, q)) (ContinuousLinearMap.inr ℝ ℝ Phase) l :=
    (hasFDerivAt_const x l).prodMk (hasFDerivAt_id l)
  have he := (h.hasFDerivAt.comp l hp).fderiv
  rw [Function.comp_def] at he
  rw [he]; rfl

lemma drive_pos {H : ℝ × Phase → ℝ} {l : Phase} (hx : 0 < x)
    (h : ContDiffAt ℝ 2 H (t T x, l)) :
    ContDiffAt ℝ 1 (drive (wrap T H)) (x, l) ∧
      drive (wrap T H) (x, l) =
        x⁻¹ ^ 2 • hamVec (fderiv ℝ (fun q => H (t T x, q)) l) := by
  have hc : ContDiffAt ℝ 2 (wrap T H) (x, l) := by
    have hi : ContDiffAt ℝ 2 (fun y => y.1⁻¹) (x, l) := contDiffAt_fst.inv hx.ne'
    have hp : ContDiffAt ℝ 2 (Fold.past T) (x, l) :=
      (contDiffAt_const.sub hi).prodMk contDiffAt_snd
    exact ((hi.pow 2).smul (h.comp (f := Fold.past T) (x, l) hp)).congr_of_eventuallyEq
      (wrap_pos hx)
  refine ⟨drive_cd hc, ?_⟩
  have he : (fun q => wrap T H (x, q)) = x⁻¹ ^ 2 • fun q => H (t T x, q) :=
    funext fun _ => ite_eq_left hx
  rw [slice (hc.differentiableAt (by norm_num)), he, fderiv_const_smul_field,
    Pi.smul_apply, map_smul]
  rfl

namespace Lens

@[expose] public def Mounted (o : Lens a) (r : Rates) : Prop := ∃ P, Aligned P o.g r o.s

/-- Unfolded ray is in physical domain. -/
@[expose] public def Safe (o : Lens a) (r : Rates) (p : ℝ × Phase) : Prop :=
  (p.1, ofComoving r o.s p.1 p.2) ∈ Bichar.domain o.g

def wheel (o : Lens a) (r : Rates) (T : ℝ) :=
  odeC (drive (wrap T (o.ham r)))

def start (o : Lens a) (r : Rates) (z : Sky) : Phase :=
  comoving r o.s z.t z.phase

/-- Comoving physical ray from `z`. -/
@[expose] public def path (o : Lens a) (r : Rates) (z : Sky) (u : ℝ) : Phase :=
  comoving r o.s u (Bichar.ray o.g z.t z.phase u)

variable {o : Lens a} {r : Rates} {z : Sky}

lemma wheel_good (o : Lens a) (r : Rates) (T : ℝ) : (o.wheel r T).Good :=
  odeC_good _

lemma path_start : o.path r z z.t = o.start r z :=
  congrArg _ (Evolution.flow_self ..)

lemma ham_moving (ho : o.Mounted r) :
    o.ham r = Function.uncurry (movingH o.g r o.s) := by
  obtain ⟨_, h⟩ := ho
  funext p
  rw [ham, (h.hasDerivAt p.1).deriv]; rfl

variable [ComoveAPI] (ho : o.Mounted r)
include ho

lemma Mounted.motion : Motion o.g r o.s := ho.elim fun _ h => ComoveAPI.motion h

lemma Mounted.safe {u : ℝ} (hl : Lives o.g z.t z.phase u) :
    o.Safe r (u, o.path r z u) := by
  unfold Safe path
  simpa only [ho.motion.left u _] using hl.finish

lemma Mounted.nonzero {u : ℝ} (hl : Lives o.g z.t z.phase u) : (o.path r z u).2 ≠ 0 :=
  ((ho.motion.domain _ _).mp (ho.safe hl)).2

lemma node (hx : 0 < x) (hl : Lives o.g z.t z.phase (t T x)) :
    ContDiffAt ℝ 1 (drive (wrap T (o.ham r))) (x, o.path r z (t T x)) ∧
    HasDerivAt (o.path r z ∘ t T) (drive (wrap T (o.ham r)) (x, o.path r z (t T x))) x := by
  have h := drive_pos (T := T) (l := o.path r z (t T x)) hx (ho.motion.cd (ho.safe hl))
  rw [ham_moving ho]
  refine ⟨h.1, ?_⟩
  rw [h.2]
  exact (ho.motion.deriv hl).scomp _ (t_deriv hx)

/-- Physical finite interval → folded solution. -/
lemma Mounted.forward (hz : z.t < T) (hx : 0 < x) (hl : Lives o.g z.t z.phase (t T x)) :
    (o.wheel r T).Lives (b T z.t) (o.start r z) x ∧
    (o.wheel r T).flow (b T z.t) (o.start r z) x = o.path r z (t T x) := by
  have hsub : uIcc (b T z.t) x ⊆ Ioi 0 := ordConnected_Ioi.uIcc_subset (pos hz) hx
  have hs : (o.wheel r T).Sol (o.path r z ∘ t T) (uIcc (b T z.t) x) := by
    intro y hy
    have hm := (t_mono (T := T)).mono hsub |>.image_uIcc_subset (mem_image_of_mem _ hy)
    rw [t_b] at hm
    have h := node ho (hsub hy) (hl.sub hm)
    exact ⟨h.1, h.2.hasDerivWithinAt⟩
  have he : (o.path r z ∘ t T) (b T z.t) = o.start r z := by
    rw [Function.comp_apply, t_b, path_start]
  refine ⟨⟨_, hs, he⟩, ?_⟩
  rw [← he]
  exact (wheel_good ..).eq_of_sol isPreconnected_uIcc hs left_mem_uIcc right_mem_uIcc

/-- A labeled physical solution reaches past infinity in folded time. -/
lemma Mounted.label {l : Phase} (hl : Label o.g r o.s z.t z.phase l) (hz : z.t < T)
    (hc : ContDiffAt ℝ 1 (drive (wrap T (o.ham r))) (0, l)) :
    (o.wheel r T).Lives (b T z.t) (o.start r z) 0 ∧
    (o.wheel r T).flow (b T z.t) (o.start r z) 0 = l := by
  have hev : ∀ᶠ x in 𝓝[>] (0 : ℝ),
      (o.wheel r T).Lives (b T z.t) (o.start r z) x ∧
      (o.wheel r T).flow (b T z.t) (o.start r z) x = o.path r z (t T x) :=
    ((t_bot T).eventually (eventually_le_atBot z.t) |>.and self_mem_nhdsWithin).mono
      fun _ hx => ho.forward hz hx.2 (hl.lives _ hx.1)
  have ht : Tendsto ((o.wheel r T).flow (b T z.t) (o.start r z)) (𝓝[>] 0) (𝓝 l) :=
    (hl.tendsto.comp (t_bot T)).congr' (hev.mono fun _ h => h.2.symm)
  have hg := o.wheel_good r T
  have hv := hg.lives_of_mapClusterPt (hev.mono fun _ h => h.1) (tendsto_id'.mpr nhdsWithin_le_nhds)
    ht.mapClusterPt hc
  exact ⟨hv, tendsto_nhds_unique ((hg.continuousAt_flow hv).mono_left nhdsWithin_le_nhds) ht⟩

-- Conversely, near each safe point in a folded trajectory, unfolding
-- agrees locally with a physical ray: apply 'forward' to short physical
-- rays there, and use uniqueness.

lemma restart {l : Phase} {s u : ℝ} (hs : s < T) (hu : u < T)
    (hl : Lives o.g s (ofComoving r o.s s l) u) :
    (o.wheel r T).Lives (b T s) l (b T u) ∧
    (o.wheel r T).flow (b T s) l (b T u) =
      comoving r o.s u (Bichar.ray o.g s (ofComoving r o.s s l) u) := by
  let z := Sky.ofPhase s (ofComoving r o.s s l)
  have hs' : z.t = s := by simp [z, Sky.ofPhase, Sky.t]
  have he : z.phase = ofComoving r o.s s l := by simp [z, Sky.ofPhase, Sky.phase]
  have h := ho.forward (z := z) (hs'.trans_lt hs) (pos hu)
  unfold start path at h
  rw [hs', he, t_b, ho.motion.right] at h
  exact h hl

/-- Folded trajectory from a sky point. -/
def orbit (o : Lens a) (r : Rates) (T : ℝ) (z : Sky) : ℝ → Phase :=
  (o.wheel r T).flow (b T z.t) (o.start r z)

lemma turn {s : ℝ} (hs : s < T)
    (hl : (o.wheel r T).Lives (b T z.t) (o.start r z) (b T s))
    (hd : o.Safe r (s, o.orbit r T z (b T s))) :
    HasDerivAt (fun u => ofComoving r o.s u (o.orbit r T z (b T u)))
      (Bichar.field o.g (s, ofComoving r o.s s (o.orbit r T z (b T s)))) s := by
  let e := ofComoving r o.s s (o.orbit r T z (b T s))
  have hl₀ : Lives o.g s e s := lives_refl hd
  have hder := Lives.deriv hl₀
  rw [ray_self] at hder
  apply hder.congr_of_eventuallyEq
  have hev := ((good o.g).isOpen_life s e).mem_nhds hl₀
  have G := o.wheel_good r T
  filter_upwards [eventually_lt_nhds hs, hev] with u hu hv
  obtain ⟨hw, he⟩ := restart ho hs hu hv
  have he' : o.orbit r T z (b T u) = comoving r o.s u (Bichar.ray o.g s e u) :=
    (G.flow_flow hl ((G.lives_flow hl).mp hw)).symm.trans he
  rw [he', ho.motion.left]

lemma Mounted.phase {v : V 4 → Q} (hz : z.t < T)
    (hl : (o.wheel r T).Lives (b T z.t) (o.start r z) 0)
    (hd : ∀ x ∈ Ioc 0 (b T z.t), o.Safe r (t T x, o.orbit r T z x))
    (hc : ∀ x ∈ Icc 0 (b T z.t), ContinuousAt (wrap T (o.flux r v)) (x, o.orbit r T z x)) :
    PastOK o.g o.q v z ∧
      Iris.past o.g o.q v z = ∫ x in 0..b T z.t, wrap T (o.flux r v) (x, o.orbit r T z x) := by
  have G := o.wheel_good r T
  have hw := G.uIcc_life hl
  rw [uIcc_of_ge (pos hz).le] at hw
  have lives (s : ℝ) (hs : s ≤ z.t) : Lives o.g z.t z.phase s := by
    refine ⟨fun u => ofComoving r o.s u (o.orbit r T z (b T u)), ?_, ?_⟩
    · rw [uIcc_of_ge hs]
      intro u hu
      have hut := hu.2.trans_lt hz
      have hx : b T u ∈ Ioc 0 (b T z.t) := ⟨pos hut, b_le hu.2 hz⟩
      have hd := hd _ hx
      rw [t_b] at hd
      exact ⟨hd, (turn ho hut (hw (Ioc_subset_Icc_self hx)) hd).hasDerivWithinAt⟩
    · dsimp only
      rw [orbit, Evolution.flow_self, start, ho.motion.left]
  let F (s : ℝ) := Sky.rhs o.g (Sky.variation o.q v) (z.atTime o.g s)
  let J (x : ℝ) := wrap T (o.flux r v) (x, o.orbit r T z x)
  have hJ : ContinuousOn J (Icc 0 (b T z.t)) := fun x hx =>
    ((hc x hx).comp (f := fun x => (x, o.orbit r T z x))
      (continuousAt_id.prodMk (G.continuousAt_flow (hw hx)))).continuousWithinAt
  have he (x) (hx : x ∈ Ioc 0 (b T z.t)) : J x = x⁻¹ ^ 2 • F (t T x) := by
    have he : o.orbit r T z x = o.path r z (t T x) :=
      (ho.forward hz hx.1 (lives _ (t_le hz hx))).2
    unfold J
    rw [he, wrap, ite_eq_left hx.1]
    unfold flux ray Fold.past path
    dsimp only
    rw [ho.motion.left]; rfl
  have ⟨hi, he⟩ := Fold.integral hz hJ he
  exact ⟨⟨lives, hi⟩, he⟩

end Lens

end Dictionary

/-!
## Comparing phases on a past ray

`Study` gives local hypotheses along the arc (in comoving
coordinates, near the compactified *base* ray). We have folded
the ODE coefficients and have a favorable comparison of them
there. Propagate through the ODE on a compact interval, then read
off the original past integrals. Only the top and base layers are
geometric.
-/

@[expose] public section Study

open Pigment Pigment.Tri Pigment.Tri.Layer Lens Fold
open Bichar SmoothBranching.Stab.Port Stabilization.Branching.Stab.Port SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Frame Ultra.Frame

local notation "Q" => Ten ℝ

variable {a : ℕ}

/-- Halo in the tube, including near past infinity. -/
def Along (o : Lens a) (r : Rates) (z : Sky) (l : Phase) (p : Hy (ℝ × Phase)) : Prop :=
  (∃ u ≤ z.t, Near (𝓝 (u, o.path r z u)) p) ∨
    (Near atBot p.1 ∧ Near (𝓝 l) p.2)

structure Study (σ : Laser.Scale) (k : ℕ) (r : Rates) (O : Lens a)
    (z : Sky) (l : Phase) (o : Triple (Lens a)) (v : Triple (V 4 → Q)) : Prop where
  pos : 0 < k
  slow : Slow r a
  mounted : O.Mounted r
  label : Label O.g r O.s z.t z.phase l
  fixed : Ev (o lo = O)
  hi_mounted : Ev ((o hi).Mounted r)
  base_safe {p : Hy (ℝ × Phase)} : Along O r z l p → Ev (O.Safe r p)
  hi_safe {p : Hy (ℝ × Phase)} : Along O r z l p → Ev ((o hi).Safe r p)
  stack {p : Hy (ℝ × Phase)} : Along O r z l p → ∃ C, Stack σ (k+2) r o v p C

variable {σ : Laser.Scale} {k : ℕ} {r : Rates}
  {z : Sky} {l : Phase} {O : Lens a} {o : Triple (Lens a)} {v : Triple (V 4 → Q)}

lemma Along.aim [ComoveAPI] {p : Hy (ℝ × Phase)} (h : Along O r z l p)
    (hm : O.Mounted r) (hl : Label O.g r O.s z.t z.phase l) : Aimed p := by
  rcases h with ⟨u, hu, h⟩ | ⟨h₁, h₂⟩
  · exact .inl ⟨_, h, hm.nonzero (hl.lives u hu)⟩
  · exact .inr ⟨h₁, _, h₂, hl.pos⟩

namespace Study
open SmoothBranching.Extensions Ultra.Extensions

variable (h : Study σ k r O z l o v)

-- Comparison for the startup transformation from physical data to
-- folded initial data. This only uses the slots at finite times.

def kick (r : Rates) (w : Slot a × Sky) :=
  r.dilPhase (-w.2.t) (w.1.back w.2.phase)

lemma kick_cd {w : Slot a × Sky} (hw : w.1.OK) :
    ContDiffAt ℝ ∞ (kick r) w := by
  have ht := Sky.cd_t.contDiffAt (n := ∞) |>.comp w contDiffAt_snd
  have hp := Sky.cd_phase.contDiffAt (n := ∞) |>.comp w contDiffAt_snd
  have hx := Slot.cd_inv contDiffAt_fst hp.fst hw
  have hD := Slot.cd_DX contDiffAt_fst hx
  have hl := hx.prodMk (hD.matrix_transpose.matrix_mulVec hp.snd)
  exact Frame.Zoom.cd_dilPhase.contDiffAt.comp w
    ((contDiffAt_const (c := r)).prodMk (ht.neg.prodMk hl))

include h

private lemma slots : Halo σ (gain σ a r) k (fun i => (o i).s) z.t := by
  refine fuse fun y hy => ?_
  let p : Hy (ℝ × Phase) := (y, O.path r z z.t)
  obtain ⟨C, g⟩ := h.stack (p := p) (.inl ⟨z.t, le_rfl, hy.prodMk (.const _)⟩)
  have e (i j) : ‖(o i).s y - (o j).s y‖ ≲ ‖(o i).scan r p - (o j).scan r p‖ := by
    refine .of_abs_le (.of_forall ?_)
    intro
    rw [abs_norm, abs_norm, Prod.norm_def]
    exact (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨fun m => ?_, fun m => ?_, ?_, ?_, ?_, g.slot⟩
  · exact ((g.lower m).clear.slot.of_le (by omega)).jet
  · exact ((g.middle m).clear.slot.of_le (by omega)).jet
  · exact (g.higher.clear.slot.of_le (by omega)).jet
  · exact (σ.sub.of_bound (e _ _)).trans (g.slow.trans (h.slow.gain_bound σ))
  · exact fun he => g.fast (he.trans (σ.poly.of_bound (e _ _)))

variable {y : Hy Sky}

private lemma boot (hy : Near (𝓝 z) y) :
    At σ (gain σ a r) k (fun i => (o i).start r) y ∧
    Near (𝓝 (O.start r z)) ((o lo).start r y) := by
  obtain ⟨_, hm⟩ := h.mounted
  have ht := hy.map_nhds Sky.continuous_t.continuousAt
  have hs := (h.slots y.t ht).pre (g := Sky.t)
    (.of_near (.of_forall fun _ => Sky.cd_t.contDiffAt) hy)
  have hp := hs.prodMk (.standard hy (.of_forall fun _ => contDiffAt_id))
  have ns := ht.map_nhds (hm.hasDerivAt z.t).continuousAt
  have ns' : Near (𝓝 (O.s z.t)) ((o lo).s y.t) := ns.congr (h.fixed.mono fun e => by rw [e])
  have hc : ∀ᶠ w in 𝓝 (O.s z.t, z), ContDiffAt ℝ ∞ (kick r) w :=
    (continuousAt_fst.eventually ((hm.good z.t).ok.eventually)).mono fun _ => kick_cd
  exact ⟨hp.post (h.slow.gain_small σ) (ns'.prodMk hy) hc,
    (ns'.prodMk hy).map_nhds hc.self_of_nhds.continuousAt⟩

variable {T : ℝ} {P : ℝ × Phase} {i : Layer}

local notation "δ" => gain σ a r
local notation "F" => packed σ r o v T

-- Folded vector field and its evolution.

local notation "D" => (fun i => drive (fun p => Prod.fst (F i p)))
local notation "W" => (fun i => odeC (D i))

omit h in
private lemma pack_eq (hi : i ≠ mid) :
    Ev (F i = wrap T ((o i).feeds r (v i))) := by
  cases i
  · exact .of_forall rfl
  · contradiction
  · exact .of_forall rfl

omit h in
private lemma exact_fields (hi : i ≠ mid) :
    Ev (D i = drive (wrap T ((o i).ham r)) ∧
      (fun p => (F i p).2) = wrap T ((o i).flux r (v i))) := by
  filter_upwards [pack_eq (T := T) (o := o) (v := v) (r := r) (σ := σ) hi] with _ he
  rw [he]
  constructor
  · congr 1; funext p; unfold wrap; split <;> rfl
  · funext p; unfold wrap; split <;> rfl

private lemma field_fixed : Ev (D lo = drive (wrap T (O.ham r))) := by
  have g := exact_fields (σ := σ) (r := r) (T := T) (o := o) (v := v) (i := lo) (by nofun)
  filter_upwards [g, h.fixed] with _ ⟨g, _⟩ e using g.trans (by rw [e])

private def HaloArc (T : ℝ) (O : Lens a) (r : Rates) (z : Sky) (l : Phase) (P : ℝ × Phase) :=
  ∀ p : Hy (ℝ × Phase), Near (𝓝 P) p → Ev (0 < p.1) → Along O r z l (Fold.past T p)

omit h in
private lemma arc_zero : HaloArc T O r z l (0, l) := fun _ hp ht =>
  .inr ⟨(t_bot T).comp (hp.fst.within ht).tendsto, hp.snd⟩

variable [ComoveAPI] [InstantAPI]

private lemma pack (hp : HaloArc T O r z l P) :
    Halo σ δ (k+1) F P :=
  packed_halo h.slow fun p h₁ h₂ =>
    let ha := hp p h₁ h₂
    ⟨ha.aim h.mounted h.label, h.stack ha⟩

private lemma fields (hp : HaloArc T O r z l P) : Halo σ δ k D P :=
  fun p h₁ => (h.pack hp p h₁).fst.fderiv.map sharp

private lemma dom (hp : HaloArc T O r z l P) {p : Hy (ℝ × Phase)} (h₁ : Near (𝓝 P) p) (i) :
    Ev (ContDiffAt ℝ 1 (D i) p) := by
  have hc := ((h.fields hp p h₁).of_le (show 1 ≤ k from h.pos)).jet i
  simpa using hc.cd

variable (hz : z.t < T)
include hz

private lemma endpoint :
    (O.wheel r T).Lives (b T z.t) (O.start r z) 0 ∧ O.orbit r T z 0 = l := by
  have hc := h.dom (arc_zero (T := T)) (.const _) lo
  obtain ⟨_, hc, he⟩ := (hc.and h.field_fixed).exists_point
  rw [he] at hc
  exact h.mounted.label h.label hz hc

variable {x : ℝ}

private lemma arc (hx : x ∈ Icc 0 (b T z.t)) :
    HaloArc T O r z l (x, O.orbit r T z x) := by
  rcases eq_or_lt_of_le hx.1 with hx₀ | hx₀
  · subst x
    rw [(h.endpoint hz).2]; exact arc_zero
  have ht := t_le hz ⟨hx₀, hx.2⟩
  unfold orbit
  rw [(h.mounted.forward hz hx₀ (h.label.lives _ ht)).2]
  intro p hp _
  exact .inl ⟨_, ht, (hp.fst.map_nhds (t_deriv hx₀).continuousAt).prodMk hp.snd⟩

-- Propagate comparison along the whole arc. Endpoint in travel
-- can be any nearby folded time; life and jet control are joint
-- including dependence on it.

private lemma trip (hx : x ∈ Icc 0 (b T z.t)) {p : Hy (ℝ × Phase × ℝ)}
    (hp : Near (𝓝 (b T z.t, O.start r z, x)) p) :
    (∀ i, Ev (p ∈ (W i).flowSet) ∧ Near (𝓝 (O.orbit r T z x)) ((W i).flowMap p)) ∧
      At σ δ k (fun i => (W i).flowMap) p := by
  have hv := (wheel_good ..).uIcc_life (h.endpoint hz).1
  rw [uIcc_of_ge (Fold.pos hz).le] at hv
  refine travel (h.slow.gain_small σ) h.pos (fun i => (W i).domain) D (hv hx)
    ?_ (fun i => .of_forall (odeC_good _)) ?_ hp
  · refine h.field_fixed.mono fun he => ⟨?_, he⟩
    exact congrArg (fun d => (odeC d).domain) he
  · rw [uIcc_of_ge hx.2]
    intro t ht q hq
    have ha := h.arc hz (x := t) ⟨hx.1.trans ht.1, ht.2⟩
    exact ⟨h.dom ha hq, h.fields ha q hq⟩

-- Read source and integrate, still in folded coordinates. fee:
-- folded phase integrand for a given start; cost: total folded phase.
-- For pay_at, x is written len * u in preparation for integrating.

private def len (T : ℝ) (z : Sky) := b T z.t

private def toll (J : ℝ × Phase → ℝ) (e : Evolution Phase)
    (f : Sky → ℝ) (g : Sky → Phase) (z : Sky) (x : ℝ) :=
  J (x, e.flow (f z) (g z) x)

local notation "J" => (fun i p => Prod.snd (F i p))
local notation "fee" => (fun i => toll (J i) (W i) (len T) (Lens.start (o i) r))

local notation "cost" => (fun i => fun y => ∫ x in 0..len T y, fee i y x)

omit h [ComoveAPI] [InstantAPI] in
private lemma len_cd : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ (len T) y := by
  filter_upwards [Sky.continuous_t.continuousAt.eventually (eventually_lt_nhds hz)] with y hy
  exact (contDiffAt_const.sub Sky.cd_t.contDiffAt).inv (sub_ne_zero.mpr hy.ne')

private lemma pay_at (hy : Near (𝓝 z) y) (u : Hy ℝ) (hu : Ev (u ∈ Icc 0 1)) :
    At σ δ k (fun i => fun p : Sky × ℝ => fee i p.1 (len T p.1 * p.2)) (y, u) := by
  obtain ⟨u₀, hu₀, nu⟩ := isCompact_Icc.exists_near hu
  have np := hy.prodMk nu
  have ny := hy.map_nhds (len_cd hz).self_of_nhds.continuousAt
  have ns : Near (𝓝 (len T z * u₀)) (len T y * u) := ny.mul nu
  have hd := (Fold.pos hz).le
  have hx : len T z * u₀ ∈ Icc 0 (b T z.t) :=
    ⟨mul_nonneg hd hu₀.1, mul_le_of_le_one_right hd hu₀.2⟩
  have wp : SmoothJetAt σ.sub 1 Prod.fst (y, u) :=
    .of_near (.of_forall fun _ => contDiffAt_fst) np
  have jt := (At.standard (σ := σ) («δ» := δ) (k := k) hy (len_cd hz)).pre
    (g := Prod.fst) (x := (y, u)) wp
  have ju := jt.mul (.standard np (.of_forall fun _ => contDiffAt_snd))
  obtain ⟨jb, nb⟩ := h.boot hy
  have ja := jt.prodMk ((jb.pre (g := Prod.fst) (x := (y, u)) wp).prodMk ju)
  have na := ny.prodMk (nb.prodMk ns)
  have jf := ja.andThen (h.slow.gain_small σ) na (fun _ hn => (h.trip hz hx hn).2)
  have nf := ((h.trip hz hx na).1 lo).2
  have j := (ju.prodMk jf).andThen (h.slow.gain_small σ) (ns.prodMk nf)
    ((h.pack (h.arc hz hx)).of_le (Nat.le_succ k))
  exact j.snd

open MeasureTheory in
private lemma pay : Halo σ δ k cost z := by
  intro y hy
  have j := Tri.At.integrate (μ := volume) isCompact_Icc (h.pay_at hz hy)
  have jm := (Tri.At.standard hy (len_cd hz)).smul j
  refine jm.congr fun i => .of_forall ?_
  intro
  refine .of_forall fun z => ?_
  have he := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) (fee i z) (len T z)
  rw [mul_zero, mul_one, intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc] at he
  exact he.symm

-- Invoke the dictionary to identify exact layers.

private lemma window (i : Layer) (hi : i ≠ mid) (hy : Near (𝓝 z) y) :
    Ev (∀ x ∈ Icc 0 (len T y),
      let e := (o i).start r y
      let q := (x, (W i).flow (len T y) e x)
      (W i).Lives (len T y) e x ∧ ContinuousAt (J i) q ∧
      (0 < x → (o i).Safe r (Fold.past T q))) := by
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  have ny := hy.map_nhds (len_cd hz).self_of_nhds.continuousAt
  obtain ⟨x₀, -, nx⟩ := isCompact_Icc.exists_near (show Ev (x ∈ Icc 0 (len T z + 1)) from by
    filter_upwards [hx, ny.mem (ge_mem_nhds (lt_add_one (len T z)))] with _ h g
    exact ⟨h.1, h.2.trans g⟩)
  have hx₀ : x₀ ∈ Icc 0 (b T z.t) := ⟨(Near.const 0).le nx (hx.mono fun h => h.1),
    nx.le ny (hx.mono fun h => h.2)⟩
  obtain ⟨jb, nb⟩ := h.boot hy
  obtain ⟨hl, nf⟩ := (h.trip hz hx₀
    (ny.prodMk ((jb.near (h.slow.gain_small σ) nb i).prodMk nx))).1 i
  have ha := h.arc hz hx₀
  have hc := ((h.pack ha _ (nx.prodMk nf)).snd.jet i).cd
  refine hl.and ((hc.mono fun g => g.continuousAt).and (ev_imp.mpr fun hx => ?_))
  have q := ha _ (nx.prodMk nf) hx
  cases i
  · exact (h.fixed.mono (fun e => show ∀ p, O.Safe r p → (o lo).Safe r p by rw [e]; simp)).and
      (h.base_safe q) |>.mono fun ⟨g, v⟩ => g _ v
  · contradiction
  · exact h.hi_safe q

-- bill: corresponding physical past phase.

local notation "bill" => (fun i => Iris.past (Lens.g (o i)) (Lens.q (o i)) (v i))

private lemma exact_layer (i : Layer) (hi : i ≠ mid) (hy : Near (𝓝 z) y) :
    Ev (PastOK (o i).g (o i).q (v i) y ∧ bill i y = cost i y) := by
  have hm : Ev ((o i).Mounted r) := by
    cases i
    · exact h.fixed.mono fun e => by rw [e]; exact h.mounted
    · contradiction
    · exact h.hi_mounted
  have ht := (hy.map_nhds Sky.continuous_t.continuousAt).ev_lt (.const _) hz
  have he := exact_fields (o := o) (σ := σ) (r := r) (v := v) (T := T) hi
  filter_upwards [hm, ht, he, h.window hz i hi hy] with _ hm ht he hw
  rw [he.1, he.2] at hw ⊢
  exact hm.phase ht (hw 0 (left_mem_Icc.mpr (Fold.pos ht).le)).1
    (fun x hx => (hw x (Ioc_subset_Icc_self hx)).2.2 hx.1)
    (fun x hx => (hw x hx).2.1)

omit hz in
theorem ok (i : Layer) (hi : i ≠ mid) (hy : Near (𝓝 z) y) :
    Ev (PastOK (o i).g (o i).q (v i) y) :=
  (h.exact_layer (lt_add_one _) i hi hy).mono fun g => g.1

private lemma phase_aux :
    ∃ Z : Hy (Sky → ℝ), Halo σ δ k (trio (bill lo) Z (bill hi)) z := by
  refine ⟨cost mid, (h.pay hz).congr ?_⟩
  intro i y hy
  cases i
  · exact (h.exact_layer hz lo (by nofun) hy).mono fun g => g.2
  · exact .of_forall rfl
  · exact (h.exact_layer hz hi (by nofun) hy).mono fun g => g.2

omit hz in
/-- Comparison of physical past phases (with an auxiliary middle phase). -/
theorem phase :
    ∃ Z : Hy (Sky → ℝ), Halo σ (gain σ a r) k
      (trio (Iris.past (o lo).g (o lo).q (v lo)) Z (Iris.past (o hi).g (o hi).q (v hi))) z :=
  h.phase_aux (lt_add_one _)

end Study

end Study

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Iris
