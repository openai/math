module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Dome.Tables
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Pulse.Panel
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Dome

/-!
# Pointwise shape for pulses and linearized pulses

As used e.g. in Mn1. We keep an amplitude `A` and require jet size
`A*r/R` on scale `d`, with subpower losses. Furthermore, on the cones,
all singular derivatives should be in the label direction in a TT
polarization. We encode this through explicit witnesses both for the
gradient and for the Hessian (principal parts called `quill` and
`double`). Both label covector and sky are allowed to vary in the jets.
These latter estimates may have polynomial losses.

* `Fluted`: shape estimate at an active point, here with the size
  already specified; all derivatives in plot and variation directions.
* `NilMold`: requirements for a supported array (and `Mold` for
  arrays without variations).
* Consequences including shape for the linearized array.

We use physical coordinates throughout.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix SmoothBranching.Rig.Pulse.PJ SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig

open SmoothBranching.Rig.Zoom Bench SmoothBranching.Rig.Pulse SmoothBranching.EAlg SmoothBranching.Render SmoothBranching.WJ _root_.Matrix
open SmoothBranching.Cyl hiding back
open SmoothBranching.Ultra _root_.Filter _root_.Set
open scoped Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "H" => Ten ℝ

/-! ## Radius-scaled derivatives -/

section
variable {E : Type}

/-- Cartesian first derivative scaled by the radius. -/
abbrev slope [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : V 4 → E) (x : V 4) :=
  (rj1 f x).2

/-- Hessian scaled by the squared radius. -/
abbrev bend [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : V 4 → E) (x : V 4) :=
  (rj2 f x).2

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma slope_apply (f : V 4 → E) (x : V 4) (i : Fin 4) :
    slope f x i = rpd i f x := rfl

lemma bend_apply (f : V 4 → E) (x : V 4) (i j : Fin 4) :
    bend f x i j = rad x ^ 2 • pd i (pd j f) x := rfl

end

/-- An admissible relative length. -/
structure Meter (β : Budget) (x : Hy (V 4)) (l : Hy ℝ) : Prop where
  pos : Ev (0 < rad x ∧ 0 < l)
  size : l ≲[β] 1

/-- Joint jets at a relative length l. -/
abbrev AtScale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (β : Budget) (x : Hy (V 4)) (l A : Hy ℝ) (u : Hy (Nil E)) :=
  Joint β A (l * rad x) u x

variable {β : Budget} {x : Hy (V 4)} {l A B : Hy ℝ}

namespace Meter

variable (m : Meter β x l)
include m

lemma ne : Ev (x ≠ 0) := m.pos.mono fun h => rad_pos_iff.mp h.1

lemma nz : Ev (l * rad x ≠ 0) := by ugrow [m.pos]

lemma bound : l * rad x ≲[β] rad x := by ugrow [m.size]

lemma rad_jet : AtScale β x l (rad x) (fun _ => rad) :=
  joint_rad m.ne m.bound

lemma loosen {γ : Budget} (h : β ≤ γ) : Meter γ x l :=
  ⟨m.pos, m.size.mono h⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : Hy (Nil E)}

lemma of_unit (hu : Joint β A (rad x) u x) : AtScale β x l A u :=
  hu.narrow (m.pos.mono fun h => h.1.ne') m.bound

lemma narrow (hu : AtScale β x l A u) {s : Hy ℝ} (hs : s ≲[β] l) : AtScale β x s A u :=
  hu.narrow m.nz (by ugrow [hs])

protected lemma rpd (hu : AtScale β x l A u) (i : Fin 4) :
    AtScale β x l (A / l) (fun t => rpd i (u t)) :=
  (hu.rpd m.nz m.ne m.bound i).mono (by ugrow [])

protected lemma slope (hu : AtScale β x l A u) :
    AtScale β x l (A / l) (fun t => slope (u t)) :=
  Joint.pi (m.rpd hu)

protected lemma bend (hu : AtScale β x l A u) :
    AtScale β x l (A / l ^ 2) (fun t => bend (u t)) := by
  refine Joint.pi fun i => Joint.pi fun j => ?_
  simp only [bend_apply]
  pjet [m.rad_jet, (hu.pd m.nz j).pd m.nz i]

protected lemma rj1 (hu : AtScale β x l A u) :
    AtScale β x l (A / l) (fun t => rj1 (u t)) :=
  (hu.mono (by ugrow [m.pos, m.size])).prodMk (m.slope hu)

protected lemma rj2 (hu : AtScale β x l A u) :
    AtScale β x l (A / l ^ 2) (fun t => rj2 (u t)) :=
  ((m.rj1 hu).mono (by ugrow [m.pos, m.size])).prodMk (m.bend hu)

end Meter

/-! ## Commuting variation through linear expressions -/

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `du` represents the variation of `u` locally. -/
def Varies (x : Hy (V 4)) (j : Fin 2) (u : Hy (Nil E)) (du : Hy (V 4 → E)) : Prop :=
  Ev (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun t => u t y) 0 ∧
    pd j (fun t => u t y) 0 = du y)

variable {j : Fin 2} {u v : Hy (Nil E)} {du dv : Hy (V 4 → E)}

lemma Joint.near_cd (hu : Joint β A l u x) (hl : Ev (l ≠ 0)) (k : ℕ) :
    Ev (∀ᶠ y in 𝓝 x, ContDiffAt ℝ k (fun p : V 2 × V 4 => u p.1 p.2) (0, y)) := by
  filter_upwards [hu.cd hl k] with _ h
  exact (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (h.eventually (by simp))

lemma Joint.varies (hu : Joint β A l u x) (hl : Ev (l ≠ 0)) (j : Fin 2) :
    Varies x j u (vari j u) := by
  filter_upwards [hu.near_cd hl 1] with _ h
  filter_upwards [h] with y hy
  exact ⟨(hy.differentiableAt (by simp)).comp (f := fun t => (t, y)) 0
      (differentiableAt_id.prodMk (differentiableAt_const y)), rfl⟩

namespace Varies

lemma eq (h : Varies x j u du) :
    Ev (vari j u =ᶠ[𝓝 x] du) :=
  h.mono fun h => h.mono fun _ hy => hy.2

lemma joint (h : Varies x j u du) (hu : Joint β A l u x) :
    Joint β A l (fun _ => du) x :=
  (hu.vari j).joint.congr (h.eq.mono fun e => e.symm.comp_tendsto (continuous_snd.tendsto (0, x)))

lemma map (h : Varies x j u du) (L : Hy (V 4 → E →L[ℝ] F)) :
    Varies x j (fun t y => L y (u t y)) (fun y => L y (du y)) :=
  h.mono fun h => h.mono fun y hy => ⟨(L y).differentiableAt.comp _ hy.1,
    by rw [pd_clm_comp _ hy.1, hy.2]⟩

lemma smul (h : Varies x j u du) (c : Hy (V 4 → ℝ)) :
    Varies x j (fun t y => c y • u t y) (fun y => c y • du y) :=
  h.map (fun y => c y • ContinuousLinearMap.id ℝ E)

lemma sub (h : Varies x j u du) (g : Varies x j v dv) :
    Varies x j (fun t y => u t y - v t y) (fun y => du y - dv y) := by
  filter_upwards [h, g] with _ h g
  filter_upwards [h, g] with y hy gy using
    ⟨hy.1.sub gy.1, by rw [pd_fun_sub hy.1 gy.1, hy.2, gy.2]⟩

lemma pi {ι : Type} [Fintype ι] {u : Hy (Nil (ι → E))} {du : Hy (V 4 → ι → E)}
    (h : ∀ i, Varies x j (fun t y => u t y i) (fun y => du y i)) :
    Varies x j u du := by
  unfold Varies Ev at h
  filter_upwards [eventually_all.mpr h] with _ h
  filter_upwards [eventually_all.mpr h] with y hy
  exact ⟨differentiableAt_pi.mpr fun i => (hy i).1,
    (pd_pi (fun i => (hy i).1)).trans (funext fun i => (hy i).2)⟩

protected lemma pd (h : Varies x j u du) (hu : Joint β A l u x)
    (hl : Ev (l ≠ 0)) (i : Fin 4) :
    Varies x j (fun t => SmoothBranching.pd i (u t)) (SmoothBranching.pd i du) := by
  filter_upwards [h.eq, hu.near_cd hl 2, (hu.pd hl i).varies hl j] with _ e h g
  filter_upwards [e.eventuallyEq_nhds, h, g] with y ey hy gy
  norm_num only [Nat.cast_ofNat] at hy
  exact ⟨gy.1, (vari_pd hy j i).trans ey.pd_eq⟩

protected lemma slope (h : Varies x j u du) (hu : Joint β A l u x)
    (hl : Ev (l ≠ 0)) :
    Varies x j (fun t => slope (u t)) (slope du) :=
  .pi fun i => (h.pd hu hl i).smul rad

protected lemma bend (h : Varies x j u du) (hu : Joint β A l u x)
    (hl : Ev (l ≠ 0)) :
    Varies x j (fun t => bend (u t)) (bend du) :=
  .pi fun i => .pi fun k => ((h.pd hu hl k).pd (hu.pd hl k) hl i).smul (fun y => rad y ^ 2)

end Varies
end

/-! ## Shape of a singular derivative -/

abbrev quill {E : Type*} [SMul ℝ E] (ξ : V 4) (a : E) : Fin 4 → E :=
  fun i => ξ i • a

abbrev double {E : Type*} [SMul ℝ E] (ξ : V 4) (a : E) : Hess E :=
  fun i j => (ξ i * ξ j) • a

variable [Zoom] [Depth] [Bench]

/-- Physical to frame packing. -/
def readout : Hy (Kit → Lift → V 4 → Mat 10 10) :=
  fun d i x => action (mount d i x)

/-- Frame to physical packing. -/
def project : Hy (Kit → Lift → V 4 → Mat 10 10) :=
  fun d i x => action (mount d i x)⁻¹

/-- Frame to physical, projecting first onto TT. -/
def projectTT : Hy (Kit → Lift → Half → V 4 → Mat 10 10) :=
  fun d i h x => project d i x * tt (sky d i h x)

/-- Witness of rank fields, with inputs `a`, `b` in frame slots (may or
may not be preprojected onto TT). Size parameter `B` is the basic
field size, typically `A*r/R`. -/
structure Quills (d : Hy Kit) (i : Hy Lift) (h : Hy Half) (x : Hy (V 4))
    (B : Hy ℝ) (u a b : Hy (Nil H)) : Prop where
  first : AtScale poly x (thin d i x) (B / thin d i x) a
  second : AtScale poly x (thin d i x) (B / thin d i x ^ 2) b
  slope_err : AtScale poly x (thin d i x) (B / age d i x)
    (fun t y => slope (u t) y - quill (reed d i h y) (projectTT d i h y *ᵥ a t y))
  bend_err : AtScale poly x (thin d i x) (B / (age d i x * thin d i x))
    (fun t y => bend (u t) y - double (reed d i h y) (projectTT d i h y *ᵥ b t y))

/-- Through d-scale joints, `u` costs B. On cone with d/R negligible
it has rank-one derivatives in TT modes to top order. -/
structure Fluted (d : Hy Kit) (i : Hy Lift) (x : Hy (V 4))
    (B : Hy ℝ) (u : Hy (Nil H)) : Prop where
  size : AtScale subp x (thin d i x) B u
  shape {h : Hy Half} (hc : Ev (Cone d i h x)) (he : aspect d i x ≺[poly] 1) :
    ∃ a b, Quills d i h x B u a b

structure NilMold (d : Hy Kit) (A : Hy ℝ) (k : Hy (Gusts H)) : Prop where
  plays : PlaysNil d k
  slot {i : Hy Lift} {x : Hy (V 4)} (hi : Ev (View d i x)) :
    Fluted d i x (A * r / age d i x) (k i)

/-- The same shape for an array with no variation parameters. -/
abbrev Mold (d : Hy Kit) (A : Hy ℝ) (f : Hy (Fans H)) : Prop :=
  NilMold d A (fun i _ => f i)

variable {d : Hy Kit} {i : Hy Lift} {h : Hy Half} {u v a c : Hy (Nil H)}

lemma Quills.mono (q : Quills d i h x A u a c) (e : A ≲[poly] B) :
    Quills d i h x B u a c :=
  ⟨q.first.mono (by ugrow [e]), q.second.mono (by ugrow [e]),
   q.slope_err.mono (by ugrow [e]), q.bend_err.mono (by ugrow [e])⟩

lemma Quills.fixed (q : Quills d i h x A u a c) :
    Quills d i h x A (fun _ => u 0) (fun _ => a 0) (fun _ => c 0) :=
  ⟨q.first.solo.joint, q.second.solo.joint, q.slope_err.solo.joint, q.bend_err.solo.joint⟩

protected lemma Quills.vari (q : Quills d i h x A u a c)
    (hu : AtScale poly x (thin d i x) A u) (hs : Ev (thin d i x * rad x ≠ 0)) (j : Fin 2) :
    Quills d i h x A (fun _ => vari j u) (fun _ => vari j a) (fun _ => vari j c) where
  first := (q.first.vari j).joint
  second := (q.second.vari j).joint
  slope_err := by
    apply Varies.joint (j := j) _ q.slope_err
    exact ((hu.varies hs j).slope hu hs).sub (.pi fun l =>
      ((q.first.varies hs j).map (fun y => mulVecB (projectTT d i h y))).smul
        (fun y => reed d i h y l))
  bend_err := by
    apply Varies.joint (j := j) _ q.bend_err
    exact ((hu.varies hs j).bend hu hs).sub (.pi fun l => .pi fun m =>
      ((q.second.varies hs j).map (fun y => mulVecB (projectTT d i h y))).smul
        (fun y => reed d i h y l * reed d i h y m))

namespace Fluted

lemma mono (h : Fluted d i x A u) (e : A ≲[subp] B) : Fluted d i x B u where
  size := h.size.mono e
  shape hc he := by
    obtain ⟨a, c, q⟩ := h.shape hc he
    exact ⟨a, c, q.mono (e.mono subp_poly)⟩

lemma fixed (h : Fluted d i x A u) : Fluted d i x A (fun _ => u 0) where
  size := h.size.solo.joint
  shape hc he := by
    obtain ⟨_, _, q⟩ := h.shape hc he
    exact ⟨_, _, q.fixed⟩

lemma size_poly (h : Fluted d i x A u) : AtScale poly x (thin d i x) A u :=
  h.size.mono_budget subp_poly

protected lemma vari (h : Fluted d i x A u) (hs : Ev (thin d i x * rad x ≠ 0)) (j : Fin 2) :
    Fluted d i x A (fun _ => vari j u) where
  size := (h.size.vari j).joint
  shape hc he := by
    obtain ⟨_, _, q⟩ := h.shape hc he
    exact ⟨_, _, q.vari h.size_poly hs j⟩

end Fluted

lemma quills_zero
    (hg : AtScale poly x (thin d i x) (A / age d i x) (fun t => slope (u t)))
    (hh : AtScale poly x (thin d i x) (A / (age d i x * thin d i x)) (fun t => bend (u t))) :
    Quills d i h x A u (fun _ _ => 0) (fun _ _ => 0) where
  first := Joint.zero
  second := Joint.zero
  slope_err := by
    unfold quill; simpa only [mulVec_zero, smul_zero, ←Pi.zero_def, sub_zero]
  bend_err := by
    have dz (ξ : V 4) : double ξ (0 : H) = 0 := funext fun _ => funext fun _ => smul_zero _
    simpa only [mulVec_zero, dz, sub_zero]

section
omit [Zoom] [Depth] [Bench]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : V 4 → E} {y : V 4}

lemma slope_congr (e : f =ᶠ[𝓝 y] g) : slope f y = slope g y := by
  funext i; rw [slope_apply, slope_apply, rpd, rpd, e.pd_eq]

lemma bend_congr (e : f =ᶠ[𝓝 y] g) : bend f y = bend g y := by
  funext i j; rw [bend_apply, bend_apply, (e.pd j).pd_eq]

lemma slope_zero (y : V 4) : slope (fun _ => (0 : E)) y = 0 := by
  funext i; rw [slope_apply, rpd, pd_const, smul_zero]; rfl

lemma bend_zero (y : V 4) : bend (fun _ => (0 : E)) y = 0 := by
  funext i j
  have e : pd j (fun _ => (0 : E)) = (fun _ => 0) := by funext; rw [pd_const]
  rw [bend_apply, e, pd_const, smul_zero]; rfl
end

lemma Fluted.zero : Fluted d i x A (fun _ _ => 0) where
  size := Joint.zero
  shape _ _ := ⟨_, _, quills_zero
    (Joint.zero.congr (.of_forall (.of_forall (fun _ => slope_zero _))))
    (Joint.zero.congr (.of_forall (.of_forall (fun _ => bend_zero _))))⟩

lemma Quills.congr (q : Quills d i h x A u a c)
    (e : Ev (∀ᶠ p in 𝓝 ((0 : V 2), x), v p.1 p.2 = u p.1 p.2)) :
    Quills d i h x A v a c := by
  simp only [nhds_prod_eq] at e
  refine ⟨q.first, q.second, q.slope_err.congr ?_, q.bend_err.congr ?_⟩
  · simp only [nhds_prod_eq]
    exact e.mono fun e => e.eventually_snd.mono fun _ h => by rw [slope_congr h]
  · simp only [nhds_prod_eq]
    exact e.mono fun e => e.eventually_snd.mono fun _ h => by rw [bend_congr h]

lemma Fluted.congr (p : Fluted d i x A u)
    (e : Ev (∀ᶠ p in 𝓝 ((0 : V 2), x), v p.1 p.2 = u p.1 p.2)) :
    Fluted d i x A v where
  size := p.size.congr e
  shape hc he := by
    obtain ⟨_, _, q⟩ := p.shape hc he
    exact ⟨_, _, q.congr e⟩

/-! ## The projection -/

section
omit [Zoom] [Depth] [Bench]

lemma matrix_all {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n m : ℕ}
    {f : Hy (E → Mat n m)} {z : Hy E}
    (h : ∀ i j, AllJetAt β A (fun y => f y i j) z) :
    AllJetAt β A f z := by
  have g : AllJetAt β A (fun y i j => f y i j) z :=
    .pi fun i => .pi (h i)
  exact g.map (ofLinearEquiv ℝ).toLinearMap.toContinuousLinearMap

lemma action_all {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (E → Mat 4 4)} {z : Hy E} (h : AllJetAt β A f z) :
    AllJetAt β (A ^ 2) (fun y => action (f y)) z := by
  apply matrix_all; intro i j
  have hz : AllJetAt β (A ^ 2) (fun y => pull (mat (Pi.single j 1)) (f y)) z := by
    unfold pull; pjet [h]
  exact (hz.map ten).apply i

lemma tt_all {w : Hy (V 3)} (hw : Ev (rad w = 1)) :
    AllJetAt β 1 tt w :=
  .of_compact (isCompact_rad_eq 1) (fun _ _ => smooth_tt contDiffWithinAt_id) hw

end

lemma sky_unit (hc : Ev (Cone d i h x)) :
    Ev (rad (sky d i h x) = 1) :=
  hc.mono OnCone.unit

lemma sky_dot (hc : Ev (Cone d i h x)) :
    Ev (sky d i h x ⬝ᵥ sky d i h x = 1) :=
  (sky_unit hc).mono fun e => by rw [← rad_sq, e, one_pow]

namespace Sight

variable (p : Sight d i x)
include p

lemma read_project :
    Ev (readout d i x * project d i x = 1 ∧ project d i x * readout d i x = 1) := by
  filter_upwards [p.mount_frame] with _ h
  unfold readout project
  rw [← action_mul, ← action_mul, mat_mul_inv h.2.2, inv_mul_mat h.2.2, action_one]
  exact ⟨rfl, rfl⟩

lemma read_TT (hc : Ev (Cone d i h x)) :
    Ev (∀ a, TT (sky d i h x) (readout d i x *ᵥ (projectTT d i h x *ᵥ a))) := by
  filter_upwards [p.read_project, sky_dot hc] with _ he hu a
  unfold projectTT
  rw [mulVec_mulVec, ← mul_assoc, he.1, one_mul]
  exact tt_TT hu a

variable [Early] [Slow] [Brief]

lemma project_polar (hl : Ev (0 < (d.vertex i).L)) (hc : Ev (Cone d i h x)) :
    Ev (∀ a, mat (projectTT d i h x *ᵥ a) *ᵥ ((met d.g x)⁻¹ *ᵥ reed d i h x) = 0) := by
  filter_upwards [p.raise hl hc, p.read_TT hc, p.mount_frame] with _ e ht hm a
  rw [e, mulVec_neg, mulVec_smul]
  have g := (ht a).ray
  unfold readout at g
  rw [mat_action, pull, ← mulVec_mulVec, ← mulVec_mulVec] at g
  have hd : (mount d i x)ᵀ.det ≠ 0 := by rw [det_transpose]; exact hm.2.2
  have fg := mv_inj hd (g.trans (mulVec_zero _).symm)
  unfold Pulse.ray at fg
  rw [fg, smul_zero, neg_zero]

lemma solo_readout :
    Solo subp 1 (age d i x * rad x) (readout d i) x :=
  (action_all p.solo_mount).mono (by ugrow [])

lemma solo_project :
    Solo subp 1 (age d i x * rad x) (project d i) x :=
  (action_all p.solo_minv).mono (by ugrow [])

lemma solo_projectTT (hc : Ev (Cone d i h x)) :
    Solo subp 1 (age d i x * rad x) (projectTT d i h) x := by
  have ht := ((p.solo_sky hc).joint.then_left (tt_all (sky_unit hc))).solo
  unfold projectTT; pjet [p.solo_project, ht]

lemma ageMeter : Meter subp x (age d i x) :=
  ⟨by ugrow [p.ticks], p.ticks.2⟩

lemma thinMeter : Meter subp x (thin d i x) :=
  ⟨by ugrow [p.ticks], by ugrow [p.ticks]⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : Hy (Nil E)}

lemma age_thin (hb : subp ≤ β) (hv : AtScale β x (age d i x) A v) :
    AtScale β x (thin d i x) A v :=
  (p.ageMeter.loosen hb).narrow hv (by ugrow [p.ticks])

lemma thin_boost (hb : subp ≤ β) (hv : AtScale β x (thin d i x) A v) :
    AtScale β x r A v :=
  (p.thinMeter.loosen hb).narrow hv (by ugrow [p.ticks])

lemma regular {f : Hy (V 4 → E)} (hf : Solo subp A (age d i x * rad x) f x) :
    AtScale subp x (thin d i x) A (fun _ => f) :=
  p.age_thin le_rfl hf.joint

lemma regular_poly {f : Hy (V 4 → E)} (hf : Solo subp A (age d i x * rad x) f x) :
    AtScale poly x (thin d i x) A (fun _ => f) :=
  (p.regular hf).mono_budget subp_poly

lemma cone (he : aspect d i x ≺[poly] 1) :
    ∃ h : Hy Half, Ev (Cone d i h x) := by
  exact cone_exists r_pos (show thin d i x ≺ age d i x by ugrow [p.ratio, p.ticks, he])

end Sight

/-! ## Subtracting the principal part -/

/-- Pure rank-one gradients at an active point. -/
def Stave : Hy (Kit → Lift → V 4 → (Fin 4 → H) → Prop) :=
  fun d i y g => ∃ h a, Screen 4 d i y ∧ Cone d i h y ∧
    g = quill (reed d i h y) (projectTT d i h y *ᵥ a)

/-- Pure rank-one Hessians at an active point. -/
def Posture : Hy (Kit → Lift → V 4 → Hess H → Prop) :=
  fun d i y g => ∃ h a, Screen 4 d i y ∧ Cone d i h y ∧
    g = double (reed d i h y) (projectTT d i h y *ᵥ a)

section
variable [Early] [Slow] [Brief]
variable (p : Sight d i x)
include p

lemma Fluted.broad_slope (f : Fluted d i x A u) (he : 1 ≲[poly] aspect d i x) :
    AtScale poly x (thin d i x) (A / age d i x) (fun t => slope (u t)) :=
  ((p.thinMeter.loosen subp_poly).slope f.size_poly).mono (by ugrow [p.ratio, he])

lemma Fluted.broad_bend (f : Fluted d i x A u) (he : 1 ≲[poly] aspect d i x) :
    AtScale poly x (thin d i x) (A / (age d i x * thin d i x)) (fun t => bend (u t)) :=
  ((p.thinMeter.loosen subp_poly).bend f.size_poly).mono (by ugrow [p.ratio, he])

lemma Fluted.onCone (f : Fluted d i x A u) (hc : Ev (Cone d i h x)) :
    ∃ a b, Quills d i h x A u a b := by
  by_cases he : 1 ≲[poly] aspect d i x
  · exact ⟨_, _, quills_zero (f.broad_slope p he) (f.broad_bend p he)⟩
  · exact f.shape hc he

lemma Fluted.peel_slope (f : Fluted d i x A u) :
    ∃ g : Hy (Nil (Fin 4 → H)),
      AtScale poly x (thin d i x) (A / age d i x) g ∧
      Ev (∀ᶠ y in 𝓝 x, ∀ t,
        slope (u t) y = g t y ∨ Stave d i y (slope (u t) y - g t y)) := by
  by_cases he : 1 ≲[poly] aspect d i x
  · exact ⟨_, f.broad_slope p he, .of_forall (.of_forall fun _ _ => .inl rfl)⟩
  · obtain ⟨h, hc⟩ := p.cone he
    obtain ⟨a, _, q⟩ := f.shape hc he
    refine ⟨_, q.slope_err, ?_⟩
    filter_upwards [p.eventually_full, p.eventually_cone hc] with _ ey ec
    filter_upwards [ey, ec] with y ey ec t
    exact .inr ⟨h, a t y, ey, ec, sub_sub_cancel ..⟩

lemma Fluted.peel_bend (f : Fluted d i x A u) :
    ∃ g : Hy (Nil (Hess H)),
      AtScale poly x (thin d i x) (A / (age d i x * thin d i x)) g ∧
      Ev (∀ᶠ y in 𝓝 x, ∀ t,
        bend (u t) y = g t y ∨ Posture d i y (bend (u t) y - g t y)) := by
  by_cases he : 1 ≲[poly] aspect d i x
  · exact ⟨_, f.broad_bend p he, .of_forall (.of_forall fun _ _ => .inl rfl)⟩
  · obtain ⟨h, hc⟩ := p.cone he
    obtain ⟨_, a, q⟩ := f.shape hc he
    refine ⟨_, q.bend_err, ?_⟩
    filter_upwards [p.eventually_full, p.eventually_cone hc] with _ ey ec
    filter_upwards [ey, ec] with y ey ec t
    exact .inr ⟨h, a t y, ey, ec, sub_sub_cancel ..⟩

end

/-- Radius-normalized principal trace on the bend slot. -/
def sweepTrace (m : Mat 4 4) (e : Hess H) : H :=
  ∑ i, ∑ j, m i j • e i j

section
omit [Zoom] [Depth] [Bench]

lemma sweepTrace_double (m : Mat 4 4) (ξ : V 4) (a : H) :
    sweepTrace m (double ξ a) = bil m ξ ξ • a := by
  unfold sweepTrace double bil
  simp only [mulVec, dotProduct, Finset.sum_smul, Finset.mul_sum, smul_smul]
  simp only [mul_left_comm _ (ξ _)]

lemma sweepTrace_sub (m : Mat 4 4) (e f : Hess H) :
    sweepTrace m (e - f) = sweepTrace m e - sweepTrace m f := by
  simp only [sweepTrace, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]

lemma sweepTrace_add (m n : Mat 4 4) (e : Hess H) :
    sweepTrace (m + n) e = sweepTrace m e + sweepTrace n e := by
  simp only [sweepTrace, Matrix.add_apply, add_smul, Finset.sum_add_distrib]

lemma Joint.trace {m : Hy (Nil (Mat 4 4))} {e : Hy (Nil (Hess H))}
    (hm : Joint β A l m x) (he : Joint β B l e x) :
    Joint β (A * B) l (fun t y => sweepTrace (m t y) (e t y)) x := by
  unfold sweepTrace
  exact .sum (fun i _ => .sum fun j _ => (.smul (by pjet [hm]) ((he.apply i).apply j)))

end

lemma trace_posture [Early] [Slow] [Brief] (hd : Venue d) :
    Ev (∀ i x e, Posture d i x e → sweepTrace (met d.g x)⁻¹ e = 0) := by
  have g : Ev (∀ i x, Screen 4 d i x → ∀ h, Cone d i h x →
      bil (met d.g x)⁻¹ (reed d i h x) (reed d i h x) = 0) := by
    refine ev_forall.mpr fun _ => ev_forall.mpr fun _ => ev_imp.mpr fun hx =>
      ev_forall.mpr fun _ => ev_imp.mpr fun hc => ?_
    have p := hd.sight hx
    exact p.null (hd.lift_length p.has) hc
  filter_upwards [g] with _ g
  rintro i x _ ⟨h, a, hx, hc, rfl⟩
  rw [sweepTrace_double, g i x hx h hc, zero_smul]

lemma Fluted.trace [Early] [Slow] [Brief] (hd : Venue d) (p : Sight d i x)
    (f : Fluted d i x A u)
    (hm : AtScale poly x (thin d i x) 1 (fun _ y => (met d.g y)⁻¹)) :
    AtScale poly x (thin d i x) (A / (age d i x * thin d i x))
      (fun t y => sweepTrace (met d.g y)⁻¹ (bend (u t) y)) := by
  obtain ⟨g, hg, eg⟩ := f.peel_bend p
  apply ((hm.trace hg).mono (by ugrow [])).congr
  filter_upwards [trace_posture hd, eg] with _ h e
  filter_upwards [continuous_snd.continuousAt.eventually e] with q eq
  rcases eq q.1 with e | ep
  · rw [e]
  · rw [← sub_eq_zero, ← sweepTrace_sub]; exact h i q.2 _ ep

/-! ## Aggregation -/

section
omit [Zoom] [Depth] [Bench]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι : Type*} {s : Finset ι} {f : ι → V 4 → E} {g : V 4 → E} {y : V 4}

lemma slope_sum (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) y) :
    slope (fun x => ∑ i ∈ s, f i x) y = ∑ i ∈ s, slope (f i) y := by
  funext j; simp only [Finset.sum_apply, slope_apply, rpd, pd_fun_sum hf, Finset.smul_sum]

lemma bend_sum (hf : ∀ i ∈ s, ContDiffAt ℝ 2 (f i) y) :
    bend (fun x => ∑ i ∈ s, f i x) y = ∑ i ∈ s, bend (f i) y := by
  funext j k
  have he : pd k (fun x => ∑ i ∈ s, f i x) =ᶠ[𝓝 y] (fun x => ∑ i ∈ s, pd k (f i) x) := by
    filter_upwards [s.eventually_all.mpr (fun i hi => (hf i hi).eventually (by decide))]
      with x hx using pd_fun_sum (fun i hi => (hx i hi).differentiableAt (by decide))
  have hd (i : ι) (hi : i ∈ s) :=
    ((hf i hi).pd k (m := 1) (by decide)).differentiableAt (by decide)
  simp only [Finset.sum_apply, bend_apply, he.pd_eq, pd_fun_sum hd, Finset.smul_sum]

lemma rj2_sum (hf : ∀ i ∈ s, ContDiffAt ℝ 2 (f i) y)
    (e : g =ᶠ[𝓝 y] (fun x => ∑ i ∈ s, f i x)) :
    rj2 g y = ∑ i ∈ s, rj2 (f i) y := by
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · rw [Prod.fst_sum, Prod.fst_sum]; exact e.self_of_nhds
  · rw [Prod.fst_sum, Prod.snd_sum]
    exact (slope_congr e).trans (slope_sum (fun i hi => (hf i hi).differentiableAt (by decide)))
  · rw [Prod.snd_sum]
    exact (bend_congr e).trans (bend_sum hf)

lemma Joint.near_fixed_cd {u : Hy (Nil E)} (hu : Joint β A l u x) (hl : Ev (l ≠ 0))
    (n : ℕ) :
    Ev (∀ᶠ p in 𝓝 ((0 : V 2), x), ContDiffAt ℝ n (u p.1) p.2) := by
  filter_upwards [hu.cd hl n] with _ h
  filter_upwards [h.eventually (by simp)] with p hp
  exact hp.comp (f := fun y => (p.1, y)) p.2 (contDiffAt_const.prodMk contDiffAt_id)

end

namespace NilMold

variable {k : Hy (Gusts H)} (hk : NilMold d A k)
include hk

lemma mono (h : A ≲[subp] B) : NilMold d B k :=
  ⟨hk.plays, fun hi => (hk.slot hi).mono (by ugrow [h])⟩

lemma fixed : Mold d A (fun i => k i 0) :=
  ⟨(hk.plays.fixed 0).nil, fun hi => (hk.slot hi).fixed⟩

variable [Early] [Slow] [Brief] (hd : Venue d)
include hd

protected lemma vari (j : Fin 2) : Mold d A (fun i => vari j (k i)) :=
  ⟨(hk.plays.vari j).nil, fun hi => (hk.slot hi).vari (hd.sight hi).thinMeter.nz j⟩

lemma vari_gust :
    Ev (∀ j, vari j (gust k) = chorus (fun i => vari j (k i))) := by
  apply hk.plays.vari_gust hd
  intro i x hi
  exact ((hk.slot hi).size.varies (hd.sight hi).thinMeter.nz 0).mono fun h => h.self_of_nhds.1

omit [Early] [Slow] [Brief] hd in
lemma at_lit (hx : Ev (Lit d i x) → Ev (View d i x)) :
    Fluted d i x (A * r / age d i x) (k i) := by
  by_cases h : Ev (Lit d i x)
  · exact hk.slot (hx h)
  · exact Fluted.zero.congr (hk.plays.off (ev_not.mpr h))

omit hd in
lemma fluted (i : Hy Lift) (x : Hy (V 4)) : Fluted d i x (A * r / age d i x) (k i) :=
  hk.at_lit lit_view

lemma around_view (hx : Ev (View d i x)) (n : ℕ) :
    Ev (∀ᶠ p in 𝓝 ((0 : V 2), x), ContDiffAt ℝ n (k i p.1) p.2) :=
  (hk.slot hx).size.near_fixed_cd (hd.sight hx).thinMeter.nz n

lemma size [Deep] (hx : Ev (x ≠ 0)) :
    AtScale subp x r A (gust k) :=
  hk.plays.joint_age hd hx fun _ hi => (hd.sight hi).thin_boost le_rfl (hk.slot hi).size

lemma size_slot (i : Hy Lift) (x : Hy (V 4)) :
    AtScale subp x r A (k i) :=
  hk.plays.at_view fun hi =>
    (hd.sight hi).thin_boost le_rfl ((hk.slot hi).size.mono (by ugrow [(hd.sight hi).ticks]))

lemma twists [Deep] {p : Hy ℕ} {z : Hy Circle}
    (h : Ev (Tilt p z (gust k))) :
    Ev (Twists p z (fun j => chorus (fun i => vari j (k i)))) := by
  have hg : Ev (∀ x, DifferentiableAt ℝ (fun t => gust k t x) 0) := by
    refine ev_forall.mpr fun x => ?_
    by_cases hx : Ev (x ≠ 0)
    · exact (all_diff (hk.size hd hx).axis).mono fun h => h.self_of_nhds
    · have he : Ev (x = 0) := of_not_not (fun h => hx (ev_not.mpr h))
      filter_upwards [he, hk.plays.gust_origin] with _ e h
      simp only [e, h]; exact differentiableAt_const _
  filter_upwards [h, hg, hk.vari_gust hd] with _ h g e
  simp only [←e]; exact h.twists g

lemma local_rj2 (hx : Ev (x ≠ 0)) :
    Ev (∀ᶠ p in 𝓝 ((0 : V 2), x), rj2 (gust k p.1) p.2 =
      ∑ i ∈ roster d x, rj2 (k i p.1) p.2) := by
  have hc : Ev (∀ i ∈ roster d x,
      ∀ᶠ p in 𝓝 ((0 : V 2), x), ContDiffAt ℝ 2 (k i p.1) p.2) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hi => by
      simpa only [Nat.cast_ofNat] using hk.around_view hd (hd.mem_roster.mp hi) 2

  filter_upwards [hc, hk.plays.local_gust hd hx] with _ hc e
  rw [nhds_prod_eq] at *
  filter_upwards [(roster d x).eventually_all.mpr hc, e.eventually_snd] with p hp ep using rj2_sum hp ep

/-- To estimate any additive pointwise observation of the 2-jet
of the sum, it suffices to estimate for each site at d-scale. -/
lemma observe {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hx : Ev (x ≠ 0)) (L : Hy (Nil (Jet2 H → E)))
    (hl : Ev (∀ t y g h, L t y (g + h) = L t y g + L t y h))
    (h : ∀ i : Hy Lift, Ev (View d i x) →
      AtScale poly x (thin d i x) B (fun t y => L t y (rj2 (k i t) y))) :
    AtScale poly x r B (fun t y => L t y (rj2 (gust k t) y)) := by
  let f : Hy (Gusts E) := fun i t y => L t y (rj2 (k i t) y)
  have hs (i : Hy Lift) (hi : Ev (i ∈ roster d x)) : AtScale poly x r B (f i) :=
    (hd.sight (hd.mem_roster.mp hi)).thin_boost subp_poly (h i (hd.mem_roster.mp hi))
  apply ((Joint.hsum hs).mono (by ugrow [hd.card_roster x, count_tick, subp_poly])).congr
  filter_upwards [hl, hk.local_rj2 hd hx] with _ hl e
  filter_upwards [e] with p ep
  rw [ep]
  let L' : Jet2 H →+ E := AddMonoidHom.mk' _ (hl p.1 p.2)
  exact map_sum L' _ _

lemma wool_first (hx : Ev (x ≠ 0)) :
    AtScale poly x r (A * r * wool d x) (fun t => rj1 (gust k t)) := by
  apply hk.observe hd hx (fun _ _ z => z.1) (.of_forall (fun _ _ _ _ => rfl))
  intro i hi
  exact (((hd.sight hi).thinMeter.loosen subp_poly).rj1 (hk.slot hi).size_poly).mono
    (by ugrow [hd.pays_wool hi])

lemma wool_second (hx : Ev (x ≠ 0)) :
    AtScale poly x r (A * wool d x) (fun t => rj2 (gust k t)) := by
  apply hk.observe hd hx (fun _ _ z => z) (.of_forall (fun _ _ _ _ => rfl))
  intro i hi
  have p := hd.sight hi
  exact ((p.thinMeter.loosen subp_poly).rj2 (hk.slot hi).size_poly).mono
    (by ugrow [hd.pays_wool hi, p.ticks])

lemma crown (hx : Ev (x ≠ 0)) (hc : Ev (Crown x)) :
    AtScale poly x r (A * r) (gust k) :=
  hk.plays.joint_poly hd hx fun _ hi =>
    (hd.sight hi).thin_boost subp_poly ((hk.slot hi).size_poly.mono
      (by ugrow [hd.high_age hi hc, subp_poly]))

lemma trace (hx : Ev (x ≠ 0))
    (hm : Solo poly 1 (rad x) (fun y => (met d.g y)⁻¹) x) :
    AtScale poly x r (A * r * ledger d x)
      (fun t y => sweepTrace (met d.g y)⁻¹ (bend (gust k t) y)) := by
  apply hk.observe hd hx (fun _ y z => sweepTrace (met d.g y)⁻¹ z.2)
  · exact .of_forall fun _ _ _ _ => by simp only [sweepTrace, Prod.snd_add,
      Pi.add_apply, smul_add, Finset.sum_add_distrib]
  · intro i hi
    have p := hd.sight hi
    exact ((hk.slot hi).trace hd p
      ((p.thinMeter.loosen subp_poly).of_unit hm.joint)).mono (by ugrow [hd.pays hi])

lemma trace_pert (hx : Ev (x ≠ 0)) {m : Hy (Nil (Mat 4 4))}
    (hm : Solo poly 1 (rad x) (fun y => (met d.g y)⁻¹) x)
    (he : AtScale poly x r r (fun t y => m t y - (met d.g y)⁻¹)) :
    AtScale poly x r (A * r * ledger d x) (fun t y => sweepTrace (m t y) (bend (gust k t) y)) := by
  have hh : AtScale poly x r (A * r * ledger d x) (fun t y =>
      sweepTrace (m t y - (met d.g y)⁻¹) (bend (gust k t) y)) :=
    (he.trace (hk.wool_second hd hx).snd).mono (by ugrow [hd.wool_ledger x, subp_poly])
  simpa only [←sweepTrace_add, sub_add_cancel] using hh.add (hk.trace hd hx hm)

end NilMold

variable {f : Hy (Fans H)}

lemma Mold.support (hf : Mold d A f) : Plays d f :=
  hf.plays.fixed 0

lemma Mold.size_at (hf : Mold d A f) (hi : Ev (View d i x)) :
    Solo subp (A * r / age d i x) (thin d i x * rad x) (f i) x :=
  (hf.slot hi).size.solo

/-! ## Cutting out the thin part

Here used at inverse-polynomial threshold, in the strong array. The
transition doesn't affect the regime needing polarization estimates.
-/

/-- Fixed smooth step down on [1,2]. -/
def lipCut (x : ℝ) := Real.smoothTransition (2 - x)

section
omit [Zoom] [Depth] [Bench]

lemma lipCut_one {x : ℝ} (hx : x ≤ 1) : lipCut x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith only [hx])

lemma lipCut_zero {x : ℝ} (hx : 2 ≤ x) : lipCut x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith only [hx])

lemma lipCut_cd (n : ℕ∞) : ContDiff ℝ n lipCut :=
  (Real.smoothTransition.contDiff (n := n)).comp (contDiff_const.sub contDiff_id)

lemma lipCut_all {x : Hy ℝ} (hx : Ev (x ∈ Icc 0 2)) :
    AllJetAt β 1 lipCut x :=
  .of_compact isCompact_Icc (fun _ _ => (lipCut_cd ⊤).contDiffAt) hx

end

def slit : Hy (Kit → ℝ → Fans H → Fans H) :=
  fun d τ f i x => lipCut (thin d i x / τ) • f i x

variable {τ : Hy ℝ}

protected lemma Plays.slit (hf : Plays d f) (τ : Hy ℝ) :
    Plays d (slit d τ f) :=
  hf.mono fun h i x hx => (h i x hx).mono fun _ hy => by dsimp only [slit] at hy ⊢; rw [hy, smul_zero]

lemma slit_beat (hd : Venue d) (hf : Plays d f) (h : Ev (OnBeat period f)) (τ : Hy ℝ) :
    Ev (OnBeat period (slit d τ f)) := by
  have g : Ev (∀ i, d.has i →
      ∀ x, back d (bump i) (dy period x) = back d i x) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hi => back_bump (hd.prism hi)
  filter_upwards [hf.point, h, g] with _ hf h g i x
  unfold slit thin
  rw [h]
  by_cases hi : d.has i
  · rw [g i hi]
  · rw [hf i x (fun e => hi e.1), smul_zero, smul_zero]

variable [Early] [Slow] [Brief]

lemma Sight.cont_thin (p : Sight d i x) :
    Ev (ContinuousAt (thin d i) x) :=
  (p.solo_thin.cd p.thinMeter.nz 0).mono ContDiffAt.continuousAt

lemma slit_full (p : Sight d i x) (f : Hy (Fans H)) (ht : Ev (0 < τ))
    (hx : Ev (thin d i x < τ)) :
    Ev (slit d τ f i =ᶠ[𝓝 x] f i) := by
  filter_upwards [p.cont_thin, ht, hx] with _ hc ht hx
  filter_upwards [hc.eventually (gt_mem_nhds hx)] with y hy
  unfold slit
  rw [lipCut_one ((div_le_one ht).mpr (le_of_lt hy)), one_smul]

lemma high_cut (p : Sight d i x) (ht : Ev (0 < τ)) (hx : Ev (2 * τ < thin d i x)) :
    Ev (∀ᶠ y in 𝓝 x, lipCut (thin d i y / τ) = 0) := by
  filter_upwards [p.cont_thin, ht, hx] with _ hc ht hx
  exact (hc.eventually (lt_mem_nhds hx)).mono fun _ hy =>
    lipCut_zero ((le_div_iff₀ ht).mpr (le_of_lt hy))

lemma slit_zero (p : Sight d i x) (f : Hy (Fans H)) (ht : Ev (0 < τ))
    (hx : Ev (2 * τ < thin d i x)) :
    Ev (slit d τ f i =ᶠ[𝓝 x] fun _ => 0) :=
  (high_cut p ht hx).mono fun h => h.mono fun _ hy => by unfold slit; rw [hy, zero_smul]

lemma through_cut (p : Sight d i x) (ht : Ev (0 < τ)) :
    AtScale subp x (thin d i x) 1 (fun _ y => lipCut (thin d i y / τ)) := by
  by_cases hx : Ev (2 * τ < thin d i x)
  · apply Joint.zero.congr
    exact (high_cut p ht hx).mono fun e => (continuous_snd.tendsto (0, x)).eventually e

  · have h : AtScale subp x (thin d i x) 1 (fun _ y => thin d i y / τ) := by
      pjet [p.solo_thin.joint, p.ticks, ht, hx]
    apply h.then_left (lipCut_all ?_)
    change Ev (0 ≤ thin d i x / τ ∧ thin d i x / τ ≤ 2)
    ugrow [p.ticks, ht, hx]

protected lemma Mold.slit (hf : Mold d A f) (hd : Venue d)
    (ht : Ev (0 < τ)) (hl : 1 ≲[poly] τ) :
    Mold d A (slit d τ f) where
  plays := (hf.support.slit τ).nil
  slot hi := {
    size := ((through_cut (hd.sight hi) ht).smul (hf.slot hi).size).mono (by ugrow [])
    shape hc he := by
      obtain ⟨_, _, q⟩ := (hf.slot hi).shape hc he
      refine ⟨_, _, q.congr ?_⟩
      have p := hd.sight hi
      exact (slit_full p f ht (by ugrow [he, hl, ht, p.ratio, p.ticks, subp_poly])).mono
        fun e => e.comp_tendsto (continuous_snd.tendsto (0, _))
  }

lemma Mold.outside_slit (hf : Mold d A f) (hd : Venue d)
    (ht : Ev (0 < τ)) (hl : 1 ≲[poly] τ) (hx : Ev (x ≠ 0)) :
    Solo poly (A * r) (rad x) (chorus f - chorus (slit d τ f)) x := by
  have hg := hf.slit hd ht hl
  let u : Hy (Gusts H) := fun i _ => f i - slit d τ f i
  have h (i : Hy Lift) (hi : Ev (i ∈ roster d x)) : Joint poly (A * r) (rad x) (u i) x := by
    have hi := hd.mem_roster.mp hi
    have p := hd.sight hi
    by_cases hs : Ev (thin d i x < τ)
    · apply Joint.zero.congr
      filter_upwards [slit_full p f ht hs] with _ e
      exact (e.comp_tendsto (continuous_snd.tendsto ((0 : V 2), x))).mono
        fun _ e => sub_eq_zero.mpr e.symm
    · have j := (hf.slot hi).size_poly.sub (hg.slot hi).size_poly
      exact (j.narrow p.thinMeter.nz (by ugrow [hs, hl, p.ticks, ht])).mono
        (by ugrow [hs, hl, p.ticks, ht])
  refine Joint.solo (u := fun _ => _) ?_
  apply ((Joint.hsum h).mono (by ugrow [hd.card_roster x, count_tick, subp_poly])).congr
  filter_upwards [hf.plays.local_gust hd hx, hg.plays.local_gust hd hx] with _ e g
  filter_upwards [e, g] with _ e g
  dsimp only [gust, u, Pi.sub_apply] at *
  rw [e, g, Finset.sum_sub_distrib]

protected lemma Carols.slit {a : Hy Lot} {F : Hy (Param → Fans H)}
    (hf : Carols a F) (ha : Stage a) (τ : Hy ℝ) :
    Carols a (fun p => slit (a.d p) τ (F p)) where
  plays hp := (hf.plays hp).slit τ
  beat hp := slit_beat (ha.venue hp) (hf.plays hp) (hf.beat hp) τ
  tracks n := by
    refine ev_forall.mpr fun i => ev_forall.mpr fun p => ev_imp.mpr fun hp =>
      ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    by_cases hi : Ev (View (a.d p) i x)
    · filter_upwards [hp, hx, hf.tracks n, ha.tracks_back hp hi n, r_pos]
        with _ hp hx h g hr
      have hc : ContDiff ℝ n (fun z => lipCut (Pulse.d r z / τ)) :=
        (lipCut_cd n).comp ((smooth_d hr).div_const τ)
      exact (g.post hc.contDiffAt).smul (h i p hp x hx)
    · have hz : Ev (∀ p ∈ a.K, ∀ x, ¬Lit (a.d p) i x → slit (a.d p) τ (F p) i x = 0) :=
        ev_forall.mpr fun _ => ev_imp.mpr fun hp =>
          ((hf.plays hp).slit τ).point.mono fun h => h i
      have off := ha.stable_off (s := 2) hp (.of_forall (by intro; norm_num))
        (.of_forall (by intro; norm_num)) (ev_not.mpr hi)
      filter_upwards [hz, off, hp] with _ h g hp
      refine tendsCAt_fixed (c := 0) |>.congr ?_ ?_
      · filter_upwards [g, tendsto_fst.eventually self_mem_nhdsWithin]
          with z hz hq using (h z.1 hq z.2 hz).symm

      · have ht : Tendsto (fun y => (p, y)) (𝓝 x) (𝓝[a.K] p ×ˢ 𝓝 x) :=
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            tendsto_const_nhds (.of_forall fun _ => hp)).prodMk tendsto_id
        exact (ht.eventually g).mono fun y hy => (h p hp y hy).symm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Dome
