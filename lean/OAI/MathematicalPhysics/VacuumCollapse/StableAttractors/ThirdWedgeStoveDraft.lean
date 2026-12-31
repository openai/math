module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Stove

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.ChartFocus
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcColumns
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomainAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.Barrier

/-!
# Inward cones for drum construction [V] H1

Continues `Stove`.
`Drum.inward` works in any image chart, testing the velocity
(pulled back) against candidate normals. It yields
`Flame.sturdy` and `inward`, uniform cone control in the drum's
own coordinates and in unaligned coordinates, respectively.

For a flame we choose the cone direction by spatial position
at the limit: `aim_both`. It works at all times. Thus on
a sufficiently small neighborhood the test holds strictly.
Indeed, we can pass to the limit also in time (mod periods);
normals on the graph flatten to vertical, those on the outer wall
converge to the normals of the limit interface.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open scoped Accelerate

noncomputable section

open Wedge Cyl Set Filter Topology

namespace Wedge.Drum

-- Universal profile for capping moving depth at two tail widths.

def cap (x : ℝ) := x + step x * (2-x)

theorem cap_reg : ContDiff ℝ 1 cap :=
  contDiff_id.add (dip_step.reg.mul (contDiff_const.sub contDiff_id))

theorem cap_bound : ∃ C > (0:ℝ), ∀ x : ℝ, 0 < x → |deriv cap x| * x ≤ C * cap x := by
  obtain ⟨c, h⟩ := isCompact_Icc (a := 0) (b := 2) |>.exists_bound_of_continuousOn
    (cap_reg.continuous_deriv le_rfl).continuousOn
  have p : 0 < max c 1 := lt_max_of_lt_right one_pos
  refine ⟨_, p, fun x px => ?_⟩
  rcases le_or_gt x 2 with l | l
  · exact mul_le_mul ((h _ ⟨px.le, l⟩).trans (le_max_left ..))
      (le_add_of_nonneg_right (mul_nonneg (dip_step.vals _).1 (sub_nonneg.mpr l))) px.le p.le
  have e : cap =ᶠ[𝓝 x] fun _ => 2 := by
    filter_upwards [le_mem_nhds l] with y hy
    rw [cap, step_one hy]; ring
  rw [e.deriv_eq, e.self_of_nhds]
  simp

def ceiling (b : Rates) := cap_bound.choose * b.κ

variable {D : Drum}

theorem ceiling_pos (h : D.Sound) : 0 < ceiling D.b :=
  mul_pos cap_bound.choose_spec.1 h.κ_pos

theorem ceiling_moving (h : D.Sound) (r t : ℝ) :
    |deriv (D.moving r) t| ≤ ceiling D.b * D.moving r t := by
  have p := h.tail_pos
  have e : D.moving r = fun s => D.tail * cap (depth D.b r s / D.tail) := by
    funext s
    rw [moving, cap]; field_simp
  have der := (((cap_reg.differentiable (by simp) _).hasDerivAt.comp t
    ((hasDerivAt_depth D.b r t).div_const D.tail)).const_mul D.tail).deriv
  simp only [Function.comp_apply] at der
  rw [e, der]
  have a := depth_pos D.b r t
  rw [abs_mul, abs_mul, abs_of_pos p, abs_of_pos (div_pos (mul_pos h.κ_pos a) p)]
  have l := cap_bound.choose_spec.2 _ (div_pos a p)
  unfold ceiling
  simp only [div_eq_mul_inv] at l ⊢
  linarith only [mul_le_mul_of_nonneg_left l (mul_pos p h.κ_pos).le]

/-- Inward test: every candidate normal negative on the velocity. -/
def Test (D : Drum) (x v : X 4) : Prop :=
  ∀ k, |k| ≤ ceiling D.b → ∀ n b, D.FaceNormal x k n b → n ⬝ᵥ v < 0

theorem Sound.faces_some (h : D.Sound) {U} (u : D.DrumSet U) (p : X 4) :
    ∃ k, |k| ≤ ceiling D.b ∧ D.HasFaces p k U := by
  have z : |(0:ℝ)| ≤ ceiling D.b := by simpa using (ceiling_pos h).le
  cases u with
  | full => exact ⟨_, z, h.faces_full⟩
  | wedge => exact ⟨_, z, h.faces_wedge⟩
  | raise _ e => exact ⟨_, z, h.faces_raise e⟩
  | cutAt _ e => exact ⟨_, z, h.faces_cutAt e⟩
  | morph _ e r =>
    have hp := (h.moving_mem r (p 0)).1
    refine ⟨_, ?_, h.faces_morph e (div_mul_cancel₀ _ hp.ne').symm⟩
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
    exact ceiling_moving h _ _

theorem backward {s : Set ℝ} {a b : ℝ} (cl : IsClosed s) (ab : a ≤ b) (hb : b ∈ s)
    (step : ∀ t ∈ s, a < t → t ≤ b → s ∈ 𝓝[<] t) : a ∈ s :=
  IsClosed.Icc_subset_of_forall_mem_nhdsWithin (α := ℝᵒᵈ)
    (cl.inter (isClosed_Icc (a := OrderDual.toDual b)))
    hb (fun t h => step t h.1 h.2.2 h.2.1) ⟨ab, le_rfl⟩

/-- Uniform inward steps, by the active-face criterion. -/
theorem inward (h : D.Sound) {φ ψ : X 4 → X 4}
    (l : Function.LeftInverse ψ φ) (r : Function.RightInverse ψ φ)
    (c : Differentiable ℝ ψ) {x v : X 4} (nv : ‖v‖ ≤ 1)
    {δ : ℝ} (p : 0 < δ) (b : δ ≤ 1)
    (t : ∀ y ∈ D.full, dist (φ y) x ≤ 8*δ → ∀ w, dist w v ≤ 2*δ →
      Test D y (fderiv ℝ ψ (φ y) w))
    {s} (u : D.DrumSet s) : InwardAt (φ '' s) x v δ := by
  rw [image_eq_preimage_of_inverse l r]
  apply InwardAt.of_mem (show δ < 2 * δ by linarith only [p])
  intro y hy i w j d hd
  -- Negative parameter for use with HasFaces.earlier.
  let f (a : ℝ) := y + a • (-w)
  let S := f ⁻¹' (ψ ⁻¹' s)
  have cf : Continuous f := by unfold f; fun_prop
  have cl : IsClosed S := ((h.closed u).preimage c.continuous).preimage cf
  suffices -d ∈ S by simpa [S, f] using this
  refine backward cl (neg_nonpos.mpr hd.1.le) (by simpa [S, f]) ?_
  intro a ha q g
  have e : dist (f a) x ≤ 8*δ := by
    have nw := norm_le_insert' w v
    rw [← dist_eq_norm] at nw
    refine (dist_triangle _ y _).trans ?_
    rw [show dist (f a) y = -a * ‖w‖ by simp [f, dist_eq_norm, norm_smul, abs_of_nonpos g]]
    have mul := mul_le_mul (show -a ≤ 2*δ by linarith only [q, hd.2])
      (show ‖w‖ ≤ 3 by linarith only [nw, nv, j, b]) (norm_nonneg _) (by positivity)
    linarith only [mul, i]
  have test := t _ (u.subset_full ha) (by rwa [r]) w j.le
  rw [r] at test
  obtain ⟨k, hk, faces⟩ := h.faces_some u (ψ (f a))
  have der : HasDerivAt f (-w) a := hasDerivAt_affine ..
  have vel := (c _).hasFDerivAt.comp_hasDerivAt a der
  refine (faces.earlier (subset_closure ha) vel.hasDerivWithinAt ?_).mono
    (fun b hx => show ψ (f b) ∈ s from interior_subset hx)
  intro n b hn
  simpa using test k hk _ _ hn

end Wedge.Drum
namespace Station.Stove
open Extensions

open Source Gauge
variable {c : Config} {S : Station c} {T : ℋ (Station c)} {A : Stove T S}

/-- At the limit, testing after either the identity or the station chart.
Pick an inward direction as a function only of spatial position. -/
def dir (y : X 3) : X 3 :=
  if ‖y-focus‖ ≤ 0.05 then -up3 else -ang y

public theorem norm_ang_le (y : X 3) : ‖ang y‖ ≤ 1 := by
  by_cases z : y = 0
  · simp [z]
  exact (norm_le_len _).trans (len_ang z).le

theorem dir_norm (y : X 3) : ‖dir y‖ ≤ 1 := by
  unfold dir
  split
  · simp [up3, Pi.norm_single]
  · simpa using norm_ang_le y

/-- At the limit interface, strictly inwards; at the focus,
also vertically inwards (the obstacle normals limit to vertical). -/
structure Aim (A : Stove T S) (y v : X 4) : Prop where
  radial : fderiv ℝ A.limit y v < 0
  graph : X.tail y = focus → v 1 < 0

public theorem far {p : ℝ → Pose c} (v : ∀ t, (p t).Valid)
    {y : X 4} (hy : 0.04 < ‖X.tail y-focus‖) :
    chart p =ᶠ[𝓝 y] id ∧ unchart p =ᶠ[𝓝 y] id := by
  have i : Continuous (fun z : X 4 => ‖X.tail z-focus‖) :=
    ((X.tailL 3).continuous.sub continuous_const).norm
  have b := i.continuousAt.tendsto.eventually (le_mem_nhds hy)
  exact ⟨b.mono fun _ => chart_support (v _), b.mono fun _ => unchart_support (v _)⟩

/-- Choice works in aligned coordinates, and also pulled back
from unaligned coordinates. -/
theorem aim_both {y : X 4} (hy : y ∈ tube 1) (hr : A.limit y = 0.25) :
    Aim A y (X.cons 0 (dir (X.tail y))) ∧
      Aim A y (fderiv ℝ S.orbit.psi (S.orbit.phi y)
        (X.cons 0 (dir (X.tail (S.orbit.phi y))))) := by
  have lt : (0.04:ℝ) < 0.05 := by norm_num
  by_cases n : ‖X.tail y-focus‖ ≤ 0.05
  · -- Vertical. At this interface alignment preserves verticality.
    have q : ‖X.tail (S.orbit.phi y)-focus‖ ≤ 0.05 := by
      by_contra! z
      have i : S.orbit.psi (S.orbit.phi y) = S.orbit.phi y :=
        unchart_support (A.winds.valid _) (lt.trans z).le
      rw [show S.orbit.psi (S.orbit.phi y) = y from A.winds.charted.left y] at i
      rw [i] at n
      exact z.not_ge n
    have m {e} (p : ‖e-focus‖ ≤ 0.05) : X.cons 0 (dir e) = -up4 := by
      rw [dir, ite_eq_left p, up4, ← X.cons_neg, neg_zero]
    rw [m n, m q]
    obtain ⟨⟨a, p, e⟩, f⟩ := A.up_phi hy hr q
    have d₁ : DifferentiableAt ℝ S.orbit.phi y :=
      (A.winds.charted.reg _ trivial).diff (by decide)
    have d₂ : DifferentiableAt ℝ S.orbit.psi (S.orbit.phi y) :=
      (A.winds.charted.inverse _ trivial).diff (by decide)
    have l : S.orbit.psi ∘ S.orbit.phi = id := funext A.winds.charted.left
    have z : fderiv ℝ S.orbit.psi (S.orbit.phi y) up4 = a⁻¹ • up4 := by
      rw [eq_inv_smul_iff₀ p.ne', ← ContinuousLinearMap.map_smul, ← e,
        ← ContinuousLinearMap.comp_apply, ← fderiv_comp y d₂ d₁, l]
      simp
    rw [ContinuousLinearMap.map_neg, z]
    have o : up4 1 = 1 := rfl
    refine ⟨⟨?_, fun _ => by simp [o]⟩, ⟨?_, fun _ => by simpa [o]⟩⟩
    · rw [ContinuousLinearMap.map_neg]; exact neg_neg_of_pos f
    rw [ContinuousLinearMap.map_neg, ContinuousLinearMap.map_smul]
    exact neg_neg_of_pos (mul_pos (inv_pos.mpr p) f)
  -- Radial. Alignment is the identity here.
  obtain ⟨p, r⟩ : S.orbit.phi =ᶠ[𝓝 y] id ∧ S.orbit.psi =ᶠ[𝓝 y] id :=
    far A.winds.valid (lt.trans (not_le.mp n))
  rw [p.self_of_nhds, id_eq, r.fderiv_eq]
  simp only [fderiv_id, ContinuousLinearMap.id_apply, and_self]
  refine ⟨?_, fun j => (n (by rw [j, sub_self, norm_zero]; norm_num)).elim⟩
  have i : A.limit =ᶠ[𝓝 y] A.f₀ := p.mono fun _ e => congrArg _ e
  have k : X.cons 0 (dir (X.tail y)) = -radial y := by
    rw [dir, ite_eq_right n, radial, ← X.cons_neg, neg_zero]
  rw [i.fderiv_eq, k, ContinuousLinearMap.map_neg]
  rw [i.self_of_nhds] at hr
  exact neg_neg_of_pos (A.cert₀.pos.trans_le (A.cert₀.slope _ trivial hy
    ((A.cert₀.eq _ trivial hy).mp hr).ge))

-- Small slopes for obstacles on the patch

namespace Flame
open scoped Dominance

variable {D : ℋ Drum} {d : ℋ ℝ} (h : A.Flame D d)
include h

theorem normal {x : ℋ (X 4)} (hp : Ev (‖D.rel x‖ ≤ D.patch))
    {w s k : ℋ ℝ} (hw : Ev (w ∈ Icc D.lower D.upper))
    (hs : Ev (|s| ≤ Drum.steep*(D.upper-D.lower)))
    (hk : Ev (|k| ≤ Drum.ceiling D.b)) :
    Cv (k*s*D.ρ x) 0 ∧ Cv (D.tilt w s (D.θ x)) 0 := by
  have l : Ev (|k| ≤ Drum.ceiling S.v) := by evt [hk, h.rate] with hk e; rwa [← e]
  obtain ⟨_, window, tiny⟩ := h.gauge
  exact Drum.flat_local h.sound h.rate A.winds.rates window
    (by dominance only [tiny, hp]) hp hw hs (by dominance only [l])

theorem thin_hi {θ : ℋ (X 2)} (hp : Ev (‖θ‖ ≤ D.patch)) :
    Cv (fderiv ℝ D.hi θ) 0 := by
  have t := h.normal (x := D.pt 0 0 θ) (w := D.upper) (s := 0) (k := 0)
    (by simpa [X.norm_cons])
    (h.sound.mono fun f => ⟨(sub_pos.mp f.width_pos).le, le_rfl⟩)
    (h.sound.mono fun f => by
      rw [abs_zero]
      exact mul_nonneg (by simpa using Drum.dip_step.slope 0) f.width_pos.le)
    (h.sound.mono fun f => by simpa using (Drum.ceiling_pos f).le)
  have c (i : Fin 2) : Cv (pd i D.hi θ) 0 := by
    simpa [Drum.tilt] using! (tendsto_pi_nhds.mp t.2 i).neg
  simpa [Function.comp_def, sum_columnL_pd] using tendsto_finsetSum Finset.univ
    (fun i _ => ((columnL (X 2) ℝ i).continuous.tendsto 0).comp (c i))

public theorem hi_lip : Ev (LipschitzOnWith 1 D.hi (Metric.closedBall 0 D.patch)) := by
  have b : Ev (∀ θ ∈ Metric.closedBall 0 D.patch, ‖fderiv ℝ D.hi θ‖ ≤ 1) := by
    simp only [Ev.forall_iff, Ev.imp_iff, Metric.mem_closedBall, dist_zero_right]
    intro θ p
    exact (h.thin_hi p).norm.eventually (ge_mem_nhds (by simp))
  evt [b, h.sound] with b f
  exact (convex_closedBall ..).lipschitzOnWith_of_nnnorm_fderiv_le
    (fun _ _ => f.hi_reg.differentiable one_ne_zero _) b

theorem test {x : ℋ (X 4)} (hx : Ev (x ∈ tube 1))
    {n : ℋ ℤ} {y} (cx : Cv (x-X.cons (n*S.L) 0) y)
    {v : ℋ (X 4)} {u} (cv : Cv v u) (aim : A.limit y = 0.25 → Aim A y u) :
    Ev (D.Test x v) := by
  have f := h.cv hx cx
  simp only [Drum.Test, Ev.imp_iff, Ev.forall_iff]
  intro k hk
  -- Lift case split: rim or graph normal.
  have make := Ev.all (fun [Cur] => @Drum.FaceNormal.rec D x k (fun m _ _ => m ⬝ᵥ v < 0))
  simp only [Ev.imp_iff, Ev.forall_iff] at make
  apply make
  · intro r
    have e : A.limit y = 0.25 :=
      sub_eq_zero.mp (tendsto_nhds_unique_of_eventuallyEq f.1 tendsto_const_nhds r)
    have n := (f.2.clm_apply cv).eventually (gt_mem_nhds (aim e).radial)
    evt [n] with n
    rw [dotProduct_comm]
    rwa [fderiv_eq_sum] at n
  intro w s p hw hs _
  have z : X.tail y = focus := by
    have m := cx.xtail.sub_const focus
    refine sub_eq_zero.mp (tendsto_nhds_unique_of_eventuallyEq m (h.patch_cv p) ?_)
    evt [h.center] with e
    change X.tail (x-_) - focus = X.tail x - _
    simp [e]
  have b : X.cons 0 (X.cons 1 0) ⬝ᵥ u < 0 := by
    have e : A.limit y = 0.25 := by simpa [← z] using A.limit_axis (y 0)
    rw [show X.cons 0 (X.cons 1 (0 : X 2)) = Pi.single 1 1 by ext i; fin_cases i <;> rfl]
    simpa using (aim e).graph z
  have cont : Continuous (fun z : X 4 × X 4 => z.1 ⬝ᵥ z.2) := by unfold dotProduct; fun_prop
  obtain ⟨j, l⟩ := h.normal p hw hs hk
  have m := (cont.tendsto _).comp ((j.xcons ((cv_const (a := 1)).xcons l)).prodMk_nhds cv)
  exact m.eventually_lt_const b

end Flame

/-- Convergence of a pair of inverse charts to the stationary charts. -/
public structure Print (S : Station c) (φ ψ : ℋ (X 4 → X 4)) : Prop where
  left : Ev (Function.LeftInverse ψ φ)
  right : Ev (Function.RightInverse ψ φ)
  reg : Ev (Differentiable ℝ ψ)
  charts {n : ℋ ℤ} {x : ℋ (X 4)} {y} (cx : Cv (x-X.cons (n*S.L) 0) y) :
    CvJet 1 (fun z => φ z-X.cons (n*S.L) 0) x S.orbit.phi y ∧
    CvJet 1 (fun z => ψ z-X.cons (n*S.L) 0) x S.orbit.psi y

public theorem print_station (A : Stove T S) : Print S T.orbit.phi T.orbit.psi where
  left := A.mild.ev.mono fun h => h.charted.left
  right := A.mild.ev.mono fun h => h.charted.right
  reg := A.mild.ev.mono fun h x => (h.charted.inverse x trivial).diff (by decide)
  charts cx := ⟨(A.mild.charts cx).1.lower (by decide), (A.mild.charts cx).2.lower (by decide)⟩

namespace Flame
variable {D : ℋ Drum} {d : ℋ ℝ} (h : A.Flame D d) {C : ℋ ℝ} (p : Blow C)
include h p

theorem inward_base (φ ψ : ℋ (X 4 → X 4))
    (l : Ev (Function.LeftInverse ψ φ)) (r : Ev (Function.RightInverse ψ φ))
    (j : Ev (Differentiable ℝ ψ))
    (F : X 4 → X 4) (B : X 4 → (X 4 →L[ℝ] X 4))
    (charts : ∀ (n : ℋ ℤ) (x : ℋ (X 4)) y, Cv (x-X.cons (n*S.L) 0) y →
      Cv (φ x-X.cons (n*S.L) 0) (F y) ∧ Cv (fderiv ℝ ψ (φ x)) (B y))
    (aim : ∀ y ∈ tube 1, A.limit y = 0.25 →
      Aim A y (B y (X.cons 0 (dir (X.tail (F y)))))) :
    Ev (D.InwardImage φ C⁻¹) := by
  apply Ev.forall_iff.mpr
  intro ξ
  -- Use spatial limit (junk only if unavailable, when the test is vacuous).
  let z := curU.limUnder (@ξ)
  let v := X.cons 0 (dir z)
  have norm : ‖v‖ ≤ 1 := by simpa [v, X.norm_cons] using dir_norm z
  suffices e : Ev (∀ t, ∀ x ∈ D.full, dist (φ x) (X.cons t ξ) ≤ 8*C⁻¹ →
      ∀ w, dist w v ≤ 2*C⁻¹ → D.Test x (fderiv ℝ ψ (φ x) w)) by
    evt [h.sound, l, r, j, p 1, e] with s l r j b e
    exact ⟨_, dir_norm z, fun t _ => Drum.inward s l r j norm
      (inv_pos.mpr (one_pos.trans_le b)) (inv_le_one_of_one_le₀ b) (e t)⟩
  simp only [Ev.forall_iff, Ev.imp_iff]
  intro t x u i w k
  have a := u.mono fun m => m.1
  obtain ⟨n, y, c⟩ := Wrap.block A.winds.opt.pos a
  have hy : y ∈ tube 1 := le_of_tendsto (rad_wrap c) a
  obtain ⟨m, b⟩ := charts n _ _ c
  have g : Cv (X.cons t ξ-X.cons (n*S.L) 0) (F y) := by
    apply m.congr_dist
    simp only [dist_sub_right]
    exact squeeze_zero' (Ev.all dist_nonneg) i (by simpa using p.inv.const_mul 8)
  have e : z = X.tail (F y) := (show Cv ξ _ by simpa using g.xtail).limUnder_eq
  have cw : Cv w v := tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero' (Ev.all dist_nonneg) k (by simpa using p.inv.const_mul 2))
  exact h.test a c (b.clm_apply cw) (by simpa [v, e] using aim y hy)

public theorem sturdy : Ev (D.Sturdy C⁻¹) := by
  have i : Ev (D.InwardImage id C⁻¹) :=
    h.inward_base p id id (Ev.all (fun _ => rfl)) (Ev.all (fun _ => rfl))
      (Ev.all differentiable_id) id (fun _ => .id ℝ _) (fun _ _ _ c =>
        ⟨c, by simp⟩) (fun _ hy hr => (aim_both hy hr).1)
  evt [h.sound, i, p.pos] with s i c
  exact ⟨s, inv_pos.mpr c, i⟩

public theorem inward {φ ψ : ℋ (X 4 → X 4)} (m : Print S φ ψ) :
    Ev (D.InwardImage φ C⁻¹) := by
  refine h.inward_base p _ _ m.left m.right m.reg S.orbit.phi
    (fun y => fderiv ℝ S.orbit.psi (S.orbit.phi y)) ?_
    (fun _ hy hr => (aim_both hy hr).2)
  intro n x y c
  have d := (m.charts c).1.val
  exact ⟨d, by simpa [fderiv_sub_const] using (m.charts d).2.fderiv_cv le_rfl⟩

end Flame

end Station.Stove

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
