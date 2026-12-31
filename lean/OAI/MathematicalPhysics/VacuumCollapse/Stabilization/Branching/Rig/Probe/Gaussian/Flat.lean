module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Probe.Gaussian.Feedback
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Probe.Gaussian.Launch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.GeometryAPI
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Probe.Gaussian

/-!
# Flat jet transport

Along a beam, solve transport degree by degree across the ray. Above
the degree-zero ODE, avoid explicit matrix-coefficient jet systems:
use a moving set of generators of functions vanishing on the ray,
constant along transport through first order. Use Euler homogeneity
to peel off one such generator, then lower-degree transport.

Also: flatness calculus, and conversion of flatness to quantitative
jet bounds and negligible errors on the shrinking tube (Mb).

Given second-order phase and Jacobi data satisfying a `Lens` criterion,
we run flatness-based iterations in the eikonal and amplitude, delivering
the full raw beam specification (`Lens.beam`).
-/

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped Extensions.Matrix SmoothBranching.Ultra.Grow SmoothBranching.Ultra.Plateau.Tac BJ
open SmoothBranching SmoothBranching.Rig

open SmoothBranching.Ultra SmoothBranching.Bichar SmoothBranching.Cyl SmoothBranching.EAlg SmoothBranching.Render SmoothBranching.WJ SmoothBranching.Rig.Zoom Filter
open Matrix
open scoped Matrix.Norms.Elementwise ContDiff Topology ComplexConjugate
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

abbrev Space := Fin 3

/-- Order of vanishing across a time slice, in a differentiable context. -/
def Van : ℕ → (V 4 → E) → V 4 → Prop
  | 0, _, _ => True
  | n + 1, f, x => f x = 0 ∧ ∀ i : Space, Van n (pd i.succ f) x

section
open SmoothBranching.Extensions
variable {m n : ℕ} {f g : V 4 → E} {x : V 4}

lemma cd_pd (h : ContDiffAt ℝ ↑(n + 1) f x) (i : Fin 4) : ContDiffAt ℝ n (pd i f) x :=
  h.pd i (by simp)

lemma cd_lower (h : ContDiffAt ℝ ↑(n + 1) f x) : ContDiffAt ℝ n f x :=
  h.of_le (by exact_mod_cast Nat.le_succ n)

lemma cd_diff (h : ContDiffAt ℝ ↑(n + 1) f x) : DifferentiableAt ℝ f x :=
  h.differentiableAt (by exact_mod_cast n.succ_ne_zero)

lemma cd_two (h : ContDiffAt ℝ ↑(n + 2) f x) : ContDiffAt ℝ 2 f x :=
  h.of_le (by exact_mod_cast Nat.le_add_left 2 n)

lemma nearby (h : ContDiffAt ℝ n f x) : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ n f y :=
  h.eventually (by simp)

namespace Van

lemma lower (h : Van (n + 1) f x) : Van n f x := by
  induction n generalizing f with
  | zero => trivial
  | succ n ih => exact ⟨h.1, fun i => ih (h.2 i)⟩

lemma down (h : Van m f x) (le : n ≤ m) : Van n f x := by
  induction le with
  | refl => exact h
  | step _ ih => exact ih h.lower

lemma congr (h : Van n f x) (he : g =ᶠ[𝓝 x] f) : Van n g x := by
  induction n generalizing f g with
  | zero => trivial
  | succ n ih =>
    exact ⟨he.self_of_nhds.trans h.1, fun i => ih (h.2 i) (he.pd _)⟩

lemma zero : Van n (fun _ => (0 : E)) x := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨rfl, fun _ => ih.congr (.of_forall fun _ => by simp [pd])⟩

lemma add (h : Van n f x) (hg : Van n g x) (a : ContDiffAt ℝ n f x) (b : ContDiffAt ℝ n g x) :
    Van n (fun y => f y + g y) x := by
  induction n generalizing f g with
  | zero => trivial
  | succ n ih =>
    refine ⟨by dsimp only; rw [h.1, hg.1, add_zero], fun i => ?_⟩
    apply (ih (h.2 i) (hg.2 i) (cd_pd a _) (cd_pd b _)).congr
    filter_upwards [nearby a, nearby b] with y a b using pd_fun_add (cd_diff a) (cd_diff b)

lemma map (L : E →L[ℝ] F) (h : Van n f x) (a : ContDiffAt ℝ n f x) :
    Van n (fun y => L (f y)) x := by
  induction n generalizing f with
  | zero => trivial
  | succ n ih =>
    refine ⟨by dsimp only; rw [h.1, map_zero], fun i => (ih (h.2 i) (cd_pd a _)).congr ?_⟩
    exact (nearby a).mono fun _ a => pd_clm_comp _ (cd_diff a)

lemma diff (h : Van n f x) (i : Space) : Van (n - 1) (pd i.succ f) x := by
  cases n with
  | zero => trivial
  | succ _ => exact h.2 i

lemma bilinear {g : V 4 → F} (L : E →L[ℝ] F →L[ℝ] G) {k} (le : k ≤ m + n)
    (h : Van m f x) (hg : Van n g x) (a : ContDiffAt ℝ k f x) (b : ContDiffAt ℝ k g x) :
    Van k (fun y => L (f y) (g y)) x := by
  induction k generalizing m n f g with
  | zero => trivial
  | succ k ih =>
    constructor
    · dsimp only
      rcases (show 1 ≤ m ∨ 1 ≤ n by omega) with p|p
      · rw [(h.down p).1]; simp
      · rw [(hg.down p).1, map_zero]
    intro i
    have v := add (ih (by omega) (h.diff i) hg (cd_pd a _) (cd_lower b))
      (ih (by omega) h (hg.diff i) (cd_lower a) (cd_pd b _))
      ((L.contDiff.contDiffAt.comp x (cd_pd a _)).clm_apply (cd_lower b))
      ((L.contDiff.contDiffAt.comp x (cd_lower a)).clm_apply (cd_pd b _))
    apply v.congr
    filter_upwards [nearby a, nearby b] with y a b using pd_bilinear L (cd_diff a) (cd_diff b)

variable {d : BeamPath} {q : ℝ}

private lemma zero_time (h : ∀ᶠ s in 𝓝 q, Van 2 f (d.center s))
    (hc : DifferentiableAt ℝ d.center q) (a : DifferentiableAt ℝ f (d.center q)) :
    pd 0 f (d.center q) = 0 := by
  have v := hc.hasDerivAt
  have v0 : deriv d.center q 0 = 1 := (hasDerivAt_pi.mp v 0).unique (hasDerivAt_id q)
  have k := (a.hasFDerivAt.comp_hasDerivAt q v).unique
    ((hasDerivAt_const q (0 : E)).congr_of_eventuallyEq (h.mono fun _ h => h.1))
  rw [fderiv_apply_eq_sum_pd, Fin.sum_univ_succ, v0, one_smul] at k
  simpa [show ∀ i : Fin 3, pd i.succ f (d.center q) = 0 from fun i => (h.self_of_nhds.2 i).1] using k

lemma time (h : ∀ᶠ s in 𝓝 q, Van (n + 1) f (d.center s))
    (hc : DifferentiableAt ℝ d.center q)
    (a : ContDiffAt ℝ ↑(n + 1) f (d.center q)) :
    Van n (pd 0 f) (d.center q) := by
  induction n generalizing f with
  | zero => trivial
  | succ n ih =>
    refine ⟨zero_time (h.mono fun _ h => h.down (by omega)) hc (cd_diff a), fun i => ?_⟩
    apply (ih (h.mono fun _ h => h.2 i) (cd_pd a _)).congr
    exact (nearby a).mono fun _ a => pd_comm (cd_two a) ..

end Van

/-- Spatial offset from center. -/
def offset (d : BeamPath) (i : Space) (x : V 4) :=
  x i.succ - d.center (x 0) i.succ

@[simp] lemma offset_center (d : BeamPath) (i : Space) (q : ℝ) :
    offset d i (d.center q) = 0 := sub_self _

lemma pd_time {f : ℝ → E} (h : DifferentiableAt ℝ f (x 0)) (i : Space) :
    pd i.succ (fun y => f (y 0)) x = 0 := by
  rw [pd_fun_comp h (differentiableAt_apply 0 x), pd_proj, ite_eq_right (Ne.symm (Fin.succ_ne_zero _)), map_zero]

variable {d : BeamPath}

lemma diff_time {f : ℝ → E} (h : DifferentiableAt ℝ f (x 0)) :
    DifferentiableAt ℝ (fun y => f (y 0)) x := h.comp x (differentiableAt_apply 0 x)

lemma diff_offset (hc : DifferentiableAt ℝ d.center (x 0)) (j) :
    DifferentiableAt ℝ (offset d j) x :=
  (differentiableAt_apply _ x).sub
    (diff_time (differentiableAt_pi.mp hc _))

lemma pd_offset (hc : DifferentiableAt ℝ d.center (x 0)) (i j : Space) :
    pd i.succ (offset d j) x = if j = i then 1 else 0 := by
  have h := differentiableAt_pi.mp hc j.succ
  change pd _ (fun y => _ - _) _ = _
  rw [pd_fun_sub (differentiableAt_apply _ x) (diff_time h),
    pd_time h, pd_proj]
  simp

def euler (d : BeamPath) (n : ℕ) (f : V 4 → E) (x : V 4) :=
  (n : ℝ) • f x - ∑ i, offset d i x • pd i.succ f x

lemma pd_euler (a : ContDiffAt ℝ ↑(n + 2) f x) (hc : DifferentiableAt ℝ d.center (x 0)) (i : Space) :
    pd i.succ (euler d (n + 1) f) x = euler d n (pd i.succ f) x := by
  have H (j : Space) := cd_diff (cd_pd a j.succ)
  have J (j) := (diff_offset hc j).fun_smul (H j)
  unfold euler
  rw [pd_fun_sub (differentiableAt_const _ |>.fun_smul (cd_diff a)) (.fun_sum (fun j _ => J j)),
    pd_fun_sum (fun j _ => J j)]
  change pd _ ((↑(n + 1) : ℝ) • f) x - _ = _
  rw [pd_const_smul]
  simp only [pd_fun_smul (diff_offset hc _) (H _), pd_comm (cd_two a) i.succ,
    Finset.sum_add_distrib, pd_offset hc]
  simp [add_smul, ← sub_sub]

lemma Van.euler_up {q} (h : Van n f (d.center q)) (a : ContDiffAt ℝ ↑(n + 1) f (d.center q))
    (hc : ∀ᶠ s in 𝓝 q, DifferentiableAt ℝ d.center s) :
    Van (n + 1) (euler d n f) (d.center q) := by
  induction n generalizing f with
  | zero => exact ⟨by simp [euler], fun _ => trivial⟩
  | succ n ih =>
    refine ⟨by simp [euler, h.1], fun i => (ih (h.2 i) (cd_pd a _)).congr ?_⟩
    filter_upwards [nearby a, (continuous_apply 0).continuousAt.eventually hc] with y a c
    exact pd_euler a c i
end

section

variable [Zoom] [Depth] {d : Hy BeamPath} {f g : Hy (V 4 → E)} {x : Hy (V 4)} {q : Hy ℝ}

structure Flat (d : Hy BeamPath) (n : ℕ) (f : Hy (V 4 → E)) : Prop where
  path : Rails d
  mild : Mild d f
  van {q : Hy ℝ} : Ev (q ∈ d.interval) → Ev (Van n f (d.center q))

variable {m n : ℕ}

lemma Mild.flat (h : Mild d f) (a : Rails d) : Flat d 0 f := ⟨a, h, fun _ => .of_forall trivial⟩

namespace Flat

lemma down (h : Flat d m f) (le : n ≤ m) : Flat d n f :=
  ⟨h.path, h.mild, fun t => (h.van t).mono fun h => h.down le⟩

lemma zero (a : Rails d) : Flat d n (fun _ => (0 : E)) :=
  ⟨a, fun _ _ => .zero, fun _ => .of_forall Van.zero⟩

lemma center (h : Flat d (n + 1) f) (t : Ev (q ∈ d.interval)) : Ev (f (d.center q) = 0) :=
  (h.van t).mono fun h => h.1

end Flat

lemma Mild.level (h : Mild d f) (a : Rails d)
    (v : ∀ q : Hy ℝ, Ev (q ∈ d.interval) → Ev (f (d.center q) = 0)) : Flat d 1 f :=
  ⟨a, h, fun {q} t => (v q t).mono fun h => ⟨h, fun _ => trivial⟩⟩

variable [Early] [Slow]

lemma Mild.diff (h : Mild d f) (s : OnTube d x) : Ev (DifferentiableAt ℝ f x) :=
  (h x s).diff s.one

lemma Rails.path_diff (a : Rails d) : Ev (∀ q ∈ d.interval, DifferentiableAt ℝ d.center q) := by
  refine ev_forall.mpr fun q => ev_imp.mpr fun t => ?_
  let s := a.toInput.ctr t
  filter_upwards [(a.center_jet s).diff s.one] with i h
  let f := fun z => Function.update (d.center q) 0 z
  have g : DifferentiableAt ℝ f q := by
    refine differentiableAt_pi.mpr fun i => ?_
    by_cases e : i = 0
    · subst i; simp only [f, Function.update_self]; exact differentiableAt_id
    · simp only [f, Function.update_of_ne e]
      exact differentiableAt_const _
  have e : f q = d.center q := Function.update_eq_self ..
  have k : DifferentiableAt ℝ (fun z => d.center (f z 0)) q :=
    DifferentiableAt.comp (g := fun y : V 4 => d.center (y 0)) q (e.symm ▸ h) g
  simpa [f] using k

lemma Rails.open_tube (a : Rails d) : Ev (IsOpen (d.tube (width r))) := by
  filter_upwards [a.path_diff] with i h
  refine isOpen_iff_mem_nhds.mpr fun y ⟨t, u⟩ => ?_
  have s := (continuous_apply 0).continuousAt (x := y)
  have c := (h _ t).continuousAt.comp (f := fun y : V 4 => y 0) s
  exact (s.eventually (isOpen_Ioo.mem_nhds t)).and
    ((continuousAt_id.dist c).eventually_lt
      (continuousAt_const.mul ((continuous_rad.continuousAt).comp c)) u)

lemma Rails.germ (a : Rails d) (s : OnTube d x) {P : Hy (V 4 → Prop)}
    (h : ∀ y : Hy (V 4), OnTube d y → Ev (P y)) : Ev (∀ᶠ y in 𝓝 x, P y) := by
  have u : Ev (∀ y ∈ d.tube (width r), P y) :=
    ev_forall.mpr fun y => ev_imp.mpr fun t => h y ⟨s.data, t⟩
  filter_upwards [a.open_tube, s.tube, u] with i o t u
  exact eventually_of_mem (o.mem_nhds t) fun y => u y

lemma Mild.congr (h : Mild d f) (a : Rails d) (e : ∀ y : Hy (V 4), OnTube d y → Ev (g y = f y)) : Mild d g :=
  fun y s => (h y s).congr (a.germ s e)

lemma Mild.differentiate (h : Mild d f) (i) : Mild d (D i f) :=
  fun x s => ((h x s).D s.one i).mono (by ugrow [])

namespace Flat

lemma ctr (h : Flat d n f) (t : Ev (q ∈ d.interval)) :
    OnTube d (d.center q) := h.path.toInput.ctr t

lemma congr (h : Flat d n f) (e : ∀ y : Hy (V 4), OnTube d y → Ev (g y = f y)) : Flat d n g := by
  refine ⟨h.path, h.mild.congr h.path e, fun t => ?_⟩
  filter_upwards [h.van t, h.path.germ (h.ctr t) (P := fun y => g y = f y) e] with i h he using h.congr he

lemma cd (h : Flat d n f) (t : Ev (q ∈ d.interval)) (k : ℕ) :
    Ev (ContDiffAt ℝ k f (d.center q)) :=
  let s := h.ctr t; (h.mild _ s).cd s.one k

lemma add (h : Flat d n f) (hg : Flat d n g) : Flat d n (fun y => f y + g y) := by
  refine ⟨h.path, fun y s => (h.mild y s).add (hg.mild y s), fun t => ?_⟩
  filter_upwards [h.van t, hg.van t, h.cd t n, hg.cd t n] with i v w a b using v.add w a b

lemma map (L : E →L[ℝ] F) (h : Flat d n f) : Flat d n (fun y => L (f y)) := by
  refine ⟨h.path, fun y s => (h.mild y s).map _, fun t => ?_⟩
  filter_upwards [h.van t, h.cd t n] with i v a using v.map L a

lemma neg (h : Flat d n f) : Flat d n (fun y => -f y) :=
  h.map (-ContinuousLinearMap.id ℝ E)

lemma sub (h : Flat d n f) (hg : Flat d n g) : Flat d n (fun y => f y - g y) := by
  simp only [sub_eq_add_neg]; exact h.add hg.neg

lemma bilinear (L : E →L[ℝ] F →L[ℝ] G) (h : Flat d m f)
    {g : Hy (V 4 → F)} (hg : Flat d n g) : Flat d (m + n) (fun y => L (f y) (g y)) := by
  refine ⟨h.path, fun y s => ((h.mild y s).bilinear L (hg.mild y s)).mono (by ugrow []), fun t => ?_⟩
  filter_upwards [h.van t, hg.van t, h.cd t (m + n), hg.cd t (m + n)]
    with i v w a b using v.bilinear L le_rfl w a b

lemma sum {ι : Type} [Fintype ι] {p : Hy (ι → V 4 → E)} (a : Rails d)
    (h : ∀ i, Flat d n (p i)) : Flat d n (fun y => ∑ i, p i y) := by
  classical
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero a
  | @insert i _ hne ih => simp only [Finset.sum_insert hne]; exact (h i).add ih

lemma const_smul (h : Flat d n f) (c : ℝ) : Flat d n (fun y => c • f y) :=
  h.map (c • ContinuousLinearMap.id ℝ E)

lemma van_pd (h : Flat d (n + 1) f) (t : Ev (q ∈ d.interval)) (i) :
    Ev (Van n (pd i f) (d.center q)) := by
  induction i using Fin.cases with
  | zero =>
    have v : Ev (∀ q ∈ d.interval, Van (n + 1) f (d.center q)) :=
      ev_forall.mpr fun _ => ev_imp.mpr h.van
    filter_upwards [h.path.path_diff, v, t, h.cd t (n + 1)] with i c v t a
    exact Van.time (eventually_of_mem (isOpen_Ioo.mem_nhds t) v) (c _ t) a
  | succ i => exact (h.van t).mono fun v => v.2 i

lemma diff (h : Flat d (n + 1) f) (i) : Flat d n (D i f) := by
  refine ⟨h.path, h.mild.differentiate _, fun t => ?_⟩
  filter_upwards [h.van_pd t i, h.cd t (n + 1), (h.ctr t).mem] with j v a x
  exact Van.bilinear (ContinuousLinearMap.lsmul ℝ ℝ) (Nat.le_add_left n 0)
    (by trivial) v (contDiffAt_rad x) (cd_pd a _)

lemma csmul [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] {w : Hy (V 4 → ℂ)}
    (hw : Flat d m w) (h : Flat d n f) : Flat d (m + n) (fun y => w y • f y) :=
  hw.bilinear (ContinuousLinearMap.lsmul ℝ ℂ) h

end Flat
end

section
variable [Zoom] {δ A : Hy ℝ} {f : Hy (V 4 → E)} {x : Hy (V 4)}

lemma grade_fderiv (u : Scale δ x) (h : ∀ i, Grade δ A (D i f) x) :
    Grade δ (A / rad x) (fderiv ℝ f) x := by
  let L := fun i => ContinuousLinearMap.smulRightL ℝ (V 4) E (.proj i)
  have g : Grade δ (A / rad x) (fun y => ∑ i, L i (pd i f y)) x := by
    refine Grade.sum (p := fun y i => L i (pd i f y)) fun i => Grade.map (L i) ?_
    have v : Grade δ (A / rad x) (fun y => (rad y)⁻¹ • D i f y) x := by
      bjet [u.rad_inv, h i]
    apply v.congr
    filter_upwards [u.mem] with j hx
    filter_upwards [isOpen_X.mem_nhds hx] with y hy using
      (inv_smul_smul₀ (rad_pos_iff.mpr hy).ne' _).symm
  apply g.congr
  refine .of_forall (.of_forall fun y => ?_)
  refine ContinuousLinearMap.ext fun v => ?_
  rw [fderiv_apply_eq_sum_pd, _root_.sum_apply]
  rfl

variable [Depth] [Early] [Slow] {d : Hy BeamPath} {n : ℕ}

lemma seg_offset (s : OnTube d x) {y : Hy (V 4)}
    (h : Ev (y ∈ segment ℝ (d.center (x 0)) x)) :
    rad y ≐ rad x ∧ dist y (d.center (y 0)) ≲ dist x (d.center (x 0)) := by
  have e : Ev (y 0 = x 0) := by
    filter_upwards [h] with i h
    obtain ⟨a, b, _, _, e, h⟩ := h
    rw [← h]
    simp [← add_mul, e]
  have er : Ev (rad (d.center (y 0)) = rad (d.center (x 0)) ∧
      dist y (d.center (y 0)) = dist y (d.center (x 0))) :=
    e.mono fun h => by rw [h]; exact ⟨rfl, rfl⟩
  ugrow [seg_dist h, er, (s.segment h).near_rad.2, s.near_rad.2]

lemma Flat.shift (h : Flat d n f) (s : OnTube d x) (u : Scale δ x)
    (hd : dist x (d.center (x 0)) ≲[subp] δ * rad x) : Grade δ (δ ^ n) f x := by
  induction n generalizing f x with
  | zero => simp only [pow_zero]; exact (h.mild x s).shrink s.one u.bound
  | succ n ih =>
    refine Grade.of_fderiv ?_ (by simpa using (h.mild x s).cd s.one 1) ?_
    · have est : ‖f x - f (d.center (x 0))‖ ≲[subp]
          (δ ^ n / rad x) * dist x (d.center (x 0)) := by
        refine meanValue fun y t => ⟨h.mild.diff (s.segment t), ?_⟩
        have v : Scale δ y := ⟨u.pos, u.bound, (s.segment t).mem⟩
        exact (grade_fderiv v (fun i =>
          ih (h.diff i) (s.segment t) v (by ugrow [seg_offset s t, hd]))).val.trans
          (by ugrow [seg_offset s t])
      simp only [pow_succ]
      have e : Ev (f x - f (d.center (x 0)) = f x) :=
        (h.center s.time).mono fun h => by rw [h, sub_zero]
      vgrow [e, est, hd]
    · exact (grade_fderiv u (fun i => ih (h.diff i) s u hd)).mono
        (by simp only [pow_succ]; ugrow [u.pos])

lemma Flat.value (h : Flat d (n + 1) f) (s : OnTube d x) :
    ‖f x‖ ≲[subp] (dist x (d.center (x 0)) / rad x) ^ (n + 1) := by
  by_cases hx : Ev (x = d.center (x 0))
  · have e : Ev (f x = 0) := by
      filter_upwards [hx, h.center s.time] with i e h
      rw [e]; exact h
    vgrow [e]
  · have p : Ev (0 < dist x (d.center (x 0))) := (ev_not.mpr hx).mono dist_pos.mpr
    exact (h.shift s ⟨by ugrow [p, s.pos], by ugrow [s.close, s.near_rad.2], s.mem⟩
      (by ugrow [s.pos])).val

/-- Formal solution through all standard orders gives a tiny residual
on the actual shrinking tube. -/
lemma flat_tiny (h : ∀ n, Flat d n f) (s : OnTube d x) : TinyJet f x := by
  have u : Scale (width r) x := ⟨width_pitch.1, by ugrow [width_pitch], s.mem⟩
  refine TinyJet.of_r_nat s.mem fun n => ?_
  have g := (h (4 * n)).shift s u (by ugrow [s.near, s.near_rad.2])
  refine (g.shrink u (by unfold width; ugrow [pitch])).mono ?_
  simp only [pow_mul]
  exact (show width r ^4 ≲[subp] r by unfold width; ugrow [pitch]).pow n
end

/-! ### Moving generators -/

abbrev Axis := Space → V 4 → ℂ
abbrev BasisField := Space → Axis

section
variable [Zoom] [Depth]

/-- Mild moving coordinates, to be built using the inverse of a Jacobi
matrix. Only need generation in one direction. -/
structure Compass (d : Hy BeamPath) (w : Hy Axis) (B : Hy BasisField) : Prop where
  coord (j) : Flat d 1 (w j)
  basis (i j) : Mild d (B i j)
  span (i) {x : Hy (V 4)} : OnTube d x →
    Ev (∑ j, w j x * B i j x = ((offset d i x / rad x : ℝ) : ℂ))

/-- Velocity compatible through linear order. -/
def Moving (d : Hy BeamPath) (w : Hy Axis) (c : Hy Speed) :=
  ∀ j, Flat d 2 (adv c (w j))

variable [Early] [Slow] {d : Hy BeamPath} {w : Hy Axis} {B : Hy BasisField} {n : ℕ}
  [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

/-- Factor out one moving coordinate in each term. -/
lemma Compass.factor (a : Compass d w B) {f : Hy (V 4 → E)} (h : Flat d (n + 1) f) :
    ∃ p : Hy (Space → V 4 → E), (∀ j, Flat d n (p j)) ∧
      Flat d (n + 2) (fun y => f y - ∑ j, w j y • p j y) := by
  let g : Hy (Space → V 4 → E) := fun j y => ∑ i, B i j y • D i.succ f y
  have hg (j) : Flat d n (g j) :=
    Flat.sum (p := fun i y => _) h.path fun i =>
      (((a.basis i j).flat h.path).csmul (h.diff i.succ)).down (by omega)
  let k : ℝ := ↑(n + 1)
  let f₀ : Hy (V 4 → E) := fun y => k • f y - ∑ j, w j y • g j y
  have mf : Flat d (n + 1) f₀ :=
    (h.const_smul k).sub (Flat.sum (p := fun j y => _) h.path fun j =>
      ((a.coord j).csmul (hg j)).down (by omega))
  have e (y : Hy (V 4)) (s : OnTube d y) : Ev (f₀ y = euler d (n + 1) f y) := by
    have e : Ev (∀ i, ∑ j, w j y * B i j y = ((offset d i y / rad y : ℝ) : ℂ)) :=
      eventually_all.mpr fun i => a.span i s
    filter_upwards [s.pos, e] with i p e
    dsimp only [f₀, g, euler]
    simp only [Finset.smul_sum, ← mul_smul]
    rw [Finset.sum_comm]
    have tower (c : ℝ) (v : E) : (c : ℂ) • v = c • v := by
      simpa using smul_assoc c (1 : ℂ) v
    simp only [← Finset.sum_smul, e, tower, D, k, ← mul_smul, div_mul_cancel₀ _ p.ne']
  have up : Flat d (n + 2) f₀ := by
    refine ⟨mf.path, mf.mild, fun t => ?_⟩
    filter_upwards [t, h.van t, h.cd t (n + 2), h.path.path_diff,
      h.path.germ (h.ctr t) (P := fun y => f₀ y = euler d (n + 1) f y) e] with i t v c d e
    exact (v.euler_up c (eventually_of_mem (isOpen_Ioo.mem_nhds t) d)).congr e
  refine ⟨fun j y => k⁻¹ • g j y, fun j => (hg j).const_smul _, (up.const_smul k⁻¹).congr
    fun y _ => .of_forall ?_⟩
  intro
  simp only [f₀, smul_sub, inv_smul_smul₀ (show k ≠ 0 by unfold k; positivity),
    Finset.smul_sum, smul_comm k⁻¹ (_ : ℂ)]

variable {c c' : Hy Speed}

lemma Moving.change (a : Moving d w c) (b : Compass d w B)
    (h : ∀ i, Flat d 2 (fun y => c' i y - c i y)) : Moving d w c' := by
  intro j
  have v := Flat.sum (p := fun i y => (c' i y - c i y) • D i (w j) y) (h 0).path
    (fun i => (h i).csmul ((b.coord j).diff i))
  apply (v.add (a j)).congr
  exact fun _ _ => .of_forall (by simp [adv, sub_mul, Finset.sum_sub_distrib])
end

section
variable (c : Speed) (N : Medium) {x : V 4}

lemma evolve_add {u v : CField} (h : DifferentiableAt ℝ u x) (k : DifferentiableAt ℝ v x) :
    evolve c N (fun y => u y + v y) x = evolve c N u x + evolve c N v x := by
  simp only [evolve, adv, D_add h k, smul_add, Finset.sum_add_distrib, mulVec_add]
  exact add_add_add_comm ..

lemma evolve_product {w : V 4 → ℂ} {u : CField}
    (h : DifferentiableAt ℝ w x) (k : DifferentiableAt ℝ u x) :
    evolve c N (fun y => w y • u y) x =
      w x • evolve c N u x + adv c w x • u x := by
  simp only [evolve, adv, D_csmul h k, mulVec_smul, smul_add, Finset.sum_add_distrib,
    Finset.smul_sum, Finset.sum_smul, smul_assoc, smul_comm (w x)]
  rw [add_assoc, add_comm]

lemma evolve_sum {ι : Type} [Fintype ι] {u : ι → CField}
    (h : ∀ i, DifferentiableAt ℝ (u i) x) :
    evolve c N (fun y => ∑ i, u i y) x = ∑ i, evolve c N (u i) x := by
  simp only [evolve, adv, D_sum h, Finset.smul_sum, mulVec_sum, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
end

lemma BeamPath.center_event (d : BeamPath) : d.center (d.x 0) = d.x := by
  simp [BeamPath.center, Flight.pos]

lemma Input.event_tube [Zoom] [Depth] [Early] [Slow] {d : Hy BeamPath}
    (a : Input d) : OnTube d d.x := by
  simpa only [BeamPath.center_event] using a.ctr (ev_and.mp a.event).2

namespace Cruise

variable [Zoom] [Depth] [Early] [Slow] {d : Hy BeamPath} {c : Hy Speed}
  {w : Hy Axis} {B : Hy BasisField} {N : Hy Medium} {f : Hy CField} {n : ℕ}
  (a : Cruise d c N)

include a
lemma start (hf : Mild d f) {v : Hy (Ten ℂ)} (hv : ‖v‖ ≲[subp] 1) :
    ∃ u : Hy CField, Mild d u ∧ Ev (u d.x = v) ∧
      Flat d 1 (fun y => f y - evolve c N u y) := by
  obtain ⟨u, g, i, e⟩ := a.central hf hv
  have h := (hf.flat a.toRails).sub ((a.mild g).flat a.toRails)
  exact ⟨u, g, i, h.mild.level h.path fun q t =>
    (ev_imp.mp (e.all q) t).mono fun v => sub_eq_zero.mpr v.symm⟩

lemma step (b : Compass d w B) (g : Moving d w c) (hf : Flat d n f) :
    ∃ u : Hy CField, Flat d n u ∧ Flat d (n + 1) (fun y => f y - evolve c N u y) := by
  induction n generalizing f with
  | zero =>
    obtain ⟨u, h, _, v⟩ := a.start hf.mild (v := 0) (by simp; ugrow [])
    exact ⟨u, h.flat a.toRails, v⟩
  | succ n ih =>
    obtain ⟨p, hp, v⟩ := b.factor hf
    have solve (j : Space) :
        ∃ u : Hy CField, Flat d (n + 1) u ∧
        Flat d (n + 2) (fun y => w j y • p j y - evolve c N u y) := by
      obtain ⟨u, h, k⟩ := ih (hp j)
      let t := b.coord j
      refine ⟨_, (t.csmul h).down (by omega), ?_⟩
      have r : Flat d (n + 2) _ := (t.csmul k).down (by omega)
      refine (r.sub (((g j).csmul h).down (by omega))).congr fun y s => ?_
      filter_upwards [t.mild.diff s, h.mild.diff s] with i t h
      rw [evolve_product c N t h, smul_sub, sub_sub]
    choose u hu k using solve
    refine ⟨_, Flat.sum (p := fun j => u j) hf.path hu, ?_⟩
    refine (v.add (Flat.sum (p := fun j y => _) hf.path k)).congr fun y s => ?_
    have e : Ev (∀ j, DifferentiableAt ℝ (u j) y) :=
      eventually_all.mpr fun j => (hu j).mild.diff s
    filter_upwards [e] with i e
    rw [evolve_sum c N e, Finset.sum_sub_distrib]
    abel

lemma solve (b : Compass d w B) (g : Moving d w c)
    (hf : Mild d f) {v : Hy (Ten ℂ)} (hv : ‖v‖ ≲[subp] 1) (m : ℕ) :
    ∃ u : Hy CField, Mild d u ∧ Ev (u d.x = v) ∧
      Flat d (m + 1) (fun y => f y - evolve c N u y) := by
  induction m with
  | zero => exact a.start hf hv
  | succ m ih =>
    obtain ⟨u, h, i, s⟩ := ih
    obtain ⟨p, k, l⟩ := a.step b g s
    refine ⟨_, ((h.flat s.path).add (k.mild.flat s.path)).mild, ?_, l.congr fun y t => ?_⟩
    · have z := k.center (ev_and.mp a.event).2
      simp only [BeamPath.center_event] at z
      filter_upwards [z, i] with j z i
      rw [z, i, add_zero]
    · filter_upwards [h.diff t, k.mild.diff t] with j h k
      rw [evolve_add c N h k, sub_sub]

end Cruise

section
variable [Zoom] [Depth] [Early] (d : Hy BeamPath)

lemma plat_mild {ι : Type*} (f : Hy (ι → V 4 → E)) :
    Plateau (fun i : Hy ι => Mild d (f i)) := by
  have h : Plateau (fun i : Hy ι => ∀ y : Hy (V 4),
      Input d → Ev (y ∈ d.tube (width r)) → Grade 1 1 (f i) y) := by
    plateau [plat_grade]
  exact h.congr fun i => ⟨fun h y s => h y s.data s.tube, fun h y a t => h y ⟨a, t⟩⟩

lemma plat_flat {ι : Type*} (f : Hy (ι → V 4 → E)) (n : ℕ) :
    Plateau (fun i : Hy ι => Flat d n (f i)) := by plateau [plat_mild]

variable [Slow] {d} {w : Hy Axis} {B : Hy BasisField} {N : Hy Medium} {c : Hy Speed}

lemma Cruise.solve_all (a : Cruise d c N) (b : Compass d w B) (g : Moving d w c)
    {f : Hy CField} (hf : Mild d f) {v : Hy (Ten ℂ)} (hv : ‖v‖ ≲[subp] 1) :
    ∃ u : Hy CField, Mild d u ∧ Ev (u d.x = v) ∧
      ∀ n, Flat d n (fun y => f y - evolve c N u y) := by
  have p (n : ℕ) : Plateau (fun u : Hy CField => Mild d u ∧ Ev (u d.x = v) ∧
      Flat d n (fun y => f y - evolve c N u y)) := by plateau [plat_mild, plat_flat]
  obtain ⟨u, h⟩ := Plateau.diag p fun n => by
    obtain ⟨u, m, i, j⟩ := a.solve b g hf hv n
    exact ⟨u, fun k le => ⟨m, i, j.down (by omega)⟩⟩
  exact ⟨u, (h 0).1, (h 0).2.1, fun n => (h n).2.2⟩

/-- Scalar transport. -/
lemma Cruise.step_free (a : Cruise d c (fun _ => 0)) (b : Compass d w B) (g : Moving d w c)
    {n} {f : Hy (V 4 → ℂ)} (hf : Flat d n f) :
    ∃ u : Hy (V 4 → ℂ), Flat d n u ∧ Flat d (n + 1) (fun y => f y - adv c u y) := by
  let L : ℂ →L[ℝ] Ten ℂ := .pi fun _ => .id ℝ ℂ
  let P : Ten ℂ →L[ℝ] ℂ := .proj 0
  obtain ⟨v, h, k⟩ := a.step b g (hf.map L)
  refine ⟨_, h.map P, (k.map P).congr fun y s => ?_⟩
  filter_upwards [h.mild.diff s] with i vh
  simp only [evolve, zero_mulVec, add_zero, adv, D_map P vh, map_sub, map_sum]
  rfl
end

/-! ### Eikonal iteration -/

abbrev PhaseField := V 4 → ℂ

open Carrier

def wind (d : BeamPath) (φ : PhaseField) : Speed :=
  fun i x => Carrier.vel (d.g x) (zeta φ x) i

section
variable {x : V 4} {φ u : PhaseField} (d : BeamPath)

lemma eik_add (h : DifferentiableAt ℝ φ x) (k : DifferentiableAt ℝ u x) :
    eik d.g (fun y => φ y + u y) x =
      eik d.g φ x + adv (wind d φ) u x + eik d.g u x := by
  have e : zeta (fun y => φ y + u y) x = zeta φ x + zeta u x := funext fun _ => D_add h k
  change quad (d.g x) (zeta _ x) = _
  rw [e, quad_add, dotProduct_comm]
  rfl

lemma wind_add (h : DifferentiableAt ℝ φ x) (k : DifferentiableAt ℝ u x) (i) :
    wind d (fun y => φ y + u y) i x = wind d φ i x + wind d u i x := by
  have e : zeta (fun y => φ y + u y) x = zeta φ x + zeta u x := funext fun _ => D_add h k
  simp only [wind, Carrier.vel, e, mulVec_add, smul_add, Pi.add_apply]
end

section
variable [Zoom] [Depth] [Early] [Slow] {d : Hy BeamPath} {u φ : Hy PhaseField} {n : ℕ}

lemma Flat.fderiv_flat {f : Hy (V 4 → E)} (h : Flat d (n + 1) f) :
    Flat d n (fderiv ℝ f) := by
  have p (i) : Flat d n (pd i f) :=
    ⟨h.path, fun x s => ((h.mild x s).pd s.one i).mono (by ugrow [s.radius]),
      fun t => h.van_pd t i⟩
  let L := fun i => ContinuousLinearMap.smulRightL ℝ (V 4) E (.proj i)
  refine (sum (p := fun i y => _) h.path fun i => (p i).map (L i)).congr ?_
  exact fun _ _ => .of_forall (ContinuousLinearMap.ext fun v => by
    rw [fderiv_apply_eq_sum_pd, _root_.sum_apply]; rfl)

lemma Flat.raised (h : Flat d (n + 1) u) :
    Flat d n (fun x => cx ((met d.g x)⁻¹) *ᵥ zeta u x) := by
  have v : Flat d n (zeta u) := by
    let L := ContinuousLinearMap.single ℝ (fun _ : Ix => ℂ)
    refine (sum (p := fun i y => _) h.path fun i => (h.diff i).map (L i)).congr ?_
    exact fun _ _ => .of_forall (funext fun j => by simp [L, zeta, Finset.sum_apply, Pi.single_apply])
  have m : Mild d (fun x => cx ((met d.g x)⁻¹)) :=
    fun _ s => (s.data.bg.grade_inv s.one).map cxL
  exact ((m.flat h.path).bilinear mv v).down (Nat.le_add_left n 0)

lemma Flat.wind_flat (h : Flat d (n + 1) u) (i) : Flat d n (wind d u i) :=
  h.raised.map ((2 : ℂ) • ContinuousLinearMap.proj i)

lemma Flat.eik_flat (h : Flat d (n + 1) u) : Flat d (n + n) (eik d.g u) :=
  Flat.sum (p := fun _ _ => _) h.path fun i =>
    (h.diff i).csmul (h.raised.map (show (Ix → ℂ) →L[ℝ] ℂ from .proj i))

omit [Early] [Slow] in
lemma PhaseSpec.mild (h : PhaseSpec d φ) : Mild d φ := fun _ s => h.slow s.tube

private lemma bump_pos (h : PhaseSpec d φ) (hu : Flat d 3 u) {y : Hy (V 4)} (s : OnTube d y) :
    Ev (0 ≤ (φ y + u y).im) ∧
    (dist y (d.center (y 0)) / rad y) ^ 2 ≲[subp] (φ y + u y).im := by
  have v : (u y).im ≲[subp] (dist y (d.center (y 0)) / rad y) ^ 2 *
      (dist y (d.center (y 0)) / rad y) := by
    have e := hu.value s
    have b : Ev (|(u y).im| ≤ ‖u y‖) := .of_forall (Complex.abs_im_le_norm _)
    simp only [pow_succ] at e ⊢
    ugrow [e, b]
  simp only [Complex.add_im]
  ugrow [v, s.close, s.near_rad.2, h.lower s.tube, h.im_pos s]

lemma PhaseSpec.shift (h : PhaseSpec d φ) (hu : Flat d 3 u) :
    PhaseSpec d (fun y => φ y + u y) where
  slow hy := (h.slow hy).add (hu.mild _ ⟨hu.path.toInput, hy⟩)
  ray := by
    refine ev_forall.mpr fun q => ev_imp.mpr fun t => ?_
    let s := hu.ctr t
    filter_upwards [t, h.ray, h.mild.diff s, hu.mild.diff s, hu.center t,
      hu.fderiv_flat.center t] with j t r a b z e
    rw [z, (r q t).1, add_zero]
    refine ⟨rfl, fun i => ?_⟩
    rw [pd_fun_add a b, (r q t).2, pd, e]; simp
  pos := ev_forall.mpr fun _ => ev_imp.mpr fun t => (bump_pos h hu ⟨hu.path.toInput, t⟩).1
  lower t := (bump_pos h hu ⟨hu.path.toInput, t⟩).2
  hess := by
    let t := (ev_and.mp hu.path.event).2
    let s := hu.path.toInput.event_tube
    have z := hu.fderiv_flat.fderiv_flat.center t
    simp only [BeamPath.center_event] at z
    filter_upwards [h.hess, z, (h.mild _ s).cd s.one 2, (hu.mild _ s).cd s.one 2] with j h z a b
    have e : fderiv ℝ (fun y => φ y + u y) =ᶠ[𝓝 d.x]
        fun y => fderiv ℝ φ y + fderiv ℝ u y := by
      filter_upwards [nearby a, nearby b] with y a b using fderiv_fun_add (cd_diff a) (cd_diff b)
    intro v w
    rw [e.fderiv_eq, fderiv_fun_add
      (cd_diff (n := 0) (a.fderiv_right (by decide)))
      (cd_diff (n := 0) (b.fderiv_right (by decide))), z, add_zero]
    exact h v w
end

section
variable [Zoom] [Depth]

structure Bearing (d : Hy BeamPath) (c : Hy Speed) (σ : Hy (ℝ → ℝ)) (q : Hy ℝ) : Prop
    extends Clock d c q where
  pos : Ev (0 < σ q)
  bound : σ q ≐[subp] 1
  rate : Ev (density d c σ q)

/-- Jacobi data for promoting an approximate phase and solving transport.
This condition does not notice a third-order flat correction. -/
structure Lens (d : Hy BeamPath) (φ : Hy PhaseField) (w : Hy Axis)
    (B : Hy BasisField) (σ : Hy (ℝ → ℝ)) : Prop where
  phase : PhaseSpec d φ
  compass : Compass d w B
  moving : Moving d w (wind d φ)
  bearing {q : Hy ℝ} : Ev (q ∈ d.interval) → Bearing d (wind d φ) σ q

variable {d : Hy BeamPath} {φ : Hy PhaseField} {w : Hy Axis}
  {B : Hy BasisField} {σ : Hy (ℝ → ℝ)}

namespace Lens

variable (a : Lens d φ w B σ)
include a

lemma path : Rails d := (a.compass.coord 0).path

variable [Early] [Slow]

lemma speed (i) : Mild d (wind d φ i) := fun _ s =>
  (grade_vel (grade_zeta s.one (a.phase.slow s.tube)) s.one s.data.bg).apply i

lemma free : Cruise d (wind d φ) (fun _ => 0) :=
  ⟨a.path, a.speed, fun _ _ => .zero, _, fun _ t => (a.bearing t).toClock.free⟩

omit a in
lemma bearing_change {c c' : Hy Speed} {q : Hy ℝ} (t : Ev (q ∈ d.interval))
    (bc : Bearing d c σ q) (h : ∀ i, Mild d (c i))
    (hd : ∀ i, Flat d 2 (fun y => c' i y - c i y)) :
    Bearing d c' σ q := by
  let s := (hd 0).ctr t
  have e : Ev (∀ i, c' i (d.center q) = c i (d.center q)) :=
    eventually_all.mpr fun i => ((hd i).center t).mono fun h => sub_eq_zero.mp h
  have f : Ev (∀ i, D i (c' i) (d.center q) = D i (c i) (d.center q)) := by
    refine eventually_all.mpr fun i => ?_
    filter_upwards [((hd i).diff i).center t, (h i).diff s, (hd i).mild.diff s] with j z h g
    have k := D_add (i := i) g h
    rw [z] at k
    simpa only [sub_add_cancel, zero_add] using k
  have u : Ev (tick d c' q = tick d c q) := e.mono fun h => by simp only [tick, h]
  refine ⟨⟨?_, by ugrow [u, bc.tick_size]⟩, bc.pos, bc.bound, ?_⟩
  · filter_upwards [e, u, bc.tangent] with j e u k
    constructor <;> simp only [e, u]
    exact k.ne
    exact k.real
    exact k.path
  · filter_upwards [e, f, u, bc.rate] with j e f u r
    simp only [density, u, expandRate, e, f]
    exact r

lemma shift {u : Hy PhaseField} (h : Flat d 3 u) : Lens d (φ + u) w B σ := by
  have k (i) : Flat d 2 (fun y => wind d (φ + u) i y - wind d φ i y) := by
    refine (h.wind_flat i).congr fun y s => ?_
    filter_upwards [a.phase.mild.diff s, h.mild.diff s] with j h g
    change wind d (fun y => φ y + u y) i y - _ = _
    rw [wind_add d h g, add_sub_cancel_left]
  exact ⟨a.phase.shift h, a.compass, a.moving.change a.compass k,
    fun t => bearing_change t (a.bearing t) a.speed k⟩

lemma step (n : ℕ) (h : Flat d (n + 3) (eik d.g φ)) :
    ∃ u : Hy PhaseField, Flat d 3 u ∧ Flat d (n + 4) (eik d.g (φ + u)) := by
  obtain ⟨u, p, k⟩ := a.free.step_free a.compass a.moving h.neg
  refine ⟨u, p.down (by omega), (k.neg.add (p.eik_flat.down (by omega))).congr fun y s => ?_⟩
  filter_upwards [a.phase.mild.diff s, p.mild.diff s] with j h g
  change eik _ (fun y => φ y + u y) _ = _
  rw [eik_add d h g]
  abel

lemma finite (h : Flat d 3 (eik d.g φ)) (n : ℕ) :
    ∃ u : Hy PhaseField, Flat d 3 u ∧ Flat d (n + 3) (eik d.g (φ + u)) := by
  induction n with
  | zero => exact ⟨0, .zero a.path, by simpa⟩
  | succ n ih =>
    obtain ⟨u, p, k⟩ := ih
    obtain ⟨v, j, g⟩ := (a.shift p).step n k
    simp only [add_assoc] at g
    exact ⟨u + v, p.add j, g⟩

/-- Make the eikonal error flat through every standard order. -/
lemma improve (h : Flat d 3 (eik d.g φ)) :
    ∃ ψ : Hy PhaseField, Lens d ψ w B σ ∧ ∀ n, Flat d n (eik d.g ψ) := by
  have p (n : ℕ) : Plateau (fun u : Hy PhaseField =>
      Flat d 3 u ∧ Flat d n (eik d.g (φ + u))) := by plateau [plat_flat]
  obtain ⟨u, k⟩ := Plateau.diag p fun n => by
    obtain ⟨u, p, g⟩ := a.finite h n
    exact ⟨u, fun _ le => ⟨p, g.down (by omega)⟩⟩
  exact ⟨_, a.shift (k 0).1, fun n => (k n).2⟩

end Lens
end

/-! ### Amplitude transport -/

open scoped ComplexOrder

lemma Profile.Core.psd {m : Profile} {x} (a : m.Core x) (hg : Lorentz (mat (m.g x))) :
    (m.v x).PosSemidef := by
  obtain ⟨z, e⟩ := a.real
  have h := a.atx.trans e
  rw [v, e, residue_cv _ h]
  have p := a.characteristic
  rw [Profile.p, e, quad_cv, Complex.ofReal_eq_zero] at p
  apply cx_pos
  rw [posSemidef_iff_dotProduct_mulVec, isHermitian_iff_isSymm]
  exact ⟨TT.residue_sym hg.det_ne p _ _, fun x => by
    simpa using TT.residue_nonneg (b := 1) hg (axial_coupling_det h) (by simp) p x⟩

namespace Profile

variable (m : Profile) (r : ℝ)

/-- Scaled carrier operator. -/
def defect (a : CField) : CField :=
  fun x => r⁻¹ • (m.L x *ᵥ a x) - Complex.I • transport m.g m.φ a x + r • tail m.g a x

variable {a b : CField} {x : V 4}

lemma defect_eq [Gravity.API] (hr : r ≠ 0) (hx : x ∈ X) (hd : (mat (m.g x)).det ≠ 0)
    (hp : ContDiffAt ℝ 2 m.φ x) (ha : ContDiffAt ℝ 2 a x) :
    wave r (-m.φ) (aug r m.g m.l (wave r m.φ (unscale a))) x =
      (rad x)⁻¹ • r⁻¹ • m.defect r a x := by
  apply (eq_inv_smul_iff₀ (rad_pos_iff.mpr hx).ne').mpr
  rw [aug_wave _ hx hd hp ha, defect, smul_add, smul_sub,
    inv_smul_smul₀ hr, ← mul_smul, sq, mul_inv, ← smul_assoc, slope]
  simp only [Complex.real_smul, Complex.ofReal_inv, mul_comm, div_eq_mul_inv, L, z]

lemma defect_add (hx : x ∈ X) (ha : ContDiffAt ℝ 2 a x) (hb : ContDiffAt ℝ 2 b x) :
    m.defect r (a + b) x = m.defect r a x + m.defect r b x := by
  simp only [defect, transport_add _ _ (ha.differentiableAt (by decide))
    (hb.differentiableAt (by decide)), Carrier.tail_add _ hx ha hb, Pi.add_apply,
    mulVec_add, smul_add]
  rw [add_sub_add_comm, add_add_add_comm]

lemma defect_smul (a : CField) (c : ℝ) :
    m.defect r (c • a) x = c • m.defect r a x := by
  rw [defect, defect, transport_smul, tail_smul, smul_add, smul_sub]
  simp only [Pi.smul_apply, mulVec_smul, smul_comm c]

def sideband (b : CField) : CField := fun y => (-Complex.I) • m.adjust b y

def correction (b : CField) := m.project b + r • m.sideband b

lemma correction_defect (h : m.OK x) (hr : r ≠ 0)
    (dv : DifferentiableAt ℝ m.v x) (db : DifferentiableAt ℝ b x)
    (dp : DifferentiableAt ℝ (m.project b) x) (ds : DifferentiableAt ℝ (m.sideband b) x) :
    m.defect r (m.correction r b) x + Complex.I • m.evolve b x =
    r⁻¹ • (m.p x • b x) - r • Complex.I • transport m.g m.φ (m.sideband b) x +
      r • tail m.g (m.correction r b) x := by
  rw [defect, correction, transport_add _ _ dp (ds.const_smul r), h.transport dv db,
    transport_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, mulVec_add,
    h.prime, mulVec_smul, smul_add, inv_smul_smul₀ hr, smul_add, smul_sub, smul_comm Complex.I r]
  rw [sideband, mulVec_smul, neg_smul]
  abel

lemma defect_step (h : m.OK x) (hx : x ∈ X) (hr : r ≠ 0)
    (dv : DifferentiableAt ℝ m.v x) (db : DifferentiableAt ℝ b x)
    (dp : DifferentiableAt ℝ (m.project b) x) (ds : DifferentiableAt ℝ (m.sideband b) x)
    (ha : ContDiffAt ℝ 2 a x) (hc : ContDiffAt ℝ 2 (m.correction r b) x)
    (c : ℝ) (cn : c ≠ 0) :
    m.defect r (a + c • m.correction r b) x =
    c • (Complex.I • ((-Complex.I) • c⁻¹ • m.defect r a x - m.evolve b x) +
      (r⁻¹ • (m.p x • b x) - r • Complex.I • transport m.g m.φ (m.sideband b) x +
        r • tail m.g (m.correction r b) x)) := by
  rw [defect_add _ _ hx ha (b := c • m.correction r b) (hc.const_smul c), defect_smul,
    ← correction_defect _ _ h hr dv db dp ds,
    smul_sub, ← mul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  rw [smul_add, smul_sub, smul_inv_smul₀ cn, smul_add]
  abel
end Profile

abbrev scopeProfile (d : BeamPath) (φ : PhaseField) : Profile := ⟨d.g, d.L, φ⟩

section
variable [Zoom] [Depth]

/-- Phase and feedback in place. -/
structure FocusedBeam (d : Hy BeamPath) (φ : Hy PhaseField) (w : Hy Axis) (B : Hy BasisField)
    (σ : Hy (ℝ → ℝ)) : Prop extends Lens d φ w B σ where
  flat (n : ℕ) : Flat d n (eik d.g φ)

variable [Early] [Slow] {d : Hy BeamPath} {φ : Hy PhaseField} {w : Hy Axis}
  {B : Hy BasisField} {σ : Hy (ℝ → ℝ)} {x : Hy (V 4)}

namespace FocusedBeam

variable (a : FocusedBeam d φ w B σ)
include a

lemma event : OnTube d d.x := a.toLens.path.toInput.event_tube

lemma regular (s : OnTube d x) : Profile.Regular (scopeProfile d φ) x := by
  refine ⟨s.one, s.data.bg, s.data.axis s.tube, a.phase.slow s.tube, (a.phase.paired s).2, ?_⟩
  let c : Hy (V 4 → ℂ) := wind d φ 0
  let q : Hy ℝ := x 0
  have h : rad (d.center q) * (c (d.center q)).re ≐[subp] 1 + |q| :=
    (a.bearing s.time).tick_size
  have e : 1 ≲[subp] ‖c (d.center (x 0))‖ := by
    dsimp only [q] at h
    ugrow [h, s.data.radius s.time, show Ev (|(c (d.center (x 0))).re| ≤ _) from
      .of_forall (Complex.abs_re_le_norm _)]
  change 1 ≲[subp] ‖c x‖
  have k := s.compare (f := c) (a.toLens.speed 0)
  have v : Ev (‖c (d.center (x 0))‖ ≤ ‖c x‖ + ‖c x - c (d.center (x 0))‖) :=
    .of_forall (by intro; rw [norm_sub_rev]; rw [add_comm]; exact norm_le_norm_sub_add ..)
  ugrow [e, k, s.close, s.near_rad.2, v]

lemma kernel : Ev ((scopeProfile d φ).L d.x *ᵥ d.H = 0) := by
  have z := a.phase.zeta_center (ev_and.mp a.event.data.event).2
  simp only [BeamPath.center_event] at z
  filter_upwards [z, a.event.data.pol] with i z p
  change symb _ _ (zeta φ d.x) *ᵥ _ = _
  rw [z]
  exact symb_pol _ _ _ _ p.1 p.2 _

lemma cruise [Gravity.API] : Cruise d (scopeProfile d φ).c (scopeProfile d φ).F := by
  refine ⟨a.toLens.path, a.toLens.speed, fun _ s => (a.regular s).gF, (scopeProfile d φ).weight d σ, ?_⟩
  intro q t
  let b := a.bearing t
  let s := (a.flat 1).ctr t
  let u := a.regular s
  have k := u.core ((a.phase.zeta_center t).mono fun e => ⟨_, e⟩) ((a.flat 1).center t)
    (eventually_all.mpr fun i => ((a.flat 2).diff i).center t)
  refine u.stable b.toClock k ?_ b.rate (b.pos.mono le_of_lt) b.bound
  filter_upwards [k, (s.data.bg.kept s.mem).mem] with _ k g using k.psd g.toLorentz

end FocusedBeam

structure Draft (d : Hy BeamPath) (φ : Hy PhaseField) (n : ℕ) (a : Hy CField) : Prop where
  mild : Mild d a
  defect {x : Hy (V 4)} : Ev (x ∈ d.tube (width r)) →
    Grade 1 (r ^ n) ((scopeProfile d φ).defect r a) x

def fixSource (d : BeamPath) (φ : PhaseField) (r : ℝ) (n : ℕ) (a : CField) : CField :=
  fun x => (-Complex.I) • (r ^ n)⁻¹ • (scopeProfile d φ).defect r a x

namespace FocusedBeam

variable {n : ℕ} {a b : Hy CField} (h : FocusedBeam d φ w B σ)
include h

omit h [Early] [Slow] in
lemma zero_draft : Draft d φ 0 0 := by
  refine ⟨fun _ _ => .zero, fun _ => Grade.of_zero ?_⟩
  exact .of_forall (.of_forall (by simp [Profile.defect]))

lemma side (hb : Mild d b) : Mild d ((scopeProfile d φ).sideband b) := by
  intro x s
  unfold Profile.sideband
  bjet [(h.regular s).gadjust (hb x s)]

lemma adjust (hb : Mild d b) : Mild d ((scopeProfile d φ).correction r b) := by
  intro x s
  change Grade 1 1 (fun y => _ + r • (scopeProfile d φ).sideband b y) x
  exact ((h.regular s).gproject (hb x s)).add (by bjet [h.side hb x s, pitch])

variable [Gravity.API]

lemma drafted (ha : Draft d φ n a) (hb : Mild d b)
    (hf : ∀ k, Flat d k (fun y => fixSource d φ r n a y - (scopeProfile d φ).evolve b y)) :
    Draft d φ (n + 1) (a + (r ^ n) • (scopeProfile d φ).correction r b) := by
  let m : Hy Profile := scopeProfile d φ
  let u : Hy CField := m.correction r b
  have pow : r ^ n ≲[subp] 1 := by simpa using (show r ≲[subp] 1 by ugrow [pitch]).pow n
  constructor
  · intro x s
    change Grade 1 1 (fun y => a y + r ^ n • (scopeProfile d φ).correction r b y) x
    bjet [ha.mild x s, h.adjust hb x s, pow]
  intro x sx
  let s : OnTube d x := ⟨h.event.data, sx⟩
  have ge : Grade 1 r (fun y => fixSource d φ r n a y - m.evolve b y) x :=
    (flat_tiny hf s 1).mono (by simp; ugrow [])
  have p : Grade 1 (r ^ 2) m.p x := flat_tiny h.flat s 2
  have tail_g : Grade 1 1 (tail m.g u) x :=
    (grade_tail s.one (h.regular s).bg (h.adjust hb x s)).mono (by ugrow [])
  have tr_g : Grade 1 1 (transport m.g m.φ (m.sideband b)) x :=
    (grade_transport s.one (h.regular s).bg (h.regular s).phase (h.side hb x s)).mono (by ugrow [])
  have v : Grade 1 (r ^ (n + 1)) (fun y => r ^ n •
      (Complex.I • (fixSource d φ r n a y - m.evolve b y) +
      (r⁻¹ • (m.p y • b y) - r • Complex.I • transport m.g m.φ (m.sideband b) y +
        r • tail m.g u y))) x := by
    simp only [pow_succ]
    bjet [ge, p, hb x s, tail_g, tr_g, pitch]
  apply v.congr
  refine h.toLens.path.germ s fun y t => ?_
  let reg := h.regular t
  filter_upwards [reg.ok, t.mem, pitch.1, reg.gv.diff t.one, hb.diff t,
    (reg.gproject (hb y t)).diff t.one, (h.side hb).diff t,
    (ha.mild y t).cd t.one 2, (h.adjust hb y t).cd t.one 2]
    with i ok x r v b p sb a c
  exact m.defect_step _ ok.self_of_nhds x r.ne' v b p sb a c _ (pow_ne_zero _ r.ne')

lemma draw (ha : Draft d φ n a) {z : Hy (Ten ℂ)}
    (ker : Ev ((scopeProfile d φ).L d.x *ᵥ z = 0)) (bound : ‖z‖ ≲[subp] 1) :
    ∃ a' : Hy CField, Draft d φ (n + 1) a' ∧
      ‖a' d.x - (a d.x + r ^ n • z)‖ ≲[subp] r := by
  let e := h.regular h.event
  have force : Mild d (fixSource d φ r n a) := by
    intro x s
    unfold fixSource
    have rn : Ev (0 < r ^ n) := pitch.1.mono fun h => pow_pos h _
    bjet [ha.defect s.tube, rn]
  obtain ⟨b, hb, i, v⟩ := h.cruise.solve_all h.compass h.moving force (e.load_bound bound)
  refine ⟨_, h.drafted ha hb v, ?_⟩
  have ez : Ev ((scopeProfile d φ).project b d.x = z) := by
    filter_upwards [ker, i, e.ok, e.time_ne] with j k i o t
    rw [Profile.project, i, o.self_of_nhds.v_load t k]
  have p : r ^ n ≲[subp] 1 := by simpa using (show r ≲[subp] 1 by ugrow [pitch]).pow n
  simp only [Pi.add_apply, Pi.smul_apply, Profile.correction, add_sub_add_left_eq_sub]
  have eq : Ev (r ^ n • ((scopeProfile d φ).project b d.x + r • (scopeProfile d φ).sideband b d.x) - r ^ n • z =
      r ^ n • r • (scopeProfile d φ).sideband b d.x) :=
    ez.mono fun h => by rw [h, smul_add, add_sub_cancel_left]
  vgrow [eq, p, (h.side hb _ h.event).val]

lemma stages (j : ℕ) :
    ∃ a : Hy CField, Draft d φ (j + 1) a ∧ ‖a d.x - rad d.x • d.H‖ ≲[subp] r := by
  induction j with
  | zero =>
    simpa using h.draw zero_draft (z := rad d.x • d.H)
      (h.kernel.mono fun k => by rw [mulVec_smul, k, smul_zero])
      (by vgrow [h.event.data.size, h.event.data.pol_size])
  | succ j ih =>
    obtain ⟨a, p, e⟩ := ih
    obtain ⟨b, w, k⟩ := h.draw p (z := 0) (.of_forall (mulVec_zero _)) (by simp; ugrow [])
    refine ⟨b, w, ?_⟩
    simp only [smul_zero, add_zero] at k
    have v : ‖(b d.x - a d.x) + (a d.x - rad d.x • d.H)‖ ≲[subp] r := by vgrow [k, e]
    simpa using v

lemma finish :
    ∃ a : Hy CField, ‖a d.x - rad d.x • d.H‖ ≲[subp] r ∧ ∀ j, Draft d φ j a := by
  have p (j : ℕ) : Plateau (fun a : Hy CField =>
      ‖a d.x - rad d.x • d.H‖ ≲[subp] r ∧ Draft d φ j a) := by
    plateau [plat_mild, plat_grade, plat_subp]
  obtain ⟨a, k⟩ := Plateau.diag p fun n => by
    obtain ⟨a, dft, v⟩ := h.stages n
    refine ⟨a, fun j le => ⟨v, dft.mild, fun t => (dft.defect t).mono ?_⟩⟩
    have g : Ev (0 ≤ r ^ (n + 1) ∧ r ^ (n + 1) ≤ r ^ j) := by
      filter_upwards [pitch.1, show Ev (r < 1) by ugrow [pitch]] with _ p l
      exact ⟨pow_nonneg p.le _, pow_le_pow_of_le_one p.le l.le (by omega)⟩
    ugrow [g]
  exact ⟨a, (k 0).1, fun j => (k j).2⟩

lemma beam : ∃ A : Hy CField, BeamSpec d φ A := by
  obtain ⟨a, e, k⟩ := h.finish
  refine ⟨unscale a, h.phase, ⟨?_, ?_⟩, fun t => flat_tiny h.flat ⟨h.event.data, t⟩, ?_⟩
  · intro y t
    let s : OnTube d y := ⟨h.event.data, t⟩
    exact (grade_unscale s.one ((k 0).mild y s)).mono (by ugrow [])
  · have eq : Ev (unscale a d.x - d.H =
        (rad d.x)⁻¹ • (a d.x - rad d.x • d.H)) :=
      h.event.pos.mono fun p => by rw [smul_sub, inv_smul_smul₀ p.ne']; rfl
    vgrow [eq, e, h.event.data.size]
  intro x t j
  let s : OnTube d x := ⟨h.event.data, t⟩
  have g : Grade 1 (r ^ j) (fun y => (rad y)⁻¹ • r⁻¹ • (scopeProfile d φ).defect r a y) x := by
    have v := (k (j + 1)).defect t
    simp only [pow_succ] at v
    bjet [s.one.rad_inv, s.radius, v]
  apply g.congr
  refine h.toLens.path.germ s fun y u => ?_
  filter_upwards [pitch.1, u.mem, (h.regular u).ok, (h.phase.slow u.tube).cd u.one 2,
    ((k 0).mild y u).cd u.one 2] with _ r m ok f a
  exact (scopeProfile d φ).defect_eq _ r.ne' m ok.self_of_nhds.det f a

end FocusedBeam

lemma Lens.beam [Gravity.API] (a : Lens d φ w B σ) (f : Flat d 3 (eik d.g φ)) :
    ∃ (ψ : Hy PhaseField) (A : Hy CField), BeamSpec d ψ A := by
  obtain ⟨ψ, b, k⟩ := a.improve f
  exact ⟨ψ, (show FocusedBeam d ψ w B σ from ⟨b, k⟩).beam⟩
end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Probe.Gaussian
