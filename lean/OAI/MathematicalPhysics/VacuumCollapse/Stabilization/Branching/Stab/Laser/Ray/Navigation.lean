module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Ray.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Contact
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Lens
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TacticTangent
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Beams
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalTemporal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Ray.Fleet.Ops
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Ray

open scoped Names

open_stabilization_methods

/-!
# Navigation

## Local ray coordinates

Part of the proof of the ray setup for laser packets (cf. V.K1).
For the coordinate calculation we only need:

1. normalized contact and angular rank at launch;
2. nonconjugacy at a particular (nonvertex) endpoint.

We get local ray coordinates and the phase gradient. The separate task
of narrowing for global injectivity and clearance uses the actual station.
Here we handle the local aspects, including reading a fleet given
such non-interference, and the resolution of possible same-nozzle
collisions near a vertex.

* `Nozzle`: normalized launch; `Nozzle.switch` gives coordinates.
* `nozzle_spot`: node launch; `Nozzle.dilate`: change of chart.
* `vertex_meet`: no collisions near launch, except vertex degeneracy.
* `Fleet.Wide.geometry`, `Fleet.Wide.smooth`: reading a fleet.

## Stage geometry

Navigation lemmas for laser packets and probes, in the `Header` geometry.
Cf. V.K1.3, Hk5 and Xn2 (through E as well, on both branches).

* `Atlas` (from a header), `Nav` (add a beam), `Spray` (labelled launch).
* `Trace s z x`: spacetime incidence (in chamber coordinates) through either
  chamber; actually use the Cartesian ray. Thus a *single* notion for
  discussing meetings, and we can work even with endpoint slightly
  beyond the cap. Within the cap get exactly `ReachX`. Within I this
  also agrees with `ReachI`, and on a slightly smaller open chamber
  we can use the restriction to rays through that chamber.
* Closure dichotomy: endpoints as the beam varies slightly, through
  cap (even allowing vanishing enlargement), either limit on the
  through-ray or go to the remote past in I.
* Keep track of Cartesian phase and impact coordinates via the dilated
  launch. Thus even near cap exit we have local coverage.
-/

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser SmoothBranching.Stab.Laser.Ray

open Set Filter SmoothBranching.Bichar SmoothBranching.Stab.Port
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

section

variable {k : ℕ∞ω}

/-! ## Diffeomorphism germs -/

section IFT

variable {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
  [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
  {f : E → F} {x : E}

structure Switch (k : ℕ∞ω) (f : E → F) (x : E) : Prop where
  order : k ≠ 0
  cd : ContDiffAt ℝ k f x
  full : Function.Bijective (fderiv ℝ f x)

namespace Switch

lemma diff (h : Switch k f x) : DifferentiableAt ℝ f x :=
  h.cd.differentiableAt h.order

lemma comp {g : F → G} (hg : Switch k g (f x)) (hf : Switch k f x) :
    Switch k (g ∘ f) x :=
  ⟨hg.order, hg.cd.comp x hf.cd, by
    rw [fderiv_comp _ hg.diff hf.diff]
    exact hg.full.comp hf.full⟩

variable [FiniteDimensional ℝ E]

lemma make [FiniteDimensional ℝ F] (rank : Module.finrank ℝ E = Module.finrank ℝ F)
    (hk : k ≠ 0) (cd : ContDiffAt ℝ k f x)
    (h : ∀ v, fderiv ℝ f x v = 0 → v = 0) : Switch k f x := by
  have hi : Function.Injective (fderiv ℝ f x).toLinearMap :=
    (injective_iff_map_eq_zero (fderiv ℝ f x)).mpr h
  exact ⟨hk, cd, hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rank).mp hi⟩

variable (h : Switch k f x)
include h

lemma chart :
    ∃ e : OpenPartialHomeomorph E F,
      f = e ∧ x ∈ e.source ∧ ContDiffAt ℝ k e.symm (f x) := by
  let := FiniteDimensional.complete ℝ E
  let D := (LinearEquiv.ofBijective (fderiv ℝ f x).toLinearMap h.full).toContinuousLinearEquiv
  have hd : HasFDerivAt f (D : E →L[ℝ] F) x := h.diff.hasFDerivAt
  exact ⟨h.cd.toOpenPartialHomeomorph f hd h.order, rfl,
    h.cd.mem_toOpenPartialHomeomorph_source hd h.order, h.cd.to_localInverse hd h.order⟩

lemma map_nhds : map f (𝓝 x) = 𝓝 (f x) := by
  obtain ⟨e, rfl, he, -⟩ := h.chart
  exact e.map_nhds_eq he

lemma near {P : F → Prop} (hp : ∀ᶠ z in 𝓝 x, P (f z)) : ∀ᶠ y in 𝓝 (f x), P y :=
  h.map_nhds ▸ eventually_map.mpr hp

lemma descend {g : F → G} (c : ContDiffAt ℝ k (g ∘ f) x) : ContDiffAt ℝ k g (f x) := by
  obtain ⟨e, rfl, he, ce⟩ := h.chart
  rw [← e.left_inv he] at c
  exact (c.comp _ ce).congr_of_eventuallyEq
    ((e.eventually_right_inverse (e.map_source he)).mono fun y hy => congrArg g hy.symm)

lemma eq_of_meet {α : Type*} {L : Filter α} {p q : α → E}
    (hp : Tendsto p L (𝓝 x)) (hq : Tendsto q L (𝓝 x)) :
    ∀ᶠ i in L, f (p i) = f (q i) → p i = q i := by
  obtain ⟨e, rfl, he, -⟩ := h.chart
  have hx := e.open_source.mem_nhds he
  filter_upwards [hp hx, hq hx] with i h₁ h₂
  exact e.injOn h₁ h₂

end Switch

end IFT

lemma Switch.gradient {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} {f : E → V n} {x : E}
    {φ : V n → ℝ} {p : E → ℝ} {u : V n}
    (h : Switch k f x) (he : φ ∘ f =ᶠ[𝓝 x] p) (cp : ContDiffAt ℝ k p x)
    (hp : ∀ v, fderiv ℝ p x v = u ⬝ᵥ fderiv ℝ f x v) : grad φ (f x) = u := by
  have d := (h.descend (cp.congr_of_eventuallyEq he)).differentiableAt h.order
  have eq (y) : fderiv ℝ φ (f x) y = u ⬝ᵥ y := by
    obtain ⟨v, rfl⟩ := h.full.surjective y
    rw [← ContinuousLinearMap.comp_apply, ← fderiv_comp _ d h.diff, he.fderiv_eq, hp]
  funext i
  simpa only [grad, pd, dotProduct_single, mul_one] using eq (Pi.single i 1)

/-! ## Abstract normalized launch -/

variable {g : Met} {A : Label → Sky} {l : Label} {t : ℝ}

/-- Launch sky map germ in a chart, normalized so that phase `l.1`
will have differential precisely the wav. -/
structure Nozzle (g : Met) (A : Label → Sky) (l : Label) : Prop where
  cd : ContDiffAt ℝ ∞ A l
  taut (v : Label) : (A l).cov g ⬝ᵥ (fderiv ℝ A l v).1 = v.1
  vert (v : Label) : v.1 = 0 → (fderiv ℝ A l v).1 = 0
  rank (v : Label) (r : ℝ) : v.1 = 0 → (fderiv ℝ A l v).2 = r • (A l).2 → v = 0

def shoot (g : Met) (A : Label → Sky) (y : Label × ℝ) : Sky :=
  (A y.1).atTime g y.2

def impact (g : Met) (A : Label → Sky) (y : Label × ℝ) : V 4 :=
  (shoot g A y).1

lemma impact_t (g : Met) (A : Label → Sky) (y : Label × ℝ) :
    impact g A y 0 = y.2 := rfl

lemma cd_z : ContDiff ℝ ∞ (fun z : Sky => (z.t, z.phase)) :=
  ((contDiff_apply ℝ ℝ 0).comp contDiff_fst).prodMk
    ((contDiff_sp.comp contDiff_fst).prodMk contDiff_snd)

lemma cd_inputs : ContDiff ℝ ∞ (fun p : Sky × ℝ => (p.1.t, p.1.phase, p.2)) :=
  let c := cd_z.comp (contDiff_fst (F := ℝ))
  c.fst.prodMk (c.snd.prodMk contDiff_snd)

namespace Nozzle
open SmoothBranching.Extensions

variable (h : Nozzle g A l)
include h

lemma diff : DifferentiableAt ℝ A l := h.cd.differentiableAt (by simp)

lemma ne : (A l).2 ≠ 0 := by
  intro hz
  have : (0 : ℝ) = 1 := by simpa [Sky.cov, hz] using h.taut (1, 0)
  exact zero_ne_one this

def initial (A : Label → Sky) (y : Label × ℝ) : ℝ × Phase × ℝ :=
  ((A y.1).t, (A y.1).phase, y.2)

lemma cd_initial (t) : ContDiffAt ℝ ∞ (initial A) (l, t) :=
  cd_inputs.contDiffAt.comp _ ((h.cd.comp (l, t) contDiffAt_fst).prodMk contDiffAt_snd)

lemma tan_initial (t) (v : Label × ℝ) :
    HasTan (l, t) v (initial A)
      ((fderiv ℝ A l v.1).t, (fderiv ℝ A l v.1).phase, v.2) := by
  have hi := HasTan.id (l, t) v
  have ha := hi.fst.comp (HasTan.of_diff h.diff)
  exact (ha.fst.eval 0).prod ((ha.fst.sp.prod ha.snd).prod hi.snd)

variable (hr : Lives g (A l).t (A l).phase t)
include hr

lemma lives_near :
    ∀ᶠ y in 𝓝 (l, t), Lives g (A y.1).t (A y.1).phase y.2 :=
  (h.cd_initial t).continuousAt.eventually hr.eventually

omit hr in
lemma through_near {U} (hU : IsOpen U) (hr : Through g U (A l).t (A l).phase t) :
    ∀ᶠ y in 𝓝 (l, t), Through g U (A y.1).t (A y.1).phase y.2 :=
  (h.cd_initial t).continuousAt.eventually (hr.eventually hU)

lemma shoot_cd (hk : 1 ≤ k) (hk' : k ≤ ∞)
    (cg : ∀ t' ∈ uIcc (A l).t t, ContDiffAt ℝ (k + 1) g (impact g A (l, t'))) :
    ContDiffAt ℝ k (shoot g A) (l, t) := by
  have c := (hr.cd hk (hk'.trans_lt (by decide)).ne cg).comp (l, t)
    ((h.cd_initial t).of_le hk')
  exact (contDiffAt_snd.tx c.fst).prodMk c.snd

lemma impact_cd (hk : 1 ≤ k) (hk' : k ≤ ∞)
    (cg : ∀ t' ∈ uIcc (A l).t t, ContDiffAt ℝ (k + 1) g (impact g A (l, t'))) :
    ContDiffAt ℝ k (impact g A) (l, t) :=
  (h.shoot_cd hr hk hk' cg).fst

lemma shoot_one : ContDiffAt ℝ 1 (shoot g A) (l, t) :=
  h.shoot_cd hr le_rfl (by decide) fun _ hu => (hr.sub hu).finish.1.cd

lemma impact_one : ContDiffAt ℝ 1 (impact g A) (l, t) :=
  (h.shoot_one hr).fst

lemma contact (v : Label × ℝ) :
    (shoot g A (l, t)).cov g ⬝ᵥ fderiv ℝ (impact g A) (l, t) v = v.1.1 := by
  have d := (h.tan_initial t v).comp
    (HasTan.of_diff (hr.cd1_event.differentiableAt one_ne_zero))
  rw [show impact g A = (fun y => inputs (event g) (initial A y)) from rfl, d.eq]
  change cov g _ _ ⬝ᵥ _ = _
  rw [initial, hr.contact]
  simp only [cov, Sky.t, Sky.phase, tx_sp]
  exact h.taut _

lemma time (v : Label × ℝ) : fderiv ℝ (impact g A) (l, t) v 0 = v.2 := by
  have da := (HasTan.of_diff (v := v) ((h.impact_one hr).differentiableAt one_ne_zero)).eval 0
  exact da.eq.symm.trans (HasTan.id (l, t) v).snd.eq

lemma vert_impact (v : Label) (hv : v.1 = 0) :
    fderiv ℝ (impact g A) (l, t) (v, 0) = tx 0
      (phaseD (ray g) (A l).t (A l).phase t (0, (fderiv ℝ A l v).2)).1 := by
  rw [phaseD_eq hr.cd1]
  have d : HasTan (l, t) (v, 0) (initial A) (0, (0, (fderiv ℝ A l v).2), 0) := by
    simpa [Sky.t, Sky.phase, h.vert v hv] using h.tan_initial t (v, 0)
  have dr := d.comp (HasTan.of_diff (hr.cd1.differentiableAt one_ne_zero))
  exact ((HasTan.id _ _).snd.tx dr.fst).eq

variable [LensAPI] (hl : Geometry.Lens g (A l).t (A l).phase t)
include hl

/-- Nonconjugacy at the endpoint gives local coordinates.

Indeed, any kernel vector of the impact map must be a pure angular
variation by contact. By Lens this can happen only if the momentum
variation is radial, excluded by nozzle rank. -/
lemma switch_one : Switch 1 (impact g A) (l, t) := by
  refine Switch.make (by simp [Label, V, Module.finrank_prod]) one_ne_zero (h.impact_one hr) ?_
  rintro ⟨v, s⟩ hv
  have hs : s = 0 := by simpa only [hv, Pi.zero_apply] using (h.time hr (v, s)).symm
  subst s
  have hv₁ : v.1 = 0 := by simpa [hv] using (h.contact hr (v, 0)).symm
  rw [h.vert_impact hr v hv₁] at hv
  obtain ⟨r, he⟩ := hr.lens_radial_iff.mp hl (fderiv ℝ A l v).2
    (by simpa using congrArg sp hv)
  rw [h.rank v r hv₁ he]
  rfl

lemma switch (hk : 1 ≤ k) (hk' : k ≤ ∞)
    (cg : ∀ t' ∈ uIcc (A l).t t, ContDiffAt ℝ (k + 1) g (impact g A (l, t'))) :
    Switch k (impact g A) (l, t) :=
  ⟨(zero_lt_one.trans_le hk).ne', h.impact_cd hr hk hk' cg, (h.switch_one hr hl).full⟩

lemma phase_gradient {φ : V 4 → ℝ}
    (hp : φ ∘ impact g A =ᶠ[𝓝 (l, t)] (fun y => y.1.1)) :
    grad φ (impact g A (l, t)) = (shoot g A (l, t)).cov g := by
  refine (h.switch_one hr hl).gradient hp contDiffAt_fst.fst fun v => ?_
  rw [h.contact hr v]
  exact (HasTan.id (l, t) v).fst.fst.eq

end Nozzle

lemma shoot_wav (hr : Lives g (A l).t (A l).phase t) :
    Wav (g (impact g A (l, t))) ((shoot g A (l, t)).cov g) :=
  wav_spec hr.finish.1.sliced hr.finish.2

lemma impact_velocity (hr : Lives g (A l).t (A l).phase t) :
    let v := -((g (impact g A (l, t)))⁻¹ *ᵥ (shoot g A (l, t)).cov g)
    HasDerivAt (fun t => impact g A (l, t)) ((v 0)⁻¹ • v) t := by
  simp only [Sky.cov, ← show ∀ y, impact g A y = (shoot g A y).1 from fun _ => rfl,
    raise_wav (G := g (impact g A (l, t))) (p := (shoot g A (l, t)).2) hr.finish.1.sliced
      hr.finish.2, Pi.neg_apply, Pi.smul_apply, tang_time, smul_eq_mul, mul_one, inv_neg, neg_smul,
      smul_neg, neg_neg]
  rw [inv_smul_smul₀ (aff_neg (G := g (impact g A (l, t))) (p := (shoot g A (l, t)).2)
    hr.finish.1.sliced hr.finish.2).ne]
  exact hr.base_deriv

/-! ## Launch from nodes -/

lemma skyDir_rank {a v : V 2} {r : ℝ} (ha : rad a < 1)
    (h : fderiv ℝ skyDir a v = r • skyDir a) : v = 0 := by
  have d := HasTan.of_diff (v := v) ((cd_skyDir (n := 1) ha).differentiableAt one_ne_zero)
  have he : (fun y => skyDir y ⬝ᵥ skyDir y) =ᶠ[𝓝 a] (fun _ => 1) := by
    filter_upwards [(isOpen_lt continuous_rad continuous_const).mem_nhds ha]
      with y (hy : rad y < 1)
    rw [← rad_sq, rad_skyDir hy.le, one_pow]
  have hd := (d.dot d).eq
  rw [he.fderiv_eq, fderiv_fun_const, Pi.zero_apply, zero_apply, h, dotProduct_smul,
    smul_dotProduct, ← rad_sq, rad_skyDir ha.le] at hd
  simp only [one_pow, smul_eq_mul, mul_one] at hd
  have hr : r = 0 := by simpa only [← two_mul, mul_eq_zero, two_ne_zero, false_or] using hd.symm
  have hp := d.comp (HasTan.of_diff ((cd_skyDrop (n := 1)).differentiable one_ne_zero _))
  simpa [h, hr] using hp.eq

variable {j : Node}

lemma unrotate (h : j.Axis g t) (a) :
    -((j.mat g t)ᵀ *ᵥ (j.spot g (t, a)).2) = skyDir a := by
  simp only [Node.spot, Node.momentum, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
    ← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h.mat_det),
    Matrix.transpose_one, Matrix.one_mulVec, neg_neg]

lemma nozzle_spot (h : j.Axis g l.1) (ha : rad l.2 < 1) :
    Nozzle g (j.spot g) l := by
  have cd := (h.cd_spot ha).comp l
    ((contDiffAt_const (c := j)).prodMk contDiffAt_id)
  have dt (v) := HasTan.of_diff (v := v) (cd.differentiableAt (by simp))
  let n := sliceNormal (g (j.center g l.1))
  have vel (v) : (fderiv ℝ (j.spot g) l v).1 = v.1 • n := by
    have ht : HasTan l.1 v.1 (j.center g) (v.1 • n) :=
      ⟨h.center_velocity.differentiableAt, by rw [h.center_velocity.hasFDerivAt.fderiv]; rfl⟩
    exact (dt v).fst.eq.symm.trans ((HasTan.id l v).fst.comp ht).eq
  refine ⟨cd, fun v => ?_, fun v hv => by rw [vel, hv, zero_smul], ?_⟩
  · have hx : j.frame g l.1 *ᵥ tx v.1 0 = v.1 • n := by
      simp [h.frame_tx, tx_zero_zero, n]
    rw [vel, ← hx, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    simp only [Sky.cov, Node.spot, h.frame_wav (rad_skyDir ha.le),
      Bichar.dot_tx, tx_zero, one_mul, dotProduct_zero, add_zero]
  · rintro ⟨s, v⟩ r (rfl : s = 0) hv
    have dv : HasTan l.2 v (fun y => (j.spot g (l.1, y)).2) (r • (j.spot g l).2) := by
      rw [← hv]
      exact ((HasTan.const _ _ l.1).prod (HasTan.id l.2 v)).comp (dt (0, v)).snd
    have e := ((HasTan.const _ _ (j.mat g l.1)ᵀ).mulVec dv).neg.eq
    simp only [unrotate h, Matrix.zero_mulVec, zero_add, Matrix.mulVec_smul,
      ← smul_neg] at e
    exact Prod.ext rfl (skyDir_rank ha e)

lemma nozzle_near [Node.Theory] (h : j.Good g) :
    ∀ᶠ y in 𝓝 (0 : Label), Nozzle g (j.spot g) y := by
  have ho := isOpen_lt (continuous_rad.comp (continuous_snd : Continuous (Prod.snd : Label → V 2)))
    (continuous_const (y := (1 : ℝ)))
  filter_upwards [continuous_fst.continuousAt.eventually h.axis,
    ho.mem_nhds (by simp : rad (0 : Label).2 < 1)] with l ht ha
  exact nozzle_spot ht ha

lemma Fleet.LocalOK.nozzle {n} {f : Fleet n} (h : f.LocalOK) (i) (hl : l ∈ f.labels) :
    Nozzle f.g (f.sky i) l :=
  nozzle_spot (h.axis i _ (h.label_time hl)) ((h.narrow hl).trans (by norm_num))

/-! ## Relaunch in dilated charts

At launch we have chamber/cartesian change with spatial factor `r`
(the Jacobian on spatial tangent blocks); thus the new momentum
is the old one times `r⁻¹`.
-/

lemma Nozzle.dilate [ChangeAPI] (h : Nozzle g A l)
    {g' : Met} {C : Change} {r : V 4 → ℝ}
    (ha : C.At g g' (A l).1) (hd : C.Dilation (A l).1 (r (A l).1))
    (cf : ContDiffAt ℝ ∞ C.f (A l).1) (cr : ContDiffAt ℝ ∞ r (A l).1) :
    Nozzle g' (fun z => (C.f (A z).1, (r (A z).1)⁻¹ • (A z).2)) l := by
  let m := fun x => (r x)⁻¹
  have cm : ContDiffAt ℝ ∞ m (A l).1 := cr.inv hd.pos.ne'
  have dt (v) := HasTan.of_diff (v := v) h.diff
  have de (v) := (((dt v).fst.comp (HasTan.of_diff (cf.differentiableAt (by simp)))).prod
    (((dt v).fst.comp (HasTan.of_diff (cm.differentiableAt (by simp)))).smul (dt v).snd)).eq
  change Nozzle g' (fun z => (C.f (A z).1, m (A z).1 • (A z).2)) l
  refine ⟨(cf.comp l h.cd.fst).prodMk ((cm.comp l h.cd.fst).smul h.cd.snd), ?_, ?_, ?_⟩
  · intro v
    have he := ha.wav_back ((r (A l).1)⁻¹ • (A l).2)
    rw [ha.back_dilation hd, smul_inv_smul₀ hd.pos.ne', hd.sign, one_smul] at he
    rw [de]
    change _ ⬝ᵥ fderiv ℝ C.f _ _ = _
    rw [← jacmat_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    exact (congrArg (· ⬝ᵥ _) he.symm).trans (h.taut v)
  · intro v hv
    rw [de, h.vert v hv, map_zero]
  · intro v a hv he
    rw [de, h.vert v hv, map_zero, map_zero, zero_smul, zero_add] at he
    change m (A l).1 • _ = a • m (A l).1 • (A l).2 at he
    rw [smul_comm a] at he
    exact h.rank v a hv (smul_right_injective _ (inv_ne_zero hd.pos.ne') he)

/-! ## Reading coordinates in a fleet -/

namespace Fleet
open SmoothBranching.Stab.Laser.Ray.Fleet

variable {n : ℕ} {f : Fleet n} {i : Fin n} {s : Half} {x : V 4}

lemma open_field (f : Fleet n) : IsOpen f.field :=
  isOpen_lt (continuous_rad.comp continuous_sp) continuous_const

lemma Pass.ne (h : f.Pass i s l t) : t ≠ f.clock i l.1 :=
  sub_ne_zero.mp (right_ne_zero_of_mul h.side.ne')

lemma exists_pass (hl : l ∈ f.labels)
    (hr : Through f.g f.field (f.sky i l).t (f.sky i l).phase t)
    (ht : t ≠ f.clock i l.1) : ∃ s, f.Pass i s l t := by
  obtain ⟨s, hs⟩ := exists_half (sub_ne_zero.mpr ht)
  exact ⟨s, hl, hr, hs⟩

lemma Pass.segment {u τ} (ht : f.Pass i s l t) (hu : f.Pass i s l u)
    (hτ : τ ∈ uIcc t u) : f.Pass i s l τ where
  small := ht.small
  through := by
    rcases uIcc_subset_uIcc_union_uIcc (b := (f.sky i l).t) hτ with h | h
    · exact ht.through.sub (by rwa [uIcc_comm])
    · exact hu.through.sub h
  side := by
    have hs := ht.side
    have hs' := hu.side
    cases s
    · simp only [Half.sign, one_mul, sub_pos] at *
      exact (lt_min hs hs').trans_le hτ.1
    · simp only [Half.sign, neg_one_mul, neg_pos, sub_neg] at *
      exact hτ.2.trans_lt (max_lt hs hs')

namespace LocalOK
open SmoothBranching.Stab.Laser.Ray.Fleet.LocalOK

variable (h : f.LocalOK)
include h

lemma pass_near (ht : f.Pass i s l t) :
    ∀ᶠ y in 𝓝 (l, t), f.Pass i s y.1 y.2 := by
  have ha := h.nozzle i ht.small
  have hc : ContinuousAt (fun y => s.sign * (y.2 - (f.sky i y.1).t)) (l, t) :=
    continuousAt_const.mul (continuousAt_snd.sub (ha.cd_initial t).continuousAt.fst)
  filter_upwards [continuous_fst.continuousAt (f.labels_open.mem_nhds ht.small),
    ha.through_near f.open_field ht.through, hc.eventually (lt_mem_nhds ht.side)] with y hl hr hs
  exact ⟨hl, hr, hs⟩

lemma axis_stamp (i) {l' : Label} (hl : l ∈ f.labels) (hl' : l' ∈ f.labels)
    (ht : f.clock i l.1 = f.clock i l'.1) : l.1 = l'.1 :=
  (h.clock_mono i).injOn (abs_lt.mp (h.label_time hl)) (abs_lt.mp (h.label_time hl')) ht

lemma skyDir_large (hl : l ∈ f.labels) : 0.01 < skyDir l.2 2 := by
  apply Real.lt_sqrt_of_sq_lt
  exact lt_sub_comm.mpr ((pow_lt_pow_left₀ (h.narrow hl) (rad_nonneg _) (by decide)).trans
    (by norm_num))

lemma signed_side {y} (hy : y ∈ dia f.maxT) (hx : f.On i s l (f.chart i y)) :
    0 < s.sign * dir (sp y) 2 := by
  obtain ⟨hz, he⟩ := h.signed_on hy hx
  have hd := (h.star i).dir_close (signed_mem s hy hz)
  rw [he] at hd
  have hn : dir (signed s y).u = (signed s y).u :=
    dir_eq (by simp [Pnt.u, signed, rad_smul, rad_dir hz, s.abs_sign])
  rw [hn] at hd
  have hu := ((norm_le_pi_norm _ 2).trans (norm_le_rad _)).trans_lt hd
  change |skyDir l.2 2 - s.sign * dir (sp y) 2| < 0.01 at hu
  simpa using ((abs_lt.mp hu).2.trans (h.skyDir_large hx.small))

lemma diamond_meet {s' l'} (hd : x ∈ f.diamond i f.maxT)
    (hx : f.On i s l x) (hx' : f.On i s' l' x) : l = l' := by
  obtain ⟨y, hy, rfl⟩ := hd
  obtain rfl : s = s' := by
    have ht := h.signed_side hy hx
    have ht' := h.signed_side hy hx'
    cases s <;> cases s' <;> try rfl
    all_goals
      simp only [Half.sign, one_mul, neg_one_mul, neg_pos] at ht ht'
      exact (ht.not_gt ht').elim
  have he := (h.signed_on hy hx).2.symm.trans (h.signed_on hy hx').2
  simpa [Label.pnt] using congrArg (fun p => (p.1, skyDrop p.2.2)) he

lemma near_vertex (i) :
    ∀ᶠ y in 𝓝 ((0 : Label), (f.node i).time), y.1 ∈ f.labels ∧
      Through f.g f.field (f.sky i y.1).t (f.sky i y.1).phase y.2 ∧
      f.place i y.1 y.2 ∈ f.diamond i f.maxT := by
  have ht : f.clock i (0 : Label).1 = (f.node i).time := Node.stamp_zero ..
  rw [← ht]
  have hv : (f.sky i 0).1 = (f.node i).event := Node.center_zero ..
  have hz := h.zero_label
  have hd : (f.node i).event ∈ f.diamond i f.maxT := by
    rw [← center_zero]
    exact ⟨tx 0 0, by simpa [dia] using h.maxT_pos, chart_center ..⟩
  have ha := h.nozzle i hz
  have hr : Through f.g f.field (f.sky i 0).t (f.sky i 0).phase (f.clock i (0 : Label).1) := by
    refine through_refl ⟨?_, ha.ne⟩ ?_
    · simp only [Sky.t, Sky.phase, tx_sp, hv]
      have hg := (h.good i).smooth
      exact ⟨hg.self_of_nhds.1.of_le (by decide), hg.mono fun _ => And.right⟩
    · simp only [Sky.t, Sky.phase, tx_sp, hv]
      exact h.diamond_subset _ hd
  have hd' : f.place i 0 (f.clock i (0 : Label).1) ∈ f.diamond i f.maxT := by
    rw [place_vertex, Prod.fst_zero, center_zero]
    exact hd
  refine Eventually.and ?_ ((ha.through_near f.open_field hr).and ?_)
  · have c : ContinuousAt Prod.fst ((0 : Label), f.clock i (0 : Label).1) :=
      continuous_fst.continuousAt
    exact c.eventually (f.labels_open.eventually_mem hz)
  · exact (ha.impact_one hr.lives).continuousAt ((h.diamond_open i le_rfl).mem_nhds hd')

lemma vertex_meet (i) :
    ∀ᶠ y in 𝓝 ((0 : Label), (0 : Label), (f.node i).time),
      f.place i y.1 y.2.2 = f.place i y.2.1 y.2.2 →
        y.1 = y.2.1 ∨ (y.2.2 = f.clock i y.1.1 ∧ y.1.1 = y.2.1.1) := by
  filter_upwards [(continuous_fst.prodMk continuous_snd.snd).continuousAt.eventually
      (h.near_vertex i), continuous_snd.continuousAt.eventually (h.near_vertex i)]
  rintro ⟨l, l', t⟩ ⟨hl, hr, hd⟩ ⟨hl', hr', -⟩ he
  dsimp only at *
  by_cases ht : t = f.clock i l.1
  · right
    refine ⟨ht, h.axis_stamp i hl hl' ?_⟩
    subst t
    by_contra hn
    obtain ⟨s, hp⟩ := exists_pass hl' hr' hn
    apply h.no_axis (s := s) (l := l') (h.label_time hl)
    rw [← place_vertex, he]
    exact hp.on
  obtain ⟨s, hp⟩ := exists_pass hl hr ht
  by_cases ht' : t = f.clock i l'.1
  · subst t
    exfalso
    apply h.no_axis (s := s) (l := l) (h.label_time hl')
    rw [← place_vertex, ← he]
    exact hp.on
  obtain ⟨s', hp'⟩ := exists_pass hl' hr' ht'
  exact .inl (h.diamond_meet hd hp.on (s' := s') (by rw [he]; exact hp'.on))

end LocalOK

end Fleet

/-- No collisions near launch other than vertex degeneracy.
Via local diamond uniqueness (using temporary width and length). -/
lemma vertex_meet [LocalTheory] (h : j.Good g) :
    ∀ᶠ y in 𝓝 ((0 : Label), (0 : Label), j.time),
      impact g (j.spot g) (y.1, y.2.2) = impact g (j.spot g) y.2 →
        y.1 = y.2.1 ∨ (y.2.2 = (j.spot g y.1).1 0 ∧ y.1.1 = y.2.1.1) := by
  obtain ⟨R, hR⟩ := exists_gt (rad (sp j.event))
  obtain ⟨_, hL⟩ := (LocalTheory.exists_local (node := fun _ : Fin 1 => j)
    zero_lt_one (fun _ => h) (fun _ => hR) (fun _ _ _ _ => Subsingleton.elim ..)).exists
  obtain ⟨_, _, hf⟩ := hL.exists
  exact hf.vertex_meet 0

end

namespace Fleet
open SmoothBranching.Stab.Laser.Ray.Fleet

variable {n : ℕ}

/-- Geometric criterion decoupling coordinate construction
from larger-scale control (to be achieved by clearing and narrowing,
and using nonconjugacy from beam theory). -/
structure Wide (f : Fleet n) : Prop extends f.LocalOK where
  lens {i s l t} (h : f.Pass i s l t) :
    SmoothBranching.Geometry.Lens f.g (f.sky i l).t (f.sky i l).phase t
  reg {x} (hx : x ∈ f.field) : Regular f.g x
  per {x} (hx : x ∈ f.field) (m : ℤ) : f.g (x + f.step m) = f.g x
  upper : ∃ T, ∀ ⦃i s l τ⦄, f.Pass i s l τ → τ ≤ T
  past (i : Fin n) {l} (hl : l ∈ f.labels) {τ} (h : τ < f.clock i l.1) :
    f.Pass i .back l τ
  unique {i j m n' s t l e x} (h : f.Echo i m s l x) (h' : f.Echo j n' t e x) :
    i = j ∧ m = n' ∧ s = t ∧ l = e
  on_limit {i s l x} (hx : x ∈ f.field) (hl : l ∈ f.labels)
      (h : (l, x) ∈ closure {z | f.On i s z.1 z.2}) :
    f.On i s l x ∨ x = f.center i l.1
  own {i j k s l x} (hx_on : f.Echo i k s l x) (hx : x ∈ f.diamond j f.maxT) :
    i = j ∧ k = 0

namespace Wide

variable {f : Fleet n} {i : Fin n} {s : Half} {l : Label} {x : V 4} {t : ℝ} (h : f.Wide)
include h

lemma read_label (hx : f.On i s l x) : f.label x = l := by
  obtain ⟨_, _, _, he⟩ := label_spec hx.lanes
  exact (h.unique he hx.echo).2.2.2

lemma read_impact (ht : f.Pass i s l t) :
    f.label ∘ impact f.g (f.sky i) =ᶠ[𝓝 (l, t)] Prod.fst :=
  (h.pass_near ht).mono fun _ hz => h.read_label hz.on

variable [LensAPI]

lemma k (ht : f.Pass i s l t) : f.k (f.place i l t) = (f.fly i l t).cov f.g :=
  (h.nozzle i ht.small).phase_gradient ht.through.lives (h.lens ht)
    ((h.read_impact ht).mono fun _ hz => congrArg Prod.fst hz)

lemma wav (hx : f.On i s l x) : Wav (f.g x) (f.k x) := by
  rw [← hx.eq, h.k hx.toPass]
  exact shoot_wav hx.through.lives

lemma near (hx : f.On i s l x) : ∀ᶠ y in 𝓝 x, f.On i s (f.label y) y := by
  rw [← hx.eq]
  apply ((h.nozzle i hx.small).switch_one hx.through.lives (h.lens hx.toPass)).near
    (P := fun y => f.On i s (f.label y) y)
  filter_upwards [h.pass_near hx.toPass] with y hy
  change f.On _ _ (f.label (f.place _ _ _)) _
  rw [h.read_label hy.on]
  exact hy.on

lemma geometry : f.Geometry where
  __ := h
  field_open := f.open_field
  pass_open _ _ := isOpen_iff_mem_nhds.mpr fun _ => h.pass_near
  segment ht hu _ ht' := ht.segment hu ht'
  near {i m s l x} hx := by
    filter_upwards [((continuous_id.sub continuous_const).continuousAt.eventually (h.near hx))]
      with y hy
    change f.On _ _ (f.label (y - f.step m)) (y - f.step m) at hy
    rw [sub_eq_add_neg, ← step_neg, label_add, step_neg, ← sub_eq_add_neg] at hy
    exact hy
  k_fly hx := by simpa only [hx.eq] using h.k hx.toPass
  wav := by
    rintro x ⟨i, m, s, l, hx⟩
    rw [← sub_add_cancel x (f.step m), h.per (On.field hx), k_add]
    exact h.wav hx
  place_deriv ht := by
    rw [velocity, nullVec, h.k ht]
    exact impact_velocity ht.through.lives

variable {m : ℕ∞ω} {U : Set (V 4)}

/-- To get coordinate smoothness on an echo-invariant zone `U`,
it suffices that the metric is sufficiently smooth there
and along all ray segments to `U`. -/
lemma smooth (lo : 3 ≤ m) (hi : m ≤ ∞)
    (per : ∀ x ∈ U, ∀ j, x + f.step j ∈ U)
    (cd : ∀ x ∈ U, ContDiffAt ℝ m f.g x)
    (cg : ∀ i s l x, f.On i s l x → x ∈ U →
      ∀ t ∈ uIcc (f.clock i l.1) (x 0), ContDiffAt ℝ (m + 1) f.g (f.place i l t)) :
    f.Smooth m U := by
  have switch {i s l x} (hx : f.On i s l x) (hu : x ∈ U) :
      Switch m (impact f.g (f.sky i)) (l, x 0) :=
    (h.nozzle i hx.small).switch hx.through.lives (h.lens hx.toPass)
      (le_trans (by decide) lo) hi (cg _ _ _ _ hx hu)
  refine ⟨lo, fun {x} => cd x, ?_, ?_⟩
  · intro i s l x hx hu
    have c := (switch hx hu).cd
    rw [← Label.unpack_pack l (x 0)] at c
    exact c.comp (l.pack (x 0)) (f := fun y => (Label.unpack y, y 0))
      (Label.cd_unpack.contDiffAt.prodMk (contDiff_apply ℝ ℝ 0).contDiffAt)
  · rintro x ⟨i, j, s, l, hx⟩ hu
    change f.On _ _ _ _ at hx
    rw [sub_eq_add_neg, ← step_neg] at hx
    have c : ContDiffAt ℝ m f.label (x + f.step (-j)) := by
      rw [← hx.eq]
      exact (switch hx (per _ hu _)).descend
        (contDiffAt_fst.congr_of_eventuallyEq (h.read_impact hx.toPass))
    simpa only [Function.comp_def, label_add] using
      c.comp x (f := fun y => y + f.step (-j)) (contDiffAt_id.add contDiffAt_const)

lemma smooth_field (lo : 3 ≤ m) (hi : m ≤ ∞)
    (cg : ∀ x ∈ f.field, ContDiffAt ℝ (m + 1) f.g x) : f.Smooth m f.field :=
  h.smooth lo hi (fun _ hx _ => f.add_mem_field.mpr hx)
    (fun _ hx => (cg _ hx).of_le le_self_add)
    (fun _ _ _ _ hx _ _ ht => cg _ (hx.through.mem _ ht))

end Wide

end Fleet

open SmoothBranching.Geometry SmoothBranching.Cyl Cal SmoothBranching.Ultra

/-! ## Tracking along a sky ray -/

def atTime (g : Met) (z : Sky) (t : ℝ) : V 4 := event g z.t z.phase t

abbrev Via (g : Met) (U : Set (V 4)) (z : Sky) (x : V 4) : Prop :=
  RayOn g U z.1 z.2 x

section

variable {g : Met} {U : Set (V 4)} {z : Sky} {x y : V 4} {t : ℝ}

@[simp] lemma at_time (g) (z) (t) : atTime g z t 0 = t := rfl

@[simp] lemma at_start (g) (z : Sky) : atTime g z z.t = z.1 := by
  rw [atTime, event, ray_self]
  exact tx_sp _

lemma at_via (hx : Via g U z x) : atTime g z (x 0) = x :=
  (congrArg (tx (x 0)) hx.pos).trans (tx_sp x)

lemma via_at (hx : Through g U z.t z.phase t) : Via g U z (atTime g z t) :=
  RayOn.of_through hx

lemma via_segment (hx : Via g U z x) (hy : Via g U z y) (ht : t ∈ uIcc (x 0) (y 0)) :
    Via g U z (atTime g z t) := by
  rcases uIcc_subset_uIcc_union_uIcc (b := z.t) ht with h | h
  · exact via_at (hx.through.sub (uIcc_comm (x 0) z.t ▸ h))
  · exact via_at (hy.through.sub h)

lemma cont_at (hx : Via g U z x) : ContinuousAt (atTime g z) (x 0) :=
  hx.through.lives.base_deriv.continuousAt

lemma cd_at (ht : Lives g z.t z.phase t) :
    ContDiffAt ℝ 1 (fun p : Sky × ℝ => atTime g p.1 p.2) (z, t) :=
  ht.cd1_event.comp (z, t) (f := fun p : Sky × ℝ => (p.1.t, p.1.phase, p.2))
    (cd_inputs.contDiffAt.of_le (by simp))

lemma via_near (o : IsOpen U) (ht : Through g U z.t z.phase t) :
    ∀ᶠ p in 𝓝 (z, t), Via g U p.1 (atTime g p.1 p.2) :=
  (cd_inputs.continuous.continuousAt.eventually (ht.eventually o)).mono fun _ => via_at

lemma rising_cross {f : V 4 → ℝ}
    (ht : Via g U z (atTime g z t))
    (hd : DifferentiableAt ℝ f (atTime g z t))
    (hr : Rising (Cone.ofSlice (g (atTime g z t))) (atTime g z t) f) :
    (∀ᶠ v in 𝓝[>] t, f (atTime g z t) < f (atTime g z v)) ∧
    (∀ᶠ v in 𝓝[<] t, f (atTime g z v) < f (atTime g z t)) := by
  have h : Lives g z.t z.phase t := ht.through.lives
  have d := hd.hasFDerivAt.comp_hasDerivAt _ h.base_deriv
  have hp := hr _ (tang_causal h.finish.1.sliced h.finish.2)
    (fun e => one_ne_zero (congrFun e 0))
  have hs := d.tendsto_slope.eventually (eventually_gt_nhds hp)
  constructor
  · filter_upwards [hs.filter_mono (nhdsGT_le_nhdsNE _), self_mem_nhdsWithin] with v hv ht
    rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr ht), zero_mul] at hv
    exact sub_pos.mp hv
  · filter_upwards [hs.filter_mono (nhdsLT_le_nhdsNE _), self_mem_nhdsWithin] with v hv ht
    rw [slope_def_field, lt_div_iff_of_neg (sub_neg.mpr ht), zero_mul] at hv
    exact sub_neg.mp hv

lemma barrier {f : V 4 → ℝ} {c : ℝ}
    (hf : ∀ x ∈ U, ContinuousAt f x)
    (hr : ∀ x ∈ U, f x = c → DifferentiableAt ℝ f x ∧ Rising (Cone.ofSlice (g x)) x f)
    (hx : Via g U z x) (hy : Via g U z y)
    (h : x 0 < y 0) (ha : c ≤ f x) : c < f y := by
  let F := f ∘ atTime g z
  let I := Icc (x 0) (y 0)
  have seg (v) (hv : v ∈ I) : Via g U z (atTime g z v) :=
    via_segment hx hy (mem_uIcc.mpr (.inl hv))
  have cont (v) (hv : v ∈ I) : ContinuousAt F v :=
    (hf _ (seg v hv).mem).comp (cont_at (seg v hv))
  have cross (v) (hv : v ∈ I) (e : F v = c) :=
    rising_cross (seg v hv) (hr _ (seg v hv).mem e).1 (hr _ (seg v hv).mem e).2
  have co : ContinuousOn F I := fun v hv => (cont v hv).continuousWithinAt
  have hb (v) (hv : v ∈ I) : c ≤ F v := by
    have cl : IsClosed (F ⁻¹' Ici c ∩ I) := by
      rw [inter_comm]
      exact co.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have h0 : c ≤ F (x 0) := by simpa [F, at_via hx]
    refine cl.Icc_subset_of_forall_mem_nhdsWithin h0 ?_ hv
    rintro t ⟨(ht : c ≤ F t), hI⟩
    rcases ht.lt_or_eq with ht | e
    · exact nhdsWithin_le_nhds ((cont _ (Ico_subset_Icc_self hI)) (Ici_mem_nhds ht))
    · exact (cross _ (Ico_subset_Icc_self hI) e.symm).1.mono fun _ a => ht.trans a.le
  suffices c < F (y 0) by simpa [F, at_via hy] using this
  refine (hb _ (right_mem_Icc.mpr h.le)).lt_of_ne fun e => ?_
  obtain ⟨v, hv, hI⟩ := ((cross _ (right_mem_Icc.mpr h.le) e.symm).2.and
    (eventually_mem_set.mpr (Icc_mem_nhdsLT h))).exists
  exact hv.not_ge (e.ge.trans (hb v hI))

end

lemma injective_ofI : Function.Injective ofI :=
  Function.LeftInverse.injective toI_ofI

/-- Launch in Cartesian coordinates. -/
def castX (z : Sky) : Sky := (ofI z.1, (Real.exp (-z.t))⁻¹ • z.2)

/-- Cartesian time. -/
def stamp (x : V 4) : ℝ := ofI x 0

def radius (x : V 4) : ℝ := rad (sp x)

def chamber : Set (V 4) := {x | radius x < 0.134}

lemma cont_radius : Continuous radius := continuous_rad.comp continuous_sp
lemma cont_stamp : Continuous stamp := (continuous_apply _).comp contDiff_ofI.continuous
lemma cont_castX : Continuous castX :=
  (contDiff_ofI.continuous.comp continuous_fst).prodMk
    (((((continuous_apply _).comp continuous_fst).neg.rexp).inv₀ fun _ =>
      Real.exp_ne_zero _).smul continuous_snd)

lemma open_chamber : IsOpen chamber := isOpen_Iio.preimage cont_radius

lemma chamber_sub : chamber ⊆ shell 0 Sector.R :=
  fun _ hx => ⟨rad_nonneg _, (show radius _ < 0.134 from hx).le.trans (by norm_num [Sector.R])⟩

/-- Cartesian ray incidence in chamber coordinates (vertex included).
Only requires the ray to stay in the open manifold. -/
abbrev Trace (s : Shell) (z : Sky) (x : V 4) : Prop :=
  Via (met s.g) X (castX z) (ofI x)

variable {φ : Farm} {R : ℝ} {s : Shell} {z : Sky} {x y : V 4}

structure Atlas (φ : Farm) (R : ℝ) (s : Shell) : Prop where
  beams : BeamLaws φ R s
  lo : 0.193 ≤ R
  hi : R ≤ 0.202
  small : φ.rho < 0.001
  period : 0 < s.P
  base : Base s.g
  band : IBand s.sheet
  sheet : s.sheet.Valid s.i
  cont_red : Continuous s.red
  per_red : Function.Periodic s.red s.P

structure Nav (φ : Farm) (R : ℝ) (s : Shell) (z : Sky) : Prop extends Atlas φ R s where
  beam : Beam φ s z.1 z.2

namespace Atlas

lemma of_header [SiteCore] [HeaderFace] [BeamAPI]
    (h : Header φ R s) : Atlas φ R s where
  beams := h.beams
  lo := h.r_lo
  hi := h.r_hi
  small := h.farm.rho_lt
  period := h.P_pos
  base := h.base
  band := h.front.band
  sheet := h.setting.valid
  cont_red := by
    rw [show s.red = pRay s.i 0 (s.red 0) from funext fun t => (h.pRay_red 0 t).symm]
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have l := h.lives_red 0 t
    exact (cd_normed (n := 0) l.finish.2).continuousAt.comp
      (f := ray s.i 0 (s.red 0)) l.deriv.continuousAt
  per_red := by
    intro t
    rw [Shell.red, Shell.red, h.periodic_src]
    change (s.sheet.shift _).phase t _ = _
    rw [h.setting.periodic.sheet]

variable (h : Atlas φ R s)
include h

lemma lo_sector : Sector.R ≤ R := le_trans (by norm_num [Sector.R]) h.lo

lemma red_band (t) : rad (s.red t).1 ∈ Ioo 0.0995 0.104 := by
  rw [Shell.red, h.sheet.rad_phase]
  exact h.band ..

lemma gap_small (hx : s.sheet.gap x ≤ 0) : radius x < 0.104 :=
  (sub_nonpos.mp hx).trans_lt (h.band _ _).2

lemma closed_inside : IsClosed {x | s.sheet.gap x ≤ 0} :=
  isOpen_compl_iff.mp <| isOpen_iff_mem_nhds.mpr fun _ hx =>
    (h.sheet.radGraph_reg.eventually_pos (mem_univ _) (not_le.mp hx)).mono fun _ hy => not_le.mpr hy

lemma gap_ivt {S : Set (V 4)} (hc : IsPreconnected S)
    (hx : x ∈ S) (hy : y ∈ S)
    (hx' : s.sheet.gap x ≤ 0) (hy' : 0 ≤ s.sheet.gap y) :
    ∃ z ∈ S, s.sheet.gap z = 0 := by
  rcases hx'.eq_or_lt with e | hx'
  · exact ⟨_, hx, e⟩
  by_contra! hh
  have hm : IsOpen {x | s.sheet.gap x < 0} :=
    isOpen_iff_mem_nhds.mpr fun _ => h.sheet.radGraph_reg.eventually_neg (mem_univ _)
  have hp : IsOpen {x | 0 < s.sheet.gap x} :=
    isOpen_iff_mem_nhds.mpr fun _ => h.sheet.radGraph_reg.eventually_pos (mem_univ _)
  have he := hc.subset_left_of_subset_union hm hp
    (disjoint_left.mpr fun _ (a : s.sheet.gap _ < 0) b => lt_asymm a b)
    (fun _ hz => lt_or_gt_of_ne (hh _ hz)) ⟨_, hx, hx'⟩
  exact hy'.not_gt (he hy)

end Atlas

/-! ## Tracing in I -/

abbrev Check (s : Shell) (z : Sky) (x : V 4) := Via s.i (shell 0 Sector.R) z x

namespace Nav

variable (h : Nav φ R s z)
include h

lemma vi : VisionI φ s z.1 z.2 := h.beams.visionI h.beam.sight

lemma vx : VisionX φ R s z.1 z.2 := h.beams.visionX h.beam.sight

lemma vxx : VisionX φ R s z.1 (castX z).2 :=
  h.beams.visionX (h.beam.sight.of_dir (dir_smul (inv_pos.mpr <| Real.exp_pos _) _))

lemma near (hz : radius z.1 < φ.rho) :
    ∀ᶠ u : Sky in 𝓝 z, Nav φ R s u := by
  filter_upwards [h.beams.beam_nhds h.beam,
    (cont_radius.comp continuous_fst).continuousAt.eventually
      (eventually_lt_nhds hz)] with u hu hr
  exact ⟨h.toAtlas, hu hr.le⟩

lemma launch_radius : radius z.1 < 0.001 := h.beam.sight.tube.trans_lt h.small

lemma gap_launch : s.sheet.gap z.1 < 0 := h.vi.vertex.gap

lemma gap_cross (hx : Check s z x) (hy : Check s z y)
    (hx' : s.sheet.gap x ≤ 0) (hy' : 0 ≤ s.sheet.gap y) :
    ∃ a, Check s z a ∧ a 0 ∈ uIcc (x 0) (y 0) ∧ s.sheet.gap a = 0 := by
  have co : ContinuousOn (atTime s.i z) (uIcc (x 0) (y 0)) :=
    fun _ ht => (cont_at (via_segment hx hy ht)).continuousWithinAt
  obtain ⟨_, ⟨t, ht, rfl⟩, e⟩ := h.gap_ivt (isPreconnected_uIcc.image _ co)
    ⟨_, left_mem_uIcc, at_via hx⟩ ⟨_, right_mem_uIcc, at_via hy⟩ hx' hy'
  exact ⟨_, via_segment hx hy ht, ht, e⟩

lemma gap_past (hx : Check s z x) (ht : x 0 ≤ z.t) : s.sheet.gap x < 0 := by
  by_contra! hh
  obtain ⟨a, ha, ta, e⟩ := h.gap_cross h.vi.start hx h.gap_launch.le hh
  exact (h.vi.hit_future ha e).not_ge ((uIcc_of_ge ht ▸ ta : a 0 ∈ Icc _ _).2)

/-- Through any inside (or sheet) reception we have stayed inside (or on the sheet). -/
lemma gap_before (hx : Check s z x) (hy : Check s z y) (ht : x 0 ≤ y 0)
    (hgap : s.sheet.gap y ≤ 0) : s.sheet.gap x ≤ 0 := by
  rcases le_total (x 0) z.t with he | he
  · exact (h.gap_past hx he).le
  by_contra! hx'
  obtain ⟨a, ha, ta, ea⟩ := h.gap_cross h.vi.start hx h.gap_launch.le hx'.le
  obtain ⟨b, hb, tb, eb⟩ := h.gap_cross hy hx hgap hx'.le
  obtain rfl := h.vi.hit.unique ⟨ha, ea⟩ ⟨hb, eb⟩
  rw [uIcc_of_ge ht] at tb
  change a 0 ∈ uIcc z.t (x 0) at ta
  rw [uIcc_of_le he] at ta
  exact hx'.ne' (hx.unique ha (tb.1.antisymm ta.2) ▸ ea)

lemma chamber_iff :
    Via s.i chamber z x ↔ Check s z x ∧ x ∈ chamber := by
  refine ⟨fun hx => ⟨⟨hx.through.mono chamber_sub, hx.pos⟩, hx.mem⟩, ?_⟩
  rintro ⟨hx, hr⟩
  refine ⟨⟨hx.through.lives, ?_⟩, hx.pos⟩
  intro t ht
  let y := atTime s.i z t
  have hy : Check s z y := via_at (hx.through.sub ht)
  change radius y < 0.134
  rcases mem_uIcc.mp ht with ⟨-, ht⟩ | ⟨-, ht⟩
  · rcases ht.eq_or_lt with e | e
    · rw [hy.unique hx e]
      exact hr
    by_contra! hh
    exact (barrier (fun _ _ => cont_radius.continuousAt) (fun a _ ha => by
      refine ⟨(differentiableAt_rad (rad_pos_iff.mp ?_)).comp _ (spCLM 3).differentiableAt,
        h.base.rad_i ?_⟩ <;>
      change rad (sp a) = 0.134 at ha <;> norm_num [ha, mem_Icc])
      hy hx e hh).not_gt hr
  · exact (h.gap_small (h.gap_past hy ht).le).trans (by norm_num)

end Nav

/-! ## Tracing through the cap -/

lemma rayOn_smul {g U x y p} {r : ℝ} (hr : 0 < r) :
    RayOn g U x (r • p) y ↔ RayOn g U x p y := by
  have he : (ray g (x 0) (sp x, r • p) (y 0)).1 = (ray g (x 0) (sp x, p) (y 0)).1 := by
    simpa only [rescale_fst] using!
      congrArg Prod.fst (ray_rescale (g := g) (s := x 0) (e := (sp x, p)) (t := y 0) hr)
  exact ⟨fun h => ⟨(through_rescale hr).mp h.through, he.symm.trans h.pos⟩,
    fun h => ⟨(through_rescale hr).mpr h.through, he.trans h.pos⟩⟩

lemma via_stage : Via (met s.g) (Sector.stage R) (castX z) x ↔ ReachX R s z.1 z.2 x :=
  rayOn_smul (inv_pos.mpr (Real.exp_pos _))

lemma stage_sub : Sector.stage R ⊆ X := inter_subset_left

lemma diff_lat (hx : x ∈ X) : DifferentiableAt ℝ lat x :=
  (contDiffAt_lat (k := 1) hx).differentiableAt (by simp)

namespace Atlas

variable (h : Atlas φ R s)
include h

lemma r_pos : 0 < R := lt_of_lt_of_le (by norm_num) h.lo

lemma lat_le : lat (ofI x) ≤ cut R ↔ radius x ≤ R :=
  lat_ofI_le (radiusAt_half.le.trans (le_trans (by norm_num) h.lo))

lemma cut_lt : cut R < cut 0.203 :=
  cut_strictMonoOn h.r_pos (by norm_num) (h.hi.trans_lt (by norm_num))

lemma cut_mem : cut R ∈ Icc (cut 0.182) (cut 0.203) :=
  ⟨cut_strictMonoOn.monotoneOn (by norm_num) h.r_pos (le_trans (by norm_num) h.lo), h.cut_lt.le⟩

lemma no_return {c : ℝ} (hx : Via (met s.g) X z x) (hy : Via (met s.g) X z y)
    (ht : x 0 ≤ y 0) (hc : c ∈ Icc (cut 0.182) (cut 0.203)) (hl : lat y ≤ c) : lat x ≤ c := by
  rcases ht.eq_or_lt with e | e
  · exact hx.unique hy e ▸ hl
  by_contra! hh
  exact hl.not_gt (barrier (fun _ a => (diff_lat a).continuousAt)
    (fun _ a b => ⟨diff_lat a, h.base.rising_lat (b.symm ▸ hc)⟩)
    hx hy e hh.le)

lemma stage_mem (hx : x ∈ Sector.stage R) : x ∈ domI :=
  mem_domI_of_lat hx.1 ((show lat x ≤ cut R from hx.2).trans_lt (cut_lt_one h.r_pos))

end Atlas

namespace Nav
open SmoothBranching.Ultra.Extensions

variable (h : Nav φ R s z)
include h

lemma stage_iff : ReachX R s z.1 z.2 (ofI x) ↔ Trace s z x ∧ radius x ≤ R := by
  rw [← via_stage]
  constructor
  · exact fun hx => ⟨⟨hx.through.mono stage_sub, hx.pos⟩, h.lat_le.mp hx.mem.2⟩
  rintro ⟨hx, hr⟩
  refine ⟨⟨hx.through.lives, fun t ht => ⟨hx.through.mem _ ht, ?_⟩⟩, hx.pos⟩
  have hy := via_at (z := castX z) (hx.through.sub ht)
  rcases mem_uIcc.mp ht with ⟨-, ht⟩ | ⟨-, ht⟩
  · exact h.no_return hy hx ht h.cut_mem (h.lat_le.mpr hr)
  · exact (h.vxx.past ht).finish.2

lemma start : Trace s z z.1 := (h.stage_iff.mp h.vx.start).1

lemma check_iff : Check s z x ↔ Trace s z x ∧ radius x ≤ Sector.R :=
  h.vx.chamber.trans (by
    rw [h.stage_iff]
    exact ⟨fun a => ⟨a.1.1, a.2⟩, fun a => ⟨⟨a.1, a.2.trans h.lo_sector⟩, a.2⟩⟩)

lemma via_iff : Via s.i chamber z x ↔ Trace s z x ∧ x ∈ chamber := by
  rw [h.chamber_iff, h.check_iff]
  exact ⟨fun a => ⟨a.1.1, a.2⟩, fun a => ⟨⟨a.1, (chamber_sub a.2).2⟩, a.2⟩⟩

lemma past (hx : Trace s z x) (ht : stamp x ≤ stamp z.1) :
    Check s z x ∧ x 0 ≤ z.t := by
  have hx' : ReachX R s z.1 z.2 (ofI x) := via_stage.mp ⟨h.vxx.past ht, hx.pos⟩
  have hx'' := h.vx.past_chamber hx' ht
  rw [toI_ofI] at hx''
  exact ⟨hx'', (h.vx.time hx'' h.vi.start).mp ht⟩

lemma misses (hx : Trace s z x) : sp x ≠ (s.red (x 0)).1 := by
  intro e
  have hr : radius x ≤ Sector.R := by
    rw [radius, e]
    exact (h.red_band _).2.le.trans (by norm_num [Sector.R])
  exact h.vi.misses (h.check_iff.mpr ⟨hx, hr⟩) h.beam.outgoing e

lemma lens (hx : Trace s z x) (hr : radius x ≤ R) (hne : x ≠ z.1) :
    Lens (met s.g) (castX z).t (castX z).phase (stamp x) :=
  h.vxx.lens (via_stage.mpr (h.stage_iff.mpr ⟨hx, hr⟩)).through
    (fun e => hne (injective_ofI (hx.unique h.start e)))

/-! ## Closure dichotomy -/

private lemma beyond :
    ∃ T, stamp z.1 < T ∧
      Through (met s.g) X (castX z).t (castX z).phase T ∧
      cut R < lat (atTime (met s.g) (castX z) T) := by
  obtain ⟨t, ht, rt, et⟩ := h.vxx.exit
  have rt' : Through (met s.g) X (castX z).t (castX z).phase t := rt.mono stage_sub
  change lat (atTime (met s.g) (castX z) t) = _ at et
  have c := rising_cross (via_at rt') (diff_lat rt'.finish) (h.base.rising_lat (et ▸ h.cut_mem))
  have ex := rt'.extend (by rw [isOpen_X.interior_eq]; exact rt'.finish)
  obtain ⟨T, hT, Tt, rT⟩ := (c.1.and
    ((eventually_mem_set.mpr self_mem_nhdsWithin).and (ex.filter_mono nhdsWithin_le_nhds))).exists
  exact ⟨T, ht.trans Tt, rT, et ▸ hT⟩

/-- Compact trace alternative. `w` is an arbitrarily small radial enlargement. -/
lemma classify {u : Hy Sky} {x : Hy (V 4)} {w : Hy ℝ}
    (hu : Near (𝓝 z) u) (vu : Ev (Nav φ R s u))
    (hx : Ev (Trace s u x)) (hw : Near (𝓝 R) w) (hr : Ev (radius x ≤ w)) :
    (∃ y, Near (𝓝 y) x ∧ Trace s z y ∧ radius y ≤ R) ∨
    (Near atBot (x 0) ∧ Ev (Check s u x ∧ x 0 ≤ u.t)) := by
  let g := met s.g
  obtain ⟨T, _, rt, lt⟩ := h.beyond
  have cu := hu.map_nhds cont_castX.continuousAt
  have wc := hw.map_nhds ((contDiffAt_cut (k := 0) h.r_pos).continuousAt)
  have xc : Ev (lat (ofI x) ≤ cut w) := by
    have he : SmoothBranching.World.radiusAt (1 / 2) < R :=
      radiusAt_half.trans_le (le_trans (by norm_num) h.lo)
    filter_upwards [hr, (Near.const _).ev_lt hw he] with i hi he
    exact (lat_ofI_le he.le).mpr hi
  have ht : Ev (stamp x ≤ T) := by
    obtain ⟨c, hc, hc'⟩ := exists_between (lt_min h.cut_lt lt)
    have b := cu.prodMk (.const T)
    have a := b.map_nhds (cd_at rt.lives).continuousAt
    have l := a.map_nhds (diff_lat rt.finish).continuousAt
    filter_upwards [wc.ev_lt (.const _) hc, (Near.const _).ev_lt l (lt_min_iff.mp hc').2, hx, xc,
      b.ev (via_near isOpen_X rt)] with i c₁ c₂ xi ri ai
    by_contra! hi
    exact c₂.not_ge (h.no_return ai xi hi.le
      ⟨h.cut_mem.1.trans hc.le, (lt_min_iff.mp hc').1.le⟩ (ri.trans c₁.le))

  by_cases inf : Near atBot (stamp x)
  · right
    have pv : Ev (Check s u x ∧ x 0 ≤ u.t) := by
      obtain ⟨a, ha⟩ := exists_lt (stamp z.1)
      filter_upwards [inf.ev (eventually_le_atBot a),
        (Near.const _).ev_lt (hu.fst.map_nhds cont_stamp.continuousAt) ha,
        vu, hx] with i hi h' v vx
      exact v.past vx (hi.trans h'.le)
    refine ⟨tendsto_atBot.mpr fun a => ?_, pv⟩
    filter_upwards [pv, vu, inf.ev (eventually_le_atBot (qTime a))] with i ix v hi
    have g := v.gap_small (v.gap_past ix.1 ix.2).le
    rw [stamp, inside_place (inside_117 (g.le.trans (by norm_num))), tx_zero] at hi
    exact qTime_strictMono.le_iff_le.mp hi
  left
  obtain ⟨c, hc⟩ : ∃ c, ¬ Ev (stamp x ≤ c) :=
    not_forall.mp fun a => inf (tendsto_atBot.mpr a)
  have he : Ev (stamp x ∈ Icc c T) :=
    ((ev_not.mpr hc).and ht).mono fun h => ⟨le_of_not_ge h.1, h.2⟩
  obtain ⟨t, tb, nt⟩ := isCompact_Icc.exists_near he
  have vt : Through g X (castX z).t (castX z).phase t := by
    rcases le_total t (stamp z.1) with e | e
    · exact (h.vxx.past e).mono stage_sub
    · exact rt.sub (mem_uIcc.mpr (.inl ⟨e, tb.2⟩))
  let y := atTime g (castX z) t
  have ny : Near (𝓝 y) (ofI x) :=
    ((cu.prodMk nt).map_nhds (cd_at vt.lives).continuousAt).congr (hx.mono fun a => at_via a)
  have cy := (ny.map_nhds (diff_lat vt.finish).continuousAt).le wc xc
  have d := h.stage_mem (x := y) ⟨vt.finish, cy⟩
  have tx' : Near (𝓝 (toI y)) x :=
    (ny.map_nhds (contDiffAt_toI d).continuousAt).congr (.of_forall (toI_ofI _))
  refine ⟨_, tx', ?_, (tx'.map_nhds cont_radius.continuousAt).le hw hr⟩
  rw [Trace, ofI_toI d]
  exact via_at vt

end Nav

/-! ## Launch charts -/

structure Spray (φ : Farm) (R : ℝ) (s : Shell) (A : Label → Sky) (l : Label) : Prop extends
    Nav φ R s (A l) where
  strict : radius (A l).1 < φ.rho
  launch : ∀ᶠ l' in 𝓝 l, Nozzle s.i A l'

abbrev cart (s : Shell) (A : Label → Sky) : Label × ℝ → V 4 :=
  impact (met s.g) (castX ∘ A)

variable {A : Label → Sky} {l : Label}

lemma cart_at (hx : Trace s (A l) x) :
    cart s A (l, stamp x) = ofI x := at_via hx

namespace Spray

variable (h : Spray φ R s A l)
include h

lemma nozzle : Nozzle s.i A l := h.launch.self_of_nhds

lemma near : ∀ᶠ l' in 𝓝 l, Spray φ R s A l' := by
  have c := h.nozzle.cd.continuousAt
  filter_upwards [c.eventually (h.toNav.near h.strict), h.launch.eventually_nhds,
    (cont_radius.continuousAt.comp c.fst).eventually (eventually_lt_nhds h.strict)]
    with l' nav nozz lt
  exact ⟨nav, lt, nozz⟩

variable [ChangeAPI]

lemma nozzle_cart : Nozzle (met s.g) (castX ∘ A) l := by
  have hi := inside_117 (h.launch_radius.le.trans (by norm_num))
  have v := h.vx.start.through.lives.start.1
  change Regular (met s.g) (tx (ofI (A l).1 0) (sp (ofI (A l).1))) at v
  rw [tx_sp] at v
  exact h.nozzle.dilate (r := fun y => Real.exp (-(y 0)))
    (atlas_ready (c := .i) v (h.base.face_i (inside_14 hi))).toAt
    (inside_dilation hi) contDiff_ofI.contDiffAt (contDiff_apply ℝ ℝ _).neg.exp.contDiffAt

/-- Nearby launch-impact pairs trace, even if the central one is
right on the cap. -/
lemma cart_near (hx : Trace s (A l) x) :
    ∀ᶠ p in 𝓝 (l, stamp x),
      Trace s (A p.1) (toI (cart s A p)) ∧ ofI (toI (cart s A p)) = cart s A p := by
  have th : Through (met s.g) X ((castX ∘ A) l).t ((castX ∘ A) l).phase (stamp x) := hx.through
  have c : Tendsto (cart s A) (𝓝 (l, stamp x)) (𝓝 (ofI x)) :=
    cart_at hx ▸ (h.nozzle_cart.impact_one th.lives).continuousAt.tendsto
  filter_upwards [h.nozzle_cart.through_near isOpen_X th,
    c.eventually (isOpen_domI.eventually_mem (ofI_mem x))] with p hp hm
  refine ⟨?_, ofI_toI hm⟩
  rw [Trace, ofI_toI hm]
  exact via_at hp

variable [LensAPI]

lemma switch (hx : Trace s (A l) x) (hr : radius x ≤ R) (hne : x ≠ (A l).1) :
    Switch 1 (cart s A) (l, stamp x) :=
  h.nozzle_cart.switch_one hx.through.lives (h.lens hx hr hne)

lemma switch_high {k : ℕ∞ω} (k₁ : 1 ≤ k) (k₂ : k ≤ ∞)
    (hg : ∀ y ∈ Sector.stage R, ContDiffAt ℝ (k + 1) (met s.g) y)
    (hx : Trace s (A l) x) (hr : radius x ≤ R) (hne : x ≠ (A l).1) :
    Switch k (cart s A) (l, stamp x) := by
  have d := via_stage.mpr (h.stage_iff.mpr ⟨hx, hr⟩)
  exact h.nozzle_cart.switch hx.through.lives (h.lens hx hr hne) k₁ k₂
    fun _ ht => hg _ (d.through.mem _ ht)

lemma finite_meet (hx : Trace s (A l) x) (hr : radius x ≤ R) (hne : x ≠ (A l).1)
    {u v : Hy Label} {y : Hy (V 4)}
    (hu : Near (𝓝 l) u) (hv : Near (𝓝 l) v) (hy : Near (𝓝 x) y)
    (u' : Ev (Trace s (A u) y)) (v' : Ev (Trace s (A v) y)) :
    Ev (u = v) := by
  have hs := hy.map_nhds cont_stamp.continuousAt
  filter_upwards [u', v', (h.switch hx hr hne).eq_of_meet
    (hu.prodMk hs).tendsto (hv.prodMk hs).tendsto] with i h₁ h₂ h
  exact congrArg Prod.fst (h ((cart_at h₁).trans (cart_at h₂).symm))

end Spray

/-! ## Single nodes -/

structure Pod (φ : Farm) (R : ℝ) (s : Shell) (j : Node) : Prop extends Nav φ R s j.ray where
  strict : radius j.event < φ.rho
  good : j.Good s.i

/-- Sky launch of a node. -/
abbrev jets (s : Shell) (j : Node) : Label → Sky := j.spot s.i

@[simp] lemma jets_zero (s : Shell) (j : Node) : (jets s j 0).1 = j.event := j.center_zero s.i

namespace Pod

variable [Node.Theory] {j : Node} (h : Pod φ R s j)
include h

lemma spray : Spray φ R s (jets s j) 0 where
  toAtlas := h.toAtlas
  beam := by
    obtain ⟨c, hc, eq⟩ := h.good.spot_zero
    rw [jets, eq]
    exact h.beam.of_dir (dir_smul hc _)
  strict := by rw [jets_zero]; exact h.strict
  launch := nozzle_near h.good

lemma trace_zero : Trace s (jets s j 0) x ↔ Trace s j.ray x := by
  obtain ⟨c, hc, eq⟩ := h.good.spot_zero
  rw [jets, eq]
  change RayOn _ _ _ (_ • c • j.p) _ ↔ _
  rw [smul_comm _ c, rayOn_smul hc]
  exact Iff.rfl

lemma meet [LocalTheory] [LensAPI] [ChangeAPI]
    (hx : Trace s (jets s j 0) x) (hr : radius x ≤ R)
    {u v : Hy Label} {y : Hy (V 4)}
    (hu : Near (𝓝 0) u) (hv : Near (𝓝 0) v) (hy : Near (𝓝 x) y)
    (u' : Ev (Trace s (jets s j u) y)) (v' : Ev (Trace s (jets s j v) y)) :
    Ev (u = v ∨ y = (jets s j u).1) := by
  rcases eq_or_ne x j.event with rfl | hne
  · have ty : Near (𝓝 j.time) (y 0) := hy.apply 0
    have yr := (hy.map_nhds cont_radius.continuousAt).ev_lt (.const Sector.R)
      (h.launch_radius.trans (by norm_num [Sector.R]))
    filter_upwards [u', v', yr, hu.ev h.spray.near, hv.ev h.spray.near,
      (hu.prodMk (hv.prodMk ty)).ev (vertex_meet h.good)] with i h₁ h₂ hr p q meet
    have t := p.check_iff.mpr ⟨h₁, hr.le⟩
    rcases meet ((at_via t).trans (at_via (q.check_iff.mpr ⟨h₂, hr.le⟩)).symm)
      with e | ⟨e, -⟩
    · exact .inl e
    · exact .inr (t.unique p.vi.start e)
  exact (h.spray.finite_meet hx hr (by simpa) hu hv hy u' v').mono fun a => .inl a

end Pod

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Ray
