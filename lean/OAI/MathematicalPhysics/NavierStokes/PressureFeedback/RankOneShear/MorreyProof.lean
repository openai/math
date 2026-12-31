module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RankOneShear.MorreyEstimate
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.NearlyInternalCalculus

import OAI.Analysis.AsymptoticField.StandardScale.Basic
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RankOneShear.TwoModeContraction
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RankOneShear.VelocityPotentialEstimatesAndHeat
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.AdditionalToolsForEstimates


open OAI.Analysis.AsymptoticField.SpatialIntegral OAI.Analysis.AsymptoticField.StandardScale
open OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace PressureFeedback.RankOneShear

open Analysis.AsymptoticField Set Function
open scoped FastCol Matrix Matrix.Norms.Elementwise FastMatrix FastRow

open MovingDomain

section

variable [Scale]

/-! ## Radial difference bound in local RMS -/

section

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀] [Form X] [FiniteDimensional 𝓡 X]

private lemma focus_pair {f g : AsymptoticVector3 → X} (hf : Regular f) (hg : Regular g) (x) :
    NearlyInternal (fun r => pair (focus x r f) g) ∧
    ∀ r, HasDerivAt (fun t => pair (focus x t f) g)
      (pair (fun y => plug y (focus x r (cgrad univ f) y)) g) r := by
  let F r y := br (focus x r f y) (g y)
  have s : Smooth univ (focus x · f) :=
    (Smooth.static lens_regular).smul
      ((Smooth.static hf).pull ((Smooth.const x).add (Smooth.time.smul Smooth.space)))
  have b : Smooth univ F := Bi.br.smooth s (Smooth.static hg)
  have u : UniformSupportOn (uncurry F) univ := by
    obtain ⟨A, h⟩ := lens_support
    refine ⟨A, fun _ _ _ hy => ?_⟩
    simp [F, focus, h _ hy, Bi.br.zero_left]
  refine ⟨NearlyInternalOn.spaceIntegral b.joint.ni u, fun r =>
    (within_spaceIntegral (.of_isOpen isOpen_univ) uniqueDiffOn_univ b.joint u
      (mem_univ r) (fun y => HasDerivAt.hasDerivWithinAt ?_)).hasDerivAt Filter.univ_mem⟩
  have der : HasDerivAt (fun t => focus x t f y) (plug y (focus x r (cgrad univ f) y)) r := by
    unfold focus
    rw [Bi.plug.smul_right, plug_grad, dirDerivWithin, fderivWithin_univ]
    exact ((differentiableOn_univ.mp hf.diff _).hasFDerivAt.comp_hasDerivAt _
      (dc_affine ..)).const_smul _
  exact (Bi.br.swap.clm (g y)).hasFDerivAt.comp_hasDerivAt _ der

omit [Form X] [FiniteDimensional 𝓡 X] in
private lemma focus_regular {f : AsymptoticVector3 → X} (hf : Regular f) (x r) :
    Regular (focus x r f) :=
  lens_regular.smul (hf.after (by fun_prop))

private lemma radius_pair {f g : AsymptoticVector3 → X} (hf : Regular f) (hg : Spaceable g) (x r) :
    |pair (fun y => plug y (focus x r (cgrad univ f) y)) g| ≤
      (2 * ltwo (focus x r (cgrad univ f))) * ltwo g := by
  let k := focus x r (cgrad univ f)
  have df := hf.cgrad uniqueDiffOn_univ
  have sk : Spaceable k := focus_space df.ni
  have sp : Spaceable (fun y => plug y (k y)) :=
    sk.of_support (Bi.plug.reg .id (focus_regular df x r)).ni
      (fun y he => by rw [he, Bi.plug.zero_right])
  refine (pair_cs sp hg).trans (mul_le_mul_of_nonneg_right
    (ltwo_le_mul sp sk (by norm_num) (fun y => ?_)) (ltwo_nn _))
  refine (len_plug ..).trans ?_
  rcases le_total (len y) 2 with hy | hy
  · exact mul_le_mul_of_nonneg_right hy (len_nn _)
  · simp [k, focus, lens_zero hy, len_zero]

/-- Radial comparison of a local RMS of `f` at two scales.
Dualize against the field at the first scale, so we can use
Cauchy's mean value theorem for scalars. The auxiliary
function `p` lets us weight the radial derivative estimate by
an inverse power, integrating right up to the smaller scale. -/
lemma rms_radial {a b : 𝓡} (hab : a ≤ b) {p p' : 𝓡 → 𝓡}
    (hp : NearlyInternalOn p (Icc a b)) (hd : ∀ r ∈ Icc a b, HasDerivAt p (p' r) r ∧ p' r ≠ 0)
    {f : AsymptoticVector3 → X} (hf : Regular f) (x) :
    ∃ r ∈ Icc a b, rms x a f ≼ₐ
      rms x b f + |(p b - p a) / p' r| * rms x r (cgrad univ f) := by
  let g := focus x a f
  obtain ⟨h, e⟩ := focus_pair hf (focus_regular hf x a) x
  rw [← uIcc_of_le hab] at hp hd ⊢
  obtain ⟨r, hr, he⟩ := (h.mono (subset_univ _)).cauchy_mvt hp
    (fun r _ => (e r).hasDerivWithinAt) (fun r hr => (hd r hr).1.hasDerivWithinAt)
  have sg : Spaceable g := focus_space hf.ni
  rw [← ltwo_sq sg] at he
  refine ⟨r, hr, ?_⟩
  unfold rms
  ctrop [pair_cs (focus_space (x := x) (r := b) hf.ni) sg, radius_pair hf sg x r, he, (hd r hr).2,
    lens_pos, ltwo_nn (focus x b f), ltwo_nn (focus x r (cgrad univ f))]

end

/-! ## Homogeneous equation in straightened coordinates -/

section

open Filter Topology

lemma mm_mul (g : QRow) (a b : AsymptoticMatrix3) :
    mm (mm g a) b = mm g (a * b) := by
  funext i
  simp only [mm, plug, Matrix.col_apply, Matrix.mul_apply, Finset.smul_sum, smul_smul,
    Finset.sum_smul, mul_comm (b _ _)]
  rw [Finset.sum_comm]

namespace Lines
variable (c : Lines)

def inv : Field3 := fun s => invFun (c.Z s)
def pull {X : Type} (f : Sheet3 X) : Sheet3 X := fun s x => f s (c.Z s x)
def push {X : Type} (f : Sheet3 X) : Sheet3 X := fun s y => f s (c.inv s y)

/-- Gradient in `Z` coordinates, pulled back. Compare with `grad` by `twist`. -/
def zgrad (u : Sheet3 Quat) : Sheet3 QRow := c.pull (grad (c.push u))
def part (i : Fin 3) (u : Sheet3 Quat) : Sheet3 Quat := fun s x => c.zgrad u s x i

/-- Homogeneous equation in a ball, all through the real slit. -/
structure Homog (x : AsymptoticVector3) (r : 𝓡) (u : Sheet3 Quat) : Prop where
  reg : Smooth slit u
  van : ∀ ⦃s⦄, s ∈ slit → ∀ y, len (y - x) < r → c.op u s y = 0

namespace Good
variable {c : Lines} (h : c.Good)
include h
variable {u : Sheet3 Quat} {s : 𝓡}

lemma inv_Z (hs : s ∈ slit) (x) : c.inv s (c.Z s x) = x :=
  leftInverse_invFun (h.bij hs).1 x

lemma Z_inv (hs : s ∈ slit) (y) : c.Z s (c.inv s y) = y :=
  rightInverse_invFun (h.bij hs).2 y

lemma both_pulls {X : Type} (f : Sheet3 X) (hs : s ∈ slit) :
    c.pull (c.push f) s = f s :=
  funext fun x => congrArg _ (h.inv_Z hs x)

lemma pull (hu : Smooth slit u) : Smooth slit (c.pull u) := hu.pull h.smooth

lemma push (hu : Smooth slit u) : Smooth slit (c.push u) := hu.pull h.inverse

lemma zgrad (hu : Smooth slit u) : Smooth slit (c.zgrad u) := (h.push hu).grad.pull h.smooth

lemma part (hu : Smooth slit u) (i) : Smooth slit (c.part i u) := (Lin.index i).smooth (h.zgrad hu)

lemma grad_pull (hu : Smooth slit u) (hs : s ∈ slit) (x) :
    grad (c.pull u) s x = mm (c.pull (grad u) s x) (c.J s x) := by
  funext i
  rw [mm, Lines.pull, grad, grad, plug_grad]
  exact (((h.smooth.sliceAt hs x).cdat (asymptoticUnitVec i)).after (u s) (hu.sliceAt hs _)).eqn

lemma op_pull (hu : Smooth slit u) (hs : s ∈ slit) (x) :
    c.op (c.pull u) s x = (c.J s x).det • dirac (u s) (c.Z s x) := by
  rw [Lines.op, h.grad_pull hu hs, mm_mul, Lines.B, cof_self, Matrix.mul_adjugate,
    Bi.mm.smul_right, mm_one, Lin.symbol.smul]
  rfl

lemma zgrad_eq (hu : Smooth slit u) (hs : s ∈ slit) (x) :
    grad u s x = mm (c.zgrad u s x) (c.J s x) := by
  have e := h.grad_pull (h.push hu) hs x
  rw [grad, h.both_pulls u hs] at e
  exact e

lemma op_z (hu : Smooth slit u) (hs : s ∈ slit) (x) :
    c.op u s x = (c.J s x).det • dirac (c.push u s) (c.Z s x) := by
  have e := h.op_pull (h.push hu) hs x
  rw [Lines.op, grad, h.both_pulls u hs] at e
  exact e

variable {x : AsymptoticVector3} {R : 𝓡}

lemma local_dirac (hu : c.Homog x R u) (hs : s ∈ slit) {y} (hy : len (y - x) < R) :
    dirac (c.push u s) =ᶠ[𝓝 (c.Z s y)] 0 := by
  have hi : ContinuousAt (c.inv s) (c.Z s y) :=
    (continuousOn_univ.mp (h.inverse.slice hs).ni.continuousOn).continuousAt
  unfold ContinuousAt at hi
  rw [h.inv_Z hs] at hi
  filter_upwards [hi.eventually ((len_center x).continuousAt.eventually (gt_mem_nhds hy))]
    with z hz
  have e := hu.van hs _ hz
  rw [h.op_z hu.reg hs, h.Z_inv hs] at e
  exact (smul_eq_zero.mp e).resolve_left (h.nonsing hs _)

/-- `Z`-derivatives preserve the equation — it's just a Dirac equation
in those coordinates. Allows us to take further derivatives on the
homogeneous part, without spending regularity of the geometry. -/
lemma homog_part (hu : c.Homog x R u) (i) :
    c.Homog x R (c.part i u) := by
  refine ⟨h.part hu.reg i, fun s hs y hy => ?_⟩
  change c.op (c.pull (dx (asymptoticUnitVec i) (c.push u))) s y = _
  have su := h.push hu.reg
  rw [h.op_pull (su.dx _) hs, dx, ← dirDerivWithin_dirac (su.slice hs), dirDerivWithin,
    fderivWithin_univ, (h.local_dirac hu hs hy).fderiv_eq]
  simp

variable (p : Cap) {r : 𝓡}

lemma at_part (hu : Smooth slit u) (i) :
    p.peak x r (c.part i u) ≼ₐ p.peak x r (grad u) :=
  Arch.trans ((ALin.index i).peak p x r (h.zgrad hu))
    (h.twist p x r (h.zgrad hu) (fun _ hs => h.zgrad_eq hu hs)).1

lemma by_part (hu : Smooth slit u) {A} (ha : ∀ i, p.peak x r (c.part i u) ≼ₐ A) :
    p.peak x r (grad u) ≼ₐ A :=
  Arch.trans (h.twist p x r (h.zgrad hu) (fun _ hs => h.zgrad_eq hu hs)).2
    (p.arch_pi_peak x r (h.zgrad hu) ha)

lemma interior_half (hu : c.Homog x R u) (hr : 0 < r) (hR : r ≤ R) :
    p.peak x (r / 2) (grad u) ≼ₐ p.peak x r u / r := by
  have e := h.interior p x hu.reg (half_pos hr)
  have d : 2 * (r / 2) = r := mul_div_cancel₀ _ two_ne_zero
  rw [p.peak_local_zero (h.op hu.reg) (half_pos hr) (fun _ hs y hy =>
    hu.van hs y (hy.trans_le (d.trans_le hR))), d, zero_add] at e
  ctrop [e]

end Good
end Lines

end

/-! ## Two-radii estimate: homogeneous part -/

section

namespace Cap
variable (p : Cap) {x : AsymptoticVector3} {u : Sheet3 Quat} {a b A : 𝓡}

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀] [Form X] [FiniteDimensional 𝓡 X]

lemma volume {f : Sheet3 X} (hf : Smooth slit f) (ha : 0 < a) (hab : a ≤ b) :
    p.peak x a f ≼ₐ csqrt ((b / a) ^ 3) * p.peak x b f := by
  ctrop [ha, hab, lens_pos, p.peak_inner (x := x) hf ha hab, p.peak_nn x a f]

/-- Radial MVT allowing estimates restricted to half the outer radius,
since volume comparison handles radii above that. -/
lemma radial_test (hu : Smooth slit u) (ha : 0 < a) (hab : a ≤ b) {g g' : 𝓡 → 𝓡}
    (hg : NearlyInternalOn g (Ioi 0)) (hd : ∀ r, 0 < r → HasDerivAt g (g' r) r ∧ g' r ≠ 0)
    (he : p.peak x b u ≼ₐ A)
    (h : ∀ r, a ≤ r → r ≤ b / 2 →
      ((g (b / 2) - g a) / g' r) * p.peak x r (grad u) ≼ₐ A) :
    p.peak x a u ≼ₐ A := by
  have hb := ha.trans_le hab
  have adj t (l : b / 2 ≤ t) (s : t ≤ b) : p.peak x t u ≼ₐ A := by
    ctrop [hb, l, he, p.volume (x := x) hu ((half_pos hb).trans_le l) s]
  rcases le_total (b / 2) a with l | l
  · exact adj a l hab
  obtain ⟨k, hk, e⟩ := p.peak_mode x a hu
  rw [e]
  obtain ⟨r, hr, w⟩ := rms_radial l (hg.mono (fun _ hi => ha.trans_le hi.1))
    (fun _ hi => hd _ (ha.trans_le hi.1)) (p.profile_regular hu.joint k) x
  rw [← p.profile_grad hu] at w
  ctrop [w, rms_nn x (b / 2) (p.profile u k), rms_nn x r (p.profile (grad u) k), h r hr.1 hr.2,
    p.le_peak x (b / 2) hu hk, p.le_peak x r hu.grad hk, adj _ le_rfl (half_le_self hb.le)]

end Cap

namespace Lines.Good
variable {c : Lines} (h : c.Good) (p : Cap) {x : AsymptoticVector3} {R a b : 𝓡} {f : Sheet3 Quat}
include h
local notation "H" => p.peak x

/-- Half-power loss, using one interior estimate, volume scaling,
and radial integration. -/
lemma mild (hf : c.Homog x R f) (ha : 0 < a) (hab : a ≤ b) (hR : b ≤ R) :
    H a f ≼ₐ csqrt (b / a) * H b f := by
  have hb := ha.trans_le hab
  refine p.radial_test hf.reg ha hab (g' := fun r => -(2 * csqrt r)⁻¹ / csqrt r ^ 2)
    ((ni_csqrt.mono (subset_univ _)).inv fun _ hr => (csqrt_pos.mpr hr).ne')
    (fun _ hr => ⟨(hasDerivAt_csqrt hr).inv (csqrt_pos.mpr hr).ne', by ctrop [hr]⟩)
    (by ctrop [ha, hab]) fun r lo hi => ?_
  have hr := ha.trans_le lo
  ctrop [ha, hb, hr, hab, p.volume (x := x) hf.reg.grad hr hi, h.interior_half p hf hb hR]

/-- Apply mild decay to Z-derivatives and integrate back once more. -/
lemma steady (hf : c.Homog x R f) (ha : 0 < a) (hab : a ≤ R) :
    H a f ≼ₐ H R f := by
  have hb := ha.trans_le hab
  refine p.radial_test hf.reg ha hab (g' := fun r => (2 * csqrt r)⁻¹)
    (ni_csqrt.mono (subset_univ _))
    (fun _ hr => ⟨hasDerivAt_csqrt hr, by ctrop [hr]⟩) (Arch.refl _) fun r lo hi => ?_
  have hr := ha.trans_le lo
  have g : H r (grad f) ≼ₐ H R f / csqrt (r * R) := by
    refine h.by_part p hf.reg (fun i => ?_)
    have m := h.mild p (h.homog_part hf i) hr hi (half_le_self hb.le)
    ctrop [hr, hb, m, h.at_part (x := x) (r := R / 2) p hf.reg i, h.interior_half p hf hb le_rfl]
  ctrop [ha, hb, hr, hab, g]

lemma steady_grad (hf : c.Homog x R f) (ha : 0 < a) (hab : a ≤ R) :
    H a (grad f) ≼ₐ H R (grad f) :=
  h.by_part p hf.reg fun i => Arch.trans
    (h.steady p (h.homog_part hf i) ha hab)
    (h.at_part p hf.reg i)

end Lines.Good

end

/-! ## Decaying particular solution -/

section

variable [NearlyInternal.ColKernelTheory] {R : ℝ}

/-- Solve in straight coordinates with quadratic decay. -/
private lemma solve {f : Sheet3 Quat} (hf : Smooth slit f) (hc : Home slit R f) (hr : 0 < R) :
    ∃ w, Smooth slit w ∧ (∀ s ∈ slit, ∀ x, dirac (w s) x = f s x) ∧
      ∀ s ∈ slit, ∀ A, (∀ y, ‖f s y‖ ≤ A) → ∀ x, R < ‖x‖ → ‖w s x‖ ≤ R ^ 3 * A / ‖x‖ ^ 2 := by
  let tail (w : Sheet3 Quat) := ∀ s ∈ slit, ∀ A, (∀ y, ‖f s y‖ ≤ A) →
    ∀ x, R < ‖x‖ → ‖w s x‖ ≤ R ^ 3 * A / ‖x‖ ^ 2
  refine resolve_id (fun L : Quat →L[𝓡] Quat => ∃ w, Smooth slit w ∧
    (∀ s ∈ slit, ∀ x, dirac (w s) x = L (f s x)) ∧ tail w) ?_ ?_
  · intro v hv l h
    have hl := Lin.of_clm h
    let g s x := l (f s x)
    let V (a : 𝓡) := a • v
    have hV : Lin V := Bi.smul.swap.fix hv
    have sg := hl.smooth hf
    have cg := hl.home hc
    let u s x := hV.clm (NearlyInternal.cNewton (g s) x)
    have sn := sg.op (cg.through isOpen_slit) NearlyInternal.cNewton_op
    have su : Smooth slit u := hV.smooth sn
    refine ⟨fun s => dirac (u s), Lin.symbol.smooth su.grad, fun s hs x => ?_,
      fun s hs A ha x hx => (Lin.symbol.bound _).trans ?_⟩
    · rw [dirac_square (su.slice hs), Pi.neg_apply]
      unfold u g
      rw [(sn.sliceAt hs x).clap_clm hV.clm,
        NearlyInternal.clap_cNewton (sg.slice hs) (cg.compact hs), Pi.neg_apply, map_neg, neg_neg]
      rfl
    · have : 0 ≤ A := (norm_nonneg _).trans (ha 0)
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun i => ?_)
      unfold cgrad u g
      rw [(sn.sliceAt hs x).cdr.dirDerivWithin_clm hV.clm,
        NearlyInternal.dirDerivWithin_cNewton (sg.slice hs) (cg.compact hs),
        ← dist_zero_right x]
      exact (hV.bound _).trans (NearlyInternal.cPDNewton_decay (sg.slice hs) hr (cg.ball hs)
        (fun y => (hl.bound _).trans (ha y)) (by rwa [dist_zero_right]) i)
  · rintro _ _ ⟨u, su, eu, tu⟩ ⟨v, sv, ev, tv⟩
    refine ⟨u + v, su.add sv, fun s hs x => ?_, fun s hs A ha x hx => ?_⟩
    · exact (congrArg symbol ((su.sliceAt hs x).cgrad_add (sv.sliceAt hs x))).trans
        ((Lin.symbol.add ..).trans (congrArg₂ (· + ·) (eu s hs x) (ev s hs x)))
    · simp only [Pi.add_apply]
      trop [tu s hs A ha x hx, tv s hs A ha x hx]

/-- Particular solution for a compact source, with decay on modes.
No uniformity required in the decay constant. -/
lemma Lines.Good.particular {c : Lines} (h : c.Good) (p : Cap)
    {f : Sheet3 Quat} (hf : Smooth slit f) (hc : Home slit R f) :
    ∃ w, Smooth slit w ∧ EqOn (c.op w) f slit ∧
      ∃ C : ℝ, 0 < C ∧ ∀ k x, C < ‖x‖ → ‖p.profile w k x‖ ≤ C / ‖x‖ ^ 2 := by
  let d s x := (c.J s x).det⁻¹
  let g := c.push (fun s x => d s x • f s x)
  have sd : Smooth slit d :=
    Smooth.of_regularOn isOpen_slit (h.J.joint.det.inv (fun _ hx => h.nonsing hx.1 _))
  have sg : Smooth slit g := h.push (sd.smul hf)
  obtain ⟨B, hb⟩ := h.drift
  let D := max 1 (max B R)
  have hd : 0 < D := lt_max_of_lt_left zero_lt_one
  have drift s hs x : ‖c.Z s x - x‖ ≤ D :=
    (hb s hs x).trans (le_max_of_le_right (le_max_left ..))
  have cg : Home slit D g := by
    intro s hs y hy
    obtain ⟨x, rfl⟩ := (h.bij hs).2 y
    have e : D < ‖x‖ := by trop [hd, hy, drift s hs x]
    have e : R < ‖x‖ := lt_of_le_of_lt (le_max_of_le_right (le_max_right ..)) e
    simp only [g, Lines.push, h.inv_Z hs, hc hs e, smul_zero]
  obtain ⟨w, sw, eqn, decay⟩ := solve sg cg hd
  refine ⟨_, h.pull sw, fun s hs => funext (fun x => ?_), ?_⟩
  · rw [h.op_pull sw hs, eqn s hs]
    simp only [g, Lines.push, d, h.inv_Z hs, smul_inv_smul₀ (h.nonsing hs x)]
  obtain ⟨A, ha, bd⟩ := p.tube sg.joint D
  refine ⟨max D (p.limit * (D ^ 3 * A)), lt_max_of_lt_left hd, fun k x hx => ?_⟩
  apply (p.mode_norm k ((h.pull sw).timeReg x) (A := D ^ 3 * A / ‖x‖ ^ 2) ?_).trans
  · rw [← mul_div_assoc]
    gcongr
    exact le_max_of_le_right (mul_le_mul_of_nonneg_right (p.limit_cost k) (by positivity))
  · intro s hs
    have hs' := p.ellipse.sub hs
    have xfar := (le_max_left ..).trans_lt hx
    have e : ‖c.Z s x‖ = ‖x‖ := by trop [xfar, hd, drift _ hs' x]
    rw [← e]
    refine decay _ hs' _ (fun y => ?_) _ (e.symm ▸ xfar)
    rcases le_or_gt ‖y‖ D with hy | hy
    · exact bd s hs y hy
    · rwa [cg hs' hy, norm_zero]

end

/-! ## Two-radii estimate: general case -/

namespace Cap
variable (p : Cap) {x : AsymptoticVector3} {R : 𝓡} {f : Sheet3 Quat}

/-- Mask the source at radius R and enlarge far out past it. -/
lemma wide (hf : Smooth slit f) (hR : 0 < R) {T} (hT : 2 * R ≤ T) :
    bulk T * p.peak x T (fun s => crop x R (f s)) ≤ bulk R * p.peak x R f := by
  have ht : 0 < T := by linarith only [hR, hT]
  have s : Smooth slit (fun u => crop x R (f u)) :=
    (Smooth.static (mask_regular x R)).smul hf
  obtain ⟨k, hk, e⟩ := p.peak_mode x T s
  apply le_trans _ (mul_le_mul_of_nonneg_left (p.le_peak x R hf hk) (bulk_pos hR).le)
  rw [e, ← crop_ltwo x ht (p.profile_regular s.joint k).ni,
    ← crop_ltwo x hR (p.profile_regular hf.joint k).ni]
  refine le_of_eq (congrArg ltwo (funext (fun y => ?_)))
  unfold crop
  rw [Bi.smul.swap.profile p hf]
  rcases le_total (len (y - x)) (2 * R) with hy | hy
  · rw [mask_one ht (hy.trans hT), one_smul]
  · rw [mask_zero hR hy, zero_smul, smul_zero]

end Cap

/-- On a sufficiently distant shell, the tail of the solution controls the cutoff error. -/
private lemma far {p : Cap} {w : Sheet3 Quat} (hw : Smooth slit w)
    {C : ℝ} (hC : 0 < C)
    (hd : ∀ k y, C < ‖y‖ → ‖p.profile w k y‖ ≤ C / ‖y‖ ^ 2)
    {x : AsymptoticVector3} {T : 𝓡} (ht : 0 < T) (hf : max C ‖x‖ < ‖T‖) (k) :
    toll x T (p.profile w k) ≼ₐ T⁻¹ / T := by
  refine toll_shell (p.profile_regular hw.joint k) ht (fun y hy _ => ?_)
  have ey : C < ‖y‖ := by ctrop (mode := fine) [ht, hf, hC, hy, norm_len (y - x)]
  ctrop (mode := fine) [ht, hf, hC, hy, norm_len (y - x), hd k y ey, norm_len (p.profile w k y)]

namespace Lines.Good
variable {c : Lines} (h : c.Good) (p : Cap) (x : AsymptoticVector3) {r R : 𝓡}
include h
local notation "H" => p.peak x

/-- L² bound (global in radius) on the gradient of the particular solution.
Apply interior Hodge at arbitrarily large radius; after multiplying by the
volume factor, we can make the cutoff cost negligible. -/
private lemma energy {f w : Sheet3 Quat} (hf : Smooth slit f)
    (hw : Smooth slit w) (eqn : EqOn (c.op w) (fun s => crop x R (f s)) slit)
    {C} (hC : 0 < C) (hd : ∀ k y, C < ‖y‖ → ‖p.profile w k y‖ ≤ C / ‖y‖ ^ 2)
    (hR : 0 < R) (hr : 0 < r) :
    H r (grad w) ≼ₐ csqrt ((R / r) ^ 3) * H R f := by
  by_contra hn
  have nz : H r (grad w) ≠ 0 := by ctrop [hn]
  let a := (r ^ 3 * (H r (grad w)) ^ 2)⁻¹
  obtain ⟨T, h₁, h₂⟩ := ((Filter.eventually_gt_atTop (max (2 * R) r)).and
    (eventually_lt_norm (max (max C ‖x‖) ‖a‖))).exists
  obtain ⟨l, u⟩ := max_lt_iff.mp h₁
  obtain ⟨m, n⟩ := max_lt_iff.mp h₂
  have ht : 0 < T := by linarith only [hR, l]
  have tiny : a ≺ₐ T := by ctrop (mode := fine) [n]
  obtain ⟨k, -, e⟩ := h.hodge_peak p x hw ht
  have wide : bulk T * H T (c.op w) ≤ bulk R * H R f :=
    p.peak_congr x T eqn ▸ p.wide hf hR l.le
  have v := p.volume (x := x) hw.grad hr u.le
  unfold a at tiny
  ctrop [tiny, nz, ht, hr, hR, v, wide, lens_pos, p.peak_nn x T (c.op w),
    e, far hw hC hd ht m k, hn]

/-- Inhomogeneous two radii estimate. Subtract the particular solution. -/
lemma radii [NearlyInternal.ColKernelTheory] {u : Sheet3 Quat} (hu : Smooth slit u)
    (hr : 0 < r) (hs : r ≤ R) :
    H r (grad u) ≼ₐ H R (grad u) + csqrt ((R / r) ^ 3) * H R (c.op u) := by
  have hR : 0 < R := hr.trans_le hs
  obtain ⟨B, hc⟩ := mask_support x hR
  have sf : Smooth slit (fun s => crop x R (c.op u s)) :=
    (Smooth.static (mask_regular x R)).smul (h.op hu)
  have cf : Home slit B (fun s => crop x R (c.op u s)) :=
    fun _ _ _ hy => by simp only [crop, hc _ hy, zero_smul]
  obtain ⟨w, hw, eqn, _, hC, hd⟩ := h.particular p sf cf
  let v := u - w
  have dg : EqOn (grad v) (grad u - grad w) slit :=
    fun _ ht => funext fun y => (hu.sliceAt ht y).cgrad_sub (hw.sliceAt ht y)
  have harm : c.Homog x R v := by
    refine ⟨hu.sub hw, fun t ht y hy => ?_⟩
    rw [Lines.op, dg ht]
    simp only [Pi.sub_apply, Bi.mm.sub_left, Lin.symbol.sub]
    change c.op u t y - c.op w t y = _
    simp only [eqn ht, crop, mask_one hR hy.le, one_smul, sub_self]
  have l : H r (grad u) ≤ H r (grad v) + H r (grad w) := by
    rw [p.peak_congr x r dg]
    simpa using p.peak_add x r (hu.grad.sub hw.grad) hw.grad
  have b : H R (grad v) ≤ H R (grad u) + H R (grad w) := by
    rw [p.peak_congr x R dg]
    exact p.peak_sub x R hu.grad hw.grad
  have small := h.energy p x (h.op hu) hw eqn hC hd hR hr
  have large := h.energy p x (h.op hu) hw eqn hC hd hR hR
  ctrop [l, b, small, large, h.steady_grad p harm hr hs,
    p.peak_nn x r (grad u), p.peak_nn x R (grad v), p.peak_nn x R (grad u),
    p.peak_nn x R (c.op u), hr, hs, hR]

end Lines.Good

end

/-! ## Morrey argument -/

section
variable [Scale]

open Filter Topology
variable {p : Cap} {x : AsymptoticVector3} {r : 𝓡} {b : ℝ}

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀] [Form X] [FiniteDimensional 𝓡 X]

namespace Cap
variable {f : Sheet3 X}

/-- Positive-radius peaks detect the price. -/
lemma detect (hf : Smooth slit f)
    (h : ∀ x r, 0 < r → ‖p.peak x r f‖ ≤ b) : Paid p .weak f b := by
  refine ⟨hf, fun x => ⟨hf.timeReg x, fun k hk => ?_⟩⟩
  rw [Grade.toll, one_mul]
  change ‖p.profile f k x‖ ≤ b
  have nr : NearlyInternal (fun r => rms x r (p.profile f k)) :=
    rms_ni NearlyInternalOn.id ((p.profile_regular hf.joint k).ni.after NearlyInternalOn.id.snd) x
  rw [← norm_len, ← rms_zero_radius]
  apply le_of_tendsto ((continuousOn_univ.mp nr.continuousOn).norm.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi 0)))
  exact eventually_mem_nhdsWithin.mono fun r hr =>
    (norm_mono (rms_nn ..) (p.le_peak x r hf hk)).trans (h x r hr)

lemma tiny_power {a b : 𝓡} (h : a ≺ₐ b) {d : ℝ} (hd : 0 < d) :
    crpow a d ≺ₐ crpow b d := by
  intro hn
  obtain ⟨C, e⟩ := arch_iff_le_fixed_mul.mp hn
  have e' := crpow_le_crpow (abs_nonneg _) e (inv_pos.mpr hd).le
  rw [mul_crpow, abs_crpow, abs_crpow, crpow_fixed, ← crpow_mul, ← crpow_mul,
    mul_inv_cancel₀ hd.ne', crpow_one, crpow_one] at e'
  exact h (arch_iff_le_fixed_mul.mpr ⟨_, e'⟩)

omit [Scale] in
lemma small_power {L T b A : ℝ} (hl : 0 < L) (ht : 0 < T) (ha : b < A) :
    ∃ d : ℝ, 0 < d ∧ T ^ d * b < L ^ d * A := by
  have c {t : ℝ} (h : 0 < t) (z) : ContinuousAt (fun d : ℝ => t ^ d * z) 0 :=
    ((Real.continuous_const_rpow h.ne').mul continuous_const).continuousAt
  have h := (c ht b).eventually_lt (c hl A) (by simpa)
  exact ((eventually_mem_nhdsWithin (s := Ioi 0)).and (h.filter_mono nhdsWithin_le_nhds)).exists

/-- A bad peak whose larger scales are controlled and eventually smaller. -/
lemma select {l T : 𝓡} (hf : Smooth slit f) (hl : 0 < l) (ht : l ≤ T)
    (hb : 0 ≤ b) (ha : b < ‖p.peak x l f‖) :
    ∃ r ∈ Icc l T, b < ‖p.peak x r f‖ ∧ ∀ t ∈ Icc r T,
      p.peak x t f ≤ p.peak x r f ∧ (r ≺ₐ t → p.peak x t f ≺ₐ p.peak x r f) := by
  obtain ⟨d, hd, e⟩ := small_power (norm_pos_iff.mpr hl.ne')
    (norm_pos_iff.mpr (hl.trans_le ht).ne') ha
  obtain ⟨r, hr, mx⟩ := p.peak_max x hf ht (ni_crpow hd.le) (fun _ => crpow_nonneg ..)
  have hp := hl.trans_le hr.1
  have high : b < ‖p.peak x r f‖ := by
    have he := norm_mono (mul_nonneg (crpow_nonneg ..) (p.peak_nn ..))
      (mx l (left_mem_Icc.mpr ht))
    rw [norm_mul, norm_mul, norm_crpow, norm_crpow] at he
    by_contra! hn
    exact (e.trans_le he).not_ge (mul_le_mul
      (Real.rpow_le_rpow (norm_nonneg _) (norm_mono hp.le hr.2) hd.le)
      hn (norm_nonneg _) (by positivity))
  have nz := norm_pos_iff.mp (hb.trans_lt high)
  refine ⟨r, hr, high, fun t h => ?_⟩
  have m := mx t ⟨hr.1.trans h.1, h.2⟩
  constructor
  · rw [← mul_le_mul_iff_right₀ (crpow_pos hp.ne' d)]
    exact (mul_le_mul_of_nonneg_right (crpow_le_crpow hp.le h.1 hd.le) (p.peak_nn ..)).trans m
  · intro v
    ctrop [m, tiny_power v hd, nz, p.peak_nn x t f, crpow_nonneg t d]

/-- Downward closed range of Archimedean costs: produces a Ready test. -/
def ideal (p : Cap) (b : ℝ) (x : AsymptoticVector3) (r : 𝓡) (P : 𝓡 → Prop)
    (small : ∀ a, ‖a‖ ≤ b → P a) (down : ∀ a z, a ≼ₐ z → P z → P a)
    (add : ∀ a z, P a → P z → P (a + z)) : Ready p b where
  has f := Smooth slit f ∧ P (p.peak x r f)
  paid hf := ⟨hf.smooth, small _ (p.paid_peak x r hf)⟩
  add hf hg := ⟨hf.1.add hg.1,
    down _ _ (Arch.of_le (p.peak_nn ..) (p.peak_add x r hf.1 hg.1)) (add _ _ hf.2 hg.2)⟩
  time hf := ⟨Smooth.time.smul hf.1, down _ _ (p.arch_time x r hf.1) hf.2⟩
  static h ha hb hf := ⟨h.toBi.smooth (.static ha) hf.1,
    down _ _ (h.swap.peak p x r hf.1 ha hb) hf.2⟩

def big (p : Cap) (x : AsymptoticVector3) (r : 𝓡) {A : 𝓡} (ha : b < ‖A‖) :=
  p.ideal b x r (· ≼ₐ A) (fun _ h => Arch.of_norm_lt (h.trans_lt ha))
    (fun _ _ => Arch.trans) (fun _ _ => Arch.add)

def little (p : Cap) (x : AsymptoticVector3) (r : 𝓡) {A : 𝓡} (ha : b < ‖A‖) :=
  p.ideal b x r (· ≺ₐ A) (fun _ h k => (h.trans_lt ha).not_ge (Arch.norm_le k))
    (fun _ _ h k e => k (Arch.trans e h)) (fun _ _ h k => by ctrop [h, k])

/-- Real cost tames low modes; slope controls high modes. -/
lemma tail_small (hf : Smooth slit f) (hs : Small slit f b) {A : 𝓡} (ha : b < ‖A‖)
    (h : p.peak x r (dt f) ≼ₐ A) :
    p.peak x r f ≺ₐ A := by
  have hb := (norm_nonneg _).trans (hs zero_mem_slit 0)
  obtain ⟨k, hk, e⟩ := p.peak_mode x r hf
  rw [e]
  by_cases hl : k ≼ₐ 1
  · obtain ⟨C, low⟩ := arch_iff_le_fixed_mul.mp hl
    have w := p.low (show |k| ≤ fixed C by simpa using low)
    have cost := rms_cost (x := x) (r := r) (p.profile_regular hf.joint k).ni (A := b)
      (fun _ _ => (p.mode_norm k (hf.timeReg _) (fun _ h => hs (p.ellipse.sub h) _)).trans
        (mul_le_of_le_one_left hb w))
    exact fun hn => (cost.trans_lt ha).not_ge (Arch.norm_le hn)
  · ctrop [hl, h, norm_pos_iff.mp (hb.trans_lt ha), p.slope_rms x r hf hk,
      rms_nn x r (p.profile f k)]

end Cap

namespace Coupled
variable {c : Lines} {u : Sheet3 Quat} {f : Sheet3 X}
variable (h : Coupled c p u f b)
include h
local notation "H" => p.peak x
local notation "G" => grad u

lemma nonneg : 0 ≤ b := (norm_nonneg _).trans (h.real zero_mem_slit 0)

/-- At a given radius, if the gradient fits some cost above the noise,
the state is negligible against that cost (and therefore the source too). -/
lemma tiny {A : 𝓡} (ha : b < ‖A‖) (hg : H r G ≼ₐ A) :
    H r f ≺ₐ A := by
  intro hn
  have hf := ha.trans_le (Arch.norm_le hn)
  have d := (h.controls (p.big x r hf) ⟨h.state, Arch.refl _⟩).2 ⟨h.pot.grad, Arch.trans hg hn⟩
  exact Cap.tail_small h.state h.real hf d.2 (Arch.refl _)

lemma tiny_op {A : 𝓡} (ha : b < ‖A‖) (hg : H r G ≼ₐ A) :
    H r (c.op u) ≺ₐ A :=
  (h.controls (p.little x r ha) ⟨h.state, h.tiny ha hg⟩).1.2

lemma recover (hg : Paid p .weak G b) : Paid p .strong f b := by
  apply Paid.of_dt (d := Grade.weak) h.state h.real
  refine (h.controls (Ready.price p b) (Cap.detect h.state ?_)).2 hg
  intro x r _
  by_contra! hn
  exact h.tiny hn (Arch.of_norm_lt ((p.paid_peak x r hg).trans_lt hn)) (Arch.refl _)

variable [NearlyInternal.ColKernelTheory] (hc : c.Good)
include hc

/-- Move to a much larger radius, still paying the loss on the source.
The two-radii estimate forbids the peak dropping on all such radii. -/
lemma no_drop {T} (hr : 0 < r) (ht : r ≤ T) (hinf : r ≺ₐ T)
    (ha : b < ‖H r G‖)
    (dec : ∀ t ∈ Icc r T, H t G ≤ H r G ∧ (r ≺ₐ t → H t G ≺ₐ H r G)) :
    False := by
  have hp : 0 < H r G :=
    (p.peak_nn ..).lt_of_ne (norm_pos_iff.mp (h.nonneg.trans_lt ha)).symm
  obtain ⟨m, hm, mx⟩ := p.peak_max x (hc.op h.pot) ht
    (NearlyInternalOn.const 1) (fun _ => zero_le_one)
  have sm : H m (c.op u) ≺ₐ H r G :=
    h.tiny_op ha (Arch.of_le (p.peak_nn ..) (dec m hm).1)
  have nn := p.peak_nn x m (c.op u)
  have pos := hr.trans_le ht
  let d := r / T + H m (c.op u) / H r G
  let t := r / csqrt d
  have nd := add_pos_of_pos_of_nonneg (div_pos hr pos) (div_nonneg nn hp.le)
  have lo : r ≺ₐ t := by ctrop [nd, hp, hr, pos, hinf, sm]
  have tp := div_pos hr (csqrt_pos.mpr nd)
  have ok : t ∈ Icc r T :=
    ⟨by ctrop [lo, tp], by ctrop [hr, pos, hinf, nd, hp, nn]⟩
  have small : csqrt ((t / r) ^ 3) * H t (c.op u) ≺ₐ H r G := by
    ctrop [mx t ok, p.peak_nn x t (c.op u), hr, pos, hp, nn, sm, nd]
  have radii := hc.radii p x h.pot hr ok.1
  exact (show H t G + csqrt ((t / r) ^ 3) * H t (c.op u) ≺ₐ H r G by
    ctrop [small, (dec t ok).2 lo]) radii

/-- Apply `no_drop` at radius selected from any putative bad peak.
Take the upper scale `T` large so that the interior error cost even
without tail bounds is negligible there. -/
lemma bound (hr : 0 < r) : ‖H r G‖ ≤ b := by
  by_contra! hn
  obtain ⟨D, hd, hd'⟩ := exists_between hn
  have dp := h.nonneg.trans_lt hd
  obtain ⟨C, cu⟩ := h.bounded
  obtain ⟨T, ht, high⟩ := ((eventually_ge_atTop r).and
    (eventually_lt_norm ((p.limit * C) / D))).exists
  obtain ⟨t, ok, peak, dec⟩ := Cap.select h.pot.grad hr ht dp.le hd'
  have tp := hr.trans_le ok.1
  have big := hd.trans peak
  refine h.no_drop hc tp ok.2 ?_ big dec
  intro near
  have op := h.tiny_op big (Arch.refl _)
  have cost : ‖H (2 * t) u / t‖ < ‖H t G‖ := by
    rw [norm_div]
    have paid := Paid.of_size h.pot cu p
    trop [dp, paid.nonneg, high, Arch.norm_le near, peak, p.paid_peak x (2 * t) paid]
  have tiny_u : H (2 * t) u / t ≺ₐ H t G := fun he => cost.not_ge (Arch.norm_le he)
  exact (show _ ≺ₐ H t G by ctrop [op, tiny_u]) (hc.interior p x h.pot tp)

public theorem estimate : Paid p .weak (grad u) b ∧ Paid p .strong f b := by
  have g := Cap.detect h.pot.grad (fun _ _ hr => h.bound hc hr)
  exact ⟨g, h.recover g⟩

end Coupled

end

end PressureFeedback.RankOneShear

end

end OAI.MathematicalPhysics.NavierStokes
