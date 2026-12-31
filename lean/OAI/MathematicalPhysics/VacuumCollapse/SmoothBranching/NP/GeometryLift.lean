module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Leg.GeometryThread
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.WeightCalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TacticTangent
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DecArith
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# The stationary end: marking and estimates

Use the explicit double null form in the y chart; the marked time is retarded
time (negative in this end). To calculate the shear at a cut, thicken it along
the *other* null sheet, ruled by the transverse vectors. Its induced tensor is a
multiple of the angular metric, so the Koszul formula gives pure-trace immediately.

At small scale d, the fields are profiles smooth even through zero mass
if we adjoin an entropy parameter. By canonical naturality the boosted
connection and tractor are just canonical constructions on this profile.
At zero parameter they agree with the flat models; all derivatives of the
difference are then small as d tends to zero, with room in the power.

Assemble the Rig.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP

set_option autoImplicit false
noncomputable section

section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix DecArith RealArith SmoothAt TangentTactic

open _root_.Set _root_.Filter Coord
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

set_option genSizeOf false
set_option genInjectivity false

namespace Leg

open End
variable {p : V 4}

/-! ## A null sheet lemma

Abstract the calculation of shear. A sheet is parametrized by `f` on
a domain in spacetime, where the spatial variables encode angles,
and time `p 0` is the ruling parameter. We allow a degenerate induced
tensor, in particular one pulled back from an angular metric times a
scalar. Then the shape form in normal `pd 0 f p` is also such a multiple.
It computes the cut shape form whenever `f` restricts to the cut;
passing between coordinate derivatives and `da` is harmless because
the extra first-order terms pair to zero with the normal. -/

lemma cd_θ (hp : sp p ≠ 0) : ContDiffAt ℝ ∞ θ p :=
  (contDiffAt_dir hp).comp p contDiff_sp.contDiffAt

lemma time_θ (hp : sp p ≠ 0) : pd 0 θ p = 0 := by
  unfold θ
  tangent_deriv
  · rw [sp_single_zero, map_zero]
  · exact (contDiffAt_dir (k := 1) hp).differentiableAt_one

lemma cross_θ (hp : sp p ≠ 0) (i : Fin 4) : pd 0 (pd i θ) p = 0 := by
  have e : pd 0 θ =ᶠ[𝓝 p] fun _ => 0 :=
    (continuous_sp.continuousAt.eventually_ne hp).mono (fun _ => time_θ)
  rw [pd_comm ((cd_θ hp).of_le (by decide)), e.pd_eq, pd_const]

def screen (g : V 4 → Mat 4 4) (f : V 4 → V 4) (D : V 4 → ℝ) (p : V 4) : Prop :=
  ∀ u v, bil (g (f p)) (fderiv ℝ f p u) (fderiv ℝ f p v) =
    D p * (fderiv ℝ θ p u ⬝ᵥ fderiv ℝ θ p v)

structure Sheet (g : V 4 → Mat 4 4) (f : V 4 → V 4) (D : V 4 → ℝ) (p : V 4) : Prop where
  cyl : rad (sp p) = 1
  metric : IsMetricAt 1 g (f p)
  cd : ContDiffAt ℝ ∞ f p
  diff : DifferentiableAt ℝ D p
  near : ∀ᶠ x in 𝓝 p, screen g f D x

section Sheet

variable {g : V 4 → Mat 4 4} {f : V 4 → V 4} {D : V 4 → ℝ}

def qpair (g : V 4 → Mat 4 4) (f : V 4 → V 4) (i j : Fin 4) (p : V 4) :=
  bil (g (f p)) (pd i f p) (pd j f p)

lemma screen.normal (h : screen g f D p) (hp : sp p ≠ 0) (v) :
    bil (g (f p)) (pd 0 f p) (fderiv ℝ f p v) = 0 := by
  rw [pd, h]
  change _ * (pd 0 θ p ⬝ᵥ _) = 0
  rw [time_θ hp, zero_dotProduct, mul_zero]

namespace Sheet
variable (h : Sheet g f D p)
include h

lemma point : screen g f D p := h.near.self_of_nhds

lemma ne : sp p ≠ 0 := rad_pos_iff.mp (h.cyl.symm ▸ zero_lt_one)

lemma normal (v) : bil (g (f p)) (pd 0 f p) (fderiv ℝ f p v) = 0 :=
  h.point.normal h.ne v

lemma cross (i j) : pd i (qpair g f 0 j) p = 0 := by
  have e : qpair g f 0 j =ᶠ[𝓝 p] fun _ => 0 := by
    filter_upwards [h.near, continuous_sp.continuousAt.eventually_ne h.ne] with x hx hx'
    exact hx.normal hx' _
  rw [e.pd_eq, pd_const]

lemma speed (i j) :
    pd 0 (qpair g f i j) p = pd 0 D p * (pd i θ p ⬝ᵥ pd j θ p) := by
  have e : qpair g f i j =ᶠ[𝓝 p] fun x => D x * (pd i θ x ⬝ᵥ pd j θ x) :=
    h.near.mono fun _ hx => hx _ _
  rw [e.pd_eq]
  have a (i) : HasTan p (Pi.single 0 1) (pd i θ) 0 :=
    ⟨((cd_θ h.ne).pd i (by decide)).differentiableAt_one, cross_θ h.ne i⟩
  tangent_deriv [a]
  · simp [pd]
  · exact h.diff

lemma shape [SecondAPI] :
    second g f p (pd 0 f p) = (pd 0 D p / 2) • pullback θ (fun _ => 1) p := by
  have sym := acc_symm h.metric (h.cd.of_le (by decide))
  have step (i j k) : pd i (qpair g f j k) p =
      bil (g (f p)) (acc g f p i j) (pd k f p) + bil (g (f p)) (pd j f p) (acc g f p i k) :=
    pd_bil_along h.metric (h.cd.differentiableAt (by decide))
      (h.cd.pd _ (by decide)).differentiableAt_one (h.cd.pd _ (by decide)).differentiableAt_one i
  ext i j
  have a := step i 0 j
  have b := step j 0 i
  have c := step 0 i j
  rw [h.cross, sym i 0] at a
  rw [h.cross, sym j 0, sym j i, bil_comm h.metric.isSymm] at b
  rw [h.speed] at c
  rw [Matrix.smul_apply, ← bil_single (pullback θ _ p) i j, bil_pullback, bil_one,
    jacmat_mulVec, jacmat_mulVec]
  change -bil _ _ _ = _ * (pd i θ p ⬝ᵥ pd j θ p)
  rarith [a, b, c]

end Sheet

lemma ea_eq (i : Fin 3) :
    ea i = fun p => tx 0 ((Pi.single i 1 : V 3) - sp p i • sp p) := by
  funext p
  unfold ea; congr 1; funext j
  simp [q, Matrix.one_apply, Pi.single_apply, Matrix.vecMulVec, mul_comm]

lemma diff_ea (i : Fin 3) (p : V 4) : DifferentiableAt ℝ (ea i) p := by
  apply ContDiffAt.differentiableAt_one
  rw [ea_eq]
  smooth_at

lemma θ_dot (hp : rad (sp p) = 1) (i j : Fin 3) :
    fderiv ℝ θ p (ea i p) ⬝ᵥ fderiv ℝ θ p (ea j p) = q p i j := by
  have hn : sp p ≠ 0 := rad_pos_iff.mp (hp.symm ▸ zero_lt_one)
  have e : θ p = sp p := by simp [θ, dir, hp]
  have dot := θ_unit hn
  rw [e] at dot
  have orth (k) : dR p (ea k p) = 0 := by
    rw [dR, e, ea_eq, sp_tx, dotProduct_sub, dotProduct_single, dotProduct_smul, dot]
    simp
  have h := dθ_metric hn (ea i p) (ea j p)
  rw [hp, one_pow, one_mul, orth i, zero_mul, sub_zero] at h
  rw [h, ea_eq i, sp_tx, sub_dotProduct, single_dotProduct, one_mul, smul_dotProduct]
  have x : sp p ⬝ᵥ sp (ea j p) = 0 := by rw [← e]; exact orth j
  rw [x, smul_zero, sub_zero, ea, sp_tx]

lemma Sheet.cut (h : Sheet g f D p) (i j) :
    bil (g (f p)) (da i f p) (da j f p) = D p * q p i j := by
  rw [da, da, h.point, θ_dot h.cyl]

lemma Sheet.shear [SecondAPI] (h : Sheet g f D p) (i j) :
    bil (g (f p)) (pd 0 f p) (News.d₂ g f i j p) = -(pd 0 D p / 2) * q p i j := by
  have e := bil_second g (h.cd.of_le (by decide)) (pd 0 f p) (ea i p) (ea j p)
  rw [h.shape, smul_bil, bil_pullback, bil_one, jacmat_mulVec, jacmat_mulVec, θ_dot h.cyl] at e
  unfold News.d₂ da
  rw [fderiv_clm_apply (h.cd.fderiv_right (by decide)).differentiableAt_one (diff_ea ..),
    add_apply, ContinuousLinearMap.comp_apply, add_assoc,
    bil_add_right, h.normal, zero_add, neg_mul, e, neg_neg]
  rfl

end Sheet

/-! Angular derivatives compare on a slice. -/

def slice (p : V 4) (x : V 4) := tx (p 0) (sp x)

lemma slice_eq : slice p p = p := tx_sp _

lemma slice_tan (v) : HasTan p v (slice p) (tx 0 (sp v)) := by
  unfold slice; tangent_deriv; rfl

section
variable {f z : V 4 → V 4}

def Same (p : V 4) (f z : V 4 → V 4) : Prop :=
  ∀ᶠ x in 𝓝 p, x 0 = p 0 → f x = z x

lemma Same.value (e : Same p f z) : f p = z p := e.self_of_nhds rfl

lemma Same.near (e : Same p f z) : ∀ᶠ x in 𝓝 p, x 0 = p 0 → Same x f z := by
  filter_upwards [e.eventually_nhds] with x hx he
  simpa [Same, he] using hx

lemma Same.da (e : Same p f z) (hf : DifferentiableAt ℝ f p)
    (hz : DifferentiableAt ℝ z p) (i) : da i f p = da i z p := by
  have s := slice_tan (p := p) (ea i p)
  have hc := s.diff.continuousAt
  rw [ContinuousAt, slice_eq] at hc
  have h : f ∘ slice p =ᶠ[𝓝 p] z ∘ slice p :=
    (hc.eventually e).mono fun _ hx => hx rfl
  have d := DFunLike.congr_fun (h.fderiv_eq (𝕜 := ℝ)) (ea i p)
  rw [fderiv_comp p _ s.diff, fderiv_comp p _ s.diff, slice_eq,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, s.eq, ea, sp_tx] at d
  · exact d
  · rwa [slice_eq]
  · rwa [slice_eq]

lemma diff_da (h : ContDiffAt ℝ ∞ f p) (j) : DifferentiableAt ℝ (da j f) p :=
  (h.fderiv_right (by decide)).differentiableAt_one.clm_apply (diff_ea ..)

lemma diff_near (h : ContDiffAt ℝ ∞ f p) : ∀ᶠ x in 𝓝 p, DifferentiableAt ℝ f x :=
  ((h.of_le (show 1 ≤ (∞ : ℕ∞ω) by decide)).eventually (by decide)).mono
    fun _ hx => hx.differentiableAt_one

lemma Same.di (e : Same p f z) (hf : ContDiffAt ℝ ∞ f p) (hz : ContDiffAt ℝ ∞ z p) (j) :
    Same p (NP.da j f) (NP.da j z) := by
  filter_upwards [e.near, diff_near hf, diff_near hz] with x hx hf' hz' he
  exact (hx he).da hf' hz' j

lemma Same.d₂ (e : Same p f z) (hf : ContDiffAt ℝ ∞ f p) (hz : ContDiffAt ℝ ∞ z p) (g i j) :
    News.d₂ g f i j p = News.d₂ g z i j p := by
  rw [News.d₂, News.d₂, (e.di hf hz j).da (diff_da hf _) (diff_da hz _),
    e.value, (e.di hf hz i).value, (e.di hf hz j).value]

end

/-! ## Retarded time and its scaling -/

variable {R m : ℝ}

@[expose] public section

def rate (m R : ℝ) := Static.Raw.alpha (2 * m * R)

/-- Range where R corresponds to a point in the static outer region. -/
structure Tiny (m R : ℝ) : Prop where
  pos : 0 < R
  mass : 0 ≤ m
  small : 20000 * m * R < 1

namespace Tiny

open Static Static.Raw
local notation "E" => (Pi.single 0 1 : V 3)

lemma norm_e : rad E = 1 := by simp [rad]

lemma rad_e (h : 0 < R) : rad (R⁻¹ • E) = R⁻¹ := by
  rw [rad_smul, norm_e, mul_one, abs_of_pos (inv_pos.mpr h)]

lemma ret (h : 0 < R) : retTime m R = -star m (areal m R⁻¹) := by
  rw [retTime, Static.ret, rad_e h]

lemma ret_flat (h : 0 < R) : retTime 0 R = -R⁻¹ := by
  simp [ret h, Raw.star, areal, entropy]

lemma flat (h : 0 < R) : Tiny 0 R := ⟨h, le_rfl, by rarith⟩

variable (h : Tiny m R)
include h

lemma large : 20000 * m < R⁻¹ := by rw [← one_div]; exact (lt_div_iff₀ h.pos).mpr h.small

lemma outer : Outer m (R⁻¹ • E) := ⟨h.mass, by rw [rad_e h.pos]; exact h.large⟩

lemma big : 4 * m < areal m R⁻¹ := by
  have hp := inv_pos.mpr h.pos
  have t : 0 ≤ m / (2 * R⁻¹) := div_nonneg h.mass (by positivity)
  have t' : 1 ≤ (1 + m / (2 * R⁻¹)) ^ 2 := by rarith [t, t * t]
  unfold areal
  rarith [hp * t', h.mass, h.large]

lemma gap : areal m R⁻¹ - 2 * m ≠ 0 := by rarith [h.mass, h.big]

lemma neg : retTime m R < 0 := by
  rw [ret h.pos, Raw.star, entropy]
  rcases h.mass.eq_or_lt with e|hm
  · subst m; rarith [h.big]
  have t := Real.log_le_log (by positivity : 0 < 2 * m)
    (by rarith [h.big] : 2 * m ≤ areal m R⁻¹ - 2 * m)
  rarith [h.big, hm, hm * t]

lemma rate_pos : 0 < rate m R := by
  exact div_pos (pow_pos (by rarith [h.mass * h.pos]) _) (by rarith [h.small])

omit h in
lemma scale_entropy (u : ℝ) {d} (hd : 0 < d) :
    entropy (d * u) = d * (entropy u - u * Real.log d) := by
  unfold entropy
  by_cases hu : u = 0
  · subst u; rarith
  rw [Real.log_mul hd.ne' hu]; rarith

lemma scale_star {d} (hd : 0 < d) :
    Raw.star (d * m) (areal (d * m) (d * R⁻¹)) = d * Raw.star m (areal m R⁻¹) := by
  have e : areal (d * m) (d * R⁻¹) = d * areal m R⁻¹ := by
    rw [areal, areal, mul_left_comm 2 d, mul_div_mul_left _ _ hd.ne']; rarith
  rw [e, Raw.star, Raw.star, mul_left_comm 2 d, ← mul_sub, scale_entropy _ hd,
    Real.log_mul hd.ne' h.gap]
  rarith

omit h in
lemma scale {d} (hd : 0 < d) (h : Tiny m (d * R)) :
    d * retTime m (d * R) = retTime (d * m) R := by
  have e := h.scale_star hd
  rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul] at e
  rw [ret h.pos, ret (pos_of_mul_pos_right h.pos hd.le), e]
  rw [mul_inv, mul_neg]

variable [API]

lemma profile : Profile retTime m R :=
  (Profile.ofMass h.outer.outerFacts.ret_smooth).comp (f := fun _ x => x⁻¹ • E) (.fixed
    ((contDiffAt_id.inv h.pos.ne').smul contDiffAt_const))

lemma slope : deriv (retTime m) R = rate m R / R ^ 2 := by
  have a := h.outer.outerFacts
  unfold retTime
  tangent_deriv
  · rw [a.d_ret, dir, rad_e h.pos, z, rad_e h.pos, div_inv_eq_mul, inv_inv,
      smul_smul, mul_inv_cancel₀ h.pos.ne', one_smul, rate]
    simp [div_eq_mul_inv]
  · exact h.pos.ne'
  · exact a.ret_smooth.tends.contDiffAt.differentiableAt (by decide)

lemma positive : 0 < deriv (retTime m) R := h.slope.symm ▸ div_pos h.rate_pos (pow_pos h.pos _)

end Tiny

end

lemma cd_inverse {f g : ℝ → ℝ} {x : ℝ} (h : ContDiffAt ℝ ∞ f x)
    (hp : deriv f x ≠ 0) (he : ∀ᶠ t in 𝓝 x, g (f t) = t) :
    ContDiffAt ℝ ∞ g (f x) ∧ deriv g (f x) = (deriv f x)⁻¹ := by
  have d := h.hasStrictDerivAt (by decide)
  refine ⟨?_, (d.to_local_left_inverse hp he).hasDerivAt.deriv⟩
  have a := d.hasStrictFDerivAt_equiv hp
  exact (h.to_localInverse a.hasFDerivAt (by decide)).congr_of_eventuallyEq
    (a.localInverse_unique he)

/-! ## Thickening the cuts

In y coordinates, the cut of radius R has U = 2R and Vv = 0. Thicken
it along the other null coordinate by letting Vv = 2s vary. In this
section, hold R fixed; take s = (`p 0` minus marked time), so this is
a sheet in the sense above with p spatial angles. The explicit metric at
constant U gives precisely the required induced tensor. -/

def point (R s : ℝ) (p : V 4) := tx (s - R) ((R + s) • θ p)

section
variable {s : ℝ} (hp : sp p ≠ 0) (hs : 0 < R + s)
include hp hs

lemma rad_point : rad (sp (point R s p)) = R + s := by
  rw [point, sp_tx, rad_smul, abs_of_pos hs, θ, rad_dir hp, mul_one]

lemma U_point : U (point R s p) = 2 * R := by
  rw [U, rad_point hp hs, point, tx_zero]; rarith

lemma Vv_point : Vv (point R s p) = 2 * s := by
  rw [Vv, rad_point hp hs, point, tx_zero]; rarith

lemma θ_point : θ (point R s p) = θ p := by
  rw [θ, dir, rad_point hp hs, point, sp_tx, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]

end

lemma gap_point (hp : sp p ≠ 0) (hR : 0 < R) : gap (point R 0 p) = 1.4 * R := by
  rw [gap, rad_point hp (by simpa), point, tx_zero]; darith

namespace Collar
variable {l : Leg} (k : Collar l)

def segment := Ioo 0 (k.cap / 2)
def radius := Function.invFunOn (retTime l.m) k.segment

lemma point_buffer (hR : R ∈ k.segment) (hp : sp p ≠ 0) : point R 0 p ∈ k.rig.buffer := by
  apply k.buffer_of_sector
  refine ⟨?_, by rw [mem_ofPred, gap_point hp hR.1]; darith [hR.1, hR.2]⟩
  rw [zone, mem_ofPred, rad_point hp (by simpa using hR.1), point, tx_zero]
  refine ⟨?_, ?_, ?_⟩ <;> rarith [hR.1, hR.1 * k.wall_pos]

variable [Static.API]

lemma valid {y} (hy : y ∈ k.rig.buffer) : Valid l.m y :=
  (k.land hy).late_leg.valid

lemma tiny (hR : R ∈ k.segment) : Tiny l.m R := by
  let p : V 4 := tx 0 (Pi.single 0 1)
  have hp : sp p ≠ 0 := by
    apply rad_pos_iff.mp
    rw [show sp p = Pi.single 0 1 from sp_tx .., Tiny.norm_e]
    exact zero_lt_one
  have v := k.valid (k.point_buffer hR hp)
  refine ⟨hR.1, v.outer.1, (lt_div_iff₀ hR.1).mp ?_⟩
  have hh := v.outer.2
  rw [rad_x v.1 v.2.1, U_point hp (by simpa using hR.1),
    show 2 / (2 * R) = 1 / R by field_simp] at hh
  exact hh

lemma mono : StrictMonoOn (retTime l.m) k.segment :=
  strictMonoOn_of_deriv_pos (convex_Ioo ..)
    (fun _ h => (k.tiny h).profile.cd.continuousAt.continuousWithinAt)
    (fun _ h => (k.tiny (interior_subset h)).positive)

lemma radius_eq (hR : R ∈ k.segment) : k.radius (retTime l.m R) = R :=
  k.mono.injOn.leftInvOn_invFunOn hR

def lag (l : Leg) (R : ℝ) (p : V 4) := p 0 - retTime l.m R

def cross (l : Leg) (R : ℝ) (p : V 4) := point R (lag l R p) p

def mapCross (R : ℝ) := k.rig.YZ ∘ cross l R

def size (l : Leg) (R : ℝ) (p : V 4) :=
  (R * Static.L l.m (φ l.m (cross l R p))) ^ 2

structure Safe (R : ℝ) (p : V 4) : Prop where
  ne : sp p ≠ 0
  plus : 0 < R + lag l R p
  buffer : cross l R p ∈ k.rig.buffer

lemma bil_transition {y} (hy : y ∈ k.rig.buffer) (u v) :
    bil (k.rig.g0 (k.rig.YZ y)) (fderiv ℝ k.rig.YZ y u) (fderiv ℝ k.rig.YZ y v) =
      bil (G l.m y) u v := by
  rw [← k.g0_YZ hy, bil_pullback, jacmat_mulVec, jacmat_mulVec]

namespace Safe
variable {k} (h : k.Safe R p)
include h

section

omit [Static.API]

lemma smooth : ContDiffAt ℝ ∞ (cross l R) p := by
  have := cd_θ h.ne
  unfold cross point lag
  smooth_at

lemma near : ∀ᶠ x in 𝓝 p, k.Safe R x := by
  have c : ContinuousAt (fun q => R + lag l R q) p :=
    continuousAt_const.add ((continuous_apply 0).continuousAt.sub continuousAt_const)
  filter_upwards [continuous_sp.continuousAt.eventually_ne h.ne,
    c.eventually (lt_mem_nhds h.plus),
    h.smooth.continuousAt.eventually (k.rig.isOpen_buffer.mem_nhds h.buffer)]
    with _ a b c using ⟨a, b, c⟩

lemma U_eq : U (cross l R p) = 2 * R := U_point h.ne h.plus

lemma θ_eq : θ (cross l R p) = θ p := θ_point h.ne h.plus

lemma dot : pd 0 (cross l R) p = out (cross l R p) := by
  rw [out, h.θ_eq]
  unfold cross point lag
  tangent_deriv
  · simp [time_θ h.ne]
  · exact (cd_θ h.ne).differentiableAt (by decide)

end

lemma valid : Valid l.m (cross l R p) := k.valid h.buffer

lemma smoothMap : ContDiffAt ℝ ∞ (k.mapCross R) p :=
  (k.cd_YZ h.buffer).comp _ h.smooth

lemma jac (u) :
    fderiv ℝ (k.mapCross R) p u =
      fderiv ℝ k.rig.YZ (cross l R p) (fderiv ℝ (cross l R) p u) := by
  rw [mapCross, fderiv_comp p ((k.cd_YZ h.buffer).differentiableAt (by decide))
    (h.smooth.differentiableAt (by decide))]
  rfl

lemma dU (v) : fderiv ℝ U (cross l R p) (fderiv ℝ (cross l R) p v) = 0 := by
  have e : U ∘ cross l R =ᶠ[𝓝 p] fun _ => 2 * R := h.near.mono fun _ hx => hx.U_eq
  rw [← ContinuousLinearMap.comp_apply,
    ← fderiv_comp p (h.valid.cd_U.differentiableAt (by decide))
      (h.smooth.differentiableAt (by decide)), e.fderiv_eq, fderiv_const_apply]
  rfl

lemma dθ (v) :
    fderiv ℝ θ (cross l R p) (fderiv ℝ (cross l R) p v) = fderiv ℝ θ p v := by
  have e : θ ∘ cross l R =ᶠ[𝓝 p] θ := h.near.mono fun _ hx => hx.θ_eq
  rw [← ContinuousLinearMap.comp_apply,
    ← fderiv_comp p (h.valid.cd_θ.differentiableAt (by decide))
      (h.smooth.differentiableAt (by decide)), e.fderiv_eq]

lemma screenMap : screen k.rig.g0 (k.mapCross R) (size l R) p := by
  intro u v
  rw [h.jac, h.jac, mapCross, Function.comp_apply, k.bil_transition h.buffer, h.valid.bil_G,
    h.dU, h.dU, h.dθ, h.dθ, h.U_eq, show 2 * R / 2 = R by rarith]
  unfold size
  rarith

lemma sheet [CurvatureAPI] (hp : rad (sp p) = 1) :
    Sheet k.rig.g0 (k.mapCross R) (size l R) p where
  cyl := hp
  cd := h.smoothMap
  near := h.near.mono fun _ hx => hx.screenMap
  metric := by
    have hz := k.lands_Z h.buffer
    exact ((k.vacZ hz).metric.of_le (by decide)).congr
      (mem_of_superset (k.c.open_U.mem_nhds hz) fun _ hx => k.g0 hx)
  diff := by
    have b := h.valid.profile_φ.cd.comp _ h.smooth
    have a := h.valid.2.2.zoneFacts.L_smooth.tends.contDiffAt
    exact ((contDiffAt_const.mul (a.comp p b)).pow 2).differentiableAt (by decide)

end Safe

/-! ## Moving along the generators

Now parametrize the cone itself: `s = 0`, radius inverse to marked
time `p 0`. Compute its ruling (`dotZ`) to match to the gradient of Ω;
use agreement of parametrizations across each cut to compute angular data. -/

def coneY (p : V 4) := point (k.radius (p 0)) 0 p

def coneZ := k.rig.YZ ∘ k.coneY

def wt (p : V 4) := (k.radius (p 0))⁻¹

def transverse (p : V 4) :=
  (Static.F l.m (x (k.coneY p)))⁻¹ • fderiv ℝ k.rig.YZ (k.coneY p) (out (k.coneY p))

structure Cut (R : ℝ) (p : V 4) : Prop where
  range : R ∈ k.segment
  time : p 0 = retTime l.m R
  cyl : rad (sp p) = 1

namespace Cut

variable {k} (h : k.Cut R p)
include h

section

omit [Static.API]

lemma plus : 0 < R + 0 := by simpa using h.range.1

lemma ne : sp p ≠ 0 := rad_pos_iff.mp (h.cyl.symm ▸ zero_lt_one)

lemma lag_zero : lag l R p = 0 := by rw [lag, h.time, sub_self]

lemma safe : k.Safe R p :=
  ⟨h.ne, h.lag_zero.symm ▸ h.plus, by rw [cross, h.lag_zero]; exact k.point_buffer h.range h.ne⟩

end

lemma tiny : Tiny l.m R := k.tiny h.range

lemma radius : k.radius (p 0) = R := by rw [h.time]; exact k.radius_eq h.range

lemma wt : k.wt p = R⁻¹ := congrArg _ h.radius

lemma y : k.coneY p = point R 0 p := by rw [coneY, h.radius]

lemma cross_y : cross l R p = k.coneY p := by rw [cross, h.lag_zero, h.y]

lemma buffer : k.coneY p ∈ k.rig.buffer := h.cross_y ▸ h.safe.buffer

lemma valid : Valid l.m (k.coneY p) := k.valid h.buffer

lemma u : U (k.coneY p) = 2 * R := h.cross_y ▸ h.safe.U_eq

lemma v : Vv (k.coneY p) = 0 := by rw [h.y, Vv_point h.ne h.plus, mul_zero]

lemma φ_time : φ l.m (k.coneY p) 0 = 0 := by rw [φ_zero, h.v, zero_div, zero_mul]

lemma lap : Static.lap l.m (φ l.m (k.coneY p)) = rate l.m R := by
  unfold Static.lap
  simp only [h.φ_time, mul_zero, zero_div, sub_zero, mul_one, div_one]
  rw [Static.z, h.valid.rad, h.u, show 2 / (2 * R) = R⁻¹ by field_simp,
    div_inv_eq_mul, rate]

lemma size_eq : size l R p = R ^ 2 := by
  rw [size, h.cross_y, h.valid.2.2.zoneFacts.L_scri h.φ_time, mul_one]

lemma F_ne : Static.F l.m (x (k.coneY p)) ≠ 0 := (F_pos h.valid.outer).ne'

lemma mark_eq : k.coneZ p =
    tx (topTime - 1.4 * R) ((topTime - 1.4 * R) • k.rig.ψ (sp p)) := by
  have a : θ p = sp p := by simp [θ, dir, h.cyl]
  rw [coneZ, Function.comp_apply, h.y, k.YZ_formula, argY, late, gap_point h.ne h.range.1,
    point, sp_tx, add_zero, a, smul_smul]
  rw [show 1.4 / (1.4 * R) * R = 1 by have := h.range.1; field_simp, one_smul]

lemma same : Same p k.coneZ (k.mapCross R) := by
  refine Eventually.of_forall fun x hx => ?_
  rw [coneZ, mapCross, Function.comp_apply, Function.comp_apply, cross, coneY,
    lag, hx, h.radius, h.time, sub_self]

lemma inverse :
    ContDiffAt ℝ ∞ k.radius (p 0) ∧ deriv k.radius (p 0) = R ^ 2 / rate l.m R := by
  rw [h.time, ← inv_div, ← h.tiny.slope]
  exact cd_inverse h.tiny.profile.cd h.tiny.positive.ne'
    (mem_of_superset (isOpen_Ioo.mem_nhds h.range) fun _ => k.radius_eq)

lemma smoothY : ContDiffAt ℝ ∞ k.coneY p := by
  have := h.inverse.1
  have := cd_θ h.ne
  unfold coneY point
  smooth_at

lemma smoothZ : ContDiffAt ℝ ∞ k.coneZ p := (k.cd_YZ h.buffer).comp p h.smoothY

lemma smoothTransverse : ContDiffAt ℝ ∞ k.transverse p := by
  have F := (h.valid.profile_F.cd.comp p h.smoothY).inv h.F_ne
  have cd := h.valid.cd_θ
  have o : ContDiffAt ℝ ∞ out (k.coneY p) := by unfold out; smooth_at
  exact F.smul ((((k.cd_YZ h.buffer).fderiv_right (by decide)).comp p h.smoothY).clm_apply
    (o.comp p h.smoothY))

lemma trans_eq : k.transverse p = (Static.F l.m (x (k.coneY p)))⁻¹ • pd 0 (k.mapCross R) p := by
  have e : pd 0 (k.mapCross R) p =
      fderiv ℝ k.rig.YZ (cross l R p) (pd 0 (cross l R) p) := h.safe.jac _
  rw [transverse, e, h.safe.dot, h.cross_y]

lemma dotY : pd 0 k.coneY p = (R / rate l.m R) • k.coneY p := by
  unfold coneY point
  tangent_deriv
  · have e : fderiv ℝ k.radius (p 0) 1 = R ^ 2 / rate l.m R := h.inverse.2
    simp only [Pi.single_eq_same, e, h.radius, time_θ h.ne, smul_zero, add_zero]
    rw [← tx_smul, smul_smul, show R ^ 2 / rate l.m R = (R / rate l.m R) * R by ring]
    simp
  · exact h.inverse.1.differentiableAt (by decide)
  · exact (cd_θ h.ne).differentiableAt (by decide)

lemma dotZ : pd 0 k.coneZ p =
    fderiv ℝ k.rig.YZ (k.coneY p) ((R / rate l.m R) • k.coneY p) := by
  rw [← h.dotY, pd, pd, coneZ, fderiv_comp p ((k.cd_YZ h.buffer).differentiableAt (by decide))
    (h.smoothY.differentiableAt (by decide))]
  rfl

variable [CurvatureAPI]

lemma dOmega (u) :
    fderiv ℝ k.rig.Ω0 (k.coneZ p) (fderiv ℝ k.rig.YZ (k.coneY p) u) =
      fderiv ℝ (End.omega l.m) (k.coneY p) u := by
  have e : k.rig.Ω0 ∘ k.rig.YZ =ᶠ[𝓝 (k.coneY p)] End.omega l.m :=
    mem_of_superset (k.rig.isOpen_buffer.mem_nhds h.buffer) fun _ => k.omega_YZ
  have d := (k.vacZ (k.lands_Z h.buffer)).cd
  rw [← k.omega0] at d
  rw [← e.fderiv_eq, fderiv_comp _ (d.differentiableAt (by decide))
    ((k.cd_YZ h.buffer).differentiableAt (by decide))]
  rfl

lemma gradient (u) :
    fderiv ℝ k.rig.Ω0 (k.coneZ p) u =
      k.wt p * bil (k.rig.g0 (k.coneZ p)) (pd 0 k.coneZ p) u := by
  have surj : Function.Surjective (fderiv ℝ k.rig.YZ (k.coneY p)) := by
    intro v; refine ⟨(jacmat k.rig.YZ (k.coneY p))⁻¹ *ᵥ v, ?_⟩
    rw [← jacmat_mulVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
      (isUnit_iff_ne_zero.mpr (k.det_YZ h.buffer)), Matrix.one_mulVec]
  obtain ⟨u, rfl⟩ := surj u
  rw [h.dOmega, h.wt, h.dotZ, coneZ, Function.comp_apply, k.bil_transition h.buffer,
    bil_smul_left, h.valid.radial_null h.v, h.lap]
  have := h.range.1
  have := h.tiny.rate_pos
  field_simp

lemma dtransverse : fderiv ℝ k.rig.Ω0 (k.coneZ p) (k.transverse p) = R := by
  rw [transverse, map_smul, smul_eq_mul, h.dOmega, h.valid.d_omega, h.valid.dw_out,
    dU_out h.valid.2.1, h.u]
  have := h.F_ne
  field_simp
  ring

lemma marking [SecondAPI] :
    News.RoundAt k.rig.g0 k.rig.Ω0 k.coneZ k.wt k.transverse p ∧
      News.ShearAt k.rig.g0 k.coneZ k.wt k.transverse 0 p := by
  have r := h.range.1
  have s := h.safe.sheet h.cyl
  have da_eq (i) := (h.same.di h.smoothZ s.cd i).value
  constructor
  · refine ⟨by rw [h.wt]; exact inv_pos.mpr r, ?_, h.smoothTransverse, ?_, h.gradient, ?_, ?_, ?_⟩
    · have a : ContDiffAt ℝ ∞ (fun p : V 4 => p 0) p := by smooth_at
      exact (h.inverse.1.comp p a).inv (show k.radius (p 0) ≠ 0 by rw [h.radius]; exact r.ne')
    · intro i j
      rw [da_eq, da_eq, h.same.value, h.wt, s.cut, h.size_eq]; field_simp
    · rw [h.trans_eq, h.same.value, bil_smul_smul]
      exact mul_eq_zero_of_right _ (s.normal _)
    · intro i
      rw [h.trans_eq, da_eq, h.same.value, bil_smul_left]
      exact mul_eq_zero_of_right _ (s.normal _)
    · have sym := s.metric.isSymm
      rw [← h.same.value] at sym
      rw [bil_comm sym, sq, mul_assoc, ← h.gradient, h.dtransverse, h.wt, inv_mul_cancel₀ r.ne']
  · refine ⟨⟨contDiffAt_const, Matrix.isSymm_zero, Matrix.zero_mulVec _, Matrix.trace_zero _ _⟩,
      k.wt p ^ 2 * (Static.F l.m (x (k.coneY p)))⁻¹ * -(pd 0 (size l R) p / 2), fun i j => ?_⟩
    rw [h.same.d₂ h.smoothZ s.cd, h.trans_eq, h.same.value, bil_smul_left, s.shear]
    change 0 + _ = _
    rarith

end Cut
open Ultra in
theorem stationary_of [CurvatureAPI] [SecondAPI]
    (est : ∀ d R : Hy ℝ, Ev (0 < d) → d ≺ 1 → Ev (0 < R) → R ≐ 1 →
      AllJetAt .base 1 (fun x => d * retTime l.m (d * x)) R ∧
        d * retTime l.m (d * R) ≐ 1 ∧ d ^ 2 * deriv (retTime l.m) (d * R) ≐ 1) :
    Stationary k.rig.g0 k.rig.Ω0 k.rig.ψ k.rig.h := by
  refine ⟨⟨k.cap / 2, by rarith [k.cap_pos], by darith [k.cap_lt, k.cap_pos],
    k.coneZ, k.wt, k.transverse, fun R hr => ?_⟩, est⟩
  have h := k.tiny hr
  refine ⟨h.profile.cd, h.positive, h.neg, fun n hn => ?_⟩
  have c : k.Cut R (tx (k.rig.h R) n) := ⟨hr, rfl, by rw [sp_tx]; exact hn⟩
  exact ⟨c.smoothZ, by simpa only [sp_tx] using c.mark_eq, c.wt, c.marking⟩

end Collar

end Leg

open End Cartan

/-! ## Smooth profiles of canonical fields

Toward Rig estimates. A profile is a quantity factoring smoothly through
the mass-entropy plane (`End.Profile`). To show canon preserves profiles,
apply it on each slice of smooth parameter extensions: canon depends
only on germs, and acts on jointly smooth fields. -/

local notation "Mf" => V 4 → Mat 4 4

section
variable {E B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  {q : E × V 4}

lemma joint_pd {f : E → V 4 → B}
    (h : ContDiffAt ℝ ∞ (fun t : E × V 4 => f t.1 t.2) q) (i) :
    ContDiffAt ℝ ∞ (fun t : E × V 4 => pd i (f t.1) t.2) q := by
  have a : ContDiffAt ℝ ∞ (Function.uncurry (fun t : E × V 4 => f t.1)) (q, q.2) :=
    h.comp (f := fun t : (E × V 4) × V 4 => (t.1.1, t.2)) (q, q.2) (by smooth_at)
  exact (a.fderiv contDiffAt_snd (by decide)).clm_apply contDiffAt_const

local notation "CD" => ContDiffAt ℝ ∞

lemma joint_canon {g b : E → Mf} {u : E → V 4 → ℝ}
    (hg : CD (fun t => g t.1 t.2) q) (dg : (g q.1 q.2).det ≠ 0)
    (hb : CD (fun t => b t.1 t.2) q) (db : (b q.1 q.2).det ≠ 0)
    (hu : CD (fun t => u t.1 t.2) q) :
    CD (fun t => canon (g t.1) (b t.1) t.2) q ∧
      CD (fun t => canonI (g t.1) (b t.1) (u t.1) t.2) q := by
  have hi := hg.matrix_inv dg
  have pg := joint_pd hg
  have c : CD (fun t => christ (g t.1) t.2) q := by unfold christ; smooth_at
  have pc := joint_pd (f := fun a => christ (g a)) c
  have r : CD (fun t => ricci (g t.1) t.2) q := by unfold ricci riemannUp; smooth_at
  have s : CD (fun t => schouten (g t.1) t.2) q := by unfold schouten scalar; smooth_at
  constructor
  · exact cd_buildSlot hg dg hb db s c (contDiffAt_pi.mpr (joint_pd hb))
  · have pu := joint_pd hu
    apply cd_buildISlot hg dg hb s hu
    · unfold gradUp; smooth_at
    · have ppu (i) := joint_pd (f := fun a => pd i (u a)) (pu i)
      unfold hessian; smooth_at

end
variable {y : V 4} {m : ℝ}

lemma split_eventually {P : ℝ × V 4 → Prop} (h : ∀ᶠ t in 𝓝 (m, y), P t) :
    ∀ᶠ t in 𝓝 (m, y), ∀ᶠ v in 𝓝 t.2, P (t.1, v) := by
  filter_upwards [h.eventually_nhds] with t ht
  exact (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually ht

/-- The canonical lift shares the profiles, since its formulas are differential
expressions requiring just nondegeneracy. -/
lemma profile_canon [GeometryAPI] {g b : ℝ → Mf} {u : ℝ → V 4 → ℝ}
    (hg : Profile g m y) (hb : Profile b m y) (hu : Profile u m y)
    (dg : (g m y).det ≠ 0) (db : (b m y).det ≠ 0) :
    Profile (fun r => canon (g r) (b r)) m y ∧
      Profile (fun r => canonI (g r) (b r) (u r)) m y := by
  obtain ⟨G, cg, eg⟩ := hg
  obtain ⟨B, cb, eb⟩ := hb
  obtain ⟨U, cu, eu⟩ := hu
  have d : (G (Static.massPar m, y)).det ≠ 0 := eg.self_of_nhds.symm ▸ dg
  have e : (B (Static.massPar m, y)).det ≠ 0 := eb.self_of_nhds.symm ▸ db
  have j := joint_canon (g := Function.curry G) (b := Function.curry B)
    (u := Function.curry U) cg d cb e cu
  refine ⟨⟨_, j.1, ?_⟩, ⟨_, j.2, ?_⟩⟩
  · filter_upwards [split_eventually eg, split_eventually eb] with t a b
    exact canon_congr a b
  · filter_upwards [split_eventually eg, split_eventually eb, split_eventually eu] with t a b c
    exact canonI_congr a b c

/-! ## The action of dilation

Evaluating a field g at scale d is a pullback followed by undoing the
constant conformal dilation factor. Upstairs this is pullback followed by
constant gauge (and constant renormalization in the case of I). -/

namespace Leg

variable {d : ℝ}

lemma canon_dilate [GaugeAPI] {g b : Mf} {u : V 4 → ℝ}
    (hd : d ≠ 0) (hg : Framed g b ∞ (d • y)) (hu : ContDiffAt ℝ ∞ u (d • y)) :
    canon (fun z => g (d • z)) (fun z => b (d • z)) y =
      boostA d (canon g b (d • y)) ∧
    canonI (fun z => g (d • z)) (fun z => b (d • z)) (fun z => d⁻¹ ^ 2 * u (d • z)) y =
      boostI d (canonI g b u (d • y)) := by
  let f : V 4 → V 4 := fun z => d • z
  have cd : ContDiffAt ℝ ∞ f y := by unfold f; smooth_at
  have j (z) : jacmat f z = d • 1 := jac_dilate ..
  have det : (jacmat f y).det ≠ 0 := by simp [j, hd]
  have hf := (framed_pull (f := f) hg cd det).of_le (show 4 ≤ (∞ : ℕ∞ω) by decide)
  have eg : (fun z => d⁻¹ ^ 2 • Coord.pullback f g z) = fun z => g (d • z) := by
    funext z
    rw [Coord.pullback, j, pull_smul, pull_one, smul_smul, ← mul_pow, inv_mul_cancel₀ hd,
      one_pow, one_smul]
  have eb : (fun z => d⁻¹ • (1 * (b (f z) * jacmat f z))) = fun z => b (d • z) := by
    funext z
    rw [one_mul, j, Matrix.mul_smul, mul_one, smul_smul, inv_mul_cancel₀ hd, one_smul]
  have hy : boost d *ᵥ Y₀ = factor (boost d) • Y₀ := by rw [boost_Y₀, factor_boost]
  have g4 : Framed g b 4 (f y) := hg.of_le (by decide)
  constructor
  · have h := canon_const hf (isGauge_boost hd) hy
    rw [factor_boost, quotientMap_boost, eg, eb,
      canon_pullback g4 (cd.of_le (by decide)) det, inv_boost hd] at h
    rw [h]
    funext i
    have e : Cartan.pullback (canon g b) f y i = d • canon g b (d • y) i := by
      simp [Cartan.pullback, j, Matrix.one_apply, f]
    rw [e, Matrix.mul_smul, Matrix.smul_mul]
    rfl
  · have u4 : ContDiffAt ℝ 4 u (f y) := hu.of_le (by decide)
    have h := canonI_const hf (u4.comp _ (cd.of_le (by decide))) (isGauge_boost hd) hy d⁻¹
    rw [factor_boost, quotientMap_boost, eg, eb,
      canonI_pullback g4 (cd.of_le (by decide)) det u4] at h
    simp only [sq]; exact h

/-! ## Flat values -/

lemma flat_framed (y : V 4) : Framed (fun _ => eta 4) (fun _ => 1) ∞ y :=
  ⟨contDiffAt_const, by simp, Eventually.of_forall fun _ => pull_one _⟩

lemma flat_fixed [GaugeAPI] (hd : d ≠ 0) :
    boostA d (flatConn 0) = flatConn 0 := by
  have e := (canon_dilate (y := 0) hd (flat_framed _) (u := fun _ => 0) contDiffAt_const).1
  rw [smul_zero] at e
  exact e.symm

lemma flat_const (y : V 4) : flatConn y = flatConn 0 := by
  simp only [flatConn, canon, build, schouten_const, christ_const, pd_const]
  rfl

def quad (y : V 4) := bil (eta 4) y y / 2

lemma pd_quad (i) (y) : pd i quad y = (eta 4 *ᵥ y) i := by
  unfold quad bil
  tangent_deriv
  rw [Matrix.zero_mulVec, zero_add, ← bil, ← bil, bil_comm (isSymm_eta _) y, bil_single_left]
  rarith

lemma pd_pd_quad (i j) (y) : pd i (pd j quad) y = eta 4 i j := by
  rw [show pd j quad = _ from funext (pd_quad j)]
  tangent_deriv
  rw [Matrix.zero_mulVec, zero_add, ← bil_single_left, bil_single]
  exact (isSymm_eta _).apply _ _

lemma hess_quad (y) : hessian (fun _ => eta 4) quad y = eta 4 := by
  ext; simp [hessian, pd_pd_quad, christ_const]

lemma grad_quad (y) : gradUp (fun _ => eta 4) quad y = y := by
  rw [gradUp, show (fun j => pd j quad y) = eta 4 *ᵥ y from funext fun j => pd_quad j y,
    Matrix.mulVec_mulVec, inv_eta, eta_mul_eta, Matrix.one_mulVec]

lemma flat_tractor {l : Leg} (k : Collar l) (y : V 4) :
    canonI (fun _ => eta 4) (fun _ => 1) quad y = k.rig.flatI y := by
  have e : coframe k.rig.flat = 1 := (flat_framed 0).canon_coframe
  rw [Rig.flatI, e, Matrix.one_mulVec, canonI, buildI, buildISlot, hess_quad, grad_quad,
    schouten_const]
  change quad y • Y₀ + (-metricTrace (eta 4) (eta 4 + quad y • 0) / 4) • Cartan.X +
    evalOne (frameMid 1) y = tx (quad y) (tx (-1) y)
  rw [smul_zero, add_zero, metricTrace_self (isSymm_eta _) (flat_framed 0).isMetricAt.det_ne,
    show (-4 : ℝ) / 4 = -1 by rarith]
  refine (tx_middle _).symm.trans ?_
  simp [middle_add, middle_smul, evalOne, frameMid, Finset.sum_apply, middle_sum]
  have e' : middle (-Cartan.X) = 0 := by
    rw [← neg_one_smul ℝ, middle_smul, middle_X, smul_zero]
  rw [e', zero_add]
  congr 2
  funext i; simp [Finset.sum_apply, Matrix.col, Matrix.one_apply]

/-! ## Stationary models

What we see in the collar matches, in the y chart, a family of canonical
lifts (`modelA`, `modelI`) in which dilation just changes the mass parameter. -/

def co (m : ℝ) (y : V 4) := sliceCoframe (G m y)
def modelA (m : ℝ) := canon (G m) (co m)
def modelI (m : ℝ) := canonI (G m) (co m) (End.omega m)

variable [Static.API]

lemma model_profile [GeometryAPI] (a : Angle y) :
    Profile modelA 0 y ∧ Profile modelI 0 y := by
  have h := a.flat
  have s : Sliced (G 0 y) := by rw [G_flat h]; exact sliced_eta _
  exact profile_canon h.profile_G (h.profile_G.post _ s.contDiffAt_sliceCoframe)
    h.profile_omega s.det_ne s.det_sliceCoframe_pos.ne'

namespace Collar
variable {l : Leg} (k : Collar l)

lemma model_flat [GeometryAPI] (a : Angle y) :
    modelA 0 =ᶠ[𝓝 y] (fun _ => k.rig.flat) ∧ modelI 0 =ᶠ[𝓝 y] k.rig.flatI := by
  have both (y) (h : Valid 0 y) : modelA 0 y = k.rig.flat ∧ modelI 0 y = k.rig.flatI y := by
    have g := h.near.mono fun _ hx => G_flat hx
    have b : co 0 =ᶠ[𝓝 y] fun _ => 1 :=
      h.near.mono fun _ hx => by rw [co, G_flat hx]; exact sliceCoframe_eta 3
    have w : End.omega 0 =ᶠ[𝓝 y] quad := Eventually.of_forall omega_flat
    exact ⟨(canon_congr g b).trans (flat_const y), (canonI_congr g b w).trans (flat_tractor k y)⟩
  exact eventually_and.mp (a.flat.near.mono both)

variable [GeometryAPI] [GaugeAPI] [CurvatureAPI]

lemma local_model (hy : y ∈ k.rig.buffer) :
    Cartan.pullback k.rig.A0 k.rig.YZ y = modelA l.m y ∧
      k.rig.I0 (k.rig.YZ y) = modelI l.m y := by
  have z := k.lands_Z hy
  have h := (k.framed z).of_le (show 4 ≤ (∞ : ℕ∞ω) by decide)
  have c := (k.cd_YZ hy).of_le (show 5 ≤ (∞ : ℕ∞ω) by decide)
  have d := k.det_YZ hy
  have n : ∀ᶠ v in 𝓝 y, v ∈ k.rig.buffer := k.rig.isOpen_buffer.mem_nhds hy
  have g := n.mono fun _ => k.g_YZ
  have b := n.mono fun _ => k.b_YZ
  have u : k.omegaZ ∘ k.rig.YZ =ᶠ[𝓝 y] End.omega l.m := by
    rw [← k.omega0]; exact n.mono fun _ => k.omega_YZ
  exact ⟨(canon_pullback h c d).symm.trans (canon_congr g b),
    (canonI_pullback h c d ((k.vacZ z).cd.of_le (by decide))).symm.trans (canonI_congr g b u)⟩

lemma scale_model (hd : 0 < d) (hy : d • y ∈ k.rig.buffer) :
    boostA d (Cartan.pullback k.rig.A0 k.rig.YZ (d • y)) = modelA (d * l.m) y ∧
      boostI d (k.rig.I0 (k.rig.YZ (d • y))) = modelI (d * l.m) y := by
  rw [(k.local_model hy).1, (k.local_model hy).2]
  have h := (k.land hy).late_leg.valid
  have n : ∀ᶠ x in 𝓝 (d • y), Sliced (G l.m x) := by
    filter_upwards [k.rig.isOpen_buffer.mem_nhds hy] with x hx using (k.land hx).sliced
  have frame : Framed (G l.m) (co l.m) ∞ (d • y) := .slice h.profile_G.cd n
  have dil := canon_dilate hd.ne' frame h.profile_omega.cd
  have g : (fun v => G l.m (d • v)) =ᶠ[𝓝 y] G (d * l.m) := by
    have c : ContinuousAt (fun v => d • v) y := by fun_prop
    filter_upwards [c.eventually h.near] with v hv
    exact G_smul hd hv
  have b : (fun v => co l.m (d • v)) =ᶠ[𝓝 y] co (d * l.m) := g.mono fun _ => congrArg _
  have w : (fun v => d⁻¹ ^ 2 * End.omega l.m (d • v)) =ᶠ[𝓝 y] End.omega (d * l.m) :=
    Eventually.of_forall fun v => by beta_reduce; rw [omega_smul hd]; field_simp
  exact ⟨dil.1.symm.trans (canon_congr g b), dil.2.symm.trans (canonI_congr g b w)⟩

end Collar
end Leg

/-! ## Ultra-small scales

Because the profiles are jointly smooth, spatial derivatives on nearstandard
scales are bounded. Differences (from changing parameters) of derivatives are
controlled by parameter distance, by Lipschitz applied to each derivative.
Thus setting mass to d times a standard constant, where d is positive infinitesimal,
we have all jets of differences from zero mass controlled by d^0.8: this dominates
distance in the plane, including the entropy coordinate. -/

open Ultra

lemma near_zero {d : Hy ℝ} (hd : d ≺ 1) : Near (𝓝 0) d := by
  rw [← little_one_iff, little_iff_isLittleO, Asymptotics.isLittleO_one_iff] at hd
  exact hd

lemma bounded {E : Type} [NormedAddCommGroup E] {x : Hy E} {a}
    (h : Near (𝓝 a) x) : ‖x‖ ≲ 1 := by
  obtain ⟨C, hC, h⟩ := h.bounded
  refine ⟨C, hC, ?_⟩
  filter_upwards [h] with i hi
  simpa using hi.le

lemma unit {d : Hy ℝ} {a} (hd : Near (𝓝 a) d) (ha : a ≠ 0) : d ≐ 1 := by
  refine ⟨?_, ?_⟩
  · simpa [Bound] using bounded hd
  · by_contra h
    exact ha (hd.unique (near_zero h))

lemma pos_window {d : Hy ℝ} (hp : Ev (0 < d)) (hd : d ≐ 1) :
    ∃ a b : ℝ, 0 < a ∧ Ev (d ∈ Icc a b) := by
  obtain ⟨A, hA, e⟩ := hd.2
  obtain ⟨B, _, f⟩ := hd.1
  refine ⟨1 / A, B, by positivity, ?_⟩
  filter_upwards [hp, e, f] with i p e f
  rw [abs_of_pos p, abs_one] at e f
  exact ⟨(div_le_iff₀' hA).mpr e, by simpa using f⟩

section Smooth

variable {E F B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup B] [NormedSpace ℝ B]

variable {x : Hy E} {y : Hy F} {a : E} {b : F} {f : E → F → B}

lemma slice_jets (hx : Near (𝓝 a) x) (hy : Near (𝓝 b) y)
    (h : ContDiffAt ℝ ∞ (Function.uncurry f) (a, b)) :
    AllJetAt .base 1 (f x) y :=
  ((AllJetAt.const (Budget.bound_base.mpr (bounded hx))).prodMk
    (.id (Budget.bound_base.mpr (bounded hy)))).comp_left
    (.of_near h (hx.prodMk hy))

lemma slice_value (hx : Near (𝓝 a) x) (hy : Near (𝓝 b) y)
    (h : ContDiffAt ℝ ∞ (Function.uncurry f) (a, b)) :
    ‖f x y - f a y‖ ≲[.base] dist x a := by
  obtain ⟨C, s, hs, lip⟩ := (h.of_le (by decide)).exists_lipschitzOnWith
  apply Budget.bound_base.mpr
  apply Bound.trans _ ((Bound.refl _).const_mul C)
  apply Bound.of_le (.of_forall (norm_nonneg _))
  filter_upwards [(hx.prodMk hy).mem hs, ((Near.const a).prodMk hy).mem hs] with i h₁ h₂
  simpa [Function.uncurry, Prod.dist_eq, dist_eq_norm] using lip.dist_le_mul _ h₁ _ h₂

lemma slice_diff (hx : Near (𝓝 a) x) (hy : Near (𝓝 b) y)
    (h : ContDiffAt ℝ ∞ (Function.uncurry f) (a, b)) :
    AllJetAt .base (dist x a) (fun v => f x v - f a v) y := by
  intro n
  induction n generalizing B with
  | zero =>
    refine JetAt.of_order_zero ?_ (slice_value hx hy h)
    filter_upwards [(slice_jets hx hy h 0).cd, (slice_jets (.const a) hy h 0).cd] with i h₁ h₂
    simpa using h₁.sub h₂
  | succ n ih =>
    have cf : ContDiffAt ℝ ∞
        (Function.uncurry (fun t : E × F => f t.1)) ((a, b), b) :=
      h.comp (f := fun t : (E × F) × F => (t.1.1, t.2)) ((a, b), b) (by smooth_at)
    have cg : ContDiffAt ℝ ∞ (Function.uncurry (fun t => fderiv ℝ (f t))) (a, b) :=
      cf.fderiv contDiffAt_snd (by decide)
    apply JetAt.of_hasFDerivAt (ih cg) (slice_value hx hy h)
    filter_upwards [(slice_jets hx hy h 1).cd, (slice_jets (.const a) hy h 1).cd] with i h₁ h₂
    rw [Nat.cast_one] at h₁ h₂
    filter_upwards [h₁.eventually (by decide), h₂.eventually (by decide)] with v hv hw
    exact hv.differentiableAt_one.hasFDerivAt.sub hw.differentiableAt_one.hasFDerivAt

end Smooth

lemma entropy_bound {t : ℝ} (ht : 0 ≤ t) (hs : t ≤ 1) :
    |Static.Raw.entropy t| ≤ 5 * t ^ (0.8 : ℝ) := by
  rw [Static.Raw.entropy, neg_mul, abs_neg]
  rcases ht.eq_or_lt with e|hp
  · subst t; rw [zero_mul, abs_zero]; positivity
  have q := Real.log_le_rpow_div (inv_nonneg.mpr ht) (show (0 : ℝ)<1 / 5 by rarith)
  rw [Real.log_inv, Real.inv_rpow ht] at q
  rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos ht (Real.log_nonpos ht hs))]
  calc
    _ = t * -Real.log t := by rarith
    _ ≤ _ := by
      apply le_trans (mul_le_mul_of_nonneg_left q ht)
      have e : t * (t ^ (1 / 5 : ℝ))⁻¹ = t ^ (0.8 : ℝ) := by
        rw [show (0.8 : ℝ) = 1 - 1 / 5 by darith, Real.rpow_sub hp, Real.rpow_one, div_eq_mul_inv t]
      rarith [e]

lemma mass_bound {d : Hy ℝ} (hp : Ev (0 < d)) (h : Near (𝓝 0) d) (hm : 0 ≤ m) :
    dist (Static.massPar (d * m)) (Static.massPar 0) ≲ d ^ (0.8 : ℝ) := by
  let C := (2 * m) ^ (0.8 : ℝ)
  have c : 0 ≤ C := by unfold C; positivity
  refine ⟨1 + 5 * C, by positivity, ?_⟩
  have a := h.mul (.const (2 * m))
  rw [zero_mul] at a
  filter_upwards [hp, a.ev_lt (.const 1) zero_lt_one] with i hd hs
  have p : 0 ≤ d ^ (0.8 : ℝ) := Real.rpow_nonneg hd.le _
  have t : 0 ≤ d * (2 * m) := by positivity
  rw [abs_of_nonneg dist_nonneg, Static.massPar, Static.massPar, Prod.dist_eq,
    abs_of_nonneg p, mul_left_comm 2 d,
    mul_zero, show Static.Raw.entropy 0 = 0 by simp [Static.Raw.entropy]]
  have e : (d * (2 * m)) ^ (0.8 : ℝ) = d ^ (0.8 : ℝ) * C := Real.mul_rpow hd.le (by positivity)
  apply max_le
  · rw [dist_zero_right, Real.norm_of_nonneg (mul_nonneg hd.le hm)]
    have l := Real.self_le_rpow_of_le_one t hs.le (show (0.8 : ℝ) ≤ 1 by darith)
    rarith [l, t, e, p]
  · rw [dist_zero_right, Real.norm_eq_abs]
    exact (entropy_bound t hs.le).trans (by rarith [e, p])

public lemma profile_estimate [Static.API]
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → E → F} {x : Hy E} {a : E} {d : Hy ℝ}
    (hf : Profile f 0 a) (hx : Near (𝓝 a) x) (hp : Ev (0 < d))
    (hd : Near (𝓝 0) d) (hm : 0 ≤ m) :
    AllJetAt .base 1 (f (d * m)) x ∧
      AllJetAt .base (d ^ (0.8 : ℝ)) (fun v => f (d * m) v - f 0 v) x := by
  have hd' := hd.mul (.const m)
  rw [zero_mul] at hd'
  have hn := hd'.map_nhds Static.API.massPar_continuous.continuousAt
  obtain ⟨g, hg, e⟩ := hf
  let G := Function.curry g
  have local_eq {r : Hy ℝ} (hr : Near (𝓝 0) r) :
      Ev (f r =ᶠ[𝓝 x] G (Static.massPar r)) := by
    filter_upwards [(hr.prodMk hx).ev e.eventually_nhds] with i h
    exact ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually h).mono fun _ hv => hv.symm
  refine ⟨(slice_jets (f := G) hn hx hg).congr (local_eq hd'), ?_⟩
  apply AllJetAt.congr ((slice_diff (f := G) hn hx hg).mono
    (Budget.bound_base.mpr (mass_bound hp hd hm)))
  filter_upwards [local_eq hd', local_eq (.const 0)] with i h e
  exact h.sub e

/-! ## Estimates in the Rig -/

namespace Leg
open Ultra.Extensions

lemma ret_estimate [Static.API] (hm : 0 ≤ m) (d R : Hy ℝ) (hp : Ev (0 < d))
    (hs : d ≺ 1) (hR : Ev (0 < R)) (hc : R ≐ 1) :
    AllJetAt .base 1 (fun x => d * retTime m (d * x)) R ∧
      d * retTime m (d * R) ≐ 1 ∧ d ^ 2 * deriv (retTime m) (d * R) ≐ 1 := by
  obtain ⟨a, b, ha, h⟩ := pos_window hR hc
  obtain ⟨r, hr, hn⟩ := isCompact_Icc.exists_near h
  have p := ha.trans_le hr.1
  have hd := near_zero hs
  have md := hd.mul (.const m)
  rw [zero_mul] at md
  have tiny : Ev (∀ᶠ v in 𝓝 R, Tiny m (d * v)) := by
    have l := (Near.const (20000 * m)).mul (hd.mul hn)
    rw [zero_mul, mul_zero] at l
    filter_upwards [hp, hR, l.ev_lt (.const 1) zero_lt_one] with i dp rp sm
    have c : ContinuousAt (fun v => 20000 * m * (d * v)) R := by fun_prop
    filter_upwards [lt_mem_nhds rp, c.eventually (gt_mem_nhds sm)] with v vp vs
    exact ⟨mul_pos dp vp, hm, vs⟩
  have e : Ev ((fun v => d * retTime m (d * v)) =ᶠ[𝓝 R] retTime (d * m)) := by
    filter_upwards [hp, tiny] with i ip it
    exact it.mono fun _ => Tiny.scale ip
  have f := (Tiny.flat p).profile
  refine ⟨(profile_estimate f hn hp hd hm).1.congr e, ?_, ?_⟩
  · have l : Near (𝓝 (retTime 0 r)) (retTime (d * m) R) :=
      (md.prodMk hn).map_nhds f.continuous
    refine unit (l.congr ?_) ?_
    · filter_upwards [e] with i hi using hi.eq_of_nhds.symm
    rw [Tiny.ret_flat p]; exact neg_ne_zero.mpr (inv_ne_zero p.ne')
  · have l : Near (𝓝 (deriv (retTime 0) r)) (deriv (retTime (d * m)) R) :=
      ((md.prodMk hn).map_nhds f.fd.continuous).clm_apply (.const 1)
    refine unit (l.congr ?_) ?_
    · filter_upwards [e, tiny] with i ie it
      rw [← ie.deriv_eq]
      have hr := it.self_of_nhds.profile.cd
      have h := (hr.differentiableAt (by decide)).hasDerivAt
      refine ((h.comp R ((hasDerivAt_id' R).const_mul d)).const_mul d).deriv.trans ?_
      rarith
    rw [(Tiny.flat p).slope]
    exact (div_pos (Tiny.flat p).rate_pos (pow_pos p _)).ne'

namespace Collar

variable {l : Leg} (k : Collar l)

lemma zone_smul {d : ℝ} (hd : 0 < d) (hy : y ∈ k.rig.zonePlus) :
    d • y ∈ k.rig.zonePlus := by
  rw [k.zone_iff] at hy ⊢
  rw [sp_smul, ratioY_smul hd]
  exact ⟨smul_ne_zero hd.ne' hy.1, hy.2⟩

lemma near_angle {y : Hy (V 4)} (hy : Ev (y ∈ k.rig.zonePlus)) (hg : gap y ≐ 1) :
    ∃ v, Angle v ∧ Near (𝓝 v) y := by
  have a : Ev (Angle y) := by
    filter_upwards [hy] with i h using (k.zone_band h).angle
  have p : Ev (0 < gap y) := by
    filter_upwards [a] with i h using h.gap_pos
  obtain ⟨u, v, hu, h⟩ := pos_window p hg
  obtain ⟨w, hw, n⟩ := (compact_angle hu v).exists_near (x := y) (by
    filter_upwards [a, h] with i ha hb using ⟨ha, hb⟩)
  exact ⟨w, hw.1, n⟩

variable [Static.API] [CurvatureAPI] [GeometryAPI] [GaugeAPI]

lemma estimates (d : Hy ℝ) (y : Hy (V 4)) (hp : Ev (0 < d)) (hs : d ≺ 1)
    (hy : Ev (y ∈ k.rig.zonePlus)) (hg : gap y ≐ 1) :
    AllJetAt .base (d ^ (0.8 : ℝ)) (fun v =>
      boostA d (Cartan.pullback k.rig.A0 k.rig.YZ (d • v)) - k.rig.flat) y ∧
    AllJetAt .base (d ^ (0.8 : ℝ)) (fun v =>
      boostI d (k.rig.I0 (k.rig.YZ (d • v))) - k.rig.flatI v) y := by
  obtain ⟨w, a, n⟩ := k.near_angle hy hg
  have hd := near_zero hs
  have buffer : Ev (∀ᶠ v in 𝓝 y, d • v ∈ k.rig.buffer) := by
    have l := hd.mul (n.map_nhds continuous_gap.continuousAt)
    rw [zero_mul] at l
    filter_upwards [hp, hy, l.ev_lt (.const _) (add_pos k.cap_pos k.κ_pos)] with i dp hz hl
    have c : ContinuousAt (fun v => d • v) y := by fun_prop
    exact c.eventually (k.rig.isOpen_buffer.mem_nhds
      ⟨k.zone_smul dp hz, show gap (d • y) < _ by rw [gap_smul dp.le]; exact hl⟩)
  obtain ⟨p, q⟩ := model_profile a
  obtain ⟨e, f⟩ := k.model_flat a
  constructor
  · apply (profile_estimate p n hp hd k.leg.mass).2.congr
    filter_upwards [hp, buffer, n.ev e.eventually_nhds] with i dp hi ei
    filter_upwards [hi, ei] with v hv ev
    rw [(k.scale_model dp hv).1, ev]
  · apply (profile_estimate q n hp hd k.leg.mass).2.congr
    filter_upwards [hp, buffer, n.ev f.eventually_nhds] with i dp hi ei
    filter_upwards [hi, ei] with v hv ev
    rw [(k.scale_model dp hv).2, ev]

/-! ## Assembly -/

public lemma good [SecondAPI] : k.rig.Good where
  isOpen := k.c.open_U
  lower := k.lower
  upper := k.upper
  sub := k.sub
  time_lt _ := k.time_lt
  compact _ := k.domain_compact
  radial _ h _ := k.star h
  regular _ := k.regular_lift
  sliced _ h := (k.times h).1
  normal _ h := (k.vac h).normal
  cd_I0 _ := k.cd_I
  parallel _ h := (k.vac h).parallel
  null _ h := (k.vac h).normEq
  dense _ := k.dense
  positive _ h := k.positive_inside (k.sub h.1) h.2
  g_tip := k.g_tip
  I_tip := k.I_tip
  zero _ h := k.zero_scri (k.sub (k.lower h)) h
  dΩ _ h := k.d_scri (k.sub (k.lower h)) h
  ruled _ h := k.ruled (k.sub (k.lower h)) h
  cd_F _ := k.cd_F_rig
  F_pos _ h := k.F_face (k.scri_face (k.lower h) h)
  local_iff _ := k.shape
  temporal _ h := (k.times (k.sub h)).2
  slope _ h := k.slope (k.sub h)
  surface := k.surface
  cd_σ := k.cd_σ
  embedding := k.embedding_rank.1
  rank := k.embedding_rank.2
  wall_pos := k.wall_pos
  wall_lt := k.wall_lt
  a_lt := k.a_lt
  cap_pos := k.cap_pos
  cap_lt := k.cap_lt
  κ_pos := k.κ_pos
  margin := k.margin
  cd_YZ _ := k.cd_YZ
  det_YZ _ := k.det_YZ
  maps_YZ _ := k.lands_Z
  inj_YZ := k.inj_YZ
  cone_YZ _ := k.cone_YZ
  scri_YZ _ := k.scri_YZ
  F_YZ _ := k.F_YZ
  K_tail := k.domain_tail
  σ_tail := k.σ_tail
  sky := k.sky
  det_ψ _ := k.det_ψ
  stationary := k.stationary_of (ret_estimate k.leg.mass)
  flat_good := (regular_canon (k := ∞) (flat_framed 0)).good
  flat_metric := (flat_framed 0).canon_metric
  flat_dual := (flat_framed 0).canon_Y
  flat_boost _ h := flat_fixed h.ne'
  estimates := k.estimates

end Collar
end Leg

public theorem rig_provider [LegAPI] [Static.API] [CurvatureAPI] [SecondAPI] [SurfaceAPI]
    [GeometryAPI] [GaugeAPI] : RigAPI where
  exists_rig q := by
    obtain ⟨l, h, e⟩ := LegAPI.leg q
    obtain ⟨k⟩ := h.collar
    exact ⟨k.rig, k.good, k.data.trans e⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.NP.rig_provider

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP
