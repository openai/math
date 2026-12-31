module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.Mass
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Long.CatAlgebra
import OAI.Analysis.VectorCalculus.RayIntegrals
import OAI.Analysis.AsymptoticField.JetScale

/-!
# Vertical primitive via the Poincaré inequality
-/

open OAI.Analysis.AsymptoticField AnalyticDisc
open ConormalBounds OAI.Analysis.VectorCalculus
open scoped StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

/-!
## Elongated boxes and vertical uniqueness

A cat-map elongated box of lengths of norms $H^{-1},H$ ($H>0$ arbitrary)
covers the meridian torus. Difference quotients along its radii give a
Poincaré bound involving the geometric mean of the two directional costs.
This will serve several purposes:

* uniqueness of zero-mean vertical primitive;
* coarse stability;
* sharp bounds for the primitive in sup and in $L^2$ together with
  conormal interpolation.

Paper II A5 (vertical primitives in folding).
-/

namespace HarmonicTransfer.FoldingLayer
open Analysis.AsymptoticField Meridian Long Set
variable [Scale]

open scoped FastCol
open IsUltrametricDist

section Elongation

variable {f : Lab → 𝓡}

theorem intervalIntegral_line (hf : Regular f) (d x : Lab) :
    intervalIntegral 0 1 (fun t => cv (fun _ => d) f (x + t • d)) = f (x + d) - f x := by
  rw [← dirDerivWithin_cv]
  exact intervalIntegral_dirDerivWithin_segment hf.ni hf.diff (fun _ _ => trivial)

theorem mass_translate_sub (hf : Regular f) (hp : Per f) (d : Lab) :
    mass (fun x => f (x + d) - f x) ≤ mass (cv (fun _ => d) f) := by
  have hn := (regular_cv hf (.const d)).ni
  rw [← funext (intervalIntegral_line hf d)]
  apply mass_intervalIntegral
  · exact hn.after (NearlyInternalOn.id.fst.add (NearlyInternalOn.id.snd.smul (.const d)))
  · intro y _
    simp only [add_comm _ (y • d)]
    exact (mass_translate hn (hp.cv (.const _)) _).le

private theorem box_shift (hp : Per f) {H : ℝ} (hH : 0 < H) (p : Plane) :
    ∃ (d : Lab) (a b : 𝓡), ‖a‖ ≤ H⁻¹ ∧ ‖b‖ ≤ H ∧
      (∀ x, f (x + loc p 0) = f (x + d)) ∧
      cv (fun _ => d) f = fun x => a * uu f x + b * vv f x := by
  obtain ⟨a, b, ha, hb, h⟩ := cat_approx hH p
  refine ⟨a • asymptoticUnitVec 0 + b • asymptoticUnitVec 2, a, b, ha, hb, fun x => hp.sub ?_, ?_⟩
  · rw [add_sub_add_left_eq_sub]
    constructor
    · simpa [sub_sub] using h
    · simp [asymptoticUnitVec]
  · funext x; simp [cv, uu, vv]

private theorem box_center (hf : NearlyInternal f) (hp : Per f) (hav : av f = 0) (x) :
    -f x = square.intR (fun p => f (x + loc p 0) - f x) := by
  rw [square.intR_sub, ← bar_int hf hp, bar, hav]
  simp [square.intR_const]

-- Scalar optimization, also when one bound is zero.
omit [Scale] in
open Filter Topology in
private theorem geometric {M A B : ℝ} (hm : 0 ≤ M) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (h : ∀ H > (0 : ℝ), M ≤ max (H⁻¹ * A) (H * B)) :
    M ^ 2 ≤ A * B := by
  rcases hm.eq_or_lt with hm | hm
  · rw [← hm]
    simpa using mul_nonneg ha hb
  have k : M ≤ A / M * B := by
    have hc : Continuous (fun H => H * B) := by fun_prop
    refine ge_of_tendsto (hc.continuousWithinAt (s := Ioi (A / M))) ?_
    filter_upwards [self_mem_nhdsWithin] with H hH
    have hp := lt_of_le_of_lt (div_nonneg ha hm.le) (mem_Ioi.mp hH)
    have he : H⁻¹ * A < M := (inv_mul_lt_iff₀ hp).mpr ((div_lt_iff₀ hm).mp hH)
    exact (le_max_iff.mp (h H hp)).resolve_left he.not_ge
  rwa [div_mul_eq_mul_div, le_div_iff₀ hm, ← sq] at k

theorem poincare (hf : Regular f) (hp : Per f) (hav : av f = 0) {A B : ℝ}
    (hu : ∀ x, ‖uu f x‖ ≤ A) (hv : ∀ x, ‖vv f x‖ ≤ B) (x) :
    ‖f x‖ ^ 2 ≤ A * B := by
  refine geometric (norm_nonneg _) ((norm_nonneg _).trans (hu x))
    ((norm_nonneg _).trans (hv x)) fun H hH => ?_
  rw [← norm_neg, box_center hf.ni hp hav]
  have hn : NearlyInternal (fun p => f (x + loc p 0) - f x) :=
    (hf.ni.after ((NearlyInternalOn.const x).add (niOn_loc .id (.const 0)))).sub (.const _)
  refine norm_square_int hn fun p => ?_
  obtain ⟨d, a, b, ha, hb, e, k⟩ := box_shift hp hH p
  rw [e]
  refine hf.step_univ (fun _ _ => ?_)
  rw [dirDerivWithin_cv, k]
  refine (norm_add_le_max ..).trans (max_le_max ?_ ?_)
  · rw [norm_mul]
    exact mul_le_mul ha (hu _) (norm_nonneg _) (inv_nonneg.mpr hH.le)
  · rw [norm_mul]
    exact mul_le_mul hb (hv _) (norm_nonneg _) hH.le

theorem poincare_mass (hf : Regular f) (hp : Per f) (hav : av f = 0) :
    mass f ^ 2 ≤ mass (uu f) * mass (vv f) := by
  refine geometric (mass_nonneg _) (mass_nonneg _) (mass_nonneg _) fun H hH => ?_
  let A := max (H⁻¹ * mass (uu f)) (H * mass (vv f))
  have hA : 0 ≤ A := le_max_of_le_right (mul_nonneg hH.le (mass_nonneg _))
  change _ ≤ A
  rw [← mass_neg f, funext (box_center hf.ni hp hav)]
  refine mass_int _ square_mass ?_ hA ?_
  · exact (hf.ni.after (NearlyInternalOn.id.fst.add
      (niOn_loc NearlyInternalOn.id.snd (.const 0)))).sub
      (hf.ni.after NearlyInternalOn.id.fst)
  intro p _
  obtain ⟨d, a, b, ha, hb, e, k⟩ := box_shift hp hH p
  simp_rw [e]
  apply (mass_translate_sub hf hp d).trans
  rw [k]
  have nu := (regular_uu hf).ni
  have nv := (regular_vv hf).ni
  apply (mass_add ((NearlyInternalOn.const a).mul nu) ((NearlyInternalOn.const b).mul nv)).trans
  rw [mass_const_mul, mass_const_mul]
  exact max_le_max (mul_le_mul_of_nonneg_right ha (mass_nonneg _))
    (mul_le_mul_of_nonneg_right hb (mass_nonneg _))

theorem eq_zero_vertical (hf : Regular f) (hp : Per f) (hav : av f = 0) (hv : vv f = 0) :
    f = 0 := by
  obtain ⟨x, hx⟩ := hp.uu.exists_norm_max (regular_uu hf).ni
  funext y
  have h := poincare hf hp hav hx (B := 0) (by simp [hv]) y
  simpa using h

end Elongation

section Vertical

variable {f g g' : Lab → 𝓡}

theorem vertical_unique (hf : Regular f) (hg : Regular g) (hp : Per f) (hq : Per g)
    (hav : av f = av g) (hv : vv f = vv g) :
    f = g := by
  apply sub_eq_zero.mp
  change (fun x => f x - g x) = 0
  refine eq_zero_vertical (hf.sub hg) (hp.sub' hq) ?_ ?_
  · funext θ
    rw [av_sub, hav, sub_self]
    rfl
  · funext x
    rw [vv_sub hf hg, hv, sub_self]
    rfl

theorem IsPrim.unique (h : IsPrim f g) (h' : IsPrim f g') : g = g' :=
  vertical_unique h.reg h'.reg h.per h'.per (h.av_zero.trans h'.av_zero.symm)
    (funext fun x => (h.vv_eq x).trans (h'.vv_eq x).symm)

theorem IsPrim.prim_eq (h : IsPrim f g) : prim f = g :=
  IsPrim.unique (Classical.epsilon_spec (p := IsPrim f) ⟨g, h⟩) h

theorem isPrim_vv (hg : Regular g) (hp : Per g) :
    IsPrim (vv g) (fun x => g x - bar g x) where
  reg := hg.sub (regular_bar hg hp)
  per := hp.sub' hp.bar
  av_zero := funext fun θ => by
    rw [av_sub, av_bar, sub_self]; rfl
  vv_eq x := by rw [vv_sub hg (regular_bar hg hp), vv_bar, av_vv hg hp]; rfl

theorem prim_vv (hg : Regular g) (hp : Per g) :
    prim (vv g) = fun x => g x - bar g x :=
  (isPrim_vv hg hp).prim_eq

theorem IsPrim.const_mul (h : IsPrim f g) (c) :
    IsPrim (fun x => c * f x) (fun x => c * g x) where
  reg := (RegularOn.const c).mul h.reg
  per := (Per.const c).mul h.per
  av_zero := funext fun θ => by rw [av_const_mul, h.av_zero]; simp
  vv_eq x := by rw [vv_const_mul, h.vv_eq, mul_sub, av_const_mul]

theorem IsPrim.translate (h : IsPrim f g) (hf : NearlyInternal f) (hp : Per f) (x) :
    IsPrim (fun y => f (x + y)) (fun y => g (x + y)) where
  reg := h.reg.after ((RegularOn.const x).add RegularOn.id)
  per := fun y d hd => by simpa only [add_assoc] using h.per (x + y) d hd
  av_zero := funext fun θ => by rw [av_translate h.reg.ni h.per, h.av_zero]; rfl
  vv_eq y := by
    rw [av_translate hf hp]
    simpa only [vv, cv, fderiv_comp_add_left, Pi.add_apply] using h.vv_eq (x + y)

theorem IsPrim.axisym (h : IsPrim f g) (hf : NearlyInternal f) (hp : Per f) (ha : Axisym f) :
    Axisym g := by
  intro x θ
  have k := h.translate hf hp (θ • asymptoticUnitVec 1)
  simp only [add_comm (θ • (asymptoticUnitVec 1 : Lab)), ha _ θ] at k
  exact congrFun (k.unique h) x

theorem IsPrim.negBlink (h : IsPrim f g) (hf : NearlyInternal f) (hp : Per f) :
    IsPrim (fun x => -f (blink x)) (fun x => g (blink x)) where
  reg := h.reg.after regular_blink
  per := h.per.blink
  av_zero := funext fun θ => by rw [av_blink h.reg.ni h.per, h.av_zero]
  vv_eq x := by
    rw [vv_blink h.reg, h.vv_eq, av_neg, av_blink hf hp, blink_1]
    abel

theorem IsPrim.ofBlink (h : IsPrim f g) (hf : NearlyInternal f) (hp : Per f) :
    IsPrim (fun x => f (blink x)) (fun x => -g (blink x)) := by
  simpa using (h.negBlink hf hp).const_mul (-1)

theorem IsPrim.even (h : IsPrim f g) (hf : NearlyInternal f) (hp : Per f)
    (ho : ∀ x, f (blink x) = -f x) (x) :
    g (blink x) = g x := by
  have k := h.negBlink hf hp
  simp only [ho, neg_neg] at k
  exact congrFun (k.unique h) x

theorem IsPrim.vv_odd (h : IsPrim f g) (hf : NearlyInternal f) (hp : Per f)
    (ho : ∀ x, f (blink x) = -f x) :
    vv g = f := by
  ext x
  rw [h.vv_eq, av_odd hf hp ho]
  simp

theorem IsPrim.angle (h : IsPrim f g) {T : 𝓡 → 𝓡} (ht : Regular T)
    (hp : ∀ θ t, t ∈ cInt → T (θ + t) - T θ ∈ cInt) :
    IsPrim (fun x => f (loc (foot x) (T (x 1)))) (fun x => g (loc (foot x) (T (x 1)))) := by
  let F (x : Lab) := loc (foot x) (T (x 1))
  have hr : Regular (fun x => g (F x)) :=
    h.reg.after (regularOn_loc (RegularOn.id.clm _) (ht.after (RegularOn.id.apply 1)))
  have k (f : Lab → 𝓡) (θ) : av (fun x => f (F x)) θ = av f (T θ) :=
    av_angle (fun _ => foot_loc ..) (fun _ => rfl) θ
  change IsPrim (fun x => f (F x)) (fun x => g (F x))
  refine ⟨hr, fun x d hd => h.per.sub ?_, funext fun θ => ?_, fun x => ?_⟩
  · exact ⟨by simpa [F] using hd.1, hp _ _ hd.2⟩
  · rw [k, h.av_zero]
    rfl
  · rw [k]
    change _ = f (F x) - av f (F x 1)
    rw [← h.vv_eq]
    have s (t : 𝓡) : F (x + t • asymptoticUnitVec 2) = F x + t • asymptoticUnitVec 2 := by
      exact lab_ext (by simp [F]) (by simp [F, asymptoticUnitVec])
    unfold vv cv
    rw [← (hr.regAt Filter.univ_mem).diff.lineDeriv_eq_fderiv,
      ← (h.reg.regAt Filter.univ_mem).diff.lineDeriv_eq_fderiv]
    simp only [lineDeriv, s]

end Vertical

/-!
## Coarse construction of the primitive

Use sawtooth integration along a vertical line of length of norm tending
to infinity; vertical derivative returns the input minus the corresponding
long average. This converges modulo the meridian constant, by soft bounds
using the cat-map Poincaré estimate. Same construction is nearly internal
and preserves analytic discs (parameters may enter the input).

Paper II A5; second half sharp estimates.
-/

section CoarseSolve
open Filter Topology

variable {f g : Lab → 𝓡} {r A B : ℝ}

namespace Coarse

theorem le (hf : Coarse r f A) (x) : ‖f x‖ ≤ A :=
  (hf.jet x).norm

theorem nonneg (hf : Coarse r f A) : 0 ≤ A :=
  (norm_nonneg _).trans (hf.le 0)

theorem interp (hf : Coarse r f A) (h : ∀ x, ‖f x‖ ≤ B) :
    Coarse r f B :=
  { hf with
    jet := fun x => hf.reg.interp isOpen_univ Subset.rfl JetThick.univ.step
      (fun y _ => hf.jet y) (fun y _ => h y) x trivial }

theorem sub (hf : Coarse r f A) (hg : Coarse r g A) :
    Coarse r (fun x => f x - g x) A :=
  ⟨hf.pos, hf.reg.sub hg.reg, hf.per.sub' hg.per,
    fun x => by simpa using (hf.jet x).sub (hg.jet x)⟩

theorem const_mul (hf : Coarse r f A) (c) :
    Coarse r (fun x => c * f x) (‖c‖ * A) :=
  ⟨hf.pos, (RegularOn.const c).mul hf.reg, (Per.const c).mul hf.per,
    fun x => (JetBound.const c).mul (hf.jet x)⟩

theorem overline (hf : Coarse r f A) : Coarse r (bar f) A :=
  ⟨hf.pos, regular_bar hf.reg hf.per, hf.per.bar, cjet_bar hf.reg hf.per hf.jet⟩

private theorem norm_uu (hf : Coarse r f A) (x) : ‖uu f x‖ ≤ r⁻¹ * A := by
  have sub : Metric.closedBall (0 : Lab) r ⊆ {d | ‖d‖ ≤ r} :=
    fun _ h => by simpa [Metric.mem_closedBall] using h
  simpa only [dirDerivWithin_cv, norm_asymptoticUnitVec, one_mul, div_eq_inv_mul] using!
    ((hf.jet x).dirDerivWithin_of_ball_subset hf.pos sub (asymptoticUnitVec 0)).norm

/-- Coarse vertical stability. The bound on the other derivative
can be taken from the output norm itself. -/
theorem improve_vv (hf : Coarse r f A) (hav : av f = 0) (hv : ∀ x, ‖vv f x‖ ≤ B) :
    Coarse r f (r⁻¹ * B) := by
  obtain ⟨x, hx⟩ := hf.per.exists_norm_max hf.reg.ni
  refine hf.interp fun y => (hx y).trans ?_
  rcases (norm_nonneg (f x)).eq_or_lt with h | h
  · exact h.ge.trans (mul_nonneg (inv_nonneg.mpr hf.pos.le) ((norm_nonneg _).trans (hv x)))
  rw [← mul_le_mul_iff_right₀ h, ← sq, ← mul_assoc, mul_comm _ r⁻¹]
  exact poincare hf.reg hf.per hav (hf.interp hx).norm_uu hv x

private theorem jet_translate (hf : Coarse r f A) (y x) :
    JetBound {d | ‖d‖ ≤ r} (fun u => f (u + y)) x A := by
  refine ⟨(hf.reg.after (RegularOn.id.add (.const y))).regAt univ_mem, fun vs hv => ?_⟩
  rw [cds_comp_add_right]
  exact (hf.jet _).bound vs hv

end Coarse

namespace Sweep

def K (d : Lab) (w : 𝓡 → 𝓡) (f : Lab → 𝓡) (x : Lab) :=
  intervalIntegral 0 1 fun t => w t * f (x + t • d)

section Calculus

variable (d : Lab) {w : 𝓡 → 𝓡}

private theorem regular_body (hf : Regular f) (hw : Regular w) :
    Regular (fun p : Lab × 𝓡 => w p.2 * f (p.1 + p.2 • d)) :=
  (hw.after RegularOn.id.snd).mul (hf.after (RegularOn.id.fst.add (RegularOn.id.snd.smul (.const d))))

private theorem coarse_K (hf : Coarse r f A) (hw : Regular w)
    (hw' : ∀ t ∈ uIcc 0 1, ‖w t‖ ≤ 1) : Coarse r (K d w f) A := by
  have hr := regular_body d hf.reg hw
  refine ⟨hf.pos, hr.onSet.intervalIntegral_const_open isOpen_univ, fun x h hh => ?_, fun x => ?_⟩
  · refine intervalIntegral_congr fun t _ => ?_
    rw [add_right_comm x h, hf.per _ _ hh]
  · have hj (t) (ht : t ∈ uIcc 0 1) :
        JetBound {u | ‖u‖ ≤ r} (fun y => w t * f (y + t • d)) x A :=
      ((JetBound.const _).mul (hf.jet_translate _ _)).mono
        (mul_le_of_le_one_left hf.nonneg (hw' t ht))
    simpa [K] using! JetBound.ci hr.onSet isOpen_univ (mem_univ x) hj

private theorem cv_K (hf : Regular f) (hw : Regular w) (x) :
    cv (fun _ => d) (K d w f) x = K d w (cv (fun _ => d) f) x := by
  have e := RegularOn.cds_intervalIntegral_const_open (a := 0)
    (b := 1) (f := fun x t => w t * f (x + t • d))
    (regular_body d hf hw).onSet isOpen_univ (mem_univ x) [d]
  simp only [cds_cv, cv_const_mul] at e
  refine e.trans (intervalIntegral_congr fun t _ => ?_)
  simp only [cv, fderiv_comp_add_right]

private theorem cv_plain (hf : Regular f) (x) :
    cv (fun _ => d) (K d (fun _ => 1) f) x = f (x + d) - f x := by
  rw [cv_K d hf (.const _), K]
  simp [intervalIntegral_line hf]

private theorem weight_regular : Regular (fun t : 𝓡 => t - 1) :=
  RegularOn.id.sub (.const _)

private theorem weight_norm (t : 𝓡) (ht : t ∈ uIcc 0 1) : ‖t - 1‖ ≤ 1 := by
  rw [uIcc_of_le zero_le_one] at ht
  exact um_sub (col_unit_le ht) norm_one.le

private theorem cv_saw (hf : Regular f) (x) :
    cv (fun _ => d) (K d (fun t => t - 1) f) x = f x - K d (fun _ => 1) f x := by
  rw [cv_K d hf weight_regular]
  have h : NearlyInternalOn (fun t : 𝓡 => x + t • d) (uIcc 0 1) :=
    (NearlyInternalOn.const x).add (NearlyInternalOn.id.smul (.const d))
  simpa [K] using intervalIntegral_parts weight_regular.ni.onSet (.const 1)
    (hf.ni.after h) ((regular_cv hf (.const d)).ni.after h)
    (fun t _ => ((hasDerivAt_id' t).sub_const 1).hasDerivWithinAt)
    (fun t _ => ((hf.regAt univ_mem).diff.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_add_smul t x d)).hasDerivWithinAt)

end Calculus

def plain (H : 𝓡) := K (H • asymptoticUnitVec 2) (fun _ => 1)
def saw (H : 𝓡) := K (H • asymptoticUnitVec 2) (fun t => t - 1)

/-- Sawtooth approximant, normalized to zero mean. -/
def approx (H : 𝓡) (f : Lab → 𝓡) (x : Lab) := H * (saw H f x - bar (saw H f) x)

section Bounds

variable (H : 𝓡) (hf : Coarse r f A)
include hf

private theorem coarse_plain : Coarse r (plain H f) A :=
  coarse_K _ hf (.const _) (by simp)

private theorem coarse_saw : Coarse r (saw H f) A :=
  coarse_K _ hf weight_regular weight_norm

theorem vv_approx (x) : vv (approx H f) x = f x - plain H f x := by
  have h := (coarse_saw H hf)
  unfold approx
  rw [vv_const_mul, vv_sub h.reg h.overline.reg, vv_bar]
  simpa [vv, cv, saw, plain] using cv_saw (H • asymptoticUnitVec 2) hf.reg x

omit hf in
theorem av_approx : av (approx H f) = 0 := by
  funext θ
  unfold approx
  rw [av_const_mul, av_sub, av_bar]
  simp

theorem coarse_approx : Coarse r (approx H f) (r⁻¹ * A) := by
  have h := coarse_saw H hf
  refine ((h.sub h.overline).const_mul H).improve_vv (av_approx H) ?_
  intro x
  change ‖vv (approx H f) x‖ ≤ _
  rw [vv_approx H hf]
  exact (hf.sub (coarse_plain H hf)).le x

private theorem av_plain : av (plain H f) = av f := by
  have h := coarse_approx H hf
  have k := av_vv h.reg h.per
  rw [funext (vv_approx H hf)] at k
  funext θ
  symm
  rw [← sub_eq_zero, ← av_sub, k]
  rfl

theorem plain_sub (hne : H ≠ 0) :
    Coarse r (fun x => plain H f x - bar f x) (r⁻¹ * (A / ‖H‖)) := by
  have h := coarse_plain H hf
  have hb := hf.overline
  refine (h.sub hb).improve_vv ?_ ?_
  · funext θ
    rw [av_sub, av_bar, av_plain H hf, sub_self]
    rfl
  · intro x
    rw [vv_sub h.reg hb.reg, vv_bar, Pi.zero_apply, sub_zero,
        le_div_iff₀' (norm_pos_iff.mpr hne), ← norm_smul]
    have e : H • vv (plain H f) x = f (x + H • asymptoticUnitVec 2) - f x := by
      simpa only [vv, cv, plain, map_smul] using cv_plain (H • asymptoticUnitVec 2) hf.reg x
    rw [e]
    exact um_sub (hf.le _) (hf.le x)

theorem vv_sub_err (hne : H ≠ 0) (x) :
    ‖vv (approx H f) x - (f x - bar f x)‖ ≤ r⁻¹ * (A / ‖H‖) := by
  rw [vv_approx H hf, sub_sub_sub_cancel_left, norm_sub_rev]
  exact (plain_sub H hf hne).le x

end Bounds

def len (n : ℕ) : 𝓡 := cpowN n

private theorem len_ne (n) : len n ≠ 0 := (cpowN_pos _).ne'

private theorem tendsto_rate :
    Tendsto (fun n => r⁻¹ * (A / ‖len n‖)) atTop (𝓝 0) := by
  have h : Tendsto (fun n => ‖len n‖) atTop atTop := by
    simp only [len, norm_cpowN]
    exact Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop
  simpa using (tendsto_const_nhds.div_atTop h).const_mul r⁻¹

/-- Uniformly Cauchy even with parameters: the vertical derivatives converge
uniformly and we have the Poincaré improvement. -/
private theorem uc {I : Type} {s : Set I} {f : I → Lab → 𝓡}
    (h : ∀ i ∈ s, Coarse r (f i) A) (x : I → Lab) :
    UniformCauchySeqOn (fun n i => approx (len n) (f i) (x i)) atTop s := by
  refine Metric.uniformCauchySeqOn_iff.mpr fun ε he => ?_
  let err n := r⁻¹ * (A / ‖len n‖)
  have : Tendsto (fun n => r⁻¹ * err n) atTop (𝓝 0) := by
    simpa using (tendsto_rate (r := r) (A := A)).const_mul r⁻¹
  obtain ⟨N, hN⟩ := eventually_atTop.mp (this.eventually (gt_mem_nhds he))
  refine ⟨N, fun m hm n hn i hi => ?_⟩
  have hf := h i hi
  have c k := coarse_approx (len k) hf
  have hlt : r⁻¹ * max (err m) (err n) < ε :=
    (max_rec (p := fun e => r⁻¹ * e < ε) (fun _ => hN m hm) (fun _ => hN n hn))
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ((((c m).sub (c n)).improve_vv ?_ ?_).le _) hlt
  · funext θ
    rw [av_sub, av_approx _, av_approx _, sub_self]
    rfl
  · intro y
    rw [vv_sub (c m).reg (c n).reg,
      ← sub_sub_sub_cancel_right _ _ (f i y - bar (f i) y)]
    exact um_sub (le_max_of_le_left (vv_sub_err _ hf (len_ne m) _))
      (le_max_of_le_right (vv_sub_err _ hf (len_ne n) _))

theorem solve (hf : Coarse r f A) :
    IsPrim f (prim f) ∧ Coarse r (prim f) (r⁻¹ * A) ∧
    ∀ x, Tendsto (fun n => approx (len n) f x) atTop (𝓝 (prim f x)) := by
  have hc : UniformCauchySeqOn (fun n => approx (len n) f) atTop univ :=
    uc (fun _ _ => hf) id
  choose g htg using fun x => cauchySeq_tendsto_of_complete (hc.cauchySeq (mem_univ x))
  have ht := hc.tendstoUniformlyOn_of_tendsto fun x _ => htg x
  have hb : {d : Lab | ‖d‖ ≤ r} ∈ 𝓝 0 := um_box_mem_nhds hf.pos
  have h n := coarse_approx (len n) hf
  obtain ⟨hr, hj, hd⟩ := regularOn_limit_cjet isOpen_univ hb JetThick.univ.step
    (fun n => (h n).reg) (fun n x _ => (h n).jet x) ht
  have hp := Per.limit (fun n => (h n).per) ht
  have ha : av g = 0 := by
    funext θ
    apply norm_le_zero_iff.mp
    apply le_of_forall_gt_imp_ge_of_dense
    intro ε he
    obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.mp ht ε he).exists
    have k := norm_av (A := ε) (hr.ni.sub (h n).reg.ni)
      (fun x => by rw [← dist_eq_norm]; exact (hn x trivial).le) θ
    rw [av_sub, av_approx _, Pi.zero_apply, sub_zero] at k
    exact k
  have hg : IsPrim f g := by
    refine ⟨hr, hp, ha, fun x => ?_⟩
    have h1 := (hd [asymptoticUnitVec 2]).tendsto_at (mem_univ x)
    simp only [cds_cv] at h1
    apply tendsto_nhds_unique h1
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
      (fun n => vv_sub_err _ hf (len_ne n) x) tendsto_rate)
  rw [hg.prim_eq]
  exact ⟨hg, ⟨hf.pos, hr, hp, fun x => hj x trivial⟩, htg⟩

end Sweep

open Sweep

theorem prim_ni {X : Type} {X₀ : ℕ → Type} [Model X X₀] {s : Set X}
    {f : X → Lab → 𝓡} (hc : ∀ z ∈ s, Coarse r (f z) A)
    (hf : NearlyInternalOn (Function.uncurry f) (s ×ˢ univ)) :
    NearlyInternalOn (fun p => prim (f p.1) p.2) (s ×ˢ univ) := by
  apply niOn_of_tendstoUniformlyOn (F := fun n p => approx (len n) (f p.1) p.2)
  · intro n
    have h : NearlyInternalOn (fun p => saw (len n) (f p.1) p.2) (s ×ˢ univ) := by
      unfold saw K
      apply NearlyInternalOn.intervalIntegral_const
      exact (NearlyInternalOn.id.snd.sub (.const _)).mul (hf.comp
        (NearlyInternalOn.id.fst.fst.prod
          (NearlyInternalOn.id.fst.snd.add (NearlyInternalOn.id.snd.smul (.const _))))
        (fun _ hp => ⟨hp.1.1, trivial⟩))
    have hb (g : X → Lab → 𝓡) (hg : NearlyInternalOn (fun p => g p.1 p.2) (s ×ˢ univ)) :
        NearlyInternalOn (fun p => bar (g p.1) p.2) (s ×ˢ univ) := by
      unfold bar
      refine niOn_av ?_ (NearlyInternalOn.id.snd.apply 1)
      exact hg.comp (NearlyInternalOn.id.fst.fst.prod NearlyInternalOn.id.snd)
        (fun _ hp => ⟨hp.1.1, trivial⟩)
    unfold approx
    exact (NearlyInternalOn.const _).mul (h.sub (hb (fun z => saw (len n) (f z)) h))
  · exact (uc (fun _ hp => hc _ hp.1) Prod.snd).tendstoUniformlyOn_of_tendsto
      (fun _ hp => (solve (hc _ hp.1)).2.2 _)

private theorem bdisc_intervalIntegral_unit {f : 𝓡 → 𝓡 → 𝓡}
    (hf : ∀ t ∈ uIcc 0 1, BDisc (fun z => f z t) A)
    (hn : ∀ z, ‖z‖ < 1 → NearlyInternal (f z)) :
    BDisc (fun z => intervalIntegral 0 1 (f z)) A := by
  simpa using BDisc.ci hf (fun z hz => (hn z hz).onSet)

theorem bdisc_av {f : 𝓡 → Lab → 𝓡}
    (hf : ∀ x, BDisc (fun z => f z x) A)
    (hn : ∀ z, ‖z‖ < 1 → NearlyInternal (f z)) (θ) :
    BDisc (fun z => av (f z) θ) A := by
  have h z hz := (hn z hz).after (niOn_loc (s := (univ : Set 𝓡) ×ˢ univ)
    NearlyInternalOn.id (.const θ))
  apply BDisc.congr (he := fun z hz => (square_int ((h z hz).mono (by simp))).symm)
  apply bdisc_intervalIntegral_unit
  · exact fun x _ => bdisc_intervalIntegral_unit (fun _ _ => hf _) (fun z hz =>
      (h z hz).holdLeft (mem_univ x))
  · intro z hz
    apply NearlyInternalOn.intervalIntegral_const
    exact (h z hz).mono (prod_mono Subset.rfl (subset_univ _))

theorem prim_disc {f : 𝓡 → Lab → 𝓡}
    (hc : ∀ z, ‖z‖ < 1 → Coarse r (f z) A)
    (hf : ∀ x, Disc fun z => f z x) (x) :
    Disc fun z => prim (f z) x := by
  refine Disc.of_tendsto (f := fun n z => approx (len n) (f z) x) ?_
    (fun z hz => (solve (hc z hz)).2.2 x)
  have hb y : BDisc (fun z => f z y) A :=
    ⟨hf y _, fun h => (hc _ h).le y⟩
  intro n
  have h y : BDisc (fun z => saw (len n) (f z) y) A := by
    unfold saw K
    apply bdisc_intervalIntegral_unit
    · intro t ht
      have hw : BDisc (fun _ : 𝓡 => t - 1) 1 :=
        ⟨(BDisc.const (t - 1)).tate, fun _ => weight_norm t ht⟩
      simpa using hw.mul (hb (y + t • len n • asymptoticUnitVec 2))
    · exact fun z hz => weight_regular.ni.mul
        ((hc z hz).reg.ni.after
          ((NearlyInternalOn.const y).add (NearlyInternalOn.id.smul (.const _))))
  have ha := bdisc_av h (fun z hz => (coarse_saw _ (hc z hz)).reg.ni) (x 1)
  exact fun _ => ((BDisc.const (len n)).mul ((h x).sub ha)).tate

theorem Coarse.primitive (hf : Coarse r f A) : Coarse r (prim f) (r⁻¹ * A) :=
  (Sweep.solve hf).2.1

theorem Coarse.spec (hf : Coarse r f A) : IsPrim f (prim f) :=
  (solve hf).1

end CoarseSolve

/-!
## Sharp primitive bounds

Recover rough conormality by commuting using $V$-derivative and meridian
average as coordinates. Then interpolation and the same elongated-box
Poincaré argument sharply, including for mass.

Paper II A5.2–3.
-/

variable {f g b : Lab → 𝓡} {K : 𝓡} {A B : ℝ}

section Coordinates

private theorem leaf_or_const {l} (hl : l ∈ alf b K) :
    l = leaf b ∨ ∃ w, l = (fun _ => w) := by
  rcases hl with rfl | rfl | h
  · exact .inl rfl
  · exact .inr ⟨_, rfl⟩
  · exact .inr ⟨_, mem_singleton_iff.mp h⟩

theorem Con.overline (hf : Con b K f A) : Con b K (bar f) A := by
  refine ⟨regular_bar hf.reg hf.per, hf.per.bar, fun x =>
    coAt_of_stable (fun u => ∃ g, Con b K g A ∧ u = bar g) ⟨f, hf, rfl⟩ ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  refine ⟨(regular_bar hg.reg hg.per).regAt Filter.univ_mem, norm_bar hg.reg.ni hg.le x, ?_⟩
  intro l hl
  suffices h : (∀ x, l x 1 = 0) ∨ l = (fun _ => asymptoticUnitVec 1) by
    rcases h with h | rfl
    · refine ⟨_, Con.zero.mono hg.nonneg, ?_⟩
      rw [cv_bar_zero h]
      funext x
      exact (av_const _ _).symm
    · exact ⟨_, hg.angle, cv_bar hg.reg hg.per _⟩
  rcases hl with rfl | rfl | h
  · exact .inl fun _ => rfl
  · exact .inr rfl
  · left
    rw [mem_singleton_iff.mp h]
    simp [asymptoticUnitVec]

theorem bar_cv_leaf (hf : Regular f) (hp : Per f) :
    bar (cv (leaf b) f) = bar (fun x => b x * vv f x) := by
  have hz : av (uu f) = 0 := av_cv_zero hf hp (by simp [asymptoticUnitVec])
  funext x
  rw [cv_leaf, bar, av_add, hz,
      Pi.zero_apply, zero_add]
  rfl

/-- Crude conormal cost. If V derivative and meridian mean are both cheap,
we already get the coarse sup bound; those hypotheses propagate along
letters via commutation. -/
private theorem crude (hb : Frame b K) (hf : Regular f) (hp : Per f)
    (ha : Con b K (bar f) A) (hv : Con b K (vv f) A) :
    Con b K f (‖K‖ * A) := by
  let P (g : Lab → 𝓡) :=
    Regular g ∧ Per g ∧ Con b K (bar g) A ∧ Con b K (vv g) A
  refine ⟨hf, hp, fun x => coAt_of_stable P ⟨hf, hp, ha, hv⟩ ?_⟩
  rintro g ⟨hr, hp, ha, hv⟩
  refine ⟨hr.regAt Filter.univ_mem, ?_, fun l hl => ?_⟩
  · have hc := (hv.coarse hb).primitive.le x
    rw [prim_vv hr hp, inv_inv] at hc
    rw [← sub_add_cancel (g x) (bar g x)]
    exact um_add hc ((ha.le x).trans (le_mul_of_one_le_left ha.nonneg hb.large))
  refine ⟨regular_cv hr (hb.fields hl).reg, hp.cv (hb.fields hl).per, ?_⟩
  rcases leaf_or_const hl with rfl | ⟨w, rfl⟩
  · rw [vv_cv_leaf hr hb.con.reg, bar_cv_leaf hr hp]
    exact ⟨by simpa using (hb.con.mul hv).overline,
      (hv.cv hb hl).add_same (by simpa using hb.con_vv.mul hv)⟩
  · have hc : vv (cv (fun _ => w) g) = cv (fun _ => w) (vv g) := cv_comm hr _ _
    rw [hc, ← cv_bar hr hp]
    exact ⟨ha.cv hb hl, hv.cv hb hl⟩

end Coordinates

section Sharp

omit [Scale] in
private theorem close_bound {M : ℝ} (ha : 0 ≤ A) (h : M ^ 2 ≤ max M A * A) : M ≤ A := by
  by_contra! he
  rw [max_eq_left he.le, sq] at h
  exact (mul_lt_mul_of_pos_left he (ha.trans_lt he)).not_ge h

theorem sharp (hb : Frame b K) (hf : Regular f) (hp : Per f)
    (ha : av f = 0) (hv : Con b K (vv f) A) :
    Con b K f A := by
  obtain ⟨x, hx⟩ := hp.exists_norm_max hf.ni
  have hc : Con b K (bar f) A := by
    unfold bar
    rw [ha]
    exact Con.zero.mono hv.nonneg
  have hi := (crude hb hf hp hc hv).interp hb hx
  have hu : Con b K (uu f) (max ‖f x‖ A) := by
    rw [uu_eq b]
    exact (hi.cv hb leaf_mem).sub (by simpa using hb.con.mul hv)
  exact hi.mono (close_bound hv.nonneg (poincare hf hp ha hu.le hv.le x))

theorem Con.prim (hb : Frame b K) (hf : Con b K f A) :
    Con b K (prim f) A := by
  have h := (hf.coarse hb).spec
  apply sharp hb h.reg h.per h.av_zero
  rw [funext h.vv_eq]
  exact hf.sub_same hf.overline

end Sharp

section IBP

private theorem divergence (hb : Frame b K) {l} (hl : l ∈ alf b K) :
    ∃ d, Con b K d 1 ∧ ∀ (f : Lab → 𝓡), Regular f → Per f →
      torus.intR (fun x => cv l f x + d x * f x) = 0 := by
  rcases leaf_or_const hl with rfl | ⟨w, rfl⟩
  · refine ⟨vv b, hb.con_vv, fun f hf hp => ?_⟩
    have e : torus.intR (vv (fun x => b x * f x)) = 0 :=
      torus_cv (hb.con.reg.mul hf) (hb.con.per.mul hp) _
    have z : torus.intR (uu f) = 0 := torus_cv hf hp _
    have k (x) : cv (leaf b) f x + vv b x * f x =
        uu f x + vv (fun y => b y * f y) x := by
      rw [cv_leaf, add_assoc]
      exact congrArg _ (cv_mul _ hb.con.reg hf x).symm
    rw [funext k, torus.intR_add, z, e, zero_add]
  · exact ⟨_, Con.zero.mono zero_le_one, fun f hf hp => by simpa using torus_cv hf hp w⟩

private theorem log_convex (hb : Frame b K) (hf : Con b K f A) {l} (hl : l ∈ alf b K) :
    mass (cv l f) ^ 2 ≤ mass f * max (mass (cv l (cv l f))) (mass (cv l f)) := by
  obtain ⟨d, hd, h⟩ := divergence hb hl
  let g := cv l f
  have hg : Con b K g A := hf.cv hb hl
  have hg' := (hg.cv hb hl).reg.ni
  have hn := hd.reg.ni.mul hg.reg.ni
  have he := h _ (hf.reg.mul hg.reg) (hf.per.mul hg.per)
  have k (x) : cv l (fun y => f y * g y) x + d x * (f x * g x) =
      g x ^ 2 + f x * (cv l g x + d x * g x) := by
    rw [cv_mul l hf.reg hg.reg]
    change _ + g x * g x + _ = _
    ring
  rw [funext k, torus.intR_add, add_eq_zero_iff_eq_neg] at he
  rw [mass_sq g, he, norm_neg]
  apply (torus_cauchy hf.reg.ni (hg'.add hn)).trans
  refine mul_le_mul_of_nonneg_left ((mass_add hg' hn).trans ?_) (mass_nonneg _)
  exact max_le_max le_rfl (by simpa using mass_mul hd.reg.ni hg.reg.ni hd.le)

end IBP

omit [Scale] in
private theorem step_diff {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (h : b ^ 2 ≤ a * max c b)
    (hab : a < b) : b - a ≤ c - b := by
  rcases le_total c b with hcb | hbc
  · rw [max_eq_right hcb, sq] at h
    exact False.elim ((mul_lt_mul_of_pos_right hab (ha.trans_lt hab)).not_ge h)
  · rw [max_eq_left hbc] at h
    have h' : 2 * b ≤ a + c := by
      apply le_of_sq_le_sq _ (add_nonneg ha hc)
      linarith [sq_nonneg (a - c)]
    linarith

omit [Scale] in
private theorem log_bound {u : ℕ → ℝ} (h0 : ∀ n, 0 ≤ u n) (ha : ∀ n, u n ≤ A)
    (h : ∀ n, u (n + 1) ^ 2 ≤ u n * max (u (n + 2)) (u (n + 1))) :
    u 1 ≤ u 0 := by
  by_contra! hu
  let δ := u 1 - u 0
  have hd : 0 < δ := sub_pos.mpr hu
  have hstep (n) : δ ≤ u (n + 1) - u n := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      exact ih.trans (step_diff (h0 n) (h0 _) (h n) (sub_pos.mp (hd.trans_le ih)))
  have hg (n : ℕ) : n * δ ≤ u n := by
    induction n with
    | zero => simpa using h0 0
    | succ n ih => push_cast; linarith [hstep n]
  obtain ⟨n, hn⟩ := exists_nat_gt (A / δ)
  exact ((div_lt_iff₀ hd).mp hn).not_ge ((hg n).trans (ha n))

theorem Con.mass_cv (hb : Frame b K) (hf : Con b K f A) {l} (hl : l ∈ alf b K) :
    mass (ConormalBounds.cv l f) ≤ mass f := by
  let g (n : ℕ) := (ConormalBounds.cv l)^[n] f
  have e (n) : g (n + 1) = ConormalBounds.cv l (g n) := Function.iterate_succ_apply' ..
  have hg (n) : Con b K (g n) A := by
    induction n with
    | zero => exact hf
    | succ n ih =>
      rw [e]
      exact ih.cv hb hl
  refine log_bound (u := fun n => mass (g n)) (fun _ => mass_nonneg _)
    (fun n => mass_le (hg n).reg.ni (hg n).le) fun n => ?_
  rw [e (n + 1), e n]
  exact log_convex hb (hg n) hl

theorem sharp_mass (hb : Frame b K) (hf : Con b K f A) (ha : av f = 0) :
    mass f ≤ mass (vv f) := by
  have hu : mass (uu f) ≤ max (mass f) (mass (vv f)) := by
    have hv := (hf.vv hb).reg.ni
    rw [uu_eq b]
    apply (mass_sub (hf.cv hb leaf_mem).reg.ni (hb.con.reg.ni.mul hv)).trans
    exact max_le_max (Con.mass_cv hb hf leaf_mem) (by simpa using mass_mul hb.con.reg.ni hv hb.con.le)
  exact close_bound (mass_nonneg _) ((poincare_mass hf.reg hf.per ha).trans
    (mul_le_mul_of_nonneg_right hu (mass_nonneg _)))

theorem Con.mass_prim (hb : Frame b K) (hf : Con b K f A) :
    mass (FoldingLayer.prim f) ≤ mass f := by
  have h := (hf.coarse hb).spec
  apply (sharp_mass hb (Con.prim hb hf) h.av_zero).trans
  rw [funext h.vv_eq]
  exact (mass_sub hf.reg.ni (ni_bar hf.reg.ni)).trans (max_le le_rfl (mass_bar hf.reg.ni hf.per))

end HarmonicTransfer.FoldingLayer

end

end OAI.MathematicalPhysics.NavierStokes
