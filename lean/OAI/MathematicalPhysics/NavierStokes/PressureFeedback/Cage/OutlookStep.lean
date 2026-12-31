module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Exterior
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.NearlyInternalCalculus
import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.ColInterior
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.SpacetimeFrames
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RankOneShear.AlgebraForRankOneShears
import OAI.Analysis.AsymptoticField.JetScale
import OAI.Analysis.AsymptoticField.Flow.Param
import OAI.Analysis.AsymptoticField.Flow.Quantitative
import OAI.Analysis.AsymptoticField.Trajectory.Basic

/-!
# Hearth and exterior

1. The hearth slab itself carries a chart of the new flow,
   with very tight pointwise comparison even to the old flow.
2. The self velocity change is harmonic outside; we push out
   the tight bounds (even sharper for finite differences)
   to bound the full exterior gradient change.
3. This finishes zone comparisons; we also get shear transfer.

The two steps are `contact`, `outlook`.
-/

open OAI.Analysis.AsymptoticField.Flow OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SpatialIntegral OAI.Analysis.AsymptoticField.Trajectory
open OAI.Analysis.PotentialTheory.BiotSavart
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.StableCascade
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates
open scoped OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

namespace PressureFeedback.Cage

open Analysis.AsymptoticField HarmonicTransfer Guard Set Transfer BufferedCylinder
open scoped FastCol

/-!
## Site motions

On their whole scope we have the weather, so it is a flow chart.
The nonsingular frame controls the linearized flow and forces
uniqueness whenever any trajectory encounters the hearth.
This works both ways.

Close follows simply by comparing positions and velocities to
the reference ones, using also Lipschitz of the reference.
-/

section
open Material ReferenceMotion MovingDomain ChamberPackets

section
variable [Scale]

open Sites Filter
open scoped Topology

wvariable Sites.Spans

lemma here {t x} (ht : t ∈ late) (hx : x ∈ yard 8) :
    Y (t, x) ∈ hearth t := Spans.image ht ▸ (show Y (t, x) ∈ freeze Y t '' yard 8 from ⟨x, hx, rfl⟩)

wvariable Hours Security Forecast

lemma ride {t x} (ht : t ∈ late) (hx : x ∈ yard 8) :
    MovingDomain.dot Y (t, x) = u t (Y (t, x)) := by
  have l := Hours.late_legacy ht
  have d := Hours.legacy_d l
  exact (Spans.rides ⟨ht, hx⟩).trans (Secure.adapt (.inr ⟨l.1, here ht hx⟩) d)

wvariable YardLaws Slots Jib

lemma chart : CFlowChart u (freeze Y) late (yard 8) := by
  obtain ⟨U, o, s, h⟩ := Spans.reg
  have op := (YardLaws.isClopen 8).isOpen
  refine RegOn.chart (Jib.smooth.mono Slots.late_span).joint (h.mono s) op ?_
  intro x hx t ht
  have r := h.regAt (o.mem_nhds (s (show (t, x) ∈ _ from ⟨ht, hx⟩)))
  rw [← ride ht hx]
  exact r.hasDerivAt_dot.hasDerivWithinAt

lemma strain {t x} (ht : t ∈ late) (hx : x ∈ yard 8) :
    jacobianWithin univ (u t) (Y (t, x)) = strainY Y (t, x) := by
  have det := (Spans.jac (z := (t, x)) ⟨ht, hx⟩).1
  have germ : freeze (MovingDomain.dot Y) t =ᶠ[𝓝 x] u t ∘ freeze Y t :=
    Eventually.mono (chart.isOpen.mem_nhds hx) (fun _ => ride ht)
  have e : frame (MovingDomain.dot Y)
    (t, x) = jacobianWithin univ (u t) (Y (t, x)) * frame Y (t, x) :=
    (jacobianWithin_congr germ).trans
      (jacobianWithin_comp (chart.diff _ ht _ hx) (chart.base.diff _ ht _ hx))
  rw [strainY, jacY, e, mul_assoc, Matrix.mul_nonsing_inv _ det.isUnit, mul_one]

variable [FarApart]

lemma stable {a b x} (arc : uIcc a b ⊆ late) (hx : x ∈ yard 8) :
    LinStable (clin u (fun t => Y (t, x))) a b (Guard.large 876.5) :=
  (chart.linStable ordConnected_Icc hx arc
    ((Jib.smooth.mono (arc.trans Slots.late_span)).cnidiff.clin_ni ((chart.traj hx).mono arc).ni)
    (fun t ht => Spans.jac (z := (t, x)) ⟨arc ht, hx⟩)).weaken (by tfast)

end

open Sites

public theorem contact :
    WStep (FarApart Hours Slots Sites.Spans Legacy Security Forecast
      Jib YardLaws) (: Contact) := by
  filter_upwards
  intros
  constructor
  · intro t x ht hit
    obtain ⟨z, hz, rfl⟩ := Set.ext_iff.mp (Spans.image ht) x |>.mpr hit
    obtain ⟨w, hw, dist, vel⟩ := Spans.near ht hz
    let p := Plate.y 0 (t, w)
    have hp : p ∈ hearth t := ⟨w, hw, rfl⟩
    have l := Hours.late_legacy ht
    have ride' : MovingDomain.dot (Plate.y 0) (t, w) = old t p :=
      (Legacy.ride hw).zero l
    rw [ride', ride ht hz] at vel
    have m := (Legacy.moat_pos t).le
    have s : slip t ≤ Guard.micro 303 * moat t := by
      rw [mul_comm _ (moat t)]
      exact mul_le_mul_of_nonneg_left (by tfast) m
    refine um_trans' (vel.trans s) ?_
    refine (Legacy.lip l hit hp).trans ((mul_le_mul_of_nonneg_left dist (by tfast)).trans ?_)
    rw [show slip t = Guard.micro 304 * moat t from mul_comm .., ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by tfast) m
  intro a b y t arc hy ht hit
  obtain ⟨x, hx, e⟩ := (Set.ext_iff.mp (Spans.image (arc ht)) _).mpr hit
  let z s := Y (s, x)
  have eq : EqOn y z (uIcc a b) := by
    intro s hs
    have i := uIcc_subset_uIcc ht hs
    have j := i.trans arc
    have tr : CTraj u z (uIcc t s) := (chart.traj hx).mono j
    have st : StableFlow u t s (y t) := ⟨z, tr, e, _, stable j hx⟩
    have g := st.good (Jib.smooth.mono (j.trans Slots.late_span)).joint
    exact (g.eq (hy.mono i) rfl right_mem_uIcc).trans (g.eq tr e right_mem_uIcc).symm
  exact ⟨(stable arc hx).clin_congr eq, x, hx, fun s hs =>
    (congrArg _ (eq hs)).trans (strain (arc hs) hx)⟩

end

/-!
## Self-flow discrepancy compared on Late

Value globally, and derivative off hearth.
-/

section

open Material ReferenceMotion

variable [Scale] [Params] [Capacity] [Event] [Day] [Hall] [Farm] [Plate] [Basin]

class Skirt : Prop where
  value {t} : t ∈ late → ∀ x, ‖Basin.wind t x - Guard.baseBody t x‖ ≤ Guard.micro 299
  gradient {t x} : t ∈ late → x ∉ hearth t →
    VGap Basin.wind Guard.baseBody (Guard.micro 299) t x

end

/-!
## Exterior maximum principle
-/

section
open Metric Filter
open scoped Topology

variable [Scale]

theorem second {f f' : 𝓡 → 𝓡} {f'' : 𝓡}
    (h : NearlyInternal f) (d : ∀ t, HasDerivAt f (f' t) t)
    (d' : HasDerivAt f' f'' 0) (top : ∀ᶠ t in 𝓝 0, f t ≤ f 0) :
    f'' ≤ 0 := by
  by_contra! p
  have m := (hasDerivAt_iff_tendsto_slope_left_right.mp d').2.eventually (lt_mem_nhds p)
  obtain ⟨b, hb, H⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (m.and (top.filter_mono nhdsWithin_le_nhds))
  apply (H (right_mem_Ioc.mpr hb)).2.not_gt
  refine (h.mono (subset_univ _)).lt_of_deriv_pos hb fun x hx => ⟨_, d x, ?_⟩
  have hx' : 0 < slope f' 0 x := (H (Ioo_subset_Ioc_self hx)).1
  rwa [slope_def_field, col_deriv_at_max (d 0) top, sub_zero, sub_zero, lt_div_iff₀ hx.1,
    zero_mul] at hx'

theorem axis {f : AsymptoticVector3 → 𝓡} (hf : Regular f) {x} {c e : 𝓡}
    (top : ∀ᶠ y in 𝓝 x, c * f y + e * y 0 ^ 2 ≤ c * f x + e * x 0 ^ 2)
    (v : AsymptoticVector3) :
    c * dirDerivWithin univ v (dirDerivWithin univ v f) x + e * (2 * v 0 * v 0) ≤ 0 := by
  let y (t : 𝓡) := x + t • v
  have n : NearlyInternal y := .add (.const _) (.smul NearlyInternalOn.id (.const _))
  have z : y 0 = x := by simp [y]
  have d {g : AsymptoticVector3 → 𝓡} (hg : Regular g) t :
      HasDerivAt (fun s => c * g (y s)) (c * dirDerivWithin univ v g (y t)) t := by
    rw [dirDerivWithin_univ]
    exact ((hg.regAt (x := y t) univ_mem).diff.hasFDerivAt.comp_hasDerivAt t
      (dc_affine ..)).const_mul _
  have d0 t : HasDerivAt (fun s => y s 0) (v 0) t := dc_affine (x 0) (v 0) t
  have h1 := hf.cd uniqueDiffOn_univ v
  nth_rw 1 [← z]
  refine second
    (f' := fun t => c * dirDerivWithin univ v f (y t) + e * (2 * y t 0 * v 0))
    (.add (.mul (.const c) (hf.ni.comp n (mapsTo_univ ..)))
      (.mul (.const e) ((n.apply 0).pow 2)))
    ?_ ?_ ?_
  · intro t
    apply (d hf t).add
    apply HasDerivAt.const_mul
    simpa using! (d0 t).pow 2
  · exact (d h1 0).add ((((d0 0).const_mul 2).mul_const _).const_mul e)
  · rw [z]
    exact (show Tendsto y (𝓝 0) (𝓝 x) from z ▸
      (n.continuousOn.continuousAt univ_mem (x := 0))).eventually top

theorem barrier {f : AsymptoticVector3 → 𝓡} (hf : Regular f) {x} {c e : 𝓡} (he : 0 < e)
    (top : ∀ᶠ y in 𝓝 x, c * f y + e * y 0 ^ 2 ≤ c * f x + e * x 0 ^ 2) :
    clap univ f x ≠ 0 := by
  intro h
  have q := Finset.sum_nonpos (s := Finset.univ) (fun i _ => axis hf top (asymptoticUnitVec i))
  unfold clap at h
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, h, mul_zero, zero_add] at q
  simp [Fin.sum_univ_succ, asymptoticUnitVec] at q
  exact q.not_gt (by positivity)

/-- Sharp threshold for a regular scalar on Col space. If on
the superlevel set one has harmonicity, and the set is bounded,
it is empty.

Normalize by an offending value; truncate and use an order-based
maximum with quadratic barrier. Thanks to norm monotonicity, this
maximum too would be in the (open) offending set, so the barrier
and the local derivative test force non-harmonicity. -/
theorem exterior_max {f : AsymptoticVector3 → 𝓡} (hf : Regular f) {A : ℝ} (hA : 0 ≤ A)
    (harm : ∀ x, A < ‖f x‖ → clap univ f x = 0)
    (decay : Bornology.IsBounded {x | A < ‖f x‖}) (x : AsymptoticVector3) :
    ‖f x‖ ≤ A := by
  by_contra! hx
  obtain ⟨K, hK, sub, -⟩ := cSet_univ.truncate decay
  rw [univ_inter] at sub
  have hk := sub hx
  have ne : K.Nonempty := ⟨x, hk⟩
  let c := 2 / f x
  have n : NearlyInternalOn (fun y => y 0 ^ 2) K := (NearlyInternalOn.id.apply 0).pow 2
  obtain ⟨z, -, q⟩ := hK.exists_isMaxOn ne n
  let e := (1 + z 0 ^ 2)⁻¹
  have ep : 0 < e := by unfold e; positivity
  obtain ⟨y, hy, top⟩ := hK.exists_isMaxOn ne
    (((NearlyInternalOn.const c).mul (hf.ni.mono (subset_univ _))).add
      ((NearlyInternalOn.const e).mul n))
  have low : 2 ≤ c * f y + e * y 0 ^ 2 :=
    calc
      2 = c * f x := (div_mul_cancel₀ _ (norm_pos_iff.mp (hA.trans_lt hx))).symm
      _ ≤ _ := (le_add_of_nonneg_right (mul_nonneg ep.le (sq_nonneg _))).trans (top hk)
  have high : e * y 0 ^ 2 ≤ 1 :=
    (mul_le_mul_of_nonneg_left
      ((q hy).trans (le_add_of_nonneg_left zero_le_one)) ep.le).trans
      (inv_mul_cancel₀ (by positivity)).le
  have b : A < ‖f y‖ := by
    have le : 1 ≤ c * f y := by
      rw [← add_le_add_iff_right 1, one_add_one_eq_two]
      exact low.trans (by gcongr)
    have l := norm_mono zero_le_one le
    rw [norm_one, norm_mul, norm_div, show ‖(2 : 𝓡)‖ = 1 from by simp, one_div,
      ← div_eq_inv_mul, le_div_iff₀ (hA.trans_lt hx), one_mul] at l
    exact hx.trans_le l
  have m := (hf.ni.continuousOn.continuousAt (x := y) univ_mem).norm.eventually
    (lt_mem_nhds b)
  exact barrier hf (c := c) ep
    (mem_of_superset m (fun _ h => top (sub h))) (harm y b)

/-- A vorticity source on a sharp-isolated set. -/
structure Moated (s : Set AsymptoticVector3) (r : ℝ)
    (f : AsymptoticVector3 → AsymptoticVector3) : Prop where
  pos : 0 < r
  buffer {x y} : x ∈ s → dist y x < r → y ∈ s
  small : s ⊆ closedBall 0 1
  reg : Regular f
  supp : Function.support f ⊆ s

namespace Moated
variable {s : Set AsymptoticVector3} {r : ℝ} {f g : AsymptoticVector3 → AsymptoticVector3}

lemma bd (h : Moated s r f) : BoundedSupport f :=
  BoundedSupport.iff_isBounded.mpr (isBounded_closedBall.subset (h.supp.trans h.small))

lemma sub (h : Moated s r f) (k : Moated s r g) : Moated s r (f - g) :=
  { h with
    reg := h.reg.sub k.reg
    supp := (Function.support_sub ..).trans (union_subset h.supp k.supp) }

lemma shift (h : Moated s r f) {v} (hv : ‖v‖ < r) :
    Moated s r (fun y => f (v + y)) :=
  { h with
    reg := h.reg.comp (.add (.const _) .id) (mapsTo_univ ..)
    supp := fun {x} hx => h.buffer (h.supp (show f (v + x) ≠ 0 from hx))
      (by rw [dist_comm, dist_eq_norm, add_sub_cancel_right]; exact hv) }

lemma outside (h : Moated s r f) {x y} (hx : x ∉ s) (hy : y ∈ ball x r) :
    y ∉ s := fun he => hx (h.buffer he (by rw [dist_comm]; exact hy))

variable [NearlyInternal.ColKernelTheory]

lemma smooth (h : Moated s r f) : Regular (NearlyInternal.cBs f) :=
  NearlyInternal.cBs_op.reg h.reg h.bd

lemma diff (h : Moated s r f) (k : Moated s r g) :
    NearlyInternal.cBs (f - g) = NearlyInternal.cBs f - NearlyInternal.cBs g :=
  NearlyInternal.cBs_op.sub h.reg k.reg h.bd k.bd

lemma harmonic (h : Moated s r f) {x} (hx : x ∉ s) (i) :
    clap univ (fun y => NearlyInternal.cBs f y i) x = 0 := by
  have n : f =ᶠ[𝓝 x] 0 := mem_of_superset (ball_mem_nhds x h.pos) fun _ hy =>
    not_not.mp fun he => h.outside hx hy (h.supp he)
  rw [← NearlyInternal.cNewton_ccurl h.reg h.bd i,
    NearlyInternal.clap_cNewton ((h.reg.ccurl uniqueDiffOn_univ).apply i) ((h.bd.ccurl univ).apply i),
    Pi.neg_apply, ccurl_congr n, ccurl_apply]
  simp [dirDerivWithin]

lemma maximum (h : Moated s r f) {A} (hA : 0 < A)
    (bound : ∀ x ∈ s, ‖NearlyInternal.cBs f x‖ ≤ A) (x) : ‖NearlyInternal.cBs f x‖ ≤ A := by
  refine (pi_norm_le_iff_of_nonneg hA.le).mpr fun i =>
    exterior_max (h.smooth.apply i) hA.le (fun y hy => h.harmonic (fun k =>
      hy.not_ge ((norm_le_pi_norm ..).trans (bound y k))) i) ?_ x
  exact ((NearlyInternal.cBs_tendsto h.reg h.bd).eventually (ball_mem_nhds _ hA)).mono fun _ hy =>
    ((norm_le_pi_norm _ i).trans (mem_ball_zero_iff.mp hy).le).not_gt

lemma derivative (h : Moated s r f) {A} (hA : 0 < A)
    (bound : ∀ x ∈ s, ∀ y ∈ s, dist y x < r →
      ‖NearlyInternal.cBs f y - NearlyInternal.cBs f x‖ ≤ A * r)
    {x} (hx : x ∉ s) (v) :
    ‖dirDerivWithin univ v (NearlyInternal.cBs f) x‖ ≤ A * ‖v‖ := by
  have hr := h.pos
  have global (y) (dy : y ∈ ball x r) :
    ‖NearlyInternal.cBs f y - NearlyInternal.cBs f x‖ ≤ A * r := by
    have hy : ‖y - x‖ < r := by rwa [← dist_eq_norm]
    have ew := h.shift hy
    have e z : NearlyInternal.cBs ((fun w => f (y - x + w)) - f) z =
      NearlyInternal.cBs f (y - x + z) - NearlyInternal.cBs f z := by
      rw [ew.diff h, Pi.sub_apply, NearlyInternal.cBs_op.shift h.reg h.bd]
    rw [← sub_add_cancel y x, ← e]
    refine (ew.sub h).maximum (mul_pos hA hr) (fun z hz => ?_) _
    rw [e]
    have dz : dist (y - x + z) z < r := by rwa [dist_eq_norm, add_sub_cancel_right]
    exact bound z hz _ (h.buffer hz dz) dz
  have jet : JetBound (closedBall 0 r)
    (fun y => NearlyInternal.cBs f y - NearlyInternal.cBs f x) x (A * r) := by
    refine NearlyInternal.cjet_harmonic_vector hr
      ((h.smooth.sub (.const _)).mono (subset_univ _)) ?_ global
    intro y hy
    rw [(h.smooth.regAt univ_mem).clap_sub (.const _), clap_const, sub_zero]
    exact funext fun i =>
      ((h.smooth.regAt univ_mem).clap_apply i).symm.trans (h.harmonic (h.outside hx hy) i)
  have est := (jet.dirDerivWithin_ball hr v).norm
  simpa only [dirDerivWithin, fderivWithin_univ, fderiv_sub_const, mul_div_cancel_right₀ _ hr.ne',
    mul_comm ‖v‖] using est

end Moated

end

/-!
## Exterior self discrepancy

* On hearth the self-field discrepancy is bounded by [-299],
  since we have contact and a small ambient difference.
  For displacements within moat the oscillation costs
  just moat × [-299], thanks to the Lipschitz gain (Ripple).
* Both bounds extend globally by harmonic maximum principle.
  Both functions to which this is applied (velocity difference,
  translation-difference thereof) are harmonic off hearth,
  since even translating by this displacement does not hit the
  vorticity support. We use decay at large radius.
* Thus off hearth we have gradient control by harmonic interior
  estimates on that ball.

Important here that we did not assume Lipschitz closeness on
the hearth at arbitrarily short scales.
-/

section
open Material ReferenceMotion

wvariable FarApart Hours Slots Legacy Jib Contact Ripple

theorem skirt [NearlyInternal.ColKernelTheory] : Skirt := by
  suffices h : ∀ t ∈ late, ∀ x,
      ‖Basin.wind t x - Guard.baseBody t x‖ ≤ Guard.micro 299 ∧
      (x ∉ hearth t → VGap Basin.wind Guard.baseBody (Guard.micro 299) t x)
    from ⟨fun ht x => (h _ ht x).1, fun ht => (h _ ht _).2⟩
  intro t ht x
  have l := Hours.late_legacy ht
  have sp := Slots.late_span ht
  have p := Legacy.moat_pos t
  have a : Moated (hearth t) (moat t) (Basin.ω t) :=
    ⟨p, fun hx d => Legacy.buffer l hx (le_of_lt (by rwa [← dist_eq_norm])),
      fun _ hx => mem_closedBall_zero_iff.mpr (Legacy.safe l hx).1,
      Jib.field.slice sp, Jib.late_support ht⟩
  have b : Moated (hearth t) (moat t) (oldVort t) :=
    { a with reg := (Legacy.smooth l).1, supp := Legacy.support l }
  let f := Basin.ω t - oldVort t
  have src : NearlyInternal.cBs f = Basin.wind t - Guard.baseBody t := a.diff b
  have peel y : NearlyInternal.cBs f y = (u t y - old t y) - (Cloud.H - Event.ambient) t y := by
    simp only [src, u, old, Pi.add_apply, Pi.sub_apply]
    abel
  have c y (hy : y ∈ hearth t) : ‖u t y - old t y‖ ≤ Guard.micro 299 * moat t :=
    (Contact.close ht hy).trans (mul_le_mul_of_nonneg_right (by tfast) p.le)
  have q : 0 < Guard.micro 299 := by tfast
  have val : ‖Basin.wind t x - Guard.baseBody t x‖ ≤ Guard.micro 299 := by
    rw [← Pi.sub_apply, ← src]
    refine (a.sub b).maximum q (fun y hy => ?_) x
    rw [peel]
    exact um_sub ((c y hy).trans (mul_le_of_le_one_right q.le (Legacy.moat_small t)))
      (Ripple.bound l hy)
  refine ⟨val, fun hx => ⟨val, fun d => ?_⟩⟩
  rw [← (Jib.wind.sliceAt sp x).cdr.dirDerivWithin_sub
    (((Legacy.smooth l).2.regAt Filter.univ_mem).cdr)]
  change ‖dirDerivWithin univ d (Basin.wind t - Guard.baseBody t) x‖ ≤ _
  rw [← src]
  refine (a.sub b).derivative q (fun z hz y hy dy => ?_) hx d
  rw [peel, peel, sub_sub_sub_comm]
  refine um_sub (um_sub (c y hy) (c z hz)) ((Ripple.lip l hy hz).trans ?_)
  rw [← dist_eq_norm]
  exact mul_le_mul_of_nonneg_left dy.le q.le

end

/-!
## The exterior bill and zone comparisons

Just chaining now: on the exterior (off hearth), we have either
winding smallness or comparison to reference b after parking.
Away gives rough gradient bound everywhere. On the coast we
always have the comparison to reference: the extra fade and stress
terms before parking are treated well outside the true source.

Exterior self jets (through the .15-zone) by clearance from vorticity,
using interior harmonic estimates.
-/

section
open Metric ChamberPackets Day

section
variable [Scale]

variable {t : 𝓡} {x : AsymptoticVector3}
wvariable Slots Skirt Jib

lemma outside (h : t ∈ ReelClock.span) (a : Away t x) :
    (t ∈ deep ∧ VGap Basin.wind 0 (Guard.micro 310) t x) ∨
    (t ∈ late ∧ VGap Basin.wind Guard.baseBody (Guard.micro 299) t x) := by
  by_cases k : t ≤ onset
  · exact .inl ⟨⟨h.1, k⟩, Jib.deep ⟨h.1, k⟩ _⟩
  have l := (Slots.cases h).resolve_left (fun d => k d.2)
  exact .inr ⟨l, Skirt.gradient l (a.resolve_left k)⟩

wvariable FarApart Ledger

section
wvariable Atmosphere

lemma coarse (h : t ∈ ReelClock.span) (a : Away t x) : VGap u 0 (Guard.large 300) t x := by
  have d := Slots.span_d h
  rw [u, ← zero_add (0 : 𝓡 → AsymptoticVector3 → AsymptoticVector3)]
  refine VGap.add (VGap.jetNorm_zero (Atmosphere.jet d x) (by tfast) (by tfast) (by tfast))
    ?_ (Atmosphere.smooth.sliceAt d x) (.const 0) (Jib.wind.sliceAt h x) (.const 0)
  rcases outside h a with ⟨-, g⟩ | ⟨l, g⟩
  · exact g.weaken (by tfast)
  exact (g.weaken (by tfast)).trans ((Ledger.bound l _).weaken (by tfast))

end
wvariable Hours

lemma compare (h : t ∈ ReelClock.span) (a : Away t x)
    (k : park ≤ t ∨ 1 < ‖x‖) : VGap Basin.wind source (Guard.micro 294) t x := by
  rcases outside h a with ⟨d, g⟩ | ⟨l, g⟩
  · refine (g.weaken (by tfast)).trans (VGap.symm ?_)
    rcases le_total t launch with e | e
    · unfold VGap
      rw [Ledger.dark e]
      exact VGap.refl (u := 0) (by tfast)
    exact (Ledger.faint ⟨e, d.2⟩ (k.resolve_left (d.2.trans_lt Hours.parking).not_ge)).weaken
      (by tfast)
  exact (g.weaken (by tfast)).trans ((Ledger.compare l k).weaken (by tfast))

wvariable Security

lemma model : Outlook := by
  refine ⟨?_, fun h => Ledger.dark (h.2.trans Slots.entering.le)⟩
  intro t x h low
  have nx : ¬ Secure t x := fun k => (show (0.999 : 𝓡) < 0.9999 by norm_num).not_ge
    ((k.inside (Slots.span_d h)).2.trans low)
  refine compare h ?_ ?_
  · rcases Slots.cases h with d | l
    · exact .inl d.2
    exact .inr (fun hit => nx (.inr ⟨(Hours.late_legacy l).1, hit⟩))
  rcases le_total park t with k | k
  · exact .inl k
  exact .inr (lt_of_not_ge (fun hx => nx (.inl ⟨k, hx⟩)))

section
wvariable Arch Atmosphere

lemma paths : Passages := by
  have lo : (0.999 : 𝓡) < 1 := by norm_num
  have fee : Guard.micro 299 ≤ Guard.toll := by tfast
  have via {s y} (h : s ∈ ReelClock.span) (d : 0 < Rooms.d s y)
      (k : Rooms.d s y < 1 ∨ park ≤ s)
      (m : VGap Basin.wind source (Guard.micro 294) s y) :
      VGap u Keel.v Guard.toll s y := by
    have i := Slots.span_d h
    obtain ⟨r, q, g⟩ := Arch.roof i d k
    rw [u, ← sub_add_cancel Keel.v source]
    exact (g.weaken fee).add (m.weaken (by tfast)) (Atmosphere.smooth.sliceAt i y) q
      (Jib.wind.sliceAt h y) r
  have := model
  refine ⟨?_, fun h d => via h d.1 (.inl (d.2.trans_lt lo)) (Outlook.gap h d.2), ?_,
    fun h a d k => via h d (.inr k) (compare h a (.inl k))⟩
  · intro t x h d
    have g := (Arch.roof (Slots.early_d h) d.1 (.inl (d.2.trans_lt lo))).2.2.weaken fee
    unfold VGap at g
    rw [Pi.sub_apply, Ledger.dark (h.2.trans Slots.entering.le), sub_zero] at g
    exact g
  intro t x h a d k
  have i := Slots.span_d h
  obtain ⟨hx, r, g⟩ := Arch.low ⟨i.1, k⟩ d
  refine ⟨hx, ?_⟩
  rw [u, ← add_zero command]
  refine (g.weaken (by tfast)).add ?_ (Atmosphere.smooth.sliceAt i x) r
    (Jib.wind.sliceAt h x) (.const 0)
  rcases outside h a with ⟨-, g⟩ | ⟨l, g⟩
  · exact g.weaken (by tfast)
  exact (g.weaken (by tfast)).trans (Ledger.small ⟨l.1, k⟩ x)
end

wvariable Sail

omit [Hours] in
lemma jets [NearlyInternal.ColKernelTheory] : Winds := by
  have b {t} (h : t ∈ ReelClock.span) x : ‖Basin.wind t x‖ ≤ Guard.large 299.9 := by
    rcases Slots.cases h with d | l
    · simpa using (Jib.deep d x).1.trans (show _ ≤ Guard.large 299.9 by tfast)
    have le : ‖Guard.baseBody t x‖ ≤ Guard.large 299.9 := by
      simpa using (Ledger.bound l x).1.trans (show _ ≤ Guard.large 299.9 by tfast)
    exact um_transfer le (Skirt.value l x) (by tfast)
  refine ⟨fun h => Jib.wind.slice h, b, ?_⟩
  intro t x h low
  have r := Jib.field.slice h
  have bd : BoundedSupport (Basin.ω t) := ⟨1, fun _ hx => Sail.home h hx⟩
  refine NearlyInternal.cjet_vacuum (by tfast) ((Jib.wind.slice h).mono (subset_univ _))
    (fun y _ => congrFun (NearlyInternal.cdiv_cBs r bd) y) ?_ (fun y _ => b h y)
  intro y hy
  rw [Basin.wind, NearlyInternal.ccurl_cBs r bd, NearlyInternal.cLeray_of_cdiv_zero r bd (Sail.sol h)]
  exact not_not.mp fun n => (show (0.15 : 𝓡) < 0.9999 by norm_num).not_ge
    ((Security.close (Slots.span_d h) (Jib.safe h n)
      (by rw [← dist_eq_norm, dist_comm]; exact (mem_ball.mp hy).le)).2.trans low)

end

end

/-!
## Shear transfer

On Deep, use zero shear. Late, if trajectory touches hearth use
Contact; otherwise use zero again. For straddling intervals,
the two subinterval shears must be close by checking at onset.
-/

open scoped Matrix.Norms.Elementwise

section
wvariable FarApart Slots Contact Ledger Jib Skirt Atmosphere

theorem rigid : Rigidity := by
  constructor
  intro I C hi hc lurch a b sub y hy
  have tiny (t) (ht : t ∈ uIcc a b) (away : Away t (y t)) :
      ‖C • jacobianWithin univ (u t) (y t) - 0‖ ≤ Guard.micro 630 := by
    rw [sub_zero]
    have jac := (VGap.iff_zero.mp (coarse (hi (sub ht)) away)).2
    exact (norm_smul_le_of_le hc jac).trans (by tfast)
  by_cases away : ∀ t ∈ uIcc a b, Away t (y t)
  · exact ⟨0, RankOneShear.Shear.zero, fun t ht => tiny t ht (away t ht)⟩
  simp only [Away, not_forall, not_or, not_le, not_not] at away
  obtain ⟨t, ht, hlate, hit⟩ := away
  let c := max onset (min a b)
  have lower : c ≤ t := max_le hlate.le ht.1
  have trim : uIcc c (max a b) = Icc c (max a b) := uIcc_of_le (lower.trans ht.2)
  have subarc : uIcc c (max a b) ⊆ uIcc a b :=
    trim ▸ Icc_subset_Icc_left (le_max_right ..)
  have latearc : uIcc c (max a b) ⊆ late := by
    intro s hs
    exact ⟨(le_max_left ..).trans (trim ▸ hs : s ∈ Icc c _).1,
      (hi (sub (subarc hs))).2.trans Slots.finish.le⟩
  obtain ⟨_, x, hx, e⟩ := Contact.hit latearc (hy.mono subarc) (trim ▸ ⟨lower, ht.2⟩) hit
  obtain ⟨M, hM, near⟩ := lurch x hx
  have post (s) (hs : s ∈ uIcc a b) (l : onset ≤ s) :
      ‖C • jacobianWithin univ (u s) (y s) - M‖ ≤ Guard.micro 630 := by
    have h : s ∈ uIcc c (max a b) := trim ▸ ⟨max_le l hs.1, hs.2⟩
    rw [e _ h]
    exact near s ⟨sub hs, latearc h⟩
  refine ⟨M, hM, fun s hs => ?_⟩
  rcases le_total onset s with l | l
  · exact post s hs l
  -- The two available shears agree within tolerance at onset
  have ho : onset ∈ uIcc a b := ⟨hs.1.trans l, hlate.le.trans ht.2⟩
  exact um_trans (um_trans' (tiny s hs (.inl l)) (tiny onset ho (.inl le_rfl))) (post _ ho le_rfl)

end

public theorem outlook [NearlyInternal.ColKernelTheory] :
    WStep (FarApart Hours Slots Arch Ledger Atmosphere Security
      Jib Sail Contact Legacy Ripple) (Passages Rigidity Winds : Outlook) := by
  filter_upwards
  intros
  have := skirt
  exact ⟨paths, rigid, jets, model⟩

end PressureFeedback.Cage

end OAI.MathematicalPhysics.NavierStokes
