import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import OAI.Geometry.Skein.Projection.ChartGluing

/-!
Interpolate a radial map and a smooth orientation-preserving extension across an annulus.
-/

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

/-- Ray-linear with fixed Euclidean radius. -/
structure RadialIsometry(f : AmbientHomeomorph) : Prop where
 radius(x) : euclideanRadius (f x) = euclideanRadius x
 ray(k : ℝ)(p : 0 < k)(x : SpaceTime) : f (k • x) = k • f x
 locallyInvertible(x : SpaceTime)(e : x ≠ 0) : LocallyInvertible f x

namespace RadialIsometry
variable {f g : AmbientHomeomorph}

lemma apex(n:RadialIsometry f):f 0=0:= euclideanEquiv.injective <| by
 rw [map_zero euclideanEquiv]
 exact norm_eq_zero.mp (((n.radius 0).trans euclideanRadius.zero))

lemma map_ne_zero(n : RadialIsometry f) {x} (h : x ≠ 0) : f x ≠ 0 := n.apex ▸ f.injective.ne h

lemma mul(n : RadialIsometry f) (m : RadialIsometry g) : RadialIsometry (f*g) :=
 ⟨fun _ => (n.radius _).trans (m.radius _),
  fun _ h _ => (congrArg f (m.ray _ h _)).trans (n.ray _ h _),
  fun _ h => (n.locallyInvertible _ (m.map_ne_zero h)).comp (m.locallyInvertible _ h)⟩

lemma inv(n : RadialIsometry f) : RadialIsometry f.symm where
 radius x:= by rw [←n.radius (f.symm x),f.apply_symm_apply]
 ray k p x := f.injective (by rw[f.apply_symm_apply, n.ray _ p, f.apply_symm_apply])
 locallyInvertible x h := (n.locallyInvertible _ (fun e => h ((f.symm_apply_eq.mp e).trans n.apex))).inverse_at

end RadialIsometry

structure HomogeneousSurface(W : FramedSurface) : Prop where
 zeroOffSupport : W.ZeroOffSupport
 avoidsOrigin : (0 : SpaceTime) ∉ W.support
 radial_tangent(x : SpaceTime) : W.conormal x x = 0
 scale_invariant(k : ℝ)(p : 0 < k)(x : SpaceTime) : (W.pullback (k • ·)).AgreeAt W x

namespace HomogeneousSurface
variable {W : FramedSurface} {p : SpaceTime} {f : SpaceTime→SpaceTime} {r : SpaceTime→ℝ}

lemma conormal_smul(h : HomogeneousSurface W) {k : ℝ} (m : 0 < k) (x v) :
    W.conormal (k • x) (k • v) = W.conormal x v := by
  have e := DFunLike.congr_fun (h.scale_invariant k m x).2 v
  let L := k • ContinuousLinearMap.id ℝ SpaceTime
  convert e using 1
  change _ = W.conormal _ ((fderiv ℝ L x) v)
  rw[L.fderiv];rfl

lemma pullback_scale(h : HomogeneousSurface W) (w : DifferentiableAt ℝ f p)
    (d : DifferentiableAt ℝ r p) (t : 0 < r p) :
    (W.pullback (fun x => r x • f x)).AgreeAt (W.pullback f) p := by
  refine ⟨(h.scale_invariant _ t _).1, ?_⟩
  apply ContinuousLinearMap.ext; intro y
  change W.conormal _ (fderiv ℝ _ p y) = W.conormal _ _
  erw [(d.hasFDerivAt.smul w.hasFDerivAt).fderiv]
  have e : W.conormal (r p • f p) (f p) = 0 :=
    (smul_eq_zero.mp (show (r p) • _ = _ by rw[←map_smul]; exact h.radial_tangent _)).resolve_left t.ne'
  change W.conormal _ ( r p • (fderiv ℝ f p y)+ fderiv ℝ r p y • (f p)) = _
  rw [map_add, h.conormal_smul t, map_smul, e];simp

end HomogeneousSurface

lemma euclideanRadius.nz {x : SpaceTime} (m : 0 < euclideanRadius x) : x ≠ 0 :=
  fun e => lt_irrefl (0 : ℝ) (((congrArg euclideanRadius e).trans zero) ▸ m)

namespace RadialExtension

structure CompatibleExtension(g ϑ : AmbientHomeomorph) : Prop where
 angle : RadialIsometry ϑ
 smoothInvertible : SmoothInvertible g
 positive_det : LocallyInvertible.pos g 0
 sphere(x)(h : euclideanRadius x = 1) : g x = ϑ x
 facing(x)(h : 1 ≤ euclideanRadius x) : 1 ≤ euclideanRadius (g x)

variable {g ϑ : AmbientHomeomorph}
/-- Derivative preserves outward-pointing. -/
lemma CompatibleExtension.facing'(j : CompatibleExtension g ϑ) {x} (m : euclideanRadius x = 1) {v}
    (y : 0 < fderiv ℝ euclideanRadius x v) :
    0 ≤ fderiv ℝ euclideanRadius (g x) ((fderiv ℝ g x) v) := by
 let q : ℝ→SpaceTime := fun t => x+t•v
 have t:q 0=x:=by simp[q]
 have e:HasDerivAt q v 0:=by simpa[q] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
 have nz : 0 < euclideanRadius x := m.symm ▸ one_pos
 have ng:euclideanRadius (g x)=1:=by rw[j.sphere _ m,j.angle.radius,m]
 have s (n : SpaceTime)(d : 0 < euclideanRadius n) : DifferentiableAt ℝ euclideanRadius n :=
     (euclideanRadius.smooth (euclideanRadius.nz d)).self_of_nhds.differentiableAt (by simp)

 have r := (s (q 0) (by rw[t]; exact nz)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) e
 have r' := (s (g (q 0)) (by rw[t, ng];exact zero_lt_one)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
       ((j.smoothInvertible.locallyInvertible _).differentiableAt.hasFDerivAt.comp_hasDerivAt (0 : ℝ) e)
 rw[t] at r r'
 refine ge_of_tendsto r'.tendsto_slope_zero_right ?_
 filter_upwards [r.tendsto_slope_zero_right.eventually (isOpen_Ioi.eventually_mem y),
     self_mem_nhdsWithin]
    with a h b
 dsimp only [Function.comp, smul_eq_mul] at h ⊢
 rw[t, m] at h
 rw[t, ng]
 exact mul_nonneg (inv_pos.mpr (show 0 < a from b)).le
    (sub_nonneg.mpr (j.facing _ (sub_nonneg.mp ((mul_nonneg_iff_of_pos_left (inv_pos.mpr (show 0 < a from b))).mp h.le))))

end RadialExtension

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

/-! Interpolate by moving evaluation point on ray. -/
namespace RadialExtension

variable {g ϑ : AmbientHomeomorph} {v : SpaceTime} {s d : ℝ} {x : SpaceTime}

def interpolateRadius(g : AmbientHomeomorph) (p : SpaceTime×ℝ) : SpaceTime :=
   (euclideanRadius p.1/p.2) • g ((p.2/euclideanRadius p.1) • p.1)

lemma interpolate_radius(h : x ≠ 0) : interpolateRadius g (x, euclideanRadius x) = g x := by
  simp [interpolateRadius, (euclideanRadius.pos h).ne']

lemma interpolate_unit(n : CompatibleExtension g ϑ) (x) : interpolateRadius g (x, 1) = ϑ x := by
 by_cases u : x = 0
 · simp [u, interpolateRadius, n.angle.apex]
 simp only [interpolateRadius, div_one]
 have p := euclideanRadius.pos u
 rw [n.sphere, n.angle.ray _ (one_div_pos.mpr p), smul_smul]
 · simp [p.ne']
 rw [euclideanRadius.smul_of_nonneg (one_div_pos.mpr p).le];simp [p.ne']

lemma smoothNear_interpolation(n : CompatibleExtension g ϑ) (m : x ≠ 0) (i : 0 < s) :
    SmoothNear (interpolateRadius g) (x, s) := by
 have t := (continuousAt_fst (p := (x, s))).eventually (euclideanRadius.smooth m)
 filter_upwards [t, continuousAt_fst (isOpen_ne.mem_nhds m), continuousAt_snd
     (Ioi_mem_nhds i)] with y p j a
 exact ((p.comp _ contDiffAt_fst).div contDiffAt_snd (show 0 < y.2 from a).ne').smul
    (n.smoothInvertible.smooth.contDiffAt.comp _ ((contDiffAt_snd.div
       (p.comp _ contDiffAt_fst) (euclideanRadius.pos j).ne').smul contDiffAt_fst))

def jet (g : AmbientHomeomorph) (x : SpaceTime) (s d : ℝ) : SpaceTime →L[ℝ] SpaceTime :=
   fderiv ℝ (interpolateRadius g) (x, s) ∘L (ContinuousLinearMap.id ℝ SpaceTime).prod
     (d • fderiv ℝ euclideanRadius x)

lemma jet_at_zero (n : CompatibleExtension g ϑ) (e : x ≠ 0) : jet g x 1 0 = fderiv ℝ ϑ x := by
 have a :=
   ((smoothNear_interpolation n e (s := 1) one_pos).self_of_nhds.differentiableAt
       (by simp)).hasFDerivAt.comp x
     ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (1 : ℝ) x))
 have j := a.congr_of_eventuallyEq
   (show ϑ=ᶠ[_] _ from Eventually.of_forall fun y => (interpolate_unit n y).symm)
 unfold jet
 rw[j.fderiv, zero_smul]

lemma jet_at_one (n : CompatibleExtension g ϑ) (e : x ≠ 0) :
    jet g x (euclideanRadius x) 1 = fderiv ℝ g x := by
 have a :=
   ((smoothNear_interpolation n e (euclideanRadius.pos e)).self_of_nhds.differentiableAt
       (by simp)).hasFDerivAt.comp x
   ((hasFDerivAt_id x).prodMk ((euclideanRadius.smooth e).self_of_nhds.differentiableAt (by simp)).hasFDerivAt)
 have j :=
   a.congr_of_eventuallyEq (f₁ := (g : SpaceTime→SpaceTime))
     ((isOpen_ne.eventually_mem e).mono fun _ y => (interpolate_radius y).symm)
 unfold jet
 rw[j.fderiv, one_smul]

lemma injective_jet(n : CompatibleExtension g ϑ) (q : euclideanRadius x = 1)
 (i : d ∈ Icc 0 1) : Function.Injective (jet g x 1 d) := by
  have u := euclideanRadius.nz (show 0 < euclideanRadius x by rw[q];exact one_pos)
  have j := (n.smoothInvertible.locallyInvertible x).surjective_deriv
  have y : g x ≠ 0 := (n.sphere _ q).symm ▸ n.angle.map_ne_zero u
  have k : Function.Injective (fderiv ℝ g x) := LinearMap.injective_iff_surjective.mpr j
  have l := jet_at_one n u;rw[q] at l
  rcases i.2.eq_or_lt with h|h
  · rwa[h, l]

  have positive(z : SpaceTime)(w : 0 < fderiv ℝ euclideanRadius x z) : jet g x 1 d z ≠ 0 := by
    have s0 : fderiv ℝ euclideanRadius (g x) (jet g x 1 0 z) = fderiv ℝ euclideanRadius x z := by
       rw [n.sphere x q, jet_at_zero n u]
       exact congr($(show fderiv ℝ euclideanRadius (ϑ x) ∘L fderiv ℝ (ϑ:SpaceTime→SpaceTime) x=fderiv ℝ euclideanRadius x from by
          rw[←fderiv_comp x
             ((euclideanRadius.smooth (n.angle.map_ne_zero u)).self_of_nhds.differentiableAt (by simp))
             (n.angle.locallyInvertible _ u).differentiableAt, show euclideanRadius ∘ ϑ = euclideanRadius from funext n.angle.radius]) z)
    have t : jet g x 1 d z = (1-d) • (jet g x 1 0 z) + d • jet g x 1 1 z := by
       simp only [jet, ContinuousLinearMap.comp_apply]
       rw[←map_smul, ←map_smul (fderiv ℝ (interpolateRadius g) (x, 1)) d, ←map_add];congr 1
       apply Prod.ext
       · change z = (1-d) • z + d • z;rw[sub_smul, one_smul, sub_add_cancel]
       change d • _ = (1-d) • ((0 : ℝ) • _) +d • ((1 : ℝ) • (fderiv ℝ euclideanRadius x z))
       simp
    intro a
    have m := congrArg (fderiv ℝ euclideanRadius (g x)) a
    rw[t, map_add, map_zero, map_smul, map_smul, s0, l] at m
    exact (add_pos_of_pos_of_nonneg
        (mul_pos (sub_pos.mpr h) w)
        (mul_nonneg i.1 (n.facing' q w))).ne' m

  intro a b e
  suffices t : ∀z, jet g x 1 d z = 0→ z = 0 from sub_eq_zero.mp (t _ (by rw[map_sub, e, sub_self]))
  intro z p
  rcases lt_trichotomy 0 (fderiv ℝ euclideanRadius x z) with w|w|w
  · exact (positive z w p).elim
  · have a : jet g x 1 1 z = 0 := Eq.trans (by
         change fderiv ℝ _ _ (z, (1 : ℝ) • fderiv ℝ euclideanRadius x z) =
           fderiv ℝ _ _ (z, d • fderiv ℝ euclideanRadius x z)
         rw[←w, one_smul, smul_zero]) p
    rw[l] at a
    exact k (by rw[map_zero, a])
  exact (positive (-z) (by rwa[map_neg, neg_pos]) (by rw[map_neg, p, neg_zero])).elim

lemma eventually_surjective_jet (n : CompatibleExtension g ϑ) {x d}
 (m : euclideanRadius x = 1)(i : d ∈ Icc 0 1) :
   ∀ᶠ p : SpaceTime×ℝ×ℝ in 𝓝 (x, 1, d), Function.Surjective (jet g p.1 p.2.1 p.2.2) := by
 have u := euclideanRadius.nz (show 0 < euclideanRadius x by rw[m];exact one_pos)
 let K := (fun p : SpaceTime×ℝ×ℝ => jet g p.1 p.2.1 p.2.2)
 let L :=
   LinearEquiv.ofBijective (jet g x 1 d).toLinearMap ⟨injective_jet n m i,
       LinearMap.injective_iff_surjective.mp (injective_jet n m i)⟩
 have r : ContinuousAt K (x, 1, d) := by
   apply ContinuousAt.clm_comp
   · exact ContinuousAt.comp (x := (x, (1 : ℝ), d)) (f := fun p => (p.1, p.2.1))
       ((smoothNear_interpolation n u one_pos).self_of_nhds.continuousAt_fderiv (by simp))
         (continuousAt_fst.prodMk continuousAt_snd.fst)
   let π := (ContinuousLinearMap.prodₗ (M₂ := SpaceTime) (M₃ := ℝ) (M := SpaceTime) (R := ℝ) ℝ)
   have w :=
     π.toLinearMap.continuous_of_finiteDimensional.continuousAt
       (x := ((ContinuousLinearMap.id ℝ SpaceTime), (d • fderiv ℝ euclideanRadius x)))
   exact ContinuousAt.comp (x := (x, (1 : ℝ), d)) (f :=
       fun p => (ContinuousLinearMap.id ℝ SpaceTime, p.2.2 • fderiv ℝ euclideanRadius p.1))
     w (continuousAt_const.prodMk
      (continuousAt_snd.snd.smul
         (ContinuousAt.comp (x:=(x,(1:ℝ),d)) (f:=Prod.fst) ((euclideanRadius.smooth u).self_of_nhds.continuousAt_fderiv (by simp)) continuousAt_fst)))
 have nz : ContinuousLinearMap.det (K (x, 1, d)) ≠ 0 := L.isUnit_det'.ne_zero
 filter_upwards [(ContinuousLinearMap.continuous_det.continuousAt.comp r).eventually
     (isOpen_ne.eventually_mem nz)] with p j
 exact ((K p).toLinearMap.equivOfDetNeZero j).surjective

lemma exists_invertible_annulus(n : CompatibleExtension g ϑ) :
   ∃ε∈Ioo (0:ℝ) 1, ∀x s d e, |euclideanRadius x-1|≤ε→ |s-1|≤ε→d∈Icc (0:ℝ) 1→|e|≤ε→
        Function.Surjective (jet g x s (d+e)) := by
 let S:= {x|euclideanRadius x=1}
 have k : IsCompact S :=
   (euclideanRadius.compact_closedBall 1).of_isClosed_subset
     (isClosed_eq euclideanRadius.continuous continuous_const) (fun _ u => u.le)
 let f : (ℝ×ℝ×ℝ) × SpaceTime ×ℝ → SpaceTime × ℝ × ℝ :=
   fun p => ((1+p.1.1) • p.2.1, 1+p.1.2.1, p.2.2+p.1.2.2)
 have A : ∀ᶠ t : ℝ×ℝ×ℝ in 𝓝 0, ∀p ∈ S ×ˢ Icc (0 : ℝ) 1,
     Function.Surjective (jet g ((1+t.1) • p.1) (1+t.2.1) (p.2+t.2.2)) := by
   apply UpperCompactAt.near_uniform (k.prod isCompact_Icc)
   intro p m
   have r:=show Continuous f by unfold f;fun_prop
   exact r.continuousAt.eventually (show ∀ᶠ q in 𝓝 (f (0, p)), Function.Surjective
       (jet g q.1 q.2.1 q.2.2) by
       simpa [f] using eventually_surjective_jet n m.1 m.2)
 obtain ⟨h, h0, B⟩ := Metric.mem_nhds_iff.mp A
 obtain ⟨ε, r, b⟩ := exists_between (lt_min h0 (zero_lt_one' ℝ))
 have m := lt_min_iff.mp b
 refine ⟨ε, ⟨r, m.2⟩, ?_⟩
 intro x s d e u w i j
 have p:0<euclideanRadius x:=by have := (abs_le.mp u).1; linarith[m.2]
 have y:(euclideanRadius x)⁻¹ • x∈S:=by change euclideanRadius _=1;simp [euclideanRadius.smul_of_nonneg (inv_nonneg.mpr p.le),p.ne']
 have z := B (show (euclideanRadius x-1, s-1, e) ∈ Metric.ball 0 h by
    simpa [Prod.norm_def] using And.intro (u.trans_lt m.1) (And.intro (w.trans_lt m.1) (j.trans_lt m.1)))
    (_, _) (Set.mk_mem_prod y i)
 simpa [add_sub_cancel,show 1+(s-1)=s by abel,
   show 1+(euclideanRadius x-1)=euclideanRadius x by abel,smul_smul,p.ne'] using z

end RadialExtension

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

namespace RadialExtension

structure LogCutoff(η : ℝ→ℝ) (ε : ℝ) : Prop where
 diff : ContDiff ℝ ∞ η
 range (t) : η t ∈ Icc 0 1
 weighted_deriv_bound (t): |t * deriv η t|≤ε

namespace LogCutoff
variable {η : ℝ→ℝ} {ε r : ℝ}

lemma rev(w : LogCutoff η ε) : LogCutoff (1 - η) ε where
 diff := (contDiff_const.sub w.diff)
 range t := ⟨sub_nonneg.mpr (w.range _).2, sub_le_self _ (w.range _).1⟩
 weighted_deriv_bound t := by
   erw [deriv_fun_sub (differentiableAt_const (1 : ℝ)) (w.diff.differentiable (by simp) t)]
   simpa using w.weighted_deriv_bound t

lemma bound:∃M,∀t:ℝ,|deriv Real.smoothTransition t|≤M:=by

 have n : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n:=⊤)).continuous_deriv (by simp)
 obtain ⟨M, h⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.image n.abs).bddAbove
 refine ⟨max 0 M, ?_⟩
 intro t
 rcases lt_or_ge t 0 with a|a
 · rw [EventuallyEq.deriv_eq (show Real.smoothTransition=ᶠ[𝓝 t] fun _ => 0 from
     (isOpen_Iio.eventually_mem a).mono fun _ e => Real.smoothTransition.zero_of_nonpos (le_of_lt e))]
   simp
 rcases lt_or_ge 1 t with b|b
 · rw [EventuallyEq.deriv_eq (show Real.smoothTransition=ᶠ[𝓝 t] fun _ => 1 from
     (isOpen_Ioi.eventually_mem b).mono fun _ e => Real.smoothTransition.one_of_one_le (le_of_lt e))]
   simp
 exact le_max_of_le_right (h ⟨t, ⟨a, b⟩, rfl⟩)

def rescaledLog (a k t : ℝ) := (Real.log t - a)/k

lemma make(r0 : 0 < r) (p : 0 < ε) :
   ∃η, LogCutoff η ε ∧ (∀t ≥ r, η t = 1) ∧ ∃a > 0, ∀t ≤ a, η t = 0 := by
 obtain ⟨M, b⟩ := bound
 have y : Tendsto (fun t : ℝ => ε*t) atTop atTop := tendsto_id.const_mul_atTop p
 obtain ⟨k, j, q⟩ :=
   (Eventually.and (eventually_gt_atTop 0) (y.eventually (eventually_ge_atTop M))).exists
 let a := Real.log r - k
 let u := Real.exp a
 have w := Real.exp_pos a
 let f := fun t => Real.smoothTransition (rescaledLog a k t)
 let η := fun t => if 0 < t then f t else 0
 have low(t)(v : t ≤ u) : η t = 0 := by
    unfold η
    split
    next h =>
      exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
       (sub_nonpos.mpr (by simpa [u] using Real.log_le_log h v)) j.le)
    next => rfl
 have zeros(t)(v : t ≤ 0) : η=ᶠ[𝓝 t] fun _ => 0 :=
    (isOpen_Iio.eventually_mem (v.trans_lt w)).mono fun _ b => low _ (le_of_lt b)

 have high(t)(v : 0 < t) : η=ᶠ[𝓝 t] f :=
    (isOpen_Ioi.eventually_mem v).mono fun _ b => ite_eq_left b

 have s0 : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
 refine ⟨η, ⟨contDiff_iff_contDiffAt.mpr ?_, ?_, ?_⟩, ?_, _, w, low⟩
 · intro t
   rcases lt_or_ge 0 t with h|h
   · exact (s0.contDiffAt.comp t
       (((Real.contDiffAt_log.mpr h.ne').sub contDiffAt_const).div_const k)).congr_of_eventuallyEq (high t h)
   exact contDiffAt_const.congr_of_eventuallyEq (zeros _ h)
 · intro t
   rcases lt_or_ge 0 t with h|h
   · rw [(high _ h).eq_of_nhds]
     exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
   rw [(zeros _ h).eq_of_nhds];simp

 · intro t
   rcases le_or_gt t 0 with h|h
   · simpa [(zeros _ h).deriv_eq] using p.le
   have d : HasDerivAt (rescaledLog a k) (t⁻¹/k) t :=
      ((Real.hasDerivAt_log h.ne').sub_const _).div_const _
   have D := ((s0.differentiable (by simp) _).hasDerivAt.comp t d).congr_of_eventuallyEq (high t h)
   rw[D.deriv, mul_left_comm, ← mul_div_assoc, mul_inv_cancel₀ h.ne', ←mul_div_assoc, mul_one,
       abs_div, abs_of_pos j]
   exact (div_le_iff₀ j).mpr ((b _).trans q)
 intro t h
 rw[(high _ (r0.trans_le h)).eq_of_nhds]
 apply Real.smoothTransition.one_of_one_le
 apply (one_le_div j).mpr
 dsimp [a];linarith [Real.log_le_log r0 h]

end LogCutoff

end RadialExtension

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

namespace RadialExtension
variable {g ϑ : AmbientHomeomorph} {x : SpaceTime}

structure InvertibleAnnulus(g : AmbientHomeomorph) (ε : ℝ) : Prop where
  span : ε ∈ Ioo 0 1
  rank: ∀x s d e, |euclideanRadius x-1|≤ε→ |s-1|≤ε→d∈Icc (0:ℝ) 1→|e|≤ε→
     Function.Surjective (jet g x s (d+e))

variable {η : ℝ→ℝ} {ε : ℝ}

def gap(x : SpaceTime) := euclideanRadius x-1

def targetRadius(η : ℝ→ℝ) (x : SpaceTime) := 1+η (gap x) * gap x

def extendedMap(g : AmbientHomeomorph) (η : ℝ→ℝ) (x : SpaceTime) :=
  interpolateRadius g (x, targetRadius η x)

lemma targetRadius_mem(x : SpaceTime) (h : 1 ≤ euclideanRadius x) (w : LogCutoff η ε) :
    targetRadius η x ∈ Icc 1 (euclideanRadius x) :=
   ⟨le_add_of_nonneg_right (mul_nonneg (w.range _).1 (sub_nonneg.mpr h)),
    by unfold targetRadius
       have := mul_le_of_le_one_left (sub_nonneg.mpr h) (w.range (gap x)).2
       dsimp [gap] at this ⊢;linarith⟩

lemma smoothNear_targetRadius (x : SpaceTime) (m : x ≠ 0) (w : LogCutoff η ε) :
    SmoothNear (targetRadius η) x := by
   unfold targetRadius gap
   exact (euclideanRadius.smooth m).mono fun _ h => contDiffAt_const.add
      ((w.diff.contDiffAt.comp _ (h.sub contDiffAt_const)).mul (h.sub contDiffAt_const))

lemma locallyInvertible(n : CompatibleExtension g ϑ) (p : InvertibleAnnulus g ε) (w : LogCutoff η ε)
   (y : 1 ≤ euclideanRadius x)(j : gap x ≤ ε) :
   LocallyInvertible (extendedMap g η) x := by
 let s := targetRadius η x
 have i := targetRadius_mem _ y w
 have e : 0 < s := one_pos.trans_le i.1
 have u := euclideanRadius.nz (one_pos.trans_le y)
 have a := smoothNear_interpolation n u e
 have b := smoothNear_targetRadius x u w
 have D : SmoothNear (extendedMap g η) x :=
    ((((continuousAt_id.prodMk (b.self_of_nhds.continuousAt)).eventually a).and b)).mono fun z h => h.1.comp (f := fun u => (u, targetRadius η u)) z
       (contDiffAt_id.prodMk h.2)
 let t := gap x
 let d := η t + t* deriv η t
 have L : HasDerivAt (fun r => 1+η (r-1) * (r-1)) d (euclideanRadius x) := by
    let z := (hasDerivAt_id' (euclideanRadius x)).sub_const (1 : ℝ)
    convert ((((w.diff.differentiable (by simp) _).hasDerivAt.comp (euclideanRadius x) z).mul z).const_add 1) using 1 <;> try rfl
    dsimp [d, t, gap]; ring
 have M : HasFDerivAt (targetRadius η) (d • fderiv ℝ euclideanRadius x) x := by
    convert L.hasFDerivAt.comp x ((euclideanRadius.smooth u).self_of_nhds.differentiableAt (by simp)).hasFDerivAt using 1 <;> try rfl
    apply ContinuousLinearMap.ext; intro v
    simp; ring
 have G : HasFDerivAt (extendedMap g η) (jet g x s d) x :=
    (a.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.comp x ((hasFDerivAt_id _).prodMk M)
 rw [gap] at j
 exact ⟨D, G.fderiv.symm ▸ p.rank x s (η t) (t * deriv η t)
   (by rwa[abs_of_nonneg (sub_nonneg.mpr y)])
   ((abs_of_nonneg (sub_nonneg.mpr i.1)).le.trans ((sub_le_sub_right i.2 _).trans j))
   (w.range t) (w.weighted_deriv_bound t)⟩

lemma extendedMap_idle(n : CompatibleExtension g ϑ) (e : η (gap x) = 0) :
    extendedMap g η x=ϑ x:=by unfold extendedMap targetRadius;rw [e,zero_mul,add_zero];exact interpolate_unit n _

lemma extendedMap_active(e : x ≠ 0) (q : η (gap x) = 1) : extendedMap g η x = g x := by
 unfold extendedMap targetRadius
 rw[q, one_mul, gap, show 1+(euclideanRadius x-1) = euclideanRadius x by abel]
 exact interpolate_radius e

lemma CompatibleExtension.positiveAtInfinity(n : CompatibleExtension g ϑ) :
    PositiveAtInfinity ϑ := by
 obtain ⟨ε, i, k⟩ := exists_invertible_annulus n
 obtain ⟨η, w, h, _, y, v⟩ := LogCutoff.make i.1 i.1
 let f (x) := if x = 0 then g x else extendedMap g (1-η) x
 have inn(x)(a : euclideanRadius x < 1) : f=ᶠ[𝓝 x]g := by
   filter_upwards [(isOpen_lt euclideanRadius.continuous continuous_const).eventually_mem a] with z
     b
   dsimp only [f];split
   · rfl
   exact extendedMap_active (by assumption) (by
      change 1-η (euclideanRadius z -1) = 1;rw [v _ ((sub_nonpos.mpr b.le).trans y.le), sub_zero])

 have out(x)(b : ε < gap x) : f x=ϑ x := by
   rw [show f x = _ from ite_eq_right (euclideanRadius.nz (one_pos.trans
           (lt_of_sub_pos (i.1.trans b))))]
   apply extendedMap_idle n
   change 1-η (gap x) = 0;rw [h _ b.le, sub_self]

 have B : Tendsto gap (cocompact SpaceTime) atTop :=
   tendsto_atTop.2 fun b => (euclideanRadius.tendsto_atTop.eventually
   (eventually_ge_atTop (b+1))).mono fun _ y => le_sub_iff_add_le.mpr y
 have ext : f=ᶠ[cocompact SpaceTime]ϑ :=
   (B.eventually (eventually_gt_atTop ε)).mono fun _ e => out _ e
 have d(x) : LocallyInvertible f x := by
    rcases lt_or_ge (euclideanRadius x) 1 with a|a
    · exact (n.smoothInvertible.locallyInvertible _).congr (inn _ a)
    have u := euclideanRadius.nz (one_pos.trans_le a)
    by_cases j : gap x ≤ ε
    · exact (locallyInvertible n ⟨i, k⟩ w.rev a j).congr
        ((isOpen_ne.eventually_mem u).mono fun _ h => ite_eq_right h)
    have m := euclideanRadius.continuous.sub (continuous_const (y := 1))
    exact (n.angle.locallyInvertible _ u).congr ((isOpen_lt continuous_const m).eventually_mem
        (lt_of_not_ge j) |>.mono
      fun _ y => out _ y)

 obtain ⟨L, j⟩ := LocalHomeomorphisms.global_homeomorph (g := ϑ) (fun _ => .make (d _)) ext
 have z := inn 0 (by rw [euclideanRadius.zero];exact one_pos)
 rw [j] at d z ext
 exact ⟨L, LocallyInvertible.smoothInvertible d, (LocallyInvertible.smoothInvertible d).pos
   (show LocallyInvertible.pos L 0 by rw[LocallyInvertible.pos,z.fderiv_eq];exact n.positive_det),ext.symm⟩

end RadialExtension

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

namespace RadialExtension
variable {g ϑ : AmbientHomeomorph} {U V : FramedSurface}
    {r ε : ℝ}{η : ℝ→ℝ}

lemma agrees_pullback (n : CompatibleExtension g ϑ) (u : HomogeneousSurface U)
    (v : HomogeneousSurface V)
    (b : ∀x, euclideanRadius x ∈ Icc 1 r→PullsBackAt U V g x)
    (w : LogCutoff η ε){x}(y : euclideanRadius x ∈ Icc 1 r) :
    (U.pullback (extendedMap g η)).AgreeAt V x := by
  let f := fun x => targetRadius η x /euclideanRadius x
  let h := fun x => euclideanRadius x/targetRadius η x
  let a := fun x => f x • x
  let l := fun x => g (a x)
  have p := targetRadius_mem _ y.1 w; have e := one_pos.trans_le y.1
  have d := one_pos.trans_le p.1
  have m := (smoothNear_targetRadius _ (euclideanRadius.nz e) w).self_of_nhds
  have t := (euclideanRadius.smooth (euclideanRadius.nz e)).self_of_nhds
  have D := (m.div t e.ne').differentiableAt (by simp)
  have E := (t.div m d.ne').differentiableAt (by simp)
  have z := D.smul (differentiableAt_id (𝕜 := ℝ) (x := x))
  let G := n.smoothInvertible.locallyInvertible (a x)
  have o : euclideanRadius (a x) = targetRadius η x := by
     unfold a f
     rw[euclideanRadius.smul_of_nonneg (div_pos d e).le, div_mul_cancel₀ _ e.ne']
  have j : (U.pullback l).AgreeAt (V.pullback a) x :=
     ((FramedSurface.AgreeAt.comp _ G.differentiableAt z).symm.trans
         (((b _ (o.symm ▸ ⟨p.1, p.2.trans y.2⟩)).agrees_pullback u.zeroOffSupport v.zeroOffSupport).etch EventuallyEq.rfl))

  exact (u.pullback_scale (G.differentiableAt.comp x z) E (div_pos e d)).trans
      (j.trans <| (v.pullback_scale differentiableAt_id D (div_pos d e)).trans
         (by rw[show V.pullback id=V from FramedSurface.pullback_id _];exact FramedSurface.AgreeAt.refl ..))

lemma exists_extension (n : CompatibleExtension g ϑ)
   (u : HomogeneousSurface U)(v : HomogeneousSurface V)
   (ang : ∀x, PullsBackAt U V ϑ x)
   (j : 1 < r)(cut : ∀x, euclideanRadius x ∈ Icc 1 r→PullsBackAt U V g x) :
   ∃f : AmbientHomeomorph, (∀x, x ≠ 0→LocallyInvertible f x) ∧
      (f : SpaceTime→SpaceTime)=ᶠ[𝓝 0]ϑ ∧
      (∀x, r ≤ euclideanRadius x→(f : SpaceTime→SpaceTime)=ᶠ[𝓝 x]g) ∧
      (∀x, euclideanRadius x ≤ r → PullsBackAt U V f x) := by

 obtain ⟨ε, m, t⟩ := exists_invertible_annulus n
 obtain ⟨b, b0, y⟩ := exists_between (lt_min m.1 (sub_pos.mpr j))
 obtain ⟨η, w, h, a, a0, V'⟩ := LogCutoff.make b0 m.1
 have m' := lt_min_iff.mp y
 let l := extendedMap g η

 have ext(x)(o : b < gap x) : l=ᶠ[𝓝 x]g :=
    ((isOpen_lt continuous_const (euclideanRadius.continuous.sub continuous_const)).eventually_mem o).mono
      fun z p => extendedMap_active (euclideanRadius.nz (one_pos.trans (lt_of_sub_pos (b0.trans p)))) (h _ p.le)
 have low(x)(p : gap x < a) : l=ᶠ[𝓝 x]ϑ :=
    ((isOpen_lt (euclideanRadius.continuous.sub continuous_const) continuous_const).eventually_mem p).mono
      fun _ q => extendedMap_idle n (V' _ q.le)
 have reg(x)(z : x ≠ 0) : LocallyInvertible l x := by
    rcases le_or_gt (euclideanRadius x) 1 with q|q
    · exact (n.angle.locallyInvertible _ z).congr (low x ((sub_nonpos.mpr q).trans_lt a0))
    rcases le_or_gt (gap x) ε with r|r
    · exact locallyInvertible n ⟨m, t⟩ w q.le r
    exact (n.smoothInvertible.locallyInvertible _).congr (ext x (m'.1.trans r))

 have air(x) : LocalHomeomorphisms.LocallyHomeomorphic l x := by
    by_cases u : x = 0
    · subst u
      exact .ambientHomeomorph (low 0 ((sub_nonpos.mpr (by rw[euclideanRadius.zero];exact zero_le_one)).trans_lt a0))
    exact .make (reg x u)
 obtain ⟨f, z⟩ :=
   LocalHomeomorphisms.global_homeomorph air (g := g) ((euclideanRadius.tendsto_atTop.eventually
         (eventually_gt_atTop (b+1))).mono
    fun x i => (ext x (lt_sub_iff_add_lt.mpr i)).eq_of_nhds)
 refine ⟨f, z ▸ reg, z ▸ low 0 ((sub_nonpos.mpr (by rw[euclideanRadius.zero];exact zero_le_one)).trans_lt a0),
        fun x p => z ▸ ext x (m'.2.trans_le (sub_le_sub_right p _)), ?_⟩
 intro x p
 rw [←z]
 rcases lt_or_ge (euclideanRadius x) 1 with q|q
 · exact (ang x).resp (low x ((sub_nonpos.mpr q.le).trans_lt a0))
 exact PullsBackAt.make (reg x (euclideanRadius.nz (one_pos.trans_le q)))
   (agrees_pullback n u v cut w ⟨q, p⟩)

end RadialExtension

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

structure PositiveExtension(F h : AmbientHomeomorph) : Prop where
 smoothInvertible : SmoothInvertible F
 positive_det : LocallyInvertible.pos F (0 : SpaceTime)
 agreesAtInfinity : (F : SpaceTime→SpaceTime)=ᶠ[cocompact SpaceTime] h

lemma PositiveExtension.positiveAtInfinity {F h} (a : PositiveExtension F h) :
    PositiveAtInfinity h :=
  ⟨F, a.smoothInvertible, a.smoothInvertible.pos a.positive_det, a.agreesAtInfinity.symm⟩

lemma SmoothInvertible.inverse_homeomorph {f : AmbientHomeomorph} (a : SmoothInvertible f) :
    SmoothInvertible f.symm :=
  LocallyInvertible.smoothInvertible (fun _ => (a.locallyInvertible _).inverse_at)

lemma eventuallyEq_inverse_cocompact {f g : AmbientHomeomorph}
    (e : (f : SpaceTime→SpaceTime)=ᶠ[cocompact SpaceTime] g) :
    (f.symm : SpaceTime→SpaceTime)=ᶠ[cocompact SpaceTime] g.symm :=
   (Tendsto.eventually f.symm.map_cocompact.le e.eventually).mono fun x p => g.injective
       (p.symm.trans ((f.apply_symm_apply x).trans (g.apply_symm_apply x).symm))

lemma PositiveExtension.inverse {F h} (a : PositiveExtension F h) :
    PositiveExtension F.symm h.symm :=
   ⟨a.smoothInvertible.inverse_homeomorph, a.smoothInvertible.pos_inv
       (a.smoothInvertible.pos a.positive_det) _, eventuallyEq_inverse_cocompact a.agreesAtInfinity⟩

lemma PositiveExtension.then {F G h k} (a : PositiveExtension F h) (b : PositiveExtension G k) :
    PositiveExtension (F*G) (h*k) :=
   ⟨a.smoothInvertible.mul b.smoothInvertible, LocallyInvertible.pos_comp (f := F) (g := G)
       (a.smoothInvertible.locallyInvertible _) (b.smoothInvertible.locallyInvertible _)
       (a.smoothInvertible.pos a.positive_det _) b.positive_det,
    ((Tendsto.eventually G.map_cocompact.le a.agreesAtInfinity.eventually).and
        b.agreesAtInfinity.eventually).mono fun _ p =>
      p.1.trans (congrArg h p.2)⟩

lemma euclideanRadius.eq_zero {x : SpaceTime} (h : euclideanRadius x = 0) : x = 0 :=
  euclideanEquiv.injective
    (by rw [map_zero euclideanEquiv];exact norm_eq_zero.mp h)

lemma euclideanRadius.fixes_origin {f : SpaceTime→SpaceTime} (h : ∀x, euclideanRadius (f x) =
      euclideanRadius x) :
    f 0 = 0 :=
   eq_zero ((h _).trans zero)

namespace RadialIsotopy

structure RadiusPreserving(f : SpaceTime→SpaceTime) : Prop where
  same(x) : euclideanRadius (f x) = euclideanRadius x
  smooth(x)(u : x ≠ 0) : SmoothNear f x

lemma RadiusPreserving.cont {f : SpaceTime→SpaceTime} (i : RadiusPreserving f) : Continuous f := by
 apply continuous_iff_continuousAt.mpr
 intro x
 by_cases u : x = 0
 · subst x
   rw [ContinuousAt, euclideanRadius.fixes_origin i.same]
   show ∀ A∈𝓝 (0 : SpaceTime), (A : Set SpaceTime) ∈ map f (𝓝 (0 : SpaceTime))
   intro A h
   obtain ⟨r, b, v⟩ :=
     (Eventually.exists (Eventually.and (self_mem_nhdsWithin : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r)
       ((euclideanRadius.locally_in h).filter_mono nhdsWithin_le_nhds)))
   change ∀ᶠ z in 𝓝 (0 : SpaceTime), f z ∈ A
   exact Eventually.mono
      (euclideanRadius.continuous.continuousAt.eventually (isOpen_Iio.eventually_mem
        (show euclideanRadius 0∈Iio r by rw [euclideanRadius.zero];exact b))) fun z e=>
          @v (f z) ((i.same z).le.trans (le_of_lt e))
 · exact (i.smooth _ u).self_of_nhds.continuousAt

lemma exists_homeomorph {f g : SpaceTime→SpaceTime} (i : RadiusPreserving f)
    (j : RadiusPreserving g) (a : ∀x, g (f x) = x)
 (b : ∀x, f (g x) = x) : ∃F : AmbientHomeomorph, (F : SpaceTime→SpaceTime) = f ∧
   (F.symm : SpaceTime→SpaceTime) = g ∧
    (∀x, x ≠ 0→LocallyInvertible F x) := by
 refine ⟨{toFun := f, invFun := g, left_inv := a, right_inv := b, continuous_toFun := i.cont, continuous_invFun := j.cont}, rfl, rfl, ?_⟩
 intro x y
 have h := i.smooth x y
 have w := j.smooth _ (show f x ≠ 0 by
   intro u;apply y;exact euclideanRadius.eq_zero (by rw [←i.same,u,euclideanRadius.zero]))
 have e :=
   fderiv_comp x (w.self_of_nhds.differentiableAt (by simp)) (h.self_of_nhds.differentiableAt
       (by simp))
 refine ⟨h, LinearMap.injective_iff_surjective.mp ?_⟩
 apply Function.Injective.of_comp (f := fderiv ℝ g (f x)) (g := fderiv ℝ f x)
 change Function.Injective (fderiv ℝ g _ ∘L _)
 rw [←e, show g ∘ f = id from funext a, fderiv_id]
 exact Function.injective_id

structure RadialFamily(f : ℝ→SpaceTime→SpaceTime) : Prop where
 sm(p x)(m : x ≠ 0) : SmoothNear (Function.uncurry f) (p, x)
 same(p x) : euclideanRadius (f p x) = euclideanRadius x
 ray (p)(r : ℝ)(i : 0 < r)(x : SpaceTime) : f p (r • x) = r • f p x
 first : f 0 = id

structure RadialEquivalence(f g : ℝ→SpaceTime→SpaceTime) : Prop extends RadialFamily f where
 rev : RadialFamily g
 left_inv(p x) : g p (f p x) = x
 right_inv(p x) : f p (g p x) = x

def reparametrized(f : ℝ→SpaceTime→SpaceTime) (θ : ℝ→ℝ) (x : SpaceTime) :=
  f (θ (euclideanRadius x)) x

lemma RadialFamily.tier {f} (i : RadialFamily f) {θ} (s : ContDiff ℝ ∞ θ) :
    RadiusPreserving (RadialIsotopy.reparametrized f θ) where
 same x := i.same ..
 smooth x m := by
   let h : SpaceTime→ℝ×SpaceTime := fun z => (θ (euclideanRadius z), z)
   have v : SmoothNear h x :=
     (euclideanRadius.smooth m).mono fun z y => (s.contDiffAt.comp z y).prodMk contDiffAt_id
   exact ((v.self_of_nhds.continuousAt.eventually (i.sm _ _ m)).and v).mono
       fun _ y => y.1.comp _ y.2

lemma RadialEquivalence.tier {f g} (h : RadialEquivalence f g) {θ} (s : ContDiff ℝ ∞ θ) :
   ∃k : AmbientHomeomorph, (k : SpaceTime→SpaceTime) = RadialIsotopy.reparametrized f θ ∧
     (k.symm : SpaceTime→SpaceTime) = RadialIsotopy.reparametrized g θ ∧ ∀x,
       x ≠ 0→LocallyInvertible k x := by
 exact exists_homeomorph (h.toRadialFamily.tier s) (h.rev.tier s)
   (fun _ => by unfold RadialIsotopy.reparametrized; rw[h.same, h.left_inv])
   (fun _ => by unfold RadialIsotopy.reparametrized; rw[h.rev.same, h.right_inv])

def cutoff(t : ℝ) := Real.smoothTransition (t-1)

lemma RadialEquivalence.reach {f g} (h : RadialEquivalence f g) :
     ∃k U : AmbientHomeomorph, RadialIsometry k ∧ PositiveExtension U k ∧
       (k : SpaceTime→SpaceTime) = f 1 ∧ (k.symm : SpaceTime→SpaceTime) = g 1 ∧
        (U : SpaceTime→SpaceTime) = RadialIsotopy.reparametrized f RadialIsotopy.cutoff ∧
          (U.symm : SpaceTime→SpaceTime) = RadialIsotopy.reparametrized g cutoff := by
 obtain ⟨k, a, b, n⟩ := h.tier (contDiff_const (c := (1 : ℝ)))
 change (k : SpaceTime→SpaceTime) = f 1 at a
 obtain ⟨U, e, v, u⟩ :=
   h.tier (θ := RadialIsotopy.cutoff) (Real.smoothTransition.contDiff.comp
       (contDiff_id.sub contDiff_const))
 refine ⟨k, U, ⟨?_, ?_, n⟩, ?_, a, b, e, v⟩
 · rw [a];exact h.same 1
 · rw [a];exact h.ray 1
 have z : (U : SpaceTime→SpaceTime)=ᶠ[𝓝 0]id := by
    rw [e]
    filter_upwards [euclideanRadius.continuous.continuousAt.eventually (isOpen_Iio.eventually_mem
      (show euclideanRadius 0∈Iio (1:ℝ) by rw [euclideanRadius.zero];exact zero_lt_one' ℝ))]
      with x y
    unfold RadialIsotopy.reparametrized RadialIsotopy.cutoff
    rw[ Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr (le_of_lt y)),h.first]
 refine ⟨LocallyInvertible.smoothInvertible (fun x => ?_), ?_, ?_⟩
 · by_cases i : x = 0
   · subst x;exact LocallyInvertible.id.congr z
   exact u _ i
 · rw[LocallyInvertible.pos, z.fderiv_eq];exact LocallyInvertible.pos_id 0
 rw [e, a]
 exact (euclideanRadius.tendsto_atTop.eventually (eventually_ge_atTop 2)).mono fun x i => by
     unfold RadialIsotopy.reparametrized RadialIsotopy.cutoff
     rw[ Real.smoothTransition.one_of_one_le (by linarith)]

end RadialIsotopy

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

namespace RadialIsotopy

structure RayFamily(f : ℝ→SpaceTime→SpaceTime) : Prop where
 sm(p x)(m : x ≠ 0) : SmoothNear (Function.uncurry f) (p, x)
 proper(p)(x)(m : x ≠ 0) : f p x ≠ 0
 ray (p)(r : ℝ)(i : 0 < r)(x : SpaceTime) : f p (r • x) = r • f p x
 first : f 0=id

variable {f g : ℝ→SpaceTime→SpaceTime}

def normalize(f : ℝ→SpaceTime→SpaceTime) (p : ℝ) (x : SpaceTime) :=
  (euclideanRadius x/euclideanRadius (f p x)) • f p x

lemma RayFamily.normalized_radialFamily (i : RayFamily f) : RadialFamily (normalize f) where
 sm p x m := by
    let y := i.sm p x m
    let v := y.self_of_nhds.continuousAt
    have n := i.proper p x m
    filter_upwards [y, (continuousAt_snd (p := (p, x))).eventually (euclideanRadius.smooth m),
       v.eventually (euclideanRadius.smooth n), v.eventually (isOpen_ne.eventually_mem n)] with _ h j k l
    exact ((j.comp _ contDiffAt_snd).div (k.comp _ h) (euclideanRadius.pos l).ne').smul h
 same p x := by
    by_cases u : x = 0
    · subst x; simp [normalize]
    unfold normalize
    rw [euclideanRadius.smul_of_nonneg (div_pos (euclideanRadius.pos u)
          (euclideanRadius.pos (i.proper _ _ u))).le,
       div_mul_cancel₀ _ (euclideanRadius.pos (i.proper _ _ u)).ne']
 ray p k y x := by
    unfold normalize
    rw [i.ray _ _ y, euclideanRadius.smul_of_nonneg y.le, euclideanRadius.smul_of_nonneg y.le,
        mul_div_mul_left _ _ y.ne',
      smul_comm]
 first:= by
    unfold normalize
    rw[i.first]
    funext x
    by_cases u : x = 0
    · simp [u]
    simp [(euclideanRadius.pos u).ne']

def InverseUpToScale(f g : ℝ→SpaceTime→SpaceTime) : Prop :=
   ∀p x, x ≠ 0→∃a : ℝ, 0 < a ∧ g p (f p x) = a • x

lemma InverseUpToScale.cancel (i : RayFamily f) (j : RayFamily g) (k : InverseUpToScale f g) (p)
    (x) :
   normalize g p (normalize f p x) = x := by
 have m : euclideanRadius (normalize g p (normalize f p x)) = euclideanRadius x :=
   (j.normalized_radialFamily.same _ _).trans (i.normalized_radialFamily.same _ _)
 by_cases u : x = 0
 · subst u; exact euclideanRadius.eq_zero (m.trans euclideanRadius.zero)
 have w := euclideanRadius.pos u
 have q : normalize f p x ≠ 0 := euclideanRadius.nz ((i.normalized_radialFamily.same p x).symm ▸ w)
 obtain ⟨a, t, o⟩ := k p x u
 have e : ∃r : ℝ, 0 < r ∧ normalize g p (normalize f p x) = r • x := by
    refine ⟨_, mul_pos (div_pos (euclideanRadius.pos q) (euclideanRadius.pos (j.proper p _ q)))
       (mul_pos (div_pos w (euclideanRadius.pos (i.proper p _ u))) t), ?_⟩
    rw [mul_smul, mul_smul, ←o, ←j.ray _ _ (div_pos w (euclideanRadius.pos (i.proper p _ u)))]
    rfl
 obtain ⟨r, n, z⟩ := e
 rw[z, euclideanRadius.smul_of_nonneg n.le] at m
 rw [z, mul_right_cancel₀ w.ne' (m.trans (one_mul _).symm), one_smul]

lemma InverseUpToScale.normalized_radialEquivalence (i : RayFamily f) (j : RayFamily g) (k : InverseUpToScale f g)
    (h : InverseUpToScale g f) :
    RadialEquivalence (normalize f) (normalize g) := ⟨i.normalized_radialFamily,
        j.normalized_radialFamily, cancel i j k, cancel j i h⟩

end RadialIsotopy

end

end OAI.Geometry.Skein.Projection
