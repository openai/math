import OAI.Geometry.Manifold.Gluing.CollarGluing

/-!
Cyclically permuting three corner pieces gives a homeomorphism smooth off their common junction.
Radial interpolation smooths a change of angular coordinates in the normal plane.
-/

namespace OAI.Geometry.Manifold.Gluing.RadialSmoothing

open Function _root_.Topology Set Filter Metric Real _root_.Manifold
open scoped ContDiff NNReal _root_.Manifold _root_.Topology
noncomputable section

abbrev Plane := ℝ × ℝ

abbrev radiusSq (x : Plane) := Rounding.radiusSq x.1 x.2

def radius (x : Plane) := √(radiusSq x)

lemma radius_nonneg (x : Plane) : 0 ≤ radius x := Real.sqrt_nonneg _

lemma radius_sq (x : Plane) : radius x ^2 = radiusSq x :=
  Real.sq_sqrt (by unfold radiusSq Rounding.radiusSq; positivity)

lemma radius_pos {x : Plane} (h : x ≠ 0) : 0 < radius x := by
 by_contra! k
 have h₀ := le_antisymm k (radius_nonneg x)
 apply h; have p := radius_sq x; rw [h₀] at p; unfold radiusSq Rounding.radiusSq at p
 apply Prod.ext <;> change _ = (0 : ℝ)
 · nlinarith only [p, sq_nonneg x.2]
 nlinarith only [p, sq_nonneg x.1]

lemma radius_zero : radius 0 = 0 := by norm_num [radius, Rounding.radiusSq]

@[fun_prop] lemma continuous_radius : Continuous radius := by
  unfold radius radiusSq Rounding.radiusSq; fun_prop

lemma radius_smooth {x : Plane} (h : x ≠ 0) : ContDiffAt ℝ ∞ radius x := by
 have s : radiusSq x ≠ 0 := by rw [←radius_sq]; exact (pow_ne_zero _ (radius_pos h).ne')
 unfold radius; exact ContDiffAt.sqrt (f := radiusSq) (by unfold radiusSq Rounding.radiusSq; fun_prop) s

def ofPolar (r t : ℝ) : Plane := (r * ((1-t^2)/(1+t^2)), r * (2*t/(1+t^2)))

def slope (x : Plane) := x.2 / (radius x+x.1)

def InChart (x : Plane) := 0 < radius x + x.1

lemma radius_ofPolar (r t : ℝ) (hr : 0 ≤ r) : radius (ofPolar r t) = r := by
 have h : radiusSq (ofPolar r t) = r*r := by
  dsimp [Rounding.radiusSq, radiusSq, ofPolar]; field_simp; ring
 unfold radius; rw [h, Real.sqrt_mul_self hr]

lemma inChart_ofPolar (r t : ℝ) (hr : 0 < r) : InChart (ofPolar r t) := by
 unfold InChart; rw [radius_ofPolar r t hr.le]; dsimp [ofPolar]; field_simp [show 0 < 1+t^2 by positivity]; ring_nf; nlinarith

lemma ne_zero {x : Plane} (h : InChart x) : x ≠ 0 := by
 intro e; subst x; dsimp only [InChart] at h; rw [radius_zero] at h; norm_num at h

lemma slope_ofPolar (r t : ℝ) (hr : 0 < r) : slope (ofPolar r t) = t := by
 unfold slope
 apply (div_eq_iff (inChart_ofPolar r t hr).ne').2; rw [radius_ofPolar r t hr.le]; dsimp [ofPolar]; field_simp; ring

lemma ofPolar_coords {x : Plane} (h : InChart x) : ofPolar (radius x) (slope x) = x := by
 have a := radius_pos (ne_zero h)
 have e := radius_sq x
 unfold radiusSq Rounding.radiusSq at e
 have hh : 0 < radius x + x.1 := h
 apply Prod.ext
 · dsimp only [ofPolar, slope]; field_simp; grind
 dsimp only [ofPolar, slope]; field_simp; grind

lemma isOpen_chart : IsOpen {x | InChart x} := isOpen_lt continuous_const (continuous_radius.add continuous_fst)

lemma ofPolar_smooth : ContDiff ℝ ∞ (Function.uncurry ofPolar) := by
 show ContDiff ℝ ∞ (fun x : Plane => ofPolar x.1 x.2)
 unfold ofPolar; fun_prop (disch := first | (intros; positivity) | positivity)

lemma slope_smooth {x : Plane} (h : InChart x) : ContDiffAt ℝ ∞ slope x :=
  (contDiffAt_snd.div ((radius_smooth (ne_zero h)).add contDiffAt_fst) h.ne')

structure RadialMap where
 e : Plane ≃ₜ Plane
 smooth_off_origin (x) (h : x ≠ 0) : ContDiffAt ℝ ∞ e x
 symm_smooth_off_origin (x) (h : x ≠ 0) : ContDiffAt ℝ ∞ e.symm x
 radius_eq (x) : radius (e x) = radius x
 germ_off_chart (x : Plane) (_ : x ≠ 0) (_ : ¬ InChart x) : ⇑e =ᶠ[𝓝 x] id
 slopeBound : ℝ
 positive : 0 < slopeBound
 fixes_large_slope (r t : ℝ) (hr : 0 < r) (ht : slopeBound ≤ |t|) : e (ofPolar r t)=ofPolar r t

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]
/-- Smooth local diffeomorphism test on open Euclidean/linear charts. -/
private theorem localDiffeoAt_of_fderiv [CompleteSpace E] {s : Set E} {x : E} (hx : s ∈ 𝓝 x)
    {f : E → F} {φ : E ≃L[ℝ] F} (h : ContDiffOn ℝ ∞ f s)
    (hf : HasFDerivAt f (φ : E →L[ℝ] F) x) :
    IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f x := by
  have ha := h.contDiffAt hx
  have hm : fderiv ℝ f ⁻¹' range ((↑) : (E ≃L[ℝ] F) → E →L[ℝ] F) ∈ 𝓝 x :=
    (ha.continuousAt_fderiv (by simp)) (hf.fderiv.symm ▸ φ.nhds)
  obtain ⟨u, hu, ho, hb⟩ := _root_.mem_nhds_iff.mp (inter_mem hx hm)
  let e := ha.toOpenPartialHomeomorph f hf (by simp)
  let Q := e.restrOpen u ho
  have q : Q.source ⊆ u := by rw [OpenPartialHomeomorph.restrOpen_source]; exact inter_subset_right
  have hr : ContDiffOn ℝ ∞ f Q.source := h.mono (q.trans (hu.trans inter_subset_left))
  have he : ContDiffOn ℝ ∞ Q.symm Q.target := by
    intro y hy
    let v := Q.symm y
    have r := Q.map_target hy
    let ⟨w, hw⟩ := (hu (q r)).2
    have ht : ContDiffAt ℝ ∞ f v := hr.contDiffAt (Q.open_source.mem_nhds r)
    refine (Q.contDiffAt_symm hy (show HasFDerivAt Q (w : E →L[ℝ] F) (Q.symm y) from ?_)
        ht).contDiffWithinAt
    rw [hw]
    exact (ht.differentiableAt (by simp)).hasFDerivAt
  let P : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, F) E F ∞ := {
    __ := Q
    contMDiffOn_toFun := hr.contMDiffOn
    contMDiffOn_invFun := he.contMDiffOn }
  exact ⟨P, show x ∈ e.source ∩ u from ⟨ha.mem_toOpenPartialHomeomorph_source _ _, hb⟩,
    fun _ _ => rfl⟩

namespace RadialMap
variable (G : RadialMap)

lemma map_zero : G.e 0 = 0 := by
 by_contra h; exact not_le_of_gt (radius_pos h) ((G.radius_eq (0 : Plane)).le.trans radius_zero.le)

lemma fixed_off_chart (x) (h : ¬InChart x) : G.e x = x := by
 by_cases e : x = 0
 · rw [e]; exact G.map_zero
 exact (G.germ_off_chart x e h).eq_of_nhds

lemma inChart_iff (x) : InChart (G.e x) ↔ InChart x := by
 constructor
 · intro h'; by_contra h
   rw [G.fixed_off_chart x h] at h'; exact h h'
 · intro h; by_contra! e
   exact e ((G.e.injective (G.fixed_off_chart (G.e x) e)).symm ▸ h)

def angleMap (r t : ℝ) := slope (G.e (ofPolar r t))

def angleInv (r t : ℝ) := slope (G.e.symm (ofPolar r t))

lemma ofPolar_angleMap (r t) (hr : 0 < r) : ofPolar r (G.angleMap r t) = G.e (ofPolar r t) := by
 have k := ofPolar_coords ((G.inChart_iff _).mpr (inChart_ofPolar r t hr))
 rw [G.radius_eq, radius_ofPolar r t hr.le] at k; exact k

lemma angleInv_angleMap (r t) (hr : 0 < r) : G.angleInv r (G.angleMap r t) = t := by
 unfold angleInv; rw [G.ofPolar_angleMap r t hr, G.e.symm_apply_apply, slope_ofPolar r t hr]

lemma angleMap_eq_self (r t) (hr : 0 < r) (h : G.slopeBound ≤ |t|) : G.angleMap r t = t := by
 unfold angleMap; rw [G.fixes_large_slope r t hr h, slope_ofPolar r t hr]

lemma smooth_angleMap (x : Plane) (hx : 0 < x.1) :
    ContDiffAt ℝ ∞ (Function.uncurry G.angleMap) x := by
 have h := inChart_ofPolar x.1 x.2 hx
 exact (slope_smooth ((G.inChart_iff _).2 h)).comp x ((G.smooth_off_origin _ (ne_zero h)).comp x
     ofPolar_smooth.contDiffAt)

lemma differentiable_angleMap (r t) (hr : 0 < r) : DifferentiableAt ℝ (G.angleMap r) t :=
 ((G.smooth_angleMap (r, t) hr).differentiableAt (by simp)).comp t
   ((differentiableAt_const r).prodMk differentiableAt_id)

lemma angleMap_deriv_pos (r t) (hr : 0 < r) : 0 < deriv (G.angleMap r) t := by
 let f := G.angleMap r; let g := G.angleInv r
 have h₁ := G.differentiable_angleMap r t hr; change DifferentiableAt ℝ f t at h₁
 have h' := inChart_ofPolar r (f t) hr
 have h'' := G.inChart_iff (G.e.symm (ofPolar r (f t))); rw [G.e.apply_symm_apply] at h''
 have H (v : ℝ) : DifferentiableAt ℝ f v := G.differentiable_angleMap r v hr
 have h₂ : DifferentiableAt ℝ g (f t) := by
  have p : ContDiffAt ℝ ∞ (Function.uncurry G.angleInv) (r, f t) :=
   (slope_smooth (h''.mp h')).comp (r, f t) ((G.symm_smooth_off_origin _ (ne_zero h')).comp (r, f t) ofPolar_smooth.contDiffAt)
  exact (p.differentiableAt (by simp)).comp _ ((differentiableAt_const r).prodMk
      differentiableAt_id)
 have k : deriv g (f t) * deriv f t = 1 := by
  rw [← deriv_comp t h₂ h₁, show g ∘ f = id from funext (fun t => G.angleInv_angleMap r t hr),
      deriv_id]
 have ii : Injective f := LeftInverse.injective (g := g) (fun a => G.angleInv_angleMap r a hr)
 have m : Monotone f := by
   intro x y h
   let w := -(G.slopeBound+|x|+|f y|)
   have p : w ≤ x := by dsimp only [w]; linarith only [G.positive, neg_le_abs x, abs_nonneg (f y)]
   have d : w ≤ f y := by dsimp only [w]; linarith only [G.positive, neg_le_abs (f y), abs_nonneg x]
   have d' : f w = w := G.angleMap_eq_self _ _ hr (by dsimp only [w]; rw [abs_neg]; rw [abs_of_nonneg (by linarith only [abs_nonneg x, abs_nonneg (f y), G.positive])]; linarith only [abs_nonneg x, abs_nonneg (f y)])
   by_contra! q
   obtain ⟨z, Y, hz⟩ :=
     intermediate_value_Icc p ((Differentiable.continuous H).continuousOn) (show f y ∈
         Icc (f w) (f x) from ⟨d'.symm ▸ d, q.le⟩)
   have i := ii hz
   have a := le_antisymm h (i ▸ Y.2 : y ≤ x)
   exact lt_irrefl _ (a ▸ q)
 change 0 < deriv f t
 have D := Monotone.deriv_nonneg (x := t) m
 contrapose! k; rw [le_antisymm k D, mul_zero]; norm_num

variable (ε : ℝ)

def cutoff (r : ℝ) := smoothTransition (2*r/ε-1)

lemma cutoff_smooth : ContDiff ℝ ∞ (cutoff ε) :=
  smoothTransition.contDiff.comp (show ContDiff ℝ ∞ (fun r : ℝ => 2*r/ε-1) from by fun_prop)

lemma cutoff_zero (h : 0 < ε) (r : ℝ) (hr : r ≤ ε/2) : cutoff ε r = 0 :=
  smoothTransition.zero_of_nonpos (by
 rw [sub_nonpos]; apply (div_le_iff₀ h).mpr; linarith)

lemma cutoff_one (h : 0 < ε) (r : ℝ) (hr : ε ≤ r) : cutoff ε r = 1 :=
  smoothTransition.one_of_one_le (by
 apply le_sub_left_of_add_le; apply (le_div_iff₀ h).mpr; linarith)

def angleInterpolation (r t) := cutoff ε r * (G.angleMap r t) + (1-cutoff ε r)*t

lemma smooth_interpolation (x : Plane) (hx : 0 < x.1) :
    ContDiffAt ℝ ∞ (uncurry (G.angleInterpolation ε)) x :=
 (((cutoff_smooth ε).contDiffAt.comp x contDiffAt_fst).mul (G.smooth_angleMap x hx)).add
   ((contDiffAt_const.sub ((cutoff_smooth ε).contDiffAt.comp x contDiffAt_fst)).mul contDiffAt_snd)

lemma deriv_interpolation_pos (r t : ℝ) (hr : 0 < r) : 0 < deriv (G.angleInterpolation ε r) t := by
 erw [((((G.differentiable_angleMap r t hr).hasDerivAt.const_mul (cutoff ε r)).add
         ((hasDerivAt_id' t).const_mul (1-cutoff ε r))).deriv)]
 have v := G.angleMap_deriv_pos r t hr
 have w : 1-cutoff ε r ≥ 0 := sub_nonneg.mpr (smoothTransition.le_one _)
 have d : 0 ≤ cutoff ε r := smoothTransition.nonneg _
 rcases eq_or_lt_of_le d with i|i
 · rw [← i]; norm_num
 positivity

lemma interpolation_bijective (r) (hr : 0 < r) : Bijective (G.angleInterpolation ε r) := by
 refine ⟨(strictMono_of_deriv_pos (fun t => G.deriv_interpolation_pos ε r t hr)).injective, ?_⟩
 let F := G.angleInterpolation ε r
 have h (t) (h : G.slopeBound ≤ |t|) : F t=t := by unfold F angleInterpolation; rw [G.angleMap_eq_self r t hr h]; ring
 intro t
 let u := G.slopeBound+|t|; have k : G.slopeBound ≤ u := by dsimp only [u]; exact le_add_of_nonneg_right (abs_nonneg _)
 have w : 0 ≤ u := G.positive.le.trans k
 have p : -u ≤ t := by dsimp only [u]; linarith [neg_le_abs t, G.positive]
 have q : t ≤ u := by dsimp only [u]; linarith [le_abs_self t, G.positive]
 obtain ⟨x, -, e⟩ :=
   intermediate_value_Icc (p.trans q)
     (((Differentiable.continuous (fun v : ℝ => differentiableAt_of_deriv_ne_zero
           (G.deriv_interpolation_pos ε r v hr).ne')).continuousOn))
    (b:=u) (show t ∈ Icc (F (-u)) (F u) from ⟨by rw [h (-u) (by rwa [abs_neg,abs_of_nonneg w])]; exact p,
      by rw [h u (by rwa [abs_of_nonneg w])]; exact q⟩)
 exact ⟨x, e⟩

abbrev planeAtlas : SmoothStructure Plane 2 := SmoothStructure.self Plane (by simp [Plane])

def chart : planeAtlas.PartialDiffeo planeAtlas where
 toFun := Function.uncurry ofPolar
 invFun x := (radius x, slope x)
 source := {x | 0 < x.1}
 open_source := isOpen_lt continuous_const continuous_fst
 target := {x | InChart x}
 open_target := isOpen_chart
 map_source' _x h := inChart_ofPolar _ _ h
 map_target' _x h := radius_pos (ne_zero h)
 left_inv' _x h := Prod.ext (radius_ofPolar _ _ h.le) (slope_ofPolar _ _ h)
 right_inv' _x h := ofPolar_coords h
 contMDiffOn_toFun := ofPolar_smooth.contDiffOn.contMDiffOn
 contMDiffOn_invFun := (show ContDiffOn ℝ ∞ (fun x : Plane => (radius x,slope x)) {x| InChart x} from fun _x hx =>
   ((radius_smooth (ne_zero hx)).prodMk (slope_smooth hx)).contDiffWithinAt).contMDiffOn

def polarInterpolation (x : Plane) := (x.1, G.angleInterpolation ε x.1 x.2)

lemma polarInterpolation_local (x : Plane) (hx : 0 < x.1) :
    planeAtlas.LocalDiffeoAt planeAtlas (G.polarInterpolation ε) x := by
 have v (x : Plane) (h : 0 < x.1) : ContDiffAt ℝ ∞ (G.polarInterpolation ε) x :=
   contDiffAt_fst.prodMk (G.smooth_interpolation ε x h)
 let s := {x : Plane | 0 < x.1}
 have e : s ∈ 𝓝 x := IsOpen.mem_nhds (isOpen_lt continuous_const continuous_fst) hx
 have h : ContDiffOn ℝ ∞ (G.polarInterpolation ε) s := fun x hx => (v x hx).contDiffWithinAt
 let L := fderiv ℝ (G.polarInterpolation ε) x; have f : HasFDerivAt (G.polarInterpolation ε) L x := ((v x hx).differentiableAt (by simp)).hasFDerivAt
 have u := (G.smooth_interpolation ε x hx).differentiableAt (by simp); have J := hasFDerivAt_fst (𝕜 := ℝ) (p := x)
 have l (w : Plane) : (L w).1 = w.1 := by
   unfold L polarInterpolation; erw [(J.prodMk u.hasFDerivAt).fderiv]; rfl
 let d := deriv (G.angleInterpolation ε x.1) x.2
 have hd : 0 < d := G.deriv_interpolation_pos ε x.1 x.2 hx
 have tick : HasDerivAt (fun t => (x.1, t)) ((0, 1) : Plane) x.2 := by
   convert! (hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id' x.2) using 1
 have m : (L (0, 1)).2 = d := by
   have w := f.comp_hasDerivAt x.2 tick
   exact (((hasFDerivAt_snd (𝕜 := ℝ)).comp_hasDerivAt x.2 w).deriv).symm
 have hz : Injective L := by
    refine (LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr (fun w k => ?_)) :
        Injective L.toLinearMap)
    change L _ = 0 at k
    have a : w.1=0 := by rw [← l, k]; rfl
    have b : (w.2 • ((0, 1) : Plane)) = w := Prod.ext (by simp [a]) (by simp)
    have c : w.2 • L (0,1)=0 := by rw [← map_smul, b,k]
    have w0 : w.2*d=0 := by rw [← m]; exact congrArg Prod.snd c
    exact Prod.ext a ((mul_eq_zero.mp w0).resolve_right hd.ne')
 let T :=
   (LinearEquiv.ofBijective L.toLinearMap ⟨hz, LinearMap.surjective_of_injective
         hz⟩).toContinuousLinearEquiv
 exact localDiffeoAt_of_fderiv e h (show HasFDerivAt (G.polarInterpolation ε)
     (T : Plane →L[ℝ] Plane) x from f)

open Classical in

def interpolate (x : Plane) :=
  if InChart x then ofPolar (radius x) (G.angleInterpolation ε (radius x) (slope x)) else x

lemma interpolate_on_chart {x} (h : InChart x) :
    G.interpolate ε x = ofPolar (radius x) (G.angleInterpolation ε (radius x) (slope x)) := by
  rw [interpolate, ite_eq_left h]

lemma interpolate_off_chart {x} (h : ¬InChart x) : G.interpolate ε x = x := by
  rw [interpolate, ite_eq_right h]

lemma interpolate_inChart (x : Plane) : InChart (G.interpolate ε x) ↔ InChart x := by
 by_cases h : InChart x
 · rw [G.interpolate_on_chart ε h]; exact iff_of_true (inChart_ofPolar _ _ (radius_pos (ne_zero h))) h
 rw [G.interpolate_off_chart ε h]

lemma radius_interpolate (x) : radius (G.interpolate ε x) = radius x := by
 by_cases h : InChart x
 · rw [G.interpolate_on_chart ε h, radius_ofPolar _ _ (radius_nonneg x)]
 rw [G.interpolate_off_chart ε h]

lemma smooth (x : Plane) (hx : InChart x) :
    planeAtlas.LocalDiffeoAt planeAtlas (G.interpolate ε) x := by
 have e :=
   (show planeAtlas.LocalDiffeoAt planeAtlas ((chart : Plane→Plane) ∘ G.polarInterpolation ε ∘
         chart.symm) x from
   SmoothStructure.LocalDiffeoAt.comp (SmoothStructure.localDiffeoAt_of_partial chart.symm hx) (SmoothStructure.LocalDiffeoAt.comp (G.polarInterpolation_local ε _ (radius_pos (ne_zero hx))) (SmoothStructure.localDiffeoAt_of_partial chart (radius_pos (ne_zero hx)))))
 refine SmoothStructure.LocalDiffeoAt.congr_of_eventuallyEq e ?_
 filter_upwards [isOpen_chart.mem_nhds hx] with z hz; exact (G.interpolate_on_chart ε hz).symm

lemma interpolate_small (h : 0 < ε) {x} (hx : radius x ≤ ε/2) : G.interpolate ε x = x := by
 by_cases ha : InChart x
 · rw [G.interpolate_on_chart ε ha, angleInterpolation, cutoff_zero ε h (radius x) hx]; simpa using ofPolar_coords ha
 exact G.interpolate_off_chart ε ha

lemma interpolate_large {x} (hx : ε ≤ radius x) (hp : 0 < ε) : G.interpolate ε x = G.e x := by
 by_cases h : InChart x
 · rw [G.interpolate_on_chart ε h, angleInterpolation, cutoff_one ε hp _ hx]
   rw [one_mul, sub_self, zero_mul, add_zero, G.ofPolar_angleMap _ _ (lt_of_lt_of_le hp hx),
       ofPolar_coords h]
 exact (G.interpolate_off_chart ε h).trans (G.fixed_off_chart _ h).symm

lemma fixes {x} (h : G.e x = x) : G.interpolate ε x = x := by
 by_cases a : InChart x
 · rw [G.interpolate_on_chart ε a, angleInterpolation, angleMap, ofPolar_coords a, h]
   convert! ofPolar_coords a using 1; ring_nf
 exact G.interpolate_off_chart ε a

lemma interpolate_local (x : Plane) (h : 0 < ε) :
    planeAtlas.LocalDiffeoAt planeAtlas (G.interpolate ε) x := by
 by_cases k : InChart x
 · exact G.smooth ε x k
 refine SmoothStructure.LocalDiffeoAt.congr_of_eventuallyEq (planeAtlas.id_local x) ?_
 by_cases e : x = 0
 · subst x
   filter_upwards [continuous_radius.continuousAt (x := 0) ((isOpen_Iio (a := ε/2)).mem_nhds (show radius 0 < ε/2 from by rw [radius_zero]; positivity))] with x hx
   exact (G.interpolate_small ε h (le_of_lt (show _ < ε/2 from hx))).symm
 filter_upwards [G.germ_off_chart x e k] with y hy
 exact (G.fixes ε hy).symm

lemma interpolate_bijective : Bijective (G.interpolate ε) := by
 constructor
 · intro x y e
   have p : radius x = radius y :=
     (G.radius_interpolate ε x).symm.trans ((congrArg radius e).trans (G.radius_interpolate ε y))
   have a : InChart x ↔ InChart y := by rw [← G.interpolate_inChart ε x,← G.interpolate_inChart ε y,e]
   by_cases h : InChart x
   · have k := a.mp h; rw [G.interpolate_on_chart ε h, G.interpolate_on_chart ε k, p] at e; have v := congrArg slope e
     rw [slope_ofPolar _ _ (radius_pos (ne_zero k)), slope_ofPolar _ _
         (radius_pos (ne_zero k))] at v
     exact (ofPolar_coords h).symm.trans ((show ofPolar (radius x) _ = ofPolar (radius y)
           (slope y) from
       by rw [p,(G.interpolation_bijective ε (radius y) (radius_pos (ne_zero k))).1 v]).trans (ofPolar_coords k))
   rw [G.interpolate_off_chart ε h, G.interpolate_off_chart ε (fun q => h (a.mpr q))] at e; exact e
 intro y
 by_cases h : InChart y
 · have v := radius_pos (ne_zero h); obtain ⟨z, e⟩ := (G.interpolation_bijective ε (radius y) v).2 (slope y)
   exact ⟨ofPolar (radius y) z, by rw [G.interpolate_on_chart ε (inChart_ofPolar _ _ v), radius_ofPolar _ _ v.le, slope_ofPolar _ _ v, e]; exact ofPolar_coords h⟩
 exact ⟨y, G.interpolate_off_chart ε h⟩

def smoothed (h : 0 < ε) : planeAtlas.Diffeo planeAtlas :=
  IsLocalDiffeomorph.diffeomorphOfBijective (fun x => G.interpolate_local ε x h)
    (G.interpolate_bijective ε)

lemma smoothed_large (h : 0 < ε) (x) (hx : ε ≤ radius x) : G.smoothed ε h x = G.e x :=
  G.interpolate_large ε hx h

end RadialMap

end

end OAI.Geometry.Manifold.Gluing.RadialSmoothing

namespace OAI.Geometry.Manifold.Gluing.TripleGluing

open Function _root_.Topology Filter TopologicalSpace Set Metric _root_.Manifold
open scoped ContDiff _root_.Manifold _root_.Topology
noncomputable section

open Rounding CollarGluing

variable {A B C X Y Z U : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace U]
  {n : ℕ} {J : OpenManifold n} {a : CollaredManifold A J} {b : CollaredManifold B J}
    {c : CollaredManifold C J}

theorem boundary_id_local {P : CollarGluing a.collar b.collar X} {bk Bk : SmoothStructure X (n+1)}
    (p : P.Smooth bk) (q : P.Smooth Bk) :
    bk.LocalDiffeo Bk id := by
 intro x
 rcases (CollaredManifold.seamAtlas a b P.pushout).covers x with ⟨x,rfl⟩|⟨x,rfl⟩|⟨x,rfl⟩
 · exact SmoothStructure.LocalDiffeoAt.cancel_right (p.red x) (q.red x)
 · exact SmoothStructure.LocalDiffeoAt.cancel_right (p.blue x) (q.blue x)
 exact SmoothStructure.LocalDiffeoAt.cancel_right (p.tube_local x) (q.tube_local x)

theorem collar_local {L : Corner X a b} {R : Corner Y a c} {W : Type} [TopologicalSpace W]
  (D : CornerGluing L.toCornerCollars R.toCornerCollars W U) {bk : SmoothStructure U (n+1)}
    (δ : (⟨D.p, D.q, D.boundaryPushout⟩ : CollarGluing b.collar c.collar U).Smooth bk) :
  (bk.prod unitIntervalAtlas).LocalDiffeo D.interiorManifold.atlas (D.gluedManifold.innerCollar) :=
   SmoothStructure.LocalDiffeo.comp (SmoothStructure.LocalDiffeo.prod
       (boundary_id_local δ (CollarGluing.smooth_gluedAtlas (⟨D.p, D.q, D.boundaryPushout⟩ :
           CollarGluing b.collar c.collar U))) unitIntervalAtlas.id_local) D.local_innerCollar

def sewnPiece {L : Corner X a b} {R : Corner Y a c} {W : Type} [TopologicalSpace W]
  (D : CornerGluing L.toCornerCollars R.toCornerCollars W U) {bk : SmoothStructure U (n+1)}
    (δ : (⟨D.p, D.q, D.boundaryPushout⟩ : CollarGluing b.collar c.collar U).Smooth bk) :
    CollaredManifold W (OpenManifold.mk U bk) where
 collar := D.boundary
 inner := D.gluedManifold.inner
 mem_inner_iff := D.mem_interior_iff
 collar_local := collar_local D δ

variable [T2Space A] [T2Space B] [T2Space C] [CompactSpace J.X]

structure Prism {A B C X Y Z : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    [TopologicalSpace X]
  [TopologicalSpace Y] [TopologicalSpace Z] {n : ℕ} {J : OpenManifold n} [CompactSpace J.X]
    {a : CollaredManifold A J} {b : CollaredManifold B J} {c : CollaredManifold C J} [T2Space A]
    [T2Space B] [T2Space C]
  (L : Corner X a b) (R : Corner Y a c) (N : Corner Z b c) (W K Ξ : Type)
  [TopologicalSpace W] [TopologicalSpace K] [TopologicalSpace Ξ] where
 firstGluing : CornerGluing L.toCornerCollars R.toCornerCollars W K
 boundaryAtlas : SmoothStructure K (n+1)
 smooth_boundary : (⟨firstGluing.p, firstGluing.q, firstGluing.boundaryPushout⟩ : CollarGluing b.collar c.collar K).Smooth boundaryAtlas
 cap : WithBoundary Z boundaryAtlas
 cap_corner : N = (⟨firstGluing.p, firstGluing.q, firstGluing.boundaryPushout⟩ : CollarGluing b.collar c.collar K).splitCorner standard cap smooth_boundary
 capGluing : CollarGluing firstGluing.gluedManifold.collar cap.collar Ξ

namespace Prism
variable {K W Ξ : Type} [TopologicalSpace W] [TopologicalSpace K] [TopologicalSpace Ξ]
  {L : Corner X a b} {R : Corner Y a c} {N : Corner Z b c} (D : Prism L R N W K Ξ)

abbrev seam : CollarGluing b.collar c.collar K :=
  ⟨D.firstGluing.p, D.firstGluing.q, D.firstGluing.boundaryPushout⟩

abbrev sewnManifold : CollaredManifold W (OpenManifold.mk K D.boundaryAtlas) :=
  sewnPiece D.firstGluing D.smooth_boundary

abbrev atlas : SmoothStructure Ξ (n+1+1) := D.sewnManifold.gluedAtlas D.cap D.capGluing.pushout

lemma smooth_capGluing : D.capGluing.Smooth (R := D.sewnManifold) (B := D.cap) D.atlas := by
  exact CollarGluing.smooth_gluedAtlas (R := D.sewnManifold) (B := D.cap) D.capGluing

abbrev left (x : X) := D.capGluing.i (D.firstGluing.i x)

abbrev right (x : Y) := D.capGluing.i (D.firstGluing.j x)

abbrev tip := D.capGluing.j

lemma left_eq_right (x : A) : D.left (L.red.boundary x) = D.right (R.red.boundary x) :=
  congrArg D.capGluing.i (D.firstGluing.pushout.commutes x)

lemma cap_red (x : B × Half) : N.red.map x = D.cap.collar.map (D.seam.tile standard x) :=
  congrArg (fun u : Corner Z b c => u.red.map x) D.cap_corner

lemma cap_blue (x : C × Half) :
    N.blue.map x = D.cap.collar.map (D.seam.swap.tile standard.flip x) :=
  congrArg (fun u : Corner Z b c => u.blue.map x) D.cap_corner

lemma cap_red_boundary (x : B) : N.red.boundary x = D.cap.collar.boundary (D.firstGluing.p x) :=
  (congrArg (fun u : Corner Z b c => u.red.boundary x) D.cap_corner).trans
    (D.seam.faceCollar_boundary ..)

lemma cap_blue_boundary (x : C) : N.blue.boundary x = D.cap.collar.boundary (D.firstGluing.q x) :=
  (congrArg (fun u : Corner Z b c => u.blue.boundary x) D.cap_corner).trans
    (D.seam.swap.faceCollar_boundary ..)

lemma left_eq_tip (x : B) : D.left (L.blue.boundary x) = D.tip (N.red.boundary x) := by
 change D.capGluing.i _ = D.capGluing.j _
 change D.capGluing.i (D.firstGluing.i (L.blue.map (x, 0))) = _
 rw [← D.firstGluing.collarMap_left x 0, D.cap_red_boundary]; exact D.capGluing.pushout.commutes (D.firstGluing.p x)

lemma right_eq_tip (x : C) : D.right (R.blue.boundary x) = D.tip (N.blue.boundary x) := by
 change D.capGluing.i _ = D.capGluing.j _
 change D.capGluing.i (D.firstGluing.j (R.blue.map (x, 0))) = _
 rw [← D.firstGluing.collarMap_right x 0, D.cap_blue_boundary]; exact D.capGluing.pushout.commutes (D.firstGluing.q x)

lemma cover (x : Ξ) : x ∈ range D.left ∨ x ∈ range D.right ∨ x ∈ range D.tip := by
 rcases D.capGluing.pushout.onto x with ⟨v,rfl⟩|h
 · rcases D.firstGluing.pushout.onto v with ⟨v,rfl⟩|⟨v,rfl⟩
   · exact Or.inl ⟨v, rfl⟩
   exact Or.inr (Or.inl ⟨v, rfl⟩)
 exact Or.inr (Or.inr h)

structure CompatibleMaps (Q : Type) [TopologicalSpace Q] where
 x : ContinuousMap X Q
 y : ContinuousMap Y Q
 z : ContinuousMap Z Q
 xy (v : A) : x (L.red.boundary v) = y (R.red.boundary v)
 yz (v : C) : y (R.blue.boundary v) = z (N.blue.boundary v)
 xz (v : B) : x (L.blue.boundary v) = z (N.red.boundary v)

abbrev PieceMaps (_D : Prism L R N W K Ξ) (Q : Type) [TopologicalSpace Q] :=
  CompatibleMaps (L := L) (R := R) (N := N) Q

def fold (q : D.PieceMaps U) : ContinuousMap Ξ U :=
 D.capGluing.pushout.lift (D.firstGluing.pushout.lift q.x q.y q.xy) q.z (by
  intro v; rcases D.firstGluing.boundaryPushout.onto v with ⟨v,rfl⟩|⟨v,rfl⟩
  · change D.firstGluing.pushout.lift q.x q.y q.xy (D.firstGluing.collarMap (D.firstGluing.p v,
          0)) = q.z (D.cap.collar.boundary (D.firstGluing.p v))
    erw [D.firstGluing.collarMap_left, ClosedSpan.IsPushout.lift_left, ← D.cap_red_boundary]; exact q.xz v
  change D.firstGluing.pushout.lift q.x q.y q.xy (D.firstGluing.collarMap (D.firstGluing.q v, 0)) =
    q.z (D.cap.collar.boundary (D.firstGluing.q v))
  erw [D.firstGluing.collarMap_right, ClosedSpan.IsPushout.lift_right, ← D.cap_blue_boundary]; exact q.yz v)

theorem fold_x (q : D.PieceMaps U) (x : X) : D.fold q (D.left x) = q.x x := by
  erw [fold, left, ClosedSpan.IsPushout.lift_left, ClosedSpan.IsPushout.lift_left]

theorem fold_y (q : D.PieceMaps U) (x : Y) : D.fold q (D.right x) = q.y x := by
  erw [fold, right, ClosedSpan.IsPushout.lift_left, ClosedSpan.IsPushout.lift_right]

theorem fold_z (q : D.PieceMaps U) (x : Z) : D.fold q (D.tip x) = q.z x := by
  rw [fold, tip, ClosedSpan.IsPushout.lift_right]

lemma closed_left : IsClosedEmbedding D.left :=
  D.capGluing.pushout.closed_left.comp D.firstGluing.pushout.closed_left

lemma closed_right : IsClosedEmbedding D.right :=
  D.capGluing.pushout.closed_left.comp D.firstGluing.pushout.closed_right

lemma closed_tip : IsClosedEmbedding D.tip := D.capGluing.pushout.closed_right

variable {K' W' Ξ' : Type} [TopologicalSpace K'] [TopologicalSpace W'] [TopologicalSpace Ξ']
   (E : Prism R.swap N.swap L W' K' Ξ')

abbrev rotateMaps : D.PieceMaps Ξ' :=
 ⟨⟨E.tip, E.closed_tip.continuous⟩, ⟨E.left, E.closed_left.continuous⟩,
     ⟨E.right, E.closed_right.continuous⟩,
  fun v => (E.left_eq_tip v).symm, E.left_eq_right, fun v => (E.right_eq_tip v).symm⟩

abbrev rotateBackMaps : E.PieceMaps Ξ :=
 ⟨⟨D.right, D.closed_right.continuous⟩, ⟨D.tip, D.closed_tip.continuous⟩,
     ⟨D.left, D.closed_left.continuous⟩,
 D.right_eq_tip, (fun v => (D.left_eq_tip v).symm), fun v => (D.left_eq_right v).symm⟩

def rotate : Ξ ≃ₜ Ξ' where
 toFun := D.fold (D.rotateMaps E)
 invFun := E.fold (D.rotateBackMaps E)
 continuous_toFun := (D.fold _).continuous
 continuous_invFun := (E.fold _).continuous
 left_inv x := by
   rcases D.cover x with ⟨x,rfl⟩|⟨x,rfl⟩|⟨x,rfl⟩
   · rw [D.fold_x]; exact E.fold_z _ _
   · rw [D.fold_y]; exact E.fold_x _ _
   rw [D.fold_z]; exact E.fold_y _ _
 right_inv x := by
   rcases E.cover x with ⟨x,rfl⟩|⟨x,rfl⟩|⟨x,rfl⟩
   · rw [E.fold_x]; exact D.fold_y _ _
   · rw [E.fold_y]; exact D.fold_z _ _
   rw [E.fold_z]; exact D.fold_x _ _

theorem rotate_left (x : X) : D.rotate E (D.left x) = E.tip x := D.fold_x ..

theorem rotate_right (x : Y) : D.rotate E (D.right x) = E.left x := D.fold_y ..

theorem rotate_tip (x : Z) : D.rotate E (D.tip x) = E.right x := D.fold_z ..

omit [T2Space C] in
lemma tileGerm {P : CollarGluing b.collar c.collar K} {t : CornerMap}
    (q : t = standard ∨ t = standard.flip) (z : B) (h : z ∉ range b.collar.boundary) :
    P.tile t =ᶠ[𝓝 (z, (0 : Half))] Prod.map P.i id := by
 by_cases r : z ∈ range b.collar.map
 · obtain ⟨⟨v, w⟩, rfl⟩ := r
   have h' : 0 < halfEquiv w :=
     (halfEquiv_pos_iff w).mpr (fun e => h ⟨v, (congrArg b.collar.map (Prod.ext rfl e.symm))⟩)
   change _ =ᶠ[𝓝 (cornerTube b.collar (v, w, 0))] _
   rw [← (CollarGluing.isOpenEmbedding_cornerTube (r := b.collar)).map_nhds_eq (v, w, 0)];
   change ∀ᶠ x in map (cornerTube b.collar) (𝓝 (v, w, (0 : Half))), P.tile t x = Prod.map P.i id x
   rw [eventually_map]
   have ev :
       (∀ᶠ x : J.X × Rounding.Square in 𝓝 (v, w, 0), Real.exp 1 * (halfEquiv x.2.2 : ℝ) <
           halfEquiv x.2.1) := by
      apply IsOpen.mem_nhds (isOpen_lt (by fun_prop) (by fun_prop)) ?_
      change _ * ((halfEquiv (0 : Half)) : ℝ) < halfEquiv w; simpa [halfEquiv_zero]
   filter_upwards [ev] with ⟨v, y, x⟩ hy
   have a₁ : t.map (y, x) = (Band.neg y, x) := by
     rcases q with rfl|rfl
     · exact Rounding.roundSquare_left y x hy.le
     rw [CornerMap.flip_apply]; unfold Rounding.standard; dsimp only
     rw [Prod.swap, Rounding.roundSquare_right x y hy.le]; rfl
   rw [P.tile_cornerTube t]
   change (P.tube (v, (t.map (y, x)).1), (t.map (y, x)).2) = (P.i (b.collar.map (v, y)), x)
   rw [a₁, P.tube_neg]
 exact P.germ_far t (0 : Half) r

/-- Cyclic bicollar convention. -/
abbrev tubeA : A × Gluing.Band → Ξ := L.red.collarBridge R.red (i := D.left) (j := D.right)

abbrev tubeC : C × Gluing.Band → Ξ := R.blue.collarBridge N.blue (i := D.right) (j := D.tip)

abbrev tubeB : B × Gluing.Band → Ξ := N.red.collarBridge L.blue (i := D.tip) (j := D.left)

lemma tubeA_pos (x : A) (t : Half) : D.tubeA (x, Band.pos t) = D.right (R.red.map (x, t)) :=
 bandPushout.desc_right D.left_eq_right (x, t)

lemma tubeB_pos (x : B) (t : Half) : D.tubeB (x, Band.pos t) = D.left (L.blue.map (x, t)) :=
  bandPushout.desc_right (fun s => (D.left_eq_tip s).symm) (x, t)

lemma tubeC_pos (x : C) (t : Half) : D.tubeC (x, Band.pos t) = D.tip (N.blue.map (x, t)) :=
  bandPushout.desc_right D.right_eq_tip (x, t)

lemma rotate_tubeA (x : A × Gluing.Band) : E.tubeB x = D.rotate E (D.tubeA x) := by
 rcases x with ⟨x, t⟩
 rcases Band.pos_or_neg t with ⟨t,rfl⟩|⟨t,rfl⟩
 · rw [D.tubeA_pos, E.tubeB_pos, D.rotate_right]; rfl
 unfold tubeA tubeB
 rw [show (x, Band.neg t) = intoL (x, t) from rfl]
 rw [Collar.collarBridge_neg, Collar.collarBridge_neg, D.rotate_left]

lemma rotate_tubeC (x : C × Gluing.Band) : E.tubeA x = D.rotate E (D.tubeC x) := by
 rcases x with ⟨x, t⟩
 rcases Band.pos_or_neg t with ⟨t,rfl⟩|⟨t,rfl⟩
 · rw [D.tubeC_pos, E.tubeA_pos, D.rotate_tip]; rfl
 unfold tubeA tubeC
 rw [show (x, Band.neg t) = intoL (x, t) from rfl]
 rw [Collar.collarBridge_neg, Collar.collarBridge_neg, D.rotate_right]; rfl

lemma rotate_tubeB (x : B × Gluing.Band) : E.tubeC x = D.rotate E (D.tubeB x) := by
 rcases x with ⟨x, t⟩
 rcases Band.pos_or_neg t with ⟨t,rfl⟩|⟨t,rfl⟩
 · rw [D.tubeB_pos, E.tubeC_pos, D.rotate_left]
 unfold tubeC tubeB
 rw [show (x, Band.neg t) = intoL (x, t) from rfl]
 rw [Collar.collarBridge_neg, Collar.collarBridge_neg, D.rotate_tip]; rfl

-- Detect near equivalence of arm charts.
open Band in
def absHeight (t : Gluing.Band) : Half := ⟨|t.val|,abs_nonneg _, abs_lt.mpr ⟨t.2.1,t.2.2⟩⟩

lemma continuous_absHeight : Continuous absHeight := by unfold absHeight; fun_prop

lemma absHeight_zero : absHeight 0 = 0 := Subtype.ext (abs_zero)

lemma absHeight_pos (t) : absHeight (Band.pos t) = t := Subtype.ext (abs_of_nonneg t.2.1)

lemma absHeight_neg (t) : absHeight (Band.neg t) = t :=
  Subtype.ext ((abs_neg t.val).trans (abs_of_nonneg t.2.1))

abbrev innerTubeA (u : a.inner.domain.X × Gluing.Band) := D.tubeA (a.inner.f u.1, u.2)

abbrev innerTubeB (u : b.inner.domain.X × Gluing.Band) := D.tubeB (b.inner.f u.1, u.2)

abbrev innerTubeC (u : c.inner.domain.X × Gluing.Band) := D.tubeC (c.inner.f u.1, u.2)

lemma local_innerTubeA :
    (a.inner.domain.atlas.prod bandAtlas).LocalDiffeo D.atlas D.innerTubeA := by
 rw [show D.innerTubeA = D.capGluing.i ∘ D.sewnManifold.inner.f ∘ D.firstGluing.seamPatch.f by
   funext ⟨x, t⟩
   rcases Band.pos_or_neg t with ⟨t,rfl⟩|⟨t,rfl⟩
   · change D.tubeA (a.inner.f x, Band.pos t) = D.capGluing.i (D.firstGluing.seamMap (x, Band.pos t)); rw [D.tubeA_pos, D.firstGluing.seamMap_right]
   change D.tubeA (a.inner.f x, Band.neg t) = D.capGluing.i (D.firstGluing.seamMap (x, Band.neg t)); rw [D.firstGluing.seamMap_left]; exact Collar.collarBridge_neg _ _ (a.inner.f x, t)]
 exact SmoothStructure.LocalDiffeo.comp D.firstGluing.seamAtlas.local_middle D.smooth_capGluing.red

lemma local_innerTubeB (x : b.inner.domain.X) :
    (b.inner.domain.atlas.prod bandAtlas).LocalDiffeoAt D.atlas D.innerTubeB (x, 0) := by
 refine SmoothStructure.LocalDiffeoAt.congr_of_eventuallyEq (SmoothStructure.LocalDiffeo.comp
     (SmoothStructure.LocalDiffeo.prod D.smooth_boundary.red bandAtlas.id_local)
     D.smooth_capGluing.flip.tube_local (x, 0)) ?_
 have h := tileGerm (P := D.seam) (.inl (rfl : standard = _)) (b.inner.f x) (b.inner_not_boundary x)
 let f := Prod.map b.inner.f absHeight
 have ct : ContinuousAt f (x, 0) :=
   (b.inner.open_emb.continuous.prodMap continuous_absHeight).continuousAt
 rw [show 𝓝 (b.inner.f x, (0 : Half))=𝓝
     (f (x, 0)) from by rw [show f (x, 0) = (b.inner.f x, 0) from Prod.ext rfl absHeight_zero]] at h
 filter_upwards [ct h] with w hw
 rcases w with ⟨y, t⟩
 rcases Band.pos_or_neg t with ⟨t,rfl⟩|⟨t,rfl⟩
 · change D.capGluing.swap.tube (D.firstGluing.p (b.inner.f y), Band.pos t) =
     D.tubeB (b.inner.f y, Band.pos t)
   rw [D.tubeB_pos, D.capGluing.swap.tube_pos]
   exact congrArg D.capGluing.i (D.firstGluing.collarMap_left (b.inner.f y) t)
 change D.capGluing.swap.tube (D.firstGluing.p (b.inner.f y), Band.neg t) =
   D.tubeB (b.inner.f y, Band.neg t)
 rw [D.capGluing.swap.tube_neg]
 have h : D.seam.tile standard (b.inner.f y, t) = (D.firstGluing.p (b.inner.f y), t) := by
    change D.seam.tile standard (b.inner.f y, absHeight (Band.neg t)) =
      (D.firstGluing.p (b.inner.f y), absHeight (Band.neg t)) at hw
    rwa [absHeight_neg] at hw
 refine Eq.trans ?_ ((Collar.collarBridge_neg N.red L.blue (i := D.tip) (j := D.left)
       (b.inner.f y, t)).symm)
 rw [D.cap_red, h]; rfl

lemma local_innerTubeC (x : c.inner.domain.X) :
    (c.inner.domain.atlas.prod bandAtlas).LocalDiffeoAt D.atlas D.innerTubeC (x, 0) := by
 refine SmoothStructure.LocalDiffeoAt.congr_of_eventuallyEq (SmoothStructure.LocalDiffeo.comp
     (SmoothStructure.LocalDiffeo.prod D.smooth_boundary.blue bandAtlas.id_local)
     D.smooth_capGluing.tube_local (x, 0)) ?_
 have h :=
   tileGerm (P := D.seam.swap) (b := c) (c := b) (.inr (rfl : standard.flip = _)) (c.inner.f x)
     (c.inner_not_boundary x)
 let f := Prod.map c.inner.f absHeight
 have ct : ContinuousAt f (x, 0) :=
   (c.inner.open_emb.continuous.prodMap continuous_absHeight).continuousAt
 rw [show 𝓝 (c.inner.f x, (0 : Half))=𝓝
     (f (x, 0)) from by rw [show f (x, 0) = (c.inner.f x, 0) from Prod.ext rfl absHeight_zero]] at h
 filter_upwards [ct h] with ⟨y, t⟩ hw
 rcases Band.pos_or_neg t with ⟨t,rfl⟩|⟨t,rfl⟩
 · change D.capGluing.tube (D.firstGluing.q (c.inner.f y), Band.pos t) =
     D.tubeC (c.inner.f y, Band.pos t)
   rw [D.tubeC_pos, D.capGluing.tube_pos]
   have h :
       D.seam.swap.tile standard.flip (c.inner.f y, t) = (D.firstGluing.q (c.inner.f y), t) := by
    change D.seam.swap.tile standard.flip (c.inner.f y, absHeight (Band.pos t)) =
      (D.firstGluing.q (c.inner.f y), absHeight (Band.pos t)) at hw
    rwa [absHeight_pos] at hw
   rw [D.cap_blue, h]
 change D.capGluing.tube (D.firstGluing.q (c.inner.f y), Band.neg t) =
   D.tubeC (c.inner.f y, Band.neg t)
 rw [D.capGluing.tube_neg]
 refine Eq.trans ?_ ((Collar.collarBridge_neg R.blue N.blue (i := D.right) (j := D.tip)
       (c.inner.f y, t)).symm)
 exact congrArg D.capGluing.i (D.firstGluing.collarMap_right (c.inner.f y) t)

lemma local_left : L.inner.domain.atlas.LocalDiffeo D.atlas (D.left ∘ L.inner.f) :=
 SmoothStructure.LocalDiffeo.comp D.firstGluing.seamAtlas.local_left D.smooth_capGluing.red

lemma local_right : R.inner.domain.atlas.LocalDiffeo D.atlas (D.right ∘ R.inner.f) :=
 SmoothStructure.LocalDiffeo.comp D.firstGluing.seamAtlas.local_right D.smooth_capGluing.red

lemma local_tip : N.inner.domain.atlas.LocalDiffeo D.atlas (D.tip ∘ N.inner.f) := by
 rcases D with ⟨rel, bk, δ, V, rfl, S⟩
 exact (smooth_capGluing (D := ⟨rel, bk, δ, V, rfl, S⟩)).blue

lemma rotate_local_A (x : a.inner.domain.X) :
    D.atlas.LocalDiffeoAt E.atlas (D.rotate E) (D.innerTubeA (x, 0)) := by
 apply SmoothStructure.LocalDiffeoAt.cancel_right (D.local_innerTubeA (x, 0))
 rw [show (D.rotate E : Ξ→Ξ') ∘ D.innerTubeA = E.innerTubeB from funext fun w => (D.rotate_tubeA E _).symm]; exact E.local_innerTubeB x

lemma rotate_local_B (x : b.inner.domain.X) :
    D.atlas.LocalDiffeoAt E.atlas (D.rotate E) (D.innerTubeB (x, 0)) := by
 apply SmoothStructure.LocalDiffeoAt.cancel_right (D.local_innerTubeB x)
 rw [show (D.rotate E : Ξ→Ξ') ∘ D.innerTubeB = E.innerTubeC from funext fun w => (D.rotate_tubeB E _).symm]; exact E.local_innerTubeC x

lemma rotate_local_C (x : c.inner.domain.X) :
    D.atlas.LocalDiffeoAt E.atlas (D.rotate E) (D.innerTubeC (x, 0)) := by
 apply SmoothStructure.LocalDiffeoAt.cancel_right (D.local_innerTubeC x)
 rw [show (D.rotate E : Ξ→Ξ') ∘ D.innerTubeC = E.innerTubeA from funext fun w => (D.rotate_tubeC E _).symm]; exact E.local_innerTubeA (x, 0)

def junction (u : J.X) := D.left (L.red.boundary (a.collar.boundary u))

lemma junction_left (u : J.X) : D.junction u = D.left (L.blue.boundary (b.collar.boundary u)) :=
  congrArg D.left (L.toCornerCollars.corner_eq u)

lemma junction_right_red (u : J.X) :
    D.junction u = D.right (R.red.boundary (a.collar.boundary u)) :=
  D.left_eq_right _

lemma junction_right_blue (u : J.X) :
    D.junction u = D.right (R.blue.boundary (c.collar.boundary u)) :=
 (D.junction_right_red u).trans (congrArg D.right (R.toCornerCollars.corner_eq u))

lemma junction_tip_blue (u : J.X) : D.junction u = D.tip (N.blue.boundary (c.collar.boundary u)) :=
  (D.junction_right_blue u).trans (D.right_eq_tip _)

lemma closed_junction : IsClosedEmbedding D.junction :=
  D.closed_left.comp (L.red.isClosedEmbedding_boundary.comp a.collar.isClosedEmbedding_boundary)

lemma rotate_junction (u : J.X) : D.rotate E (D.junction u) = E.junction u := by
 rw [D.junction_right_blue u, D.rotate_right]; rfl

lemma rotate_local_off_junction (q : Ξ) (h : q ∉ range D.junction) :
    D.atlas.LocalDiffeoAt E.atlas (D.rotate E) q := by
 have Ka (u : A) (v : D.left (L.red.boundary u) = q) :
     D.atlas.LocalDiffeoAt E.atlas (D.rotate E) q := by
   subst q
   obtain ⟨x, rfl⟩ := (a.mem_inner_iff u).2 (show u ∉ range a.collar.boundary from by rintro ⟨r, rfl⟩; exact h ⟨r, rfl⟩)
   refine (show D.innerTubeA (x, 0) = D.left (L.red.boundary (a.inner.f x)) from ?_) ▸
     (D.rotate_local_A E x)
   exact Eq.trans (congrArg (D.tubeA) (show (a.inner.f x, (0 : Gluing.Band)) =
         intoL (a.inner.f x, (0 : Half)) from Prod.ext rfl Band.neg_zero.symm))
     (Collar.collarBridge_neg ..)
 have Kb (u : B) (v : D.left (L.blue.boundary u) = q) :
     D.atlas.LocalDiffeoAt E.atlas (D.rotate E) q := by
   subst q
   obtain ⟨x, rfl⟩ := (b.mem_inner_iff u).2 (show u ∉ range b.collar.boundary from by rintro ⟨r, rfl⟩; exact h ⟨r, D.junction_left r⟩)
   exact (D.tubeB_pos (b.inner.f x) 0) ▸ (D.rotate_local_B E x)
 have Kc (u : C) (v : D.tip (N.blue.boundary u) = q) :
     D.atlas.LocalDiffeoAt E.atlas (D.rotate E) q := by
   subst q
   obtain ⟨x, rfl⟩ := (c.mem_inner_iff u).2 (show u ∉ range c.collar.boundary from by rintro ⟨r, rfl⟩; exact h ⟨r, D.junction_tip_blue r⟩)
   exact (D.tubeC_pos (c.inner.f x) 0) ▸ (D.rotate_local_C E x)
 rcases D.cover q with ⟨x,rfl⟩|⟨x,rfl⟩|⟨x,rfl⟩
 · by_cases k : x ∈ L.toCornerCollars.faces
   · rcases k with ⟨r,rfl⟩|⟨r,rfl⟩
     · exact Ka r rfl
     exact Kb r rfl
   obtain ⟨x, rfl⟩ := (L.range_iff x).2 k
   apply SmoothStructure.LocalDiffeoAt.cancel_right (D.local_left x)
   rw [show (D.rotate E) ∘ (D.left ∘ L.inner.f) = E.tip ∘ L.inner.f from funext fun _ => D.rotate_left E _]; exact E.local_tip x
 · by_cases k : x ∈ R.toCornerCollars.faces
   · rcases k with ⟨r,rfl⟩|⟨r,rfl⟩
     · exact Ka r (D.left_eq_right _)
     exact Kc r (D.right_eq_tip _).symm
   obtain ⟨x, rfl⟩ := (R.range_iff x).2 k
   apply SmoothStructure.LocalDiffeoAt.cancel_right (D.local_right x)
   rw [show (D.rotate E) ∘ (D.right ∘ R.inner.f) = E.left ∘ R.inner.f from funext fun _ => D.rotate_right E _]; exact E.local_left x
 by_cases k : x ∈ N.toCornerCollars.faces
 · rcases k with ⟨r,rfl⟩|⟨r,rfl⟩
   · exact Kb r (D.left_eq_tip _)
   exact Kc _ rfl
 obtain ⟨x, rfl⟩ := (N.range_iff x).2 k
 apply SmoothStructure.LocalDiffeoAt.cancel_right (D.local_tip x)
 rw [show (D.rotate E) ∘ (D.tip ∘ N.inner.f) = E.right ∘ N.inner.f from funext fun _ => D.rotate_tip E _]; exact E.local_right x

end Prism

end

end OAI.Geometry.Manifold.Gluing.TripleGluing
