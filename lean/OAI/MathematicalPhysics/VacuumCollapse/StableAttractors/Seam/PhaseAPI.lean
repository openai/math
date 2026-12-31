module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Seam.Phase
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Seam.Flow
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDot -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Seam.Foot -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Change -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.GeoTensorSymBounds

-- internal

/-!
# Short mixed phase: validity and estimates

Works uniformly for arbitrary propagation times within the interval and
points spatially interior to the slab (see `Short`). No openness needed.
Internals largely in `Foot`, using low and high ray estimates of `Flow`.
Two scales:

* Auxiliary R controls slab shortness and low geometry. On output we
  have R-uniform control on short rays, e.g., spatial foot Jacobian
  near I (`jac_low`), regardless of frequency normalization.
* Main K ≥ R. On K-unit momenta we get through-C¹ and Lipschitz estimates.
  With high input bounds (`Rich`), through-all-fixed-orders symbolic bounds.

Notation: `s` seam time throughout. `z` a seam ray datum (position near
the spatial center, any nonzero momentum); `t` other time. Alternatively
`(x, p)` mixed endpoint data: `x` an event (again spatially interior), `p` a
seam momentum. As functions (for given metric and seam) the phase and mass
do not depend on a choice of slab or of frequency cutoffs.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Seam

set_option autoImplicit false

open scoped Accelerate
set_option synthInstance.maxSize 512

open scoped Dominance EvRW

variable {R K : Scale} {σ : ℝ} {b : ℋ Slab}
variable {s t : ℋ ℝ} {z : ℋ (Ray.Phase 3)}
variable {x : ℋ (X 4)} {y p : ℋ (X 3)}

namespace Short
variable (h : Short R b) (hs : Ev (s ∈ b.I))
include h hs

/-! ## Mixed endpoint chart identities -/

section End
variable (hx : Core b x) (hp : Ev (p ≠ 0))
include hx hp

public theorem foot_near : Near b (foot b.g s (x, p)) := /-impl-/
  (h.recover hs hx hp).2.2

public theorem foot_low :
    R.g.Dom (foot b.g s (x, p) - X.tail x) (x 0 - s) := /-impl-/
  (h.recover hs hx hp).2.1

public theorem jac_low :
    R.g.Dom (J b.g s p x - Mat.one 3) (x 0 - s) := /-impl-/ by
  have hn := h.foot_near hs hx hp
  refine Gauge.Dom.pi fun i => Gauge.Dom.pi fun j => ?_
  -- D := Dy has a lower bound, D(J-I) = I-D.
  let e := axis (X 3) j
  let D : ℋ (X 3 →L[ℝ] X 3) := Dy b.g s (x, p) (foot b.g s (x, p))
  let A : ℋ (Mat 3) := J b.g s p x - Mat.one 3
  have id : Ev (D (A.mv e) = e - D e) := by
    evt [h.root hs hx hp] with hr
    unfold D A
    rw [Mat.sub_mv, Mat.one_mv, map_sub, hr.dy_J]
  have col : R.g.Dom (A.mv e) (x 0 - s) := by
    have hd := h.dy_lower hs hx hp hn (A.mv e)
    evrw [id] at hd
    exact (hd.trans (h.dy_err hs hx hp hn e).norm).trans (by dominance only)
  exact (col.clm (Axes.coord i)).congr (Ev.all (Mat.mv_axis_apply A j i))

-- begin internal

lemma det_cv : Cv (J b.g s p x).det 1 := by
  simpa only [Mat.det_one] using
    (h.dur_cv hs hx.1 (h.jac_low hs hx hp)).post Mat.continuous_det.continuousAt

-- end internal

/-- Validity throughout the spatial interior at every nonzero frequency:
smoothness, contacts, nullness, positive foot Jacobian and mass transport. -/
public theorem valid : Ev (Valid b.g s p x) := /-impl-/ by
  have hj := (h.det_cv hs hx hp).ev (lt_mem_nhds zero_lt_one)
  evt [h.root hs hx hp, h.temporal_zone (h.zone hx), hj] with hr ht hj
  exact hr.valid ht.smooth hj

public theorem cov_move :
    R.g.Dom (X.tail (cov b.g s p x) - p) ((x 0 - s) * ‖p‖) := /-impl-/ by
  have e : Ev (X.tail (cov b.g s p x) = tip b.g s (x, p)) := by
    evt [h.root hs hx hp] with hr
    rw [hr.cov_eq, Ray.cov, X.tail_cons]
  evrw [e]
  exact (h.flow_move hs hx.1 (z := (foot b.g s (x, p), p)) (h.foot_near hs hx hp) hp).2

public theorem smul {a : ℋ ℝ} (ha : Ev (0 < a)) :
    Ev (foot b.g s (x, a • p) = foot b.g s (x, p) ∧
      plane b.g s (a • p) x = a * plane b.g s p x ∧
      cov b.g s (a • p) x = a • cov b.g s p x ∧
      mass b.g s (a • p) x = a * mass b.g s p x) := /-impl-/ by
  evt [h.valid hs hx hp, ha] with hv ha
  have e : cov b.g s (a • p) x = a • cov b.g s p x := by
    funext i
    simp only [cov, pd, Pi.smul_apply, show plane b.g s (a • p) = _ from
      funext fun _ => plane_smul ha, fderiv_const_mul (hv.smooth.diff le_top)]
    rfl
  refine ⟨foot_smul ha, plane_smul ha, e, ?_⟩
  simp only [mass, vel, J, e, foot_smul ha, Mat.mv_smul, Pi.smul_apply, smul_eq_mul]
  ring

end End

/-! ## Starting with arbitrary seam datum

This in particular gives uniqueness of the foot among `Near` positions. -/

section Start
variable (ht : Ev (t ∈ b.I)) (hz : Near b z.1) (hp : Ev (z.2 ≠ 0))
include ht hz hp

public theorem endpt_core : Core b (endpt b.g s z t) := /-impl-/
  ⟨ht, h.near_of_dur hs ht hz (h.flow_move hs ht hz hp).1⟩

public theorem foot_endpt :
    Ev (foot b.g s (endpt b.g s z t, z.2) = z.1) := /-impl-/
  h.recover_unique hs (h.endpt_core hs ht hz hp) hp hz (Ev.all (step_zero_iff.mpr rfl))

public theorem cov_endpt :
    Ev (cov b.g s z.2 (endpt b.g s z t) =
      Ray.cov (b.g (endpt b.g s z t)) 0 (Ray.flow b.g 0 s t z).2) := /-impl-/ by
  evt [h.valid hs (h.endpt_core hs ht hz hp) hp, h.foot_endpt hs ht hz hp] with hv hf
  rw [hv.cov_eq, hf]
  rfl

public theorem deriv_endpt :
    Ev (let l := vel b.g s z.2 (endpt b.g s z t)
        HasDerivAt (endpt b.g s z) ((l 0)⁻¹ • l) t) := /-impl-/ by
  evt [h.root hs (h.endpt_core hs ht hz hp) hp, h.foot_endpt hs ht hz hp] with hv hf
  have d := hv.deriv_endpt
  rw [hf] at d
  exact d

public theorem flow_ne :
    Ev ((Ray.flow b.g 0 s t z).2 ≠ 0) := /-impl-/
  (h.flows hs ht hz hp).mono fun h => h.good.snd_ne

end Start

/-! ## Seam values -/

section Initial
variable (hy : Near b y) (hp : Ev (p ≠ 0))
include hy hp

public theorem foot_self : Ev (foot b.g s (X.cons s y, p) = y) := /-impl-/ by
  simpa [endpt, Ray.event, Ray.flow_self] using h.foot_endpt hs hs (z := (y, p)) hy hp

public theorem plane_self : Ev (plane b.g s p (X.cons s y) = y ⬝ᵥ p) := /-impl-/ by
  evt [h.foot_self hs hy hp] with e
  rw [plane, φ, e]

public theorem cov_self :
    Ev (cov b.g s p (X.cons s y) = Ray.cov (b.g (X.cons s y)) 0 p) := /-impl-/ by
  simpa [endpt, Ray.event, Ray.flow_self] using h.cov_endpt hs hs (z := (y, p)) hy hp

public theorem mass_self :
    Ev (mass b.g s p (X.cons s y) = flux (b.g (X.cons s y)) p) := /-impl-/ by
  have hx : Core b (X.cons s y) := ⟨hs, hy⟩
  have e : Ev (J b.g s p (X.cons s y) - Mat.one 3 = 0) := by
    have hd := h.jac_low hs hx hp
    simp only [X.cons_zero, sub_self] at hd
    dominance only [hd]
  evt [e, h.cov_self hs hy hp] with e he
  rw [mass, sub_eq_zero.mp e, Mat.det_one, div_one, vel, he]
  rfl

end Initial

end Short

open Filter Topology in
/-- Insensitive to the metric outside the slab (provided equality at the
slab holds in germs). In particular, no sensitivity through any totalized
inverse choices: a closer position for the new metric would still be near. -/
public theorem Short.phase_congr (h : Short R b) (G' : ℋ (X 4 → Mat 4))
    (he : Ev (∀ x ∈ b.zone, G' =ᶠ[𝓝 x] b.g))
    (hs : Ev (s ∈ b.I)) (hx : Core b x) (hp : Ev (p ≠ 0)) :
    Ev (φ G' s (x, p) = φ b.g s (x, p)) := /-impl-/ by
  let z : ℋ (X 3) := foot b.g s (x, p)
  have iff (y : ℋ (X 3)) (hy : Near b y) :
      Ev (reaches G' s (x, p) y ↔ step b.g s ((x, p), y) = 0) := by
    evt [h.segment hs hx.1 (z := (y, p)) hy hp, he] with hf he
    obtain ⟨hf, hd, _⟩ := (hf.flows.eventually_congr (G' := G') (μ' := 0) fun u hu =>
      ⟨(he _ ((hf.mono hu).mem)).symm, EventuallyEq.rfl⟩).self_of_nhds
    rw [step_zero_iff, reaches, endpt, endpt, hd, and_iff_right hf]
  have hu : Ev (∀ y, dist y (X.tail x) ≤ dist z (X.tail x) → reaches G' s (x, p) y → y = z) := by
    refine Ev.forall_iff.mpr fun y => Ev.imp_iff.mpr fun hd => Ev.imp_iff.mpr fun hr => ?_
    have hy : Near b y := h.near_of_dur hs hx.1 hx.2 ((h.foot_low hs hx hp).mono_left
      (by simpa [dist_eq_norm, z] using hd))
    exact (h.recover_unique hs hx hp hy ((Ev.iff_iff.mp (iff y hy)).mp hr)).mono fun e => e.symm
  evt [hu, iff z (h.foot_near hs hx hp), h.root hs hx hp] with hu hz hr
  have ey := foot_eq (hz.mpr (step_zero_iff.mpr hr.event)) hu
  rw [φ, ey]; rfl

/-! ## Low estimates at any K ≥ R (including R) -/

namespace Short
variable (h : Short R b) (hs : Ev (s ∈ b.I)) (hk : Ev (R.val ≤ K.val))
include h hs hk

-- begin internal

omit hs in
lemma det_mag (hx : Core b x) : K.Mag 0 (b.g x).det :=
  ⟨(Scale.Bd.zero_iff.mpr (h.adm (.of_le hk) hx).bd).det₀,
   (Scale.Bd.zero_iff.mpr (h.adm (.of_le hk) hx).inv).det_lo
     ((h.temporal_zone (h.zone hx)).mono fun hg => hg.metricAt.det)⟩

omit hk in
lemma jac_mag (hx : Core b x) (hp : K.Mag 0 p) :
    K.Mag 0 (J b.g s p x).det :=
  .of_tendsto (h.det_cv hs hx hp.lo.ne_zero) one_ne_zero

-- end internal

public theorem flow_mag (ht : Ev (t ∈ b.I)) (hz : Near b z.1) (hp : K.Mag 0 z.2) :
    K.Mag 0 (Ray.flow b.g 0 s t z).2 := /-impl-/
  h.flow_mag_lift (.of_le hk) hs ht hz hp

public theorem cov_low (hp : K.Mag 0 p) :
    (region K b).Low 1 0 (cov b.g s p) := /-impl-/
  soft_low (region K b) fun _ hx => ((h.lo_reg hk).fixed hs hp hx).2.1

public theorem vel_low (hp : K.Mag 0 p) :
    (region K b).Low 1 0 (vel b.g s p) := /-impl-/
  soft_low (region K b) fun _ hx => ((h.lo_reg hk).fixed hs hp hx).2.2

public theorem vel_mag (hx : Core b x) (hp : K.Mag 0 p) :
    K.Mag 0 (vel b.g s p x 0) := /-impl-/ by
  have hq : (mixed K b).has (x, p) := ⟨hx, hp⟩
  have hb := ((h.lo_reg hk).pair_soft hs hq).2.val
  refine ⟨Scale.Bd.zero_iff.mpr (hb.clm (Axes.coord (0 : Fin 4))), ?_⟩
  have he : Ev (vel b.g s p x = Ray.vel (b.g x) 0 (tip b.g s (x, p))) :=
    (h.root_pair hs hq).mono fun hr => hr.vel_eq
  evrw [he]
  dominance! only [(h.adm (.of_le hk) hx).lo_vel (tip b.g s (x, p)), (h.lo_reg hk).tip_mag hs hq]

public theorem mass_mag (hx : Core b x) (hp : K.Mag 0 p) :
    K.Mag 0 (mass b.g s p x) := /-impl-/ by
  unfold mass
  dominance! only [h.det_mag hk hx, h.vel_mag hs hk hx hp, h.jac_mag hs hx hp]

end Short

/-! ## Low Lipschitz estimates

Work directly with K. Use diameter bounds when inputs are well-separated;
for close inputs, the segment stays admissible.
-/

-- begin internal

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {u u' w : ℋ E}

/-- On a power-short segment. -/
structure Cut (K : Scale) (u u' w : ℋ E) : Prop where
  small : ¬ K.Lo 0 (u - u')
  seg : Ev (w ∈ segment ℝ u u')

@[elab_without_expected_type]
lemma Cut.map (h : Cut K u u' w) (L : E →L[ℝ] F) :
    Cut K (L u) (L u') (L w) := by
  constructor
  · simp only [← map_sub]
    have d : K.g.Dom (L (u - u')) ‖u - u'‖ := Gauge.Dom.self_norm.clm L
    dominance only [h.small, d]
  · evt [h.seg] with hw
    exact (image_segment ℝ L.toLinearMap.toAffineMap u u').subset ⟨w, hw, rfl⟩

lemma Cut.mag (h : Cut K u u' w) (hu : K.Mag 0 u) : K.Mag 0 w := by
  have d : K.g.Dom (w - u) ‖u - u'‖ := by
    apply Gauge.Dom.of_le
    evt [h.seg] with hw
    simpa [norm_sub_rev u u'] using norm_sub_le_of_mem_segment hw
  dominance only [d, hu, h.small]

lemma lip_diam {ι : Type} [Axes E ι] [Fintype ι] (d : View K E) (f : ℋ (E → F))
    (hu : d.has u) (hu' : d.has u')
    (seg : ∀ w : ℋ E, Cut K u u' w → d.has w)
    (C : ℋ F) (hf : ∀ u : ℋ E, d.has u → Slides K 1 0 f u ∧ K.g.Dom (f u - C) 1) :
    K.g.Dom (f u - f u') ‖u - u'‖ := by
  by_cases hd : K.Lo 0 (u - u')
  · have he : Ev (f u - f u' = (f u - C) - (f u' - C)) := by evt []; rw [sub_sub_sub_cancel_right]
    dominance only [hd, (hf u hu).2, (hf u' hu').2, he]
  exact lip_one fun w hw => (hf w (seg w ⟨hd, hw⟩)).1

end

-- end internal

namespace Short
variable (h : Short R b) (hs : Ev (s ∈ b.I)) (hk : Ev (R.val ≤ K.val))
include h

-- begin internal

lemma bounded (K : Scale) (hy : Near b y) :
    K.g.Dom (y - b.x) 1 := by
  apply Gauge.Dom.of_le
  evt [h.space hy, h.radius] with hy hr
  simpa [dist_eq_norm] using hy.trans hr.2

lemma time_segment {s s' t : ℋ ℝ} (hs : Ev (s ∈ b.I)) (hs' : Ev (s' ∈ b.I))
    (ht : Ev (t ∈ _root_.segment ℝ s s')) : Ev (t ∈ b.I) := by
  evt [hs, hs', ht, h.interval] with hs hs' ht hi
  exact hi.convex.segment_subset hs hs' ht

lemma core_segment {x x' w : ℋ (X 4)} (hx : Core b x) (hx' : Core b x')
    (c : Cut K x x' w) : Core b w :=
  ⟨h.time_segment hx.1 hx'.1 (c.map (Axes.coord (0 : Fin 4))).seg,
    h.near_segment hx.2 hx'.2 (c.map (X.tailL 3)).seg⟩

lemma mixed_seg {q q' : ℋ Pair}
    (hq : (mixed K b).has q) (hq' : (mixed K b).has q')
    (v : ℋ Pair) (c : Cut K q q' v) :
    (mixed K b).has v :=
  ⟨h.core_segment hq.1 hq'.1 (c.map (.fst ..)),
    (c.map (.snd ..)).mag hq.2⟩

-- end internal

include hs hk

public theorem foot_lip {q q' : ℋ (X 4 × X 3)}
    (hq : (mixed K b).has q) (hq' : (mixed K b).has q') :
    K.g.Dom (foot b.g s q - foot b.g s q') ‖q - q'‖ := /-impl-/
  lip_diam (mixed K b) _ hq hq' (h.mixed_seg hq hq') b.x fun _ hv =>
    ⟨(h.lo_reg hk).foot_slides hs hv, h.bounded K (h.near_pair hs hv)⟩

public theorem cov_lip {q q' : ℋ (X 4 × X 3)}
    (hq : (mixed K b).has q) (hq' : (mixed K b).has q') :
    K.g.Dom (cov b.g s q.2 q.1 - cov b.g s q'.2 q'.1) ‖q - q'‖ := /-impl-/ by
  refine lip_diam (mixed K b) (fun u => cov b.g s u.2 u.1) hq hq' (h.mixed_seg hq hq') 0 ?_
  intro u hu
  have a := ((h.lo_reg hk).pair_soft hs hu).1
  exact ⟨a.slides, by simpa only [sub_zero] using a.val⟩

omit hs in
public theorem flow_lip {q q' : ℋ (ℝ × ℝ × Ray.Phase 3)}
    (hq : (starts K b).has q) (hq' : (starts K b).has q') :
    K.g.Dom (b.flow q - b.flow q') ‖q - q'‖ := /-impl-/ by
  refine lip_diam (starts K b) b.flow hq hq' ?_ (b.x, 0) ?_
  · intro v c
    have d := c.map (.snd ..)
    have e := d.map (.snd ..)
    exact ⟨h.time_segment hq.1 hq'.1 (c.map (.fst ..)).seg,
      h.time_segment hq.2.1 hq'.2.1 (d.map (.fst ..)).seg,
      h.near_segment hq.2.2.1 hq'.2.2.1 (e.map (.fst ..)).seg,
      (e.map (.snd ..)).mag hq.2.2.2⟩
  · intro v hv
    refine ⟨(h.lo_reg hk).flow hv, ?_⟩
    obtain ⟨hs, ht, hy, hp⟩ := hv
    have hc := (h.endpt_core hs ht (z := v.2.2) hy hp.lo.ne_zero).2
    have hf := h.flow_mag hs hk ht (z := v.2.2) hy hp
    change K.g.Dom ((b.flow v).1 - b.x, (b.flow v).2 - 0) 1
    simp only [sub_zero]
    exact (h.bounded K hc).prodMk (Scale.Bd.zero_iff.mp hf.bd)

end Short

/-! ## High bands

From high metric bounds with two free derivatives we recover the same for
the phase, and with one free derivative for foot, covector and velocity.
Mass then satisfies a band bound (no free derivative). -/

namespace Rich
variable (h : Rich R K σ b) (hs : Ev (s ∈ b.I))
include h hs

-- begin internal

variable {q : ℋ Pair}

lemma foot_soft (hq : (mixed K b).has q) :
    Soft K ⊤ σ (foot b.g s) q := by
  refine ⟨?_, h.hi_reg.foot_slides hs hq⟩
  have hd := h.bounded K (h.near_pair hs hq)
  dominance only [hd, h.center]

lemma φ_val (hq : (mixed K b).has q) :
    K.g.Dom (φ b.g s q) 1 := by
  have hp := Scale.Bd.zero_iff.mp hq.2.bd
  exact ((h.foot_soft hs hq).val.bilinear hp (dotCLM (Fin 3))).trans (by dominance only)

section
variable (hp : K.Mag 0 p) (hx : Core b x)
include hp hx

lemma jac_sym : K.g.Sym ⊤ (J b.g s p) x (fun _ => pitch K σ) 1 := by
  have hf := (h.hi_reg.fixed hs hp hx).1
  refine Gauge.Sym.pi fun i => Gauge.Sym.pi fun j => ?_
  have hd := ((hf.pd j.succ (le_top (a := ⊤+1))).apply i).mono (t := 1) (by dominance only)
  apply hd.congr
  evt [h.root_pair hs (q := (x, p)) ⟨hx, hp⟩] with hr
  filter_upwards [hr.germ'] with y hy
  exact hy.J_apply i j

omit hs hp in
lemma dens_sym :
    K.g.Sym ⊤ (fun x => √|(b.g x).det|) x (fun _ => pitch K σ) 1 := by
  have hm := h.det_mag h.r_le_k hx
  -- Write the density using two square roots to avoid a sign argument.
  have h2 : K.Mag 0 ((b.g x).det ^ 2) := by dominance only [hm]
  have ha := ((h.hi_reg.metric hx).sym.det.pow 2).drift.sqrt
    (by dominance! only [h2]) (h2.lo.ne_zero.mono fun h => lt_of_le_of_ne' (sq_nonneg _) h)
  simp only [Real.sqrt_sq_eq_abs] at ha
  exact (ha.drift.sqrt (.refl) (hm.lo.ne_zero.mono fun h => abs_pos.mpr h)).mono
    (by dominance! only [hm])

end

-- end internal

public theorem foot_band : (mixed K b).Band 1 σ 0 (foot b.g s) := /-impl-/
  (soft_band (mixed K b)).mpr fun _ hq => h.foot_soft hs hq

/-- Gain a second free derivative (versus foot), thanks to the first
derivative identities in a germ. -/
public theorem φ_band : (mixed K b).Band 2 σ 0 (φ b.g s) := /-impl-/ by
  apply band_two (mixed K b)
  intro q hq
  have hr := h.root_pair hs hq
  refine ⟨hr.mono (fun h => h.smooth_φ), h.φ_val hs hq, ?_⟩
  rintro (i | i)
  · apply ((h.hi_reg.pair_soft hs hq).1.clm (Axes.coord i)).congr
    evt [hr]
    filter_upwards [hr.germ] with v hv
    rw [hv.d₁, hv.cov_eq]; rfl
  · apply ((h.foot_soft hs hq).clm (Axes.coord i)).congr
    exact hr.mono fun hr => hr.germ.mono fun _ hv => hv.dp i

variable (hp : K.Mag 0 p)
include hp

public theorem plane_band : (region K b).Band 2 σ 0 (plane b.g s p) := /-impl-/ by
  apply band_two (region K b)
  intro x hx
  have hq : (mixed K b).has (x, p) := ⟨hx, hp⟩
  exact ⟨(h.root_pair hs hq).mono (fun h => h.plane_smooth), h.φ_val hs hq,
    fun i => (h.hi_reg.fixed hs hp hx).2.1.clm (Axes.coord i)⟩

public theorem cov_band : (region K b).Band 1 σ 0 (cov b.g s p) := /-impl-/
  (soft_band (region K b)).mpr fun _ hx => (h.hi_reg.fixed hs hp hx).2.1

public theorem vel_band : (region K b).Band 1 σ 0 (vel b.g s p) := /-impl-/
  (soft_band (region K b)).mpr fun _ hx => (h.hi_reg.fixed hs hp hx).2.2

public theorem mass_band : (region K b).Band 0 σ 0 (mass b.g s p) := /-impl-/ by
  rw [band_posPart]
  apply View.Band.of_sym
  intro x hx
  have hj := h.jac_mag hs hx hp
  have hv := (h.hi_reg.fixed hs hp hx).2.2.sym.apply 0
  simpa [region] using! ((h.dens_sym hx).mul hv).div (h.jac_sym hs hp hx).det
    (by simpa only [one_pow, Real.rpow_zero] using hj.lo.dom) hj.lo.ne_zero

end Rich

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Seam
