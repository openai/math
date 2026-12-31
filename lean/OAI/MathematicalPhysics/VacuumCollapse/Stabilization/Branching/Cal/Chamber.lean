module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Beams
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GeometrySectorAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Lens
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal

/-!
# Chamber-stage comparison for port rays

In the overlap, through-incidence from an inner vertex agrees in physical
and chamber coordinates. In particular, a physical ray poised to touch dirt
would still be in the chamber shorthand. We use strictly outgoing levels:
a ray ending inside (in the future direction) could not have been outside.
-/

set_option autoImplicit false

public section
noncomputable section

open SmoothBranching

open Filter Set SmoothBranching.Bichar SmoothBranching.Geometry SmoothBranching.Cyl
open scoped Topology

namespace RayOn

variable {g : Met} {U U' : Set (V 4)} {z y y' : V 4} {p : V 3}

lemma mono (h : RayOn g U z p y) (hu : U ⊆ U') : RayOn g U' z p y :=
  ⟨h.through.mono hu, h.pos⟩

lemma start (h : RayOn g U z p y) : RayOn g U z p z :=
  ⟨h.through.sub left_mem_uIcc, by rw [ray_self]⟩

lemma smul_iff {r : ℝ} (hr : 0 < r) :
    RayOn g U z (r • p) y ↔ RayOn g U z p y := by
  have e : (sp z, r • p) = rescale r (sp z, p) := rfl
  constructor
  · rintro ⟨ht, hy⟩
    rw [e, through_rescale hr] at ht
    rw [e, ray_rescale hr] at hy
    exact ⟨ht, hy⟩
  · rintro ⟨ht, hy⟩
    constructor
    · rwa [e, through_rescale hr]
    · rwa [e, ray_rescale hr]

lemma dir_iff : RayOn g U z (dir p) y ↔ RayOn g U z p y := by
  by_cases hp : p = 0
  · simp [hp]
  exact smul_iff (inv_pos.mpr (rad_pos_iff.mpr hp))

lemma map [ChangeAPI] (h : RayOn g U z p y)
    {C : Change} {m : Met} (ha : ∀ z ∈ U, C.At g m z) :
    RayOn m (C.f '' U) (C.f z) (C.push g z p) (C.f y) := by
  constructor
  · simpa [Change.time, Change.phase, h.pos] using h.through.map ha
  · simpa [Change.time, Change.phase, h.pos] using congrArg Prod.fst (h.through.ray_map ha)

lemma time [ChangeAPI] (h : RayOn g U z p y) (h' : RayOn g U z p y')
    {C : Change} {m : Met} (ha : ∀ z ∈ U, C.At g m z) :
    (C.σ * C.time y ≤ C.σ * C.time y' ↔ y 0 ≤ y' 0) := by
  have ht := h.through.changeStart h'.through
  simpa [h.through.lives.comp h'.through.lives, h.pos, h'.pos] using
    (ht.strictMono_time ha).le_iff_le left_mem_uIcc right_mem_uIcc

lemma barrier (f : V 4 → ℝ) (hf : ∀ x ∈ U, ContinuousAt f x) (a : ℝ)
    (hd : ∀ x ∈ U, f x = a → DifferentiableAt ℝ f x ∧
      Rising (SmoothBranching.Cone.ofSlice (g x)) x f)
    (h : RayOn g U z p y) (h' : RayOn g U z p y') (ht : y 0 ≤ y' 0) (hy : f y' ≤ a) :
    f y ≤ a := by
  rcases ht.eq_or_lt with he|hlt
  · rwa [h.unique h' he]
  apply le_of_not_ge
  intro hx
  let e := ray g (z 0) (sp z, p) (y 0)
  let path := fun t => tx t (ray g (y 0) e t).1
  have ht : Through g U (y 0) e (y' 0) := h.through.changeStart h'.through
  apply hy.not_gt
  have he : y' = path (y' 0) := by
    simp [path, e, h.through.lives.comp h'.through.lives, h'.pos]
  rw [he]
  refine Sector.after_crossing (f := f ∘ path) hlt ?_ ?_ ?_
  · intro t htt
    have ht := ht.sub (Icc_subset_uIcc htt)
    exact (hf _ ht.finish).comp (f := path) ht.lives.base_deriv.continuousAt
  · intro t htt he
    have ht := ht.sub (Icc_subset_uIcc htt)
    obtain ⟨hf, hr⟩ := hd _ ht.finish he
    rw [(hf.hasFDerivAt.comp_hasDerivAt _ ht.lives.base_deriv).deriv]
    refine hr _ (tang_causal ht.lives.finish.1.sliced ht.lives.finish.2) fun h => ?_
    simpa [tang] using congrFun h 0
  · simpa [path, e, h.pos]

lemma restrict (h : RayOn g U z p y) (hz : z ∈ U') (hy : y ∈ U')
    (hb : ∀ ⦃x x'⦄, RayOn g U z p x → RayOn g U z p x' → x 0 ≤ x' 0 →
      x' ∈ U' → x ∈ U') :
    RayOn g U' z p y := by
  refine ⟨⟨h.through.lives, fun t ht => ?_⟩, h.pos⟩
  have hit := of_through (h.through.sub ht)
  rcases le_max_iff.mp ht.2 with htz|hty
  · exact hb hit h.start (by rwa [tx_zero]) hz
  · exact hb hit h (by rwa [tx_zero]) hy

end RayOn

structure Chamber (g : Fabric) (r : ℝ) (z : V 4) : Prop where
  base : Cyl.Base g
  live : Live g
  large : 0.14 ≤ r
  z_small : rad (sp z) ≤ 0.112

namespace Chamber

variable {g : Fabric} {r : ℝ} {z y y' x x' : V 4} {p : V 3} (h : Chamber g r z)

private theorem band : Sector.R ∈ Icc 0.112 0.14 := by norm_num [Sector.R]

include h

lemma z_inside : z ∈ inside :=
  inside_117 (h.z_small.trans (by norm_num))

lemma z_shell : z ∈ shell 0 Sector.R :=
  ⟨rad_nonneg _, h.z_small.trans band.1⟩

lemma dom : Sector.stage r ⊆ domI :=
  Sector.stage_domI ((by norm_num : (0:ℝ) < 0.14).trans_le h.large)

private lemma subset : ofI '' shell 0 Sector.R ⊆ Sector.stage r := by
  rintro _ ⟨y, hy, rfl⟩
  have ht : ofI y ∈ Sector.tube Sector.R :=
    ⟨ofI_mem _, show rad (sp (toI (ofI y))) ≤ Sector.R by rw [toI_ofI]; exact hy.2⟩
  have hlt : Sector.R < 0.14 := by norm_num [Sector.R]
  exact Sector.before_subset (Sector.tube_before h.large (hlt.trans_le h.large) ht)

lemma barrier {a : ℝ} (ha : a ∈ Icc 0.112 0.14)
    (hx : RayOn (met g) (Sector.stage r) (ofI z) p x)
    (hx' : RayOn (met g) (Sector.stage r) (ofI z) p x')
    (ht : x 0 ≤ x' 0) (hr : rad (sp (toI x')) ≤ a) :
    rad (sp (toI x)) ≤ a := by
  let f := fun y : V 4 => rad (sp y)
  have hf : Continuous f := continuous_rad.comp (spCLM 3).continuous
  refine RayOn.barrier (f ∘ coords .i) ?_ a ?_ hx hx' ht hr
  · exact fun y hy => hf.continuousAt.comp
      (contDiffAt_coords (c := .i) (h.dom hy)).continuousAt
  · intro y hy he
    have hrad : rad (sp (coords .i y)) ∈ Icc 0.112 0.14 := by rwa [← he] at ha
    have hd : DifferentiableAt ℝ f (coords .i y) :=
      (differentiableAt_rad (rad_pos_iff.mp (lt_of_lt_of_le (by norm_num) hrad.1))).comp _
        (spCLM 3).differentiableAt
    refine ⟨hd.comp y ((contDiffAt_coords (h.dom hy)).differentiableAt (by simp)), ?_⟩
    rw [rising_coords (h.dom hy) hd, h.base.ori_i hrad.2]
    exact h.base.rad_i hrad

lemma past_small
    (hx : RayOn (met g) (Sector.stage r) (ofI z) p x)
    (ht : x 0 ≤ ofI z 0) : rad (sp (toI x)) ≤ 0.112 :=
  h.barrier (by norm_num) hx hx.start ht (by rw [toI_ofI]; exact h.z_small)

variable [ChangeAPI]

private lemma atlasAt (y : V 4) (hy : y ∈ shell 0 Sector.R) :
    (atlas .i).At (gi g) (met g) y :=
  h.live.atlas_at _ (h.base.tau _ (hy.2.trans band.2))

lemma time
    (hy : RayOn (gi g) (shell 0 Sector.R) z p y)
    (hy' : RayOn (gi g) (shell 0 Sector.R) z p y') :
    (ofI y 0 ≤ ofI y' 0 ↔ y 0 ≤ y' 0) := by
  have hm : 1 * ofI y 0 ≤ 1 * ofI y' 0 ↔ _ := hy.time hy' h.atlasAt
  simpa using hm

lemma physical (hy : RayOn (gi g) (shell 0 Sector.R) z p y) :
    RayOn (met g) (Sector.stage r) (ofI z) p (ofI y) := by
  have hp := hy.map h.atlasAt
  rw [(h.atlasAt _ h.z_shell).push_dilation (inside_dilation h.z_inside),
    RayOn.smul_iff (by positivity)] at hp
  exact hp.mono h.subset

lemma chamber
    (hx : RayOn (met g) (Sector.stage r) (ofI z) p x)
    (hr : rad (sp (toI x)) ≤ Sector.R) :
    RayOn (gi g) (shell 0 Sector.R) z p (toI x) := by
  let U := {x ∈ domI | rad (sp (toI x)) ≤ Sector.R}
  have hm : MapsTo toI U (shell 0 Sector.R) :=
    fun _ hx => ⟨rad_nonneg _, hx.2⟩
  have h0 : ofI z ∈ U := ⟨ofI_mem _, by rw [toI_ofI]; exact h.z_shell.2⟩
  have h1 := hx.restrict h0 ⟨h.dom hx.mem, hr⟩
    (fun _ _ hx hx' ht hr => ⟨h.dom hx.mem, h.barrier band hx hx' ht hr.2⟩)
  let C := atlas .i
  have hd (y : V 4) : ContDiffAt ℝ 2 toI (C.f y) :=
    (contDiffAt_toI (ofI_mem y)).of_le (by decide)
  have hl (y : V 4) : ∀ᶠ x in 𝓝 y, toI (C.f x) = x := .of_forall toI_ofI
  have ha (x) (hx : x ∈ U) : (C.inverse toI).At (met g) (gi g) x := by
    rw [← ofI_toI hx.1]
    exact (h.atlasAt _ (hm hx)).inverse (hd _) (hl _)
  have hh := (h1.map ha).mono hm.image_subset
  have he := h.atlasAt _ h.z_shell
  have hb : (C.inverse toI).push (met g) (ofI z) = (atlas .i).back (met g) z :=
    he.push_inverse (hd _) (hl _)
  rw [hb, he.back_dilation (inside_dilation h.z_inside),
      RayOn.smul_iff (Real.exp_pos _), show (C.inverse toI).f = toI from rfl, toI_ofI] at hh
  exact hh

lemma iff : RayOn (gi g) (shell 0 Sector.R) z p y ↔
    RayOn (met g) (Sector.stage r) (ofI z) p (ofI y) ∧ rad (sp y) ≤ Sector.R := by
  refine ⟨fun hy => ⟨h.physical hy, hy.mem.2⟩, fun ⟨hx, hr⟩ => ?_⟩
  simpa only [toI_ofI] using h.chamber hx (by rwa [toI_ofI])

lemma chamber_past
    (hx : RayOn (met g) (Sector.stage r) (ofI z) p x)
    (ht : x 0 ≤ ofI z 0) : RayOn (gi g) (shell 0 Sector.R) z p (toI x) :=
  h.chamber hx ((h.past_small hx ht).trans band.1)

lemma qTime_past (hy : RayOn (gi g) (shell 0 Sector.R) z p y)
    (ht : y 0 ≤ z 0) : ofI y 0 = qTime (y 0) := by
  have hr := h.past_small (h.physical hy) ((h.time hy hy.start).mpr ht)
  rw [toI_ofI] at hr
  exact inside_time (inside_117 (hr.trans (by norm_num)))

lemma past
    (hp : ∀ u ≤ z 0, Through (gi g) (shell 0 Sector.R) (z 0) (sp z, p) u)
    {t : ℝ} (ht : t ≤ ofI z 0) :
    Through (met g) (Sector.stage r) (ofI z 0) (sp (ofI z), p) t := by
  have he : ofI z 0 = qTime (z 0) := inside_time h.z_inside
  rw [he] at ht
  have hn := ht.trans_lt (neg_neg_of_pos (Real.exp_pos _))
  obtain ⟨u, rfl⟩ : ∃ u, qTime u = t := by
    use -Real.log (-t)
    rw [qTime, neg_neg, Real.exp_log (neg_pos.mpr hn), neg_neg]
  have hu := qTime_strictMono.le_iff_le.mp ht
  have hy := RayOn.of_through (hp _ hu)
  simpa only [h.qTime_past hy (by rwa [tx_zero]), tx_zero] using (h.physical hy).through

lemma lens [LensAPI] (hy : RayOn (gi g) (shell 0 Sector.R) z p y) :
    Lens (met g) (ofI z 0) (sp (ofI z), p) (ofI y 0) ↔
      Lens (gi g) (z 0) (sp z, p) (y 0) := by
  have he := hy.through.lens_map_iff h.atlasAt
  simp only [Change.phase, hy.pos, tx_sp] at he
  rw [(h.atlasAt _ h.z_shell).push_dilation (inside_dilation h.z_inside)] at he
  rw [← he]
  exact ((h.physical hy).through.lives.lens_rescale (inv_pos.mpr (Real.exp_pos _))).symm

end Chamber

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal
