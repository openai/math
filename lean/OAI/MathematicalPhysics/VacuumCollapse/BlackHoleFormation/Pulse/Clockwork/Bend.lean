module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Clockwork.Radial
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Clockwork.Fixed

/-!
# Restoring the readings

The radial map solves the energy constraint, but doesn't necessarily preserve
the linear readings T. Use a reserved window R. We solve for η near zero by
`η = T (cut (w - Rη))`. Then apply the radial map after subtracting Rη.
The result preserves T, as R is a right inverse on readings of the radial
correction. That R uses a window isolated from the time supports of all
chart centers makes it easy to solve uniformly by contraction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Clockwork

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching

open Set Filter SNews
open scoped ContDiff Topology Matrix.Norms.Elementwise

variable {q : ℕ}

/-- Change of coordinates, flattening the energy level set. Straight mode:
no energy constraint, hence no change is necessary. -/
structure Bend (m : Mode) (T : SNews →L[ℝ] V q)
    (o φ : SNews) (s : Set ℝ) (K : Set SNews) (F G : SNews → SNews) (U W : Set SNews)
    : Prop where
  open_U : IsOpen U
  open_W : IsOpen W
  smooth : Morph F U
  smooth_back : Morph G univ
  center : ∀ w ∈ K, w ∈ U ∧ F w = w
  line : m = .line → F = id
  memory : ∀ w ∈ U, D (F w) = D w
  reads : ∀ w ∈ U, T (F w) = T w
  late : ∀ w ∈ U, F w - w ∈ window s
  left : ∀ w ∈ U, (m = .curve → B φ w = I φ) →
    F w ∈ W ∧ (m = .curve → I (F w) = I o) ∧ G (F w) = w
  right : ∀ v ∈ W, (m = .curve → I v = I o) → G v ∈ U →
    (m = .curve → B φ (G v) = I φ) ∧ F (G v) = v

variable {T : SNews →L[ℝ] V q} {o φ : SNews} {K : Set SNews}

/-- No constraint in straight mode. -/
lemma Bend.id {s} : Bend .line T o φ s K id id univ univ :=
  ⟨isOpen_univ, isOpen_univ, .id _, .id _, fun _ _ => ⟨trivial, rfl⟩, fun _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl, by simp, fun _ _ _ => ⟨trivial, by simp, rfl⟩,
    fun _ _ _ _ => ⟨by simp, rfl⟩⟩

namespace Correction

open Metric

variable (T)
variable (R : V q →L[ℝ] SNews) {cut ray : SNews → SNews} {Zone Pos : Set SNews}

private lemma even_I {w v : SNews} (h : B w v = 0) : I (w + v) = I (w - v) := by
  have eq : I (-v) = I v := by
    unfold I; rw [map_neg, B_comm, map_neg, neg_neg]
  rw [sub_eq_add_neg, I_add, I_add, eq, B_comm v, B_comm (-v), map_neg, h, neg_zero]

private lemma solve {s} (rad : Radial o φ s cut ray Zone Pos) (hK : IsCompact K)
    (he : ∀ w ∈ K, I w = I o) (ho : ∀ w ∈ K, ∀ η, B w (R η) = 0) :
    ∃ (r : ℝ) (U : Set SNews) (η : SNews → V q), K ⊆ U ∧ IsOpen U ∧
      Morph (fun w => w - R (η w)) U ∧
      (∀ w ∈ K, η w = 0) ∧
      (∀ w ∈ U, ∀ t ∈ ball 0 r, w - R t ∈ Zone) ∧
      ∀ w ∈ U, Pick (fun t => T (cut (w - R t))) r (η w) := by
  let f w t := T (cut (w - R t))
  have cd {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
      {A : Set X} (hA : IsOpen A) {n : X → SNews} (hn : PlotOn n A)
      {t : X → V q} (ht : ContDiffOn ℝ ∞ t A) :
      ContDiffOn ℝ ∞ (fun x => f (n x) (t x)) A :=
    rad.smooth.plots hA (hn.sub ((PlotOn.clm R).comp ht (mapsTo_univ ..)))
      (mapsTo_univ ..) T
  have hd (w) : Differentiable ℝ (f w) :=
    (contDiffOn_univ.mp (cd isOpen_univ (.const w) contDiffOn_id)).differentiable (by simp)
  have hc : Continuous (fun w => f w 0) :=
    T.continuous.comp ((continuousOn_univ.mp rad.smooth.cont).comp
      (continuous_id.sub continuous_const))
  have hc' : Continuous (fun p : SNews × V q => fderiv ℝ (f p.1) p.2) := by
    refine continuous_iff_continuousAt.mpr ?_
    rintro ⟨w, t⟩
    refine cont_via_curve₂ fun c h _ => ?_
    let g (p : ℝ × V q) := f (c p.1)
    have hcd : ContDiff ℝ ∞ (Function.uncurry g) := contDiffOn_univ.mp
      (cd isOpen_univ (h.comp (contDiffOn_fst.fst) (mapsTo_univ ..)) contDiffOn_snd)
    exact (hcd.fderiv contDiff_snd (n := ∞) le_rfl).continuous.continuousAt
  have center w (hw : w ∈ K) : f w 0 = 0 ∧ ∀ t, f w (-t) = f w t := by
    dsimp only [f]
    constructor
    · rw [map_zero, sub_zero, (rad.center (he w hw)).2, map_zero]
    · intro t
      rw [map_neg, sub_neg_eq_add, rad.depends (even_I (ho w hw t))]
  have hz w (hw : w ∈ K) : {p | p.1 - R p.2 ∈ Zone} ∈ 𝓝 (w, 0) :=
    (continuous_fst.sub (R.continuous.comp continuous_snd)).continuousAt
      (rad.open_zone.mem_nhds (by simpa using (rad.center (he w hw)).1))
  obtain ⟨r, hr, U, hu, sub, η, hη⟩ := pick_near hK f hd hc hc' center hz
  refine ⟨r, U, η, sub, hu, morph hu ?_,
    fun w hw => ((hη w (sub hw)).1.unique (mem_ball_self hr) (center w hw).1).symm,
    fun w hw => (hη w hw).2, fun w hw => (hη w hw).1⟩
  intro X _ _ _ A n hA hn hm
  have c : ContDiffOn ℝ ∞ (η ∘ n) A :=
    pick_cd hA (f ∘ n)
      (cd (hA.prod isOpen_univ) (hn.comp contDiffOn_fst (fun _ hp => hp.1)) contDiffOn_snd)
      (fun _ hx => (hη _ (hm hx)).1)
  exact hn.sub ((PlotOn.clm R).comp c (mapsTo_univ ..))

end Correction

open Metric in
lemma Bend.make {m : Mode} {a b lo hi : ℝ} {R : V q →L[ℝ] SNews}
    (hK : IsCompact K) (he : m = .curve → ∀ w ∈ K, I w = I o)
    (res : Reserved T R lo hi) (hb : b ≤ lo) (ha : hi ≤ a)
    (hs : φ ∈ window (Icc b hi)) (hm : D φ = 0)
    (hp : ∀ N ∈ News.sky, 0 < I φ N) (hor : ∀ t, B φ (R t) = 0)
    (ho : ∀ w ∈ K, ∀ t, B w (R t) = 0) :
    ∃ F G U W, Bend m T o φ (Icc b a) K F G U W := by
  cases m
  · exact ⟨_, _, _, _, Bend.id⟩
  obtain ⟨cut, ray, Zone, Pos, rad⟩ := Radial.make hp o hs hm
  obtain ⟨r, U, η, sub, hu, ym, cen, zone, pick⟩ := Correction.solve T R rad hK (he rfl) ho
  let Y w := w - R (η w)
  let F w := Y w + cut (Y w)
  let G v := v - ray v + R (T (ray v))
  let W := Pos ∩ (T ∘ ray) ⁻¹' ball 0 r
  refine ⟨F, G, U, W, hu, rad.open_pos.inter (isOpen_ball.preimage
    (T.continuous.comp (continuousOn_univ.mp rad.smooth_ray.cont))),
    morph hu ?_, morph isOpen_univ ?_, ?_, by simp, ?_, ?_, ?_, ?_, ?_⟩
  · intro X _ _ _ A n hA hn h
    have p := ym.plots hA hn h
    exact p.add (rad.smooth.plots hA p (mapsTo_univ ..))
  · intro X _ _ _ A n hA hn h
    have p := rad.smooth_ray.plots hA hn h
    exact (hn.sub p).add ((PlotOn.clm R).comp (p T) (mapsTo_univ ..))
  · intro w hw
    refine ⟨sub hw, ?_⟩
    unfold F Y
    rw [cen w hw, map_zero, sub_zero, (rad.center (he rfl w hw)).2, add_zero]
  · intro w _
    unfold F Y
    rw [map_add, rad.memory, map_sub, res.memory, sub_zero, add_zero]
  · intro w hw
    -- T(Rη) returns the readings of cut(Y).
    have hc := rad.support (Y w)
    have hl := res.lift (rad.memory (Y w))
      (window_mono Icc_subset_Iic_self hc) (compact hc)
    have eq : T (cut (Y w)) = η w := (pick _ hw).eq
    rw [eq] at hl
    unfold F
    rw [map_add, eq]
    unfold Y
    rw [map_sub, hl, sub_add_cancel]
  · intro w _
    have e : F w - w = cut (Y w) - R (η w) := by unfold F Y; abel
    rw [e]
    exact Submodule.sub_mem _
      (window_mono (Icc_subset_Icc le_rfl ha) (rad.support _))
      (window_mono (Icc_subset_Icc hb ha) (res.support _))
  · -- Bend into the level set; the η chosen by contraction
    -- is recovered from the radial component.
    intro w hw flat
    have pk := pick _ hw
    have e : B φ (Y w) = I φ := by unfold Y; rw [map_sub, hor, sub_zero, flat rfl]
    obtain ⟨pos, energy, hr⟩ := rad.bend (zone w hw _ pk.mem) e
    have ret : T (ray (F w)) = η w := (congrArg T hr).trans pk.eq
    refine ⟨⟨pos, show T (ray (F w)) ∈ ball 0 r from ret.symm ▸ pk.mem⟩,
      fun _ => energy, ?_⟩
    unfold G
    rw [ret]
    unfold F Y
    rw [hr, add_sub_cancel_right, sub_add_cancel]
  · -- The positive branch forces the radial correction,
    -- then uniqueness in the contraction ball applies.
    rintro v ⟨hv, ht⟩ energy hu
    refine ⟨fun _ => by unfold G; rw [map_add, hor, add_zero, rad.flat], ?_⟩
    have hz := zone _ hu (T (ray v)) ht
    have step : G v - R (T (ray v)) = v - ray v := add_sub_cancel_right ..
    rw [step] at hz
    have force := rad.force hv (energy rfl) hz
    have eq : T (ray v) = η (G v) := (pick _ hu).unique ht (by rw [step, force])
    unfold F Y
    rw [← eq, step, force, sub_add_cancel]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Clockwork
