import OAI.Geometry.Skein.Projection.SurfaceCharts

/-!
Local charts for a movie surface record time and planar projection. Their jets detect critical
points of time and singularities of the diagram.
-/

/-! ## Euclidean surface charts for movies -/

namespace OAI.Geometry.Skein.TangleMovie.GenericProjection

noncomputable section
open Projection
open Set Filter Function
open scoped _root_.Topology ContDiff Classical

abbrev planeProjection : SurfaceFrame := dx.prod dy

abbrev projectedEvent : SpaceTime →L[ℝ] Space := dt.prod planeProjection

def dAlong {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (q : TransversePlane)
    (f : TransversePlane → E) (w : TransversePlane) :=
  fderiv ℝ f w q

abbrev d₁ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] := (dAlong (E := E) (1, 0))

abbrev d₂ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] := (dAlong (E := E) (0, 1))

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : TransversePlane → E} {a : TransversePlane}

lemma map_plane_eq (M : TransversePlane →L[ℝ] E) (q : TransversePlane) :
    M q = q.1 • M (1, 0) + q.2 • M (0, 1) := by
  rw [← M.map_smul, ← M.map_smul, ← map_add]
  congr
  all_goals simp

lemma dAlong_expand (q : TransversePlane) :
    dAlong q f a = q.1 • d₁ f a + q.2 • d₂ f a := map_plane_eq _ _

lemma smoothAt_dAlong_single (d : ContDiffAt ℝ ∞ f a) {q : TransversePlane} :
    ContDiffAt ℝ ∞ (dAlong q f) a :=
  (d.fderiv_right (by simp)).clm_apply contDiffAt_const

end

def sliceFrame (f : SurfaceFrame) : Frame := f ∘L .inr ℝ ℝ Space

abbrev sliceTangent (f : SurfaceFrame) : SpaceTime := (0, tangent (sliceFrame f))

abbrev projectedTangent (f : SurfaceFrame) : TransversePlane := planeProjection (sliceTangent f)

def TimeCritical (f : SurfaceFrame) : Prop := ∀ w, f w = 0 → dt w = 0

private lemma det_images_eq_zero {f : Frame} (d : tangent f = 0) (u v : Space) :
    det (f u) (f v) = 0 := by
  rw [expand_frame, expand_frame f v]
  have a : vx f = 0 := congrArg Prod.fst d
  have b : vy f = 0 := congrArg (fun z : Space => z.2.1) d
  have c : vz f = 0 := congrArg (fun z : Space => z.2.2) d
  simp [det, vx, vy, vz] at *
  linear_combination
    (u.2.1*v.2.2-v.2.1*u.2.2)*a + (u.2.2*v.1-v.2.2*u.1)*b + (u.1*v.2.1-v.1*u.2.1)*c

lemma sliceTangent_eq_zero {f : SurfaceFrame} (h : TimeCritical f) : sliceTangent f = 0 := by
  by_contra d
  obtain ⟨m, dm⟩ : ∃ m : Space →L[ℝ] ℝ, m (tangent (sliceFrame f)) ≠ 0 := by
    by_contra! j
    exact d <| Prod.ext rfl <| Prod.ext (j (.fst ℝ ℝ TransversePlane)) <|
      Prod.ext (j (ContinuousLinearMap.fst ℝ ℝ ℝ ∘L .snd ℝ ℝ TransversePlane))
        (j (ContinuousLinearMap.snd ℝ ℝ ℝ ∘L .snd ℝ ℝ TransversePlane))
  let L := m ∘L .snd ℝ ℝ Space
  obtain ⟨w, g, y, p⟩ := exists_common_kernel f L
  exact p (transverse_timeX dm _ g (Prod.ext (h _ g) y))

lemma timeCritical_iff {f : SurfaceFrame} (d : Function.Surjective f) :
    TimeCritical f ↔ sliceTangent f = 0 := by
  refine ⟨sliceTangent_eq_zero, fun n w z => ?_⟩
  by_contra t
  have h := surjective_prod (L := dt) d z t
  obtain ⟨⟨a, u⟩, e⟩ := h ((1, 0), 0)
  obtain ⟨⟨b, v⟩, g⟩ := h ((0, 1), 0)
  cases show a = 0 from congrArg Prod.snd e
  cases show b = 0 from congrArg Prod.snd g
  have c := det_images_eq_zero (f := sliceFrame f) (congrArg Prod.snd n) u v
  rw [show sliceFrame f u = (1, 0) from congrArg Prod.fst e,
      show sliceFrame f v = (0, 1) from congrArg Prod.fst g] at c
  norm_num [det] at c

/-- A patch of a genuine smooth surface. -/
structure SurfaceChart (W : FramedSurface) where
  domain : Set TransversePlane
  parametrization : TransversePlane → SpaceTime
  coord : SpaceTime → TransversePlane
  isOpen_domain : IsOpen domain
  smooth_parametrization (q : TransversePlane) (e : q ∈ domain) : ContDiffAt ℝ ∞ parametrization q
  smooth_coord (q : TransversePlane) (e : q ∈ domain) : ContDiffAt ℝ ∞ coord (parametrization q)
  mapsTo (q : TransversePlane) (e : q ∈ domain) : parametrization q ∈ W.support
  left_inv (q : TransversePlane) (e : q ∈ domain) : coord (parametrization q) = q
  eventually_right_inv (q : TransversePlane) (e : q ∈ domain) : ∀ᶠ v in 𝓝 (parametrization q), v ∈ W.support → parametrization (coord v) = v
  rank (q : TransversePlane) (e : q ∈ domain) : Surjective (W.conormal (parametrization q))
  tangent (q : TransversePlane) (e : q ∈ domain) (m : TransversePlane) : W.conormal (parametrization q) (dAlong m parametrization q) = 0

namespace SurfaceChart
variable {W : FramedSurface} (c : GenericProjection.SurfaceChart W) {q : TransversePlane}

lemma deriv_left_inv (e : q ∈ c.domain) (m : TransversePlane) :
    fderiv ℝ c.coord (c.parametrization q) (dAlong m c.parametrization q) = m := by
  have h : fderiv ℝ c.coord (c.parametrization q) ∘L fderiv ℝ c.parametrization q = _ :=
    (((c.smooth_coord _ e).differentiableAt (by simp)).hasFDerivAt.comp q
      ((c.smooth_parametrization _ e).differentiableAt (by simp)).hasFDerivAt).unique
      ((hasFDerivAt_id q).congr_of_eventuallyEq ((c.isOpen_domain.eventually_mem e).mono
        fun _ y => c.left_inv _ y))
  exact congrArg (fun m' : TransversePlane →L[ℝ] TransversePlane => m' m) h

lemma immersion (e : q ∈ c.domain) : Injective (fderiv ℝ c.parametrization q) :=
  LeftInverse.injective (c.deriv_left_inv e)

lemma exists_tangent_preimage (e : q ∈ c.domain) {w : SpaceTime}
    (d : W.conormal (c.parametrization q) w = 0) :
    ∃ m, dAlong m c.parametrization q = w := by
  let H := (W.conormal (c.parametrization q)).toLinearMap
  let S := (fderiv ℝ c.parametrization q).toLinearMap
  have a : LinearMap.range S = LinearMap.ker H := by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨m, rfl⟩; exact LinearMap.mem_ker.mpr (c.tangent _ e _)
    rw [LinearMap.finrank_range_of_inj (f := S) (c.immersion e)]
    have r := H.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (show Surjective H from c.rank _ e)] at r
    simp [Module.finrank_prod, SpaceTime, Space, TransversePlane] at r ⊢
    omega
  exact show w ∈ LinearMap.range S from a ▸ LinearMap.mem_ker.mpr d

def time : TransversePlane → ℝ := dt ∘ c.parametrization

def projection : TransversePlane → TransversePlane := planeProjection ∘ c.parametrization

lemma projectedEvent_eq (q : TransversePlane) :
    projectedEvent (c.parametrization q) = (c.time q, c.projection q) := rfl

lemma deriv_time (e : q ∈ c.domain) (m : TransversePlane) :
    dAlong m c.time q = dt (dAlong m c.parametrization q) := by
  rw [dAlong, time, fderiv_comp q dt.differentiableAt
    ((c.smooth_parametrization _ e).differentiableAt (by simp)),dt.fderiv]
  rfl

lemma timeCritical_iff (e : q ∈ c.domain) :
    TimeCritical (W.conormal (c.parametrization q)) ↔ d₁ c.time q = 0 ∧ d₂ c.time q = 0 := by
  constructor
  · intro l
    exact ⟨(c.deriv_time e _).trans (l _ (c.tangent _ e _)),
      (c.deriv_time e _).trans (l _ (c.tangent _ e _))⟩
  rintro ⟨x, y⟩ _ h
  obtain ⟨p, rfl⟩ := c.exists_tangent_preimage e h
  rw [← c.deriv_time e _, dAlong_expand, x, y];simp

lemma smooth_projection (e : q ∈ c.domain) : ContDiffAt ℝ ∞ c.projection q :=
  planeProjection.contDiff.comp_contDiffAt _ (c.smooth_parametrization _ e)

lemma smooth_time (e : q ∈ c.domain) : ContDiffAt ℝ ∞ c.time q :=
  dt.contDiff.comp_contDiffAt _ (c.smooth_parametrization _ e)

lemma deriv_projection (e : q ∈ c.domain) (m : TransversePlane) :
    dAlong m c.projection q = planeProjection (dAlong m c.parametrization q) := by
  rw [dAlong, projection, fderiv_comp q planeProjection.differentiableAt
    ((c.smooth_parametrization _ e).differentiableAt (by simp)),planeProjection.fderiv]
  rfl

lemma transverse_iff (e : q ∈ c.domain) (L : SurfaceFrame) :
    Transverse (W.conormal (c.parametrization q)) L ↔ Injective
      (fderiv ℝ (L ∘ c.parametrization) q) := by
  rw [fderiv_comp q L.differentiableAt ((c.smooth_parametrization _ e).differentiableAt (by simp)),
      L.fderiv]
  constructor
  · intro h x y g
    apply c.immersion e
    apply sub_eq_zero.mp
    rw [← map_sub]; exact h _ (c.tangent _ e _) ((L ∘L _).map_sub x y|>.trans (sub_eq_zero.mpr g))
  rintro h x d y
  obtain ⟨p, rfl⟩ := c.exists_tangent_preimage e d
  exact (congrArg (fderiv ℝ c.parametrization q) (show p = 0 from h
        (y.trans (map_zero _).symm))).trans (map_zero _)

def Timed : Prop := ∀ q ∈ c.domain, c.time q = q.1

lemma Timed.deriv_time {c : GenericProjection.SurfaceChart W} (t : c.Timed) (e : q ∈ c.domain)
    (m : TransversePlane) :
    dt (dAlong m c.parametrization q) = m.1 := by
  have h := ((hasFDerivAt_fst : HasFDerivAt Prod.fst (.fst ℝ ℝ ℝ) q).congr_of_eventuallyEq
    (f₁ := c.time) ((c.isOpen_domain.eventually_mem e).mono (fun _ k => t _ k))).fderiv
  rw [← c.deriv_time e, dAlong, h]
  rfl

lemma Timed.time_regular {c : GenericProjection.SurfaceChart W} (t : c.Timed) (e : q ∈ c.domain) :
    ¬ TimeCritical (W.conormal (c.parametrization q)) := by
  intro l
  exact one_ne_zero ((t.deriv_time e (1, 0)).symm.trans (l _ (c.tangent _ e _)))

/-- Derivative in the parameter direction agrees with the frame vector up to nonzero scale. -/
lemma Timed.tangent_eq_smul {c : GenericProjection.SurfaceChart W} (t : c.Timed)
    (e : q ∈ c.domain) :
    ∃ r : ℝ, r ≠ 0 ∧ sliceTangent (W.conormal (c.parametrization q)) =
      r • d₂ c.parametrization q := by
  have m : W.conormal (c.parametrization q) (sliceTangent (W.conormal (c.parametrization q))) = 0 :=
    tangent_mem_ker (sliceFrame _)
  obtain ⟨⟨a, b⟩, h⟩ := c.exists_tangent_preimage e m
  have i := t.deriv_time e (a, b)
  rw [h] at i
  have : a = 0 := i.symm
  rw [dAlong_expand, this] at h
  simp only [zero_smul, zero_add] at h
  exact ⟨b, fun w => ((GenericProjection.timeCritical_iff (c.rank _ e)).not.mp (t.time_regular e))
    (h.symm.trans ((congrArg (· • d₂ c.parametrization q) w).trans (zero_smul _ _))), h.symm⟩

lemma Timed.projectedTangent_eq_smul {c : GenericProjection.SurfaceChart W} (t : c.Timed)
    (e : q ∈ c.domain) :
    ∃ r : ℝ, r ≠ 0 ∧ projectedTangent (W.conormal (c.parametrization q)) =
      r • d₂ c.projection q := by
  obtain ⟨r, h, y⟩ := t.tangent_eq_smul e
  exact ⟨r, h, (congrArg planeProjection y).trans ((map_smul planeProjection _ _).trans
    (congrArg (r • ·) (c.deriv_projection e _).symm))⟩

end SurfaceChart

end

end OAI.Geometry.Skein.TangleMovie.GenericProjection

/-! ## Existence of charts -/

namespace OAI.Geometry.Skein.TangleMovie.GenericProjection

noncomputable section
open Projection
open Set Filter Function
open scoped _root_.Topology ContDiff Classical

structure RegularPoint (W : FramedSurface) (p : SpaceTime) : Prop where
  mem : p ∈ W.support
  localEquation : ∃ f : SpaceTime → TransversePlane, SmoothNear f p ∧
    ∀ᶠ q in 𝓝 p, (q ∈ W.support ↔ f q = 0) ∧ (q ∈ W.support → fderiv ℝ f q = W.conormal q)
  rank : Surjective (W.conormal p)

lemma regularPoint {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]
    {σ : J→FramedSurface} {u : J} {p : SpaceTime} (d : RegularSlice σ u p.1)
      (e : p ∈ (σ u).support) :
    RegularPoint (σ u) p := by
  obtain ⟨f, h, b, c⟩ := d.implicitSurface _ (show (p.1, p.2) ∈ _ from e)
  have m : Tendsto (fun q : SpaceTime => (u, q)) (𝓝 p) (𝓝 (u, p)) :=
    continuousAt_const.prodMk continuousAt_id
  exact ⟨e, ⟨fun q => f (u, q),
      (m.eventually h).mono fun _ k => k.comp _ (f := fun q => (u, q)) (contDiffAt_const.prodMk contDiffAt_id),
      m.eventually (b.and c)⟩, d.rank _ e⟩

private abbrev reassocSpaceTime : (TransversePlane × TransversePlane) ≃L[ℝ] SpaceTime :=
  ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ TransversePlane

namespace RegularPoint
variable {W : FramedSurface} {p : SpaceTime}

lemma exists_chart (a : RegularPoint W p) {s : SurfaceFrame} (e : Transverse (W.conormal p) s) :
    ∃ c : GenericProjection.SurfaceChart W, s p ∈ c.domain ∧ c.parametrization (s p) = p ∧ c.coord =
      s := by
  obtain ⟨f, h, b⟩ := a.localEquation
  let F : SpaceTime→SpaceTime := fun x => reassocSpaceTime (f x, s x)
  have eq (x : SpaceTime) (h : ContDiffAt ℝ ∞ f x) :
      fderiv ℝ F x = reassocSpaceTime.toContinuousLinearMap ∘L ((fderiv ℝ f x).prod s) :=
    (reassocSpaceTime.hasFDerivAt.comp x (f := fun x => (f x, s x))
      ((h.differentiableAt (by simp)).hasFDerivAt.prodMk s.hasFDerivAt)).fderiv
  have i : LocallyInvertible F p := by
    refine ⟨h.mono fun _ k => reassocSpaceTime.contDiff.comp_contDiffAt _
      (k.prodMk s.contDiff.contDiffAt), (LinearMap.injective_iff_surjective
        (f := (fderiv ℝ F p).toLinearMap)).mp ?_⟩
    rw [eq p h.self_of_nhds, b.self_of_nhds.2 a.mem]
    intro u v m
    change reassocSpaceTime (_, _) = reassocSpaceTime (_, _) at m
    exact sub_eq_zero.mp (e _ ((map_sub _ _ _).trans
      (sub_eq_zero.mpr (congrArg Prod.fst (reassocSpaceTime.injective m))))
      ((map_sub _ _ _).trans (sub_eq_zero.mpr (congrArg Prod.snd (reassocSpaceTime.injective m)))))

  let g := i.partialHomeomorph.symm
  have z :=
    i.locallyInvertible_inverse ((i.partialHomeomorph.open_source.eventually_mem i.mem_source).mono
    (fun x h => show g (F x) = x from i.partialHomeomorph.left_inv h))
  let G : TransversePlane→SpaceTime := fun q => g (reassocSpaceTime (0, q))
  have H : ContDiff ℝ ∞ (fun q : TransversePlane => reassocSpaceTime (0, q)) :=
    reassocSpaceTime.contDiff.comp (contDiff_const.prodMk contDiff_id)
  have d : F p = reassocSpaceTime (0, s p) := congrArg reassocSpaceTime
    (Prod.ext (b.self_of_nhds.1.mp a.mem) rfl)
  have D : G (s p) = p := (congrArg g d.symm).trans (i.partialHomeomorph.left_inv i.mem_source)
  have k : Tendsto (fun q : TransversePlane => reassocSpaceTime (0, q)) (𝓝 (s p)) (𝓝 (F p)) :=
    d.symm ▸ H.continuous.continuousAt
  have o:Tendsto G (𝓝 (s p)) (𝓝 p) := (z.smoothNear.self_of_nhds.continuousAt.tendsto.comp k).mono_right <|
    le_of_eq <| congrArg nhds (i.partialHomeomorph.left_inv i.mem_source)
  let T : Set TransversePlane :=
    {q | (ContDiffAt ℝ ∞ g (reassocSpaceTime (0,q)) ∧ reassocSpaceTime (0,q)∈i.partialHomeomorph.target) ∧
      ∀ᶠ w in 𝓝 (G q), (w ∈ i.partialHomeomorph.source ∧ ContDiffAt ℝ ∞ f w) ∧
         LocallyInvertible F w ∧ (w ∈ W.support ↔ f w = 0) ∧ (w ∈ W.support → fderiv ℝ f w = W.conormal w)}

  have val (q : TransversePlane) (e : q ∈ T) : f (G q) = 0 ∧ s (G q) = q :=
    Prod.ext_iff.mp <| reassocSpaceTime.injective <| i.partialHomeomorph.right_inv e.1.2
  refine ⟨⟨interior T, G, s, isOpen_interior, fun q e =>
     (interior_subset e).1.1.comp q (f := fun q => reassocSpaceTime (0, q)) H.contDiffAt,
    fun _ _ => s.contDiff.contDiffAt,
    fun q e => (interior_subset e).2.self_of_nhds.2.2.1.mpr (val q (interior_subset e)).1,
    fun q e => (val q (interior_subset e)).2, ?_, ?_, ?_⟩,
    mem_interior_iff_mem_nhds.mpr
     ((k.eventually (z.smoothNear.and (i.partialHomeomorph.open_target.eventually_mem (i.partialHomeomorph.map_source i.mem_source)))).and
       (o.eventually (((i.partialHomeomorph.open_source.eventually_mem i.mem_source).and h).and
          (i.eventually_locallyInvertible.and b)).eventually_nhds)), D, rfl⟩
  · intro q e
    exact ((interior_subset e).2).mono fun w v j =>
      ((congrArg g (congrArg reassocSpaceTime (Prod.ext (v.2.2.1.mp j) (rfl : s w = s w)))).symm).trans
        (i.partialHomeomorph.left_inv v.1.1)
  · intro q e y
    have n := (interior_subset e).2.self_of_nhds
    obtain ⟨x, d⟩ := n.2.1.surjective_deriv (reassocSpaceTime (y, 0))
    rw [eq _ n.1.2, n.2.2.2 (n.2.2.1.mpr (val q (interior_subset e)).1)] at d
    exact ⟨x, congrArg Prod.fst (reassocSpaceTime.injective d)⟩
  intro q e m
  have n := (interior_subset e).2.self_of_nhds
  have l : ContDiffAt ℝ ∞ G q :=
    (interior_subset e).1.1.comp q (f := fun q => reassocSpaceTime (0, q)) H.contDiffAt
  have x := ((n.1.2.differentiableAt (by simp)).hasFDerivAt.comp q
    (l.differentiableAt (by simp)).hasFDerivAt).unique
    ((hasFDerivAt_const 0 q).congr_of_eventuallyEq
      ((isOpen_interior.eventually_mem e).mono fun _ w => (val _ (interior_subset w)).1))
  rw [←n.2.2.2 (n.2.2.1.mpr (val q (interior_subset e)).1)]
  exact DFunLike.congr_fun x m

end RegularPoint

private lemma exists_nonzero_coordinate {v : SpaceTime} (k : v ≠ 0) : ∃s : Covector, s v ≠ 0 := by
  by_contra! j; exact k (Prod.ext (j dt) (Prod.ext (j dx) (Prod.ext (j dy) (j dz))))

lemma exists_completing_coordinate {f : SurfaceFrame} (h : Surjective f) {s : Covector} {w}
    (d : f w = 0) (g : s w ≠ 0) :
    ∃t : Covector, Transverse f (s.prod t) := by
  obtain ⟨u, e, y, v⟩ := exists_common_kernel f s
  obtain ⟨t, k⟩ := exists_nonzero_coordinate v
  exact ⟨_, transverse_prod h d g e y k⟩

lemma exists_transverse_projection {f : SurfaceFrame} (h : Surjective f) : ∃s, Transverse f s := by
  obtain ⟨_, e, _, u⟩ := exists_common_kernel f 0
  obtain ⟨_, n⟩ := exists_nonzero_coordinate u
  exact ⟨_, (exists_completing_coordinate h e n).choose_spec⟩

lemma exists_timed_projection {f : SurfaceFrame} (h : Surjective f) (e:¬TimeCritical f) :
    ∃t, Transverse f (dt.prod t) := by
  obtain ⟨w, m⟩ := not_forall.mp e
  exact exists_completing_coordinate h (Classical.not_imp.mp m).1 (Classical.not_imp.mp m).2

namespace SurfaceChart
variable {W : FramedSurface} (c : GenericProjection.SurfaceChart W)

def Linear : Prop := ∃ L : SurfaceFrame, c.coord = L

def Contains (p : SpaceTime) : Prop := p ∈ c.parametrization '' c.domain

lemma eventually_inverse {q} (e : q ∈ c.domain) :
    ∀ᶠ v in 𝓝 (c.parametrization q), c.coord v ∈ c.domain ∧ (v ∈ W.support →
        c.parametrization (c.coord v) = v) :=
  ((c.smooth_coord _ e).continuousAt.eventually (c.isOpen_domain.eventually_mem
        ((c.left_inv _ e).symm ▸ e))).and
    (c.eventually_right_inv _ e)

lemma eventually_of_chart {f : SpaceTime→Prop} {q} (e : q ∈ c.domain)
    (d : ∀ᶠ u in 𝓝 q, u ∈ c.domain→f (c.parametrization u)) :
    ∀ᶠ v in 𝓝 (c.parametrization q), v ∈ W.support→f v := by
  filter_upwards [(c.smooth_coord _ e).continuousAt.eventually ((show q = c.coord _ from
      (c.left_inv _ e).symm) ▸ d), c.eventually_inverse e] with v h k y
  exact k.2 y ▸ h k.1

lemma eventually_contains {v} (h : c.Contains v) : ∀ᶠ w in 𝓝 v, w ∈ W.support→c.Contains w := by
  obtain ⟨_, e, rfl⟩ := h
  exact (c.eventually_inverse e).mono fun _ k i => ⟨_, k.1, k.2 i⟩

end SurfaceChart

structure Atlas (W : FramedSurface) (S : Set SpaceTime) (timed : Bool) where
  charts : Set (GenericProjection.SurfaceChart W)
  countable : charts.Countable
  linear : ∀ c ∈ charts, SurfaceChart.Linear c
  timed_charts : ∀ c ∈ charts, timed = true → SurfaceChart.Timed c
  covers : ∀ v ∈ S, ∃ c ∈ charts, SurfaceChart.Contains c v

theorem Atlas.nonempty_atlas (W : FramedSurface) (S : Set SpaceTime) (timed : Bool)
    (active : ∀ v ∈ S, RegularPoint W v)
    (t : ∀ v ∈ S, timed = true → ¬ TimeCritical (W.conormal v)) :
    Nonempty (Atlas W S timed) := by
  have h (p : S) :
      ∃ c : GenericProjection.SurfaceChart W, c.Linear ∧ (timed = true → c.Timed) ∧ c.Contains p := by
    have d := active _ p.prop
    by_cases i : timed = true
    · obtain ⟨s, m⟩ := exists_timed_projection d.rank (t _ p.prop i)
      obtain ⟨c, e, g, k⟩ := d.exists_chart m
      exact ⟨_, ⟨_, k⟩, fun _ w e => congrArg Prod.fst (show (dt.prod s) (c.parametrization w) =
            w from by
         have h := c.left_inv _ e;rw [k] at h;exact h), _, e, g⟩
    obtain ⟨_, m⟩ := exists_transverse_projection d.rank
    obtain ⟨c, e, g, k⟩ := d.exists_chart m
    exact ⟨_, ⟨_, k⟩, fun j => (i j).elim, _, e, g⟩
  choose c l y b using h
  obtain ⟨K, ct, a⟩ := countable_cover_nhds (fun p : S =>
    show {q:S|(c p).Contains q}∈𝓝 p from
      (continuous_subtype_val.continuousAt.eventually ((c p).eventually_contains (b p))).mono
         fun q f => f ((active _ q.prop).mem))
  refine ⟨⟨c '' K, ct.image _, ?_, ?_, ?_⟩⟩
  · rintro _ ⟨p, _, rfl⟩; exact l _
  · rintro _ ⟨p, _, rfl⟩; exact y _
  intro p e
  obtain ⟨i, j, v⟩ := mem_iUnion₂.mp (show (⟨p, e⟩ : S) ∈ _ from
    Eq.mpr (congrArg ((⟨p, e⟩ : S)∈·) a) trivial)
  exact ⟨_, mem_image_of_mem _ j, v⟩

end

end OAI.Geometry.Skein.TangleMovie.GenericProjection

/-! ## Restricted jets -/

namespace OAI.Geometry.Skein.TangleMovie.GenericProjection

noncomputable section
open Projection
open Set Filter Function
open scoped _root_.Topology ContDiff Classical

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f g : TransversePlane→E} {h : TransversePlane→ℝ} {w q : TransversePlane}

abbrev Jet (E : Type) := E × E × E × E × E

/-- Selected jet data as a 5-tuple. -/
def jet (f : TransversePlane→E) (w : TransversePlane) : Jet E :=
  (f w, d₁ f w, d₂ f w, d₂ (d₂ f) w, d₂ (d₂ (d₂ f)) w)

lemma dAlong_congr (e : f =ᶠ[𝓝 w] g) :
    dAlong q f =ᶠ[𝓝 w] dAlong q g :=
  e.eventually_nhds.mono fun _ s => congrArg (fun h : TransversePlane →L[ℝ] E => h q)
    (Filter.EventuallyEq.fderiv_eq s)

lemma jet_congr (e : f =ᶠ[𝓝 w] g) : jet f w = jet g w :=
  Prod.ext e.self_of_nhds (Prod.ext (dAlong_congr e).self_of_nhds
    (Prod.ext (dAlong_congr e).self_of_nhds
      (Prod.ext (dAlong_congr (dAlong_congr e)).self_of_nhds
        (dAlong_congr (dAlong_congr (dAlong_congr e))).self_of_nhds)))

local notation "Sm" => SmoothNear

lemma smoothAt_add (x : Sm f w) (y : Sm g w) : Sm (f+g) w :=
  (x.and y).mono fun _ z => z.1.add z.2

lemma smoothAt_smul (x : Sm h w) (y : Sm g w) : Sm (fun v => h v • g v) w :=
  (x.and y).mono fun _ z => z.1.smul z.2

lemma smoothAt_dAlong (x : Sm f w) : Sm (dAlong q f) w := x.mono fun _ h => smoothAt_dAlong_single h

lemma dAlong_add (x : Sm f w) (y : Sm g w) :
    dAlong q (f+g) =ᶠ[𝓝 w] dAlong q f + dAlong q g := by
  filter_upwards [x, y] with p a b
  exact DFunLike.congr_fun (show fderiv ℝ (f+g) p = _ from
    ((a.differentiableAt (by simp)).hasFDerivAt.add
      (b.differentiableAt (by simp)).hasFDerivAt).fderiv) q

lemma dAlong_smul (x : Sm h w) (y : Sm g w) :
    dAlong q (fun v => h v • g v) =ᶠ[𝓝 w]
      (fun v => h v • dAlong q g v) + (fun v => dAlong q h v • g v) := by
  filter_upwards [x, y] with p a b
  exact DFunLike.congr_fun (show fderiv ℝ (fun v => h v • g v) p = _ from
    ((a.differentiableAt (by simp)).hasFDerivAt.smul
      (b.differentiableAt (by simp)).hasFDerivAt).fderiv) q

private def secondJet (f : TransversePlane→E) (w : TransversePlane) := (f w, d₂ f w, d₂ (d₂ f) w)

private lemma secondJet_congr (e : f =ᶠ[𝓝 w] g) : secondJet f w = secondJet g w := by
  exact congrArg (fun x : Jet E => (x.1, x.2.2.1, x.2.2.2.1)) (jet_congr e)

private lemma secondJet_add (x : Sm f w) (y : Sm g w) :
    secondJet (f+g) w = secondJet f w + secondJet g w := by
  exact Prod.ext rfl (Prod.ext (dAlong_add x y).self_of_nhds
    ((dAlong_congr (dAlong_add x y)).self_of_nhds.trans
      (dAlong_add (smoothAt_dAlong x) (smoothAt_dAlong y)).self_of_nhds))

lemma jet_add (x : Sm f w) (y : Sm g w) : jet (f+g) w = jet f w + jet g w := by
  exact Prod.ext rfl (Prod.ext (dAlong_add x y).self_of_nhds
    ((secondJet_congr (dAlong_add x y)).trans (secondJet_add (smoothAt_dAlong x) (smoothAt_dAlong y))))

def secondJetProd (x : ℝ×ℝ×ℝ) (y : E×E×E) : E×E×E :=
  (x.1•y.1, x.1•y.2.1+x.2.1•y.1,
    (x.1•y.2.2+x.2.1•y.2.1)+(x.2.1•y.2.1+x.2.2•y.1))

private lemma secondJet_smul (x : Sm h w) (y : Sm g w) :
    secondJet (fun v => h v • g v) w = secondJetProd (secondJet h w) (secondJet g w) := by
  exact Prod.ext rfl (Prod.ext (dAlong_smul x y).self_of_nhds
    ((dAlong_congr (dAlong_smul x y)).self_of_nhds.trans
     ((dAlong_add (smoothAt_smul x (smoothAt_dAlong y)) (smoothAt_smul (smoothAt_dAlong x) y)).self_of_nhds.trans
      (congrArg₂ (·+·)
       (dAlong_smul x (smoothAt_dAlong y)).self_of_nhds
       (dAlong_smul (smoothAt_dAlong x) y).self_of_nhds))))

def Jet.act (x : Jet ℝ) (y : Jet E) : Jet E :=
  (x.1•y.1, x.1•y.2.1+x.2.1•y.1,
    secondJetProd (x.1, x.2.2.1, x.2.2.2.1) y.2.2 + secondJetProd x.2.2 (y.1, y.2.2.1, y.2.2.2.1))

lemma jet_smul (x : Sm h w) (y : Sm g w) :
    jet (fun v => h v • g v) w = (jet h w).act (jet g w) :=
  Prod.ext rfl (Prod.ext (dAlong_smul x y).self_of_nhds
    ((secondJet_congr (dAlong_smul x y)).trans
     ((secondJet_add (smoothAt_smul x (smoothAt_dAlong y))
           (smoothAt_smul (smoothAt_dAlong x) y)).trans
      (congrArg₂ (·+·) (secondJet_smul x (smoothAt_dAlong y)) (secondJet_smul (smoothAt_dAlong x) y)))))

@[simp] lemma jet_const (c : E) : jet (fun _ : TransversePlane => c) w = (c, 0, 0, 0, 0) := by
  have e (x:E) : dAlong ((0,1):TransversePlane) (fun _:TransversePlane=>x)=(fun _=>0):=by funext; simp [dAlong]
  rw [jet, d₂, e, e]
  simp [d₁, dAlong]

lemma jet_const_smul (c : ℝ) (y : Sm g w) :
    jet (fun v => c • g v) w = c • jet g w := by
  rw [jet_smul (Eventually.of_forall fun _ => contDiffAt_const) y, jet_const]
  simp [Jet.act, secondJetProd]
  rfl

lemma jet_smul_const (c : E) (y : Sm h w) :
    jet (fun v => h v • c) w = ((jet h w).1 • c,
      (jet h w).2.1 • c, (jet h w).2.2.1 • c, (jet h w).2.2.2.1 • c, (jet h w).2.2.2.2 • c) := by
  rw [jet_smul y (Eventually.of_forall fun _ => contDiffAt_const), jet_const]
  simp [Jet.act, secondJetProd]

@[simp] lemma Jet.zero_act (y : Jet E) : (0 : Jet ℝ).act y = 0 := by
  ext <;> simp [act, secondJetProd]

@[simp] lemma Jet.act_zero (x : Jet ℝ) : x.act (0 : Jet E) = 0 := by
  ext <;> simp [act, secondJetProd]

lemma Jet.surjective_act [FiniteDimensional ℝ E] (x : Jet ℝ) (h : x.1 ≠ 0) :
    Surjective (fun y : Jet E => x.act y) := by
  let F : Jet E →ₗ[ℝ] Jet E :=
    { toFun := fun y => x.act y
      map_add' := by intros; ext <;> simp [act,secondJetProd,smul_add] <;> abel
      map_smul' := by intros; ext <;> simp [act,secondJetProd,smul_add] <;> module }
  change Surjective F
  apply LinearMap.injective_iff_surjective.mp
  rw [←LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨a, b, c, d, e⟩ w
  simp [act, F, secondJetProd, h] at w
  obtain ⟨rfl, w⟩ := w
  simp [h] at w
  obtain ⟨rfl, rfl, w⟩ := w
  simp [h] at w
  obtain ⟨rfl, w⟩ := w
  simp [h] at w
  cases w; rfl

lemma jet_mul {g : TransversePlane→ℝ} (x : Sm h w) (y : Sm g w) :
    jet (fun v => h v * g v) w = (jet h w).act (jet g w) := jet_smul x y

lemma smoothAt_mul {g : TransversePlane→ℝ} (x : Sm h w) (y : Sm g w) :
    Sm (fun v => h v * g v) w := smoothAt_smul x y

lemma jet_fourth_power (x : Sm h w) (e : h w = 0) :
    jet (fun v => h v * h v * (h v * h v)) w = 0 := by
  rw [jet_mul (smoothAt_mul x x) (smoothAt_mul x x), jet_mul x x]
  ext <;> simp [Jet.act, secondJetProd, jet, e]

def Jet.model (x : Jet E) (w : TransversePlane) : TransversePlane→E := fun v =>
  let s := v.1-w.1
  let t := v.2-w.2
  x.1 + s • x.2.1 + t • x.2.2.1 +
    (t*t) • ((1/2 : ℝ) • x.2.2.2.1) + (t*t*t) • ((1/6 : ℝ) • x.2.2.2.2)

lemma jet_centered_linear (L : TransversePlane →L[ℝ] ℝ) :
    jet (fun v => L v - L w) w = (0, L (1, 0), L (0, 1), 0, 0) := by
  have e (q : TransversePlane) : dAlong q (fun v => L v-L w) = fun v => L q := by
    funext;rw [dAlong, fderiv_sub_const, L.fderiv]
  rw [jet, d₁, d₂, e, e]
  rw [show dAlong (0, 1) (fun v : TransversePlane => L (0, 1)) = (fun _ => 0) from by funext; simp [dAlong]]
  simp [dAlong]

lemma Jet.jet_model (x : Jet E) :
    jet (x.model w) w = x := by
  let s := fun v : TransversePlane => v.1-w.1
  let t := fun v : TransversePlane => v.2-w.2
  let f : TransversePlane →E :=
    ((((fun _ => x.1) + (fun v => s v • x.2.1)) + (fun v => t v • x.2.2.1))
    + (fun v => (t v*t v) • ((1/2 : ℝ) • x.2.2.2.1))) + (fun v => (t v*t v*t v) • ((1/6 : ℝ) • x.2.2.2.2))
  have u : Sm s w := Eventually.of_forall fun _ => contDiffAt_fst.sub contDiffAt_const
  have v : Sm t w := Eventually.of_forall fun _ => contDiffAt_snd.sub contDiffAt_const
  have k : jet s w = (0, 1, 0, 0, 0) := jet_centered_linear (.fst ..)
  have l : jet t w = (0, 0, 1, 0, 0) := jet_centered_linear (.snd ..)
  change jet f w = _
  have c (e : E) : Sm (fun _ : TransversePlane => e) w :=
    Eventually.of_forall fun _ => contDiffAt_const
  have a := smoothAt_smul u (c x.2.1)
  have b := smoothAt_smul v (c x.2.2.1)
  have d := smoothAt_smul (smoothAt_mul v v) (c ((1/2 : ℝ) • x.2.2.2.1))
  have e := smoothAt_smul (smoothAt_mul (smoothAt_mul v v) v) (c ((1/6 : ℝ) • x.2.2.2.2))

  rw [jet_add (smoothAt_add (smoothAt_add (smoothAt_add (c _) a) b) d) e,
    jet_add (smoothAt_add (smoothAt_add (c _) a) b) d, jet_add (smoothAt_add (c _) a) b, jet_add (c _) a]
  rw [jet_const, jet_smul_const _ u, jet_smul_const _ v, jet_smul_const _ (smoothAt_mul v v),
    jet_smul_const _ (smoothAt_mul (smoothAt_mul v v) v), jet_mul (smoothAt_mul v v) v, jet_mul v v, k, l]
  ext <;> norm_num [act, secondJetProd, smul_smul]

lemma contDiffAt_dAlong {Θ : Type} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {f : Θ→TransversePlane→E} {θ : Θ} {w : TransversePlane} (h : ContDiffAt ℝ ∞ (uncurry f)
        (θ, w)) :
    ContDiffAt ℝ ∞ (uncurry (fun r => dAlong q (f r))) (θ, w) :=
  (continuous_fiberDeriv (n:=∞) h).clm_apply contDiffAt_const

lemma contDiffAt_jet {Θ : Type} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {f : Θ→TransversePlane→E} {θ : Θ} {w : TransversePlane} (h : ContDiffAt ℝ ∞ (uncurry f)
        (θ, w)) :
    ContDiffAt ℝ ∞ (uncurry (fun r => jet (f r))) (θ, w) :=
  h.prodMk ((contDiffAt_dAlong h).prodMk ((contDiffAt_dAlong h).prodMk
    ((contDiffAt_dAlong (contDiffAt_dAlong h)).prodMk
     (contDiffAt_dAlong (contDiffAt_dAlong (contDiffAt_dAlong h))))))

end

end OAI.Geometry.Skein.TangleMovie.GenericProjection
