import OAI.Geometry.Skein.Projection.RegularTile
import OAI.Geometry.Skein.Projection.Subdivision
import OAI.Geometry.Skein.TangleMovie.FiniteEvents

/-!
At regular times, the horizontal coordinate orders folds and crossings. Vertical and horizontal
subdivisions decompose a movie into elementary tiles with disk components.
-/

namespace OAI.Geometry.Skein.TangleMovie.GenericProjection

noncomputable section
open Projection
open Set Filter Function
open scoped _root_.Topology ContDiff Classical

def timeSlice (W:FramedSurface) (t:ℝ) := {p∈W.support|p.1=t}

abbrev HorizontalCritical (W : FramedSurface) (p : SpaceTime) :=
  (projectedTangent (W.conormal p)).1 = 0

def NondegenerateFold (W : FramedSurface) (p : SpaceTime) :=
  ∃ (c : GenericProjection.SurfaceChart W) (z : TransversePlane), c.Timed ∧ z ∈ c.domain ∧
    c.parametrization z = p ∧
    (d₂ (d₂ c.projection) z).1 ≠ 0

variable {W : FramedSurface} {t : ℝ} {p q : SpaceTime}

/-- A turn with `NondegenerateFold` satisfies the conormal criterion (at smooth points of the diagram). -/
lemma NondegenerateFold.nondegenerate (a : RegularPoint W p) (d : NondegenerateFold W p)
    (x : HorizontalCritical W p) (h : projectedTangent (W.conormal p) ≠ 0) :
      (W.slice p.1).simpleFold p.2 := by
  obtain ⟨f, l, n⟩ := a.exists_smooth_tangent
  let m : Space→ℝ := fun v => (f (p.1, v)).1
  let L := fderiv ℝ (fun p => (f p).1) p
  suffices e : L (sliceTangent (W.conormal p)) ≠ 0 from
    let j := (l.self_of_nhds.fst.differentiableAt (by simp)).hasFDerivAt.comp p.2
      (f := fun v => (p.1, v)) ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))
    ⟨m, j.differentiableAt, (show Tendsto (fun v => (p.1, v)) (𝓝 p.2) (𝓝 p) from
      continuousAt_const.prodMk continuousAt_id |>.tendsto).eventually n|>.mono
        fun _ g k => congrArg Prod.fst (g k).symm,
      ne_of_eq_of_ne (DFunLike.congr_fun (show fderiv ℝ m p.2 = _ from j.fderiv) _) e⟩
  unfold L
  obtain ⟨c, z, t, u, rfl, k⟩ := d
  let a₀ := f ∘ c.parametrization
  let b := d₂ c.projection
  have e : (fun w => (a₀ w).1*(b w).2) =ᶠ[𝓝 z] (fun w => (a₀ w).2*(b w).1) := by
    filter_upwards [c.isOpen_domain.eventually_mem u,
        (c.smooth_parametrization _ u).continuousAt.eventually n] with w uw d
    obtain ⟨_, _, r⟩ := t.projectedTangent_eq_smul uw
    simp only [a₀, comp_apply, ←d (c.mapsTo _ uw), r]
    simp [b];ring

  have da := (l.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.comp z
    ((c.smooth_parametrization _ u).differentiableAt (by simp)).hasFDerivAt
  have db :=
    (smoothAt_dAlong_single (q := (0, 1)) (c.smooth_projection u)).differentiableAt
      (by simp)|>.hasFDerivAt
  have m := DFunLike.congr_fun ((da.fst.mul db.snd).unique
    ((da.snd.mul db.fst).congr_of_eventuallyEq e)) (0, 1)
  obtain ⟨r, g, y⟩ := t.projectedTangent_eq_smul u
  have z1 : (a₀ z).1 = 0 := (congrArg Prod.fst (n.self_of_nhds a.mem).symm).trans x
  have z2 : (a₀ z).2 ≠ 0 := fun d => h ((n.self_of_nhds a.mem).trans (Prod.ext z1 d))
  have z3 : (b z).1 = 0 := by
    have t := (congrArg Prod.fst y.symm).trans x
    simpa [g] using t
  suffices Q : (fderiv ℝ f (c.parametrization z) (d₂ c.parametrization z)).1 ≠ 0 from by
    obtain ⟨_, r, j⟩ := t.tangent_eq_smul u
    rw [(l.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.fst.fderiv, j, map_smul]
    exact smul_ne_zero r Q
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply] at m
  change (a₀ z).1 • ((fderiv ℝ b z (0, 1)).2) + _ =
    (a₀ z).2 • (d₂ b z).1 + (b z).1 • _ at m
  rw [z1, z3, zero_smul, zero_smul, zero_add, add_zero] at m
  exact right_ne_zero_of_mul ((m.trans_ne (smul_ne_zero z2 k)))

lemma SurfaceChart.horizontalCritical_iff {c : GenericProjection.SurfaceChart W} (d : c.Timed) {v}
    (e : v ∈ c.domain) :
    HorizontalCritical W (c.parametrization v) ↔ (d₂ c.projection v).1 = 0 := by
  obtain ⟨r, k, h⟩ := d.projectedTangent_eq_smul e
  simp [HorizontalCritical, h, k]

lemma NondegenerateFold.isolated (d : NondegenerateFold W p) (x : HorizontalCritical W p) :
    ∀ᶠ q in 𝓝 p, q ∈ W.support→q.1 = p.1→HorizontalCritical W q→q = p := by
  obtain ⟨c, ⟨t, u⟩, m, e, rfl, k⟩ := d
  let f := fun y : TransversePlane => (y.1, (d₂ c.projection y).1)
  have g : ContDiffAt ℝ ∞ (fun y => (d₂ c.projection y).1) (t, u) :=
    (smoothAt_dAlong_single (c.smooth_projection e)).fst
  have j : Injective (fderiv ℝ f (t, u)) := by
    apply injective_of_det_ne_zero
    rw [(hasFDerivAt_fst.prodMk
      ((smoothAt_dAlong_single (q:=(0,1)) (c.smooth_projection e)).differentiableAt (by simp)).hasFDerivAt.fst).fderiv]
    simpa [det, dAlong, d₂] using k
  apply c.eventually_of_chart e
  exact (isolated_fiber (contDiffAt_fst.prodMk g) j).mono fun w y h r i =>
    congrArg c.parametrization (y (Prod.ext ((m _ h).symm.trans (r.trans (m _ e)))
      (((c.horizontalCritical_iff m h).mp i).trans ((c.horizontalCritical_iff m e).mp x).symm)))

lemma countable_folds (h:{p∈timeSlice W t| HorizontalCritical W p ∧ ¬ NondegenerateFold W p}.Countable):
    {p∈timeSlice W t| HorizontalCritical W p}.Countable:=by
  have s : {p∈timeSlice W t| HorizontalCritical W p ∧ NondegenerateFold W p}.Countable:=
    countable_of_isolated fun _ x => (x.2.2.isolated x.2.1).mono fun _ u y =>
      u y.1.1 (y.1.2.trans x.1.2.symm) y.2.1
  exact (s.union h).mono fun p e => if u : NondegenerateFold W p then .inl ⟨e.1, e.2, u⟩ else .inr
    ⟨e.1, e.2, u⟩

lemma SurfaceChart.cross_isolated {c d : GenericProjection.SurfaceChart W}
    {x y : TransversePlane} (i : c.Timed) (j : d.Timed)
    (u : x ∈ c.domain) (v : y ∈ d.domain)
    (m : Coincide (c.parametrization x) (d.parametrization y)) (h:¬ Tangent W (c.parametrization x)
        (d.parametrization y)) :
    ∀ᶠ p in 𝓝 (c.parametrization x, d.parametrization y), p.1 ∈ W.support→p.2 ∈ W.support→p.1.1 =
      (c.parametrization x).1→p.2.1 = (d.parametrization y).1→
      Coincide p.1 p.2→p = (c.parametrization x, d.parametrization y) := by
  let E := fun z : TransversePlane => c.projection (x.1, z.1) - d.projection (y.1, z.2)
  have e : Injective (fderiv ℝ E (x.2, y.2)) := by
    apply injective_of_det_ne_zero
    rw [show fderiv ℝ E (x.2, y.2) = _ from
      ((((c.smooth_projection u).differentiableAt (by simp)).hasFDerivAt.comp (x.2, y.2)
         (f := fun z => (x.1, z.1))
         ((hasFDerivAt_const _ _).prodMk hasFDerivAt_fst)).sub
       (((d.smooth_projection v).differentiableAt (by simp)).hasFDerivAt.comp (x.2, y.2)
         (f := fun z => (y.1, z.2))
         ((hasFDerivAt_const _ _).prodMk hasFDerivAt_snd))).fderiv]
    have s := (SurfaceChart.tangent_iff i j u v).not.mp h
    simp
    rw [show ((0, 0) : TransversePlane) = 0 from rfl, map_zero, map_zero, sub_zero, zero_sub,
        ←neg_one_smul ℝ, det_smul_right]
    exact mul_ne_zero (by simp) s
  apply c.eventually_of_charts d _ u v
  have f : ContDiffAt ℝ ∞ E (x.2, y.2) :=
    ((c.smooth_projection u).comp (x.2, y.2) (f := fun z : TransversePlane => (x.1, z.1))
       (contDiffAt_const.prodMk contDiffAt_fst)).sub
      ((d.smooth_projection v).comp (x.2, y.2) (f := fun z : TransversePlane => (y.1, z.2))
       (contDiffAt_const.prodMk contDiffAt_snd))
  filter_upwards [(continuousAt_fst.snd.prodMk continuousAt_snd.snd (x := (x, y))).eventually
    (isolated_fiber f e)] with z k u₁ u₂ m₁ m₂ h
  have a := (i _ u₁).symm.trans (m₁.trans (i _ u))
  have b := (j _ u₂).symm.trans (m₂.trans (j _ v))
  have w : c.projection z.1 = d.projection z.2 := congrArg Prod.snd h.2
  have q : c.projection x = d.projection y := congrArg Prod.snd m.2
  specialize k (by simp [E, ←a, ←b, w];simp [a, b, q])
  exact congrArg (fun z : TransversePlane × TransversePlane => (c.parametrization z.1,
        d.parametrization z.2))
     (show z = (x, y) from Prod.ext (Prod.ext a (Prod.mk.inj k).1) (Prod.ext b (Prod.mk.inj k).2))

lemma RegularPoint.exists_timed_chart (a : RegularPoint W p) (i:¬ TimeCritical (W.conormal p)) :
    ∃ (c : GenericProjection.SurfaceChart W) (v : TransversePlane), c.Timed ∧ v ∈ c.domain ∧
      c.parametrization v = p := by
  obtain ⟨s, w⟩ := exists_timed_projection a.rank i
  obtain ⟨c, e, y, k⟩ := a.exists_chart w
  exact ⟨c, _, fun x d => congrArg Prod.fst (show (dt.prod s) (c.parametrization x) = x from
       k ▸ c.left_inv _ d), e, y⟩

lemma not_timeCritical_of_not_tangent (h:¬ Tangent W p q) : ¬ TimeCritical (W.conormal p) :=
  fun e => h (by rw [Tangent, projectedTangent, sliceTangent_eq_zero e, map_zero, det_zero_left])

lemma countable_crossings (a : ∀p ∈ timeSlice W t, RegularPoint W p) :
    {z:SpaceTime×SpaceTime | z.1∈timeSlice W t ∧ z.2∈timeSlice W t ∧ Coincide z.1 z.2 ∧ ¬ Tangent W z.1 z.2}.Countable := by
  apply countable_of_isolated
  rintro ⟨p, q⟩ ⟨x, y, h, v⟩
  change ¬ Tangent W p q at v
  obtain ⟨c, u, s, m, i⟩ := (a _ x).exists_timed_chart (not_timeCritical_of_not_tangent v)
  obtain ⟨d, w, r, n, j⟩ :=
    (a _ y).exists_timed_chart (not_timeCritical_of_not_tangent (q := p) fun e => v e.symm)
  dsimp at i j;subst p;subst q
  exact (SurfaceChart.cross_isolated s r m n h v).mono fun _ d e =>
    d e.1.1 e.2.1.1 (e.1.2.trans x.2.symm) (e.2.1.2.trans y.2.symm) e.2.2.1

lemma frequently_outside_countable {K : Set ℝ} (h : K.Countable) (x : ℝ) :
    ∃ᶠ y in 𝓝[>] x, y ∉ K := by
  intro t
  have u : (𝓝[>] x).Eventually (· ∈ K) := t.mono fun _ d => of_not_not d
  obtain ⟨v, w, p⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp u
  have : (Ioo x v).Countable := h.mono p
  rw [←Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Ioo_real w] at this
  exact Cardinal.aleph0_lt_continuum.not_ge this

lemma visible_of_generic {f : SurfaceFrame} (e : TimeCritical f → Transverse f planeProjection) :
    Visible f := by
  by_cases h : TimeCritical f
  · apply visible
    intro z
    exact one_ne_zero (congrArg dz (e h _ z.1 (show planeProjection (0, e₃) = 0 from rfl)))
  obtain ⟨w, y⟩ := not_forall.mp h
  exact ⟨_, (Classical.not_imp.mp y).1, fun e => (Classical.not_imp.mp y).2 (congrArg Prod.fst e)⟩

lemma GenericEvents.countable_singularities {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]
    [FiniteDimensional ℝ J]
    {σ : J→FramedSurface} {q : J} (h : GenericEvents (σ q) (timeSlice (σ q) t))
      (s : RegularSlice σ q t)
    (d:{p∈timeSlice (σ q) t| HorizontalCritical (σ q) p ∧ ¬ NondegenerateFold (σ q) p}.Countable) :
    (σ q).projectableSlice t := by
  let W := σ q
  intro l r
  refine ⟨fun x _=> ?_,fun x _=>s.countable_fiber <|
    ((countable_folds d).image (fun v=>v.2.2)).mono fun v h=> show v∈ (fun y:SpaceTime=>y.2.2) '' {p∈timeSlice W t|HorizontalCritical W p} from
      ⟨(t, x, v), ⟨⟨h.1, rfl⟩, h.2⟩, rfl⟩, fun x _ v i => visible_of_generic
        fun e => (h.morse _ ⟨i, rfl⟩ e).1⟩
  have a : ∀p ∈ timeSlice W t, RegularPoint W p :=
    fun p h => regularPoint (h.2.symm ▸ s) (show p ∈ W.support from h.1)

  have c : IsCompact (timeSlice W t) := by
    convert s.upperCompact.compact.image (f := fun v => (t, v)) (continuous_const.prodMk continuous_id)
    ext ⟨u, v⟩
    simp [timeSlice, W, framedSlices, FramedSurface.slice];grind
  refine (frequently_outside_countable ((((countable_crossings a).union
      (h.finite_tangencies a c).countable).image
       (fun z => dx z.1)).union ((countable_folds d).image dx)) x).mono fun y z => ?_
  let u := (W.slice t)
  have reg : u.transverse y := fun v m h => z (.inr ⟨(t, y, v), ⟨⟨m, rfl⟩, h⟩, rfl⟩)
  have clean : u.separated y := by
    intro v m w n e
    by_contra g
    have k : Coincide (t, y, v) (t, y, w) := ⟨fun d => g (congrArg (fun p : SpaceTime => p.2.2) d),
      Prod.ext rfl (Prod.ext rfl e)⟩
    apply z
    refine .inl ⟨((t, y, v), (t, y, w)), ?_, rfl⟩
    by_cases h : Tangent W (t, y, v) (t, y, w)
    exacts [.inr ⟨⟨⟨m, rfl⟩, n, rfl⟩, k, h⟩, .inl ⟨⟨m, rfl⟩, ⟨n, rfl⟩, k, h⟩]
  obtain ⟨_, _, e⟩ :=
    (s.genericFiberAt y (FramedCurve.generic_of_regular _ _ reg clean)).regular_branches reg clean
  exact e.regularFiber

structure GenericSlice (W : FramedSurface) (t : ℝ) : Prop where
  regular (p : SpaceTime) (i : p ∈ timeSlice W t) : projectedTangent (W.conormal p) ≠ 0
  fold (p : SpaceTime) (i : p ∈ timeSlice W t) (x : HorizontalCritical W p) : NondegenerateFold W p
  distinct_fold_values (p : SpaceTime) (i : p ∈ timeSlice W t) (x : HorizontalCritical W p)
      (q : SpaceTime) (j : q ∈ timeSlice W t) (y : HorizontalCritical W q) (e : dx p = dx q) : p = q
  fold_ne_crossing (p : SpaceTime) (i : p ∈ timeSlice W t) (x : HorizontalCritical W p)
      (q : SpaceTime) (j : q ∈ timeSlice W t) (r : SpaceTime) (l : r ∈ timeSlice W t)
      (d : Coincide q r) : dx p ≠ dx q
  transverse (p : SpaceTime) (i : p ∈ timeSlice W t) (q : SpaceTime) (j : q ∈ timeSlice W t) :
    Coincide p q → ¬ Tangent W p q
  distinct_crossings (p : SpaceTime) (i : p ∈ timeSlice W t) (q : SpaceTime) (j : q ∈ timeSlice W t)
      (d : Coincide p q) (r : SpaceTime) (l : r ∈ timeSlice W t) (z : dx r = dx p)
      (s : SpaceTime) (n : s ∈ timeSlice W t) (e : Coincide r s) : r = p ∨ r = q

lemma coincide_of_eq_y {x : ℝ} {u v : TransversePlane} (h : u ≠ v) (e : u.1 = v.1) :
    Coincide (t, x, u) (t, x, v) :=
  ⟨fun q => h (congrArg (fun z : SpaceTime => z.2.2) q), Prod.ext rfl (Prod.ext rfl e)⟩

lemma tangent_iff_slope {x : ℝ} {u v : TransversePlane}
    (i : vx ((W.slice t).conormal (x, u)) ≠ 0) (j : vx ((W.slice t).conormal (x, v)) ≠ 0) :
    Tangent W (t, x, u) (t, x, v) ↔
      (W.slice t).slope (x, u) = (W.slice t).slope (x, v) := by
  rw [FramedCurve.slope, FramedCurve.slope, div_eq_div_iff i j]
  dsimp only [Tangent]
  rw [det, sub_eq_zero, eq_comm, mul_comm (projectedTangent _).1]
  rfl

lemma GenericSlice.regular_slice (h : GenericSlice W t) (a : ∀p ∈ timeSlice W t, RegularPoint W p) :
    W.genericSlice t := by
  intro x
  let val := fun u : TransversePlane => (t, x, u)
  have p(u : TransversePlane)(e : u ∈ (W.slice t).fiber x) : val u ∈ timeSlice W t := ⟨e, rfl⟩
  constructor
  · intro u i g
    have d := p u i
    refine ⟨fun k => h.regular _ d (Prod.ext g k),
      (h.fold _ d g).nondegenerate (a _ d) g (h.regular _ d), ?_, ?_⟩
    · exact fun v j b t => b (congrArg (fun p : SpaceTime => p.2.2)
        (h.distinct_fold_values _ (p v j) t _ d g rfl))
    intro v e w f d'
    exact by_contra fun r => h.fold_ne_crossing _ d g _ (p v e) _ (p w f)
      (coincide_of_eq_y r d') rfl
  rintro v w i j k g
  have d : Coincide (val v) (val w) := coincide_of_eq_y k g
  constructor
  · exact (tangent_iff_slope
      (fun e => h.fold_ne_crossing _ (p _ i) e _ (p _ i) _ (p _ j) d rfl)
      (fun e => h.fold_ne_crossing _ (p _ j) e _ (p _ i) _ (p _ j) d rfl)).not.mp
        (h.transverse _ (p _ i) _ (p _ j) d)
  intro u e m n y f r z
  exact (h.distinct_crossings _ (p _ i) _ (p _ j) d _ (p _ e) rfl _ (p _ f)
    (coincide_of_eq_y r.symm z.symm)).elim
    (fun d => m (congrArg (fun p : SpaceTime => p.2.2) d))
    (fun d => n (congrArg (fun p : SpaceTime => p.2.2) d))

lemma projectedTangent_ne_zero (h : W.genericSlice t) (i : p ∈ timeSlice W t) :
    projectedTangent (W.conormal p) ≠ 0 := by
  rcases p with ⟨x, y, z⟩; obtain ⟨m, rfl⟩ := i
  exact fun e => (h _|>.fold z m (congrArg Prod.fst e)).1 (congrArg Prod.snd e)

lemma Coincide.coordinates (t : Coincide p q) :
    q = (p.1, p.2.1, q.2.2) ∧ p.2.2 ≠ q.2.2 ∧ p.2.2.1 = q.2.2.1 := by
  rcases Prod.ext_iff.mp t.2 with ⟨x, y⟩
  have z : q = (p.1, p.2.1, q.2.2) := Prod.ext x.symm (Prod.ext (show q.2.1 = p.2.1 from by have := congrArg Prod.fst y.symm;exact this) rfl)
  exact ⟨z, fun u => t.1 ((congrArg (fun w : TransversePlane => (p.1, p.2.1, w)) u).trans z.symm),
   congrArg Prod.snd y⟩

lemma not_horizontalCritical (h : W.genericSlice t) (i : p ∈ timeSlice W t) (j : q ∈ timeSlice W t)
    (d : Coincide p q) :
    ¬HorizontalCritical W p := by
  intro w
  have g : q.2.2 ∈ (W.slice p.1).fiber p.2.1 :=
    show (p.1, p.2.1, q.2.2) ∈ W.support from d.coordinates.1 ▸ j.1
  exact d.coordinates.2.1 ((((show W.genericSlice p.1 from i.2.symm ▸ h) _).fold _ i.1 w).2.2.2 i.1
      g d.coordinates.2.2)

lemma not_tangent (h : W.genericSlice t) (i : p ∈ timeSlice W t) (j : q ∈ timeSlice W t)
    (d : Coincide p q) :
    ¬Tangent W p q := by
  have v := not_horizontalCritical h i j d
  have w := not_horizontalCritical h j i d.symm
  have u := j.1
  rw [d.coordinates.1] at w u ⊢
  change ¬ Tangent W (p.1, p.2.1, p.2.2) _
  refine (tangent_iff_slope v w).not.mpr ?_
  exact (((show W.genericSlice p.1 from i.2.symm ▸ h) _).crossing _ _ i.1 u d.coordinates.2.1
      d.coordinates.2.2).1

lemma no_triple {r : SpaceTime} (h : W.genericSlice t) (i : p ∈ timeSlice W t)
    (j : q ∈ timeSlice W t)
    (l : r ∈ timeSlice W t) (d : Coincide p q) (e : Coincide p r) :
    q = r := by
  by_contra y
  have u := j.1; have m := l.1
  rw [d.coordinates.1] at u y; rw [e.coordinates.1] at m y
  exact (((show W.genericSlice p.1 from i.2.symm ▸ h) _).crossing _ _ i.1 u d.coordinates.2.1
      d.coordinates.2.2).2
     _ m e.coordinates.2.1.symm (fun h => y (by rw [h])) _ i.1 e.coordinates.2.1 e.coordinates.2.2

lemma genericEvents_of_regular (h : W.genericSlice t) : GenericEvents W (timeSlice W t) where
  morse p e u := (projectedTangent_ne_zero h e (by rw [projectedTangent, sliceTangent_eq_zero u, map_zero])).elim
  cusp _ e u := (projectedTangent_ne_zero h e u).elim
  immersed_at_crossing _ e _ _ _ := projectedTangent_ne_zero h e
  tangency _ e _ f d u := (not_tangent h e f d u).elim
  triple _ e _ f _ g v w j := (j (no_triple h e f g v w)).elim
  no_quadruple _ e _ f _ g v w j := (j (no_triple h e f g v w)).elim

lemma Coincide.time_eq (h : Coincide p q) : p.1 = q.1 := by
  have := congrArg Prod.fst h.2;exact this

lemma GenericEvents.of_slices {a b : ℝ} (c : ∀t ∈ Icc a b, GenericEvents W (timeSlice W t)) :
    GenericEvents W (W.slab a b) where
  morse v w := (c v.1 w.1).morse _ ⟨w.2, rfl⟩
  cusp v w := (c v.1 w.1).cusp _ ⟨w.2, rfl⟩
  immersed_at_crossing v w x u h := (c v.1 w.1).immersed_at_crossing _ ⟨w.2, rfl⟩ x ⟨u.2, h.symm.time_eq⟩ h
  tangency v w x u h := (c v.1 w.1).tangency _ ⟨w.2, rfl⟩ x ⟨u.2, h.symm.time_eq⟩ h
  triple v w x u y j h i := (c v.1 w.1).triple _ ⟨w.2, rfl⟩ x ⟨u.2, h.symm.time_eq⟩
    y ⟨j.2, i.symm.time_eq⟩ h i
  no_quadruple v w x u y j h i l z m f := (c v.1 w.1).no_quadruple _ ⟨w.2, rfl⟩ x ⟨u.2, h.symm.time_eq⟩
    y ⟨j.2, i.symm.time_eq⟩ h i l z ⟨m.2, f.symm.time_eq⟩ f

end

end OAI.Geometry.Skein.TangleMovie.GenericProjection

namespace OAI.Geometry.Skein.TangleMovie.GenericProjection

noncomputable section
open Projection
open Set Filter Function
open scoped _root_.Topology ContDiff Classical

open OAI.Topology.AlexanderSpanier Metric
variable {K H : Set TransversePlane}

structure BoundedGap (K H : Set TransversePlane) : Prop where
  nonempty : H.Nonempty
  compact : IsCompact H
  disjoint_interior : H ⊆ (interior K)ᶜ
  relatively_open (x : TransversePlane) (h : x ∈ H) : ∀ᶠ y in 𝓝 x, y ∉ interior K → y ∈ H

lemma BoundedGap.frontier_subset (h : BoundedGap K H) :
    frontier H ⊆ frontier K := by
  intro x hx; rw [frontier]; rw [h.compact.isClosed.frontier_eq] at hx
  refine ⟨?_, h.disjoint_interior hx.1⟩
  by_contra i
  exact hx.2 <| mem_interior_iff_mem_nhds.mpr <|
    ((h.relatively_open x hx.1).and (isClosed_closure.isOpen_compl.eventually_mem i)).mono fun _ w =>
      w.1 (fun z => w.2 (subset_closure (interior_subset z)))

lemma b0_eq_frontier (c : IsCompact K) (f : FiniteBelow (frontier K) 2)
    (clear : ∀H, ¬BoundedGap K H) : b0 K = b0 (frontier K) := by
  obtain ⟨r, p, q⟩ := c.isBounded.subset_ball_lt 0 0
  let D : Set TransversePlane := closedBall 0 r
  have d : IsCompact D := isCompact_closedBall ..
  have a : EulerBound D 1 1 :=
    EulerBound.convex d (convex_closedBall ..) ⟨_, mem_closedBall_self p.le⟩
  let E := D ∩ (interior K)ᶜ
  have l : sphere 0 r ⊆ E := fun _ e => ⟨sphere_subset_closedBall e,
    fun u => (q (interior_subset u)).ne e⟩
  have w : IsCompact E := d.inter_right isOpen_interior.isClosed_compl
  have u : K∪E = D := le_antisymm
    (union_subset (q.trans ball_subset_closedBall) inter_subset_left)
    fun x h => (em (x ∈ interior K)).elim (fun i => .inl (interior_subset i)) (fun i => .inr ⟨h, i⟩)
  have i : K∩E = frontier K := by
    rw [c.isClosed.frontier_eq]
    exact le_antisymm (fun _ h => ⟨h.1, h.2.2⟩) fun _ h => ⟨h.1, ball_subset_closedBall (q h.1),
        h.2⟩

  have s : IsConnected (sphere (0 : TransversePlane) r) :=
    isConnected_sphere (by norm_num [TransversePlane]) _ p.le
  obtain ⟨x, hx⟩ := s.1
  let xE : E := ⟨x, l hx⟩
  let := isCompact_iff_compactSpace.mp w
  have one : b0 E = 1 := by
    refine b0_of_constant_bool xE ?_ (finiteBelow_of_union c w
      (show FiniteBelow ↑(K ∪ E:Set TransversePlane) 2 from u.symm ▸ a.finiteBelow.mono (by decide)) (i.symm ▸ f)).2.finiteCohomology
    intro v cont y
    have := isConnected_iff_connectedSpace.mp s
    let U := v ⁻¹' ({v xE}ᶜ)
    let H := Subtype.val '' U
    by_contra z
    apply clear H
    obtain ⟨V, o, e⟩ := isOpen_induced_iff.mp ((isOpen_discrete _).preimage cont : IsOpen U)
    refine ⟨⟨_, y, z, rfl⟩, ((isClosed_discrete _).preimage cont : IsClosed U).isCompact.image
       continuous_subtype_val, ?_, ?_⟩
    · rintro _ ⟨p, i, rfl⟩;exact p.prop.2
    rintro _ ⟨m, j, rfl⟩
    have g := fun z => isPreconnected_univ.constant
      (cont.comp (continuous_subtype_val.subtype_mk
        (fun x : sphere (0 : TransversePlane) r => l x.prop))).continuousOn (y := ⟨x, hx⟩) (x := z)
    have n : m.val ∈ ball (0 : TransversePlane) r :=
      lt_of_le_of_ne m.prop.1 fun i => j (g ⟨m.val, i⟩ trivial trivial)
    filter_upwards [o.eventually_mem (show m ∈ Subtype.val ⁻¹' V from e.symm ▸ j),
        isOpen_ball.eventually_mem n] with q vh h b
    let t : E := ⟨q, ball_subset_closedBall h, b⟩
    exact ⟨t, (show t ∈ v ⁻¹' {v xE}ᶜ from e ▸ (show t ∈ Subtype.val ⁻¹' V from vh)), rfl⟩
  have g := b0_add_of_finiteBelow c w (u.symm ▸ a.finiteBelow) (i.symm ▸ f)
  rw [one, u, i] at g
  have h := (euler_eq_betti_zero a.finiteBelow).symm.trans a.euler_eq
  omega

lemma BoundedGap.exists_horizontal_bounds (h : BoundedGap K H) {x y : ℝ} (i : (x, y) ∈ H) :
    ∃ l r : ℝ, (l, y) ∈ H∩frontier K ∧ (r, y) ∈ H∩frontier K ∧ l ≤ x ∧ x ≤ r := by
  let S : Set TransversePlane := H ∩ {x|x.2=y}
  have s : IsCompact S := h.compact.inter_right (isClosed_eq continuous_snd continuous_const)
  obtain ⟨l, a, l'⟩ := s.exists_isMinOn ⟨(x, y), i, rfl⟩ continuous_fst.continuousOn
  obtain ⟨r, b, r'⟩ := s.exists_isMaxOn ⟨(x, y), i, rfl⟩ continuous_fst.continuousOn
  suffices m : l ∈ frontier H ∧ r ∈ frontier H from
    ⟨l.1, r.1, (by rw [←(show l.2 = y from a.2)];exact ⟨a.1, h.frontier_subset m.1⟩),
      (by rw [←(show r.2 = y from b.2)];exact ⟨b.1, h.frontier_subset m.2⟩),
      l' (a := (x, y)) ⟨i, rfl⟩, r' (a := (x, y)) ⟨i, rfl⟩⟩
  constructor
  · refine ⟨subset_closure a.1, fun d => ?_⟩
    obtain ⟨z, g, e⟩ := ((continuousAt_id.prodMk (continuousAt_const (y := l.2))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Iio l.1)) |>.eventually (isOpen_interior.eventually_mem d) |>.and
      self_mem_nhdsWithin|>.exists)
    exact e.not_ge (l' (a := (z, l.2)) ⟨interior_subset g, a.2⟩)
  · refine ⟨subset_closure b.1, fun d => ?_⟩
    obtain ⟨z, g, e⟩ := ((continuousAt_id.prodMk (continuousAt_const (y := r.2))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi r.1)) |>.eventually (isOpen_interior.eventually_mem d) |>.and
      self_mem_nhdsWithin|>.exists)
    exact e.not_ge (r' (a := (z, r.2)) ⟨interior_subset g, b.2⟩)

end

end OAI.Geometry.Skein.TangleMovie.GenericProjection

/-!
## A precise geometric movie presentation

Each basic piece is a generic, small, classical patch.
-/

namespace OAI.Geometry.Skein.TangleMovie.GenericProjection

noncomputable section
open Projection
open Set Filter Function
open scoped _root_.Topology ContDiff Classical

open OAI.Topology.AlexanderSpanier Lee.Diagram
open Projection.RectangleMap

structure ElementaryTile {A B : OrientedBoundary} {u v : Word A B} (e : RegularTile A B u v) :
    Prop where
  diagram : Elementary e.box.W e.box.a e.box.b e.box.l e.box.r
  regular_ends : e.box.W.genericOn e.box.a e.box.l e.box.r ∧ e.box.W.genericOn e.box.b e.box.l e.box.r
  disks : b0 e.support = b0 e.border

def SeparatedMorse (W : FramedSurface) (K : Set SpaceTime) :=
  ∀ p ∈ K, TimeCritical (W.conormal p)→InjOn projectedEvent K

inductive Subdivision : FramedSurface→ℝ→ℝ→ℝ→ℝ→Type where
  | tile {A B:OrientedBoundary} {u v:Word A B} (e:RegularTile A B u v) (x:ElementaryTile e):
      Subdivision e.box.W e.box.a e.box.b e.box.l e.box.r
  | vertical {W:FramedSurface} {a b t l r:ℝ} (i:Subdivision W a t l r) (j:Subdivision W t b l r):
      Subdivision W a b l r
  | horizontal {W:FramedSurface} {a b x l r:ℝ} (i:Subdivision W a b l x) (j:Subdivision W a b x r):
      Subdivision W a b l r

variable {W : FramedSurface} {a b l r : ℝ}

def Subdivision.Tight : Subdivision W a b l r → Prop :=
  Subdivision.rec
    (motive := fun _ _ _ _ _ _ => Prop)
    (fun e _ => SeparatedMorse e.box.W e.support)
    (fun _ _ => And)
    (fun _ _ => And)

abbrev HasTightSubdivision (W : FramedSurface) (a b l r : ℝ) := ∃ x : Subdivision W a b l r, x.Tight

lemma HasTightSubdivision.vertical {t : ℝ}
    (h : HasTightSubdivision W a t l r) (k : HasTightSubdivision W t b l r) :
      HasTightSubdivision W a b l r := by
  obtain ⟨i, t⟩ := h
  obtain ⟨j, u⟩ := k
  exact ⟨i.vertical j, show i.Tight ∧ j.Tight from ⟨t, u⟩⟩

lemma HasTightSubdivision.horizontal {x : ℝ}
    (h : HasTightSubdivision W a b l x) (k : HasTightSubdivision W a b x r) :
      HasTightSubdivision W a b l r := by
  obtain ⟨i, t⟩ := h
  obtain ⟨j, u⟩ := k
  exact ⟨i.horizontal j, show i.Tight ∧ j.Tight from ⟨t, u⟩⟩

end

end OAI.Geometry.Skein.TangleMovie.GenericProjection
