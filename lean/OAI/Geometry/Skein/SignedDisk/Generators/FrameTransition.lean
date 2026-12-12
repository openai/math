import OAI.Geometry.Skein.SignedDisk.Generators.Projection

/-!
The conormal transition on coincident sheets varies smoothly and permits interpolation of compatible
blackboard framings.
-/

namespace OAI.Geometry.Skein.SignedDisk.Generators

noncomputable section

set_option maxRecDepth 2000

open Projection
open Lee.Diagram (OrientedBoundary Word Position Step)
open Function Set Filter
open scoped Classical _root_.Topology ContDiff

open MovieMap

variable {E J : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup J] [NormedSpace ℝ J]
variable {u v : J → ConormalField E} {i : J} {x : E}

abbrev FrameEnd := TransversePlane →L[ℝ] TransversePlane

lemma frameEnd_inj {a : FrameEnd} : a.det ≠ 0 ↔ Injective a := by
  change a.toLinearMap.det ≠ 0 ↔ Injective a.toLinearMap
  rw [Ne, LinearMap.det_eq_zero_iff_ker_ne_bot, not_ne_iff, LinearMap.ker_eq_bot]

lemma frameEnd_surj {a : FrameEnd} : a.det ≠ 0 ↔ Surjective a :=
  frameEnd_inj.trans a.toLinearMap.injective_iff_surjective

lemma frameEnd_inverse_smooth {a : FrameEnd} (h : a.det ≠ 0) :
    ContDiffAt ℝ ∞ ContinuousLinearMap.inverse a ∧ ∀ x, a (a.inverse x) = x := by
  let e : TransversePlane ≃L[ℝ] TransversePlane :=
    (LinearEquiv.ofBijective a.toLinearMap
      ⟨frameEnd_inj.mp h, frameEnd_surj.mp h⟩).toContinuousLinearEquiv
  refine ⟨contDiffAt_map_inverse e, fun x => ?_⟩
  change e ((e : FrameEnd).inverse x) = x
  rw [ContinuousLinearMap.inverse_equiv]
  exact e.apply_symm_apply _

lemma comp_mark {a : FrameEnd} (h : a.det ≠ 0) (s : E →L[ℝ] TransversePlane) :

    a ∘L s ≠ 0 ↔ s ≠ 0 := by
  refine not_congr ⟨fun t => ContinuousLinearMap.ext fun x => ?_, fun t => by simp [t]⟩
  apply frameEnd_inj.mp h
  simpa using DFunLike.congr_fun t x

lemma local_post (h : RegularAt u i x) {f : J × E → FrameEnd}
    (d : ∀ᶠ z in 𝓝 (i, x), ContDiffAt ℝ ∞ f z)
    (n : (f (i, x)).det ≠ 0)
    (e : ∀ᶠ z in 𝓝 (i, x), v z.1 z.2 = f z ∘L u z.1 z.2) :
    RegularAt v i x := by
  have p : ∀ᶠ z in 𝓝 (i, x), (f z).det ≠ 0 :=
    (ContinuousLinearMap.continuous_det.continuousAt.comp
      d.self_of_nhds.continuousAt).eventually (isOpen_ne_fun
        continuous_id continuous_const |>.mem_nhds n)
  have m : ∀ᶠ z in 𝓝 (i, x), z.2 ∈ MovieMap.support (v z.1) ↔ z.2 ∈ MovieMap.support (u z.1) := by
    filter_upwards [p, e] with z a b
    rw [MovieMap.mem_support, b]
    exact comp_mark a _
  refine ⟨fun k => ?_, fun k => ?_, fun k => ?_⟩
  · filter_upwards [m, h.away (mt m.self_of_nhds.mpr k)] with z a b using mt a.mp b
  · change Surjective (v i x)
    rw [e.self_of_nhds]
    exact (frameEnd_surj.mp n).comp (RegularAt.rank h (m.self_of_nhds.mp k))
  obtain ⟨g, c, u₀, jet⟩ := h.form (m.self_of_nhds.mp k)

  refine ⟨fun z => f z (g z), ?_, ?_, ?_⟩
  · filter_upwards [d, c] with z a b using a.clm_apply b
  · filter_upwards [m, p, u₀] with z a b t
    exact (a.trans t).trans
      (by simpa using (frameEnd_inj.mp b).eq_iff (a := g z) (b := 0) |>.symm)
  · filter_upwards [d, c, m, u₀, jet, e] with ⟨j, y⟩ a b r s t q k
    have l :=
      ((a.comp y (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
        (by simp)).hasFDerivAt.clm_apply
        ((b.comp y (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
          (by simp)).hasFDerivAt
    have g0 : g (j, y) = 0 := s.mp (r.mp k)
    refine l.fderiv.trans ?_
    simp only [Function.comp_apply, g0, map_zero, add_zero]
    exact (congrArg _ (t (r.mp k))).trans q.symm

def frameChange (s t : E →L[ℝ] TransversePlane) : FrameEnd :=
  Classical.epsilon fun a => t = a ∘L s

lemma frameChange_eq {s t : E →L[ℝ] TransversePlane} (h : Surjective s) {a : FrameEnd}
    (k : t = a ∘L s) : frameChange s t = a := by
  have j : t = frameChange s t ∘L s := Classical.epsilon_spec (p := fun b => t = b ∘L s) ⟨_, k⟩
  apply ContinuousLinearMap.ext
  rintro x
  obtain ⟨y, rfl⟩ := h x
  exact DFunLike.congr_fun (j.symm.trans k) y

lemma frameChange_self {s : E →L[ℝ] TransversePlane} (h : Surjective s) :
    frameChange s s = ContinuousLinearMap.id ℝ TransversePlane :=
  frameChange_eq h rfl

lemma frameChange_post (h : RegularAt u i x) (k : RegularAt v i x)
    (m : ∀ᶠ y in 𝓝 x, y ∈ MovieMap.support (u i) ↔ y ∈ MovieMap.support (v i)) (w : x ∈ MovieMap.support (u i)) :
    v i x = frameChange (u i x) (v i x) ∘L u i x ∧
      (frameChange (u i x) (v i x)).det ≠ 0 := by
  have e := m.self_of_nhds.mp w
  have ur := RegularAt.rank h w
  obtain ⟨R, r⟩ := juxtaposed_surj ur
  have j : v i x = v i x ∘L R ∘L u i x := by
    ext1 y
    have t := (RegularAt.normal h w).congr m |>.kernel (RegularAt.normal k e) e ur
      (w := y - R (u i x y)) (by rw [map_sub, r, sub_self])
    rw [map_sub, sub_eq_zero] at t
    exact t
  have j' : v i x = (v i x ∘L R) ∘L u i x := j
  rw [frameChange_eq ur j']
  refine ⟨j', frameEnd_surj.mpr (fun y => ?_)⟩
  obtain ⟨a, rfl⟩ := RegularAt.rank k e y
  exact ⟨u i x a, DFunLike.congr_fun j.symm a⟩

lemma local_smooth (h : RegularAt u i x) (m : x ∈ MovieMap.support (u i)) :
    ∃ f : J × E → E →L[ℝ] TransversePlane, ∀ᶠ z in 𝓝 (i, x),
      ContDiffAt ℝ ∞ f z ∧ (z.2 ∈ MovieMap.support (u z.1) → f z = u z.1 z.2) := by

  obtain ⟨g, c, _, jet⟩ := h.form m
  refine ⟨fun z => (fderiv ℝ g z).comp (.inr ℝ J E), ?_⟩
  filter_upwards [c, jet] with ⟨j, y⟩ hz e
  exact ⟨(hz.fderiv_right (by simp)).clm_comp contDiffAt_const,
    fun w => (fiberDeriv_eq (hz.differentiableAt (by simp))).symm.trans (e w)⟩

lemma frameChange_smooth
    (h : ∀ᶠ z in 𝓝 (i, x), RegularAt u z.1 z.2)
    (k : ∀ᶠ z in 𝓝 (i, x), RegularAt v z.1 z.2)
    (m : ∀ᶠ z in 𝓝 (i, x), z.2 ∈ MovieMap.support (u z.1) ↔ z.2 ∈ MovieMap.support (v z.1))
    (w : x ∈ MovieMap.support (u i)) :
    ∃ f : J × E → FrameEnd, ∀ᶠ z in 𝓝 (i, x),
      ContDiffAt ℝ ∞ f z ∧
      (z.2 ∈ MovieMap.support (u z.1) → f z = frameChange (u z.1 z.2) (v z.1 z.2)) := by
  obtain ⟨a, d⟩ := local_smooth h.self_of_nhds w
  obtain ⟨b, e⟩ := local_smooth k.self_of_nhds (m.self_of_nhds.mp w)
  obtain ⟨R, r⟩ := juxtaposed_surj (RegularAt.rank h.self_of_nhds w)
  let g (z) := (a z).comp R
  have c : ContinuousAt (fun z => (g z).det) (i, x) :=
    ContinuousLinearMap.continuous_det.continuousAt.comp
      (d.self_of_nhds.1.continuousAt.clm_comp continuousAt_const)

  have n : ∀ᶠ z in 𝓝 (i, x), (g z).det ≠ 0 :=
    c.eventually_ne (by
      simp only [g, d.self_of_nhds.2 w]
      exact frameEnd_surj.mpr fun y => ⟨y, r y⟩)
  refine ⟨fun z => b z ∘L R ∘L (g z).inverse, ?_⟩
  filter_upwards [h, k, eventually_eventually_nhds.mpr m, d, e, n] with z hz kz mz az bz nz
  have cg : ContDiffAt ℝ ∞ g z := az.1.clm_comp contDiffAt_const
  refine ⟨bz.1.clm_comp (contDiffAt_const.clm_comp ((frameEnd_inverse_smooth nz).1.comp z cg)),
      fun ww => ?_⟩
  have aa := az.2 ww
  have bb := bz.2 (mz.self_of_nhds.mp ww)
  have eq := (frameChange_post hz kz
    ((continuousAt_const.prodMk continuousAt_id).eventually mz) ww).1
  apply ContinuousLinearMap.ext; intro y
  simp only [ContinuousLinearMap.comp_apply]
  rw [bb]
  refine (DFunLike.congr_fun eq _).trans (congrArg (frameChange _ _) ?_)
  -- Rewrite evaluated composition.
  change u z.1 z.2 (R ((g z).inverse y)) = y
  rw [← aa]
  exact (frameEnd_inverse_smooth nz).2 _

end

end OAI.Geometry.Skein.SignedDisk.Generators

namespace OAI.Geometry.Skein.SignedDisk.Generators

noncomputable section

set_option maxRecDepth 2000

open Projection
open Lee.Diagram (OrientedBoundary Word Position Step)
open Function Set Filter
open scoped Classical _root_.Topology ContDiff

open OAI.Algebra.BigradedComplex SignedDisk
open WebSector ResolutionCube MovieMap

variable {A B C : OrientedBoundary}
variable {a b c : BoundaryDegree} {p q : Boundary}

lemma openDisk_subset_square :
    openDisk ⊆ Ioo (-1) 1 ×ˢ Ioo (-1) 1 := by
  rintro ⟨x, y⟩ h
  change x^2+y^2 < 1 at h
  change (-1 < x ∧ x < 1) ∧ -1 < y ∧ y < 1
  constructor <;> constructor <;> nlinarith [sq_nonneg (x-1), sq_nonneg (x+1),
    sq_nonneg (y-1), sq_nonneg (y+1)]

lemma exists_compact_superset_openDisk : ∃ K, IsCompact K ∧ openDisk ⊆ K :=
  ⟨Icc (-1) 1 ×ˢ Icc (-1) 1, isCompact_Icc.prod isCompact_Icc,
    openDisk_subset_square.trans (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)⟩

def taper (p q : Boundary) : Bool → ConormalField TransversePlane
  | false => p.ends.field
  | true => q.ends.field

lemma taper_rod (X : MovieMap.BasedTangle p q) (b : Bool) :
    ∀ᶠ x in endFilter b, IsProductAt X.field x (taper p q b) := by
  filter_upwards [X.tangleFamily.productEnds.rays b] with x h
  have e : restrict X.field (endpt b) = taper p q b := by
    cases b
    exact X.lhs
    exact X.rhs
  rw [← e]
  exact h 0

lemma fold_rod {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]
    {s : J → ConormalField Space} (r : RegularFamily s)
    (w : ∀ i, MapsTo Prod.snd (MovieMap.support (s i)) openDisk)

    (e : ∀ b, ∀ᶠ x in endFilter b, ∀ i, IsProductAt (s i) x (taper p q b)) :
    ∃ X : J → MovieMap.BasedTangle p q, BasedTangle.curve X ∧ ∀ i, (X i).field = s i := by
  obtain ⟨K, k, m⟩ := exists_compact_superset_openDisk
  have h : TangleFamily s := ⟨⟨r, K, k, fun i _ hi => m (w i hi)⟩,
    .of_rays (fun b => refine_orderedSlices _ (e b))⟩
  have l (i) : restrict (s i) (-1) = p.ends.field := (orderedSlices_here (e false) i).eq
  have u (i) : restrict (s i) 1 = q.ends.field := (orderedSlices_here (e true) i).eq
  refine ⟨fun i => ⟨⟨s i, ?_, ?_, ?_⟩, l i, u i, w i⟩, h, fun _ => rfl⟩
  · exact h.comp contDiff_const
  · rw [l]; exact p.ends.edge
  · rw [u]; exact q.ends.edge

/-- Positive real axis. -/
def PositiveHorizontal (v : TransversePlane) := 0 < v.1 ∧ v.2 = 0

lemma PositiveHorizontal.ray {a : FrameEnd} {v} (h : PositiveHorizontal v)
    (k : PositiveHorizontal (a v)) :
    PositiveHorizontal (a (1, 0)) := by
  have e : v = v.1 • ((1,0) : TransversePlane) := by ext <;> simp [h.2]
  rw [e, map_smul] at k
  exact ⟨(mul_pos_iff_of_pos_left h.1).mp k.1,
    (mul_eq_zero.mp k.2).resolve_left h.1.ne'⟩

lemma PositiveHorizontal.det {a : FrameEnd} (h : PositiveHorizontal (a (1, 0))) :
    0 < a.det ↔ 0 < (a (0, 1)).2 := by

  change 0 < a.toLinearMap.det ↔ _
  rw [det_plane]
  change 0 < (a (1, 0)).1 * (a (0, 1)).2 - (a (1, 0)).2 * (a (0, 1)).1 ↔ _
  rw [h.2, zero_mul, sub_zero, mul_pos_iff_of_pos_left h.1]

lemma PositiveHorizontal.mix_run {a : FrameEnd} (h : PositiveHorizontal (a (1, 0))) (k : 0 < a.det)
    (t : ℝ) : 0 < (mix (ContinuousLinearMap.id ℝ TransversePlane) a t).det := by
  have p {x : ℝ} (hx : 0 < x) : 0 < mix 1 x t :=
    lt_of_eq_of_lt (mix_self 0 t).symm (mix_lt zero_lt_one hx t)
  have r : PositiveHorizontal (mix (ContinuousLinearMap.id ℝ TransversePlane) a t (1, 0)) := by
    refine ⟨p h.1, ?_⟩
    change mix 0 (a (1, 0)).2 t = _
    rw [h.2, mix_self]
  exact r.det.mpr (p (h.det.mp k))

section

variable {E J : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup J] [NormedSpace ℝ J]
variable {u v : J → ConormalField E} {i : J} {x : E}

/-- Local interpolation when transition has positive determinant and preserves the positive ray. -/
lemma local_lerp
    (h : ∀ᶠ z in 𝓝 (i, x), RegularAt u z.1 z.2)
    (k : ∀ᶠ z in 𝓝 (i, x), RegularAt v z.1 z.2)
    (m : ∀ᶠ z in 𝓝 (i, x), z.2 ∈ MovieMap.support (u z.1) ↔ z.2 ∈ MovieMap.support (v z.1))

    (a : x ∈ MovieMap.support (u i) →
      PositiveHorizontal (frameChange (u i x) (v i x) (1, 0)) ∧ 0 < (frameChange (u i x) (v i x)).det)
    {t : J × E → ℝ} (d : ∀ᶠ z in 𝓝 (i, x), ContDiffAt ℝ ∞ t z) :
    RegularAt (fun j y => mix (u j y) (v j y) (t (j, y))) i x ∧
      (mix (u i x) (v i x) (t (i, x)) ≠ 0 ↔ u i x ≠ 0) := by
  have hu := h.self_of_nhds
  by_cases r : x ∈ MovieMap.support (u i)
  swap
  · have e : ∀ᶠ z in 𝓝 (i, x), u z.1 z.2 = mix (u z.1 z.2) (v z.1 z.2) (t z) := by
      filter_upwards [hu.away r, m] with z b c
      rw [off_support.mp b, off_support.mp (mt c.mpr b), mix_self]
    exact ⟨RegularAt.congr hu e, by rw [← e.self_of_nhds]⟩
  obtain ⟨f, g⟩ := frameChange_smooth h k m r
  let idQ := ContinuousLinearMap.id ℝ TransversePlane
  let b (z) := mix idQ (f z) (t z)
  have n : (b (i, x)).det ≠ 0 := by
    unfold b
    rw [g.self_of_nhds.2 r]
    exact ((a r).1.mix_run (a r).2 _).ne'

  have e : ∀ᶠ z in 𝓝 (i, x), mix (u z.1 z.2) (v z.1 z.2) (t z) =
      b z ∘L u z.1 z.2 := by
    filter_upwards [h, k, eventually_eventually_nhds.mpr m, g] with z hz kz mz gz
    have j : v z.1 z.2 = f z ∘L u z.1 z.2 := by
      by_cases l : z.2 ∈ MovieMap.support (u z.1)
      · rw [gz.2 l]
        exact (frameChange_post hz kz ((continuousAt_const.prodMk continuousAt_id).eventually mz)
            l).1
      rw [off_support.mp l, off_support.mp (mt mz.self_of_nhds.mpr l)]
      simp
    rw [j]
    rfl
  refine ⟨local_post hu ?_ n e, ?_⟩
  · have : ContDiff ℝ ∞ (fun z : FrameEnd × ℝ => mix idQ z.1 z.2) :=
      smooth_mix contDiff_const contDiff_fst contDiff_snd
    filter_upwards [g, d] with z gz dz
    have hg := this.contDiffAt.comp z (gz.1.prodMk dz)
    exact hg
  · rw [e.self_of_nhds]
    exact comp_mark n _

end

/-- No circles, as detected by colorings. -/
def ColorsDetermined (X : Tangle A B) : Prop :=
  ∀ f g : C(TangleSupport X, Bool), (∀ i, f (leftEndpoint X i) = g (leftEndpoint X i)) →
    (∀ i, f (rightEndpoint X i) = g (rightEndpoint X i)) → f = g

lemma RepresentsColorings.colorsDetermined {X : Tangle A B} {w} (h : RepresentsColorings X w)
    (t : CircleFree w) :
    ColorsDetermined X := by
  obtain ⟨e, l⟩ := h
  intro f g
  obtain ⟨s, rfl⟩ := e.surjective f
  obtain ⟨r, rfl⟩ := e.surjective g
  intro p q
  apply congrArg _
  apply t
  rw [WebSector.aligned_iff, (l s).1, (l s).2, (l r).1, (l r).2]
  exact ⟨congrArg _ (funext p), congrArg _ (funext q)⟩

lemma on_tail {M : ℝ → Prop} (h : ∀ b, ∀ᶠ x in endFilter b, M x)
    {x : ℝ} (t : x ≤ -1 ∨ 1 ≤ x) : M x := by
  rcases t with a|a
  · obtain ⟨d, l, k⟩ := eventually_orderedSlices.mp (h false)
    exact k _ (by change d < -1*x; linarith)
  obtain ⟨d, l, k⟩ := eventually_orderedSlices.mp (h true)
  exact k _ (by change d < 1*x; linarith)

lemma tail_same (X Y : MovieMap.BasedTangle p q) {z : Space} (t : z.1 ≤ -1 ∨ 1 ≤ z.1) :
    X.field z = Y.field z := by
  refine on_tail (M := fun x => X.field (x, z.2) = Y.field (x, z.2)) (fun b => ?_) t
  filter_upwards [taper_rod X b, taper_rod Y b] with x l r
  rw [l, r]

lemma frameChange_pos {X Y : MovieMap.BasedTangle p q}
    (m : MovieMap.support X.field = MovieMap.support Y.field) (h : ColorsDetermined X.toTangle) :
    ∀ x ∈ MovieMap.support X.field, 0 < (frameChange (X.field x) (Y.field x)).det := by
  let r (x) := (frameChange (X.field x) (Y.field x)).det
  let sign (x : TangleSupport X.toTangle) := decide (0 < r x)
  have nz (x : TangleSupport X.toTangle) : r x ≠ 0 :=
    (frameChange_post (X.tangleFamily.regularFamily 0 _) (Y.tangleFamily.regularFamily 0 _)
      (.of_forall fun _ => by rw [m]) x.2.1).2
  have d : Continuous sign := by
    apply continuous_iff_continuousAt.mpr
    intro x

    have c : ContinuousAt (fun z : TangleSupport X.toTangle => r z) x := by
      obtain ⟨f, g⟩ := frameChange_smooth (i := (0 : ℝ)) (x := x.val)
        (.of_forall fun _ => X.tangleFamily.regularFamily _ _)
        (.of_forall fun _ => Y.tangleFamily.regularFamily _ _)
        (.of_forall fun _ => by rw [m]) x.2.1
      have a : ContinuousAt (fun z : TangleSupport X.toTangle => ((0 : ℝ), z.val)) x :=
        continuousAt_const.prodMk continuous_subtype_val.continuousAt
      refine (ContinuousLinearMap.continuous_det.continuousAt.comp
        (g.self_of_nhds.1.continuousAt.comp (f := fun z : TangleSupport X.toTangle => ((0 : ℝ), z.val)) a)).congr_of_eventuallyEq ?_
      filter_upwards [a.eventually g] with z hz using
        congrArg ContinuousLinearMap.det (hz.2 z.2.1).symm
    rcases lt_or_gt_of_ne (nz x) with l|l
    · refine (continuousAt_const (y := false)).congr_of_eventuallyEq ?_
      filter_upwards [c.eventually (gt_mem_nhds l)] with z hz using decide_eq_false
        (not_lt.mpr (le_of_lt hz))
    · refine (continuousAt_const (y := true)).congr_of_eventuallyEq ?_
      filter_upwards [c.eventually (lt_mem_nhds l)] with z hz using decide_eq_true hz
  have tail (x : Space) (m : x ∈ MovieMap.support X.field)
      (t : x.1 ≤ -1 ∨ 1 ≤ x.1) : 0 < r x := by
    have e := tail_same X Y t

    unfold r
    rw [← e, frameChange_self (X.tangleFamily.regularFamily.rank (i := 0) m)]
    change 0 < (@LinearMap.id ℝ TransversePlane _ _ _).det
    rw [LinearMap.det_id]; exact zero_lt_one
  have a : (⟨sign, d⟩ : C(_, Bool)) = .const _ true :=
    h _ _
      (fun i => decide_eq_true (tail _ (leftEndpoint _ i).2.1 (.inl le_rfl)))
      (fun i => decide_eq_true (tail _ (rightEndpoint _ i).2.1 (.inr le_rfl)))
  intro x mx
  by_cases t : x.1 ≤ -1 ∨ 1 ≤ x.1
  · exact tail x mx t
  push Not at t
  exact of_decide_eq_true (p := 0 < r x)
    (DFunLike.congr_fun a ⟨x, mx, t.1.le, t.2.le⟩)

lemma blackboard_link {X Y : MovieMap.BasedTangle p q}
    (l : Generators.Blackboard X.toTangle) (r : Generators.Blackboard Y.toTangle)
    (m : MovieMap.support X.field = MovieMap.support Y.field) (h : ColorsDetermined X.toTangle) :
    Isotopic X Y := by
  let s : ℝ → ConormalField Space := fun t z => mix (X.field z) (Y.field z) t
  have a (t z) : RegularAt s t z ∧ (z ∈ MovieMap.support (s t) ↔ z ∈ MovieMap.support X.field) := by
    refine local_lerp (.of_forall fun _ => X.tangleFamily.regularFamily _ _)
      (.of_forall fun _ => Y.tangleFamily.regularFamily _ _)
      (.of_forall fun _ => by rw [m])
      (fun w => ⟨?_, frameChange_pos m h z w⟩)
      (t := Prod.fst) (.of_forall fun _ => contDiffAt_fst)
    apply PositiveHorizontal.ray (l z w)

    have d :=
      (frameChange_post (X.tangleFamily.regularFamily 0 _) (Y.tangleFamily.regularFamily 0 _)
      (.of_forall fun _ => by rw [m]) w).1
    have g : PositiveHorizontal (Y.field z (0, 0, 1)) := r z (m ▸ w)
    rw [d] at g
    exact g
  have e (b) : ∀ᶠ x in endFilter b, ∀ i, IsProductAt (s i) x (taper p q b) := by
    filter_upwards [taper_rod X b, taper_rod Y b] with x hx hy i v
    dsimp only [s]
    rw [hx, hy, mix_self]
  obtain ⟨Z, c, d⟩ := fold_rod (fun i z => (a i z).1)
    (fun i z m => X.inDisk ((a i z).2.mp m)) e
  have g : Z (-1) = X :=
    BasedTangle.ext ((d _).trans (funext fun _ => mix_left ..))
  have j : Z 1 = Y :=
    BasedTangle.ext ((d _).trans (funext fun _ => mix_right ..))
  exact g ▸ j ▸ Isotopic.curve c (-1) 1

end

end OAI.Geometry.Skein.SignedDisk.Generators

namespace OAI.Geometry.Skein.SignedDisk.Generators

noncomputable section

set_option maxRecDepth 2000

open Projection
open Lee.Diagram (OrientedBoundary Word Position Step)
open Function Set Filter
open scoped Classical _root_.Topology ContDiff

open OAI.Algebra.BigradedComplex SignedDisk
open WebSector ResolutionCube MovieMap

variable {A B C : OrientedBoundary}
variable {a b c : BoundaryDegree} {p q : Boundary}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Sheet from equation. -/
def zeroSetFrame (f : E → TransversePlane) : ConormalField E := fun x =>
  if f x = 0 then fderiv ℝ f x else 0

lemma mark_zeroSetFrame {f : E → TransversePlane} {x : E}
    (h : f x = 0 → Surjective (fderiv ℝ f x)) :
    x ∈ MovieMap.support (zeroSetFrame f) ↔ f x = 0 := by
  rw [MovieMap.mem_support, zeroSetFrame]
  split_ifs with e
  · exact iff_of_true (surj_ne (h e)) e
  · exact iff_of_false (not_not.mpr rfl) e

lemma local_zeroSetFrame {f : E → TransversePlane} {x : E} (i : ℝ)
    (d : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y)
    (h : ∀ᶠ y in 𝓝 x, f y = 0 → Surjective (fderiv ℝ f y)) :
    RegularAt (fun _ => zeroSetFrame f) i x := by
  have m := h.mono (fun _ e => mark_zeroSetFrame e)
  have c : ContinuousAt Prod.snd (i, x) := continuousAt_snd
  refine ⟨fun n => ?_, fun e => ?_, fun _ => ⟨fun z => f z.2, ?_, c.eventually m, ?_⟩⟩
  · have w := d.self_of_nhds.continuousAt.eventually_ne (mt m.self_of_nhds.mpr n)
    filter_upwards [c.eventually w, c.eventually m] with z a b using mt b.mp a
  · change Surjective (zeroSetFrame f x)
    have e' := m.self_of_nhds.mp e
    rw [zeroSetFrame, ite_eq_left e']
    exact h.self_of_nhds e'
  · exact (c.eventually d).mono fun z e => e.comp z contDiffAt_snd
  · exact (c.eventually m).mono fun z e mz =>
      (ite_eq_left (e.mp mz) : zeroSetFrame f z.2 = _).symm

lemma regular_zeroSetFrame {f : E → TransversePlane} (d : ContDiff ℝ ∞ f)
    (h : ∀ y, f y = 0 → Surjective (fderiv ℝ f y)) :
    RegularField (zeroSetFrame f) :=
  fun i _ => local_zeroSetFrame i (.of_forall fun _ => d.contDiffAt) (.of_forall h)

lemma touch_curve {f : E → TransversePlane} {x : E} (d : DifferentiableAt ℝ f x)
    {g : ℝ → E} (p : g 0 = x)
    (g' : E) (hg : HasDerivAt g g' 0)
    {z : TransversePlane} (hz : HasDerivAt (f ∘ g) z 0) :
    fderiv ℝ f x g' = z := by
  subst x
  exact (d.hasFDerivAt.comp_hasDerivAt 0 hg).unique hz

lemma touch_curve' {f : E → TransversePlane} {x : E} (d : DifferentiableAt ℝ f x)
    {g : ℝ → E} (p : g 0 = x) (hg : DifferentiableAt ℝ g 0)
    {z : TransversePlane} (hz : HasDerivAt (f ∘ g) z 0) :
    ∃ v, fderiv ℝ f x v = z :=
  ⟨_, touch_curve d p _ hg.hasDerivAt hz⟩

lemma regular_closed_cut {s : ConormalField E} (h : RegularField s)
    {K : Set E} (plus : IsClosed (MovieMap.support s ∩ K)) (minus : IsClosed (MovieMap.support s \ K)) :
    RegularField (K.indicator s) := by
  intro i x
  by_cases m : x ∈ MovieMap.support s \ K
  · refine RegularAt.congr (RegularFamily.zero i x) ?_
    filter_upwards [continuousAt_snd.eventually (plus.isOpen_compl.mem_nhds
      (show x ∈ _ from fun e => m.2 e.2))] with z a
    by_cases k : z.2 ∈ K
    · rw [indicator_of_mem k]
      exact (off_support.mp (fun e => a ⟨e, k⟩)).symm
    rw [indicator_of_notMem k]; rfl
  refine RegularAt.congr (h i x) ?_
  filter_upwards [continuousAt_snd.eventually (minus.isOpen_compl.mem_nhds m)] with z a
  by_cases k : z.2 ∈ K
  · rw [indicator_of_mem k]
  rw [indicator_of_notMem k]
  exact off_support.mp (fun e => a ⟨e, k⟩)

lemma mark_indicator (K : Set E) (s : ConormalField E) :
    MovieMap.support (K.indicator s) = MovieMap.support s ∩ K := by
  ext x; rw [MovieMap.mem_support, mem_inter_iff, MovieMap.mem_support, indicator_apply]
  split_ifs with h <;> simp [h]

lemma regular_family {I : Type} [Finite I] (s : I → ConormalField E)
    (h : ∀ i, RegularField (s i))
    (d : Pairwise (fun i j => Disjoint (MovieMap.support (s i)) (MovieMap.support (s j)))) :
    ∃ t : ConormalField E, RegularField t ∧ MovieMap.support t = ⋃ i, MovieMap.support (s i) ∧
      ∀ i, EqOn t (s i) (MovieMap.support (s i)) := by
  let := Fintype.ofFinite I
  let t : ConormalField E := fun x => ∑ i, s i x
  have eq_at (i : I) (x) (e : ∀ j, x ∈ MovieMap.support (s j) → j = i) :
      t x = s i x :=
    Fintype.sum_eq_single i fun j n => off_support.mp (mt (e j) n)
  have zero (x) (e : ∀ i, x ∉ MovieMap.support (s i)) : t x = 0 :=
    Finset.sum_eq_zero fun i _ => off_support.mp (e i)
  have eq_on (i) : EqOn t (s i) (MovieMap.support (s i)) :=
    fun _ m => eq_at i _ (fun j k => by
      by_contra n; exact disjoint_left.mp (d n) k m)
  refine ⟨t, ?_, ?_, eq_on⟩
  · intro r x
    have e : ∀ᶠ z : ℝ × E in 𝓝 (r, x), ∀ i, z.2 ∈ MovieMap.support (s i) → x ∈ MovieMap.support (s i) := by
      refine eventually_all.mpr fun i => ?_
      by_cases m : x ∈ MovieMap.support (s i)
      · exact .of_forall fun _ _ => m
      exact ((h i r x).away m).mono fun _ n k => (n k).elim
    by_cases m : ∃ i, x ∈ MovieMap.support (s i)
    · obtain ⟨i, hx⟩ := m
      refine RegularAt.congr (h i r x) ?_
      filter_upwards [e] with z hz
      refine (eq_at i z.2 (fun j k => ?_)).symm
      by_contra n; exact disjoint_left.mp (d n) (hz j k) hx
    exact RegularAt.congr (RegularFamily.zero r x) (e.mono fun z hz =>
      (zero z.2 (fun i k => m ⟨i, hz i k⟩)).symm)
  · ext x; rw [mem_iUnion]
    refine ⟨fun a => ?_, ?_⟩
    · by_contra! n; exact a (zero x n)
    rintro ⟨i, m⟩
    rwa [MovieMap.mem_support, eq_on i m]

variable {u v : ConormalField E} {U : Set E}

lemma frameChange_of_open (h : RegularField u) (k : RegularField v)
    (o : IsOpen U)
    (m : ∀ x ∈ U, x ∈ MovieMap.support u ↔ x ∈ MovieMap.support v)
    {x} (mx : x ∈ MovieMap.support u ∩ U) :
    v x = frameChange (u x) (v x) ∘L u x ∧
      (frameChange (u x) (v x)).det ≠ 0 :=
  frameChange_post (h 0 x) (k 0 x) (Eventually.mono (o.mem_nhds mx.2) m) mx.1

lemma frameChange_ct (h : RegularField u) (k : RegularField v)
    (o : IsOpen U)
    (m : ∀ x ∈ U, x ∈ MovieMap.support u ↔ x ∈ MovieMap.support v) :
    ContinuousOn (fun x => frameChange (u x) (v x)) (MovieMap.support u ∩ U) := by
  intro x mx
  obtain ⟨f, d⟩ := frameChange_smooth (i := (0 : ℝ)) (x := x)
    (.of_forall fun _ => h _ _) (.of_forall fun _ => k _ _)
    ((continuousAt_snd.eventually (o.mem_nhds mx.2)).mono fun _ mz => m _ mz) mx.1
  have c : ContinuousAt (fun y => ((0 : ℝ), y)) x :=
    continuousAt_const.prodMk continuousAt_id
  refine (d.self_of_nhds.1.continuousAt.comp (f := fun y => ((0 : ℝ), y))
      c).continuousWithinAt.congr_of_eventuallyEq ?_
    (d.self_of_nhds.2 mx.1).symm
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (c.eventually d)]
    with z mz hz using (hz.2 mz.1).symm

def reflectY : FrameEnd :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)

lemma reflectY_det : reflectY.det = -1 := by
  change reflectY.toLinearMap.det = -1
  rw [det_plane]
  change (1 : ℝ) * -1 - (-0)*0 = -1
  norm_num

lemma frameChange_axis (h : RegularField u) (k : RegularField v)
    (o : IsOpen U)
    (m : ∀ x ∈ U, x ∈ MovieMap.support u ↔ x ∈ MovieMap.support v)
    (c : IsPreconnected (MovieMap.support u ∩ U))
    (g : ∀ x ∈ MovieMap.support u ∩ U, PositiveHorizontal (frameChange (u x) (v x) (1, 0))) :
    ∃ w : ConormalField E, RegularField w ∧ MovieMap.support w = MovieMap.support v ∧
      ∀ x ∈ MovieMap.support u ∩ U, PositiveHorizontal (frameChange (u x) (w x) (1, 0)) ∧
        0 < (frameChange (u x) (w x)).det := by
  let f x := (frameChange (u x) (v x)).det
  by_cases p : ∀ x ∈ MovieMap.support u ∩ U, 0 < f x
  · exact ⟨v, k, rfl, fun x mx => ⟨g x mx, p x mx⟩⟩
  have n : reflectY.det ≠ 0 := by rw [reflectY_det]; norm_num
  refine ⟨fun x => reflectY ∘L v x,
    fun i x => local_post (k i x) (.of_forall fun _ => contDiffAt_const) n
      (.of_forall fun _ => rfl), ?_, ?_⟩
  · ext; exact comp_mark n _

  intro x mx
  have e : reflectY ∘L v x = (reflectY ∘L frameChange (u x) (v x)) ∘L u x :=
    congrArg (fun L => reflectY ∘L L) (frameChange_of_open h k o m mx).1
  rw [frameChange_eq (h.rank mx.1) e]
  refine ⟨⟨(g x mx).1, neg_eq_zero.mpr (g x mx).2⟩, ?_⟩
  have eqdet (a b : FrameEnd) : (a ∘L b).det = a.det * b.det :=
    LinearMap.det_comp a.toLinearMap b.toLinearMap
  rw [eqdet, reflectY_det, neg_one_mul, neg_pos]
  change f x < 0
  by_contra! q
  push Not at p
  obtain ⟨y, my, ny⟩ := p
  have ct : ContinuousOn f (MovieMap.support u ∩ U) :=
    ContinuousLinearMap.continuous_det.comp_continuousOn (frameChange_ct h k o m)
  obtain ⟨z, mz, ez⟩ := c.intermediate_value my mx ct ⟨ny, q⟩
  exact (frameChange_of_open h k o m mz).2 ez

lemma frameChange_blend (h : RegularField u) (k : RegularField v)
    (o : IsOpen U)
    (m : ∀ x ∈ U, x ∈ MovieMap.support u ↔ x ∈ MovieMap.support v)
    (c : IsPreconnected (MovieMap.support u ∩ U))
    (g : ∀ x ∈ MovieMap.support u ∩ U, PositiveHorizontal (frameChange (u x) (v x) (1, 0)))
    {t : E → ℝ} (d : ContDiff ℝ ∞ t)
    (r : ∀ x ∉ U, ∀ᶠ y in 𝓝 x, t y = 1) :
    ∃ w : ConormalField E, RegularField w ∧ MovieMap.support w = MovieMap.support v ∧
      ∀ x, t x = -1 → w x = u x := by
  obtain ⟨v', k', e, g'⟩ := frameChange_axis h k o m c g
  rw [← e] at m ⊢
  let w : ConormalField E := fun x => mix (u x) (v' x) (t x)
  have L (i : ℝ) (x : E) :
      RegularAt (fun _ => w) i x ∧ (x ∈ MovieMap.support w ↔ x ∈ MovieMap.support v') := by
    by_cases hx : x ∈ U
    · rw [← m x hx]
      exact local_lerp (.of_forall fun _ => h _ _) (.of_forall fun _ => k' _ _)
        ((continuousAt_snd.eventually (o.mem_nhds hx)).mono fun _ hy => m _ hy)
        (fun a => g' x ⟨a, hx⟩) (t := t ∘ Prod.snd)
        (.of_forall fun _ => (d.comp contDiff_snd).contDiffAt)

    have eq : w =ᶠ[𝓝 x] v' := by
      filter_upwards [r x hx] with y ey
      unfold w; rw [ey, mix_right]
    exact ⟨RegularAt.congr (k' i x) (eq.symm.comp_tendsto continuousAt_snd),
      by rw [MovieMap.mem_support,eq.self_of_nhds]; rfl⟩
  refine ⟨w, fun i x => (L i x).1, Set.ext fun x => (L 0 x).2, fun x ex => ?_⟩
  unfold w; rw [ex, mix_left]

end

end OAI.Geometry.Skein.SignedDisk.Generators
