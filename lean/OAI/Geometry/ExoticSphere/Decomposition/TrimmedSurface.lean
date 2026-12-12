import OAI.Geometry.ExoticSphere.Decomposition.PageTrims
import OAI.Geometry.ExoticSphere.PageFibration.IsotopicBands
import OAI.Geometry.ExoticSphere.VertexTruncation
import OAI.Geometry.Manifold.Surface.PantsCharts

/-!
A change of depth at the filling hole identifies the standard page with the interior of the trimmed
surface.
-/

/-! `pageChart` matches variable centers to compactified leaf. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace Decomposition.Compression
open Decomposition Manifold.Gluing Manifold.Cutting Manifold.TangentOrientation
open Set Function Filter _root_.Topology
open Manifold.Surface Manifold.TorusGluing _root_.OAI.Geometry.ExoticSphere.Lattice
open Western

def markings : Hole ≃ Option (Fin 3) where
  toFun := ![some 2, none, some 0, some 1]
  invFun
    | none => 1
    | some i => ![2,3,0] i
  left_inv x := by fin_cases x <;> rfl
  right_inv := by
    rintro (_|i)
    · rfl
    · fin_cases i <;> rfl

private lemma exists_pageChart :
    ∃ j : Manifold.Collars.OrientedEmbedding (Pages.PlanarCurves.page 3)
      middlePage.toCollaredPiece.inside, Surjective j.f ∧
    ∀ i θ (t : OpenUnit), j.f (Pages.PlanarCurves.cuff (markings i) (θ, t.val)) =
      middlePage.body.innerCollar ((i, θ), t) :=
  PantsCharts.punctureCharts_pos (n := 3) (le_refl _)
  (slice middle) (page_regular _) markings

def pageChart :
    Manifold.Collars.OrientedEmbedding (Pages.PlanarCurves.page 3)
      middlePage.toCollaredPiece.inside :=
  exists_pageChart.choose

lemma pageChart_surj : Surjective pageChart.f :=
  exists_pageChart.choose_spec.1

lemma pageChart_cuff (i : Hole) (θ : Circle) (t : OpenUnit) :
    pageChart.f (Pages.PlanarCurves.cuff (markings i) (θ, t.val)) =
      middlePage.body.innerCollar ((i, θ), t) :=
  exists_pageChart.choose_spec.2 _ _ _

/-! ## Collar compression isotopy -/

open PageFibration Skein.FramedFamily in
private lemma smooth_via {n m k : ℕ} {A : OpenManifold n} {B : OpenManifold m} {C : OpenManifold k}
    {f : A.X → B.X} {x : A.X} {g : B.X → C.X} (h : LocalDiffeoAt A B f x)
    (s : SmoothAt A C (g ∘ f) x) : SmoothAt B C g (f x) := by
  have s' : SmoothAt A C (g ∘ f) (h.inv (f x)) := by rw [h.at_inv]; exact s
  exact (h.localDiffeoAt_inv.smoothAt.comp_smoothMap s').congr (h.right.fun_comp g)

private def interpolateTrim (p : Pages.PlanarCurves.EndProfile) (s : ℝ) :
    Pages.PlanarCurves.EndProfile where
  path := Manifold.Collars.IncreasingDiffeo.refl.blend p.path (Real.smoothTransition s)
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  base := by
    change 0 ≤ _ * (0 : ℝ) + _ * p 0
    rw [mul_zero, zero_add]
    exact mul_nonneg (Real.smoothTransition.nonneg s) p.base
  far t ht := by
    change _ * t + _ * p t = _
    rw [p.far t ht]
    ring

open Pages.PlanarCurves PageFibration Skein.FramedFamily

private lemma waver_breech {n} (hn : n ≤ 3) (b : EndProfiles n) :
    IsotopicEmbedding (.refl _) (b.place hn) := by
  let a (s) : EndProfiles n := fun i => interpolateTrim (b i) s
  have far_or (x : (page n).X) :
      (∀ i, 4 < Pages.PlanarCurves.depth (n := n) i x.1) ∨
      ∃ i θ d, d ∈ Ioo (0 : ℝ) 8 ∧ cuff i (θ, d) = x := by
    by_cases h : ∀ i, 4 < Pages.PlanarCurves.depth (n := n) i x.1
    · exact .inl h
    push Not at h
    obtain ⟨i, h⟩ := h
    have lo := Pages.PlanarCurves.depth_pos x.property i
    obtain ⟨θ, e⟩ := exists_collar_coordinate hn i x (h.trans (by norm_num))
    exact .inr ⟨i, θ, _, ⟨lo, h.trans_lt (by norm_num)⟩, e⟩
  refine ⟨fun s => (a s).place hn, Manifold.Collars.OrientedEmbedding.ext_fun (funext fun x => ?_),
    Manifold.Collars.OrientedEmbedding.ext_fun (funext fun x => ?_), ?_⟩
  · rcases far_or x with h|⟨i,θ,d,hd,rfl⟩
    · exact EndProfiles.place_far _ hn _ (fun i => (h i).le)
    rw [EndProfiles.place_cuff _ _ _ _ ⟨hd.1, hd.2.le⟩]
    have hd : a 0 i d = d := by
      change (1-Real.smoothTransition 0)*d+Real.smoothTransition 0*b i d = _
      simp
    rw [hd]
    rfl
  · rcases far_or x with h|⟨i,θ,d,hd,rfl⟩
    · rw [EndProfiles.place_far _ _ _ (fun i => (h i).le), EndProfiles.place_far _ _ _
          (fun i => (h i).le)]
    rw [EndProfiles.place_cuff _ _ _ _ ⟨hd.1, hd.2.le⟩, EndProfiles.place_cuff _ _ _ _
        ⟨hd.1, hd.2.le⟩]
    have hd : a 1 i d = b i d := by
      change (1-Real.smoothTransition 1)*d+Real.smoothTransition 1*b i d = _
      simp
    rw [hd]
  · rintro ⟨s, x⟩
    apply SmoothAt.atPoint
    rcases far_or x with h|⟨i,θ,d,hd,rfl⟩
    · have near : ∀ᶠ y in 𝓝 x, ∀ i, 4 < Pages.PlanarCurves.depth (n := n) i y.1 :=
        eventually_all.mpr fun i =>
          ((depth_continuous i).comp continuous_subtype_val).continuousAt.eventually
            (eventually_gt_nhds (h i))
      exact smoothAt_snd.congr ((continuous_snd.continuousAt.eventually near).mono
        fun _ h => (EndProfiles.place_far _ _ _ (fun i => (h i).le)).symm)
    have up (z d) (h : d ∈ Ioc (0 : ℝ) 8) :
        LocalDiffeoAt (smoothCircle.prod R) (page n).toOpenManifold (cuff i) (z, d) :=
      (positiveAt_cuff hn i h).regular
    have hc : d ∈ Ioc (0 : ℝ) 8 := ⟨hd.1, hd.2.le⟩
    apply smooth_via ((localDiffeoAt_id (A := R) (x := s)).prod (up θ d hc))
    have mix : SmoothAt (R.prod (smoothCircle.prod R)) R (fun z => a z.1 i z.2.2) (s, θ, d) := by
      have k : SmoothAt (R.prod (smoothCircle.prod R)) R _ (s, θ, d) :=
        smoothAt_fst.comp_smoothMap (smoothAt_real Real.smoothTransition.contDiff)
      exact (((smoothAt_const _).sub k).mul (smoothAt_snd.comp_smoothMap smoothAt_snd)).add
        (k.mul ((smoothAt_snd.comp_smoothMap smoothAt_snd).comp_smoothMap (smoothAt_real (b i).path.smooth)))
    apply (((smoothAt_snd.comp_smoothMap smoothAt_fst).pair mix).comp_smoothMap
      (up _ _ ((a s i).bounds hc)).smoothAt).congr
    filter_upwards [((continuous_snd.comp continuous_snd).continuousAt
          (x := ((s, θ, d) : ℝ × Circle × ℝ))).eventually
        (isOpen_Ioo.mem_nhds hd)] with ⟨t, z, e⟩ he
    exact (EndProfiles.place_cuff _ _ _ _ ⟨he.1, he.2.le⟩).symm

private def endProfile (i : Option (Fin 3)) : EndProfile :=
  if i = markings fillingHole then
    (EndProfile.exists_of_base (b := quarter.val)
      ⟨quarter_pos.le,by change (1:ℝ)/4 < _; norm_num⟩).choose
  else .id

private def reparam : Manifold.Collars.OrientedEmbedding (page 3) (page 3) :=
  EndProfiles.place endProfile le_rfl

private lemma reparam_range (x : (page 3).X) :
    x ∈ range reparam.f ↔ quarter.val < Pages.PlanarCurves.depth (markings fillingHole) x.1 := by
  have e : endProfile (markings fillingHole) 0 = quarter.val := by
    rw [endProfile, ite_eq_left rfl]
    exact (EndProfile.exists_of_base (b := quarter.val)
      ⟨quarter_pos.le,by change (1:ℝ)/4 < _; norm_num⟩).choose_spec
  rw [reparam, EndProfiles.range_place]
  constructor
  · intro h; rw [← e]; exact h _
  · intro h i
    by_cases hi : i = markings fillingHole
    · rw [hi, e]; exact h
    · rw [endProfile, ite_eq_right hi]
      exact Pages.PlanarCurves.depth_pos x.2 i

private lemma into_trimmedChart (x : (page 3).X) :
    pageChart.f x ∈ surfaceTrim.inside ↔ x ∈ range reparam.f := by
  change middlePage.body.inner.f (pageChart.f x) ∈ surfaceTrim.retained ↔ _
  rw [trimmedSurface_keep, reparam_range]
  constructor
  · intro h
    by_contra! lo
    let t : OpenUnit := ⟨_, Pages.PlanarCurves.depth_pos x.2 _, lo.trans_lt quarter.2.2⟩
    obtain ⟨θ, e⟩ := exists_collar_coordinate le_rfl _ x
      (lo.trans (by change (1 : ℝ)/4 ≤ _; norm_num))
    have : pageChart.f x = middlePage.body.innerCollar ((fillingHole, θ), t) :=
      (congrArg pageChart.f e.symm).trans (pageChart_cuff fillingHole θ t)
    rw [this, middlePage.body.map_innerCollar] at h
    exact h θ _ lo rfl
  · intro h θ t ht eq
    have p : 0 < t.val := by
      by_contra! e
      have : t = 0 := Subtype.ext (le_antisymm e t.prop.1)
      rw [this] at eq
      exact (middlePage.body.mem_inner_iff _).mp (mem_range_self (pageChart.f x)) ⟨(fillingHole, θ),
          eq.symm⟩
    let t' : OpenUnit := ⟨t.val, p, t.2.2⟩
    have e := pageChart_cuff fillingHole θ t'
    have : x = cuff (markings fillingHole) (θ, t.val) :=
      pageChart.inj ((middlePage.body.inner.open_emb.injective
        (eq.trans (middlePage.body.map_innerCollar ((fillingHole, θ), t')).symm)).trans e.symm)
    exact h.not_ge (by rw [this, depth_cuff le_rfl _ ⟨p, t.2.2.le.trans (by norm_num)⟩]; exact ht)

def trimmedChart : Manifold.Collars.OrientedEmbedding (page 3) trimmedSurface.inside where
  f x := ⟨pageChart.f (reparam.f x), (into_trimmedChart _).mpr (mem_range_self _)⟩
  inj := fun _ _ h => (reparam.comp pageChart).inj (congrArg Subtype.val h)
  preservesOrientation := surfaceTrim.incl.inside.preservesOrientation.of_comp_left surfaceTrim.incl.inside.inj
    (reparam.comp pageChart).preservesOrientation

lemma trimmedChart_surj : Surjective trimmedChart.f := by
  rintro ⟨y, hy⟩
  obtain ⟨x, rfl⟩ := pageChart_surj y
  obtain ⟨z, rfl⟩ := (into_trimmedChart x).mp hy
  exact ⟨z, rfl⟩

lemma trimmedChart_cuff (i : Fin 3) (θ : Circle) (t : OpenUnit) :
    trimmedChart.f (cuff (markings i.succ) (θ, t.val)) =
      trimmedSurface.body.innerCollar ((i, θ), t) := by
  apply Subtype.ext
  rw [trimmedSurface_rise]
  change pageChart.f (reparam.f _) = _
  rw [reparam, EndProfiles.place_cuff _ _ _ _ ⟨t.prop.1, t.prop.2.le.trans (by norm_num)⟩,
    endProfile, ite_eq_right (markings.injective.ne (Fin.succ_ne_zero i))]
  exact pageChart_cuff ..

variable (r : CorridorWidth)

def scaleAngle (z : Band) : r.strip :=
  ⟨r.radius * z.val, by
    have a := mul_lt_mul_of_pos_left z.prop.1 r.pos
    have b := mul_lt_mul_of_pos_left z.prop.2 r.pos
    exact ⟨by linarith, by linarith⟩⟩

lemma scaleAngle_pos :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.bandOrientation r.orientation
      (scaleAngle r) := by
  apply r.val_pos.of_comp_left Subtype.val_injective
  apply Manifold.Orientation.positive_band_val.comp
  exact Manifold.Orientation.positive_real (f := fun t : ℝ => r.radius * t) (by fun_prop)
    (by simpa using r.pos)

lemma scaleAngle_bij : Bijective (scaleAngle r) := by
  refine ⟨fun _ _ e => Subtype.ext (mul_left_cancel₀ r.pos.ne' (congrArg Subtype.val e)), ?_⟩
  rintro ⟨v, hv⟩
  refine ⟨⟨v/r.radius, ?_⟩, Subtype.ext (mul_div_cancel₀ _ r.pos.ne')⟩
  exact ⟨(lt_div_iff₀ r.pos).mpr (by simpa using hv.1),
    (div_lt_iff₀ r.pos).mpr (by simpa using hv.2)⟩

lemma scaleAngle_zero : scaleAngle r 0 = r.center := Subtype.ext (mul_zero _)

abbrev pagePrismInterior := (page 3).cylinder.inside

private lemma pagePrismInterior_dir :
    pagePrismInterior.orientation = Manifold.Orientation.rightFirst (page 3).orientation
      Manifold.Orientation.bandOrientation :=
  Manifold.Orientation.withBand_eq _

def spanTrimmedSurface :
    Manifold.Collars.OrientedEmbedding pagePrismInterior (trimmedSeam r).inside where
  f x := (scaleAngle r x.2, trimmedChart.f x.1)
  inj := fun _ _ h => Prod.ext (trimmedChart.inj (Prod.mk.inj h).2)
    ((scaleAngle_bij _).1 (Prod.mk.inj h).1)
  preservesOrientation := by
    rw [pagePrismInterior_dir]
    exact (Manifold.Orientation.positive_swap_tail_head (page 3).orientation
        Manifold.Orientation.bandOrientation).comp ((scaleAngle_pos r).leftProd
        trimmedChart.preservesOrientation)

lemma spanTrimmedSurface_surj : Surjective (spanTrimmedSurface r).f := by
  rintro ⟨v, y⟩
  obtain ⟨z, rfl⟩ := (scaleAngle_bij r).2 v
  obtain ⟨x, rfl⟩ := trimmedChart_surj y
  exact ⟨(x, z), rfl⟩

lemma spanTrimmedSurface_cuff (i : Fin 3) (θ : Circle) (t : OpenUnit) (z : Band) :
    (spanTrimmedSurface r).f (cuff (markings i.succ) (θ, t.val), z) =
      (trimmedSeam r).body.innerCollar ((scaleAngle r z, i, θ), t) := by
  rw [trimmedSeam_rise]; exact Prod.ext rfl (trimmedChart_cuff ..)

private def wide (p : Manifold.Collars.OrientedEmbedding (page 3) (page 3)) :
    Manifold.Collars.OrientedEmbedding pagePrismInterior pagePrismInterior where
  f := Prod.map p.f id
  inj := p.inj.prodMap injective_id
  preservesOrientation := by rw [pagePrismInterior_dir]; exact p.preservesOrientation.prod (.identity _)

private lemma product_isotopy_refl {f : Manifold.Collars.OrientedEmbedding (page 3) (page 3)}
    (h : IsotopicEmbedding (.refl _) f) : IsotopicEmbedding (.refl _) (Compression.wide f) :=
  h.at_foot (.refl _) (fun _ => rfl) (fun _ => rfl)

lemma exists_prism_isotopy :
    ∃ j : Manifold.Collars.OrientedEmbedding pagePrismInterior pagePrismInterior,
      IsotopicEmbedding (.refl _) j ∧
    ∀ x, (trimmedSeam r).interiorInclusion ((spanTrimmedSurface r).f (j.f x)) ∉
      (trimmedSeam r).body.collar.truncation quarter := by
  obtain ⟨p, hp⟩ := EndProfile.exists_of_base (b := quarter.val)
    ⟨quarter_pos.le, by change (1 : ℝ)/4 < _; norm_num⟩
  let b : EndProfiles 3 := fun _ => p
  refine ⟨_, product_isotopy_refl (waver_breech le_rfl b), ?_⟩
  rintro x ⟨⟨⟨v, i, θ⟩, t⟩, ⟨-, ht⟩, e⟩
  have pos : 0 < t.val := by
    by_contra! h
    have : t = 0 := Subtype.ext (le_antisymm h t.prop.1)
    subst t
    exact ((trimmedSeam r).body.mem_inner_iff _).mp (mem_range_self _) ⟨_, e⟩
  let t' : OpenUnit := ⟨_, pos, t.prop.2⟩
  obtain ⟨z, rfl⟩ := (scaleAngle_bij r).2 v
  have e' := (spanTrimmedSurface r).inj ((spanTrimmedSurface_cuff r i θ t' z).trans
    ((trimmedSeam r).body.inner.open_emb.injective (((trimmedSeam r).body.map_innerCollar _).trans e)))
  have low := (b.range_place le_rfl _).mp ⟨x.1, (Prod.mk.inj e').1.symm⟩ (markings i.succ)
  erw [depth_cuff le_rfl _ ⟨pos, t.prop.2.le.trans (by norm_num)⟩, hp] at low
  exact low.not_ge ht

lemma prism_isotopy (M : Manifold.Collars.OrientedManifold 3)
    (s l : Manifold.Collars.OrientedEmbedding pagePrismInterior M)
    (center : middlePage.toCollaredPiece.inside.X → M.X)
    (hs : ∀ x, s.f (x, (0 : Band)) = center (pageChart.f x))
    (hl : ∀ x, l.f (x, (0 : Band)) = center ((trimmedChart.f x).val)) :
    IsotopicEmbedding s l := by
  refine ((product_isotopy_refl (waver_breech le_rfl endProfile)).compose (.refl s)).trans
    (IsotopicEmbedding.foot _ _ ?_)
  intro x
  exact (hs _).trans (hl x).symm

end Decomposition.Compression

end

end OAI.Geometry.ExoticSphere
