import OAI.Geometry.Manifold.PlanarMulticurve.Transport
import OAI.Geometry.Skein.FramedFamily.DiffeomorphismStability

/-!
Changing the radial coordinate slides level circles in an embedded annulus without changing their
isotopy classes.
-/

/-! Belt and turn geometry. -/

namespace OAI.Geometry.Manifold.PlanarMulticurve

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing Set Function Filter
open Skein.FramedFamily PlanarIsotopy ExoticSphere.Pages.PlanarCurves Skein.FramedCurve
open scoped _root_.Topology

abbrev InfiniteAnnulus := Surface.smoothCircle.prod R

lemma infiniteAnnulus_fst (r : ℝ) (θ) :
    ImmersionAt Surface.smoothCircle InfiniteAnnulus (fun y => (y, r)) θ :=
  ImmersionAt.of_comp (g := Prod.fst) localDiffeoAt_id.immersionAt
    (smoothAt_id.pair (smoothAt_const _)) smoothAt_fst

lemma smoothJordanCurve_infiniteAnnulus {f : Circle × ℝ → ℂ} {r : ℝ}
    (h : ∀ θ, Skein.FramedFamily.LocalDiffeoAt InfiniteAnnulus ComplexPlane f (θ, r))
    (i : Injective (fun θ => f (θ, r))) :
    SmoothJordanCurve (range (fun θ => f (θ, r))) :=
  smoothJordanCurve_of_chunk ⟨fun θ _ => (h θ).immersionAt.comp (infiniteAnnulus_fst r θ), i.injOn⟩

variable {n : ℕ}

namespace AnnularChart

variable (B : AnnularChart n) {r s : ℝ} {θ : Circle}

lemma localDiffeoAt (p) : Skein.FramedFamily.LocalDiffeoAt InfiniteAnnulus ComplexPlane B p :=
  (B.oriented.pointwise p).regular

lemma continuous : Continuous B :=
  continuous_iff_continuousAt.mpr fun p => (B.localDiffeoAt p).continuous

lemma openMap : IsOpenMap B := (LocalDiffeoAt.global B.localDiffeoAt).isOpenMap

lemma open_range : IsOpen (range B) := B.openMap.isOpen_range

lemma smoothJordanCurve (r : ℝ) : SmoothJordanCurve (B.levelCircle r) :=
  smoothJordanCurve_infiniteAnnulus (fun _ => B.localDiffeoAt _) (fun _ _ h => congrArg Prod.fst
      (B.inj h))

lemma levelCirclePuncturedPlane (r : ℝ) : B.levelCircle r ⊆ puncturedPlane n :=
  (B.levelCircle_sub r).trans B.range_sub

lemma compact {R : Set ℝ} (c : IsCompact R) : IsCompact (B.circleFamily R) := by
  rw [B.circleFamily_image]
  exact (isCompact_univ.prod c).image B.continuous

lemma preconnected {R : Set ℝ} (c : IsPreconnected R) : IsPreconnected (B.circleFamily R) := by
  rw [B.circleFamily_image]
  exact (isPreconnected_univ.prod c).image _ B.continuous.continuousOn

/-- Small bands form a basis at any turn. -/
lemma near_circleFamily {U : Set ℂ} (h : U ∈ 𝓝ˢ (B.levelCircle r)) :
    ∃ W ∈ 𝓝 r, B.circleFamily W ⊆ U := by
  have t : ∀ᶠ s in 𝓝 r, ∀ θ ∈ (univ : Set Circle), B (θ, s) ∈ U :=
    isCompact_univ.eventually_forall_of_forall_eventually fun θ _ =>
      (B.continuous.comp continuous_swap).continuousAt (nhds_le_nhdsSet (show B (θ, r) ∈ B.levelCircle r from
        ⟨θ, rfl⟩) h)
  refine ⟨_, t, ?_⟩
  rw [B.circleFamily_image]
  rintro _ ⟨⟨θ, s⟩, ⟨-, hs⟩, rfl⟩
  exact hs θ trivial

open TopologicalSpace in
lemma slide_profile {R₀ : Set ℝ} (c : IsCompact R₀)
    (j : Collars.IncreasingDiffeo) {U : Set ℂ} (o : IsOpen U)
    (sub : ∀ r ∈ R₀, B.circleFamily (uIcc r (j r)) ⊆ U) :
    IsotopicNear ComplexPlane U (𝓝ˢ (univ ×ˢ R₀)) B (fun p => B (p.1, j p.2)) := by
  let f (t r : ℝ) := (1-t) * r + t * j r
  let g (t : ℝ) (p : Circle × ℝ) := (p.1, f t p.2)
  suffices h : IsotopicNear ComplexPlane U (𝓝ˢ (univ ×ˢ R₀)) (B ∘ g 0) (B ∘ g 1) by
    simpa [g, f, Function.comp_def] using h
  have : SecondCountableTopology ComplexPlane.X := inferInstanceAs (SecondCountableTopology ℂ)
  refine isotopicNear_path (A := InfiniteAnnulus) (B := ComplexPlane) (fun t => B ∘ g t)
    (isCompact_univ.prod c) o
    isPreconnected_Icc ?_ ?_ ?_ ?_ (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one)
  · rintro t ht ⟨θ, r⟩ ⟨-, hr⟩
    exact sub _ hr (B.circleFamily_iff.mpr (convex_uIcc _ _ left_mem_uIcc right_mem_uIcc
      (sub_nonneg.mpr ht.2) ht.1 (by ring)))
  · intro t _ p _
    have hj (x) : Skein.FramedFamily.LocalDiffeoAt R R j x := (j.positive.pointwise x).regular
    have hp : SmoothAt (R.prod InfiniteAnnulus) InfiniteAnnulus (fun z => g z.1 z.2) (t, p) :=
      smoothAt_snd.fst.pair ((((smoothAt_const (1 : ℝ)).sub smoothAt_fst).smul smoothAt_snd.snd).add
        (smoothAt_fst.smul ((hj _).smoothAt.comp smoothAt_snd.snd)))
    exact (B.localDiffeoAt _).smoothAt.comp hp
  · intro t ht p _
    have hp : Skein.FramedFamily.LocalDiffeoAt InfiniteAnnulus InfiniteAnnulus (g t) p :=
      localDiffeoAt_id.prod ((Collars.IncreasingDiffeo.refl.blend j t ht).positive.pointwise _).regular
    exact (B.localDiffeoAt _).comp hp
  · intro t ht x _ y _ h
    have e : g t x = g t y := B.inj h
    exact Prod.ext (by exact (congrArg Prod.fst e : (g t x).1 = (g t y).1))
      ((Collars.IncreasingDiffeo.refl.blend j t ht).inj (congrArg Prod.snd e))

lemma ambientIsotopy_profile {R₀ : Set ℝ} (c : IsCompact R₀)
    (j : Collars.IncreasingDiffeo) {U : Set ℂ} (o : IsOpen U)
    (sub : ∀ r ∈ R₀, B.circleFamily (uIcc r (j r)) ⊆ U) :
    ∃ p : CompactIsotopy ComplexPlane, p.Within U ∧
      ∀ r ∈ R₀, ∀ θ, p.f 1 (B (θ, r)) = B (θ, j r) := by
  obtain ⟨p, h, e⟩ := B.slide_profile c j o sub
  exact ⟨p, h, fun r hr θ =>
    (e.filter_mono (nhds_le_nhdsSet (by exact ⟨mem_univ θ,hr⟩))).self_of_nhds⟩

lemma ambientIsotopy_range {R₀ : Set ℝ} (c : IsCompact R₀) (j : Collars.IncreasingDiffeo) :
    ∃ p : CompactIsotopy ComplexPlane, p.Within (range B) ∧
      ∀ r ∈ R₀, ∀ θ, p.f 1 (B (θ, r)) = B (θ, j r) :=
  B.ambientIsotopy_profile c j B.open_range (fun _ _ => B.circleFamily_sub _)

lemma image_levelCircle {f : ℂ → ℂ} {m : ℕ} {C : AnnularChart m}
    (h : ∀ θ, f (B (θ, r)) = C (θ, s)) :
    f '' B.levelCircle r = C.levelCircle s := by
  simp only [levelCircle, ←range_comp, comp_def, h]

lemma isotopicWithin_levelCircle {U : Set ℂ} (o : IsOpen U)
    (sub : B.circleFamily (uIcc r s) ⊆ U) :
    IsotopicWithin ComplexPlane U (B.levelCircle r) (B.levelCircle s) := by
  let j := Collars.IncreasingDiffeo.translate (s-r)
  have jr : j r = s := show r+(s-r)=s by ring
  obtain ⟨p, h, e⟩ := B.ambientIsotopy_profile (R₀ := {r}) isCompact_singleton j o (by
    rintro _ rfl
    rwa [jr])
  specialize e _ (mem_singleton _)
  rw [jr] at e
  exact ⟨p, h, B.image_levelCircle e⟩

lemma isotopyClass_levelCircle (r : ℝ) : isotopyClass n (B.levelCircle r) = B.curveClass :=
  isotopyClass_eq.mpr (B.isotopicWithin_levelCircle (open_puncturedPlane n)
      ((B.circleFamily_sub _).trans B.range_sub))

lemma essentialCurve_iff : EssentialCurve n (B.levelCircle r) ↔ EssentialClass n B.curveClass := by
  rw [←B.isotopyClass_levelCircle r, essentialClass_isotopyClass]

end AnnularChart

lemma split_innerRegion {c L R : Set ℂ} (h : SmoothJordanCurve c)
    (l : IsPreconnected L) (r : IsPreconnected R)
    (lc : L ⊆ cᶜ) (rc : R ⊆ cᶜ)
    {x : ℂ} (hx : x ∈ c)
    (near : ∀ᶠ y in 𝓝 x, y ∉ c → y ∈ L ∪ R) :
    (L ⊆ innerRegion c ∧ R ⊆ outerRegion c) ∨
    (L ⊆ outerRegion c ∧ R ⊆ innerRegion c) := by
  rcases h.innerRegion_or_outerRegion l lc with ll|ll <;>
    rcases h.innerRegion_or_outerRegion r rc with rr|rr
  · have fr : ∃ᶠ y in 𝓝 x, y ∈ outerRegion c :=
      mem_closure_iff_frequently.mp (h.subset_closure_outerRegion hx)
    obtain ⟨_, d, g⟩ := (fr.and_eventually near).exists
    exact (d (union_subset ll rr (g (h.avoids d))).1).elim
  · exact .inl ⟨ll, rr⟩
  · exact .inr ⟨ll, rr⟩
  · have fr : ∃ᶠ y in 𝓝 x, y ∈ innerRegion c :=
      mem_closure_iff_frequently.mp (by rw [h.closure_innerRegion]; exact h.subset_closedRegion hx)
    obtain ⟨_, d, g⟩ := (fr.and_eventually near).exists
    exact (union_subset ll rr (g d.2) d.1).elim

namespace AnnularChart
variable (B : AnnularChart n) {r s : ℝ} {θ : Circle}

lemma off_circleFamily {R : Set ℝ} (h : r ∉ R) : B.circleFamily R ⊆ (B.levelCircle r)ᶜ := by
  rintro _ hx ⟨θ, rfl⟩
  exact h (B.circleFamily_iff.mp hx)

lemma sides (r) :
    (B.PointsOutward ∧ B.circleFamily (Iio r) ⊆ innerRegion (B.levelCircle r) ∧
        B.circleFamily (Ioi r) ⊆ outerRegion (B.levelCircle r)) ∨
    (¬ B.PointsOutward ∧ B.circleFamily (Iio r) ⊆ outerRegion (B.levelCircle r) ∧
        B.circleFamily (Ioi r) ⊆ innerRegion (B.levelCircle r)) := by
  have near : ∀ᶠ y in 𝓝 (B (1, r)), y ∉ B.levelCircle r →
      y ∈ B.circleFamily (Iio r) ∪ B.circleFamily (Ioi r) := by
    filter_upwards [B.open_range.mem_nhds (mem_range_self _)]
    rintro _ ⟨⟨θ, s⟩, rfl⟩ h
    rcases lt_or_gt_of_ne (mt B.levelCircle_iff.mpr h) with l|l
    · exact .inl (B.circleFamily_iff.mpr l)
    · exact .inr (B.circleFamily_iff.mpr l)
  let j := Collars.IncreasingDiffeo.translate r
  have j0 : j 0 = r := zero_add _
  obtain ⟨p, -, eq⟩ := B.ambientIsotopy_range (R₀ := {-1, 0}) (isCompact_singleton.insert _) j
  have et : p.f 1 '' B.levelCircle 0 = B.levelCircle r := by
    rw [←j0]
    exact B.image_levelCircle (eq 0 (by simp))
  have m : p.f 1 (B (1, -1)) ∈ B.circleFamily (Iio r) := by
    rw [eq _ (by simp)]
    exact B.circleFamily_iff.mpr ((j.strict (by norm_num : (-1 : ℝ) < 0)).trans_eq j0)
  have el : p.f 1 '' innerRegion (B.levelCircle 0) = innerRegion (B.levelCircle r) :=
    (diffeo_innerRegion _ _).trans (congrArg innerRegion et)
  have out : p.f 1 (B (1, -1)) ∈ innerRegion (B.levelCircle r) ↔ B.PointsOutward := by
    rw [←el]; exact (p.f 1).injective.mem_set_image
  rcases split_innerRegion (B.smoothJordanCurve r)
      (B.preconnected isPreconnected_Iio) (B.preconnected isPreconnected_Ioi)
      (B.off_circleFamily (lt_irrefl r)) (B.off_circleFamily (lt_irrefl r))
      ⟨_,rfl⟩ near with ⟨l,t⟩ | ⟨l,t⟩
  · exact .inl ⟨out.mp (l m), l, t⟩
  · exact .inr ⟨fun h => l m (out.mpr h).1, l, t⟩

lemma innerRegion_iff :
    B (θ, s) ∈ innerRegion (B.levelCircle r) ↔ (B.PointsOutward ∧ s < r) ∨
      (¬ B.PointsOutward ∧ r < s) := by
  rcases lt_trichotomy s r with h | rfl | h
  · have m : B (θ, s) ∈ B.circleFamily (Iio r) := B.circleFamily_iff.mpr h
    rcases B.sides r with ⟨o,l,-⟩ | ⟨o,l,-⟩
    · simp [l m, o, h]
    · simp [show B (θ, s) ∉ innerRegion (B.levelCircle r) from fun g => l m g.1, o, not_lt.mpr h.le]
  · simp [innerRegion, B.levelCircle_iff]
  · have m : B (θ, s) ∈ B.circleFamily (Ioi r) := B.circleFamily_iff.mpr h
    rcases B.sides r with ⟨o,-,l⟩ | ⟨o,-,l⟩
    · simp [show B (θ, s) ∉ innerRegion (B.levelCircle r) from fun g => l m g.1, o, not_lt.mpr h.le]
    · simp [l m, o, h]

lemma multicurve_levelCircle (r) : Multicurve n (B.levelCircle r) :=
  multicurve_smoothJordanCurve (B.smoothJordanCurve r) (B.levelCirclePuncturedPlane r)

lemma label_levelCircle (t : EssentialClass n B.curveClass) (r) :
    label n (B.levelCircle r) = Finsupp.single B.curveClass 1 := by
  rw [(B.essentialCurve_iff.mpr t).label_eq, B.isotopyClass_levelCircle]

variable {D : Set ℝ}

lemma circleFamily_un (D : Set ℝ) :
    B.circleFamily D = ⋃ r : D, B.levelCircle r := by
  ext x; simp [circleFamily]

lemma levelCircles_sep : Pairwise (fun r s : D => Disjoint (B.levelCircle r) (B.levelCircle s)) :=
  fun _ _ h => B.levelCircle_disjoint (Subtype.val_injective.ne h)

lemma multicurve_circleFamily (d : D.Finite) : Multicurve n (B.circleFamily D) := by
  have := d.fintype
  rw [B.circleFamily_un]
  exact Multicurve.iUnion (fun _ => B.multicurve_levelCircle _) B.levelCircles_sep

lemma essentialMulticurve_circleFamily (t : EssentialClass n B.curveClass) (d : D.Finite) :
    EssentialMulticurve n (B.circleFamily D) := by
  have := d.fintype
  rw [B.circleFamily_un]
  exact EssentialMulticurve.iUnion (fun _ => (B.essentialCurve_iff.mpr t).essentialMulticurve)
    B.levelCircles_sep

lemma label_circleFamily (t : EssentialClass n B.curveClass) (d : D.Finite) :
    label n (B.circleFamily D) = Finsupp.single B.curveClass D.ncard := by
  have := d.fintype
  rw [B.circleFamily_un, label_iUnion (fun _ => B.multicurve_levelCircle _) B.levelCircles_sep]
  simp [finsum_eq_sum_of_fintype, B.label_levelCircle t]

lemma components_circleFamily (d : D.Finite) :
    components (B.circleFamily D) = B.levelCircle '' D := by
  have := d.fintype
  rw [B.circleFamily_un, components_iUnion (fun _ => B.multicurve_levelCircle _) B.levelCircles_sep]
  ext c
  simp [components_singleton (B.smoothJordanCurve _).connected, eq_comm]

end AnnularChart

namespace DisjointAnnuli

variable {ι : Type} (C : DisjointAnnuli n ι) {D E : ι → Set ℝ}

lemma circleFamilies_sep :
    Pairwise (fun i j => Disjoint ((C i).circleFamily (D i)) ((C j).circleFamily (D j))) :=
  fun _ _ h => (C.sep h).mono ((C _).circleFamily_sub _) ((C _).circleFamily_sub _)

lemma union_mono (h : ∀ i, D i ⊆ E i) : C.union D ⊆ C.union E :=
  iUnion_mono fun _ => (C _).circleFamily_mono (h _)

variable [Finite ι]

lemma essentialMulticurve (d : ∀ i, (D i).Finite) : EssentialMulticurve n (C.union D) :=
  EssentialMulticurve.iUnion (fun i => (C i).essentialMulticurve_circleFamily (C.essentialClass i)
      (d i)) C.circleFamilies_sep

lemma label_union (d : ∀ i, (D i).Finite) :
    label n (C.union D) = C.classMultiplicity (fun i => (D i).ncard) := by
  rw [union, label_iUnion (fun i => (C i).multicurve_circleFamily (d i)) C.circleFamilies_sep]
  exact finsum_congr (fun i => (C i).label_circleFamily (C.essentialClass i) (d i))

lemma label_union_of (d : ∀ i, (D i).Finite) {r : ι → ℕ}
    (h : ∀ i, (D i).ncard = r i) :
    label n (C.union D) = C.classMultiplicity r := by rw [C.label_union d,funext h]

lemma components_union (d : ∀ i, (D i).Finite) {c} :
    c ∈ components (C.union D) ↔ ∃ i, ∃ r ∈ D i, (C i).levelCircle r = c := by
  rw [union, components_iUnion (fun i => (C i).multicurve_circleFamily (d i)) C.circleFamilies_sep,
      mem_iUnion]
  exact exists_congr (fun i => by rw [(C i).components_circleFamily (d i)]; rfl)

lemma compact (d : ∀ i, IsCompact (D i)) : IsCompact (C.union D) :=
  isCompact_iUnion fun i => (C i).compact (d i)

lemma fill (r : ι → ℕ) (d : ∀ i, (D i).Infinite) :
    ∃ γ, EssentialMulticurve n γ ∧ label n γ = C.classMultiplicity r ∧ γ ⊆ C.union D := by
  choose E es ef ec using fun i => (d i).exists_subset_ncard_eq (r i)
  exact ⟨_, C.essentialMulticurve ef, C.label_union_of ef ec, C.union_mono es⟩

end DisjointAnnuli

/-! ## Radial reparametrization -/

/-- Increasing smooth embedding of ℝ. -/
structure IncreasingEmbedding where
  fn : ℝ → ℝ
  oriented : Orientation.PreservesOrientation Orientation.realOrientation Orientation.realOrientation fn
  strict : StrictMono fn

namespace IncreasingEmbedding

instance : CoeFun IncreasingEmbedding (fun _ => ℝ → ℝ) := ⟨fn⟩

variable (u v : IncreasingEmbedding)

lemma inj : Injective u := u.strict.injective

lemma localDiffeoAt (x) : Skein.FramedFamily.LocalDiffeoAt R R u x :=
  (u.oriented.pointwise x).regular

lemma continuous : Continuous u :=
  continuous_iff_continuousAt.mpr fun x => (u.localDiffeoAt x).continuous

def ofProfile (j : Collars.IncreasingDiffeo) : IncreasingEmbedding := ⟨j, j.positive, j.strict⟩

def trans : IncreasingEmbedding :=
  ⟨v ∘ u, u.oriented.comp v.oriented, v.strict.comp u.strict⟩

lemma neg_negmap :
    Orientation.PreservesOrientation Orientation.realOrientation Orientation.realOrientation.neg
      (fun x : ℝ => -x) :=
  Orientation.negative_real (by fun_prop) (by simp)

def reverse : IncreasingEmbedding :=
  ⟨fun x => -(u (-x)), (neg_negmap.comp u.oriented.neg).comp neg_negmap.negL,
    fun _ _ h => neg_lt_neg (u.strict (neg_lt_neg h))⟩

open scoped ContDiff in
lemma limit_top {b c : ℝ} (h : b < c) :
    ∃ j : IncreasingEmbedding, (∀ x ≤ b, j x = x) ∧ (∀ x, j x < c) := by
  let f (x : ℝ) := c - (c-b) * Real.exp (b-x)
  have sf : ContDiff ℝ ∞ f := by unfold f; fun_prop
  have df (x) : 0 < deriv f x := by
    rw [((((hasDerivAt_id' x).const_sub b).exp.const_mul (c-b)).const_sub c).deriv]
    have := sub_pos.mpr h
    ring_nf
    rw [←sub_mul]; positivity
  have pf := Orientation.positive_real sf df
  have fb : f b = b := by simp [f]
  obtain ⟨p, e⟩ := Collars.IncreasingDiffeo.extend_germ (x := b)
    ((smoothAt_self_iff ..).mpr (Eventually.of_forall fun _ => sf.contDiffAt)) (df b)
  have pb : p b = b := e.self_of_nhds.symm.trans fb
  have t : Tendsto p.symm (𝓝 b) (𝓝 b) := by
    have eq : p.symm b = b := by nth_rw 1 [←pb]; exact p.left b
    nth_rw 2 [←eq]; exact p.symm.continuous.continuousAt
  let u := f ∘ p.symm
  have near : u =ᶠ[𝓝 b] id := (t.eventually e).mono fun _ eu => eu.trans (p.right _)
  let g (x : ℝ) := if x ≤ b then x else u x
  have pg :
      Orientation.PreservesOrientation Orientation.realOrientation Orientation.realOrientation
        g := by
    apply Orientation.positive_of
    intro x
    rcases lt_trichotomy x b with l | eq | l
    · apply ((Orientation.PreservesOrientation.identity _).pointwise x).germ
      filter_upwards [gt_mem_nhds l] with y hy using (ite_eq_left hy.le).symm
    · rw [eq]; apply ((Orientation.PreservesOrientation.identity Orientation.realOrientation).pointwise b).germ
      filter_upwards [near] with y ey
      by_cases m : y ≤ b
      · exact (ite_eq_left m).symm
      · exact ey.symm.trans (ite_eq_right m).symm
    · apply ((p.symm.positive.comp pf).pointwise x).germ
      filter_upwards [lt_mem_nhds l] with y hy using (ite_eq_right hy.not_ge).symm
  have ug : StrictMono u := (strictMono_of_deriv_pos df).comp p.symm.strict
  have sg : StrictMono g := by
    intro x y l
    unfold g
    by_cases z : x ≤ b
    · rw [ite_eq_left z]
      split
      · exact l
      · exact z.trans_lt ((show u b = b from near.self_of_nhds) ▸ ug (lt_of_not_ge ‹_›))
    · rw [ite_eq_right z, ite_eq_right (fun w => z (l.le.trans w))]
      exact ug l
  refine ⟨⟨g, pg, sg⟩, fun _ hx => ite_eq_left hx, ?_⟩
  intro x
  change g x < c
  unfold g
  split
  · exact LE.le.trans_lt ‹_› h
  · exact sub_lt_self _ (mul_pos (sub_pos.mpr h) (Real.exp_pos _))

lemma limit_bot {a b : ℝ} (h : a < b) :
    ∃ j : IncreasingEmbedding, (∀ x, b ≤ x → j x = x) ∧ (∀ x, a < j x) := by
  obtain ⟨j, e, l⟩ := limit_top (neg_lt_neg h)
  exact ⟨j.reverse, fun x hx => by
    change -(j (-x)) = x; rw [e _ (neg_le_neg hx), neg_neg],
    fun _ => lt_neg.mp (l _)⟩

lemma squeeze {a b c d : ℝ} (ab : a < b) (bc : b ≤ c) (cd : c < d) :
    ∃ j : IncreasingEmbedding, EqOn j id (Icc b c) ∧ (∀ x, j x ∈ Ioo a d) := by
  obtain ⟨u, e, l⟩ := limit_top cd
  obtain ⟨v, f, r⟩ := limit_bot ab
  refine ⟨u.trans v, fun x hx =>
    (congrArg v (e _ hx.2)).trans (f _ hx.1),
    fun x => ⟨r _, (v.strict (l x)).trans_eq (f _ (bc.trans cd.le))⟩⟩

end IncreasingEmbedding

namespace AnnularChart

variable (B : AnnularChart n) (j : IncreasingEmbedding)

/-- Make a whole belt from a partial one, by squeezing. -/
def build (f : Circle × ℝ → ℂ) (W : Set ℝ)
    (pos : ∀ p : Circle × ℝ, p.2 ∈ W →
      Orientation.PreservesOrientationAt (Orientation.rightFirst Orientation.circleOrientation Orientation.realOrientation) Orientation.complexOrientation f p)
    (inj : InjOn f (univ ×ˢ W))
    (sub : MapsTo f (univ ×ˢ W) (puncturedPlane n)) (j : IncreasingEmbedding) (m : ∀ r, j r ∈ W) :
      AnnularChart n where
  toFun p := f (p.1, j p.2)
  oriented := Orientation.positive_of fun p =>
    (((Orientation.PreservesOrientation.identity Orientation.circleOrientation).prod j.oriented).pointwise p).comp (pos _ (m _))
  inj := by
    intro p q e
    have h : (p.1, j p.2) = (q.1, j q.2) := inj ⟨trivial, m _⟩ ⟨trivial, m _⟩ e
    obtain ⟨l, r⟩ := Prod.mk.inj h
    exact Prod.ext l (j.inj r)
  sub p := sub ⟨trivial, m _⟩

def resize : AnnularChart n :=
  build B univ (fun p _ => B.oriented.pointwise p) B.inj.injOn (fun _ _ => B.sub _) j
    (fun _ => trivial)

lemma resize_apply (θ : Circle) (r : ℝ) : (B.resize j) (θ, r) = B (θ, j r) := rfl

lemma resize_levelCircle (r : ℝ) : (B.resize j).levelCircle r = B.levelCircle (j r) := rfl

lemma resize_curveClass : (B.resize j).curveClass = B.curveClass := B.isotopyClass_levelCircle (j 0)

lemma resize_out : (B.resize j).PointsOutward ↔ B.PointsOutward := by
  rw [PointsOutward, resize_levelCircle, resize_apply, B.innerRegion_iff]
  have t : j (-1) < j 0 := j.strict (by norm_num)
  simp [t, t.not_gt]

lemma resize_preferred : (B.resize j).Preferred ↔ B.Preferred := by
  unfold Preferred; rw [resize_out, resize_curveClass]

lemma resize_circleFamily (D : Set ℝ) : (B.resize j).circleFamily D = B.circleFamily (j '' D) := by
  simp only [circleFamily, resize_levelCircle, biUnion_image]

lemma resize_range : range (B.resize j) = B.circleFamily (range j) := by
  have h := B.resize_circleFamily j univ
  rw [image_univ, (B.resize j).circleFamily_image univ, univ_prod_univ, image_univ] at h
  exact h

def flip : AnnularChart n where
  toFun p := B (p.1⁻¹, -p.2)
  oriented := by
    have p := Orientation.negative_reflect_circ.prod IncreasingEmbedding.neg_negmap
    rw [Orientation.rightFirst_neg_left, Orientation.rightFirst_neg_right,
        TangentOrientation.AtlasOrientation.neg_neg] at p
    exact p.comp B.oriented
  inj := by
    intro x y e
    obtain ⟨l, r⟩ := Prod.mk.inj (B.inj e)
    exact Prod.ext (inv_injective l) (neg_injective r)
  sub p := B.sub _

lemma flip_apply (θ : Circle) (r : ℝ) : B.flip (θ, r) = B (θ⁻¹, -r) := rfl

lemma flip_levelCircle (r) : B.flip.levelCircle r = B.levelCircle (-r) := by
  ext z
  constructor
  · rintro ⟨θ, rfl⟩; exact ⟨θ⁻¹, rfl⟩
  · rintro ⟨θ, rfl⟩; exact ⟨θ⁻¹, by simp [flip_apply]⟩

lemma flip_curveClass : B.flip.curveClass = B.curveClass := by
  unfold curveClass; rw [flip_levelCircle, neg_zero]

lemma flip_out : B.flip.PointsOutward ↔ ¬B.PointsOutward := by
  rw [PointsOutward, flip_levelCircle, flip_apply, B.innerRegion_iff]; norm_num

lemma flip_range : range B.flip = range B := by
  ext z
  constructor
  · rintro ⟨p, rfl⟩; exact ⟨_, rfl⟩
  · rintro ⟨⟨θ, r⟩, rfl⟩; exact ⟨(θ⁻¹, -r), by simp [flip_apply]⟩

lemma preferred_or : B.Preferred ∨ B.flip.Preferred := by
  unfold Preferred; rw [flip_out, flip_curveClass]
  tauto

lemma prefer :
    ∃ C : AnnularChart n, C.Preferred ∧ C.levelCircle 0 = B.levelCircle 0 ∧
      range C = range B ∧ C.curveClass = B.curveClass := by
  rcases B.preferred_or with h|h
  · exact ⟨B, h, rfl, rfl, rfl⟩
  · exact ⟨_, h, by rw [flip_levelCircle, neg_zero], B.flip_range, B.flip_curveClass⟩

/-- Restrict to an arbitrary neighborhood of the indicated band, retaining that band unchanged. -/
lemma restrict_band {a b : ℝ} (h : a ≤ b) {U : Set ℂ}
    (m : U ∈ 𝓝ˢ (B.circleFamily (Icc a b))) :
    ∃ j : IncreasingEmbedding, EqOn j id (Icc a b) ∧ range (B.resize j) ⊆ U := by
  have sub {r} (hr : r ∈ Icc a b) : U ∈ 𝓝ˢ (B.levelCircle r) :=
    nhdsSet_mono (B.levelCircle_circleFamily hr) m
  obtain ⟨L, l, ls⟩ := B.near_circleFamily (sub (left_mem_Icc.mpr h))
  obtain ⟨R, r, rs⟩ := B.near_circleFamily (sub (right_mem_Icc.mpr h))
  obtain ⟨x, y, ⟨xa, ay⟩, l'⟩ := mem_nhds_iff_exists_Ioo_subset.mp l
  obtain ⟨z, w, ⟨zb, bw⟩, r'⟩ := mem_nhds_iff_exists_Ioo_subset.mp r
  obtain ⟨j, e, t⟩ := IncreasingEmbedding.squeeze xa h bw
  refine ⟨j, e, ?_⟩
  rw [resize_range]
  intro p hp
  obtain ⟨_, ⟨q, rfl⟩, hp⟩ := B.mem_circleFamily.mp hp
  by_cases hl : j q < a
  · exact ls (B.levelCircle_circleFamily (l' ⟨(t q).1, hl.trans ay⟩) hp)
  by_cases hr : b < j q
  · exact rs (B.levelCircle_circleFamily (r' ⟨zb.trans hr, (t q).2⟩) hp)
  exact subset_of_mem_nhdsSet (sub ⟨le_of_not_gt hl, le_of_not_gt hr⟩) hp

end AnnularChart

namespace DisjointAnnuli

variable {ι : Type} (C : DisjointAnnuli n ι) (j : ι → IncreasingEmbedding)

def resize : DisjointAnnuli n ι where
  annularChart i := (C i).resize (j i)
  sep := by
    intro i k h
    rw [AnnularChart.resize_range, AnnularChart.resize_range]
    exact (C.sep h).mono ((C i).circleFamily_sub _) ((C k).circleFamily_sub _)
  essentialClass := by
    intro i; rw [AnnularChart.resize_curveClass]; exact C.essentialClass i
  inj := by
    intro i k e
    exact C.inj (by simpa only [AnnularChart.resize_curveClass] using e)
  preferred i := ((C i).resize_preferred _).mpr (C.preferred i)

lemma resize_annularChart (i) : C.resize j i = (C i).resize (j i) := rfl

end DisjointAnnuli

end

end OAI.Geometry.Manifold.PlanarMulticurve
