import OAI.Geometry.Manifold.CurveTransport
import OAI.Geometry.Skein.SignedDisk.Generators.FrameTransition

/-!
Agreement of the boundary colorings of circle-free planar tangles gives a planar isotopy of their
traces.
-/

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

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing
open FramedFamily hiding ModelSpace
open FramedCurve Manifold.PlanarIsotopy

abbrev TangleSpace : OpenManifold 3 := OpenManifold.self Space (by
  change Module.finrank ℝ (ℝ × ℝ × ℝ) = _
  simp)

abbrev BoundaryPlane : OpenManifold 2 := OpenManifold.self TransversePlane (by
  change Module.finrank ℝ (ℝ × ℝ) = _
  simp)

lemma mid_sheet {s : ConormalField Space} (h : RegularField s) {v : Space} (m : v ∈ MovieMap.support s) :
    InteriorPoint TangleSpace (support (E := Space) s) v := by
  obtain ⟨g, c, u, e⟩ := (h 0 v).form m
  let f : Space → TransversePlane := fun v => g (0, v)
  have i : ContinuousAt (fun v => ((0 : ℝ), v)) v :=
    continuousAt_const.prodMk continuousAt_id
  have a : SmoothAt TangleSpace BoundaryPlane f v := (smoothAt_self_iff ..).mpr
    ((i.eventually c).mono fun _ d => d.comp _ (contDiffAt_const.prodMk contDiffAt_id))
  have sur : Surjective (derivAt TangleSpace BoundaryPlane f v) := by
    rw [d_self]
    have : fderiv ℝ f v = s v := e.self_of_nhds m
    rw [this]
    exact h.rank m
  have z : f v = 0 := u.self_of_nhds.mp m
  apply (mid_level a sur rfl).congr
  rw [z]
  exact (i.eventually u).mono fun _ e => propext e.symm

def insertZ (z : ℂ) (t : ℝ) : Space := (z.re, z.im, t)

def chart (v : Space) : ℂ := ⟨v.1, v.2.1⟩

def inPlane (z : ℂ) := insertZ z 0

lemma insertZ_cd : ContDiff ℝ ∞ (uncurry insertZ) := by
  exact (Complex.reCLM.contDiff.comp contDiff_fst).prodMk
    ((Complex.imCLM.contDiff.comp contDiff_fst).prodMk contDiff_snd)

lemma chart_cd : ContDiff ℝ ∞ chart :=
  Complex.equivRealProdCLM.symm.contDiff.comp
    (contDiff_fst.prodMk contDiff_snd.fst)

lemma inPlane_cd : ContDiff ℝ ∞ inPlane :=
  insertZ_cd.comp (contDiff_id.prodMk contDiff_const)

lemma inPlane_chart {v : Space} (h : v.2.2 = 0) :
    inPlane (chart v) = v :=
  Prod.ext rfl (Prod.ext rfl h.symm)

/-- Interior chart of any flat regular sheet. -/
lemma mid_inPlane {s : ConormalField Space} (h : RegularField s)
    (k : ∀ v ∈ MovieMap.support s, v.2.2 = 0) {z} (m : inPlane z ∈ MovieMap.support s) :
    InteriorPoint ComplexPlane (inPlane ⁻¹' MovieMap.support s) z := by
  obtain ⟨f, t, e, i, r⟩ := mid_sheet h m
  let g := chart ∘ f
  have p : g t = z := congrArg chart e
  have a (x) : SmoothAt ComplexPlane TangleSpace inPlane x :=
    (smoothAt_self_iff ..).mpr (Eventually.of_forall fun _ => inPlane_cd.contDiffAt)
  have b (x) : SmoothAt TangleSpace ComplexPlane chart x :=
    (smoothAt_self_iff ..).mpr (Eventually.of_forall fun _ => chart_cd.contDiffAt)
  have gf : f =ᶠ[𝓝 t] inPlane ∘ g := by
    have : MovieMap.support s ∈ Filter.map f (𝓝 t) := by rw [r]; exact self_mem_nhdsWithin (a := inPlane z) (s := MovieMap.support s)
    filter_upwards [this] with x hx using (inPlane_chart (k (f x) hx)).symm

  refine ⟨g, t, p, (i.congr gf).of_comp ((b _).comp i.smoothAt) (a _), ?_⟩
  rw [show g = chart ∘ f from rfl, ← Filter.map_map, r]
  have fg : MapsTo chart (MovieMap.support s) (inPlane ⁻¹' MovieMap.support s) := by
    intro v hv
    rw [mem_preimage, inPlane_chart (k v hv)]
    exact hv
  refine le_antisymm
    ((chart_cd.continuous.continuousAt).continuousWithinAt.tendsto_nhdsWithin fg) ?_
  have u : MapsTo inPlane (inPlane ⁻¹' MovieMap.support s) (MovieMap.support s) := fun _ => id
  have t : Tendsto inPlane (𝓝[inPlane ⁻¹' MovieMap.support s] z) (𝓝[MovieMap.support s] inPlane z) :=
    inPlane_cd.continuous.continuousAt.continuousWithinAt.tendsto_nhdsWithin u
  intro S hm; exact t (show chart ⁻¹' S ∈ _ from hm)

/-- `ComplexPlane` trace in box. -/
def planarSupport (X : Tangle A B) : Set ℂ := inPlane ⁻¹' TangleSupport X

lemma planarSupport_iff {X : Tangle A B} {z} :
    z ∈ planarSupport X ↔ inPlane z ∈ MovieMap.support X.field ∧ z.re ∈ Icc (-1) 1 := Iff.rfl

def PlanarFramed.chart {X : Tangle A B} (h : PlanarFramed X) :
    TangleSupport X ≃ₜ planarSupport X where
  toFun v := ⟨Generators.chart v,
    show inPlane _ ∈ TangleSupport X by rw [inPlane_chart (h.1 _ v.2.1)]; exact v.2⟩
  invFun z := ⟨inPlane z, z.2⟩
  left_inv v := Subtype.ext (inPlane_chart (h.1 _ v.2.1))
  right_inv _ := rfl
  continuous_toFun := (chart_cd.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (inPlane_cd.continuous.comp continuous_subtype_val).subtype_mk _

lemma planarSupport_tip {X : Tangle A B} (h : PlanarFramed X) (b : Bool)
    {y : ℝ} (m : (⟨endpt b, y⟩ : ℂ) ∈ planarSupport X) :
    FramedCurve.Endpoint ComplexPlane (planarSupport X) ⟨endpt b, y⟩ := by
  let f (x : ℝ) : ℂ := ⟨x, y⟩
  let z := f (endpt b)
  have i : ImmersionAt R ComplexPlane f (endpt b) := by
    apply ImmersionAt.of_comp (g := Complex.re) (C := R)
    · exact localDiffeoAt_id.immersionAt
    · refine (smoothAt_self_iff ..).mpr (.of_forall fun _ => ?_)
      exact Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp _
        (contDiffAt_id.prodMk contDiffAt_const)
    · exact (smoothAt_self_iff ..).mpr (.of_forall fun _ => Complex.reCLM.contDiff.contDiffAt)
  have r : Filter.map f (𝓝 (endpt b)) = 𝓝[inPlane ⁻¹' MovieMap.support X.field] z := by
    refine LocallyEmbedded.full (f := f) (a := endpt b) (.inl (mid_inPlane X.regularFamily h.1 m.1))
      i ?_
    rw [nhdsWithin]
    refine le_inf i.continuous (le_principal_iff.mpr ?_)
    rw [mem_map]
    filter_upwards [((X.tangleFamily.productEnds.rays b).filter_mono endpt_orderedSlices)] with x a
    exact (a 0).mem.mpr ((X.tangleFamily.productEnds.end_hold b 0).mem.mp m.1)
  have j : Filter.map f (𝓝[Icc (-1) 1] (endpt b)) = 𝓝[planarSupport X] z := by
    let K : Set ℂ := Complex.re ⁻¹' Icc (-1) 1
    change Filter.map f (𝓝[f ⁻¹' K] _) =
      𝓝[(inPlane ⁻¹' MovieMap.support X.field) ∩ K] z

    rw [nhdsWithin, map_inf_principal_preimage, r,
      nhdsWithin, nhdsWithin, inf_assoc, inf_principal]
  have l : (-1:ℝ) < 1 := by norm_num
  cases b with
  | false => exact ⟨f,_,rfl,i, (nhdsWithin_Icc_eq_nhdsGE l) ▸ j⟩
  | true =>
    apply endpoint' (M := ComplexPlane) (f := f) (a := endpt true) i
    exact (nhdsWithin_Icc_eq_nhdsLE l) ▸ j

def openSquare : Set ℂ :=
  Complex.re ⁻¹' Ioo (-1) 1 ∩ Complex.im ⁻¹' Ioo (-1) 1

lemma basin_openSquare : BoundedDomain openSquare := by
  refine boundedDomain_convex ((isOpen_Ioo.preimage Complex.continuous_re).inter
    (isOpen_Ioo.preimage Complex.continuous_im)) ⟨0,by norm_num [openSquare]⟩ ?_ ?_
  · exact ((convex_Ioo ..).linear_preimage Complex.reCLM.toLinearMap).inter
      ((convex_Ioo ..).linear_preimage Complex.imCLM.toLinearMap)
  · have k := ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
      (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).image
        Complex.equivRealProdCLM.symm.continuous
    exact k.isBounded.subset fun z hz =>
      ⟨(z.re, z.im), ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩, rfl⟩

variable {X : MovieMap.BasedTangle p q}

lemma re_eq_endpoint {z : ℂ} (m : z ∈ planarSupport X.toTangle) (r : z ∉ openSquare) :
    z.re = -1 ∨ z.re = 1 := by
  obtain ⟨a, l, u⟩ := planarSupport_iff.mp m
  rcases l.eq_or_lt with h|h
  · exact .inl h.symm
  rcases u.eq_or_lt with k|k
  · exact .inr k
  exact (r ⟨⟨h, k⟩, (openDisk_subset_square (X.inDisk a)).1⟩).elim

lemma smoothCurve_openSquare (h : PlanarFramed X.toTangle) :
    ProperCurve ComplexPlane openSquare (planarSupport X.toTangle) := by

  have wet {z : ℂ} (m : z ∈ planarSupport X.toTangle) (r : z ∈ openSquare) :
      InteriorPoint ComplexPlane (planarSupport X.toTangle) z := by
    refine (mid_inPlane X.toTangle.regularFamily h.1 m.1).congr ?_
    filter_upwards [Complex.continuous_re.continuousAt.eventually
      (isOpen_Ioo.mem_nhds r.1)] with z hz
    exact propext ⟨fun m => ⟨m, Ioo_subset_Icc_self hz⟩, fun m => m.1⟩
  have dry {z : ℂ} (m : z ∈ planarSupport X.toTangle) (r : z ∉ openSquare) :
      FramedCurve.Endpoint ComplexPlane (planarSupport X.toTangle) z := by
    rcases z with ⟨x, y⟩
    rcases (show x = -1 ∨ x = 1 from re_eq_endpoint m r) with rfl|rfl
    · exact planarSupport_tip h false m
    exact planarSupport_tip h true m
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have : CompactSpace (TangleSupport X.toTangle) :=
      isCompact_iff_compactSpace.mp (X.toTangle.slab _ _)
    exact isCompact_iff_compactSpace.mpr (h.chart.compactSpace)
  · intro z m
    by_cases r : z ∈ openSquare
    · exact .inl (wet m r)
    exact .inr (dry m r)
  · ext z
    change FramedCurve.Endpoint _ _ _ ↔ _
    exact ⟨fun t => ⟨t.mem, fun r => t.not_interiorPoint (wet t.mem r)⟩, fun m => dry m.1 m.2⟩

end

end OAI.Geometry.Skein.SignedDisk.Generators

/-! Agreement of color tests from a thin settling determines the same rim pairing, hence a
compact planar drift. -/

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

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing
open FramedFamily hiding ModelSpace
open FramedCurve Manifold.PlanarIsotopy

lemma color_eq {S : Type} [TopologicalSpace S] {s : Set S}
    (f : C(s, Bool)) (x y : s) (h : y.val ∈ connectedComponentIn s x.val) :
    f x = f y := by
  rw [connectedComponentIn_eq_image x.2] at h
  obtain ⟨z, m, e⟩ := h
  have : z = y := Subtype.ext e
  subst z
  exact (isPreconnected_connectedComponent.image f f.continuous.continuousOn).subsingleton
    ⟨_, mem_connectedComponent, rfl⟩ ⟨_, m, rfl⟩

lemma isolate {n} {M : OpenManifold n} {s : Set M.X} (c : CompactCurve M s)
    (x : s) :
    ∃ f : C(s, Bool), ∀ y, f y = true ↔ y.val ∈ connectedComponentIn s x.val := by
  let f (y : s) := decide (connectedComponentIn s x.val = connectedComponentIn s y.val)
  refine ⟨⟨f, ?_⟩, fun y => ?_⟩
  · refine continuous_iff_continuousAt.mpr (fun y =>
      (continuousAt_const (y := f y)).congr_of_eventuallyEq ?_)
    filter_upwards [continuous_subtype_val.continuousAt.eventually (c.component_germ y.2)]
      with z hz
    have m := connectedComponentIn_eq ((iff_of_eq hz).mp z.2)
    simp only [f, m]
  · change decide _ = true ↔ _
    rw [decide_eq_true_eq]
    exact ⟨fun e => e.symm ▸ mem_connectedComponentIn y.2, connectedComponentIn_eq⟩

variable {X Y : MovieMap.BasedTangle p q}

lemma outLeft (y : ℝ) : (⟨-1, y⟩ : ℂ) ∉ openSquare :=
  fun m => (lt_irrefl (-1 : ℝ)) m.1.1

lemma outRight (y : ℝ) : (⟨1, y⟩ : ℂ) ∉ openSquare :=
  fun m => (lt_irrefl (1 : ℝ)) m.1.2

lemma noClosedComponents_colorsDetermined (h : PlanarFramed X.toTangle)
    (k : ColorsDetermined X.toTangle) :
    MeetsBoundary openSquare (planarSupport X.toTangle) := by
  intro z m
  obtain ⟨f, e⟩ := isolate (smoothCurve_openSquare h).toCompactCurve ⟨z, m⟩
  by_contra l
  have wet (y : planarSupport X.toTangle) (r : y.val ∉ openSquare) :
      f y = false :=
    Bool.eq_false_iff.mpr fun b => l ⟨_, (e y).mp b, r⟩
  let g := f.comp ⟨h.chart, h.chart.continuous⟩
  have gf : g = .const _ false :=
    k _ _ (fun _ => wet _ (outLeft _)) (fun _ => wet _ (outRight _))
  have : f ⟨z, m⟩ = false :=
    DFunLike.congr_fun gf (h.chart.symm ⟨z, m⟩)
  have := this.symm.trans ((e _).mpr (mem_connectedComponentIn m))
  contradiction

lemma openSquare_germ (h : PlanarFramed X.toTangle) (k : PlanarFramed Y.toTangle) :
    planarSupport X.toTangle =ᶠ[𝓝ˢ (openSquareᶜ)] planarSupport Y.toTangle := by
  refine mem_nhdsSet_iff_forall.mpr ?_
  intro z r
  by_cases b : z.re = -1 ∨ z.re = 1

  · obtain ⟨t, et⟩ : ∃ t, z.re = endpt t :=
      b.elim (fun e => ⟨false, e⟩) (fun e => ⟨true, e⟩)
    have d : Tendsto Complex.re (𝓝 z) (endFilter t) :=
      Complex.continuous_re.continuousAt.mono_right (by rw [et]; exact endpt_orderedSlices)
    filter_upwards [d.eventually (taper_rod X t), d.eventually (taper_rod Y t)]
      with y l r
    change (X.field (y.re, y.im, 0) ≠ 0 ∧ _) = (Y.field (y.re, y.im, 0) ≠ 0 ∧ _)
    rw [l, r]
  · have nx := (smoothCurve_openSquare h).compact.isClosed.isOpen_compl.mem_nhds
      (show z ∉ planarSupport X.toTangle from fun m => b (re_eq_endpoint m r))
    have ny := (smoothCurve_openSquare k).compact.isClosed.isOpen_compl.mem_nhds
      (show z ∉ planarSupport Y.toTangle from fun m => b (re_eq_endpoint m r))
    filter_upwards [nx, ny] with y p q using propext (iff_of_false p q)

lemma lend_color (h : PlanarFramed X.toTangle) (k : PlanarFramed Y.toTangle)
    {w} (s : RepresentsColorings X.toTangle w) (t : RepresentsColorings Y.toTangle w)
    (g : C(planarSupport Y.toTangle, Bool)) :
    ∃ f : C(planarSupport X.toTangle, Bool),
      ∀ z mx my, z ∉ openSquare → f ⟨z, mx⟩ = g ⟨z, my⟩ := by
  obtain ⟨e, se⟩ := s
  obtain ⟨r, tr⟩ := t
  obtain ⟨u, eq⟩ := r.surjective (g.comp ⟨k.chart, k.chart.continuous⟩)

  let f := (e u).comp ⟨h.chart.symm, h.chart.symm.continuous⟩
  refine ⟨f, ?_⟩
  rintro ⟨x, y⟩ mx my n
  rcases (show x = -1 ∨ x = 1 from re_eq_endpoint mx n) with rfl|rfl
  · have l := List.ofFn_injective ((se u).1.symm.trans (tr u).1)
    rw [eq] at l
    have b : (y, 0) ∈ MovieMap.support X.toTangle.source.field :=
      (X.tangleFamily.productEnds.end_hold false 0).mem.mp mx.1
    obtain ⟨i, d⟩ := X.toTangle.source.marked ▸ b
    have dx : h.chart.symm ⟨_, mx⟩ = leftEndpoint X.toTangle i :=
      Subtype.ext (Prod.ext rfl d.symm)
    have a : X.toTangle.source = Y.toTangle.source := Ends.ext (X.lhs.trans Y.lhs.symm)
    rw [a] at d
    have dy : k.chart (leftEndpoint Y.toTangle i) = ⟨_, my⟩ :=
      Subtype.ext (congrArg (fun v : TransversePlane => (⟨-1, v.1⟩ : ℂ)) d)
    refine (congrArg (e u) dx).trans ?_
    rw [congrFun l i]
    exact congrArg g dy
  · have l := List.ofFn_injective ((se u).2.symm.trans (tr u).2)
    rw [eq] at l
    have b : (y, 0) ∈ MovieMap.support X.toTangle.target.field :=
      (X.tangleFamily.productEnds.end_hold true 0).mem.mp mx.1
    obtain ⟨i, d⟩ := X.toTangle.target.marked ▸ b
    have dx : h.chart.symm ⟨_, mx⟩ = rightEndpoint X.toTangle i :=
      Subtype.ext (Prod.ext rfl d.symm)

    have a : X.toTangle.target = Y.toTangle.target := Ends.ext (X.rhs.trans Y.rhs.symm)
    rw [a] at d
    have dy : k.chart (rightEndpoint Y.toTangle i) = ⟨_, my⟩ :=
      Subtype.ext (congrArg (fun v : TransversePlane => (⟨1, v.1⟩ : ℂ)) d)
    refine (congrArg (e u) dx).trans ?_
    rw [congrFun l i]
    exact congrArg g dy

lemma planarIsotopy_of_representsColors (h : PlanarFramed X.toTangle) (k : PlanarFramed Y.toTangle)
    {w} (s : RepresentsColorings X.toTangle w) (t : RepresentsColorings Y.toTangle w)
      (a : CircleFree w) :
    IsotopicWithin ComplexPlane openSquare (planarSupport X.toTangle)
      (planarSupport Y.toTangle) := by
  have m := openSquare_germ h k
  refine match_properCurve basin_openSquare (smoothCurve_openSquare h) (smoothCurve_openSquare k)
    (noClosedComponents_colorsDetermined h (s.colorsDetermined a)) (noClosedComponents_colorsDetermined k (t.colorsDetermined a)) m ?_
  have e {z} (x : z ∈ planarSupport X.toTangle) (r : z ∉ openSquare) :
      z ∈ planarSupport Y.toTangle :=
    (iff_of_eq (m.filter_mono (nhds_le_nhdsSet r)).eq_of_nhds).mp x
  rintro x y ⟨⟨px, rx⟩, ⟨q, ry⟩, ne⟩
  have py := connectedComponentIn_subset _ _ q
  refine ⟨⟨e px rx, rx⟩, ⟨?_, ry⟩, ne⟩
  obtain ⟨g, d⟩ := isolate (smoothCurve_openSquare k).toCompactCurve ⟨x, e px rx⟩
  obtain ⟨f, l⟩ := lend_color h k s t g

  refine (d ⟨y, e py ry⟩).mp ?_
  rw [← l _ py _ ry, ← color_eq f ⟨x, px⟩ ⟨y, py⟩ q,
    l _ px (e px rx) rx]
  exact (d _).mpr (mem_connectedComponentIn (e px rx))

end

end OAI.Geometry.Skein.SignedDisk.Generators

/-! A compact drift between planar traces identifies actual framed rods up to `Isotopic`, if the
source has no circles. -/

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

variable {X Y : MovieMap.BasedTangle p q}

/-- Smooth pullback on V. -/
lemma link_pullback (X : MovieMap.BasedTangle p q) {f : ℝ → Space → Space}
    (d : ContDiff ℝ ∞ (uncurry f))
    (start : f 0 = id)
    (r : ∀ i z, f i z ∈ MovieMap.support X.field → Surjective (pullback (f i) X.field z))
    (w : ∀ i z, f i z ∈ MovieMap.support X.field → z.2 ∈ openDisk)
    (t : ∀ b, ∀ᶠ x in endFilter b, ∀ i v, pullback (f i) X.field (x, v) = X.field (x, v)) :
    ∃ Y : MovieMap.BasedTangle p q, Isotopic X Y ∧ Y.field = pullback (f 1) X.field ∧
      MovieMap.support Y.field = f 1 ⁻¹' MovieMap.support X.field := by
  let s (i) := pullback (f i) X.field
  have m (i z) : z ∈ MovieMap.support (s i) ↔ f i z ∈ MovieMap.support X.field := by
    refine ⟨?_, fun h => surj_ne (r i z h)⟩
    rw [MovieMap.mem_support, MovieMap.mem_support]
    exact mt (fun h => by unfold s pullback; rw [h]; rfl)

  have reg : RegularFamily s :=
    X.tangleFamily.regularFamily.etch f (fun i => fderiv ℝ (f i)) d
      (fun _ z => (((d.comp (contDiff_const.prodMk contDiff_id)).contDiffAt
        (x := z)).differentiableAt (by simp)).hasFDerivAt)
      (fun _ _ => rfl) r
  have tail (b) : ∀ᶠ x in endFilter b, ∀ i, IsProductAt (s i) x (taper p q b) := by
    filter_upwards [t b, taper_rod X b] with x u v i z using (u i z).trans (v z)
  obtain ⟨Z, c, e⟩ := fold_rod reg (fun i z h => w i z ((m i z).mp h)) tail
  have l : Z 0 = X := by
    refine BasedTangle.ext ((e 0).trans ?_)
    unfold s
    rw [start]
    funext v
    unfold pullback
    rw [fderiv_id]
    rfl
  exact ⟨_, l ▸ Isotopic.curve c 0 1, e 1, by rw [e]; exact Set.ext (m 1)⟩

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing
open FramedFamily hiding ModelSpace
open FramedCurve Manifold.PlanarIsotopy

def planarIsotopy (r : CompactIsotopy ComplexPlane) (t : ℝ) (z : Space) :=
  insertZ (r.f t (chart z)) z.2.2

lemma roll_cd (r : CompactIsotopy ComplexPlane) :
    ContDiff (F := ℂ) ℝ ∞ (fun z : ℝ × ℂ => (r.f z.1 z.2 : ℂ)) := by
  let P := OpenManifold.self (ℝ × ℂ) (d := 3) (by simp)
  have a (z) : SmoothAt P ComplexPlane (fun z => r.f z.1 z.2) z :=
    (r.smoothAt z).comp (A := P) (B := R.prod ComplexPlane) (f := id)

      ((show SmoothAt P R Prod.fst z from
        (smoothAt_self_iff ..).mpr (.of_forall fun _ => contDiffAt_fst)).pair
        (show SmoothAt P ComplexPlane Prod.snd z from
        (smoothAt_self_iff ..).mpr (.of_forall fun _ => contDiffAt_snd)))
  exact contDiff_iff_contDiffAt.mpr fun z =>
    ((smoothAt_self_iff ..).mp (a z)).self_of_nhds

lemma planarIsotopy_cd (r : CompactIsotopy ComplexPlane) :
    ContDiff ℝ ∞ (uncurry (planarIsotopy r)) :=
  insertZ_cd.comp (((roll_cd r).comp
    (contDiff_fst.prodMk (chart_cd.comp contDiff_snd))).prodMk contDiff_snd.snd.snd)

lemma planarIsotopy_pt (r : CompactIsotopy ComplexPlane) (t : ℝ) (z : Space) :
    DifferentiableAt ℝ (planarIsotopy r t) z :=
  ((planarIsotopy_cd r).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) z

lemma planarIsotopy_inv (r : CompactIsotopy ComplexPlane) (t : ℝ) :
    planarIsotopy r.symm t ∘ planarIsotopy r t = id := by
  funext z
  change insertZ ((r.f t).symm (r.f t (chart z))) z.2.2 = z
  rw [(r.f t).symm_apply_apply]
  rfl

lemma planarIsotopy_rank (r : CompactIsotopy ComplexPlane) (t : ℝ) (z : Space) :
    Surjective (fderiv ℝ (planarIsotopy r t) z) := by
  have e := ((planarIsotopy_pt r.symm t _).hasFDerivAt.comp z
    (planarIsotopy_pt r t z).hasFDerivAt).fderiv
  rw [planarIsotopy_inv, fderiv_id] at e
  let L := fderiv ℝ (planarIsotopy r.symm t) (planarIsotopy r t z)
  have l : LeftInverse L (fderiv ℝ (planarIsotopy r t) z) :=
    fun _ => DFunLike.congr_fun e.symm _

  exact (fderiv ℝ (planarIsotopy r t) z).toLinearMap.injective_iff_surjective.mp l.injective

lemma planarIsotopy_normal (r : CompactIsotopy ComplexPlane) (t : ℝ) (z : Space) :
    fderiv ℝ (planarIsotopy r t) z (0, 0, 1) = (0, 0, 1) := by
  let h (w : Space) (t : ℝ) := (w.1, w.2.1, t)
  have d (w : Space) : HasDerivAt (h w) (0, 0, 1) z.2.2 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))
  have g := (planarIsotopy_pt r t (h z z.2.2)).hasFDerivAt.comp_hasDerivAt z.2.2 (d z)
  exact g.unique (d (planarIsotopy r t z))

lemma planarIsotopy_fixed {r : CompactIsotopy ComplexPlane} (h : r.Within openSquare) (t : ℝ)
    (z : Space)
    (k : chart z ∉ openSquare) :
    planarIsotopy r t z = z := by
  unfold planarIsotopy
  rw [h.fixed t k]
  rfl

lemma planarIsotopy_tail {r : CompactIsotopy ComplexPlane} (h : r.Within openSquare)
    (b : Bool) :
    ∀ᶠ x in endFilter b, ∀ t (v : TransversePlane), planarIsotopy r t =ᶠ[𝓝 (x, v)] id := by
  obtain ⟨K, s, k, f⟩ := h
  have a := k.image Complex.continuous_re
  have m : ∀ᶠ x in endFilter b, x ∉ Complex.re '' K := by
    rcases K.eq_empty_or_nonempty with rfl|ne
    · simp
    obtain ⟨z, l, e⟩ := k.exists_isMaxOn ne
      (continuous_const (y := endpt b) |>.mul Complex.continuous_re).continuousOn
    refine eventually_orderedSlices.mpr ⟨endpt b * Complex.re z, ?_, fun x hx ⟨w, m, r⟩ => ?_⟩
    swap
    · exact (e m).not_gt (show endpt b * Complex.re z < endpt b * Complex.re w by rw [r]; exact hx)
    obtain ⟨l, r⟩ := (s l).1
    cases b
    · change -1 * _ < 1; linarith
    · change 1 * _ < 1; linarith
  filter_upwards [m] with x hx t v
  filter_upwards [continuousAt_fst.eventually (a.isClosed.isOpen_compl.mem_nhds hx)]
    with z hz
  unfold planarIsotopy
  rw [f t (show chart z ∉ K from fun l => hz ⟨_, l, rfl⟩)]
  rfl

lemma planarIsotopy_pull {r : CompactIsotopy ComplexPlane} (h : r.Within openSquare)
    (k : PlanarFramed Y.toTangle) :
    ∃ Z : MovieMap.BasedTangle p q, Isotopic Y Z ∧ Generators.Blackboard Z.toTangle ∧
      MovieMap.support Z.field = planarIsotopy r 1 ⁻¹' MovieMap.support Y.field := by
  have start : planarIsotopy r 0 = id := by
    funext z
    unfold planarIsotopy
    rw [r.start]
    rfl
  have wet (t z) (m : planarIsotopy r t z ∈ MovieMap.support Y.field) : z.2 ∈ openDisk := by
    by_cases a : chart z ∈ openSquare
    · have v : z.2.2 = 0 := k.1 (planarIsotopy r t z) m
      obtain ⟨l, r⟩ : -1 < z.2.1 ∧ z.2.1 < 1 := a.2
      change z.2.1^2 + z.2.2^2 < 1
      rw [v]; nlinarith
    rw [planarIsotopy_fixed h t z a] at m
    exact Y.inDisk m
  have tail (b) : ∀ᶠ x in endFilter b,
      ∀ t v, pullback (planarIsotopy r t) Y.field (x, v) = Y.field (x, v) := by
    filter_upwards [planarIsotopy_tail h b] with x e t v
    unfold MovieMap.pullback
    rw [(e t v).fderiv_eq, (e t v).eq_of_nhds, fderiv_id]
    rfl
  obtain ⟨Z, u, e, v⟩ := link_pullback Y (planarIsotopy_cd r) start
    (fun t z m => (Y.toTangle.regularFamily.rank m).comp (planarIsotopy_rank r t z)) wet tail
  refine ⟨Z, u, fun z m => ?_, v⟩
  rw [v] at m
  rw [e]
  unfold MovieMap.pullback
  rw [ContinuousLinearMap.comp_apply, planarIsotopy_normal]
  exact k.2 _ m

lemma inPlane_mem (h : PlanarFramed X.toTangle) (z : ℂ) (b : z.re ∈ Icc (-1) 1)
    (t : ℝ) :
    insertZ z t ∈ MovieMap.support X.field ↔ t = 0 ∧ z ∈ planarSupport X.toTangle := by
  constructor
  · intro m
    have : t = 0 := h.1 _ m
    subst t
    exact ⟨rfl, m, b⟩
  · rintro ⟨rfl, m⟩; exact m.1

lemma isotopic_of_planarIsotopy (h : PlanarFramed X.toTangle) (k : PlanarFramed Y.toTangle)
    (g : ColorsDetermined X.toTangle) (d : IsotopicWithin ComplexPlane openSquare
        (planarSupport X.toTangle) (planarSupport Y.toTangle)) :
    Isotopic X Y := by
  obtain ⟨r, b, f⟩ := d
  obtain ⟨Z, l, a, m⟩ := planarIsotopy_pull b k
  refine (blackboard_link h.2 a ?_ g).trans l.symm
  rw [m]
  ext v
  rw [Set.mem_preimage]
  by_cases u : v.1 ∈ Icc (-1) 1
  · let z := chart v
    have p : (r.f 1 z : ℂ).re ∈ Icc (-1) 1 := by
      by_cases e : z ∈ openSquare
      · exact Ioo_subset_Icc_self ((b.maps 1 e).1)
      rw [b.fixed 1 e]
      exact u
    change insertZ z v.2.2 ∈ MovieMap.support X.field ↔ insertZ (r.f 1 z) v.2.2 ∈ MovieMap.support Y.field
    rw [inPlane_mem h z u, inPlane_mem k _ p, ← f]
    exact and_congr Iff.rfl ((r.f 1).injective.mem_set_image).symm
  · have n : chart v ∉ openSquare := fun t => u (Ioo_subset_Icc_self t.1)

    have t : v.1 ≤ -1 ∨ 1 ≤ v.1 := by
      by_contra! f
      exact u ⟨f.1.le, f.2.le⟩
    rw [planarIsotopy_fixed b _ _ n, MovieMap.mem_support, MovieMap.mem_support, tail_same X Y t]

theorem planarFramed_link (h : PlanarFramed X.toTangle) (k : PlanarFramed Y.toTangle)
    {w} (s : RepresentsColorings X.toTangle w) (t : RepresentsColorings Y.toTangle w)
      (a : CircleFree w) :
    Isotopic X Y :=
  isotopic_of_planarIsotopy h k (s.colorsDetermined a) (planarIsotopy_of_representsColors h k s t a)

end

end OAI.Geometry.Skein.SignedDisk.Generators
