import OAI.Geometry.ExoticSphere.TorusCollar.Slices
import OAI.Geometry.Manifold.Collars.SupportedReparametrization

/-!
Compression along the interval coordinate transports the sweep action of a closed torus collar.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace TorusCollar
open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open Skein Skein.TangleCategory Skein.FramedFamily Skein.PhasedTangle Skein.CylinderMovie
  Skein.EnhancedSewing AnnularWords Sweep OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {s t : PhasedSite .lifted} {x : EnhancedSewing.PhasedTangle s}
variable {R : PhasedCategories} {A : CylinderAlgebra .lifted}
variable {M : Models} {b : CylinderOps} {T : SweepSystem R b M}

attribute [local instance] sep
namespace CollarEmbedding

def ProductAtHeight (c : CollarEmbedding M s) (x : EnhancedSewing.PhasedTangle s)
    (p : MarkedTorus M) (t : Band) :
    Prop :=
  ∀ z, gaugePull (torusBand M) c.f 1 (decoratedTangle x).field (z, t) = productMarking p (z, t)

lemma ProductAtHeight.restriction {c : CollarEmbedding M s} {p : MarkedTorus M}
    (g : Band → Band)
    (r : (torusBand M).atlas.LocalDiffeo (torusBand M).atlas (Prod.map id g))
    (read : ∀ t, c.ProductAtHeight x p (g t)) :
    gaugePull (torusBand M) (c.f ∘ Prod.map id g) 1 (decoratedTangle x).field =
      productMarking p := by
  funext ⟨z, t⟩
  have d : LocalDiffeoAt (torusBand M) (torusBand M) (Prod.map id g) (z, t) := r _
  have f : LocalDiffeoAt (torusBand M) (Inner s.piece) c.f (z, g t) := c.reg _
  refine (CollaredCut.CutCollar.pullField_comp d.smoothAt f.smoothAt
      (decoratedTangle x).field).symm.trans ?_
  refine Eq.trans ?_ (CollaredCut.CutCollar.pullField_comp d.smoothAt smoothAt_fst
      (boundaryOfBeads p).field)
  exact gaugePull_mono (read _ z)

lemma intervalSegment_eq {a b : Band} (lt : a < b) :
    ∃ g, openBand.atlas.LocalDiffeo openBand.atlas g ∧ Injective g ∧ range g = Ioo a b := by
  obtain ⟨p, h1, h2⟩ :=
    Manifold.Collars.IncreasingDiffeo.through (by norm_num : (-1 : ℝ) < 1) (show a.val <
        b.val from lt)
  have bd (x : Band) : p x.val ∈ Ioo a.val b.val := (p.maps_Ioo h1 h2 _).mpr x.prop
  refine ⟨fun x => ⟨p x.val, a.prop.1.trans (bd x).1, (bd x).2.trans b.prop.2⟩,
    ?_, fun _ _ e => Subtype.ext (p.inj (congrArg Subtype.val e)), ?_⟩
  · exact (Manifold.Orientation.positive_band_val.of_comp_left Subtype.val_injective
        (Manifold.Orientation.positive_band_val.comp p.positive)).regular
  · apply Set.Subset.antisymm
    · rintro _ ⟨x, rfl⟩; exact bd x
    · intro y hy
      have r := p.right y.val
      exact ⟨⟨p.symm y.val, (p.maps_Ioo h1 h2 _).mp (r.symm ▸ hy)⟩, Subtype.ext r⟩

lemma intervalSegment {a b : Band} (lt : a < b) :
    ∃ g, openBand.atlas.LocalDiffeo openBand.atlas g ∧ Injective g ∧ range g ⊆ Ioo a b := by
  obtain ⟨a, f, e, h⟩ := intervalSegment_eq lt
  exact ⟨a, f, e, h.subset⟩

lemma subcollar_eq (c : CollarEmbedding M s) (b : CylinderOps) {l u : Band} (lt : l < u) :
    ∃ (e : Sweep.TorusCollar M s) (g : Band → Band),
      e.f = c.f ∘ Prod.map id g ∧ range g = Ioo l u := by
  obtain ⟨f, r, i, h⟩ := intervalSegment_eq lt
  obtain ⟨e, g, v, k⟩ := align b (N := s.piece.inside)
    (SmoothStructure.LocalDiffeo.comp (SmoothStructure.LocalDiffeo.prod M.torus.atlas.id_local r) c.reg)
    (c.inj.comp (injective_id.prodMap i))
  exact ⟨e, f ∘ g, k, by rw [range_comp, v.surjective.range_eq, image_univ, h]⟩

lemma subcollar (c : CollarEmbedding M s) (b : CylinderOps) {l u : Band} (lt : l < u) :
    ∃ (e : Sweep.TorusCollar M s) (g : Band → Band),
      e.f = c.f ∘ Prod.map id g ∧ range g ⊆ Ioo l u := by
  obtain ⟨a, f, e, h⟩ := subcollar_eq c b lt
  exact ⟨a, f, e, h.subset⟩

lemma subcollar_unitSlice_eq {c : CollarEmbedding M s} {p : MarkedTorus M} (b : CylinderOps)
    {l u : Band} (lt : l < u) (r : ∀ t ∈ Ioo l u, c.ProductAtHeight x p t) :
    ∃ (h : UnitSlice M b x) (g : Band → Band),
      h.f = c.f ∘ Prod.map id g ∧ range g = Ioo l u := by
  obtain ⟨e, g, k, w⟩ := c.subcollar_eq b lt
  have reg : (torusBand M).atlas.LocalDiffeo (torusBand M).atlas (Prod.map id g) :=
    fun z => SmoothStructure.cancel_left (c.reg _) c.inj (k ▸ e.preservesOrientation.regular z)
  have h := ProductAtHeight.restriction g reg (fun t => r _ (w.subset (mem_range_self t)))
  rw [← k] at h
  exact ⟨UnitSlice.ofProductFrame b h, g, k, w⟩

lemma subcollar_unitSlice {c : CollarEmbedding M s} {p : MarkedTorus M} (b : CylinderOps)
    {l u : Band} (lt : l < u) (r : ∀ t ∈ Ioo l u, c.ProductAtHeight x p t) :
    ∃ (h : UnitSlice M b x) (g : Band → Band),
      h.f = c.f ∘ Prod.map id g ∧ range g ⊆ Ioo l u := by
  obtain ⟨a, f, e, h⟩ := subcollar_unitSlice_eq b lt r
  exact ⟨a, f, e, h.subset⟩

end CollarEmbedding
open scoped ContDiff _root_.Manifold

/-- Isotopy to a squeeze. -/
lemma collarRange {a d : Band} (lt : a < d) :
    ∃ g : ℝ → Band → Band,
      (∀ t, openBand.atlas.LocalDiffeo openBand.atlas (g t)) ∧
      (∀ t, StrictMono (g t)) ∧
      (Skein.FramedFamily.R.prod openBand).atlas.SmoothMap openBand.atlas (uncurry g) ∧
      g 0 = id ∧ (∀ x, a < g 1 x) ∧ (∀ t x, d ≤ x → g t x = x) := by
  obtain ⟨p, low, high⟩ :=
    Manifold.Collars.IncreasingDiffeo.splice' (Manifold.Collars.IncreasingDiffeo.translate
        (1+a.val)) .refl d.prop.1
    (show -1+(1+a.val) < d.val by rw [← add_assoc, neg_add_cancel, zero_add]; exact lt)
  have lo : p (-1) = a.val := (low (-1) le_rfl).trans (by
    change -1 + (1+_) = _; ring)
  have hi : p 1 = 1 := high 1 d.prop.2.le
  let w := Real.smoothTransition
  have m (t) : w t ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  let q (t) := Manifold.Collars.IncreasingDiffeo.blend .refl p (w t) (m t)
  have e (t x) : q t x = (1-w t)*x + w t*p x := rfl
  have inside (t) (x : Band) : q t x.val ∈ Band := by
    have k := (p.maps_Ioo lo hi _).mpr x.prop
    exact (convex_Ioo (-1 : ℝ) 1) x.prop ⟨a.prop.1.trans k.1, k.2⟩
      (sub_nonneg.mpr (m t).2) (m t).1 (sub_add_cancel _ _)
  refine ⟨fun t x => ⟨_, inside t x⟩,
    fun t => (Manifold.Orientation.positive_band_val.of_comp_left Subtype.val_injective
      (Manifold.Orientation.positive_band_val.comp (q t).positive)).regular, fun t _ _ lt => (q t).strict lt, ?_,
    funext fun x => Subtype.ext (show q 0 x.val = x.val by rw [e]; simp [w]), ?_, ?_⟩
  · have f : ContDiff ℝ ∞ (fun z : ℝ × ℝ =>
        (1-w z.1)*z.2 + w z.1*p z.2) :=
      let t := Real.smoothTransition.contDiff.comp contDiff_fst
      ((contDiff_const.sub t).mul contDiff_snd).add (t.mul (p.smooth.comp contDiff_snd))
    intro z
    exact SmoothStructure.contMDiffAt_cancel_left (localDiffeo_val (-1) 1 _) Subtype.val_injective
      (f.contMDiff.comp (contMDiff_fst.prodMk_space
        ((localDiffeo_val (-1) 1).contMDiff.comp contMDiff_snd)) z)
  · intro x
    change a.val < q 1 x.val
    rw [e]
    simpa [w] using ((p.maps_Ioo lo hi _).mpr x.prop).1
  · intro t x hx
    refine Subtype.ext ?_
    change q t x.val = x.val
    rw [e, show p x.val = x.val from high _ hx]
    ring

abbrev SelfEmbedding (s : PhasedSite .lifted) :=
  Manifold.Collars.OrientedEmbedding s.piece.inside s.piece.inside

structure Compression (c : CollarEmbedding M s) (d : Band) (e : SelfEmbedding s) where
  reparam : Band → Band
  reg : openBand.atlas.LocalDiffeo openBand.atlas reparam
  mono : StrictMono reparam
  fixed (x : Band) : d ≤ x → reparam x = x
  inside : e.f ∘ c.f = c.f ∘ Prod.map id reparam
  outside : EqOn e.f id (range c.f)ᶜ

lemma compression (c : CollarEmbedding M s) (cl : IsClosed (range c.f)) {a d : Band} (lt : a < d) :
    ∃ (e : ℝ → SelfEmbedding s) (h : ∀ t, Compression c d (e t)),
      PlacesFamilyOn Skein.FramedFamily.R unitIntervalSet e ∧
      (e 0).f = id ∧ (∀ z, a < (h 1).reparam z) := by
  obtain ⟨g, r, m, smooth, start, gap, fix⟩ := collarRange lt
  let v (t) : (torusBand M).X → (torusBand M).X := Prod.map id (g t)
  let f t := Manifold.Collars.ExtendByIdentity.extend c.f (v t)
  have ini : f 0 = id := by
    funext y
    by_cases h : y ∈ range c.f
    · obtain ⟨z, rfl⟩ := h
      unfold f v; rw [start, Manifold.Collars.ExtendByIdentity.inside c.inj]; rfl
    exact Manifold.Collars.ExtendByIdentity.outside y h
  have closed : IsClosed (c.f '' univ) := by rwa [image_univ]
  have reg t : s.piece.inside.atlas.LocalDiffeo s.piece.inside.atlas (f t) :=
    Manifold.Collars.ExtendByIdentity.regular c.reg c.inj closed
      (SmoothStructure.LocalDiffeo.prod M.torus.atlas.id_local (r t)) (by simp)
  have sm : (Skein.FramedFamily.R.prod (Inner s.piece)).atlas.SmoothMap (Inner s.piece).atlas (uncurry f) :=
    Manifold.Collars.ExtendByIdentity.family c.reg c.inj _ closed
      (contMDiff_snd.fst.prodMk (smooth.comp (contMDiff_fst.prodMk contMDiff_snd.snd)))
      (by simp)
  have : PreconnectedSpace Skein.FramedFamily.R.X := inferInstanceAs (PreconnectedSpace ℝ)
  have pos t :
      Manifold.Orientation.PreservesOrientation s.piece.inside.orientation
        s.piece.inside.orientation (f t) :=
    Manifold.Orientation.PreservesOrientation.along (P := Skein.FramedFamily.R) f isPreconnected_univ (fun _ _ _ => sm _)
      (fun p _ => reg p) (mem_univ (0 : ℝ)) (mem_univ t)
      (by rw [ini]; exact .identity _)
  exact ⟨fun t => ⟨_, pos t, Manifold.Collars.ExtendByIdentity.inj c.inj
        (injective_id.prodMap (m t).injective)⟩,
    fun t => ⟨_, r t, m t, fix t, funext (Manifold.Collars.ExtendByIdentity.inside c.inj _), fun _ => Manifold.Collars.ExtendByIdentity.outside _⟩,
    fun _ _ => (smoothAt_of_global sm _).smoothGermWithin,
    ini, gap⟩

namespace Compression
variable {c : CollarEmbedding M s} {d : Band} {e : SelfEmbedding s} {p : MarkedTorus M}

/-- Self-read for any through wire on a big enough interval. -/
lemma self (w : Compression c d e) (cl : IsClosed (range c.f)) {d' : Band} (lt : d < d')
    (r : ∀ t, t < d' → c.ProductAtHeight x p t) :
    gaugePull (Inner s.piece) e.f 1 (decoratedTangle x).field = (decoratedTangle x).field := by
  funext y
  by_cases h : y ∈ range c.f
  · obtain ⟨⟨z, t⟩, rfl⟩ := h
    have k : LocalDiffeoAt (torusBand M) (Inner s.piece) c.f (z, t) := c.reg _
    by_cases l : t < d'
    · have l' : w.reparam t < d' := (w.mono l).trans_le (w.fixed _ lt.le).le
      apply (gaugePull_cancel (g := 1) k.bij.2).mp
      rw [CollaredCut.CutCollar.pullField_comp k.smoothAt (place_here e _).smoothAt, w.inside,
          r t l]
      have g : LocalDiffeoAt (torusBand M) (torusBand M) (Prod.map id w.reparam) (z, t) :=
        localDiffeoAt_id.prod (w.reg t)
      have k' : LocalDiffeoAt (torusBand M) (Inner s.piece) c.f (z, w.reparam t) := c.reg _
      refine (CollaredCut.CutCollar.pullField_comp g.smoothAt k'.smoothAt _).symm.trans ?_
      refine Eq.trans ?_ (CollaredCut.CutCollar.pullField_comp g.smoothAt smoothAt_fst
          (boundaryOfBeads p).field)
      exact gaugePull_mono (r _ l' z)
    have g : e.f =ᶠ[𝓝 (c.f (z, t))] id := by
      apply k.lift
      have td : d < t := lt.trans_le (not_lt.mp l)
      filter_upwards [continuous_snd.continuousAt (lt_mem_nhds td)] with y hy
      exact (congrFun w.inside y).trans (congrArg c.f
        (Prod.ext rfl (w.fixed _ (le_of_lt hy))))
    rw [gaugePull_germ _ g (g' := 1) rfl, gaugePull_id]
  · have g : e.f =ᶠ[𝓝 y] id :=
      mem_of_superset (cl.isOpen_compl.mem_nhds h) (fun _ e => w.outside e)
    rw [gaugePull_germ _ g (g' := 1) rfl, gaugePull_id]

lemma gap (w : Compression c d e) {a : Band} (h : ∀ t, a < w.reparam t)
    (y : (torusBand M).X) (l : y.2 ≤ a) :
    c.f y ∉ range e.f := by
  rintro ⟨z, hz⟩
  by_cases b : z ∈ range c.f
  · obtain ⟨z, rfl⟩ := b
    have eq := c.inj (hz.symm.trans (congrFun w.inside z))
    subst y
    exact (h z.2).not_ge l
  exact b ⟨y, hz.symm.trans (w.outside b)⟩

variable {d' : Band} {y : EnhancedSewing.PhasedTangle s}

lemma stays {u : UnaryOp s s} (w : Compression c d u.embedding)
    (cl : IsClosed (range c.f)) (lt : d < d')
    (r : ∀ t, t < d' → c.ProductAtHeight x p t)
    (s' : ∀ t, t < d' → c.ProductAtHeight y p t)
    (hx : u.obj x = x) : u.obj y = y := by
  apply (basedTangleEquiv _).injective
  apply DecoratedTangle.ext
  change (decoratedTangle (u.obj y)).field = (decoratedTangle y).field
  funext z
  by_cases h : z ∈ range u.embedding.f
  · obtain ⟨z, rfl⟩ := h
    apply (gaugePull_cancel (g := 1) (place_here u.embedding z).bij.2).mp
    exact congrFun (((phasedUnary u).pull_insert (fun _ => decoratedTangle y) ()).trans
        (w.self cl lt s').symm) z
  have k : (decoratedTangle (u.obj y)).field z = (decoratedTangle (u.obj x)).field z :=
    Fiber.ext (u.underlying.outside _ _ h) (u.out _ _ h)
  rw [k, hx]
  by_cases v : z ∈ range c.f
  · obtain ⟨⟨z, t⟩, rfl⟩ := v
    by_cases l : t < d'
    · have reg : LocalDiffeoAt (torusBand M) (Inner s.piece) c.f (z, t) := c.reg _
      exact (gaugePull_cancel (g := 1) reg.bij.2).mp ((r _ l z).trans (s' _ l z).symm)
    exact (h ⟨_, (congrFun w.inside (z, t)).trans
      (congrArg c.f (Prod.ext rfl (w.fixed _ (lt.le.trans (not_lt.mp l)))) )⟩).elim
  exact (h ⟨z, w.outside v⟩).elim

lemma selfEmbedding (w : Compression c d e) (cl : IsClosed (range c.f)) (lt : d < d')
    (r : ∀ t, t < d' → c.ProductAtHeight x p t) :
    ∃ u : UnaryOp s s, u.embedding = e ∧ u.obj x = x :=
  let eq := w.self cl lt r
  let u :=
    fromOne e x x (congrArg Field.frame eq) ((div_one _).symm.trans (congrArg Field.phase eq))
  ⟨u.val, rfl, u.property⟩

end Compression

variable {y : EnhancedSewing.PhasedTangle s}

private lemma fixed (H : PhasedComparison R A) (u : ℝ → UnaryOp s s)
    (start : u 0 = .self _)
    (sm : PlacesFamilyOn Skein.FramedFamily.R unitIntervalSet (fun t => (u t).embedding))
    (ox : ∀ t, (u t).obj x = x)
    (oy : ∀ t, (u t).obj y = y)
    (f : (R.C s).cohomHom x y) :
    castHom (ox 1) (oy 1) ((R.one (u 1)).mapCohomology f) = f := by
  let q : OperationPath (phasedUnary (.self s)) (phasedUnary (u 1)) :=
    ⟨fun t => phasedUnary (u t), congrArg phasedUnary start, rfl, by
      refine InsertionSmooth.familyOn (fun _ => sm) (fun _ _ => decoratedTangle x)
        (fun _ => .const _) ?_
      change DecoratedTangleFamilyOn Skein.FramedFamily.R _ (fun t => decoratedTangle ((u t).obj x))
      simp_rw [ox]
      exact .const _⟩
  exact (H.stationary q (ox 1) (oy 1)
    (fun t _ => congrArg decoratedTangle (ox t)) (fun t _ => congrArg decoratedTangle (oy t)) f).trans (H.self f)

def TwoCompress (R : PhasedCategories) (c : CollarEmbedding M s)
    (x y : EnhancedSewing.PhasedTangle s)
    (b : CylinderOps) (p : MarkedTorus M) : Prop :=
  ∃ (d : BinaryOp (b.atQ p p) s s)
    (ox : d.obj (b.unit p) x = x)
    (oy : d.obj (b.unit p) y = y),
    FactorsThroughProduct d.leftEmbedding.f c.f ∧
    ∀ f : (R.C s).cohomHom x y,
      castHom ox oy ((R.one (d.slotR (b.unit p))).mapCohomology f) = f

theorem compress (H : PhasedComparison R A) (b : CylinderOps)
    {c : CollarEmbedding M s} (cl : IsClosed (range c.f)) {d' : Band} {p : MarkedTorus M}
    (rx : ∀ t, t < d' → c.ProductAtHeight x p t)
    (ry : ∀ t, t < d' → c.ProductAtHeight y p t) :
    TwoCompress R c x y b p := by
  obtain ⟨d, lt⟩ := exists_lt d'
  obtain ⟨a, ha⟩ := exists_lt d
  obtain ⟨l, hl⟩ := exists_lt a
  obtain ⟨e, w, sm, start, gap⟩ := compression c cl ha
  obtain ⟨k, g, kg, hg⟩ := c.subcollar b hl
  have dis : Disjoint (range k.f) (range (e 1).f) := by
    rw [kg]
    exact Set.disjoint_left.mpr (by
      rintro _ ⟨z, rfl⟩
      exact (w 1).gap gap _ (hg (mem_range_self z.2)).2.le)
  have read :
      gaugePull (torusBand M) k.f 1 (decoratedTangle x).field =
        (decoratedTangle (b.unit p)).field := by
    rw [productMarking_unit, kg]
    apply CollarEmbedding.ProductAtHeight.restriction _ _ (fun t =>
      rx _ ((hg (mem_range_self t)).2.trans (ha.trans lt)))
    intro z
    exact SmoothStructure.cancel_left (c.reg _) c.inj (kg ▸ k.preservesOrientation.regular z)
  have self := (w 1).self cl lt rx
  let D :=
    fromTwo (s := b.atQ p p) (t := s) (u := s) ⟨k, e 1, dis⟩ (b.unit p) x x
      (congrArg Field.frame read) (congrArg Field.frame self)
    ((div_one _).symm.trans (congrArg Field.phase read)) ((div_one _).symm.trans (congrArg Field.phase self))
  choose u hu ox using fun t => (w t).selfEmbedding cl lt rx
  have oy t : (u t).obj y = y :=
    Compression.stays (show Compression c d (u t).embedding from (hu t).symm ▸ w t) cl lt rx ry (ox t)
  have E0 : u 0 = .self _ :=
    phasedUnary_span ((congrArg Manifold.Collars.OrientedEmbedding.f (hu 0)).trans start) x (ox 0)
  have E1 : u 1 = D.val.slotR (b.unit p) :=
    phasedUnary_span (congrArg Manifold.Collars.OrientedEmbedding.f (hu 1)) x ((ox 1).trans D.property.symm)
  have m :
      ∃ (vx : (u 1).obj x = x) (vy : (u 1).obj y = y),
        ∀ f : (R.C s).cohomHom x y, castHom vx vy ((R.one (u 1)).mapCohomology f) = f :=
    ⟨ox 1, oy 1, fixed H u E0 (by simpa only [hu] using sm) ox oy⟩
  rw [E1] at m
  obtain ⟨vx, vy, z⟩ := m
  exact ⟨D.val, vx, vy, ⟨id, g, kg⟩, z⟩

end TorusCollar

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace TorusCollar
open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open Skein Skein.TangleCategory Skein.FramedFamily Skein.PhasedTangle Skein.CylinderMovie
  Skein.EnhancedSewing AnnularWords Sweep OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {s t : PhasedSite .lifted} {x : EnhancedSewing.PhasedTangle s}
variable {R : PhasedCategories} {A : CylinderAlgebra .lifted}
variable {M : Models} {b : CylinderOps} {T : SweepSystem R b M}

lemma even (i : ℤ) : Even (Morita.denominatorDegree i).1 := ⟨i, two_mul i⟩

lemma cross_eq {d : Degree} (h : Even d.1) (e : Degree) : koszulSign d e = 1 :=
  (h.mul_right e.1).neg_one_zpow

lemma op_mul {I : Type} {C : Morita.IndexedCategory I} {x y z : I}
    {f : C.cohomHom y z} {g : C.cohomHom x y} {d e} (hf : Morita.Homogeneous d f)
      (hg : Morita.Homogeneous e g)
    (eq : koszulSign d e = 1) :
    C.op.mul (i := z) (j := y) (k := x) g f = f ⋄ g := by
  obtain ⟨_, gf, _, rfl⟩ := hf.representative
  obtain ⟨_, gg, _, rfl⟩ := hg.representative
  have k := (C.compPair ..).braided_apply gf gg
  rw [eq, one_smul] at k
  exact Cochain.cl_congr _ k

def oppositeAction {I : Type} {C : Morita.IndexedCategory I} {d : Degree}
    (v : Morita.EvenCentralFamily C d) :
    Morita.EvenCentralFamily C.op d where
  val x := v.val x
  degree := v.degree
  even := v.even
  comm {x y} f := by
    induction f using (C.homComplex y x).coh.cx.toGrading.induction with
    | A _ _ hf hg =>
      rw [map_add, map_add, LinearMap.add_apply, hf, hg]
    | H e f hf =>
      exact (op_mul hf (v.degree y) ((koszulSign_comm ..).trans (cross_eq v.even _))).trans
        ((v.comm f).symm.trans (op_mul (v.degree x) hf (cross_eq v.even _)).symm)

attribute [local irreducible] Morita.QuasiFunctor.mapCohomology

private lemma read_comp {u : PhasedSite .lifted} (H : PhasedComparison R A) (f : UnaryOp s u)
    (g : UnaryOp t u)
    {x x' : EnhancedSewing.PhasedTangle s} {y y' : EnhancedSewing.PhasedTangle t}
    (e : f.obj x = g.obj y')
    (a : (R.C s).cohomHom x x') (b : (R.C t).cohomHom y y') :
    H.toLocal (castHom e rfl ((R.one f).mapCohomology (i := x) a) ⋄ (R.one g).mapCohomology b) =
      castHom (congrArg decoratedTangle e) rfl (A.send (phasedUnary f) (x := decoratedTangle x)
          (H.toLocal a)) ⋄ A.send (phasedUnary g) (x := decoratedTangle y) (y := decoratedTangle y')
        (H.toLocal b) := by
  have k {x y z : EnhancedSewing.PhasedTangle u} (e : x = y) (r : (R.C u).cohomHom x z) :
      H.toLocal (castHom e rfl r) = castHom (congrArg decoratedTangle e) rfl (H.toLocal r) := by cases e; rfl
  rw [H.mul, k, H.send, H.send]
  rfl

lemma exchange {u : PhasedSite .lifted} (H : PhasedComparison R A) (d : BinaryOp s t u)
    {x x' : EnhancedSewing.PhasedTangle s} {y y' : EnhancedSewing.PhasedTangle t}
    {a : (R.C s).cohomHom x x'} {e} (ha : Morita.Homogeneous e a) (ev : Even e.1)
    (f : (R.C t).cohomHom y y') :
    (R.one (d.slotL y')).mapCohomology a ⋄ (R.one (d.slotR x)).mapCohomology f =
      (R.one (d.slotR x')).mapCohomology f ⋄ (R.one (d.slotL y)).mapCohomology a := by
  induction f using ((R.C t).homComplex y y').coh.cx.toGrading.induction with
  | A _ _ g k =>
    rw [map_add, map_add, map_add, map_add, LinearMap.add_apply, g, k]
  | H l f k =>
    have p : Morita.Homogeneous l (H.toLocal f) := H.toLocal.map_degree k
    have z := A.exchange (phasedBinary d)
      (p := decoratedTangle x) (q := decoratedTangle x') (u := decoratedTangle y) (v := decoratedTangle y') (H.toLocal.map_degree ha) p
    rw [cross_eq ev, one_smul] at z
    apply (H.bij (d.obj x y) (d.obj x' y')).injective
    exact (read_comp H (d.slotL y') (d.slotR x) (x := x) (y' := y') rfl a f).trans
      (z.trans (read_comp H (d.slotR x') (d.slotL y) (x := y) (y' := x') rfl f a).symm)

structure ClosedCollar (M : Models) (s : PhasedSite .lifted) extends CollarEmbedding M s where
  interior : NoCompactInteriorComponent s.piece
  closed : IsClosed (range f)
  through : ∃ p, ∀ x : EnhancedSewing.PhasedTangle s, ∃ d : Band, ∀ t, t < d → toCollarEmbedding.ProductAtHeight x p t

namespace ClosedCollar

variable (c : ClosedCollar M s)

lemma exists_unitSlice (b : CylinderOps) (x : EnhancedSewing.PhasedTangle s) :
    ∃ h : UnitSlice M b x, FactorsThroughProduct h.f c.f := by
  obtain ⟨p, h⟩ := c.through
  obtain ⟨u, k⟩ := h x
  obtain ⟨l, lt⟩ := exists_lt u
  obtain ⟨v, g, eq, _⟩ := CollarEmbedding.subcollar_unitSlice b lt (fun _ m => k _ m.2)
  exact ⟨v, id, g, eq⟩

lemma compress (H : PhasedComparison R A) (b : CylinderOps) (x y : EnhancedSewing.PhasedTangle s) :
    ∃ p, TwoCompress R c.toCollarEmbedding x y b p := by
  obtain ⟨p, h⟩ := c.through
  obtain ⟨d, k⟩ := h x
  obtain ⟨e, u⟩ := h y
  exact ⟨p, TorusCollar.compress H b c.closed (d' := min d e)
    (fun _ l => k _ (lt_min_iff.mp l).1)
    (fun _ l => u _ (lt_min_iff.mp l).2)⟩

def mode (T : SweepSystem R b M) (i : ℤ) (x : EnhancedSewing.PhasedTangle s) :
    (R.C s).cohomHom x x :=
  (c.exists_unitSlice b x).choose.mode T i

lemma mode_eq_of_slice (sound : IndependentOfSlice T) (i : ℤ)
    (h : UnitSlice M b x) (k : FactorsThroughProduct h.f c.f) :
    c.mode T i x = h.mode T i :=
  congrFun (sound c.interior c.toCollarEmbedding _ h (c.exists_unitSlice b x).choose_spec k) i

private lemma shift {I : Type} {C : Morita.IndexedCategory I} {x y u v : I} (e : u = x) (g : v = y)
    {f : C.cohomHom x y} {w : C.cohomHom u v}
    (m : castHom e g w = f)
    {a : C.cohomHom u u} {b : C.cohomHom v v}
    (k : b ⋄ w = w ⋄ a) :
    Morita.castEnd g b ⋄ f = f ⋄ Morita.castEnd e a := by
  cases e; cases g; cases m; exact k

def centralMode (H : PhasedComparison R A) (sound : IndependentOfSlice T) (i : ℤ) :
    Morita.EvenCentralFamily (R.C s) (Morita.denominatorDegree i) where
  val := c.mode T i
  degree _ := UnitSlice.gr _ _ _
  even := even _
  comm {x y} f := by
    obtain ⟨p, d, ox, oy, w, m⟩ := c.compress H b x y
    rw [c.mode_eq_of_slice sound i ⟨p, d.slotL y, oy⟩ w,
      c.mode_eq_of_slice sound i ⟨p, d.slotL x, ox⟩ w]
    exact shift ox oy (m f) (exchange H d (T.gr p i) (even i) f)

lemma placed (H : PhasedComparison R A) (sound : IndependentOfSlice T) (a : UnaryOp s t)
    (h : UnitSlice M b (a.obj x))
    (w : FactorsThroughProduct h.f (a.embedding.f ∘ c.f))
    (i : ℤ) :
    (R.one a).mapCohomology (c.mode T i x) = h.mode T i := by
  rcases w with ⟨k, g, w⟩
  have eq : h.f = a.embedding.f ∘ (c.f ∘ Prod.map k g) := w
  let e : Sweep.TorusCollar M s :=
    ⟨c.f ∘ Prod.map k g,
      a.embedding.preservesOrientation.of_comp_left a.embedding.inj (eq ▸ h.placement.embedding.preservesOrientation),
      Injective.of_comp (f := a.embedding.f) (eq ▸ h.placement.embedding.inj)⟩
  obtain ⟨u, ue, rfl⟩ := UnitSlice.pull a h e eq
  rw [UnitSlice.push_operator H, c.mode_eq_of_slice sound i u ⟨k, g, ue⟩]

lemma reflect_back {H : PhasedComparison R A} {G : Reflection A} (r : H.Reflects G)
    (sy : ReflectionInvariant T) (sound : IndependentOfSlice T)
    (d : ClosedCollar M s.minus)
    (w : FactorsThroughProduct d.f c.f)
    (i : ℤ) (x : EnhancedSewing.PhasedTangle s.minus) :
    (R.unrev s).mapCohomology (d.mode T i x) = c.mode T i x.unminus := by
  obtain ⟨v, u⟩ := d.exists_unitSlice b x
  have k : OppositeOrientation s.minus _ := s.piece.cell.orientation.neg_neg
  rw [d.mode_eq_of_slice sound i v u, c.mode_eq_of_slice (x := x.unminus) sound i (v.reflect k)
    ((show FactorsThroughProduct (v.reflect k).f v.f from ⟨_, _, v.reflect_f k⟩).trans (u.trans w))]
  exact (UnitSlice.reflect_operator r sy v k i).symm

end ClosedCollar
end TorusCollar

end

end OAI.Geometry.ExoticSphere
