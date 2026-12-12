import OAI.Geometry.Skein.Khovanov.RegularProjection
import OAI.Geometry.Skein.Khovanov.Saddle
import OAI.Topology.OrientedCurve

/-!
Choose a generic direction in the projection plane and subdivide the link at its crossings and
critical levels. Successive arcs give a permutation of the vertices.
-/

namespace OAI.Geometry.Skein.Khovanov.PlanarDiagram

open scoped ContDiff _root_.Topology _root_.Manifold Function Matrix
open Function Set Filter Manifold.PartialDiffeomorph _root_.Topology _root_.Manifold
noncomputable section

open DoublePoints StrandCoordinates OAI.Topology.OrientedCurve.Arc
variable {D : FramedCurve} (c d : OrientedStrandChart D) (p : IsCompact D.support)
  {x : DiagramSpace} {r s t u v : ℝ}

lemma increasing {f : ℝ → ℝ} (d : HasDerivAt f r s) (v : 0 < r) :
    ∀ᶠ x in 𝓝 s, (s < x → f s < f x) ∧ (x < s→ f x < f s) := by
  have w := (hasDerivAt_iff_tendsto_slope.mp d).eventually (lt_mem_nhds v)
  rw [eventually_nhdsWithin_iff] at w
  filter_upwards [w] with x j
  by_cases m : x = s; subst x; simp
  have p := (show 0 < slope f s x from j m)
  rw [slope_def_field, div_pos_iff] at p
  constructor <;> intro q <;> obtain (⟨i,j⟩|⟨i,j⟩) := p <;> linarith

lemma transition_increasing (m : s ∈ c.ParameterDomain) (t : c.parametrize s ∈ d.chart.source) :
    ∀ᶠ x in 𝓝 s, (s < x→d.parameter (c.parametrize s) < d.parameter (c.parametrize x)) ∧
      (x < s→ d.parameter (c.parametrize x) < d.parameter (c.parametrize s)) := by
  obtain ⟨L, l, i⟩ := c.tangents_pos_proportional d (c.parametrize_mem_source m) t (c.parametrize_mem_support m); apply increasing ((xCoord.hasFDerivAt.comp (c.parametrize s) (OrientedStrandChart.hasFDerivAt_chart d.chart t)).comp_hasDerivAt s (c.hasDerivAt_parametrize m))
  rw [ContinuousLinearMap.comp_apply, i, map_smul, map_smul]
  have v : d.chart.tangent (c.parametrize s) (d.positiveTangent (c.parametrize s)) = line 1 :=
    (d.chart.tangentIso t).apply_symm_apply _
  rw [v, xCoord_line, smul_eq_mul, mul_one]; exact l

abbrev StrandArc (D : FramedCurve) := Topology.OrientedCurve.Arc D.support (∅ : Set DiagramSpace) ∅

abbrev Parametrizes (d : OrientedStrandChart D) (c : StrandArc D) :=
  c.strand = d.parametrize ∧ Icc c.lo c.hi ⊆ d.ParameterDomain

lemma open_wire {A : Set ℝ} (m : t ∈ c.ParameterDomain) (h : A ∈𝓝 t) :
    c.parametrize '' A ∈ 𝓝[D.support] (c.parametrize t) := by
  have u :=
    (c.parameter_td (c.parametrize_mem_source m)).continuousAt (show A ∈
        𝓝 (c.parameter (c.parametrize t)) from c.parameter_parametrize m|>.symm ▸ h)
  filter_upwards [mem_nhdsWithin_of_mem_nhds u, mem_nhdsWithin_of_mem_nhds
      (c.chart.open_source.mem_nhds (c.parametrize_mem_source m)), self_mem_nhdsWithin] with v u t m
  exact ⟨_, u, c.parametrize_parameter t m⟩

def toArc (t : u < v) (m : Icc u v ⊆ c.ParameterDomain) : StrandArc D where
  strand := c.parametrize
  lo := u
  hi := v
  lt := t
  continuousOn _ h := (c.parametrize_td (m h)).continuousAt.continuousWithinAt
  inj := c.parametrize_inj.mono m
  stays _ h := c.parametrize_mem_support (m h)
  openSubarc_mem_nhds l r s := open_wire c (m (Icc_subset_Icc l r (Ioo_subset_Icc_self s))) (isOpen_Ioo.mem_nhds s)
  avoids_sinks _ := id
  avoids_sources _ := id

lemma eventually_transition (i : s ∈ c.ParameterDomain) (j : r ∈ d.ParameterDomain)
    (h : c.parametrize s = d.parametrize r) :
    ∀ᶠ x in 𝓝 s, (s < x→ r < d.parameter (c.parametrize x)) ∧
      (x < s→ d.parameter (c.parametrize x) < r) ∧
      d.parametrize (d.parameter (c.parametrize x)) = c.parametrize x := by
  have v := h.symm ▸ d.parametrize_mem_source j; have k : d.parameter (c.parametrize s)=r := by rw [h,d.parameter_parametrize j]
  filter_upwards [transition_increasing c d i v, c.domain_open.mem_nhds i, (c.parametrize_td i).continuousAt (d.chart.open_source.mem_nhds v)] with x a w m; rw [k] at a; exact ⟨a.1, a.2, d.parametrize_parameter m (c.parametrize_mem_support w)⟩

lemma eventually_parameter_mem (i : s ∈ c.ParameterDomain) (j : r ∈ d.ParameterDomain)
    (h : c.parametrize s = d.parametrize r) {V} (e : V∈𝓝 r) :
    ∀ᶠ x in 𝓝 s, d.parameter (c.parametrize x) ∈ V :=
      ((d.parameter_td (h.symm ▸ d.parametrize_mem_source j)).continuousAt.comp
        (c.parametrize_td i).continuousAt) (by simpa [h, d.parameter_parametrize j])

lemma common_start {u v : StrandArc D} (p : Parametrizes c u) (m : Parametrizes d v)
    (k : u.startPoint = v.startPoint) :
    (u.openArc ∩ v.openArc).Nonempty := by
  unfold openArc; unfold startPoint at k; rw [p.1, m.1] at k ⊢
  have a := p.2 (left_mem_Icc.mpr u.lt.le); have b := m.2 (left_mem_Icc.mpr v.lt.le)
  obtain ⟨s, d, x, i⟩ := (Eventually.exists (inter_mem (Ioo_mem_nhdsGT u.lt)
    (inter_mem (mem_nhdsWithin_of_mem_nhds (eventually_transition c d a b k)) (mem_nhdsWithin_of_mem_nhds (eventually_parameter_mem c d a b k (gt_mem_nhds v.lt))))))
  exact ⟨_, ⟨s, d, rfl⟩, _, ⟨x.1 d.1, i⟩, x.2.2⟩

lemma common_end {u v : StrandArc D} (p : Parametrizes c u) (m : Parametrizes d v)
    (k : u.endPoint = v.endPoint) :
    (u.openArc ∩ v.openArc).Nonempty := by
  unfold openArc; unfold endPoint at k; rw [p.1, m.1] at k ⊢
  have a := p.2 (right_mem_Icc.mpr u.lt.le); have b := m.2 (right_mem_Icc.mpr v.lt.le)
  obtain ⟨s, d, x, i⟩ := (Eventually.exists (inter_mem (Ioo_mem_nhdsLT u.lt)
    (inter_mem (mem_nhdsWithin_of_mem_nhds (eventually_transition c d a b k)) (mem_nhdsWithin_of_mem_nhds (eventually_parameter_mem c d a b k (lt_mem_nhds v.lt))))))
  exact ⟨_, ⟨s, d, rfl⟩, _, ⟨i, x.2.1 d.2⟩, x.2.2⟩

lemma exists_local_arc (i : x ∈ D.support) :
    ∃ c : OrientedStrandChart D, ∃ v : StrandArc D, Parametrizes c v ∧
      v.openArc∈𝓝[D.support] x := by
  obtain ⟨g, a⟩ := OrientedStrandChart.exists_chart i
  obtain ⟨r, s, d, j⟩ := mem_nhds_iff_exists_Ioo_subset.mp (g.domain_open.mem_nhds (g.parameter_mem a i)); obtain ⟨u, k, v⟩ := exists_between d.1; obtain ⟨z, q, b⟩ := exists_between d.2
  have m : Icc u z ⊆ g.ParameterDomain := fun _ i => j ⟨k.trans_le i.1, i.2.trans_lt b⟩
  refine ⟨g, toArc g (v.trans q) m, ⟨rfl, m⟩ , ?_⟩
  have P : g.parametrize '' Ioo u z∈𝓝[D.support] (g.parametrize (g.parameter x)) :=
    open_wire _ (g.parameter_mem a i) (isOpen_Ioo.mem_nhds ⟨v, q⟩)
  rw [g.parametrize_parameter a i] at P; exact P

def arcCover : Topology.OrientedCurve.ArcCover DiagramSpace where
  K := D.support
  compact := p
  sources := ∅
  sinks := ∅
  sources_subset := empty_subset _
  sinks_subset := empty_subset _
  arcs := {v | ∃ c : OrientedStrandChart D,Parametrizes c v}
  truncate g u v i j m := by obtain ⟨c,l,r⟩ := g; exact ⟨c,l,(Icc_subset_Icc i j).trans r⟩
  covers x h := by
    obtain ⟨c, v, t, u⟩ := exists_local_arc h
    exact ⟨v, ⟨c, t⟩, mem_of_superset u subset_union_left⟩
  overlap_of_same_start p q h := by obtain ⟨c,p⟩ := p; obtain ⟨d,q⟩ := q; exact common_start c d p q h
  overlap_of_same_end p q h := by obtain ⟨c,p⟩ := p; obtain ⟨d,q⟩ := q; exact common_end c d p q h

variable {V : Finset DiagramSpace} {p}

abbrev Subarc (V : Finset DiagramSpace) (p : IsCompact D.support) := (arcCover p).Edge V

lemma start_eq_of_end_eq (a b : Subarc V p) (m : (a.arc.openArc∩b.arc.openArc).Nonempty) :
    a.arc.startPoint = b.arc.startPoint := by
  have h := a.traceSet_eq_of_overlap b m
  have u := b.arc.traceSet_cases (h ▸ a.arc.start_mem_traceSet)
  by_contra! r
  have v := (u.resolve_left (fun j => Set.disjoint_left.mp b.avoids j a.first)).resolve_left r
  obtain ⟨c, k⟩ := a.isEdge; obtain ⟨d, j⟩ := b.isEdge
  unfold startPoint endPoint at v; rw [k.1, j.1] at v
  have t := k.2 (left_mem_Icc.mpr a.arc.lt.le); have T := j.2 (right_mem_Icc.mpr b.arc.lt.le)
  have F := eventually_transition c d t T v
  obtain ⟨s, l, i, J⟩ := (Eventually.exists (inter_mem (Ioo_mem_nhdsGT a.arc.lt)
    (inter_mem (mem_nhdsWithin_of_mem_nhds F) (mem_nhdsWithin_of_mem_nhds (eventually_parameter_mem c d t T v (d.domain_open.mem_nhds T))))))
  have I : c.parametrize s∈ b.arc.traceSet := by rw [← h,traceSet,k.1]; exact mem_image_of_mem (c.parametrize) (Ioo_subset_Icc_self l)
  unfold traceSet at I; rw [j.1] at I; obtain ⟨z, u, W⟩ := I
  have Z := d.parametrize_inj (j.2 u) J (W.trans i.2.2.symm)
  exact not_lt.mpr u.2 ((i.1 l.1).trans_eq Z.symm)

end

end OAI.Geometry.Skein.Khovanov.PlanarDiagram

/-! ## The permutation of arcs of a chosen planar diagram -/

namespace OAI.Geometry.Skein.Khovanov.PlanarDiagram

open scoped ContDiff _root_.Topology _root_.Manifold Function Matrix
open Function Set Filter Manifold.PartialDiffeomorph _root_.Topology _root_.Manifold
noncomputable section

open DoublePoints StrandCoordinates OAI.Topology.OrientedCurve.Arc
variable {D : FramedCurve} (p : IsCompact D.support) (x : DiagramSpace) (V : Finset DiagramSpace)

@[ext] structure ArcSubdivision (D : FramedCurve) where
  compact : IsCompact D.support
  vertices : Finset DiagramSpace
  mesh : (arcCover compact).Mesh vertices

namespace ArcSubdivision

include p in
theorem exists_extension {V : Finset DiagramSpace} (t : (V : Set DiagramSpace) ⊆ D.support) :
    ∃ z : ArcSubdivision D, V ⊆ z.vertices := by
  classical
  obtain ⟨m, u⟩ := (arcCover p).has_mesh
  refine ⟨ ⟨p, V∪m, ?_⟩, Finset.subset_union_left⟩
  refine ⟨by change (↑(V∪m) : Set DiagramSpace) ⊆ D.support; simpa using (Set.union_subset t u.sub), ?_⟩
  intro x p; obtain ⟨a, q, i, m, v⟩ := u.choose p; exact ⟨a, q, i, Finset.mem_union_right V m, Finset.mem_union_right V v⟩

variable (z : ArcSubdivision D)

abbrev Vertex := (z.vertices : Type)
local instance : DecidableEq (Vertex z) := Classical.decEq _
lemma mem (x : Vertex z) : x.val ∈ D.support := z.mesh.sub x.prop

abbrev Edge := Subarc z.vertices z.compact

def arc (x : z.Vertex) : z.Edge := (z.mesh.source x.val (show x.val ∈ _ from ⟨x.prop, id⟩)).choose

@[simp] lemma start_eq (x : z.Vertex) : (z.arc x).arc.startPoint = x.val :=
  (z.mesh.source x.val (show x.val ∈ _ from ⟨x.prop, id⟩)).choose_spec

def receiver (x : z.Vertex) : z.Vertex := ⟨(z.arc x).arc.endPoint, (z.arc x).last⟩

def startVertex (a : z.Edge) := (show z.Vertex from ⟨a.arc.startPoint,a.first⟩)

lemma bijective : Bijective z.receiver := by
  constructor
  · intro x y h
    apply Subtype.ext; rw [← z.start_eq x, ← z.start_eq y]; exact (z.arc x).start_eq_of_end_eq _ (congrArg Subtype.val (show (z.receiver x) = z.receiver y from h))
  intro x; obtain ⟨a, k⟩ := z.mesh.sink x.val (show x.val ∈ _ from ⟨x.prop, id⟩)
  refine ⟨z.startVertex a, Subtype.ext (((z.arc _).end_eq_of_start_eq a
          (z.start_eq (z.startVertex a))).trans k)⟩

def next : Equiv.Perm z.Vertex := Equiv.ofBijective _ z.bijective

@[simp] lemma end_eq_next (x : z.Vertex) : (z.arc x).arc.endPoint = (z.next x).val := rfl

lemma ne_next (x : z.Vertex) : x ≠ z.next x :=
  fun h => (z.arc x).arc.endpoints_ne (by rw [end_eq_next, start_eq]; exact congrArg Subtype.val h)

abbrev cord (x : z.Vertex) : StrandArc D := (z.arc x).arc

def chart (x : Vertex z) : OrientedStrandChart D := (z.arc x).isEdge.choose

lemma chart_parametrizes (x : Vertex z) : Parametrizes (z.chart x) (z.arc x).arc :=
  (z.arc x).isEdge.choose_spec

lemma strand_eq_chart (x : Vertex z) : (z.arc x).arc.strand = (z.chart x).parametrize :=
  (z.chart_parametrizes x).1

lemma interval_subset (x : Vertex z) :
    Icc (z.arc x).arc.lo (z.arc x).arc.hi ⊆ (z.chart x).ParameterDomain :=
  (z.chart_parametrizes x).2

/-- Every point of the entire smooth link is carried. Really. -/
lemma exists_open_arc {x : DiagramSpace} (p : x ∈ D.support) (g : x ∉ z.vertices) :
    ∃ k : z.Vertex, x ∈ (z.cord k).openArc := by
  obtain ⟨a, q, i, k, h⟩ := z.mesh.choose p
  have j : x∈a.openArc := i.resolve_right (by rintro (t|t); exacts [t.1,t.1])
  obtain ⟨y, i', rfl⟩ := j
  let L := Ico a.lo y ∩ a.strand ⁻¹' (z.vertices : Set DiagramSpace); let R := Ioc y a.hi ∩ a.strand ⁻¹' (z.vertices : Set DiagramSpace)
  obtain ⟨r, d, e⟩ := Set.exists_max_image L id
    (Topology.OrientedCurve.ArcCover.Mesh.finite a z.vertices (Ico_subset_Icc_self.trans (Icc_subset_Icc le_rfl i'.2.le))) ⟨a.lo, left_mem_Ico.mpr i'.1, k⟩
  obtain ⟨s, f, v⟩ := Set.exists_min_image R id
    (Topology.OrientedCurve.ArcCover.Mesh.finite a z.vertices (Ioc_subset_Icc_self.trans (Icc_subset_Icc i'.1.le le_rfl))) ⟨a.hi, right_mem_Ioc.mpr i'.2, h⟩
  let A : z.Edge := {
    arc := a.restrict d.1.1 f.1.2 (d.1.2.trans f.1.1)
    isEdge := (arcCover z.compact).truncate q d.1.1 f.1.2 _
    first := d.2
    last := f.2
    avoids := disjoint_left.mpr (by
      rintro _ ⟨t, q, rfl⟩ p
      rcases lt_trichotomy t y with j|j|j
      · exact ((show t ≤ r from e t (show t ∈ L from ⟨⟨d.1.1.trans q.1.le, j⟩, p⟩))).not_gt q.1
      · subst t; exact g p
      exact ((show s ≤ t from v t (show t ∈ R from ⟨⟨j, q.2.le.trans f.1.2⟩, p⟩))).not_gt q.2) }
  have h : a.strand y ∈ (z.arc (z.startVertex A)).arc.traceSet :=
    (A.traceSet_eq_of_overlap (z.arc (z.startVertex A))
    ((arcCover z.compact).overlap_of_same_start A.isEdge (z.arc (z.startVertex A)).isEdge (z.start_eq (z.startVertex A)).symm)) ▸
      A.arc.openArc_traceSet ⟨y, ⟨d.1.2, f.1.1⟩, rfl⟩
  refine ⟨_, (((z.arc (z.startVertex A)).arc.traceSet_cases h).resolve_right ?_)⟩
  rintro (t|t); exacts [g (t ▸ (z.arc _).first),g (t ▸ (z.arc _).last)]

lemma exists_arc {x : DiagramSpace} (p : x ∈ D.support) :
    ∃ t : z.Vertex, x ∈ (z.cord t).traceSet := by
  classical
  by_cases m : x ∈ z.vertices
  · let t : z.Vertex := ⟨x, m⟩
    use t; rw [← show startPoint (z.cord t) = x from z.start_eq t]; exact (z.cord t).start_mem_traceSet
  obtain ⟨q, u⟩ := z.exists_open_arc p m; exact ⟨q, (z.cord q).openArc_traceSet u⟩

lemma apart (u v : Vertex z) (q : u ≠ v) : Disjoint (z.cord u).openArc (z.cord v).openArc :=
  disjoint_left.mpr fun x i j => q (Subtype.ext ((z.start_eq _).symm.trans
        ((start_eq_of_end_eq (z.arc u) (z.arc v) ⟨x, i, j⟩).trans (z.start_eq _))))

lemma interior_avoids_vertices (u : Vertex z) :
    Disjoint (z.cord u).openArc (z.vertices : Set DiagramSpace) :=
  (z.arc u).avoids

end ArcSubdivision

end

end OAI.Geometry.Skein.Khovanov.PlanarDiagram

/-! Morse height for which no crossing vertex is critical. -/

namespace OAI.Geometry.Skein.Khovanov.PlanarDiagram

open scoped ContDiff _root_.Topology _root_.Manifold Function Matrix
open Function Set Filter Manifold.PartialDiffeomorph _root_.Topology _root_.Manifold
noncomputable section

open DoublePoints StrandCoordinates OAI.Topology.OrientedCurve.Arc RegularProjection MeasureTheory
variable {D : FramedCurve} (c : OrientedStrandChart D) (q : RegularXY D)

abbrev Shear := ℝ

def shearedX (a : Shear) : ℂ →L[ℝ] ℝ := Complex.reCLM+a • Complex.imCLM

def yCoord := Complex.imCLM

lemma shearedX_apply (a : Shear) (x : ℂ) : shearedX a x = x.re+a*x.im := rfl

lemma shearedCoord_ext (a : Shear) {x y : ℂ} :
    x = y ↔ shearedX a x = shearedX a y ∧ yCoord x = yCoord y := by
  refine ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun ⟨m, v⟩ => Complex.ext ?_ v⟩; rw [shearedX_apply, shearedX_apply, show x.im = y.im from v] at m; linarith

def criticalDirection (x : ℂ) : Shear := -(x.re/x.im)

lemma eq_criticalDirection {a : Shear} {x : ℂ} (e : x ≠ 0) (h : shearedX a x = 0) :
    x.im ≠ 0 ∧ a = criticalDirection x := by
  rw [shearedX_apply] at h
  have i : x.im≠0 := by intro p; exact e (Complex.ext (by simpa [p] using h) p)
  refine ⟨i, ?_⟩; unfold criticalDirection; rw [← neg_div, eq_div_iff i]; linarith

def CriticalAt (a : Shear) (p : DiagramSpace) :=
  p ∈ D.support ∧ shearedX a (XY (positiveTangent D p)) = 0

variable {a : Shear} {p : DiagramSpace} {t : ℝ}

lemma critical_iff (i : p ∈ c.chart.source) (m : p ∈ D.support) :
    CriticalAt a p (D := D) ↔ shearedX a (projectedTangent c p) = 0 := by
  obtain ⟨s, v, w⟩ := positiveTangent_proportional c m i; unfold CriticalAt; rw [and_iff_right m, w, map_smul, map_smul]; exact smul_eq_zero.trans (or_iff_right (Ne.symm v.ne))

abbrev criticalSet (D : FramedCurve) (a : Shear) := Set.ofPred (@CriticalAt D a)

def projectedVelocity (t : ℝ) := projectedTangent c (c.parametrize t)

lemma projectedVelocity_smooth (h : t ∈ c.ParameterDomain) :
    ContDiffAt ℝ ∞ (projectedVelocity c) t := by
  have m : ContDiffAt ℝ ∞ (projectedCurve c) t := (plane_smooth c h).self_of_nhds
  apply ((m.fderiv_right (m:=∞) (by simp)).clm_apply (contDiffAt_const
        (c := (1 : ℝ))))|>.congr_of_eventuallyEq
  exact (c.domain_open.eventually_mem h).mono fun x t => ((hasDerivAt_projectedCurve c
        t).deriv).symm

lemma eventually_on_support {x} {A : DiagramSpace → Prop} (p : x ∈ c.chart.source)
    (_v : x ∈ D.support) (h : ∀ᶠ t in 𝓝 (c.parameter x), A (c.parametrize t)) :
    ∀ᶠ y in 𝓝 x, y ∈ D.support → A y := by
  filter_upwards [(c.parameter_td p).continuousAt.eventually h,
      c.chart.open_source.mem_nhds p] with y h t u
  exact c.parametrize_parameter t u ▸ h

lemma eventually_regular (m : p ∈ D.support) (v : ¬CriticalAt a p (D := D)) :
    ∀ᶠ y in 𝓝 p, ¬CriticalAt a y (D := D) := by
  obtain ⟨c, i⟩ := OrientedStrandChart.exists_chart m
  have u : shearedX a (projectedTangent c p) ≠ 0 := mt (critical_iff c i m).mpr v
  have L : ∀ᶠ t in 𝓝 (c.parameter p), ¬CriticalAt a (c.parametrize t) (D := D) := by
    have b : shearedX a (projectedVelocity c (c.parameter p))≠0 := by unfold projectedVelocity; rw [c.parametrize_parameter i m]; exact u
    filter_upwards [(c.domain_open.eventually_mem (c.parameter_mem i m)),
        ((shearedX a).continuous.continuousAt.comp (projectedVelocity_smooth c
            (c.parameter_mem i m)).continuousAt).eventually (isOpen_ne.mem_nhds b)] with y i v
    exact mt (critical_iff c (c.parametrize_mem_source i) (c.parametrize_mem_support i)).mp v
  filter_upwards [eventually_on_support c (A := fun x => ¬CriticalAt a x (D := D)) i m L] with y t
  exact fun g => t g.1 g

lemma null_critical_values {G : ℝ→ℝ} {S : Set ℝ} (v : ∀ x ∈ S, DifferentiableAt ℝ G x)
    (t : ∀ x ∈ S, deriv G x = 0) :
    volume (G '' S) = 0 := by
  apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero _ (f' := fderiv ℝ _)
    (fun x k => ((v x k).hasFDerivAt).hasFDerivWithinAt)
  intro x p; change LinearMap.det ((fderiv ℝ G x).toLinearMap) = 0; rw [LinearMap.det_ring]; exact t x p

include q in
lemma ae_isolated_critical :
    ∀ᵐ a : Shear, ∀ (p : DiagramSpace), p ∈ c.chart.source→p ∈ criticalSet D a → ∀ᶠ x in 𝓝 p,
      x ∈ criticalSet D a → x = p := by
  let f := criticalDirection ∘ projectedVelocity c
  have i (r : ℝ) (e : r ∈ c.ParameterDomain) (v : (projectedVelocity c r).im ≠ 0) :
      ContDiffAt ℝ ∞ f r := by
    apply (ContDiffAt.comp (f := projectedVelocity c) r ?_ (projectedVelocity_smooth c e)); exact ((Complex.reCLM.contDiff.contDiffAt.div Complex.imCLM.contDiff.contDiffAt v).neg)
  let K := criticalSet D; let S : Set ℝ := {r | r∈ c.ParameterDomain ∧ (projectedVelocity c r).im≠0 ∧ deriv f r=0}
  have v : volume (f '' S) = 0 :=
    PlanarDiagram.null_critical_values (fun x e => (i x e.1 e.2.1).differentiableAt (by simp))
      (fun x e => e.2.2)
  have T : ∀ᵐ a : ℝ, a ∉ f '' S :=
    ae_iff.mpr (by simpa only [Classical.not_not, ofPred_mem_eq] using v)
  filter_upwards [T] with a v p t k; let r := c.parameter p; have h := c.parameter_mem t k.1; have m := c.parametrize_parameter t k.1
  have L x (i : x ∈ c.ParameterDomain) (p : c.parametrize x ∈ criticalSet D a) :
      (projectedVelocity c x).im ≠ 0 ∧ f x = a := by
    have g := (critical_iff c (c.parametrize_mem_source i) (c.parametrize_mem_support i)).1 p
    have e := eq_criticalDirection (projectedTangent_ne_zero q c (c.parametrize_mem_source i) (c.parametrize_mem_support i)) g; exact ⟨e.1, e.2.symm⟩
  have b := L r h (m.symm ▸ k)
  have a' : deriv f r ≠ 0 := fun t => v ⟨r, ⟨h, b.1, t⟩, b.2⟩
  obtain ⟨P, d, j⟩ := trans_near (E := ℝ) (F := ℝ) rfl (G := f)
    (((c.domain_open.eventually_mem h).and ((Complex.imCLM.continuous.continuousAt.comp (projectedVelocity_smooth c h).continuousAt).eventually (isOpen_ne.mem_nhds b.1))).mono (fun x p => i x p.1 p.2))
    (((i r h b.1).differentiableAt (by simp)).hasDerivAt.hasFDerivAt) (fun x q => (smul_eq_zero.mp q).resolve_right a')
  filter_upwards [c.chart.open_source.mem_nhds t, (c.parameter_td t).continuousAt.eventually
      (P.open_source.eventually_mem d)] with x i u v
  have j' := c.parametrize_parameter i v.1
  have t := L _ (c.parameter_mem i v.1) (j'.symm ▸ v); exact j'.symm.trans ((congrArg c.parametrize (P.injOn_source u d ((j u).symm.trans (t.2.trans (b.2.symm.trans (j d)))))).trans m)

structure GenericDirection (D : FramedCurve) where
  shear : Shear
  critical_finite : (criticalSet D shear).Finite
  regular_crossings {p q : DiagramSpace} : DoublePoint p q (D := D) → p ∉ criticalSet D shear

include q in
theorem exists_genericDirection (p : IsCompact D.support) : Nonempty (GenericDirection D) := by
  obtain ⟨v, h⟩ :=
    p.elim_finite_subcover (fun c : OrientedStrandChart D => c.chart.source)
      (fun c => c.chart.open_source) (fun x p => mem_iUnion.mpr
        (OrientedStrandChart.exists_chart p))
  have f :
      ∀ᵐ a : Shear, ∀ c ∈ v, ∀ (p : DiagramSpace), p ∈ c.chart.source→p ∈ criticalSet D a →
        ∀ᶠ x in 𝓝 p, x ∈ criticalSet D a → x = p :=
    v.eventually_all.mpr (fun c _ => ae_isolated_critical c q)
  have s (x : DiagramSpace) : ∀ᵐ a : Shear, x ∉ criticalSet D a := by
    by_cases m : x ∈ D.support; swap; exact .of_forall fun a h => m h.1
    obtain ⟨c, i⟩ := OrientedStrandChart.exists_chart m
    rw [ae_iff]; refine measure_mono_null (fun a (t : ¬x ∉ criticalSet D a) => ?_) (measure_singleton (μ := volume) (criticalDirection (projectedTangent c x)))
    exact (eq_criticalDirection (projectedTangent_ne_zero q c i m)
        ((critical_iff c i m).1 (of_not_not t))).2
  have t : ∀ᵐ a : Shear, ∀ x ∈ pairs D, x.1 ∉ criticalSet D a := by
    exact ae_ball_iff (finite p q|>.countable) |>.mpr (fun w _ => s _)
  obtain ⟨a, f, g⟩ := (f.and t).exists
  have m : IsCompact (criticalSet D a) := by
    have u : closure (criticalSet D a) ⊆ D.support := closure_minimal (fun x i => i.1) p.isClosed
    refine p.of_isClosed_subset (closure_eq_iff_isClosed.mp
        (le_antisymm (fun x k => ?_) subset_closure)) (fun x i => i.1)
    by_contra! t; obtain ⟨x, v, h⟩ := mem_closure_iff_nhds.mp k (criticalSet D a)ᶜ (eventually_regular (u k) t); exact v h
  have := isCompact_iff_compactSpace.mp m
  have : DiscreteTopology (criticalSet D a) := discreteTopology_subtype_iff'.mpr (fun x k => by
    obtain ⟨c, i, j⟩ := mem_iUnion₂.mp (h k.1)
    obtain ⟨U, d, w, v⟩ := mem_nhds_iff.mp (f c i x j k)
    exact ⟨U, w, Subset.antisymm (fun x (s : x ∈ _ ∩ criticalSet D a) => d s.1 s.2) (singleton_subset_iff.mpr ⟨v, k⟩)⟩)
  exact ⟨a,finite_coe_iff.mp finite_of_compact_of_discrete,fun {x y} e=> g (x,y) e⟩ -- Nonempty angle or structure fields.

end

end OAI.Geometry.Skein.Khovanov.PlanarDiagram

namespace OAI.Geometry.Skein.Khovanov.PlanarDiagram

open scoped ContDiff _root_.Topology _root_.Manifold Function Matrix
open Function Set Filter Manifold.PartialDiffeomorph _root_.Topology _root_.Manifold
noncomputable section

open DoublePoints StrandCoordinates OAI.Topology.OrientedCurve.Arc RegularProjection MeasureTheory
variable {D : FramedCurve} (a : GenericDirection D) (V : ArcSubdivision D) (N : RegularXY D)

namespace Height

variable (x : ArcSubdivision.Vertex V) {s : ℝ}

abbrev height := (shearedX a.shear).comp XY

abbrev sectionX (s : ℝ) := D.support ∩ height a ⁻¹' {s}

abbrev route := (V.arc x).arc.strand

abbrev read := height a ∘ (V.arc x).arc.strand

abbrev lo := (V.arc x).arc.lo

abbrev hi := (V.arc x).arc.hi

abbrev domain := Icc (lo V x) (hi V x)

abbrev middle := Ioo (lo V x) (hi V x)

lemma lo_lt_hi : lo V x < hi V x := (V.arc x).arc.lt

lemma height_continuous : ContinuousOn (read a V x) (domain V x) :=
  (height a).continuous.comp_continuousOn (V.arc x).arc.continuousOn

abbrev ContainsCriticalSet : Prop := criticalSet D a.shear ⊆ (V.vertices : Set DiagramSpace)

variable (u : ContainsCriticalSet a V)
include u
lemma nonzero_deriv (p : s ∈ middle V x) : ∃ w : ℝ, w ≠ 0 ∧ HasDerivAt (read a V x) w s := by
  let c := V.chart x
  have i : s ∈ c.ParameterDomain := V.interval_subset x (Ioo_subset_Icc_self p)
  have h : ¬ CriticalAt a.shear (c.parametrize s) (D := D) :=
    fun g => (Set.disjoint_left.mp (V.interior_avoids_vertices x) (show c.parametrize s ∈
          (V.cord x).openArc from ⟨s, p, congrFun (V.strand_eq_chart x) s⟩) (u g))
  refine ⟨_, mt (critical_iff (a := a.shear) c (c.parametrize_mem_source i)
        (c.parametrize_mem_support i)).mpr h, ?_⟩
  unfold read; rw [V.strand_eq_chart]
  exact (shearedX a.shear).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_projectedCurve c i)

lemma read_inj : InjOn (read a V x) (domain V x) := by
  let f := read a V x
  have h (t z) (e : t ∈ domain V x) (j : z ∈ domain V x) (i : t < z) : f t ≠ f z := by
    intro k
    let A t (p : t ∈ middle V x) := nonzero_deriv a V x u p
    have c t (p : t ∈ middle V x) : HasDerivAt f (deriv f t) t :=
      (A t p).choose_spec.2.differentiableAt.hasDerivAt
    have v : Ioo t z ⊆ middle V x := Ioo_subset_Ioo e.1 j.2
    obtain ⟨a, p, g⟩ :=
      exists_hasDerivAt_eq_zero i ((height_continuous _ _ _).mono (Icc_subset_Icc e.1 j.2)) k
        (fun t p => c t (v p))
    have m := (A a (v p)).choose_spec; rw [m.2.deriv] at g; exact m.1 g
  intro x p y e j; exact le_antisymm (le_of_not_gt (fun s => h y x e p s j.symm)) (le_of_not_gt (fun s => h x y p e s j))

lemma section_finite : (sectionX a s).Finite := by
  let r (x : ArcSubdivision.Vertex V) := sectionX a s∩ (V.cord x).traceSet
  refine Set.Finite.subset (s:=⋃ x, r x) (Set.finite_iUnion (fun x => Set.Subsingleton.finite ?_))
    (fun x (g : x ∈ sectionX a s) => ?_)
  · rintro x ⟨c, z, i, rfl⟩ y ⟨g, t, b, rfl⟩
    have h : z = t :=
      (read_inj a V _ u) i b (Eq.trans (show read a V _ z = s from c.2)
          (Eq.symm (show read a V _ t = s from g.2)))
    rw [h]
  obtain ⟨v, m⟩ := V.exists_arc g.1; exact mem_iUnion.mpr ⟨v, g, m⟩

end Height
open Height

structure ColumnSubdivision (D : FramedCurve) extends ArcSubdivision D where
  direction : GenericDirection D
  regular : RegularXY D
  containsCritical : ContainsCriticalSet direction toArcSubdivision
  containsCrossings : Prod.fst '' pairs D ⊆ (vertices : Set DiagramSpace)
  fullColumn (x : ArcSubdivision.Vertex toArcSubdivision) : sectionX direction (height direction x.val) ⊆ (vertices : Set DiagramSpace)

namespace ColumnSubdivision
include N a
lemma exists_subdivision (Q : IsCompact D.support) :
    ∃ e : ColumnSubdivision D, e.direction = a := by
  classical
  have p := Set.Finite.union a.critical_finite ((finite Q N).image Prod.fst)
  obtain ⟨z, X⟩ := ArcSubdivision.exists_extension Q (V := p.toFinset) (by
    rw [Set.Finite.coe_toFinset]; rintro x (q|⟨s,q,rfl⟩); exacts [q.1,q.1.1])
  have T : ContainsCriticalSet a z ∧ Prod.fst '' pairs D ⊆ (z.vertices : Set DiagramSpace) := by
    have m : criticalSet D a.shear ∪ Prod.fst '' pairs D ⊆ (z.vertices:Set DiagramSpace) := by rw [← p.coe_toFinset]; exact X
    exact union_subset_iff.mp m
  let F (x : z.Vertex) := sectionX a (height a x.val)
  have H := Set.finite_iUnion (fun x : z.Vertex => (show (F x).Finite from section_finite a z T.1))
  let V := H.toFinset
  have a' {x : DiagramSpace} : x ∈ V ↔ ∃ q : z.Vertex, x ∈ sectionX a (height a q.val) :=
    Iff.trans H.mem_toFinset (mem_iUnion)
  have k : z.vertices ⊆ V := fun x m => a'.2 ⟨⟨x, m⟩, z.mesh.sub m, rfl⟩
  have he : (arcCover Q).Mesh V := {
    sub x m := by obtain ⟨s,w⟩ := a'.mp m; exact w.1
    choose p := by obtain ⟨c,q,i,j,b⟩ := z.mesh.choose p; exact ⟨c,q,i,k j,k b⟩ }
  let t : ArcSubdivision D := ⟨Q, V, he⟩
  refine ⟨{ toArcSubdivision := t
            direction := a
            regular := N
            containsCritical := fun x p => k (T.1 p)
            containsCrossings := fun x p => k (T.2 p)
            fullColumn := fun x y h => ?_ }, rfl⟩
  obtain ⟨p, q⟩ := a'.1 x.prop; exact a'.2 ⟨_, h.1, (show height a y = height a p.val from Eq.trans h.2 q.2)⟩

end ColumnSubdivision

end

end OAI.Geometry.Skein.Khovanov.PlanarDiagram
