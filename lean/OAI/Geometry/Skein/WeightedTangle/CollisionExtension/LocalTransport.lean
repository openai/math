import OAI.Geometry.Skein.WeightedTangle.CrossingTransport

/-!
Local transport relations on convex parameter neighborhoods glue to a transport between any two
endpoints.
-/

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)
open _root_.CategoryTheory
variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

open Manifold.TangentOrientation Manifold.Cutting Crossing

namespace CollisionExtension
variable {X Y : Labels} {g : Prop}

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
variable {C : Interpretation X} {W : FunctorialAction C} {D : Transport W True}
  {E : Interpretation Y} {V : FunctorialAction E} {D' : Transport V True}

structure Endpoints (X : Labels) (M : Manifold.Collars.CollaredPiece 2) where
  site : WeightedTangle.Site M
  sourceTerm : ClosedTerm X False site
  targetTerm : ClosedTerm X False site

abbrev endpointsOf {s : WeightedTangle.Site M} (x y : ClosedTerm X False s) : Endpoints X M :=
  ⟨s, x, y⟩

namespace Endpoints
variable (a : Endpoints X M)

def Regular : Prop := DisjointWeights a.sourceTerm.profile ∧ DisjointWeights a.targetTerm.profile

abbrev source (h : a.Regular) := a.sourceTerm.valid h.left

abbrev target (h : a.Regular) := a.targetTerm.valid h.right

abbrev hom (C : Interpretation X) (h : a.Regular) := C.complex (a.source h) (a.target h)

abbrev line (C : Interpretation X) (h : a.Regular) := C.arrow (a.source h) (a.target h)

abbrev Span (h : a.Regular) := Ends (C := C) (a.source h) (a.target h)

end Endpoints

def BundledArrow (C : Interpretation X) (M : Manifold.Collars.CollaredPiece 2) :=
  Σ s : WeightedTangle.Site M, Arrow C s

abbrev pack {s : WeightedTangle.Site M} (u : Arrow C s) : BundledArrow C M := ⟨s, u⟩

def tag (a : Endpoints X M) (C : Interpretation X) (h : a.Regular)
    (u : Morita.Cohomology (a.hom C h)) :=
  pack (a.line C h u)

variable {s t : WeightedTangle.Site M} {a b c : Endpoints X M}

lemma pack_inj : Injective (pack (C := C) (s := s)) := by intro _ _ h; cases h; rfl

lemma tag_inj (h : a.Regular) : Injective (tag a C h) :=
  pack_inj.comp (C.arrow_injective ..)

def AtEndpoints (a : Endpoints X M) (u : BundledArrow C M) : Prop :=
  ∃ h i, tag a C h i = u

lemma bundled_at_endpoints (h : a.Regular) {u} (e : a.Span (C := C) h u) :
    AtEndpoints a (pack u) := by
  obtain ⟨i, rfl⟩ := e.rep
  exact ⟨h, i, rfl⟩

abbrev ArrowRelation (C : Interpretation X) (M : Manifold.Collars.CollaredPiece 2) :=
  BundledArrow C M → BundledArrow C M → Prop

structure TransportRelation (a b : Endpoints X M) (R : ArrowRelation C M) : Prop where
  start {u v} : R u v → AtEndpoints a u
  finish {u v} : R u v → AtEndpoints b v
  unique {u v w} : R u v → R u w → v = w
  map (h : a.Regular) (k : b.Regular) :
    ∃ f : Morita.CohomologyMap (a.hom C h) (b.hom C k),
      ∀ u, R (tag a C h u) (tag b C k (f u))

def identityRelation (C : Interpretation X) (a : Endpoints X M) : ArrowRelation C M :=
  fun u v => AtEndpoints a u ∧ u = v

lemma identityRelation_transportRelation (C : Interpretation X) (a : Endpoints X M) :
    TransportRelation a a (identityRelation C a) :=
  ⟨And.left, fun h => h.2 ▸ h.1, fun h k => h.2.symm.trans k.2,
    fun h _ => ⟨.id _, fun _ => ⟨⟨h, _, rfl⟩, rfl⟩⟩⟩

def composeRelation (R S : ArrowRelation C M) : ArrowRelation C M :=
  fun u w => ∃ v, R u v ∧ S v w

lemma composeRelation_assoc (R S T : ArrowRelation C M) :
    composeRelation (composeRelation R S) T = composeRelation R (composeRelation S T) := by unfold composeRelation; ext; grind

abbrev relates (R : ArrowRelation C M) (u : Arrow C s) (v : Arrow C t) :=
  R (pack u) (pack v)

namespace TransportRelation
variable {R S T : ArrowRelation C M} (m : TransportRelation a b R)

lemma compose (m : TransportRelation a b R) (n : TransportRelation b c S) (k : b.Regular) :
    TransportRelation a c (composeRelation R S) where
  start := fun ⟨_, h, _⟩ => m.start h
  finish := fun ⟨_, _, h⟩ => n.finish h
  unique := fun ⟨_, h, i⟩ ⟨_, j, l⟩ => n.unique ((m.unique h j) ▸ i) l
  map p q := by
    obtain ⟨f, h⟩ := m.map p k
    obtain ⟨g, j⟩ := n.map k q
    exact ⟨g.comp f, fun u => ⟨_, h u, j _⟩⟩

include m

lemma left : composeRelation (identityRelation C a) R = R := by
  ext
  exact ⟨by rintro ⟨_, ⟨_, rfl⟩, h⟩; exact h, fun h => ⟨_, ⟨m.start h, rfl⟩, h⟩⟩

lemma right : composeRelation R (identityRelation C b) = R := by
  ext
  exact ⟨by rintro ⟨_, h, _, rfl⟩; exact h, fun h => ⟨_, h, m.finish h, rfl⟩⟩

lemma equal (n : TransportRelation a b S) (i : R ≤ S) : R = S := by
  apply le_antisymm i
  intro u v h
  obtain ⟨p, x, rfl⟩ := n.start h
  obtain ⟨q, _⟩ := n.finish h
  obtain ⟨_, k⟩ := m.map p q
  exact (n.unique (i _ _ (k x)) h) ▸ k x

lemma equalRelates (n : TransportRelation a b S)
    (i : ∀ (_ : a.Regular) (_ : b.Regular)
      (u : Arrow C a.site) (v : Arrow C b.site), relates R u v → relates S u v) :
    R = S := by
  apply m.equal n
  intro u v h
  obtain ⟨p, x, rfl⟩ := m.start h
  obtain ⟨q, y, rfl⟩ := m.finish h
  exact i p q _ _ h

lemma factor {u : Arrow C s} {w : Arrow C t} (h : relates (composeRelation R S) u w) :
    ∃ v : Arrow C b.site, relates R u v ∧ relates S v w := by
  obtain ⟨_, j, k⟩ := h
  obtain ⟨_, _, rfl⟩ := m.finish j
  exact ⟨_, j, k⟩

lemma grade {u : Arrow C a.site} {v : Arrow C b.site} {d} (h : relates R u v)
    (g : u.grade d) : v.grade d := by
  obtain ⟨p, x, e⟩ := m.start h
  obtain ⟨q, _⟩ := m.finish h
  obtain ⟨f, k⟩ := m.map p q
  rw [← pack_inj e] at h g
  rw [← pack_inj (m.unique (k x) h)]
  exact f.map_degree g

def send (i : a.Regular) (j : b.Regular) := (m.map i j).choose

lemma sent (i : a.Regular) (j : b.Regular) (u) :
    relates R (a.line C i u) (b.line C j (m.send i j u)) :=
  (m.map i j).choose_spec u

lemma tracks (i : a.Regular) (j : b.Regular) {u v}
    (h : relates R (a.line C i u) (b.line C j v)) :
    m.send i j u = v :=
  tag_inj _ (m.unique (m.sent i j u) h)

end TransportRelation

def bundleRelation (R : Arrow C s → Arrow C t → Prop) : ArrowRelation C M :=
  fun x y => ∃ u v, R u v ∧ pack u = x ∧ pack v = y

lemma smoothNormalization {R : Arrow C s → Arrow C t → Prop} {u v} :
    relates (bundleRelation R) u v ↔ R u v :=
  ⟨by rintro ⟨_, _, h, e, f⟩; rwa [← pack_inj e, ← pack_inj f], fun h => ⟨_, _, h, rfl, rfl⟩⟩

lemma bundleRelation_transportRelation (R : Arrow C a.site → Arrow C b.site → Prop)
    (e : ∀ {u v}, R u v → AtEndpoints a (pack u) ∧ AtEndpoints b (pack v))
    (e' : ∀ {u v w}, R u v → R u w → v = w)
    (j : ∀ p q, ∃ f : Morita.CohomologyMap (a.hom C p) (b.hom C q),
      ∀ i, R (a.line C p i) (b.line C q (f i))) :
    TransportRelation a b (bundleRelation R) where
  start := by rintro _ _ ⟨_,_,h,rfl,_⟩; exact (e h).1
  finish := by rintro _ _ ⟨_,_,h,_,rfl⟩; exact (e h).2
  unique := by
    rintro _ _ _ ⟨_, _, h, rfl, rfl⟩ ⟨_, _, k, g, rfl⟩
    exact congrArg pack (e' h ((pack_inj g) ▸ k))
  map p q := by
    obtain ⟨f, k⟩ := j p q
    exact ⟨f, fun i => smoothNormalization.mpr (k i)⟩

def RespectsComposition (s t : WeightedTangle.Site M) (R S T : ArrowRelation C M) :=
  ∀ {u u' : Arrow C s} {v v' : Arrow C t},
    relates R u v → relates S u' v' → relates T (u * u') (v * v')

lemma RespectsComposition.compose {r : WeightedTangle.Site M} {x y z : ClosedTerm X False t}
    {R S T R' S' T' : ArrowRelation C M}
    (h : RespectsComposition s t R S T) (k : RespectsComposition t r R' S' T')
    (m : TransportRelation a (endpointsOf y z) R) (n : TransportRelation b (endpointsOf x y) S) :
    RespectsComposition s r (composeRelation R R') (composeRelation S S')
      (composeRelation T T') := by
  intro _ _ _ _ i j
  obtain ⟨_, i, i'⟩ := m.factor i
  obtain ⟨_, j, j'⟩ := n.factor j
  exact ⟨_, h i j, k i' j'⟩

variable {s' t' : WeightedTangle.Site N}

def Acts (W : FunctorialAction C) (A : Context X True s s') (B : Context X True t t')
    (R : ArrowRelation C M) (T : ArrowRelation C N) :=
  ∀ {u v d}, relates R u v → u.grade d → relates T (W.applyContext A u) (W.applyContext B v)

lemma Acts.compose {r : WeightedTangle.Site M} {r' : WeightedTangle.Site N}
    {A : Context X True a.site s'}
    {B : Context X True b.site t'} {G : Context X True r r'} {R S T U}
    (h : Acts W A B R T) (k : Acts W B G S U) (m : TransportRelation a b R) :
    Acts W A G (composeRelation R S) (composeRelation T U) := by
  intro _ _ _ i d
  obtain ⟨_, i, j⟩ := m.factor i
  exact ⟨_, h i d, k j (m.grade i d)⟩

variable {F : TermMap X Y g}

def MapsRelation (f : InterpretationMap C E F) (s t : WeightedTangle.Site M) (R : ArrowRelation C M)
    (T : ArrowRelation E (F.chamber M)) :=
  ∀ {u : Arrow C s} {v : Arrow C t}, relates R u v → relates T (f.mapArrow u) (f.mapArrow v)

lemma MapsRelation.compose {f : InterpretationMap C E F} {R S T U}
    (h : MapsRelation f s b.site R T) (k : MapsRelation f b.site t S U)
      (m : TransportRelation a b R) :
    MapsRelation f s t (composeRelation R S) (composeRelation T U) := by
  intro _ _ i
  obtain ⟨_, i, j⟩ := m.factor i
  exact ⟨_, h i, k j⟩

/-- Motion throughout a base. -/
structure TransportSystem {B : Type} (a : B → Endpoints X M) (T : B → B → ArrowRelation C M) :
    Prop where
  transportRelation (p q) : TransportRelation (a p) (a q) (T p q)
  self (p) : T p p = identityRelation C (a p)
  split (p q r) (h : (a q).Regular) : composeRelation (T p q) (T q r) = T p r

end CollisionExtension

end

end OAI.Geometry.Skein.WeightedTangle

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)
open _root_.CategoryTheory
variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

open Manifold.TangentOrientation Manifold.Cutting Crossing

namespace CollisionExtension
variable {X Y : Labels} {g : Prop}

lemma propagateOn {U S : Set P} (R : P → P → Prop)
    (o : IsOpen U) (c : IsPreconnected U) (d : Dense S)
    (step : ∀ p ∈ U, ∀ q ∈ U, q ∈ S → ∀ r ∈ U, R p q → R q r → R p r)
    (localStep : ∀ p ∈ U, ∀ᶠ x in 𝓝 (p, p), R x.1 x.2)
    {p q : P} (h : p ∈ U) (g : q ∈ U) : R p q := by
  apply Eventually.self_of_nhds
    (c.induction₂' (fun i j => ∀ᶠ x in 𝓝 (i, j), R x.1 x.2) ?_ ?_ h g)
  · intro i m
    apply Eventually.filter_mono nhdsWithin_le_nhds
    exact ((continuousAt_const.prodMk_nhds continuousAt_id).eventually
      (localStep i m).eventually_nhds).and
      ((continuousAt_id.prodMk_nhds continuousAt_const).eventually
        (localStep i m).eventually_nhds)
  intro i j k a b l m n
  obtain ⟨A, g, B, h, s⟩ := mem_nhds_prod_iff.mp m
  obtain ⟨A', g', B', h', s'⟩ := mem_nhds_prod_iff.mp n
  obtain ⟨y, ⟨e, f, t⟩, w⟩ := mem_closure_iff_nhds.mp (d j) _
    (inter_mem (o.mem_nhds b) (inter_mem h g'))
  refine mem_nhds_prod_iff.mpr ⟨_, inter_mem (o.mem_nhds a) g,
    _, inter_mem (o.mem_nhds l) h', ?_⟩
  exact fun x ⟨⟨u, v⟩, r, z⟩ => step _ u _ e w _ r (@s (x.1, y) ⟨v, f⟩) (@s' (y, x.2) ⟨t, z⟩)

structure ConvexOpen (U : Set P) : Prop where
  op : IsOpen U
  cv : Convex ℝ (Subtype.val '' U)

lemma ConvexOpen.conn {U : Set P} (h : ConvexOpen U) : IsPreconnected U :=
  IsInducing.subtypeVal.isPreconnected_image.mp h.cv.isPreconnected

lemma ConvexOpen.inter {U V : Set P} (h : ConvexOpen U) (k : ConvexOpen V) : ConvexOpen (U ∩ V) :=
  ⟨h.op.inter k.op, by rw [image_inter Subtype.val_injective]; exact h.cv.inter k.cv⟩

lemma ConvexOpen.all (P : Topology.Prism) : ConvexOpen (univ : Set P) :=
  ⟨isOpen_univ, by simpa using P.cell.convex⟩

lemma ConvexOpen.cutTerm {U : Set P.E} (o : IsOpen U) (c : Convex ℝ U) :
    ConvexOpen (Subtype.val ⁻¹' U : Set P) :=
  ⟨o.preimage continuous_subtype_val, by simpa using P.cell.convex.inter c⟩

lemma propagate {S : Set P} (R : P → P → Prop) (d : Dense S)
    (step : ∀ p q r, q ∈ S → R p q → R q r → R p r)
    (localStep : ∀ p, ∀ᶠ x in 𝓝 (p, p), R x.1 x.2)
    (p q : P) : R p q :=
  propagateOn R isOpen_univ (ConvexOpen.all P).conn d
    (fun p _ q _ m r _ => step p q r m)
    (fun p _ => localStep p) trivial trivial

structure ConvexCover (P : Topology.Prism) where
  l : Set P
  r : Set P
  left : ConvexOpen l
  right : ConvexOpen r
  covers : ∀ p, p ∈ l ∨ p ∈ r

def zoneConvexCover (i : ConvexCover P) := i.lᶜ ×ˢ i.rᶜ

lemma convexCover_close {p q : P} (h : p ≠ q) :
    ∃ i : ConvexCover P, zoneConvexCover i ∈ 𝓝 (p, q) := by
  obtain ⟨f, d⟩ := geometric_hahn_banach_point_point (Subtype.val_injective.ne h)
  obtain ⟨a, e, g⟩ := exists_between d
  obtain ⟨b, k, t⟩ := exists_between g
  have c := f.continuous
  refine ⟨⟨_, _,
    ConvexOpen.cutTerm (isOpen_lt continuous_const c) (convex_halfSpace_gt f.isLinear a),
    ConvexOpen.cutTerm (isOpen_lt c continuous_const) (convex_halfSpace_lt f.isLinear b),
    fun x => (lt_or_ge a (f x)).imp id (fun u => u.trans_lt k)⟩,
    mem_nhds_prod_iff.mpr ⟨_,
      (isOpen_lt (c.comp continuous_subtype_val) continuous_const).mem_nhds e,
      _, (isOpen_lt continuous_const (c.comp continuous_subtype_val)).mem_nhds t,
      ?_⟩⟩
  exact fun x ⟨u, v⟩ => ⟨(show f x.1 < a from u).not_gt, (show b < f x.2 from v).not_gt⟩

lemma bay_cover (A : Set P → Prop)
    (seed : ∀ p, ∃ U, IsOpen U ∧ p ∈ U ∧ A U)
    (sub : ∀ U V, U ⊆ V → A V → A U)
    (join : ∀ L R : Set P, ConvexOpen L → ConvexOpen R → (L ∩ R).Nonempty → A L → A R → A (L ∪ R)) :
    A univ := by
  classical
  have : CompactSpace P := isCompact_iff_compactSpace.mp P.cell.compact
  choose U o m g using seed
  obtain ⟨δ, d, s⟩ := lebesgue_number_lemma_of_metric isCompact_univ o
    (fun p _ => mem_iUnion.mpr ⟨_, m p⟩)
  have cp : IsCompact {x : P × P | δ ≤ dist x.1 x.2} :=
    (isClosed_le continuous_const (continuous_fst.dist continuous_snd)).isCompact
  obtain ⟨T, t⟩ := cp.elim_finite_subcover (fun i => interior (zoneConvexCover i))
    (fun _ => isOpen_interior) (by
      rintro ⟨p, q⟩ (h : δ ≤ dist p q)
      obtain ⟨_, e⟩ := convexCover_close (dist_pos.mp (d.trans_le h))
      exact mem_iUnion.mpr ⟨_, mem_interior_iff_mem_nhds.mpr e⟩)
  suffices ∀ S : Finset (ConvexCover P), ∀ V, ConvexOpen V →
      (∀ p ∈ V, ∀ q ∈ V, δ ≤ dist p q → ∃ i ∈ S, (p, q) ∈ zoneConvexCover i) → A V from
    this T _ (ConvexOpen.all P) (fun p _ q _ e =>
      let ⟨_, u, v⟩ := mem_iUnion₂.mp (@t (p, q) e)
      ⟨_, u, interior_subset v⟩)
  intro S
  induction S using Finset.induction with
  | empty =>
    intro V _ h
    rcases V.eq_empty_or_nonempty with rfl|⟨p,m⟩
    · exact sub _ _ (empty_subset _) (g P.point)
    obtain ⟨i, l⟩ := s p trivial
    exact sub _ _ (fun q n => l (lt_of_not_ge (fun e => by
      simpa using h q n p m e))) (g i)
  | @insert i S _ ih =>
    intro V b h
    have L := b.inter i.left
    have R := b.inter i.right
    have l := ih _ L (by
      rintro p ⟨y, z⟩ q u e
      obtain ⟨k, m, t⟩ := h p y q u.1 e
      exact ⟨_,(Finset.mem_insert.mp m).resolve_left (by rintro rfl; exact t.1 z),t⟩)
    have r := ih _ R (by
      rintro p u q ⟨y, z⟩ e
      obtain ⟨k, m, t⟩ := h p u.1 q y e
      exact ⟨_,(Finset.mem_insert.mp m).resolve_left (by rintro rfl; exact t.2 z),t⟩)
    have c : V ⊆ V ∩ i.l ∪ V ∩ i.r := by rw [← inter_union_distrib_left]; exact fun p m => ⟨m,i.covers p⟩
    by_cases n : Disjoint (V ∩ i.l) (V ∩ i.r)
    · exact (b.conn.subset_or_subset L.op R.op n c).elim
        (fun e => sub _ _ e l) (fun e => sub _ _ e r)
    exact sub _ _ c (join _ _ L R (not_disjoint_iff_nonempty_inter.mp n) l r)

variable {C : Interpretation X}

structure LocalTransport (a : P → Endpoints X M) (F : P → P → P → ArrowRelation C M)
    (U : Set P) (T : P → P → ArrowRelation C M) : Prop where
  transportRelation {p q} : p ∈ U → q ∈ U → TransportRelation (a p) (a q) (T p q)
  self {p} : p ∈ U → T p p = identityRelation C (a p)
  split {p q r} : p ∈ U → q ∈ U → r ∈ U → (a q).Regular →
    composeRelation (T p q) (T q r) = T p r
  near {p} : p ∈ U → ∀ᶠ x in 𝓝 (p, p), T x.1 x.2 = F p x.1 x.2

variable {a : P → Endpoints X M} {F : P → P → P → ArrowRelation C M}
    {U V : Set P} {T S : P → P → ArrowRelation C M}

def DenseRegularLocus (a : P → Endpoints X M) := Dense {p | (a p).Regular}

namespace LocalTransport

lemma restrict (h : LocalTransport a F V T) (e : U ⊆ V) : LocalTransport a F U T where
  transportRelation x y := h.transportRelation (e x) (e y)
  self x := h.self (e x)
  split x y z := h.split (e x) (e y) (e z)
  near x := h.near (e x)

lemma transportSystem (h : LocalTransport a F univ T) : TransportSystem a T where
  transportRelation _ _ := h.transportRelation trivial trivial
  self _ := h.self trivial
  split _ _ _ := h.split trivial trivial trivial

lemma equal (d : DenseRegularLocus a) (b : ConvexOpen U)
    (h : LocalTransport a F U T) (k : LocalTransport a F U S) {p q} (m : p ∈ U) (n : q ∈ U) :
    T p q = S p q :=
  propagateOn (fun p q => T p q = S p q) b.op b.conn d
    (fun p i q j f r l e e' => by rw [← h.split i j l f, e, e', k.split i j l f])
    (fun p i => ((h.near i).and (k.near i)).mono fun _ t => t.1.trans t.2.symm)
    m n

lemma join (d : DenseRegularLocus a) (b : ConvexOpen U) (c : ConvexOpen V) (e : (U ∩ V).Nonempty)
    (h : LocalTransport a F U T) (k : LocalTransport a F V S) :
    ∃ J, LocalTransport a F (U ∪ V) J := by
  classical
  have common := fun p q => equal d (b.inter c)
    (h.restrict inter_subset_left) (k.restrict inter_subset_right) (p := p) (q := q)
  obtain ⟨x, g⟩ := e
  obtain ⟨r, ⟨i, j⟩, fr⟩ := mem_closure_iff_nhds.mp (d x) _ ((b.inter c).op.mem_nhds g)
  let l p := if p ∈ U then T p r else S p r
  let v p := if p ∈ U then T r p else S r p
  have u p (m : p ∈ U) : l p = T p r ∧ v p = T r p :=
    ⟨ite_eq_left m, ite_eq_left m⟩
  have w p (m : p ∈ V) : l p = S p r ∧ v p = S r p := by
    by_cases y : p ∈ U
    · exact ⟨(u p y).1.trans (common p r ⟨y, m⟩ ⟨i, j⟩),
        (u p y).2.trans (common r p ⟨i, j⟩ ⟨y, m⟩)⟩
    exact ⟨ite_eq_right y, ite_eq_right y⟩
  have g p (m : p ∈ U ∪ V) :
      TransportRelation (a p) (a r) (l p) ∧ TransportRelation (a r) (a p) (v p) ∧
        composeRelation (l p) (v p) = identityRelation C (a p) ∧
        ((a p).Regular → composeRelation (v p) (l p) = identityRelation C (a r)) := by
    rcases m with m|m
    · rw [(u p m).1, (u p m).2]
      exact ⟨h.transportRelation m i, h.transportRelation i m, (h.split m i m fr).trans (h.self m),
        fun s => (h.split i m i s).trans (h.self i)⟩
    rw [(w p m).1, (w p m).2]
    exact ⟨k.transportRelation m j, k.transportRelation j m, (k.split m j m fr).trans (k.self m),
      fun s => (k.split j m j s).trans (k.self j)⟩
  refine ⟨fun p q => composeRelation (l p) (v q),
    (fun m n => (g _ m).1.compose (g _ n).2.1 fr), (fun m => (g _ m).2.2.1), ?_, ?_⟩
  · intro p q t m n o s
    rw [composeRelation_assoc, ← composeRelation_assoc (v q), (g q n).2.2.2 s, (g t o).2.1.left]
  · rintro p (m|m)
    · filter_upwards [h.near m, (b.op.prod b.op).eventually_mem
        (show (p, p) ∈ U ×ˢ U from ⟨m, m⟩)] with t y z
      rw [(u _ z.1).1, (u _ z.2).2, h.split z.1 i z.2 fr, y]
    filter_upwards [k.near m, (c.op.prod c.op).eventually_mem
      (show (p, p) ∈ V ×ˢ V from ⟨m, m⟩)] with t y z
    rw [(w _ z.1).1, (w _ z.2).2, k.split z.1 j z.2 fr, y]

end LocalTransport

lemma exists_global_transport (d : DenseRegularLocus a)
    (n : ∀ p, ∃ U, IsOpen U ∧ p ∈ U ∧ ∃ T, LocalTransport a F U T) :
    ∃ T, TransportSystem a T ∧ ∀ p, ∀ᶠ x in 𝓝 (p, p), T x.1 x.2 = F p x.1 x.2 := by
  obtain ⟨T, h⟩ := bay_cover _ n (fun _ _ i ⟨_, h⟩ => ⟨_, h.restrict i⟩)
    (fun _ _ b c e ⟨_, h⟩ ⟨_, k⟩ => LocalTransport.join d b c e h k)
  exact ⟨_, h.transportSystem, fun _ => h.near trivial⟩

end CollisionExtension

end

end OAI.Geometry.Skein.WeightedTangle
