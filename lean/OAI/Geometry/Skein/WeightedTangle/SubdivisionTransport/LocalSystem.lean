import OAI.Topology.Prism

/-!
A parallel section of a local system on a parameter prism extends uniquely from its value at one
point. Parallel sections define the transport between fibers.
-/

namespace OAI.Geometry.Skein.WeightedTangle.SubdivisionTransport

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open Set Function Filter _root_.Topology _root_.CategoryTheory
open OAI.Topology.Prism

variable {P Q R : Topology.Prism}

/-! Elementary continuation over a prism using piecewise affine homotopies. -/

lemma map_cont (r : P ⟶ Q) : Continuous (fun p => (r p : Q)) := by
  obtain ⟨g, h, e⟩ := piecewiseLinear r
  have t : (Topology.AffinePlot.top _).Piecewise g P.s :=
    h.by_piece fun _ ht _ => by
      rintro ⟨a, ha⟩
      exact .one ht (a.continuous_of_finiteDimensional.continuousOn.congr ha)
  exact Topology.IsInducing.subtypeVal.continuous_iff.mpr
    ((congrArg Continuous (funext e)).mp t.continuousOn.domRestrict)

lemma pair_cont : Continuous (fun z : P × Q => pair z.1 z.2) :=
  ((continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _

local instance prismCompact (P : Topology.Prism) : CompactSpace P :=
  isCompact_iff_compactSpace.mp P.cell.compact

local instance prismPreconnected (P : Topology.Prism) : PreconnectedSpace P :=
  isPreconnected_iff_preconnectedSpace.mp P.cell.convex.isPreconnected

lemma small_arc (x : P) {U : Set P} (hu : U ∈ 𝓝 x) :
    ∀ᶠ y in 𝓝 x, ∃ f : interval ⟶ P, f 0 = x ∧ f 1 = y ∧ Set.range f ⊆ U := by
  let g : P.prod interval ⟶ P :=
    interpolationMap (const _ x) (fst ..) (snd ..)
  have m : ∀ᶠ y in 𝓝 x, ∀ t ∈ Set.univ, g (pair y t) ∈ U := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro t _
    have hx : g (pair x t) = x := interpolation_fixed x t
    exact ((map_cont g).comp pair_cont).continuousAt.preimage_mem_nhds
      (show U ∈ 𝓝 (g (pair x t)) by rw [hx]; exact hu)
  filter_upwards [m] with y h
  exact ⟨onRight y interval ≫ g, interpolation_zero x y, interpolation_one x y,
    Set.range_subset_iff.mpr (fun t => h t (mem_univ _))⟩

lemma propagate (d : P → Prop) (h : ∀ p, ∀ᶠ q in 𝓝 p, d p ↔ d q)
    (p : P) (k : d p) : ∀ q, d q := by
  have ho : IsOpen {p | d p} := isOpen_iff_mem_nhds.mpr fun p e =>
    (h p).mono fun _ a => a.mp e

  have hc : IsOpen ({p | d p}ᶜ) := isOpen_iff_mem_nhds.mpr fun p e =>
    (h p).mono fun _ a => a.not.mp e
  have he : IsClopen {p | d p} := by
    constructor
    all_goals first | exact ho | exact isOpen_compl_iff.mp hc
  intro q
  exact show q ∈ {p | d p} from (he.eq_univ ⟨p,k⟩).symm ▸ mem_univ q

/-- Local to global for a transitive relation on pairs of prism points. -/
lemma relay (r : P → P → Prop)
    (step : ∀ p q z, r p q → r q z → r p z)
    (small : ∀ p, ∃ U ∈ 𝓝 p, ∀ {Q : Topology.Prism} (f : Q ⟶ P), Set.range f ⊆ U →
      ∀ a b, r (f a) (f b)) :
    ∀ p q, r p q := by
  have near (p) : ∀ᶠ q in 𝓝 p, r p q ∧ r q p := by
    obtain ⟨U, m, k⟩ := small p
    filter_upwards [small_arc p m] with q h
    obtain ⟨f, hf, hq, s⟩ := h
    rw [← hf, ← hq]
    exact ⟨k f s 0 1, k f s 1 0⟩
  intro p
  exact propagate (r p)
    (fun x => (near x).mono fun y b =>
      ⟨fun h => step _ _ _ h b.1, fun h => step _ _ _ h b.2⟩)
    p (near p).self_of_nhds.1

universe u

/-- A germ of a local system on a prism. -/
structure LocalSystem (H : P → Type u) where
  allows {Q : Topology.Prism} (f : Q ⟶ P) : Prop
  pull {Q R : Topology.Prism} {f : Q ⟶ P} :
    allows f → ∀ g : R ⟶ Q, allows (g ≫ f)
  cover : ∀ p, ∃ U ∈ 𝓝 p, ∀ {Q : Topology.Prism} (f : Q ⟶ P), Set.range f ⊆ U → allows f
  step {Q : Topology.Prism} {f : Q ⟶ P} (h : allows f) (a b : Q) : H (f a) → H (f b)
  same {Q : Topology.Prism} {f : Q ⟶ P} (h : allows f) (a : Q) (v) : step h a a v = v
  two {Q : Topology.Prism} {f : Q ⟶ P} (h : allows f) (a b c : Q) (v) :
    step h b c (step h a b v) = step h a c v
  resolution {Q R : Topology.Prism} {f : Q ⟶ P} (h : allows f) (g : R ⟶ Q) (a b : R) (v) :
    step (pull h g) a b v = step h (g a) (g b) v

namespace LocalSystem
variable {H : P → Type u} (K : LocalSystem H)

def Parallel (f : Q ⟶ P) (s : ∀ q, H (f q)) : Prop :=
  ∀ {R : Topology.Prism} (g : R ⟶ Q) (h : K.allows (g ≫ f)) (a b : R),
    K.step h a b (s (g a)) = s (g b)

lemma section_unique {f : Q ⟶ P} {s t : ∀ q, H (f q)}
    (hs : K.Parallel f s) (ht : K.Parallel f t)
    (a : Q) (eq : s a = t a) (b : Q) : s b = t b := by
  refine relay (fun i j => s i = t i → s j = t j)
    (fun _ _ _ h k e => k (h e)) ?_ a b eq
  intro p
  obtain ⟨U, m, k⟩ := K.cover (f p)
  refine ⟨_, (map_cont f).continuousAt.preimage_mem_nhds m, ?_⟩
  intro R g sub i j e
  have h := k (g ≫ f) (Set.range_subset_iff.mpr fun r => sub (mem_range_self r))
  exact (hs g h i j).symm.trans
    ((congrArg (K.step h i j) e).trans (ht g h i j))

lemma parallel_of_local {f : Q ⟶ P} {s : ∀ q, H (f q)}
    (small : ∀ q, ∃ U ∈ 𝓝 q, ∀ {R : Topology.Prism} (g : R ⟶ Q),
      Set.range g ⊆ U → ∀ (h : K.allows (g ≫ f)) (a b : R),
        K.step h a b (s (g a)) = s (g b)) :
    K.Parallel f s := by
  intro R g h
  refine relay (fun a b => K.step h a b (s (g a)) = s (g b)) ?_ ?_
  · intro a b c e k
    rw [← K.two h a b c, e, k]
  intro p
  obtain ⟨U, m, k⟩ := small (g p)
  refine ⟨_, (map_cont g).continuousAt.preimage_mem_nhds m, ?_⟩

  intro S j sub a b
  exact (K.resolution h j a b _).symm.trans
    (k (j ≫ g) (Set.range_subset_iff.mpr fun r => sub (mem_range_self r))
      (K.pull h j) a b)

def ExtendsSections (f : Q ⟶ P) : Prop :=
  ∀ (p : Q) (v : H (f p)), ∃ s, K.Parallel f s ∧ s p = v

lemma extendsSections_of_allows {f : Q ⟶ P} (h : K.allows f) : K.ExtendsSections f := by
  intro p v
  refine ⟨fun q => K.step h p q v, ?_, K.same h p v⟩
  intro R g _ i j
  exact (K.resolution h g i j _).trans (K.two h p (g i) (g j) v)

lemma extendsSections_const (Q : Topology.Prism) (p : P) : K.ExtendsSections (const Q p) := by
  obtain ⟨U, m, k⟩ := K.cover p
  exact K.extendsSections_of_allows (k _ (Set.range_subset_iff.mpr fun _ => mem_of_mem_nhds m))

lemma triangle_slice {f : Q.prod R ⟶ P} (h : K.allows f)
    (l r : R) (a b : Q) (v : H (f (pair a l))) :
    K.step (K.pull h (onLeft Q r)) a b
        (K.step (K.pull h (onRight a R)) l r v) =
      K.step (K.pull h (onRight b R)) l r
        (K.step (K.pull h (onLeft Q l)) a b v) := by
  trans K.step h (pair a l) (pair b r) v
  · exact (K.resolution h (onLeft Q r) a b _).trans
      ((congrArg (K.step h (pair a r) (pair b r))
        (K.resolution h (onRight a R) l r v)).trans
        (K.two h (pair a l) (pair a r) (pair b r) v))
  · exact ((K.resolution h (onRight b R) l r _).trans
      ((congrArg (K.step h (pair b l) (pair b r))
        (K.resolution h (onLeft Q l) a b v)).trans
        (K.two h (pair a l) (pair b l) (pair b r) v))).symm

lemma along (F : Q.prod R ⟶ P)
    (small : ∀ q, ∃ U ∈ 𝓝 q, ∀ {S : Topology.Prism} (g : S ⟶ Q),
      Set.range g ⊆ U → K.allows (prodMap g (𝟙 R) ≫ F))
    (l r : R)
    (rich : K.ExtendsSections (onLeft Q l ≫ F)) :
    K.ExtendsSections (onLeft Q r ≫ F) := by
  have vert q : K.allows (onRight q R ≫ F) := by
    obtain ⟨U, m, k⟩ := small q

    exact K.pull (k (const Q q)
      (Set.range_subset_iff.mpr fun _ => mem_of_mem_nhds m))
      (onRight q R)
  intro p v
  obtain ⟨s, hs, e⟩ := rich p (K.step (vert p) r l v)
  refine ⟨fun q => K.step (vert q) l r (s q), @parallel_of_local _ _ _ K _ _ ?_, ?_⟩
  · intro q
    obtain ⟨U, m, k⟩ := small q
    refine ⟨U, m, ?_⟩
    intro S g sub h a b
    have mid := k g sub
    exact (K.triangle_slice mid l r a b (s (g a))).trans
      (congrArg (K.step (vert (g b)) l r)
        (hs g (K.pull mid (onLeft S l)) a b))
  · exact (congrArg (K.step (vert p) l r) e).trans
      ((K.two (vert p) r l r v).trans (K.same (vert p) r v))

lemma across (F : Q.prod R ⟶ P) (l r : R) :
    K.ExtendsSections (onLeft Q l ≫ F) → K.ExtendsSections (onLeft Q r ≫ F) := by
  let d (z : R) := K.ExtendsSections (onLeft Q z ≫ F)
  refine relay (fun a b => d a → d b) (fun _ _ _ h k e => k (h e)) ?_ l r
  intro z
  have patches (q : Q) : ∃ U ∈ 𝓝 q, ∃ V ∈ 𝓝 z,
      ∀ {S T : Topology.Prism} (g : S ⟶ Q) (j : T ⟶ R), Set.range g ⊆ U → Set.range j ⊆ V →
        K.allows (prodMap g j ≫ F) := by
    obtain ⟨W, m, k⟩ := K.cover (F (pair q z))
    obtain ⟨U, mu, V, mv, both⟩ := mem_nhds_prod_iff.mp
      (((map_cont F).comp pair_cont).continuousAt (x := (q, z)) |>.preimage_mem_nhds m)
    refine ⟨U, mu, V, mv, ?_⟩
    intro S T g j gu jv
    apply k
    rintro _ ⟨p, rfl⟩
    exact @both (g (left p), j (right p))
      ⟨gu (mem_range_self _), jv (mem_range_self _)⟩
  choose U mu V mv k using patches

  obtain ⟨t, cover⟩ := isCompact_univ.elim_finite_subcover
    (fun q => interior (U q)) (fun _ => isOpen_interior)
    (fun q _ => mem_iUnion.mpr ⟨q, mem_interior_iff_mem_nhds.mpr (mu q)⟩)
  refine ⟨⋂ q ∈ (t : Set Q), V q, (biInter_mem t.finite_toSet).mpr (fun q _ => mv q), ?_⟩
  intro T j sub a b
  refine K.along (prodMap (𝟙 Q) j ≫ F) ?_ a b
  intro q
  obtain ⟨p, h⟩ := mem_iUnion.mp (cover (mem_univ q))
  obtain ⟨hp, m⟩ := mem_iUnion.mp h
  refine ⟨U p, mem_interior_iff_mem_nhds.mp m, ?_⟩
  intro S g gu
  exact k p g j gu (fun _ hx => mem_iInter₂.mp (sub hx) p hp)

lemma extendsSections_id : K.ExtendsSections (𝟙 P) := by
  let F : P.prod interval ⟶ P :=
    interpolationMap (const _ P.point) (fst ..) (snd ..)
  have lo : onLeft P 0 ≫ F = OAI.Topology.Prism.const P P.point :=
    ext fun p => interpolation_zero P.point p
  have hi : onLeft P 1 ≫ F = 𝟙 P :=
    ext fun p => interpolation_one P.point p
  rw [← hi]
  apply K.across F 0 1
  rw [lo]
  exact K.extendsSections_const _ _

def extend (p : P) (v : H p) : ∀ q, H q :=
  (K.extendsSections_id p v).choose

lemma parallel_extend (p : P) (v : H p) :
    K.Parallel (𝟙 P) (K.extend p v) :=
  (K.extendsSections_id p v).choose_spec.1

/-- Global transport. -/
def carry (p q : P) (v : H p) : H q := K.extend p v q

lemma carry_self (p : P) (v : H p) : K.carry p p v = v :=
  (K.extendsSections_id p v).choose_spec.2

lemma carry_trans (p q r : P) (v : H p) :
    K.carry q r (K.carry p q v) = K.carry p r v :=
  K.section_unique (K.parallel_extend q (K.carry p q v)) (K.parallel_extend p v)
    q (K.carry_self q (K.carry p q v)) r

lemma carry_local {f : Q ⟶ P} (h : K.allows f) (a b : Q) (v : H (f a)) :
    K.carry (f a) (f b) v = K.step h a b v :=
  (K.parallel_extend (f a) v f h a b).symm.trans
    (congrArg (K.step h a b) (K.carry_self (f a) v))

end LocalSystem

end

end OAI.Geometry.Skein.WeightedTangle.SubdivisionTransport
