module

public import OAI.AlgebraicTopology.SimplexHomotopy.AcyclicSpaces
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import Mathlib.Data.Finset.Sort

namespace OAI

@[expose] public section
/-!
# ANE-type extension for a compact map into a manifold

Useful for proving contraction via finite carrier approximation. All spaces appear with
standard topologies; for a closed subset of a (T2,Normal) space, charts in the target and real
Tietze suffice, using a finite patching argument if the subset is compact. We deliberately prove
this only for target covered by open partial homeomorphisms to real planes.
-/
namespace AlgebraicTopology.HomotopySphere
open Set Function Filter Topology TopologicalSpace Metric
open SimplexHomotopy SkeletalHomotopy SingularChains SingularChains.Chains
open scoped unitInterval
noncomputable section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def LocallyEuclidean (X : Type) [TopologicalSpace X] :=
    ∀ x : X, ∃ d : ℕ, ∃ e : OpenPartialHomeomorph X (Fin d → ℝ), x ∈ e.source
variable {K U V : Set Y}
namespace LocallyEuclidean
-- t = already paid closed chunks of K; extend to all within any normal open
def ExtendsNear (f : Y → X) (T U : Set Y) : Prop :=
    ∃ V : Set Y, U ⊆ V ∧ IsOpen V ∧ ∃ g : Y → X, ContinuousOn g V ∧ EqOn f g (V ∩ T)
omit [TopologicalSpace Y] in
lemma exists_common_extension {Z} [TopologicalSpace Z] (f g : Y → Z) (h : EqOn f g (U ∩ V)) :
    ∃ F : Y → Z, EqOn f F U ∧ EqOn g F V := by
 classical
 refine ⟨fun y => if y ∈ U then f y else g y, fun y h =>?_, fun y v =>?_⟩; exact (ite_eq_left h).symm; by_cases p : y ∈ U; exact (ite_eq_left p |>.trans (h (x := y) ⟨p, v⟩)).symm; exact (ite_eq_right p).symm
section
variable [NormalSpace Y] (k : IsClosed K) (f : Y → X) (p : ContinuousOn f K)
include k p
lemma extendsNear_union {d} (e : OpenPartialHomeomorph X (Fin d → ℝ)) (h : U ⊆ K)
    (H : IsClosed U) (v : ∀ x ∈ U, f x ∈ e.source) (o : IsClosed V) (r : ExtendsNear f K V) :
    ExtendsNear f K (U ∪ V) := by
 obtain ⟨B, b, O, g, q, r⟩ := r; obtain ⟨A, i, E, G⟩ := normal_exists_closure_subset o O b; let C := closure A; have k' : ContinuousOn g C := q.mono G
 let D : Set Y := (K ∩ f ⁻¹' e.sourceᶜ) ∪ (C ∩ g ⁻¹' e.sourceᶜ); have L : IsClosed D := (p.preimage_isClosed_of_isClosed k e.open_source.isClosed_compl).union (k'.preimage_isClosed_of_isClosed isClosed_closure e.open_source.isClosed_compl)
 have s : U ⊆ Dᶜ := by intro x p' r'; rcases r' with v'|v'; exact v'.2 (v x p'); exact v'.2 ((r ⟨G v'.1, h p'⟩) ▸ v x p')
 obtain ⟨T, t, F, W⟩ := normal_exists_closure_subset H L.isOpen_compl s
 let y := closure T; have a₀ (x : Y) (h : x ∈ y ∩ K) : f x ∈ e.source := not_not.mp (fun v => W h.1 (.inl ⟨h.2, v⟩)); have a₁ (x : Y) (h : x ∈ y ∩ C) : g x ∈ e.source := not_not.mp (fun v => W h.1 (.inr ⟨h.2, v⟩)); let R := (y ∩ K) ∪ (y ∩ C)
 obtain ⟨puncture, Y1, Y2⟩ := exists_common_extension (U := y ∩ K) (V := y ∩ C) (e ∘ f) (e ∘ g) (fun x p => congrArg e (r ⟨G p.2.2, p.1.2⟩));
 have C0 : ContinuousOn puncture R := ((e.continuousOn.comp (p.mono inter_subset_right) a₀).congr Y1.symm).union_of_isClosed ((e.continuousOn.comp (k'.mono inter_subset_right) a₁).congr Y2.symm) (isClosed_closure.inter k) (isClosed_closure.inter isClosed_closure)
 obtain ⟨F', T'⟩ := ContinuousMap.exists_restrict_eq (show IsClosed R from (isClosed_closure.inter k).union (isClosed_closure.inter isClosed_closure)) (show C(R, Fin d → ℝ) from ⟨R.domRestrict puncture, C0.domRestrict⟩)
 let Z := T ∩ F' ⁻¹' e.target; let f' := e.symm ∘ F'; have eq {x} (v : x ∈ R) : F' x = puncture x := DFunLike.congr_fun T' (⟨x, v⟩ : R); have neat {x} (v : x ∈ y ∩ K) : F' x = e (f x) := (eq (Or.inl v)).trans (Y1 v).symm; have fast {x} (v : x ∈ y ∩ C) : F' x = e (g x) := (eq (Or.inr v)).trans (Y2 v).symm;
 have w1 : U ⊆ Z := fun x h' => ⟨F h', (show F' x ∈ e.target from (neat ⟨subset_closure (F h'), h h'⟩) ▸ (e.map_source (v x h')))⟩; have t0 {x} (v : x ∈ y ∩ K) : f' x = f x := by change e.symm (F' x) = _; rw [neat v, e.left_inv (a₀ x v)]
 have t1 (x) (v : x ∈ y ∩ C) : f' x = g x := by change e.symm (F' x) = _; rw [fast v, e.left_inv (a₁ x v)]
 let z : IsOpen Z := t.inter (e.open_target.preimage F'.continuous); obtain ⟨r', l', w⟩ := exists_common_extension (U := Z) (V := A) f' g (fun x v => t1 x ⟨subset_closure v.1.1, subset_closure v.2⟩); refine ⟨Z ∪ A, union_subset_union w1 E, z.union i, r', ((e.symm.continuousOn.comp F'.continuous.continuousOn inter_subset_right).congr l'.symm).union_of_isOpen ((q.mono (subset_closure.trans G)).congr w.symm) z i,?_⟩; intro x u; rcases u.1 with b|b; exact (t0 ⟨subset_closure b.1, u.2⟩).symm.trans (l' b); exact (r ⟨G (subset_closure b), u.2⟩).trans (w b)
end

theorem exists_extension [NormalSpace Y] [T2Space Y] (t : LocallyEuclidean X) (k : IsCompact K)
    (f : Y → X) (p : ContinuousOn f K) : ∃ U : Set Y, K ⊆ U ∧ IsOpen U ∧ ∃ g :
    Y → X, ContinuousOn g U ∧ EqOn g f K := by
 have s (x : K) : ∃ V : Set Y, IsOpen V ∧ x.val ∈ V ∧ ∃ d,∃ e : OpenPartialHomeomorph X (Fin d → ℝ), MapsTo f (K ∩ closure V) e.source := by
   obtain ⟨d, e, h⟩ := t (f x.val); let angularLength := p.preimage_isClosed_of_isClosed k.isClosed e.open_source.isClosed_compl; obtain ⟨U, v, M, H⟩ := normal_exists_closure_subset isClosed_singleton angularLength.isOpen_compl (singleton_subset_iff.mpr (show x.val ∉ K ∩ f ⁻¹' e.sourceᶜ from fun t => t.2 h)); exact ⟨U, v, M (mem_singleton _), d, e, fun y b => not_not.mp (fun u => H b.2 ⟨b.1, u⟩)⟩
 choose U v u d e a using s; let W (i : K) := K ∩ closure (U i); have w (i : K) : IsClosed (W i) := k.isClosed.inter isClosed_closure;
 obtain ⟨T, h⟩ := k.elim_finite_subcover U v (fun x h => mem_iUnion.mpr ⟨⟨x, h⟩, u ⟨x, h⟩⟩)
 have L (r : Finset K) : ExtendsNear f K (⋃ i ∈ r, W i) := by
   classical
   induction r using Finset.induction with | empty=> exact ⟨∅,by simp,isOpen_empty,f,continuousOn_empty _, fun _ _=>rfl⟩ | insert i o h ih=> rw [Finset.set_biUnion_insert]; exact extendsNear_union k.isClosed f p (e i) inter_subset_left (w i) (fun i=> (@a _ i)) (o.finite_toSet.isClosed_biUnion (fun i _=>w i)) ih -- a MapsTo syntax
 have t : K ⊆ ⋃ i ∈ T, W i := fun x t => by obtain ⟨i, p, v⟩ := mem_iUnion₂.mp (h t); exact mem_iUnion₂.mpr ⟨i, p, t, subset_closure v⟩
 obtain ⟨U, i, h, V, T', l⟩ := L T; exact ⟨U, t.trans i, h, V, T', (fun x p => (l (show x ∈ U ∩ K from ⟨i (t p), p⟩)).symm)⟩

-- bundled version
variable {A : Set Y} (q : C(A, X))
def totalize [Nonempty X] (y : Y) :
    X := by classical exact if p : y ∈ A then q ⟨y, p⟩ else Classical.arbitrary X
lemma totalize_apply [Nonempty X] (x : A) : totalize q x.val = q x := dite_eq_left _
lemma agrees_on_domain [Nonempty X] [NormalSpace Y] [T2Space Y] (p : LocallyEuclidean X)
    (h : IsCompact A) : ∃ U : Set Y,∃ w : A ⊆ U, IsOpen U ∧ ∃ f : C(U, X), ∀ x :
    A, q x = f ⟨x.val, w x.prop⟩ := by
 have t : ContinuousOn (totalize q) A := continuousOn_iff_continuous_domRestrict.mpr (by erw [show A.domRestrict (totalize q) = q from funext (totalize_apply q)]; exact q.continuous); obtain ⟨U, p, H, f, W, e⟩ := exists_extension p h (totalize q) t; exact ⟨U, p, H, ⟨U.domRestrict f, W.domRestrict⟩, fun x => ((totalize_apply q x).symm.trans (e x.prop).symm)⟩
end LocallyEuclidean
end
end AlgebraicTopology.HomotopySphere

end
end OAI

namespace OAI

open AlgebraicTopology.SimplexGeometry

@[expose] public section
/-!
# Polyhedral-domain contraction maps out of any acyclic simply connected target
Use the compatible homotopies on standard simplices; no triangulation assertion needed! Domain
here is a finite "subcomplex" of a simplex: every point in it lies on a closed face contained in
it (possibly a vertex). This builds coherence at **all** intersections in arbitrary finite dimension.
-/
namespace AlgebraicTopology.HomotopySphere
open Function Set Filter Topology TopologicalSpace SingularChains SingularChains.Chains SimplexHomotopy SimplexHomotopy.SkeletalHomotopy SimplexHomotopy.Faces
open scoped unitInterval
noncomputable section
namespace FaceEmbedding
variable {X : Type} [TopologicalSpace X] {n m l k : ℕ}
abbrev VertexEmbedding (k m : ℕ) := Fin (k+1) ↪o Fin (m+1)
-- tags can range over bounded.
def faceMap (f : VertexEmbedding k n) : C(DomainSimplex k, DomainSimplex n) :=
    ⟨_, simplexSet.continuous_map (⇑f)⟩
lemma dimension_le (f : VertexEmbedding k n) :
    k ≤ n := by have h := Fintype.card_le_of_injective (⇑f) f.injective; simp at h; exact h
lemma faceMap_coord (f : VertexEmbedding k n) (x : DomainSimplex k) (i) : faceMap f x
    (f i) = x i := by change simplexSet.map _ x _ = _; simp [FunOnFinite.linearMap_apply_apply, Finset.filter_eq']
lemma coord_zero_of_notMem (f : VertexEmbedding k n) (x : DomainSimplex k) {j : Fin (n+1)}
    (t : j ∉ range f) : faceMap f x j = 0 := by
 have h (i) : f i ≠ j := fun k => t ⟨i, k⟩; change simplexSet.map _ x _ = _; simp [FunOnFinite.linearMap_apply_apply, h]
lemma faceMap_comp (f : VertexEmbedding k l) (e : VertexEmbedding l n) : (faceMap e).comp
    (faceMap f) = faceMap (f.trans e) :=
    ContinuousMap.ext (fun s => by change simplexSet.map _ (simplexSet.map _ s) = simplexSet.map _ s; rw [simplexSet.map_comp_apply]; rfl)
def deleteVertex (f : VertexEmbedding (k+1) n) (i : Fin (k+2)) : VertexEmbedding k n :=
    (Fin.succAboveOrderEmb i).trans f
lemma faceMap_comp_facet (f : VertexEmbedding (k+1) n) (i) : (faceMap f).comp
    (facet i) = faceMap (deleteVertex f i) := by unfold deleteVertex; rw [← faceMap_comp (Fin.succAboveOrderEmb i) f]; rfl
variable (y : X)
-- canonical minimal representation of a geographic point. existence by induction drop-zero.Not using parent coords in state.L validity needed.K proof.
variable {B : Set (DomainSimplex n)}
abbrev MapsInto (f : VertexEmbedding k n) := range (faceMap f) ⊆ B
lemma restrict_deleteVertex (f : VertexEmbedding (k+1) n) (h : MapsInto (B := B) f) (i) :
    MapsInto (B := B) (deleteVertex f i) := by rintro _ ⟨x, rfl⟩; rw [← faceMap_comp_facet]; exact h (mem_range_self _)
lemma exists_minimal_face (f : VertexEmbedding k n) (s : MapsInto (B := B) f)
    (z : DomainSimplex k) : ∃ l : ℕ,∃ e : VertexEmbedding l n, MapsInto (B := B) e ∧ ∃ y :
    DomainSimplex l, faceMap f z = faceMap e y ∧ y ∉ Faces.boundary l := by
 induction k with
 | zero => exact ⟨0, f, s, z, rfl, boundary_zero ▸ notMem_empty z⟩
 | succ k ih => by_cases p : z ∈ Faces.boundary (k+1); obtain ⟨i, v⟩ := p; obtain ⟨x, rfl⟩ := (Faces.mem_range_facet _ i).2 v; rw [show faceMap f (facet i x) = faceMap (deleteVertex f i) x from DFunLike.congr_fun (faceMap_comp_facet f i) x]; exact ih _ (restrict_deleteVertex f s i) x; exact ⟨k+1, f, s, z, rfl, p⟩
lemma exists_relative_interior_face (x : DomainSimplex n) : ∃ l : ℕ,∃ e :
    VertexEmbedding l n, ∃ y : DomainSimplex l, x = faceMap e y ∧ y ∉ boundary l := by
 let f := (OrderIso.refl (Fin (n+1))).toOrderEmbedding; obtain ⟨l, e,-, y, p, q⟩ := exists_minimal_face f (subset_univ _) x; exact ⟨l, e, y, (simplexSet.map_id_apply x).symm.trans p, q⟩
lemma range_eq_of_common_interior_point {i j} (f : VertexEmbedding i n)
    (g : VertexEmbedding j n) (x : DomainSimplex i) (y : DomainSimplex j) (p : x ∉ Faces.boundary i)
    (q : y ∉ Faces.boundary j) (s : faceMap f x = faceMap g y) : range f = range g := by
 have h {i} (f : VertexEmbedding i n) (x : DomainSimplex i) (p : x ∉ Faces.boundary i) : range f = {i | faceMap f x i ≠ 0} := Set.ext (fun t => by constructor; rintro ⟨i, rfl⟩ z; exact p ⟨i, (faceMap_coord f x i).symm.trans z⟩; intro h; exact not_not.mp fun k => h (coord_zero_of_notMem f x k))
 rw [h f x p, h g y q, s]
lemma dimension_eq_of_range_eq (f : VertexEmbedding k n) (g : VertexEmbedding m n)
    (p : range f = range g) : k = m := by
 let a {k} (f : VertexEmbedding k n) : Nat.card (range f) = k+1 := by rw [Nat.card_congr (Equiv.ofInjective f f.injective).symm, Nat.card_fin]
 rw [← Nat.add_left_inj (n:=1),← a f,← a g,p] -- Nat naming
lemma eq_of_range_eq (f g : VertexEmbedding k n) (p : range f= range g) : f=g := DFunLike.coe_injective ((f.strictMono.range_inj_of_wellFoundedLT g.strictMono).mp p) -- direction?
def restrictFace (f : VertexEmbedding k n) (s : MapsInto (B:=B) f) : C(DomainSimplex k,B):= ⟨fun x=>⟨faceMap f x,s (mem_range_self x)⟩, Continuous.subtype_mk (map_continuous _) _⟩ -- def not lemma
-- coherent.L.When intersection may zero-only?
variable {x : X} {p : ℕ → Prop} (H : ContractionSystem x p n) (v : C(B, X)) (t : I)
def faceHomotopy (f : VertexEmbedding k n) (s : MapsInto (B := B) f) (x : DomainSimplex k) :=
    H.homotopy k (v.comp (restrictFace f s)) (t, x)
lemma restrict_facet {f : VertexEmbedding (k+1) n} (s : MapsInto (B := B) f) (i) (x) :
    faceHomotopy H v t f s (facet i x) = faceHomotopy H v t (deleteVertex f i)
    (restrict_deleteVertex f s i) x := by
 unfold faceHomotopy; rw [H.face_compat k (dimension_le f)]; have u : (v.comp (restrictFace f s)).comp (facet i) = v.comp (restrictFace (deleteVertex f i) (restrict_deleteVertex f s i)) := ContinuousMap.ext (fun x => congrArg v (Subtype.ext (DFunLike.congr_fun (faceMap_comp_facet f i) x))); rw [u]
-- first compare to minimal on right
lemma agree_at_common_point {k j} (x : DomainSimplex k) (f : VertexEmbedding k n)
    (s : MapsInto (B := B) f) (g : VertexEmbedding j n) (r : MapsInto (B := B) g)
    (y : DomainSimplex j) (h : faceMap f x = faceMap g y) (q : y ∉ Faces.boundary j) :
    faceHomotopy H v t f s x = faceHomotopy H v t g r y := by
 have u {k j} (a : VertexEmbedding k n) (b : VertexEmbedding j n) {x : DomainSimplex k} {y : DomainSimplex j} (p : x ∉ boundary k) (q : y ∉ boundary j) (k' : faceMap a x = faceMap b y) (s v') : faceHomotopy H v t a s x = faceHomotopy H v t b v' y := by
    have l := range_eq_of_common_interior_point a b _ _ p q k'; obtain rfl := dimension_eq_of_range_eq a b l; obtain rfl := eq_of_range_eq a b l; rw [show x = y from DFunLike.ext _ _ (fun i => (faceMap_coord a x i).symm.trans ((DFunLike.congr_fun k' (a i)).trans (faceMap_coord a y i)))]
 induction k with
 | zero => exact u f g (boundary_zero ▸ notMem_empty x) q h s r
 | succ k ih => by_cases p : x ∈ boundary _; obtain ⟨i, w⟩ := p; obtain ⟨x, rfl⟩ := (mem_range_facet _ i).2 w; exact (restrict_facet H v t s i x).trans (ih x _ _ ((DFunLike.congr_fun (faceMap_comp_facet f i) x).symm.trans h)); exact u f g p q h _ _
lemma faceHomotopies_agree {j : ℕ} (x : DomainSimplex k) (f : VertexEmbedding k n)
    (s : MapsInto (B := B) f) (g : VertexEmbedding j n) (r : MapsInto (B := B) g)
    (y : DomainSimplex j) (h : faceMap f x = faceMap g y) :
    faceHomotopy H v t f s x = faceHomotopy H v t g r y := by
 obtain ⟨l, V, d, z, a, k⟩ := exists_minimal_face g r y; exact (agree_at_common_point H v t x f s V d z (h.trans a) k).trans (agree_at_common_point H v t y g r V d z a k).symm
-- pack maps from compact disjoint union
abbrev FaceIndex := Σ i : Fin (n+1), { f : VertexEmbedding i n// MapsInto (B := B) f }
instance finite_faceIndex : Finite
    (FaceIndex (B := B)) := by have (i : Fin (n+1)) : Finite (VertexEmbedding i n) := Finite.of_injective (fun x : VertexEmbedding i n => ⇑x) DFunLike.coe_injective; infer_instance
abbrev FaceCylinders (B : Set (DomainSimplex n)) :=
    Σ i : FaceIndex (B := B), (I × DomainSimplex i.1.val)
def coverMap : C(FaceCylinders B, I × B) := by
 exact ⟨fun x => (x.2.1, restrictFace x.1.2.val x.1.2.prop x.2.2), continuous_sigma (fun x => continuous_fst.prodMk ((restrictFace x.2.val x.2.prop).continuous.comp continuous_snd))⟩
def CoveredByFaces (B : Set (DomainSimplex n)) : Prop :=
    ∀ x ∈ B,∃ k,∃ f : VertexEmbedding k n, x ∈ range (faceMap f) ∧ MapsInto (B := B) f
lemma isQuotientMap_cover (t : CoveredByFaces B) : IsQuotientMap (coverMap (B := B)) := by
 apply IsQuotientMap.of_surjective_continuous _ (map_continuous _); rintro ⟨i, x, h⟩; obtain ⟨k, f, ⟨y, rfl⟩, p⟩ := t x h; exact ⟨⟨⟨⟨k, Nat.lt_succ_of_le (dimension_le f)⟩, f, p⟩, i, y⟩, rfl⟩
def assembledHomotopy : C(FaceCylinders B, X) :=
    ⟨fun x => faceHomotopy H v x.2.1 x.1.2.val x.1.2.prop x.2.2, continuous_sigma (fun x => (H.homotopy x.1.val (v.comp (restrictFace x.2.val x.2.prop))).continuous)⟩
lemma factorsThrough_boundary : FactorsThrough (assembledHomotopy H v) coverMap := by
 rintro ⟨x, i, l⟩ ⟨y, j, k⟩ h; obtain rfl : i = j := congrArg Prod.fst h; exact faceHomotopies_agree H v i l x.2.val x.2.prop y.2.val y.2.prop k (congrArg (fun x : I× B => x.2.val) h)
include H
lemma exists_contraction (p0 : ∀ i ≤ n, p i) (t : CoveredByFaces B) : Nonempty
    (v.Homotopy (ContinuousMap.const _ x)) := by
 let u := (isQuotientMap_cover t).lift (assembledHomotopy H v) (factorsThrough_boundary H v); have S : u.comp coverMap = assembledHomotopy H v := (isQuotientMap_cover t).lift_comp _ _; have K {k} (f : VertexEmbedding k n) (r : MapsInto (B := B) f) (i : I) (z : DomainSimplex k) : u (i, ⟨faceMap f z, r (mem_range_self z)⟩) = H.homotopy k (v.comp (restrictFace f r)) (i, z) := DFunLike.congr_fun S (show FaceCylinders B from ⟨⟨⟨k, Nat.lt_succ_of_le (dimension_le f)⟩, f, r⟩, i, z⟩);
 refine ⟨u,?_,?_⟩; rintro ⟨x, h⟩; obtain ⟨l, f, ⟨y, rfl⟩, r⟩ := t x h; exact (K f r 0 y).trans (H.at_zero _ (dimension_le f) _ y); rintro ⟨x, h⟩; obtain ⟨l, f, ⟨y, rfl⟩, r⟩ := t x h; exact (K f r 1 y).trans (H.at_one _ (dimension_le f) (p0 _ (dimension_le f)) _ y)
end FaceEmbedding
end
end AlgebraicTopology.HomotopySphere

end

end OAI
