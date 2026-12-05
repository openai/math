module

public import OAI.AlgebraicTopology.SimplexHomotopy.AlternatingSum
public import OAI.AlgebraicTopology.SingularChains.LowDegrees

namespace OAI

open AlgebraicTopology.SimplexGeometry

@[expose] public section
/-!
# Elementary simplex topology

A13 proof objective: justify weak homotopy dependence on homology for simply connected acyclic
(A there will be obtained by removing a chart ball). This advances toward HE verification, does
NOT formalize the Freedman classification.
-/
namespace AlgebraicTopology.SimplexHomotopy
open SingularChains SingularChains.Chains Function Set Filter Topology TopologicalSpace Metric
open SingularChains.SimplexCone
open scoped unitInterval
noncomputable section
variable {n m : ℕ}

namespace Faces
def boundary (n : ℕ) : Set (DomainSimplex n) := {x| ∃ i, x i = 0}
def faceUnion (U : Set (Fin (n+1))) := {x : DomainSimplex n | ∃ i ∈ U, x i = 0}
@[simp] lemma faceUnion_univ : faceUnion (univ : Set (Fin (n+1))) = boundary n := by ext; simp [faceUnion, boundary]
lemma isClosed_faceUnion (U : Set (Fin (n+1))) : IsClosed (faceUnion U) := by
 let Y (i : Fin (n+1)) := {x : DomainSimplex n| x i = 0}; have H : faceUnion U = ⋃ i ∈ U, Y i := by ext; simp [Y, faceUnion]
 rw [H]; exact U.toFinite.isClosed_biUnion (fun x _ => isClosed_eq ((continuous_apply x).comp continuous_subtype_val) continuous_const)
lemma isClosed_boundary : IsClosed
    (boundary n) := by rw [← faceUnion_univ]; exact isClosed_faceUnion _
lemma mem_range_facet (x : DomainSimplex (n+1)) (i : Fin (n+2)) : x ∈ range (facet i) ↔ x i = 0 := by
 constructor; rintro ⟨y, rfl⟩; exact SimplexCone.facet_coord_self i y; intro u; have v := simplexSet.sum_eq_one x; rw [Fin.sum_univ_succAbove _ i, u, zero_add] at v; let y : DomainSimplex n := ⟨fun j => x (i.succAbove j), fun _ => simplexSet.zero_le x _, v⟩; refine ⟨y, DFunLike.ext _ _ ?_⟩; intro q; rcases Fin.eq_self_or_eq_succAbove i q with t|⟨j, rfl⟩; subst q; exact (SimplexCone.facet_coord_self ..).trans u.symm; exact SimplexCone.facet_succAbove i y j
lemma facet_mem_boundary (i : Fin (n+2)) (x : DomainSimplex n) : facet i x ∈ boundary (n+1) :=
    ⟨i, SimplexCone.facet_coord_self i x⟩
lemma facet_mem_union (i : Fin (n+2)) {U : Set (Fin (n+2))} (t : i ∈ U) (x : DomainSimplex n) :
    facet i x ∈ faceUnion U := ⟨i, t, SimplexCone.facet_coord_self i x⟩
lemma isClosedEmbedding_facet (i : Fin (n+2)) : IsClosedEmbedding (facet i):= ((facet i).continuous.isClosedEmbedding (fun x _y t=> DFunLike.ext _ _ (fun j=> ((SimplexCone.facet_succAbove i x j).symm.trans ((DFunLike.congr_fun t (i.succAbove j)).trans (SimplexCone.facet_succAbove ..)))))) -- name syntax
lemma mem_boundary_of_face_intersection {i j : Fin (n+2)} {x y : DomainSimplex n} (h : i ≠ j)
    (t : facet i x = facet j y) : x ∈ boundary n := by
 rcases Fin.eq_self_or_eq_succAbove i j with r|⟨s, rfl⟩; exact (h r.symm).elim; exact ⟨s, (SimplexCone.facet_succAbove i x s).symm.trans ((DFunLike.congr_fun t _).trans (SimplexCone.facet_coord_self ..))⟩
lemma common_subface {i j : Fin (n+2)} (h : i ≤ j) {x y : DomainSimplex (n+1)}
    (w : facet i.castSucc x = facet j.succ y) : ∃ z, facet j z = x ∧ facet i z = y := by
 have t : x j = 0 := (SimplexCone.facet_succAbove i.castSucc x j).symm.trans ((DFunLike.congr_fun w _).trans (by rw [Fin.succAbove_of_le_castSucc _ _ (show i.castSucc ≤ j.castSucc from h)]; exact SimplexCone.facet_coord_self ..)); obtain ⟨Z, rfl⟩ := (mem_range_facet x j).2 t; exact ⟨Z, rfl, (isClosedEmbedding_facet j.succ).injective ((DFunLike.congr_fun (facet_facet h) Z).symm.trans w)⟩
-- spelling compatible in higher horns
variable {X : Type*} [TopologicalSpace X]
lemma agree_on_intersection {V : Set (Fin (n+3))}
    {f : ∀ _i : Fin (n+3), C(DomainSimplex (n+1), X)}
    (H : ∀ i j : Fin (n+2), i ≤ j → i.castSucc ∈ V → j.succ ∈ V → (f i.castSucc).comp (facet j) = (f j.succ).comp (facet i)) (i j : Fin (n+3)) (x : DomainSimplex (n+1)) (k : i ∈ V) (v : j ∈ V) (y : DomainSimplex (n+1)) (t : facet i x = facet j y) : f i x = f j y := by
 have a (i j : Fin (n+3)) (x : DomainSimplex (n+1)) (k : i ∈ V) (v : j ∈ V) (y : DomainSimplex (n+1)) (t : facet i x = facet j y) (p : i<j) : f i x = f j y := by
    obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last (x := i) (fun t => not_lt.mpr (Fin.le_last j) (t ▸ p)); obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero (i := j) (fun t => not_lt.mpr (Fin.zero_le i.castSucc) (t ▸ p)); have e : i ≤ j := by change i.val<j.val+1 at p; omega
    obtain ⟨z, rfl, rfl⟩ := common_subface e t; exact DFunLike.congr_fun (H _ _ e k v) z
 rcases lt_trichotomy i j with w|w|w; exact a i j x k v y t w; subst i; rw [(isClosedEmbedding_facet j).injective t]; exact (a j i y v k x t.symm w).symm
end Faces
-- glue arbitrary face set, in product compact time
namespace BoundaryGluing
open Faces
section
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
variable (U : Set (Fin (n+2)))
-- use sigma product compact; no local-finiteness assumptions.
def includeFace (x : Fin (n+2)) (t : x ∈ U) : C(DomainSimplex n, ↥(Faces.faceUnion U)) :=
    ⟨fun p => ⟨facet x p, facet_mem_union x t p⟩, by fun_prop⟩
def coverMap : C(Y × (U × DomainSimplex n), Y × faceUnion U) := by
 let g (x : U × DomainSimplex n) := includeFace U x.1.val x.1.prop x.2; have k : Continuous g := continuous_prod_of_discrete_left.mpr fun a => (includeFace U a.val a.prop).continuous; exact ⟨fun t => (t.1, g t.2), continuous_fst.prodMk (k.comp continuous_snd)⟩
lemma isQuotientMap_cover : IsQuotientMap (coverMap (Y := Y) U) := by
 apply IsQuotientMap.of_surjective_continuous _ (map_continuous _); rintro ⟨x, t, h⟩; obtain ⟨i, h, v⟩ := h; obtain ⟨p, rfl⟩ := (mem_range_facet t i).2 v; exact ⟨(x, ⟨i, h⟩, p), rfl⟩

omit [CompactSpace Y] [T2Space Y] in
lemma coverMap_apply (p : DomainSimplex n) (z : Y) (i) (t : i ∈ U) : coverMap U (z, ⟨i, t⟩, p) =
    (z, (⟨facet i p, facet_mem_union i t p⟩ : faceUnion U)) := rfl
omit [CompactSpace Y] [T2Space Y] in
lemma coverMap_val (x : Y×(U × DomainSimplex n)) : coverMap U x =
    (x.1, (⟨facet x.2.1.val x.2.2, facet_mem_union _ x.2.1.prop x.2.2⟩ : faceUnion U)) := rfl
def familyMap (f : Fin (n+2) → C(Y× DomainSimplex n, X)) : C(Y × (U × DomainSimplex n), X) := by
 let F (x : Y×(U × DomainSimplex n)) := f x.2.1.val (x.1, x.2.2)
 exact ⟨F, (show Continuous (fun x : U × (Y×DomainSimplex n) => f x.1.val x.2) from continuous_prod_of_discrete_left.mpr (fun i => map_continuous (f i.val))).comp (f := fun x : Y × (U× DomainSimplex n) => (x.2.1, x.1, x.2.2)) (continuous_snd.fst.prodMk (continuous_fst.prodMk continuous_snd.snd))⟩
omit [CompactSpace Y] [T2Space Y] in
lemma familyMap_apply (f : Fin (n+2) → C(Y× DomainSimplex n, X)) (x) :
    familyMap U f x = f x.2.1.val (x.1, x.2.2) := rfl
omit [CompactSpace Y] [T2Space Y] in
lemma factorsThrough_cover (f : Fin (n+2) → C(Y× DomainSimplex n, X))
    (h : ∀ i ∈ U,∀ j ∈ U,∀ z : Y, ∀ p q : DomainSimplex n, facet i p = facet j q → f i (z, p) = f j (z, q)) : FactorsThrough (familyMap U f) (coverMap (Y := Y) U) := by
 intro x y w; rw [coverMap_val, coverMap_val] at w; have k := congrArg (fun x : Y × faceUnion U => x.1) w; have m := congrArg (fun x : Y × faceUnion U => x.2.val) w; rw [familyMap_apply, familyMap_apply, show x.1 = y.1 from k]; exact h x.2.1.val x.2.1.prop y.2.1.val y.2.1.prop y.1 x.2.2 y.2.2 m
theorem descend_cover (G : C(Y × (U × DomainSimplex n), X))
    (k : FactorsThrough G (coverMap U)) : ∃ H : C(Y× faceUnion U, X), H.comp (coverMap U) = G :=
    ⟨(isQuotientMap_cover (Y := Y) U).lift G k, (isQuotientMap_cover (Y := Y) U).lift_comp G k⟩
theorem extend_family (f : Fin (n+2) → C(Y× DomainSimplex n, X))
    (h : ∀ i ∈ U,∀ j ∈ U,∀ z : Y, ∀ p q : DomainSimplex n, facet i p = facet j q → f i (z, p) = f j (z, q)) : ∃ g : C(Y × faceUnion U, X), ∀ z : Y, ∀ i, ∀ h : i ∈ U,∀ p, g (z, ⟨facet i p, facet_mem_union i h p⟩) = f i (z, p) := by

 obtain ⟨H, z⟩ := descend_cover U (familyMap U f) (factorsThrough_cover U f h); refine ⟨H, fun y i e p =>?_⟩; let x : Y × (U × DomainSimplex n) := (y, ⟨i, e⟩, p); rw [← coverMap_apply U]; exact ((show H (coverMap U x) = familyMap U f x from DFunLike.congr_fun z x).trans (familyMap_apply U f x))
-- special with parameter zero
lemma extend_compatible_faces (f : Fin (n+2) → C(DomainSimplex n, X))
    (h : ∀ i ∈ U,∀ j ∈ U,∀ p q : DomainSimplex n, facet i p = facet j q → f i p = f j q) : ∃ g : C(↥(faceUnion U), X),∀ i,∀ h : i ∈ U,∀ p, g ⟨facet i p, facet_mem_union i h p⟩ = f i p := by
 obtain ⟨g, t⟩ := extend_family U (fun i => (f i).comp (.snd : C(Unit× DomainSimplex n, DomainSimplex n))) (fun i v j u _ => h i v j u); exact ⟨g.comp (ContinuousMap.prodMk (.const _ ()) (.id _)), fun i e => t () i e⟩
end
end BoundaryGluing
end
end AlgebraicTopology.SimplexHomotopy

end

end OAI
