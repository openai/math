module

public import OAI.AlgebraicTopology.SimplexHomotopy.HomotopyExtension

namespace OAI

open AlgebraicTopology.SimplexGeometry

@[expose] public section
/-!
Extending a compatible family of homotopies one dimension at a time while preserving agreement
on faces.
-/
namespace AlgebraicTopology.SimplexHomotopy.SkeletalHomotopy
open Function Set Filter Topology TopologicalSpace Metric SingularChains SingularChains.Chains Faces
open scoped unitInterval
noncomputable section
variable {X : Type} [TopologicalSpace X] {x : X} {n : ℕ} {p : ℕ → Prop}

lemma boundary_zero : boundary 0 =∅ := by
 apply eq_empty_of_forall_notMem; rintro x ⟨i, u⟩; have k := simplexSet.sum_eq_one x; fin_cases i; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at k; exact zero_ne_one (u.symm.trans k)
namespace ContractionSystem
-- all maps with budget.
lemma exists_zero (h : p 0 → NullHomotopicRelBoundary x 0) : Nonempty (ContractionSystem x p 0) := by
 classical
 have v (f : SingularSimplex X 0) : ∃ H : C(I × DomainSimplex 0, X), (∀ x', H (0, x') = f x') ∧ (p 0 → ∀ t, H (1, t) = x) ∧ (f = ContinuousMap.const _ x → ∀ t, H t = x) := by
   by_cases t : f = ContinuousMap.const _ x; subst f; exact ⟨.const _ x, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩; let L : IsEmpty (boundary 0) := boundary_zero ▸ inferInstanceAs (IsEmpty ↥(∅: Set (DomainSimplex 0))); obtain ⟨a, v,-, w⟩ := extend_boundary_homotopy f (ContinuousMap.const _ x) (fun y => isEmptyElim y) (fun _ t => rfl) h; exact ⟨a, v, w, fun u => (t u).elim⟩
 choose G a b c using v; let f : ∀ n, SingularSimplex X n → C(I × DomainSimplex n, X) := Function.update (fun n (p : SingularSimplex X n) => ContinuousMap.const (↥I × DomainSimplex n) x) 0 G; have t : f 0 = G := update_self ..; exact ⟨⟨f, by intro n p X t'; obtain rfl := Nat.eq_zero_of_le_zero p; rw [t]; exact a X t', by intro n p u y q; obtain rfl := Nat.eq_zero_of_le_zero p; rw [t]; exact b y u q, by intro n l v; obtain rfl := Nat.eq_zero_of_le_zero l; rw [t]; exact c _ rfl v, by intro n v; omega⟩⟩
-- higher prescription gluing
variable (g : ContractionSystem x p n)
def faceHomotopy (f : SingularSimplex X (n+1)) (i : Fin (n+2)) := g.homotopy n (f.comp (facet i))
-- pair compatibility using ContractionSystem hypothesis and actual maps
lemma faceHomotopies_agree (f : SingularSimplex X (n+1)) {i j : Fin (n+2)}
    {t t' : DomainSimplex n} (h : facet i t = facet j t') (y : I) : faceHomotopy g f i
    (y, t) = faceHomotopy g f j (y, t') := by
 cases n with
 | zero=> by_cases t:i=j; subst j; rw [(Faces.isClosedEmbedding_facet i).injective h]; exact (boundary_zero ▸ (Faces.mem_boundary_of_face_intersection t h)).elim -- false spelling
 | succ n =>
   let H (i : Fin (n+3)) : C(DomainSimplex (n+1), X) := (faceHomotopy g f i).comp (ContinuousMap.prodMk (.const _ y) (.id _)); refine agree_on_intersection (f := H) (V := univ) ?_ i j _ (mem_univ _) (mem_univ _) _ h; intro i j l _ _; refine ContinuousMap.ext (fun z =>?_)
   change g.homotopy (n+1) (f.comp (facet i.castSucc)) (y, facet j z) = g.homotopy (n+1) (f.comp (facet j.succ)) (y, facet i z); rw [g.face_compat n le_rfl, g.face_compat n le_rfl, ContinuousMap.comp_assoc, ContinuousMap.comp_assoc, facet_facet l]
def boundaryHomotopy (f : SingularSimplex X (n+1)) : C(I × boundary (n+1), X):= (BoundaryGluing.extend_family univ (faceHomotopy g f) (fun _ _ _ _ y _ _ v=> faceHomotopies_agree g f v y)).choose.comp (ContinuousMap.prodMk (.fst) ⟨fun p=>⟨p.2.val,(Set.ext_iff.mp (Faces.faceUnion_univ (n:=n+1)) _).2 p.2.prop⟩,by fun_prop⟩) -- `.. v y`
include g
lemma boundaryHomotopy_apply (f : SingularSimplex X (n+1)) (t : DomainSimplex n) (s : I) (i) :
    boundaryHomotopy g f (s, ⟨facet i t, facet_mem_boundary i t⟩) = faceHomotopy g f i (s, t) :=
    (BoundaryGluing.extend_family univ (faceHomotopy g f) (fun _a _ _b _ y _ _ v => faceHomotopies_agree g f v y)).choose_spec s i (mem_univ i) t
lemma exists_extended_homotopy (f : SingularSimplex X (n+1))
    (h : p (n+1) → NullHomotopicRelBoundary x (n+1)) (w : p (n+1) → p n) : ∃ H : C(I × DomainSimplex (n+1), X), (∀ x', H (0, x') = f x') ∧
     (∀ i t s, H (t, facet i s) = faceHomotopy g f i (t, s)) ∧ (p (n+1) → ∀ t, H (1, t) = x) ∧ (f = ContinuousMap.const _ x → ∀ t, H t = x) := by
 by_cases v : f = ContinuousMap.const _ x; subst f; refine ⟨ContinuousMap.const _ x, fun t => rfl, fun i t s => ?_, fun _ _ => rfl, fun _ _ => rfl⟩; exact (g.const n le_rfl _).symm
 obtain ⟨a, k, c, u⟩ := extend_boundary_homotopy f (boundaryHomotopy g f) (p := p) (by
   rintro ⟨x, i, t⟩; obtain ⟨x, rfl⟩ := (mem_range_facet x i).2 t; exact ((boundaryHomotopy_apply g f x 0 i).trans (g.at_zero n le_rfl _ _)).symm) (by
  rintro v ⟨x, i, t⟩; obtain ⟨x, rfl⟩ := (mem_range_facet x i).2 t; rw [boundaryHomotopy_apply]; exact g.at_one n le_rfl (w v) _ _) h
 refine ⟨a, k, fun i t s => (c _ ⟨_, facet_mem_boundary i s⟩).trans (boundaryHomotopy_apply g f s t i), u, fun p => (v p).elim⟩
include g in
lemma extend_succ (h : p (n+1) → NullHomotopicRelBoundary x (n+1)) (w : p (n+1) → p n) :
    Nonempty (ContractionSystem x p (n+1)) := by
 choose H a b c t using (fun f => exists_extended_homotopy g f h w); let G : ∀ m, SingularSimplex X m → C(I× DomainSimplex m, X) := Function.update g.homotopy (n+1) H
 have e : G (n+1) = H := update_self ..; have r (i) (h : i ≤ n) : G i = g.homotopy i := update_of_ne (by omega : i ≠ n+1) ..
 refine ⟨G, ?_, ?_, ?_,?_⟩
 · intro i v b x; by_cases l : i = n+1; subst i; rw [e]; exact a b x; rw [r i (by omega), g.at_zero i (by omega)]
 · intro i v c' f t'; by_cases l : i = n+1; subst i; rw [e]; exact c f c' t'; rw [r i (by omega), g.at_one i (by omega) c']
 · intro i v t'; by_cases u : i = n+1; subst i; rw [e]; exact t _ rfl t'; rw [r i (by omega), g.const i (by omega)]
 intro i v f u p y; by_cases l : i = n; subst i; rw [e, b f y u p, r n le_rfl]; rfl; rw [r (i+1) (by omega), r i (by omega)]; exact g.face_compat i (by omega) _ _ _ _
omit g
lemma exists_through_dimension (h : ∀ i ≤ n, p i → NullHomotopicRelBoundary x i)
    (w : ∀ i<n, p (i+1) → p i) : Nonempty
    (ContractionSystem x p n) := by induction n with | zero => exact exists_zero (h 0 le_rfl)| succ n ih => exact ((ih (fun i b => h i (by omega)) (fun i b => w i (by omega))).some).extend_succ (h _ le_rfl) (w _ (by omega))
end ContractionSystem
end
end AlgebraicTopology.SimplexHomotopy.SkeletalHomotopy

end

end OAI
