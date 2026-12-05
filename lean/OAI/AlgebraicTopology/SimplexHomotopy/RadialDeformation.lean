module

public import OAI.AlgebraicTopology.SimplexHomotopy.Retracts

namespace OAI

open AlgebraicTopology.SimplexGeometry

@[expose] public section
/-!
# Every simplex D n has a RadialExpansion
barycentric dilation controlled by the minimum coordinate. Keep true HEP for products.
-/
namespace AlgebraicTopology.SimplexHomotopy
open SingularChains SingularChains.Chains Function Set Filter Topology TopologicalSpace Metric
open scoped unitInterval
noncomputable section
variable {n : ℕ}
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {U : Set X} {V : Set Y}
namespace RadialExpansion
namespace Simplex
local notation "N" => Fin (n+1)
local notation "F" => ((n:ℝ)+1)
def minCoordinate (x : DomainSimplex n) := Finset.univ.inf' Finset.univ_nonempty fun i : N => x i
lemma minCoordinate_le (x : DomainSimplex n) (i) : minCoordinate x ≤ x i :=
    Finset.inf'_le _ (Finset.mem_univ i)
lemma minCoordinate_nonneg (x : DomainSimplex n) : 0 ≤ minCoordinate x :=
    Finset.le_inf' _ _ (fun i _ => simplexSet.zero_le x i)
lemma continuous_minCoordinate (_x : DomainSimplex n) : Continuous (minCoordinate (n := n)) :=
    Continuous.finset_inf'_apply _ (fun i _ => (continuous_apply i).comp continuous_subtype_val)
def scaledRadius (n) : C(DomainSimplex n, ℝ) where
 toFun x := 1-(n+1 : ℝ)*minCoordinate x
 continuous_toFun := continuous_const.sub (Continuous.mul continuous_const (continuous_minCoordinate (vertex 0 : DomainSimplex n)))
lemma gauge_nonneg (x : DomainSimplex n) : 0 ≤ scaledRadius n x := by
 have q : ∑ i : N, minCoordinate x ≤ ∑ i : N, x i := Finset.sum_le_sum fun i _ => minCoordinate_le x i; rw [simplexSet.sum_eq_one] at q; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at q; exact sub_nonneg.mpr q
lemma scaledRadius_le (x : DomainSimplex n) : scaledRadius n x ≤ 1 := by
 have k := minCoordinate_nonneg x; change 1-F * minCoordinate x ≤ _; have i : 0 ≤ F := by positivity
 nlinarith
local notation "c" => (F⁻¹)
def expandedCoordinate (x : expansionDomain (scaledRadius n)) (i : Fin (n+1)) : ℝ :=
    c+x.val.2*(x.val.1 i-c)
lemma vertex_count_pos : 0<F := by positivity
lemma mul_reciprocal_card : F*c = 1 := mul_inv_cancel₀ vertex_count_pos.ne'
lemma expandedCoord_nonneg (x : expansionDomain (scaledRadius n)) (i) :
    0 ≤ expandedCoordinate x i := by
 have a := x.prop; obtain ⟨a, t⟩ := a; replace t : x.val.2*(1-F*minCoordinate x.val.1) ≤ 1 := t; unfold expandedCoordinate; apply le_of_mul_le_mul_left (a := F) _ vertex_count_pos; rw [mul_add, mul_reciprocal_card, mul_left_comm F, mul_sub, mul_reciprocal_card, mul_zero];
 set L := (x.val.1 i); have h : x.val.2* (F*minCoordinate x.val.1 - 1) ≤ x.val.2*(F*L-1) := mul_le_mul_of_nonneg_left (by gcongr; exact minCoordinate_le ..) (zero_le_one.trans a)
 linarith
def radialMap (n) : C(expansionDomain (scaledRadius n), DomainSimplex n) := by
 refine ⟨fun x => ⟨expandedCoordinate x, expandedCoord_nonneg x,?_⟩, Continuous.subtype_mk ?_ _⟩; unfold expandedCoordinate; simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, simplexSet.sum_eq_one]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_reciprocal_card, sub_self, mul_zero, add_zero]
 apply continuous_pi; intro i; exact continuous_const.add ((continuous_snd.comp continuous_subtype_val).mul ((((continuous_apply i).comp continuous_subtype_val).comp (continuous_fst.comp continuous_subtype_val)).sub continuous_const)) -- coercion V x i maybe complicated

lemma core_eq {t : DomainSimplex n} : t ∈ Faces.boundary n ↔ minCoordinate t = 0 := by
 constructor; rintro ⟨i, v⟩; exact le_antisymm ((minCoordinate_le t i).trans_eq v) (minCoordinate_nonneg t); intro k; obtain ⟨i,-, v⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun i => t i; exact ⟨i, v.symm.trans k⟩
lemma minCoordinate_expand (x : expansionDomain (scaledRadius n)) : minCoordinate
    (radialMap n x) = c+x.val.2*(minCoordinate x.val.1 - c) := by
 obtain ⟨i,-, t⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun i => x.val.1 i; apply le_antisymm; exact (minCoordinate_le (radialMap n x) i).trans_eq (by rw [show minCoordinate x.val.1 = x.val.1 i from t]; rfl)
 apply Finset.le_inf'; intro i _; change _ ≤ c+ _; apply add_le_add; exact le_rfl; exact mul_le_mul_of_nonneg_left (sub_le_sub_right (minCoordinate_le x.val.1 i) _) (zero_le_one.trans x.prop.1)
-- simplex with marked boundary
variable (n) in
def radialExpansion  : RadialExpansion (Faces.boundary n) := by
 refine ⟨scaledRadius n, scaledRadius_le, gauge_nonneg,?_, radialMap n,?_,?_⟩; ext x; rw [core_eq]; change _ ↔ 1-F*minCoordinate x = 1; exact ⟨fun y => by rw [y, mul_zero, sub_zero], fun h => (mul_eq_zero.mp (sub_eq_self.mp h)).resolve_left vertex_count_pos.ne'⟩
 · intro x; apply DFunLike.ext; intro i; change c+ 1*(x i-c) = x i; ring
 intro x; change 1-F*minCoordinate (radialMap n x) = _*(1-F*minCoordinate x.val.1); rw [minCoordinate_expand x, mul_add, mul_reciprocal_card (n := n), mul_left_comm F, mul_sub, mul_reciprocal_card]; ring
end Simplex

-- push a RadialExpansion via homeomorphism
protected def pull (H : X ≃ₜ Y) (p : RadialExpansion V) (h : U = H ⁻¹' V) : RadialExpansion U := by
 let f : C(X, ℝ) := p.gauge.comp ⟨H, H.continuous⟩; let k : C(expansionDomain f, expansionDomain p.gauge) := ⟨fun x => ⟨(H x.val.1, x.val.2), x.prop⟩, by fun_prop⟩
 refine ⟨f, fun x => p.le (H x), fun x => p.lower (H x), Set.ext (fun x =>?_ ), (show C(Y, X) from ⟨H.symm, H.symm.continuous⟩).comp (p.expand.comp k),?_ ,?_⟩
 · rw [h]; exact p.mem_iff_gauge_eq_one (H x)
 · intro x; change H.symm (p.expand (unitScale (H x) (p.le _))) = x; rw [p.expand_unit, H.symm_apply_apply]
 intro x; change p.gauge (H (H.symm (p.expand (k x)))) = _; rw [H.apply_symm_apply]; exact p.gauge_expand _

-- clock I RadialExpansion at both endpoints; will allow HEP with edges fully fixed.
abbrev endpoints : Set (↥I) := {0, 1}
def interval : RadialExpansion endpoints :=
    RadialExpansion.pull SingularChains.Paths.intervalHomeomorph.symm (Simplex.radialExpansion 1) (by
 ext x; obtain ⟨x, rfl⟩ := SingularChains.Paths.intervalHomeomorph.surjective x; simp only [mem_insert_iff, mem_singleton_iff, Set.mem_preimage, Homeomorph.symm_apply_apply]; rw [show (0 :↥I) = SingularChains.Paths.intervalHomeomorph (vertex 0) from rfl, show (1 :↥I) = SingularChains.Paths.intervalHomeomorph (vertex 1) from rfl]; simp only [EmbeddingLike.apply_eq_iff_eq]; constructor; rintro (rfl|rfl); exact ⟨1, rfl⟩; exact ⟨0, rfl⟩
 rintro ⟨i, v⟩; obtain ⟨y, q⟩ := (Faces.mem_range_facet x i).2 v; have : Subsingleton (DomainSimplex 0) := inferInstanceAs (Subsingleton ↥(simplexSet (Fin 1))); rw [← q, Subsingleton.elim y (vertex 0), face_vertex]; fin_cases i; exact Or.inr rfl; exact Or.inl rfl)
lemma closed (p : RadialExpansion U) : IsClosed U :=
    p.rim ▸ isClosed_eq p.gauge.continuous continuous_const
lemma extend_homotopy (p : RadialExpansion U) (f : C(X, Y)) (g : C(I × U, Y))
    (t : ∀ x : U, f x.val = g (0, x)) : ∃ H : C(I × X, Y), (∀ x : X, H (0, x) = f x) ∧ ∀ x :
    I× U, H (x.1, x.2.val) = g x := by
 let L : Set (relativeCylinder U) := {x| x.val.1 = 0}; let Z : Set (relativeCylinder U) := {x| x.val.2 ∈ U}; let y (x : L) := f x.val.val.2; let k (x : Z) := g (x.val.val.1, (⟨x.val.val.2, x.prop⟩ : U)); let w (x : Z) := x.val.val; have C : IsClosed (relativeCylinder U) := by unfold relativeCylinder; exact (isClosed_eq continuous_fst continuous_const).union ((p.closed).preimage continuous_snd)
 obtain ⟨H,Y,W⟩:= paste_closed (U:=L) (V:=Z) (isClosed_eq (by fun_prop) continuous_const) ((p.closed).preimage (continuous_snd.comp continuous_subtype_val)) (eq_univ_of_forall (fun x=> x.prop)) (ContinuousMap.mk y (by unfold y; fun_prop)) ⟨k,by unfold k; fun_prop⟩ (by intro x a b; exact (t (⟨x.val.2,b⟩:U)).trans (congrArg g (Prod.ext a.symm rfl)))
 refine ⟨H.comp p.retraction,?_ ,?_⟩; intro x; rw [ContinuousMap.comp_apply, p.retreat_rim (x := (0, x)) (Or.inl rfl)]; exact Y (⟨⟨(0, x), Or.inl rfl⟩, rfl⟩ : L)
 intro x; rw [ContinuousMap.comp_apply,p.retreat_rim (x:=(x.1,x.2.val)) (Or.inr x.2.prop)]; exact W (⟨⟨(x.1,x.2.val),Or.inr x.2.prop⟩,x.2.prop⟩:Z) -- ordering trailing goals
end RadialExpansion
end
end AlgebraicTopology.SimplexHomotopy

end

end OAI
