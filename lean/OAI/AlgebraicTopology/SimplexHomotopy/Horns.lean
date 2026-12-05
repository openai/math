module

public import OAI.AlgebraicTopology.SimplexHomotopy.RadialDeformation

namespace OAI

open AlgebraicTopology.SimplexGeometry

@[expose] public section
/-!
# Horn geometry in genuine map classes of spaces
-/
namespace AlgebraicTopology.SimplexHomotopy
open SingularChains SingularChains.Chains Function Set Filter Topology TopologicalSpace Metric
open SingularChains.SimplexCone
open scoped unitInterval
noncomputable section
variable {X : Type*} [TopologicalSpace X]
namespace Faces
variable {n : ℕ} (i : Fin (n+2))
def horn := faceUnion {i}ᶜ
-- min other, nonempty
def minOtherCoordinate (x : DomainSimplex (n+1)) :=
    Finset.univ.inf' Finset.univ_nonempty (fun j : Fin (n+1) => x (i.succAbove j))
lemma minOther_le (x : DomainSimplex (n+1)) (j) : minOtherCoordinate i x ≤ x (i.succAbove j) :=
    Finset.inf'_le _ (Finset.mem_univ j)
lemma minOther_nonneg (x : DomainSimplex (n+1)) : 0 ≤ minOtherCoordinate i x :=
    Finset.le_inf' _ _ fun _j _ => simplexSet.zero_le x _
lemma continuous_minOther : Continuous (minOtherCoordinate i) :=
    Continuous.finset_inf'_apply _ (fun j _ => (continuous_apply (i.succAbove j)).comp continuous_subtype_val)
lemma minOther_eq_zero (x : DomainSimplex (n+1)) (w : x ∈ horn i) : minOtherCoordinate i x = 0 := by
 obtain ⟨j, t, h⟩ := w; have u : j ≠ i := t; rcases Fin.eq_self_or_eq_succAbove i j with k|⟨j, rfl⟩; exact (u k).elim; exact le_antisymm ((minOther_le i x j).trans_eq h) (minOther_nonneg ..)
def hornCoordinate (x : DomainSimplex (n+1)) (j : Fin (n+2)) :=
    if j = i then x j + (n+1 : ℝ)*minOtherCoordinate i x else x j-minOtherCoordinate i x
def retractHorn (x : DomainSimplex (n+1)) : DomainSimplex (n+1) := by
 refine ⟨hornCoordinate i x, fun j =>?_,?_⟩; rcases Fin.eq_self_or_eq_succAbove i j with l|⟨j, rfl⟩; rw [l, hornCoordinate, ite_eq_left rfl]; exact add_nonneg (simplexSet.zero_le ..) (mul_nonneg (by positivity) (minOther_nonneg ..)); rw [hornCoordinate, ite_eq_right (Fin.succAbove_ne i j), sub_nonneg]; exact minOther_le ..
 rw [Fin.sum_univ_succAbove _ i]; have u:= simplexSet.sum_eq_one x; rw [Fin.sum_univ_succAbove _ i] at u; simp only [hornCoordinate,ite_true,Fin.succAbove_ne, ite_false] -- maybe mvars; then cancel
 simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; linarith
lemma exists_horn_retraction : ∃ f : C(DomainSimplex (n+1), ↥(horn i)), ∀ x :
    horn i, f x.val = x := by
 have H (x : DomainSimplex (n+1)) : retractHorn i x ∈ horn i := by obtain ⟨j,-, w⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun j => x (i.succAbove j); exact ⟨i.succAbove j, Fin.succAbove_ne i j, by change hornCoordinate i _ _ = 0; rw [hornCoordinate, ite_eq_right (Fin.succAbove_ne i j), show minOtherCoordinate i x = _ from w, sub_self]⟩
 have k : Continuous (retractHorn i) := by
   apply Continuous.subtype_mk; apply continuous_pi; intro j; change Continuous (fun x : DomainSimplex (n+1) => hornCoordinate i x j); unfold hornCoordinate; split_ifs; exact ((continuous_apply j).comp continuous_subtype_val).add (continuous_const.mul (continuous_minOther i)); exact ((continuous_apply j).comp continuous_subtype_val).sub (continuous_minOther i)
 refine ⟨⟨fun x => ⟨retractHorn i x, H x⟩, k.subtype_mk H⟩,?_⟩; intro x; apply Subtype.ext; change retractHorn i x.val = x.val; apply DFunLike.ext; intro j; change hornCoordinate ..= _; unfold hornCoordinate; rw [minOther_eq_zero i x.val x.prop, mul_zero, add_zero, sub_zero, ite_self]

-- all but one given face.A higher horn also use.
lemma exists_horn_filler (f : Fin (n+2) → C(DomainSimplex n, X))
    (h : ∀ j w, j ≠ i → w ≠ i → ∀ x y : DomainSimplex n, facet j x = facet w y → f j x = f w y) :
    ∃ g : C(DomainSimplex (n+1), X),∀ j ≠ i, g.comp (facet j) = f j := by
 obtain ⟨p,v⟩:= BoundaryGluing.extend_compatible_faces ({i}ᶜ) f (fun j v w t=>h j w v t); obtain ⟨K,k⟩:= exists_horn_retraction i; refine ⟨p.comp K, fun x t=> ContinuousMap.ext ?_⟩; intro y; let e : facet x y∈ faceUnion {i}ᶜ:= facet_mem_union x t y; change p (K (facet x y))=_; rw [show K (facet x y)= (⟨facet x y,e⟩:faceUnion {i}ᶜ) from k ⟨_,e⟩]; exact v x t y -- function implicit?
-- need restriction to missing face.So give direct null extension uniqueness if fillers agreeing on horn
lemma facet_mem_horn (x : DomainSimplex n) (h : x ∈ boundary n) :
    facet i x ∈ horn i := by obtain ⟨j, h⟩ := h; exact ⟨i.succAbove j, Fin.succAbove_ne i j, (SimplexCone.facet_succAbove i x j).trans h⟩
lemma homotopic_missing_face (f g : C(DomainSimplex (n+1), X))
    (p : ∀ j ≠ i, f.comp (facet j) = g.comp (facet j)) : (f.comp (facet i)).HomotopicRel
    (g.comp (facet i)) (boundary n) := by
 have w {x} (e : x ∈ horn i) : f x = g x := by obtain ⟨j, v, h⟩ := e; obtain ⟨x, rfl⟩ := (mem_range_facet x j).2 h; exact DFunLike.congr_fun (p j v) x
 obtain ⟨K, r⟩ := exists_horn_retraction i; let S := (Chains.incl (horn i)).comp K; have eq (x y : DomainSimplex (n+1)) : True := trivial; let L (x : I × DomainSimplex n) := (facet i x.2); let H (x : I × DomainSimplex n) : DomainSimplex (n+1) := ⟨(1-x.1.val) • (L x).val + x.1.val • (S (L x)).val, convex_simplexSet _ (L x).prop (S (L x)).prop (unitInterval.one_minus_nonneg _) x.1.prop.1 (by simp)⟩; have c : Continuous H := by apply Continuous.subtype_mk; have l : Continuous L := (facet i).continuous.comp continuous_snd; fun_prop
 have ot (x : DomainSimplex n) : H (0, x) = facet i x := by apply Subtype.ext; simp [H, L]
 have rt (x : DomainSimplex n) : H (1, x) = S (facet i x) := by apply Subtype.ext; simp [H, L]
 have a (r' : I) (x : DomainSimplex n) (t : x ∈ boundary n) : H (r', x) = facet i x := by apply Subtype.ext; change (1-r'.val) • (facet i x).val+r'.val • ((S (facet i x)).val) = _; rw [show S (facet i x) = facet i x from (congrArg Subtype.val (r (⟨_, facet_mem_horn i x t⟩ : horn i))), ← add_smul, sub_add_cancel, one_smul]
 have U (f : C(DomainSimplex (n+1), X)) : Nonempty ((f.comp (facet i)).HomotopyRel (f.comp (S.comp (facet i))) (boundary n)) := by
    refine ⟨{ toContinuousMap := f.comp ⟨H, c⟩
              map_zero_left x := congrArg f (ot x)
              map_one_left x := congrArg f (rt x)
              prop' t := fun x b => congrArg f (a t x b)}⟩
 have v : f.comp (S.comp (facet i)) = g.comp (S.comp (facet i)) := ContinuousMap.ext (fun x => w (K (facet i x)).prop); exact ContinuousMap.HomotopicRel.trans (U f) (v ▸ ContinuousMap.HomotopicRel.symm (U g))
end Faces
end
end AlgebraicTopology.SimplexHomotopy

end

end OAI
