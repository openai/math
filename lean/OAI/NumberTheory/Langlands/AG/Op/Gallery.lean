module

public import OAI.NumberTheory.Langlands.MatricesCast
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Counting to detect a basis in the finite graded span -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.Op

variable {C : Type 1} [Category.{1} C] [BM C] [Biv C] {X Y Y' : C} {f : Y ⟶ X}

lemma HasDegree.fin {x : Op f} {d} (hx : x.HasDegree d) : x ∈ finiteSpan f :=
  Submodule.subset_span (show x ∈ {α | ∃ i, α.HasDegree i} from ⟨d,hx⟩)

lemma span_map {M : Type*} [AddCommGroup M] [Module ℚ M] {l : Op f →ₗ[ℚ] M}
    {s : Submodule ℚ M} (h : ∀ x i, HasDegree x i → l x ∈ s)
    {x} (hx : x ∈ finiteSpan f) : l x ∈ s :=
  show x ∈ s.comap l from (Submodule.span_le.mpr (by rintro a ⟨i,ha⟩; exact h a i ha)) hx

variable [Limits.HasPullbacks C]

lemma scale_fin {r : A X} {x : Op f} (hr : r ∈ finiteSpan _) (hx : x ∈ finiteSpan _) :
    scale r x ∈ finiteSpan _ := by
  refine span_map (fun x i hi => ?_) hx
  exact span_map (l := scale.flip x) (fun r j hj => (hj.thenAs hi _).fin) hr

lemma mul_fin {r s : A X} (hr : r ∈ finiteSpan _) (hs : s ∈ finiteSpan _) :
    r*s ∈ finiteSpan _ :=
  scale_coh r s ▸ scale_fin hr hs

lemma one_fin : (1 : A X) ∈ finiteSpan _ :=
  (unit_degree _).fin

lemma prod_fin {I : Type} (s : Finset I) (r : I → A X) (h : ∀ i, r i ∈ finiteSpan _) :
    ∏ i ∈ s, r i ∈ finiteSpan _ := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.prod_empty]; exact one_fin
  | @insert i t hi ih => rw [Finset.prod_insert hi]; exact mul_fin (h i) ih

variable {I : Type} [Fintype I]

def sumScale (g : I → Op f) : (I → A X) →ₗ[ℚ] Op f :=
  ∑ i, (scale.flip (g i)).comp (LinearMap.proj i)

lemma sumScale_apply (g : I → Op f) (c) :
    sumScale g c = ∑ i, scale (c i) (g i) := by
  rw [sumScale,LinearMap.sum_apply]
  rfl

lemma Generates.count {b : ℤ} (h : Generates b I f) :
    ∃ g : I → Op f, finiteSpan f ≤ LinearMap.range (sumScale g) := by
  obtain ⟨g,d,-,-,gen⟩ := h
  refine ⟨g,Submodule.span_le.mpr ?_⟩
  rintro x ⟨i,hi⟩
  obtain ⟨c,-,rfl⟩ := gen x i hi
  exact ⟨c,sumScale_apply ..⟩

variable {y : I → Op f} {probe : I → Op f →ₗ[ℚ] A X}

/-- Coordinates over base cohomology, not required to hit everything (Euler denominators!). -/
structure Gallery (y : I → Op f) (l : I → Op f →ₗ[ℚ] A X) : Prop where
  count : ∃ g : I → Op f, finiteSpan f ≤ LinearMap.range (sumScale g)
  fin i : y i ∈ finiteSpan _
  map_fin i x : x ∈ finiteSpan _ → l i x ∈ finiteSpan _

  scale i r x : l i (Op.scale r x) = r * l i x
  off i j : i ≠ j → l i (y j) = 0
  diag i : l i (y i) ≠ 0

variable {K : Type 1} [Field K] {φ : A X →+* K}

def columns (m : I → I → K) : (I → K) →ₗ[K] (I → K) where
  toFun x i := ∑ j, x j * m i j
  map_add' _ _ := funext fun i => by simp [add_mul,Finset.sum_add_distrib]
  map_smul' _ _ := funext fun i => by simp [mul_assoc,Finset.mul_sum]

lemma Gallery.null (h : Gallery y probe) (hi : Function.Injective φ)
    {g} (hg : finiteSpan f ≤ LinearMap.range (sumScale (I := I) g)) (c)
    (hz : ∀ i, probe i (sumScale g c) = 0) : c = 0 := by
  let M := columns (fun i j => φ (probe i (g j)))
  have eval (c) (i) : M (φ ∘ c) i = φ (probe i (sumScale g c)) := by
    simp [M, columns, sumScale_apply,h.scale]
  have full (z : I → K) : z ∈ LinearMap.range M := by
    let v (i : I) (j : I) := φ (probe j (y i))
    have hv (i) : v i ∈ LinearMap.range M := by
      obtain ⟨c,hc⟩ := hg (h.fin i)
      exact ⟨_, funext fun j => (eval c j).trans (congrArg _ (congrArg _ hc))⟩
    have e : ∑ i, (z i / v i i) • v i = z := by
      funext j
      rw [Finset.sum_apply,Finset.sum_eq_single j]
      · exact div_mul_cancel₀ _ ((map_ne_zero_iff φ hi).mpr (h.diag j))
      · intro i _ e
        simp [v, h.off _ _ (Ne.symm e)]
      · simp
    rw [← e]; exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (hv i))
  have inj : Function.Injective M := LinearMap.injective_iff_surjective.mpr full
  have e : φ ∘ c = (0 : I → K) := inj (by rw [map_zero]; ext; simp [eval,hz])
  exact funext fun i => hi ((congrFun e i).trans (map_zero φ).symm)

lemma Gallery.zero (h : Gallery y probe) (hi : Function.Injective φ) {x} (hx : x ∈ finiteSpan f)
    (hz : ∀ i, probe i x = 0) : x = 0 := by
  obtain ⟨g,hg⟩ := h.count
  obtain ⟨c,rfl⟩ := hg hx
  rw [h.null hi hg c hz,map_zero]

lemma Gallery.ext (h : Gallery y probe) (hi : Function.Injective φ) {x z}
    (hx : x ∈ finiteSpan f) (hz : z ∈ finiteSpan f)
    (he : ∀ i, probe i x = probe i z) : x = z :=
  sub_eq_zero.mp (h.zero hi ((finiteSpan _).sub_mem hx hz) (fun _ => by rw [map_sub, he,sub_self]))

lemma Gallery.sum (h : Gallery y probe) (i) (c : I → A X) :
    probe i (∑ j, Op.scale (c j) (y j)) = c i * probe i (y i) := by
  rw [map_sum,Finset.sum_eq_single i,h.scale]
  · intro j _ e
    rw [h.scale,h.off _ _ (Ne.symm e),mul_zero]
  · simp

lemma Gallery.clear (h : Gallery y probe) (hi : Function.Injective φ)
    {x} (hx : x ∈ finiteSpan f) :
    ∃ (d : A X) (c : I → A X), d ≠ 0 ∧ d ∈ finiteSpan _ ∧
      (∀ i, c i ∈ finiteSpan _) ∧
      Op.scale d x = ∑ i, Op.scale (c i) (y i) := by
  classical
  let z i := probe i (y i)
  let d := ∏ i, z i
  let c i := (∏ j ∈ Finset.univ.erase i, z j) * probe i x
  have hf i := h.map_fin i _ (h.fin i)
  have dc := prod_fin Finset.univ z hf
  have cc i : c i ∈ finiteSpan _ := mul_fin (prod_fin _ z hf) (h.map_fin _ _ hx)
  refine ⟨d,c,fun hn => ?_,dc,cc,h.ext hi (scale_fin dc hx)
    ((finiteSpan _).sum_mem (fun i _ => scale_fin (cc i) (h.fin i))) (fun i => ?_)⟩
  · have : φ d ≠ 0 := by
      unfold d
      rw [map_prod]
      exact Finset.prod_ne_zero_iff.mpr (fun i _ => (map_ne_zero_iff φ hi).mpr (h.diag i))
    exact this (by rw [hn,map_zero])
  · rw [h.scale,h.sum]
    unfold d c
    rw [← Finset.prod_erase_mul _ z (Finset.mem_univ i),mul_right_comm]


def coeff (y : I → Op f) (probe : I → Op f →ₗ[ℚ] A X)
    (φ : A X →+* K) (x : Op f) (i : I) :=
  φ (probe i x) / φ (probe i (y i))

lemma Gallery.expr (h : Gallery y probe) (hi : Function.Injective φ)
    {x : Op f} {d : A X} {c : I → A X}
    (e : Op.scale d x = ∑ i, Op.scale (c i) (y i)) (i : I) :
    φ d * coeff y probe φ x i = φ (c i) := by
  rw [coeff, ← mul_div_assoc, div_eq_iff ((map_ne_zero_iff φ hi).mpr (h.diag i)),
    ← map_mul,← map_mul, ← h.scale,e,h.sum]

lemma Gallery.expansion (h : Gallery y probe) (hi : Function.Injective φ)
    {x} (hx : x ∈ finiteSpan f)
    (l : Op f →+ K) (hl : ∀ r x, l (Op.scale r x) = φ r * l x) :
    l x = ∑ i, coeff y probe φ x i * l (y i) := by
  obtain ⟨d,c,hd,-,-,e⟩ := h.clear hi hx
  apply mul_left_cancel₀ ((map_ne_zero_iff φ hi).mpr hd)
  rw [← hl,e,map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [hl,← mul_assoc,h.expr hi e]

end OAI.NumberTheory.Langlands.AG.Op
