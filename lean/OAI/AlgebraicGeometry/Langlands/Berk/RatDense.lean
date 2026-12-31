module

public import OAI.AlgebraicGeometry.Langlands.Berk.ChartBasic
public import OAI.AlgebraicGeometry.Langlands.Affinoid.Rational
import Mathlib.Analysis.Normed.Ring.Units

/-! # Rational functions of coordinates, density and consequences -/

@[expose] public section

noncomputable section
open Set Filter Topology

namespace OAI.AlgebraicGeometry.Langlands.Berk

variable {K R A : Type} [NontriviallyNormedField K]
  [CommRing R] [Algebra K R] [NormedCommRing A] [NormedAlgebra K A]

variable {f : R →ₐ[K] A}

def ratAlg (f : R →ₐ[K] A) : Subalgebra K A where
  carrier := {a | ∃ p q, IsUnit (f q) ∧ f p = a * f q}
  algebraMap_mem' c := ⟨algebraMap K R c,1,by simp,by simp⟩
  mul_mem' := by
    rintro a b ⟨p,q,h,e⟩ ⟨r,s,h',e'⟩
    exact ⟨p*r,q*s, by rw [map_mul]; exact h.mul h', by rw [map_mul,e,e',map_mul]; ring⟩
  add_mem' := by
    rintro a b ⟨p,q,h,e⟩ ⟨r,s,h',e'⟩
    exact ⟨p*s+r*q,q*s, by rw [map_mul]; exact h.mul h',
      by rw [map_add,map_mul,map_mul,e,e',map_mul]; ring⟩

theorem mem_rat (a) : f a ∈ ratAlg f := ⟨a,1,by simp,by simp⟩

/-- Rational functions in the image are dense. -/
def RatDense (f : R →ₐ[K] A) := Dense (ratAlg f : Set A)

theorem RatDense.of_denseRange (h : DenseRange f) : RatDense f :=
  Dense.mono (range_subset_iff.mpr mem_rat) h

theorem rat_inverse {a : A} (ha : a ∈ ratAlg f) (hu : IsUnit a) :
    Ring.inverse a ∈ ratAlg f := by
  obtain ⟨p,q,h,e⟩ := ha
  exact ⟨q,p,e.symm ▸ hu.mul h,by rw [e,← mul_assoc,Ring.inverse_mul_cancel _ hu,one_mul]⟩

theorem rat_closure_inverse [CompleteSpace A] {a : A}
    (ha : a ∈ (ratAlg f).topologicalClosure) (hu : IsUnit a) :
    Ring.inverse a ∈ (ratAlg f).topologicalClosure := by
  apply mem_closure_iff_frequently.mpr
  have h := mem_closure_iff_frequently.mp
    (show a ∈ closure (ratAlg f : Set A) from ha)
  intro e
  obtain ⟨b,hb,hbu,h'⟩ := (h.and_eventually ((show ∀ᶠ b in 𝓝 a, IsUnit b from
    Units.isOpen.mem_nhds hu).and
    ((NormedRing.inverse_continuousAt hu.unit).tendsto.eventually e))).exists
  exact h' (rat_inverse hb hbu)

variable {B : Type} [NormedCommRing B] [NormedAlgebra K B]

theorem RatDense.comp [CompleteSpace B] {g : A →ₐ[K] B} (hg : RatDense g)
    (hf : RatDense f) (hc : Continuous g) : RatDense (g.comp f) := by
  have sub : MapsTo g (ratAlg f) (ratAlg (g.comp f)) := by
    rintro a ⟨p,q,h,e⟩
    exact ⟨p,q, h.map g, by rw [AlgHom.comp_apply,e,map_mul]; rfl⟩
  have h (a) : g a ∈ (ratAlg (g.comp f)).topologicalClosure :=
    sub.closure hc (hf a)
  have hsub : ratAlg g ≤ (ratAlg (g.comp f)).topologicalClosure := by
    rintro b ⟨a,d,hu,e⟩
    simpa [e,mul_assoc,Ring.mul_inverse_cancel _ hu] using
      mul_mem (h a) (rat_closure_inverse (h d) hu)
  exact fun b => closure_minimal hsub isClosed_closure (hg b)

theorem RatDense.ext_berk (hf : RatDense f) {x y : Berk A}
    (h : ∀ a, x (f a) = y (f a)) : x = y := by
  ext a
  apply closure_minimal (t := {a | x a = y a}) _
    (isClosed_eq x.lipschitz.continuous y.lipschitz.continuous) (hf a)
  rintro b ⟨p,q,hq,e⟩
  apply mul_right_cancel₀ (hq.map x).ne_zero
  rw [← map_mul, ← e, h p, e,map_mul,h q]

variable [IsUltrametricDist K]

theorem RatDense.log (hf : RatDense f) {x : Berk A} {a : A} (ha : 0 < x a) :
    ∃ p q, 0 < x (f p) ∧ 0 < x (f q) ∧
      ∀ᶠ y in 𝓝 x, Real.log (y a) = Real.log (y (f p)) - Real.log (y (f q)) := by
  obtain ⟨b, ⟨p,q,hq,e⟩,hd⟩ := Metric.mem_closure_iff.mp (hf a) _ ha
  rw [dist_comm, dist_eq_norm] at hd
  have hb (y : Berk A) (h : ‖b-a‖ < y a) : y b = y a := by
    simpa using (y.isNonarchimedean K).add_eq_left_of_lt (map_neg_eq_map y)
      ((y.le_norm _).trans_lt h)
  have hq' : 0 < x (f q) := lt_of_le_of_ne (apply_nonneg _ _) (hq.map x).ne_zero.symm
  refine ⟨p,q, by rw [e,map_mul,hb x hd]; exact mul_pos ha hq', hq', ?_⟩
  filter_upwards [continuous_eval a |>.tendsto x (lt_mem_nhds hd)] with y hy
  rw [e,map_mul,hb y hy,Real.log_mul ((norm_nonneg _).trans_lt hy).ne' (hq.map y).ne_zero]
  simp

open Affinoid
variable [CompleteSpace K] [IsUltrametricDist A] [CompleteSpace A] [Affinoid K A]
  [IsUltrametricDist B] [CompleteSpace B] [Affinoid K B]

theorem RatDense.of_laurent {g : A →ₐ[K] B} {s t}
    (h : IsDom (laurent s t) g) : RatDense g := by
  obtain ⟨z,hz,e⟩ := h.laurent_generates _ _
  refine hz.dense_of_subalgebra _ mem_rat ?_
  rintro (a|b)
  · exact mem_rat _
  · have hu : IsUnit (g b) := isUnit_iff_exists_inv.mpr ⟨_,(mul_comm ..).trans (e b)⟩
    exact ⟨1,b,hu,(map_one g).trans (e b).symm⟩

end OAI.AlgebraicGeometry.Langlands.Berk
