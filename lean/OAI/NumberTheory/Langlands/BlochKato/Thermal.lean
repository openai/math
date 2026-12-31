module

public import OAI.NumberTheory.Langlands.BlochKato.Family
import OAI.NumberTheory.Langlands.BlochKato.FamilyBasic
import OAI.NumberTheory.Langlands.EntropyGeoMetric
import OAI.NumberTheory.Langlands.CAT0RadialCalculus

/-!
# Thermal behavior of an augmented degree

An overall warming contributes precisely the total longitude
times the temperature change.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato

open EN Lab

variable {K : LabelKit} {G : Geo K} {A : Lab K} {f : Family G} {T : Test G}

lemma Family.Law.map_warm [IsCone G] (h : f.Law)
    {x : State G A} (hx : x ∈ (f A).dom) (t : ℝ) :
    warm x t ∈ (f A).dom ∧ f A (warm x t) = f A x := by
  have step {y} (hy : y ∈ (f A).dom) (r : ℝ) :
      warm y r ∈ (f A).dom ∧ f A y ≤ f A (warm y r) := by
    have ha := h.anchor A (2*r)
    have hd := h.map_dilate hy (show (0:ℝ) ≤ 2 by norm_num)
    have p : (0:ℝ) ≤ 1/2 := by norm_num
    have q : (1:ℝ)/2 ≤ 1 := by norm_num
    have eq := interp_warm 0 (dilate 2 y) (2*r) 0 p q
    rw [warm_zero, interp_zero_left _ p q, dilate_dilate _ p (by norm_num)] at eq
    conv_rhs at eq => ring_nf
    rw [one_dilate] at eq
    rw [← eq]
    refine ⟨(f A).concave.1 ha.1 hd.1 p q, le_trans ?_ ((f A).concave.2 ha.1 hd.1 p q)⟩
    rw [ha.2, hd.2]
    linarith
  obtain ⟨hm,hv⟩ := step hx t
  exact ⟨hm, le_antisymm (by simpa using (step hm (-t)).2) hv⟩

/-- Weighted longitude of a test. -/
def Test.capacity (T : Test G) (z : T.Refs A) : ℝ :=
  ∑ i, T.w i * lon (z i)

lemma Test.capacity_concat (T U : Test G) (z : T.Refs A) (w : U.Refs A) :
    (T.append U).capacity (T.concat U z w) = T.capacity z + U.capacity w := by
  unfold capacity
  exact Fintype.sum_sum_type _

lemma Test.Law.value_warm (h : T.Law) (z : T.Refs A) (x : State G A) (t : ℝ) :
    T.value z (warm x t) = T.value z x + t * T.capacity z := by
  unfold value capacity
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [(h.law i).warm_left]; ring

lemma Family.Admits.aug_warm [IsCone G] (h : f.Admits T) (ht : T.Law) (hf : f.Law)
    (z : T.Refs A) {x} (hx : x ∈ (f A).dom) (t : ℝ) :
    f.aug T z (warm x t) = f.aug T z x + t * T.capacity z := by
  rw [h.aug_apply ht, h.aug_apply ht, (hf.map_warm hx _).2, ht.value_warm, add_assoc]

end OAI.NumberTheory.Langlands.BlochKato
