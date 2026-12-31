module

public import OAI.Geometry.PlaneColoring.Cover.PolishSpace
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-!
# Stationary laws on regular covers

We only require stationarity under `3ℤ²`.
-/

@[expose] public section

noncomputable section

open Set Filter _root_.Topology TopologicalSpace _root_.MeasureTheory
namespace OAI.Geometry.PlaneColoring

abbrev Site := ℤ × ℤ

namespace Site

def vec : Site →+ ℂ where
  toFun z := ⟨3 * z.1, 3 * z.2⟩
  map_zero' := by apply Complex.ext <;> simp
  map_add' _ _ := by apply Complex.ext <;> simp [mul_add]

lemma dist_vec_lower {z w : Site} (h : z ≠ w) : 3 ≤ dist (vec z) (vec w) := by
  rw [dist_eq_norm, ← map_sub]
  have aux : ∀ a : ℤ, a ≠ 0 → (3 : ℝ) ≤ |3 * (a : ℝ)| := by
    intro a ha
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3)]
    exact le_mul_of_one_le_right (by norm_num) (by exact_mod_cast Int.one_le_abs ha)
  by_cases e : z.1 = w.1
  · exact le_trans (aux (z.2 - w.2)
      (sub_ne_zero.mpr fun e' => h (Prod.ext e e'))) (Complex.abs_im_le_norm (vec (z - w)))
  · exact le_trans (aux (z.1 - w.1) (sub_ne_zero.mpr e)) (Complex.abs_re_le_norm (vec (z - w)))

end Site

namespace Cover

instance : MeasurableSpace Cover := borel _
instance : BorelSpace Cover := ⟨rfl⟩

lemma measurable_of_hit {X : Type*} [MeasurableSpace X] {f : X → Cover}
    (h : ∀ a U, IsOpen U → MeasurableSet {x | (f x a ∩ U).Nonempty}) : Measurable f := by
  have := (countable_countableBasis ℂ).to_subtype
  let g (H : Cover) (i : Color × countableBasis ℂ) := (H i.1 ∩ i.2.1).Nonempty
  have hb := isBasis_countableBasis ℂ
  have hg : Measurable g := measurable_pi_iff.mpr fun i => measurableSet_setOfPred.mp
    (isOpen_hit i.1 (hb.isOpen i.2.2)).measurableSet
  have aux : ∀ H K : Cover, g H = g K → ∀ a, H a ⊆ K a := by
    intro H K e a x hx
    by_contra hn
    obtain ⟨V, hV, hxV, hs⟩ :=
      hb.exists_subset_of_mem_open hn (K.closed a).isOpen_compl
    have hy : g K (a, ⟨V, hV⟩) := by rw [← e]; exact ⟨x, hx, hxV⟩
    obtain ⟨y, hyK, hyV⟩ := hy
    exact hs hyV hyK
  have he := hg.measurableEmbedding fun H K e =>
    Cover.ext fun a => (aux H K e a).antisymm (aux K H e.symm a)
  exact he.measurable_comp_iff.mp (measurable_pi_iff.mpr fun i =>
    measurableSet_setOfPred.mp (h i.1 _ (hb.isOpen i.2.2)))

def Stationary (μ : Measure Cover) : Prop :=
  ∀ z : Site, MeasurePreserving (fun H => H.shift (Site.vec z)) μ μ

def HasLaw : Prop :=
  ∃ μ : ProbabilityMeasure Cover, Stationary μ

end OAI.Geometry.PlaneColoring.Cover
