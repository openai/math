module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Len.Len
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Homotopy
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Algebra.Order.Field.Power
import OAI.NumberTheory.BirchSwinnertonDyer.ComplexesSES


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open BSD.SharedCat
open scoped ENNReal

noncomputable section

namespace BSD.P3.Jensen

open Paired

variable {C : Type*} [Category C] [Abelian C]

private lemma lower {A B : C} (s : BinSum A B) (p : A ⟶ A) (c : A ⟶ B) [Mono p] :
    let f := s.mat s p 0 c (𝟙 B)
    Mono f ∧ Nonempty (cokernel f ≅ cokernel p) := by
  intro f
  have h₁ : f ≫ s.fst = s.fst ≫ p := by simp [f, BinSum.mat_fst, BinSum.desc]
  have h₂ : f ≫ s.snd = s.fst ≫ c + s.snd := by simp [f, BinSum.mat_snd, BinSum.desc]
  have h₃ : s.inr ≫ f = s.inr := s.hom_ext (by simp [h₁]) (by simp [h₂])
  have h₄ : s.inl ≫ f = p ≫ s.inl + c ≫ s.inr :=
    s.hom_ext (by simp [h₁]) (by simp [h₂])
  constructor
  · refine ⟨fun g g' e ↦ ?_⟩
    have he : g ≫ s.fst = g' ≫ s.fst := by
      rw [← cancel_mono p, Category.assoc, Category.assoc, ← h₁]
      simp only [← Category.assoc, e]
    refine s.hom_ext he ?_
    have ee := e =≫ s.snd
    simp only [Category.assoc, h₂, Preadditive.comp_add] at ee
    simpa only [← Category.assoc, he, add_right_inj] using ee
  · have hr : s.inr ≫ cokernel.π f = 0 := by rw [← h₃]; simp
    have h : f ≫ s.fst ≫ cokernel.π p = 0 := by rw [← Category.assoc, h₁]; simp
    have h' : p ≫ s.inl ≫ cokernel.π f = 0 := by
      simpa [hr] using (h₄ =≫ cokernel.π f).symm
    refine ⟨cokernel.desc _ _ h, cokernel.desc _ _ h', ?_, ?_⟩
    · rw [← cancel_epi (cokernel.π f)]
      apply s.hom_ext' <;> simp [hr]
    · rw [← cancel_epi (cokernel.π p)]
      simp

open _root_.HomologicalComplex HomologicalComplex

variable (K : Pair C ℤ)

/-- Cancel the contractible source of the triangular boundary map;
the complement here is a quotient (not necessarily split). -/
lemma cancel (hp : ∀ i, Mono (K.blocks.p i)) :
    ∃ Q : CochainComplex C ℤ,
      (∀ i, Nonempty (Q.X i ≅ cokernel (K.blocks.p (i-1)))) ∧
      (∀ i, Nonempty (K.complex.homology i ≅ Q.homology i)) := by
  let T : Pair C ℤ := ⟨K.R, ⟨0, 0, 0, fun _ ↦ 𝟙 _⟩,
    by constructor <;> intros <;> simp⟩
  let s := std K.R
  let b := T.boundary K s s (fun _ ↦ 𝟙 _)
  have hb (i : ℤ) : Mono (b.f i) ∧ Nonempty (cokernel (b.f i) ≅ cokernel (K.blocks.p (i-1))) := by
    unfold b
    rw [Pair.boundary_f, Category.id_comp, Category.comp_id]
    exact lower (s i) _ _
  refine ⟨cokernel b, fun i ↦ ?_, fun i ↦ ?_⟩
  · obtain ⟨e⟩ := (hb i).2
    exact ⟨PreservesCokernel.iso (eval _ _ i) b ≪≫ e⟩
  · have : Mono b := mono_of_mono_f _ fun i ↦ (hb i).1
    have h := IsSES.cokernel b
    have (j : ℤ) : IsIso (T.blocks.p j) := inferInstanceAs (IsIso (𝟙 _))
    have ha := T.acyclic s
    have := (h.exact₂ i).mono_iff.mpr ((ha _).isZero_homology.eq_of_src _ _)
    have := (h.exact₃ i).epi_iff.mpr ((ha _).isZero_homology.eq_of_tgt _ _)
    have := isIso_of_mono_of_epi (homologyMap (cokernel.π b) i)
    exact ⟨asIso (homologyMap (cokernel.π b) i)⟩

section

variable {M : Type*} [AddCommMonoid M] [PartialOrder M]

/-- Split pivot lengths into cohomology and cancelling terms. -/
lemma decompose (hp : ∀ i, Mono (K.blocks.p i)) (L : Len C M) :
    ∃ b : ℤ → M, ∀ i,
      L (cokernel (K.blocks.p (i-1))) = b (i-1) + L (K.complex.homology i) + b i := by
  obtain ⟨Q, hx, hh⟩ := cancel K hp
  refine ⟨fun i ↦ L.rk (Q.toCycles i (i+1)), fun i ↦ ?_⟩
  have hl : L.rk (Q.iCycles i) + L.rk (Q.toCycles i (i+1)) = L (Q.X i) := by
    have e : ExactPair (Q.iCycles i) (Q.toCycles i (i+1)) := by
      rw [← exactPair_comp_mono_iff (Q.iCycles _), toCycles_i]
      exact .of_isKernel _ (Q.cyclesIsKernel _ _ (by simp))
    exact L.rk_add_rk e.exact
  have hr : L.rk (Q.toCycles (i-1) i) + L.rk (Q.homologyπ i) = L (Q.cycles i) :=
    L.rk_add_rk (ExactPair.of_isCokernel _ (Q.homologyIsCokernel (i-1) i (by simp))).exact
  dsimp only
  rw [← L.len_iso (hx i).some, L.len_iso (hh i).some, ← hl,
    L.rk_of_mono, ← hr, L.rk_of_epi (Q.homologyπ _), sub_add_cancel]

end

variable (L : Len C ℝ≥0∞)

lemma le_pivot (hp : ∀ i, Mono (K.blocks.p i)) (i : ℤ) :
    L (K.complex.homology i) ≤ L (cokernel (K.blocks.p (i-1))) := by
  obtain ⟨_, h⟩ := decompose K hp L
  rw [h]
  exact le_add_self.trans le_self_add

lemma tsum_le_pivot (hp : ∀ i, Mono (K.blocks.p i)) :
    (∑' i, L (K.complex.homology i)) ≤ ∑' i, L (cokernel (K.blocks.p i)) := by
  rw [← (Equiv.subRight (1:ℤ)).tsum_eq (fun i ↦ L (cokernel (K.blocks.p i)))]
  exact ENNReal.tsum_le_tsum (le_pivot K L hp)

lemma summable_alternating {a : ℤ → ℝ≥0∞} (ha : (∑' i, a i) < ∞) :
    Summable (fun i ↦ (-1)^i * (a i).toReal) := by
  refine .of_norm_bounded (ENNReal.summable_toReal ha.ne) fun i ↦ ?_
  simp [Real.norm_eq_abs, abs_mul, abs_zpow]

private lemma alternating {a b c : ℤ → ℝ≥0∞}
    (h : ∀ i, a (i-1) = b (i-1) + c i + b i)
    (ha : (∑' i, a i) < ∞) (hc : (∑' i, c i) < ∞) :
    (∑' i, (-1)^i * (c i).toReal) = ∑' i, (-1)^(i+1) * (a i).toReal := by
  have hb : (∑' i, b i) < ∞ := by
    rw [← (Equiv.subRight (1:ℤ)).tsum_eq a] at ha
    exact lt_of_le_of_lt (ENNReal.tsum_le_tsum fun i ↦
      show b i ≤ a (i-1) from by rw [h]; exact le_add_self) ha
  let B : ℤ → ℝ := fun i ↦ (-1)^i * (b i).toReal
  have hB : Summable B := summable_alternating hb
  let e := Equiv.subRight (1 : ℤ)
  have hB' : Summable (fun i ↦ -B (e i)) := (e.summable_iff.mpr hB).neg
  trans ∑' i, (-B (e i) + (-1)^i * (c i).toReal + B i)
  · have h₁ : Summable (fun i ↦ -B (e i) + (-1)^i * (c i).toReal) :=
      hB'.add (summable_alternating hc)
    rw [h₁.tsum_add hB, hB'.tsum_add (summable_alternating hc), tsum_neg, e.tsum_eq]
    simp
  · conv_rhs => rw [← e.tsum_eq]
    refine tsum_congr fun i ↦ ?_
    change _ = (-1)^(i-1+1) * (a (i-1)).toReal
    have fb := ENNReal.lt_top_of_tsum_ne_top hb.ne
    have fc := ENNReal.lt_top_of_tsum_ne_top hc.ne
    rw [sub_add_cancel, h, ENNReal.toReal_add (ENNReal.add_ne_top.mpr
      ⟨(fb _).ne, (fc _).ne⟩) (fb i).ne, ENNReal.toReal_add (fb _).ne (fc _).ne,
      mul_add, mul_add]
    simp [B, e, zpow_sub₀ (by simp : (-1:ℝ) ≠ 0), div_neg]

/-- Algebraic Euler formula. -/
lemma euler (hp : ∀ i, Mono (K.blocks.p i))
    (h : (∑' i, L (cokernel (K.blocks.p i))) < ∞) :
    (∑' i, (-1)^i * (L (K.complex.homology i)).toReal) =
      ∑' i, (-1)^(i+1) * (L (cokernel (K.blocks.p i))).toReal := by
  obtain ⟨_, hb⟩ := decompose K hp L
  exact alternating hb h ((tsum_le_pivot K L hp).trans_lt h)

end BSD.P3.Jensen

end
end OAI.NumberTheory.BirchSwinnertonDyer
