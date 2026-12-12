module

public import OAI.AlgebraicGeometry.ZilberPink.AdjointTensor.Differential
import OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.Current.OperatorTuples

/-!
# Span of representation matrices

Uses Burnside from `OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.Current.Model`
(cf. the use in `OAI.NumberTheory.Transcendence.PeriodBounds.PeriodDetection.Harmony`).
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AdjointTensor

open Matrix
open OAI.NumberTheory.Transcendence Groups
open Pink

namespace FaithfulTensor

open Function
open Module (Dual)

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Frame

open scoped Classical

open OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.Current

variable {G : QGrp} (A : Adj G)

private abbrev action (i : Atom G) : Model i.U :=
  ⟨i.U, bracket A i⟩

private lemma irr (i : Atom G) : (action A i).Irr := by
  intro N h
  change Submodule ℂ i.U at N
  have stable : RepStable (Ad G) (N.map i.U.subtype) := by
    refine (repStable_ambientAd_iff G.closed A.conn _).mpr ?_
    rintro x hx _ ⟨y, hy, rfl⟩
    refine Submodule.iSup_induction _ (motive := fun x => ⁅x, y.val⁆ ∈ N.map i.U.subtype)
      (A.cover.ge hx) ?_ ?_ ?_
    · intro j z hz
      by_cases e : j = i
      · subst j
        exact ⟨_, h ⟨z, hz⟩ y hy, rfl⟩
      · rw [A.apart e hz y.property]
        exact Submodule.zero_mem _
    · rw [zero_lie]
      exact Submodule.zero_mem _
    · intro x z a b
      rw [add_lie]
      exact Submodule.add_mem _ a b
  have inj := Submodule.map_injective_of_injective i.U.subtype_injective
  by_cases n : N.map i.U.subtype = ⊥
  · exact .inl (inj (n.trans (Submodule.map_bot ..).symm))
  right
  apply inj
  rw [i.min _ stable (Submodule.map_subtype_le ..) n]
  simp

variable [Fintype (Atom G)] (F : Frame G)

abbrev span := Submodule.span ℂ (Set.range F.mat)

lemma one_mem : (1 : F.Mat) ∈ F.span :=
  Submodule.subset_span ⟨1, by rw [← rep_val, map_one, Units.val_one]⟩

lemma mul_mem {B C : F.Mat} (b : B ∈ F.span) (c : C ∈ F.span) : B * C ∈ F.span := by
  suffices F.span * F.span ≤ F.span from this (Submodule.mul_mem_mul b c)
  rw [span, Submodule.span_mul_span]
  apply Submodule.span_mono
  rintro _ ⟨_, ⟨g, rfl⟩, _, ⟨h, rfl⟩, rfl⟩
  exact ⟨g*h, (congrArg Units.val (map_mul F.rep g h)).trans (Units.val_mul ..)⟩

lemma diff_mem (z : lieOf G.sub) : F.diff z ∈ F.span := by
  rw [diff, lieMatrixMap_eq]
  exact ZTangent.deriv_mem _ F.span (f := F.mat) (fun g => Submodule.subset_span ⟨g, rfl⟩)

include A

lemma slot (i : Atom G) (f : Module.End ℂ i.U) :
    ∃ B ∈ F.span, ∀ x, B *ᵥ F.col x = F.col (update x i (f (x i))) := by
  have : FiniteDimensional ℂ (action A i).V :=
    inferInstanceAs (FiniteDimensional ℂ i.U)
  induction (irr A i).word_span.ge (Submodule.mem_top (x := f))
      using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨l, rfl⟩ := hf
    induction l with
    | nil =>
      refine ⟨1, F.one_mem, fun x => ?_⟩
      rw [one_mulVec, Model.word_nil, Module.End.one_apply, update_eq_self]
    | cons u l ih =>
      obtain ⟨B, b, e⟩ := ih
      let z : lieOf G.sub := ⟨u.val, i.le u.property⟩
      refine ⟨_, F.mul_mem (F.diff_mem z) b, fun x => ?_⟩
      rw [← mulVec_mulVec, e, F.diff_col A i z u.property, update_self, update_idem,
        Model.word_cons]
      rfl
  | zero =>
    refine ⟨0, F.span.zero_mem, fun x => ?_⟩
    rw [zero_mulVec, LinearMap.zero_apply, MultilinearMap.map_update_zero]
  | add _ _ _ _ a b =>
    obtain ⟨B, h, e⟩ := a
    obtain ⟨C, k, d⟩ := b
    exact ⟨_, F.span.add_mem h k, fun x => by
      rw [add_mulVec, e, d, LinearMap.add_apply, MultilinearMap.map_update_add]⟩
  | smul t _ _ a =>
    obtain ⟨B, h, e⟩ := a
    exact ⟨_, F.span.smul_mem t h, fun x => by
      rw [smul_mulVec, e, LinearMap.smul_apply, MultilinearMap.map_update_smul]⟩

lemma slots (f : (i : Atom G) → Module.End ℂ i.U) :
    ∃ B ∈ F.span, ∀ x, B *ᵥ F.col x = F.col (fun i => f i (x i)) := by
  suffices h : ∀ s : Finset (Atom G), ∃ B ∈ F.span, ∀ x,
      B *ᵥ F.col x = F.col (fun i => if i ∈ s then f i (x i) else x i) by
    simpa only [Finset.mem_univ, ↓reduceIte] using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1, F.one_mem, fun x => by simp⟩
  | @insert i s n ih =>
    obtain ⟨B, b, e⟩ := ih
    obtain ⟨C, c, d⟩ := F.slot A i (f i)
    refine ⟨_, F.mul_mem c b, fun x => ?_⟩
    rw [← mulVec_mulVec, e, d, ite_eq_right n]
    refine congrArg F.col (funext fun j => ?_)
    by_cases h : j = i
    · subst j; simp
    · simp [h]

lemma rankOne (j : F.J) (v : F.J → ℂ) :
    ∃ B ∈ F.span, ∀ x, B *ᵥ F.col x = F.col x j • v := by
  induction F.span_col.ge (Submodule.mem_top (x := v)) using Submodule.span_induction with
  | mem v h =>
    obtain ⟨y, rfl⟩ := h
    obtain ⟨B, b, e⟩ := F.slots A fun i => (F.test j ∘ₗ i.U.subtype).smulRight (y i)
    exact ⟨B, b, fun x => (e x).trans (F.col.map_smul_univ (fun i => F.test j (x i)) y)⟩
  | zero => exact ⟨0, F.span.zero_mem, fun x => by rw [zero_mulVec, smul_zero]⟩
  | add _ _ _ _ a b =>
    obtain ⟨B, h, e⟩ := a
    obtain ⟨C, k, d⟩ := b
    exact ⟨_, F.span.add_mem h k, fun x => by rw [add_mulVec, e, d, smul_add]⟩
  | smul t _ _ a =>
    obtain ⟨B, h, e⟩ := a
    exact ⟨_, F.span.smul_mem t h, fun x => by rw [smul_mulVec, e, smul_comm]⟩

lemma full : F.span = ⊤ := by
  apply top_unique
  intro M _
  choose B b e using fun j => F.rankOne A j (Mᵀ j)
  have h : ∑ j, B j = M := F.ext_col fun x => by
    rw [sum_mulVec, mulVec_eq_sum _ M]
    refine Finset.sum_congr rfl fun j _ => (e j x).trans (funext fun i => ?_)
    exact mul_comm _ _
  exact h ▸ F.span.sum_mem (fun j _ => b j)

end Frame
end FaithfulTensor
end OAI.AlgebraicGeometry.ZilberPink.AdjointTensor
