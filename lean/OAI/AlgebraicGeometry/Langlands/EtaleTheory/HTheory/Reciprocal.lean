module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Trace
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.GAlg.ContractionBase

/-! # Reciprocal eigenvalue via scaled pairings -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory
open CategoryTheory NumberTheory.Langlands.AG Space

variable {K R : Type} [Field K] [Field R]
variable {X Y : Over (spec K)} {i n : ℕ}

open Module.End
open Function

section
variable {V : Type*} [AddCommGroup V] [Module R V] [Module.Finite R V]

private lemma eigen_scaled (f : Module.End R V) (φ : V →ₗ[R] R)
    {a c : R} (hc : c ≠ 0) (h : ∀ x, a * φ (f x) = c * φ x) {x} (hx : φ x ≠ 0) :
    ∃ b, HasEigenvalue f b ∧ a*b=c := by
  have ha : a ≠ 0 := by
    intro ha
    have e := h x
    rw [ha, zero_mul] at e
    exact mul_ne_zero hc hx e.symm
  let b := a⁻¹ * c
  have hb : a * b = c := mul_inv_cancel_left₀ ha c
  refine ⟨b, ?_, hb⟩
  rw [hasEigenvalue_iff, eigenspace_def]
  intro he
  obtain ⟨y, rfl⟩ := LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp he) x
  apply hx
  change φ (f y - b • y) = 0
  rw [map_sub, map_smul, sub_eq_zero, smul_eq_mul]
  exact mul_left_cancel₀ ha (by rw [h, ← mul_assoc a b, hb])

end

variable (T : HTheory K R)
variable (B : Type) [Field B] [Algebra R B]

/-- A family of orientations detecting nonzero vectors. -/
structure Colors (X : Over (spec K)) where
  φ (d) : T.HB B X (2*d) →ₗ[B] B
  detect {i : ℕ} (v : T.HB B X i) (hv : v ≠ 0) :
    ∃ (d j : ℕ) (e : j+i=2*d) (x : T.HB B X j), φ d ((T.HB B X).cup e x v) ≠ 0

variable {T B}

namespace Colors

def Scales (t : T.Colors B X) (s : T.Colors B Y) (f : X ⟶ Y) (q : B) : Prop :=
  ∀ d x, t.φ d (T.pullB B f _ x) = q^d * s.φ d x

variable {q : B} {g : X ⟶ X}

lemma companion (hf : ∀ i, Module.Finite R (T.H X i)) {t : T.Colors B X}
    (h : t.Scales t g q) (hq : q ≠ 0) {a} (ha : HasEigenvalue (T.pullB B g i) a) :
    ∃ d j b, i+j=2*d ∧ HasEigenvalue (T.pullB B g j) b ∧ a*b=q^d := by
  obtain ⟨v, hv⟩ := ha.exists_hasEigenvector
  obtain ⟨d, j, e, x, hx⟩ := t.detect v hv.2
  let ψ := (t.φ d).comp (((T.HB B X).cup e).flip v)
  have hs (y) : a * ψ (T.pullB B g j y) = q^d * ψ y := by
    change a • t.φ d ((T.HB B X).cup e (T.pullB B g j y) v) = _
    rw [← map_smul, ← map_smul, ← hv.apply_eq_smul, ← GAlg.Hom.map_cup, h]
    rfl
  have : Module.Finite B (T.HB B X j) := Module.Finite.base_change R B (T.H X j)
  obtain ⟨b, hb, hb'⟩ := eigen_scaled (T.pullB B g j) ψ (pow_ne_zero d hq) hs hx
  exact ⟨d, j, b, by omega, hb, hb'⟩

variable (h : T.Basic) (C : Components X) (t : ∀ a, T.Colors B (C.Y a))

def glue : T.Colors B X where
  φ d := ∑ a, ((t a).φ d).comp (T.pullB B (C.inc a) _)
  detect {i} v hv := by
    obtain ⟨a, ha⟩ : ∃ a, T.pullB B (C.inc a) i v ≠ 0 := by
      by_contra! h0
      exact hv (h.components_extB B C fun a => by simp [h0])
    obtain ⟨d, j, e, x, hx⟩ := (t a).detect _ ha
    refine ⟨d, j, e, h.insertB B C a x, ?_⟩
    rw [LinearMap.sum_apply, Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
    · rw [LinearMap.comp_apply, GAlg.Hom.map_cup, h.pull_insertB B]
      exact hx
    · intro _ _ ha
      rw [LinearMap.comp_apply, GAlg.Hom.map_cup, h.pull_insertB_other B C ha.symm]
      simp

lemma glue_apply (d : ℕ) (x) :
    (glue h C t).φ d x = ∑ a, (t a).φ d (T.pullB B (C.inc a) _ x) := by simp [glue]

lemma scales_glue (A : PieceAction C g) (hA : Bijective A.idx)
    (hs : ∀ a, (t a).Scales (t (A.idx a)) (A.run rfl) q) :
    (glue h C t).Scales (glue h C t) g q := by
  intro d x
  rw [glue_apply, glue_apply, Finset.mul_sum]
  refine Fintype.sum_bijective A.idx hA _ _ fun a => ?_
  rw [← pullB_comp_apply, A.comm rfl, pullB_comp_apply, hs a]

end Colors

namespace PD

variable {d : ℕ} {S : Square X d} {z : T.H S.Y (2*d)} (h : T.PD S z)

variable (B)

def pointOrientation (d' : ℕ) : T.HB B X (2*d') →ₗ[B] B :=
  if e : d = d' then e ▸ (h.baseChange B).orientation else 0

def colors : T.Colors B X where
  φ := pointOrientation B h
  detect {i} v hv := by
    refine ⟨d, ?_⟩
    simp only [pointOrientation, dite_true]
    by_contra! he
    exact hv ((h.baseChange B).eq_zero v (fun e y => he _ e y))

lemma scales {S' : Square Y d} {z'} (h' : T.PD S' z')
    {f : X ⟶ Y} {q : ℕ}
    (hs : T.pull f _ (T.pointClass S' z') = (q : R)^d • T.pointClass S z) :
    (h.colors B).Scales (h'.colors B) f q := by
  intro d' x
  by_cases e : d = d'
  · subst d'
    simp only [colors, pointOrientation, dite_true]
    induction x using GAlg.baseChange_induction with
    | add _ _ a b => simp [a, b, mul_add]
    | smul t _ a => rw [map_smul, map_smul, map_smul, a, smul_eq_mul, smul_eq_mul, mul_left_comm]
    | inc y =>
      rw [GAlg.Hom.baseChange_inc, h.baseChange_orientation B, h'.baseChange_orientation B]
      obtain ⟨t, rfl⟩ := h'.point_basis.2 y
      unfold pointClass at hs
      simp [hs, h.orientation_pt, h'.orientation_pt, mul_comm]
  · simp [colors, pointOrientation, e]

end PD
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory
