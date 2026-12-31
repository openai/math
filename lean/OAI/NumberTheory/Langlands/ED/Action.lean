module

public import OAI.NumberTheory.Langlands.ED.Torsion
public import OAI.NumberTheory.Langlands.ED.Pencil

/-!
# Viewing arrows as functions on torsion points
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED

open Torsion
open scoped Ac
open Division (Arrow)

variable {d : Type} [Fintype d] [Division] [TorsionData]

open scoped Classical in
/-- A total linear inverse to torsion evaluation. Only used meaningfully
on the corresponding section space. -/
def Torsion.arrowOf (W V : Width d) : ((d → P) → K0) →ₗ[K0] Arrow W V :=
  if h : (arEval (W := W) (V := V)).ker = ⊥ then
    (arEval.exists_leftInverse_of_injective h).choose
  else 0

variable {C : Ac}

/-- Action of a section, given by its torsion evaluations. -/
def Diagram.act (A : Diagram d C) (W V : Width d) (f : (d → P) → K0) :
    Mor (A W) (A V) := A.map (arrowOf W V f)

variable [TorsionLaws] {W V : Width d}

namespace Torsion

@[simp] lemma arrowOf_arEval (a : Arrow W V) : arrowOf W V (arEval a) = a := by
  classical
  have h := LinearMap.ker_eq_bot.mpr (TorsionLaws.injective W V)
  rw [arrowOf, dite_eq_left h]
  exact LinearMap.congr_fun (arEval.exists_leftInverse_of_injective h).choose_spec a

lemma arEval_arrowOf {f} (hf : f ∈ gamma (V-W)) : arEval (arrowOf W V f) = f := by
  have h : ∃ a : Arrow W V, arEval a = f := by
    obtain ⟨a, rfl⟩ := hf
    have h : ∃ b : Arrow (0+W) (V-W+W), arEval b = arEval a :=
      ⟨Division.tensor a (Division.id W),
        by rw [TorsionLaws.eval_tensor, TorsionLaws.eval_id, mul_one]⟩
    rwa [zero_add, sub_add_cancel] at h
  obtain ⟨a, rfl⟩ := h
  rw [arrowOf_arEval]

lemma arrowOf_mul {Z : Width d} {f g} (hf : f ∈ gamma (V-W)) (hg : g ∈ gamma (Z-V)) :
    arrowOf W Z (f*g) = Division.comp (arrowOf W V f) (arrowOf V Z g) := by
  rw [← arrowOf_arEval (Division.comp ..), TorsionLaws.eval_comp, arEval_arrowOf hf, arEval_arrowOf hg]

lemma arrowOf_one (W : Width d) : arrowOf W W 1 = Division.id W := by
  rw [← TorsionLaws.eval_id W, arrowOf_arEval]

end Torsion

@[simp] lemma Diagram.act_arEval (A : Diagram d C) (a : Arrow W V) :
    A.act W V (arEval a) = A.map a := by rw [act, arrowOf_arEval]

namespace IsPencil

variable {T : Target C} {A : Diagram d C} (h : IsPencil T Set.univ A)

include h

lemma act_one (W) : A.act W W 1 = aid _ := by
  rw [Diagram.act, arrowOf_one, h.id W (Set.mem_univ _)]

lemma act_mul {Z : Width d} {f g} (hf : f ∈ gamma (V-W)) (hg : g ∈ gamma (Z-V)) :
    A.act W Z (f*g) = A.act W V f ≫ₐ A.act V Z g := by
  rw [Diagram.act, arrowOf_mul hf hg]
  exact h.comp (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _) ..

section
omit [TorsionLaws]

lemma act_add (W V) (f g) : A.act W V (f+g) = A.act W V f + A.act W V g := by
  rw [Diagram.act, map_add]
  exact h.add (Set.mem_univ _) (Set.mem_univ _) ..

lemma act_zero (W V) : A.act W V 0 = 0 := by
  simpa using h.act_add W V 0 0

lemma act_neg (W V) (f) : A.act W V (-f) = -A.act W V f :=
  eq_neg_of_add_eq_zero_left (by rw [← h.act_add, neg_add_cancel, h.act_zero])

lemma act_sub (W V) (f g) : A.act W V (f-g) = A.act W V f - A.act W V g := by
  rw [sub_eq_add_neg, h.act_add, h.act_neg, sub_eq_add_neg]

lemma act_sum (W V) {ι : Type*} (s : Finset ι) (f : ι → (d → P) → K0) :
    A.act W V (∑ i ∈ s, f i) = ∑ i ∈ s, A.act W V (f i) := by
  classical
  induction s using Finset.induction_on <;> simp_all [h.act_zero, h.act_add]

end

lemma act_smul_left (W V) (c : K0) (f) :
    A.act W V (c • f) = T.scalar c (A W) ≫ₐ A.act W V f := by
  rw [Diagram.act, map_smul, ← h.scalar _ (Set.mem_univ _), Diagram.act,
    ← h.comp (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _)]
  congr 1
  apply TorsionLaws.injective
  rw [TorsionLaws.eval_comp, map_smul, map_smul, TorsionLaws.eval_id, smul_mul_assoc, one_mul]

lemma act_smul_right (W V) (c : K0) (f) :
    A.act W V (c • f) = A.act W V f ≫ₐ T.scalar c (A V) := by
  rw [Diagram.act, map_smul, ← h.scalar _ (Set.mem_univ _), Diagram.act,
    ← h.comp (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _)]
  congr 1
  apply TorsionLaws.injective
  rw [TorsionLaws.eval_comp, map_smul, map_smul, TorsionLaws.eval_id, mul_smul_comm, mul_one]

end IsPencil

end OAI.NumberTheory.Langlands.ED
