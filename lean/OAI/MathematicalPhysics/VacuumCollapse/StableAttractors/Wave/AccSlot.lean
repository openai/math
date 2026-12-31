module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Bilinear form of acceleration terms

Each term of `Coeff.acc` is determined by a coefficient and a
derivative of order at most two. Write the acceleration as a
single sum over slots, pairing these inputs by fixed continuous
bilinear maps. See `Coeff.acc_slots`.

Indexing differential monomials (ordered derivative words).
For example this makes it easy to commute acceleration
with multiplication, or recover jet bounds inductively in the
number of time derivatives.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave

set_option autoImplicit false
open scoped Accelerate FastAdditive

/-- Index terms of `Coeff.acc`. -/
abbrev AccSlot := (Fin 3 × Fin 3) ⊕ Fin 3 ⊕ Option (Fin 4)

variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace AccSlot

/-- The derivative word for a slot: spatial pair, mixed pair, or lower order. -/
@[expose] def part : AccSlot → List (Fin 4)
  | .inl p => [p.1.succ, p.2.succ]
  | .inr (.inl i) => [i.succ, 0]
  | .inr (.inr j) => j.toList

theorem length_part (s : AccSlot) : s.part.length ≤ 2 := /-impl-/ by decide +revert

theorem count_time (s : AccSlot) : s.part.count 0 ≤ 1 := /-impl-/ by decide +revert

/-- The action of a slot, as an explicit formula. -/
@[expose] def act (s : AccSlot) (P : Coeff ι) (u : ι → E) : ι → E :=
  match s with
  | .inl p => P.p.c p.1 p.2 • u
  | .inr (.inl i) => (2 * P.p.d i) • u
  | .inr (.inr j) => fun i => ∑ k, P.low j i k • u k

-- begin internal

private def key (s : AccSlot) (P : Coeff ι) : (ι → E) →L[ℝ] ι → E :=
  match s with
  | .inl p => P.p.c p.1 p.2 • .id ℝ _
  | .inr (.inl i) => (2 * P.p.d i) • .id ℝ _
  | .inr (.inr j) => .pi fun i => ∑ k, P.low j i k • ContinuousLinearMap.proj k

private lemma key_apply (s : AccSlot) (P : Coeff ι) (u : ι → E) :
    key s P u = s.act P u := by
  rcases s with _ | _ | _
  · rfl
  · rfl
  · funext i
    simp only [key, ContinuousLinearMap.pi_apply, sum_apply, smul_apply,
      ContinuousLinearMap.proj_apply, act]

-- end internal

/-- The bilinear action of a slot. -/
def form (s : AccSlot) : Coeff ι →L[ℝ] (ι → E) →L[ℝ] ι → E := /-impl-/
  LinearMap.toContinuousLinearMap {
    toFun := key s
    map_add' P Q := ContinuousLinearMap.ext fun u => by
      rw [add_apply, key_apply, key_apply, key_apply]
      rcases s with _ | _ | _
      · exact add_smul _ _ _
      · exact congrArg (· • _) (mul_add ..) |>.trans (add_smul ..)
      · funext i
        simp only [act, Coeff.low, Prod.snd_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    map_smul' c P := ContinuousLinearMap.ext fun u => by
      rw [smul_apply, key_apply, key_apply, RingHom.id_apply]
      rcases s with _ | _ | _
      · exact mul_smul _ _ _
      · exact congrArg (· • _) (mul_left_comm ..) |>.trans (mul_smul ..)
      · funext i
        simp only [act, Coeff.low, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
          mul_smul, Finset.smul_sum] }

theorem form_apply (s : AccSlot) (P : Coeff ι) (u : ι → E) :
    s.form (ι := ι) (E := E) P u = s.act P u := /-impl-/ key_apply ..

end AccSlot

theorem Coeff.acc_slots (P : Coeff ι) (u : X 4 → ι → E) (x : X 4) :
    P.acc u x = ∑ s : AccSlot, s.form (ι := ι) (E := E) P (pds s.part u x) := /-impl-/ by
  have h (j : Option (Fin 4)) : jet u (pd 0 u) x j = pds j.toList u x := by
    cases j with
    | none => rfl
    | some j => cases j using Fin.cases <;> rfl
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type, ← add_assoc]
  simp only [AccSlot.form_apply, AccSlot.act, AccSlot.part]
  unfold Coeff.acc Coeff.vel
  refine congrArg₂ (· + ·) rfl ?_
  funext i
  simp only [Finset.sum_apply, Coeff.lower, h]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave
