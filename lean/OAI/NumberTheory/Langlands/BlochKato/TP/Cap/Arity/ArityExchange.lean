module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Cap.Arity.ArityRipple

/-!
# Quartic exchange
Apply degree-(8,8) wave decomposition at the original inputs and peel one coordinate
in each of the sum and difference variables.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Cap

open ED ED.Torsion

namespace Arity

open ED.Code

variable {X : Type} [Division] [TorsionData] [Phases] [UnaryLaws] [Quartic] [QuarticLaws]
variable (x y : X → P)

open Pair

lemma peeled (k : U) {f g} (hf : f ∈ code 8 (η k)) (hg : g ∈ code 8 (η k)) :
    (fun t => wave k f g (x t) (y t)) ∈ C (x + y) * C (x - y) * (C x * C y) ^ 2 := by
  obtain ⟨F, hF, eF⟩ := peel (d := 4) le_rfl hf
  obtain ⟨G, hG, eG⟩ := peel (d := 4) le_rfl hg
  have eq : (fun t => wave k f g (x t) (y t)) =
      ∑ i, ∑ j, (col (x + y) i * col (x - y) j) * (fun t => wave k (F i) (G j) (x t) (y t)) := by
    funext t
    simp only [wave, eF, eG, Finset.sum_apply, Pi.mul_apply]
    conv_lhs => lhs; rw [Finset.mul_sum]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [coord, col, Pi.add_apply, Pi.sub_apply]
    ring
  rw [eq]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
  exact Submodule.mul_mem_mul (Submodule.mul_mem_mul (col_mem _ i) (col_mem _ j))
    (ripple x y (show Period (twist k) from phase_period k)
      (by unfold twist; push_cast; ring) (hF i) (hG j))

variable [PhaseLaws]

lemma span_pair {f g} (hf : f ∈ code 16 0) (hg : g ∈ code 16 0) :
    (fun t => f (x t) * g (y t)) ∈ C (x + y) * C (x - y) * (C x * C y) ^ 2 := by
  obtain ⟨h, eq⟩ := Pair.span (box_mul hf hg)
  have e : (fun t => f (x t) * g (y t)) =
      ∑ k, ∑ i, (fun t => wave k (h k i).val (basis k i).val (x t) (y t)) :=
    funext fun t => by
      simpa only [Pair.sum, Finset.sum_apply] using congrFun (congrFun eq.symm (x t)) (y t)
  rw [e]
  exact Submodule.sum_mem _ fun k _ => Submodule.sum_mem _ fun i _ =>
    peeled x y k (h k i).property (basis k i).property

theorem exchange : Exchange X := by
  intro x y
  apply le_antisymm
  · rw [mul_pow _ _ 4]
    refine le_trans (mul_le_mul' (C_four x) (C_four y)) (Submodule.mul_le.mpr ?_)
    rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩
    exact span_pair x y hf hg
  · rw [show 4 = 2 + 2 from rfl, pow_add]
    exact mul_le_mul' (exchange_le x y) le_rfl

end Arity

end OAI.NumberTheory.Langlands.BlochKato.TP.Cap
