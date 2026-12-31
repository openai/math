module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream.Arena.Crosswind
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream.Hull
import OAI.NumberTheory.Langlands.Length.LengthBipro
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Perturbing within an ideal

Compare rank shortages by common carriers equal modulo an ideal, at
positive years with small ideal modulo the lower endpoint.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream
open Cube
open scoped Ac

variable {n : ℕ}
open scoped ENNReal

namespace Arena
variable {C : Ac} [Abel C] (ℓ : Length C ℝ)

lemma edge_bound {X Y : C} (a b : Mor X Y) (S : Sb X) (T J : Sb Y)
    (h : ∀ x, a x - b x ∈ J) :
    ℓ ((a.push S).defect T) ≤ ℓ ((b.push S).defect T) + ℓ (J.defect T) := by
  apply (ENNReal.ofReal_le_ofReal_iff (add_nonneg (ℓ.nonneg _) (ℓ.nonneg _))).mp
  rw [ENNReal.ofReal_add (ℓ.nonneg _) (ℓ.nonneg _)]
  change ℓ.en _ ≤ ℓ.en _ + ℓ.en _
  simp only [length_defect]
  have ab : a.push S ≤ b.push S ⊔ J := by
    rw [Mor.push_le_iff]
    intro x hx
    exact Sb.mem_sup.mpr ⟨_, ⟨x,hx,rfl⟩, _, h x, by abel⟩
  refine (ℓ.en.eGap_mono_left ab T).trans ?_
  refine (ℓ.en.eGap_triangle _ (J ⊔ T) T).trans ?_
  rw [Length.eGap_sup_left _ _ le_sup_left, Length.eGap_sup_left _ _ le_rfl]
  exact add_le_add (ℓ.en.eGap_anti_right _ le_sup_right) le_rfl

lemma backwind (x : Arena C n)
    (e : ∀ v w, Edge v w → Mor (x.obj v) (x.obj w)) (J : ∀ v, Sb (x.obj v))
    (h : ∀ v w (g : Edge v w) z, e v w g z - x.edge v w g z ∈ J w)
    (k : ℕ) :
    x.cost ℓ k ≤ ({ x with edge := e } : Arena C n).cost ℓ k +
      (∑ v : Layer n k, ℓ ((J v).defect (x.lo v))) +
      (∑ v : Layer n (k+1), ℓ ((J v).defect (x.lo v))) := by
  let y := { x with edge := e }
  let err l := ∑ v : Layer n l, ℓ ((J v).defect (x.lo v))
  have nn (l) : 0 ≤ err l := Finset.sum_nonneg fun _ _ => ℓ.nonneg _
  let layer l := layerCut x.obj J l
  have total (l) : ℓ ((layer l).defect (x.lower l)) = err l := by
    simp only [layer, layerCut, defect_length, lower, ← Sb.prodPi_inf, Length.sb_prodPi,
      err, Finset.sum_sub_distrib]
  have df (l z) : diff _ e l z - diff _ x.edge l z ∈ layer (l+1) := by
    have hs : (diff _ e l - diff _ x.edge l).Sends ⊤ (layer (l+1)) := by
      rw [← Sb.prodPi_top]
      refine (bipro.sends_iff_entry ..).mpr ?_
      intro w v
      rw [bipro.entry_sub, entry_diff, entry_diff]
      by_cases g : Edge v.val w.val
      · rw [inc_edge g, inc_edge g, ← smul_sub]
        intro z _
        have s : sign v.val w.val = 1 ∨ sign v.val w.val = -1 :=
          mul_self_eq_one_iff.mp g.sign_sq
        rcases s with s | s
        · rw [s,one_smul,Mor.sub_apply]
          exact h ..
        · rw [s,neg_smul,one_smul,Mor.neg_apply,Mor.sub_apply]
          exact Sb.neg_mem _ (h ..)
      · rw [inc_zero g, inc_zero g, sub_zero]
        intro z _
        rw [Mor.zero_apply]
        exact Sb.zero_mem _
    rw [← Mor.sub_apply]
    exact hs trivial
  have plane (l) :
      ℓ (y.gauge l .target) ≤ ℓ (x.gauge l .target) + err (l+1) := by
    rw [← total]
    exact edge_bound ℓ _ _ _ _ _ (df l)
  have ground (l) :
      ℓ (y.gauge l .source) ≤ ℓ (x.gauge l .source) + err l := by
    cases l
    · exact le_add_of_nonneg_right (nn _)
    · exact plane _
  apply max_le (add_nonneg (add_nonneg (cost_nonneg y ..) (nn k)) (nn (k+1)))
  refine le_trans ?_
    (add_le_add (add_le_add (show _ ≤ y.cost ℓ k from le_max_right _ _) le_rfl) le_rfl)
  change ℓ (x.gauge k .mid) - _ ≤ ℓ (x.gauge k .mid) - _ + err k + err (k+1)
  linarith only [ground k, plane k]

end Arena
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream
