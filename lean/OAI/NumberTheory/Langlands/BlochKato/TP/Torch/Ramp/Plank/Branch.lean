module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp.WickTag
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp.Grove

/-!
# Fractional block depth
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp

open MPoly ID _root_.NumberField Filter
open scoped Finset

variable {μ L : Type} [CompleteLattice L] [Ranked L] [CutOK L] {a : μ → ℝ}

namespace Plank

def branch (P : Plank a) (x : K) : Dial μ :=
  .scale P.η⁻¹ (P.tree x)

variable {u : Ultrafilter ℕ} {F : GField} {p : Pin}
variable (P : Plank a) {x : K} {t : ℝ}

theorem lit_branch (hx : x ≠ 0) :
    (P.branch x).lit u F p a t = deck u F p a ⊓ P.leaf u x (t * P.η) := by
  rw [branch,Dial.lit_scale (inv_pos.mpr P.thin),div_inv_eq_mul,lit_tree _ hx]

theorem branch_low (hx : x ≠ 0) (ht : t ≤ 0) :
    (P.branch x).lit u F p a t = deck u F p a := by
  rw [P.lit_branch hx,leaf_low (mul_nonpos_of_nonpos_of_nonneg ht P.thin.le),inf_top_eq]

theorem clear_branch (B : Kiln a L) (x : K) (t) : B.clear (B.cut (P.branch x) t) := by
  rw [Kiln.cut, branch, Cartridge.eval, Score.ge_scale _ (inv_pos.mpr P.thin), ge_tree]
  rw [← Finset.inf_univ_eq_iInf]
  exact Finset.inf_induction B.ctop (fun _ h _ => B.cinf h) (fun _ _ => B.csite ..)

end Plank

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp
