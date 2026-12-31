module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.Task
public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.Term

/-!
# Overlap of adjacent split cells
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Twist

open Script MPoly

variable {C : Ac.{0}} [Abel C] [Measured C] {A : Anch} {μ : Type}
  {g : Grid C (Context A μ)} {mass : ℝ}

open Finset

namespace SplitSpec

variable (s : SplitSpec μ) (F : Frame g mass) (z : Mark μ)

lemma span_mono {i j} (h : i ⊆ j) : s.span F z i ≤ s.span F z j :=
  Finset.sup_mono h

lemma ribbon (k : ℕ) (hk : k ≤ s.d + 1) :
    s.span F z (range (k + 1)) ⊓ s.span F z (Icc k (s.d + 1)) ≤
      F.atMark (z + mark (s.cell k)) := by
  induction z with
  | _ u =>
  rcases u with ⟨p, t⟩
  have e := F.obey (Req.ribbon (p + s.toll) t s.hu s.hv s.step_pos.le hk)
  rw [Term.eval, Term.eval_fan, Term.eval_fan] at e
  refine (inf_le_inf le_rfl ?_).trans e
  refine Finset.sup_le (fun i hi => ?_)
  obtain ⟨hi, hj⟩ := mem_Icc.mp hi
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hi
  exact Finset.le_sup_of_le (b := b) (mem_range.mpr (by omega)) le_rfl

lemma overlap (k : ℕ) (hk : k ≤ s.d) :
    s.span F z (range (k + 2)) ⊓ s.span F z (Icc k (s.d + 1)) ≤
      F.atMark (z + mark (s.cell k)) ⊔ F.atMark (z + mark (s.cell (k + 1))) := by
  let : IsModularLattice g.Slice := by
    constructor
    rintro a b c h _ ⟨⟨x, hx, y, hy, rfl⟩, hxy⟩
    exact ⟨x, hx, y, ⟨hy, by simpa using c.sub_mem hxy (h hx)⟩, rfl⟩
  have le : F.atMark (z + mark (s.cell (k + 1))) ≤ s.span F z (Icc k (s.d + 1)) :=
    Finset.le_sup_of_le (b := k + 1) (by simp [hk]) le_rfl
  rw [span, range_add_one, sup_insert, sup_inf_assoc_of_le _ le]
  exact sup_le le_sup_right ((s.ribbon F z k (by omega)).trans le_sup_left)

end SplitSpec
end OAI.NumberTheory.Langlands.BlochKato.TP.Twist
