module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.Mesh
public import OAI.NumberTheory.Langlands.BlochKato.TP.Binomial.Actor

/-!
# Two-cell fee estimates
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Twist

open Binomial MPoly

variable {μ : Type} {f k : Poly μ} {r : ℚ}

def nib (f k : Poly μ) (r : ℚ) : Base μ :=
  fee (r * max (h f) (h k)) ((r : ℝ) • (width f ⊔ width k))

def tail (f k : Poly μ) (r : ℚ) (d : ℕ) : Base μ :=
  fee (tailFee f k r d) (tailWidth f k r d)

lemma nib_add (f k : Poly μ) (r s : ℚ) :
    nib f k (r + s) = nib f k r + nib f k s := by simp [nib, add_smul, add_mul, fee_add]

lemma tail_eq (f k : Poly μ) (r : ℚ) (d : ℕ) :
    tail f k r d = fee r 0 + nib f k (r * gap d) := by
  simp [tail, tailFee, tailWidth, nib, mul_add, mul_assoc, ← fee_add]

lemma dye_left (k : Poly μ) (hf : Good f) (hr : 0 ≤ r) :
    dye f r ≤ tag (nib f k r) :=
  (dye_drop hf hr).trans (tag_mono (fee_mono
    (mul_le_mul_of_nonneg_left (le_max_left ..) (by positivity))
    (smul_le_smul_of_nonneg_left le_sup_left (by positivity))))

lemma dye_right (f : Poly μ) (hk : Good k) (hr : 0 ≤ r) :
    dye k r ≤ tag (nib f k r) := by
  unfold nib; rw [max_comm, sup_comm (width f)]
  exact dye_left f hk hr

lemma nib_le_tail (f k : Poly μ) (d : ℕ) (hr : 0 ≤ r) :
    tag (nib f k (r * gap d)) ≤ tag (tail f k r d) := by
  rw [tail_eq]
  exact tag_mono (le_add_of_nonneg_left (fee_nonneg (by positivity) le_rfl))

namespace SplitSpec

variable (s : SplitSpec μ) (i : Fin (s.d + 1))

lemma tail_toll :
    tail s.u s.v s.r s.d = s.toll + nib s.u s.v s.step := by
  rw [tail_eq, show s.r * gap s.d = s.step + s.step by unfold step gap; ring,
    nib_add, ← add_assoc]
  simp [nib, toll, ← fee_add]

lemma pair :
    let m := dye s.u (s.r * front i) + dye s.v (s.r * back i)
      + tag (tail s.u s.v s.r s.d)
    mark (s.cell i.val) ≤ m ∧ mark (s.cell (i.val + 1)) ≤ m := by
  have front' : s.r * front i = s.lo i := by unfold lo front step; ring
  have back' : s.r * back i = s.hi (i.val + 1) := by unfold hi back step; push_cast; ring
  dsimp only
  rw [front', back', tail_toll, map_add, cell_mark, cell_mark]
  constructor
  · rw [hi_succ s i, dye_add s.hv (s.hi_nonneg i.isLt) s.step_pos.le]
    exact (add_le_add le_rfl (add_le_add le_rfl
      (add_le_add le_rfl (dye_right s.u s.hv s.step_pos.le)))).trans_eq (by ac_rfl)
  · rw [lo_succ, dye_add s.hu (s.lo_nonneg _) s.step_pos.le]
    exact (add_le_add le_rfl (add_le_add
      (add_le_add le_rfl (dye_left s.v s.hu s.step_pos.le)) le_rfl)).trans_eq (by ac_rfl)

end SplitSpec
end OAI.NumberTheory.Langlands.BlochKato.TP.Twist
