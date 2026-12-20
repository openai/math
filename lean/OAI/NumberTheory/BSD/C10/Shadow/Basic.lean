module

public import OAI.NumberTheory.BSD.C10.Shadow.Defs
import Mathlib.Tactic.LinearCombination

/-!
# Shadow scalar, basic lemmas
-/

set_option autoImplicit false
public section
noncomputable section
namespace OAI.NumberTheory.BSD.C10

open HeckeWeil.AR Set Filter
open scoped Topology

/-- Lipschitz in target, from one-sided gap Lipschitz of pressure. -/
theorem sh_sub_le {L : Type*} [RankLat L] {W : ℝ → Penalty L → ℝ}
    {t l : ℝ} {p : Penalty L} {A B : L}
    (hw : W t (Penalty.one l B + p) - W t (Penalty.one l A + p)
      ≤ l * gap B A) :
    sh W len t l p A - sh W len t l p B ≤ l * dist A B := by
  unfold sh
  rw [dist_eq_d1, d1_eq]
  linear_combination 2 * hw - l * gap_sub_rev A B

section
variable {α β : Type*}
  {W : ℝ → Penalty α → ℝ} {W' : ℝ → Penalty β → ℝ}
  {r : α → ℝ} {r' : β → ℝ}
  {f : α → β}

theorem sh_push (hw : ∀ t p, W' t (p.push f) = W t p)
    (hr : ∀ A, r' (f A) = r A) (t l : ℝ) (p : Penalty α) (A : α) :
    sh W' r' t l (p.push f) (f A) = sh W r t l p A := by
  simp only [sh, ← hw, Penalty.add_push, Penalty.one_push, hr]

theorem sh_amp {c : ℝ} (hw : ∀ t p, W' t (p.push f) = c * W t p)
    (hr : ∀ A, r' (f A) = c * r A) (t l : ℝ) (p : Penalty α) (A : α) :
    sh W' r' t l (p.push f) (f A) = c * sh W r t l p A := by
  rw [sh, sh, hr, ← Penalty.one_push, ← Penalty.add_push, hw, hw, hw]
  ring

end

theorem tendsto_sh {ι : Type*} {F : Filter ι} {α : ι → Type*}
    {β : Type*}
    {W : ∀ i, ℝ → Penalty (α i) → ℝ} {r : ∀ i, α i → ℝ}
    {W' : ℝ → Penalty β → ℝ} {r' : β → ℝ}
    {t l : ℝ} {p : ∀ i, Penalty (α i)} {q : Penalty β}
    {A : ∀ i, α i} {B : β}
    (ht : Tendsto (fun i => W i t (p i)) F (𝓝 (W' t q)))
    (htl : Tendsto (fun i => W i (t-l) (p i)) F (𝓝 (W' (t-l) q)))
    (ha : Tendsto (fun i => W i t (Penalty.one l (A i) + p i)) F
      (𝓝 (W' t (Penalty.one l B + q))))
    (hr : Tendsto (fun i => r i (A i)) F (𝓝 (r' B))) :
    Tendsto (fun i => sh (W i) (r i) t l (p i) (A i)) F
      (𝓝 (sh W' r' t l q B)) :=
  (((ht.add htl).sub (ha.const_mul _)).add (hr.const_mul _))

end OAI.NumberTheory.BSD.C10
