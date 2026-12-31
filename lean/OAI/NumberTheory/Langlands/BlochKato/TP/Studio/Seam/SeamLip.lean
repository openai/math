module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.SeamBasic
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.JetBound.RapidExp

/-!
# Unbalanced seam jets
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Real (exp)
open scoped ContDiff

open Multiplicative

variable {G : Type*} [Group G] [TopologicalSpace G]

namespace Seam

theorem jets (p : Seam G) (g : G) (j : ℕ) :
    JetBound (cone (7/2)) j (fun t => p (ofAdd t, g)) (2^j * p.weight j) := by
  have he := JetBound.exponential (-1/2) j
  rw [show max 1 |(-1:ℝ)/2| = 1 by norm_num, one_pow] at he
  have h := he.product (p.bound j g) (u := fun t => _ + _) (fun _ => rfl)
  rw [one_mul] at h
  have hf : (fun t => p (ofAdd t, g)) =
      fun t => exp (-1/2*t) • traceAt g p.bal t := by
    funext t
    rw [p.via_bal, show -1/2*t = -(t/2) by ring]
    rfl
  rw [hf]
  apply h.relax
  intro t
  dsimp [cone]
  linarith [neg_le_abs t]

theorem smooth (p : Seam G) (g : G) : ContDiff ℝ ∞ (fun t => p (ofAdd t, g)) :=
  (p.jets g 0).smooth

theorem lip (p : Seam G) (g : G) (x y : ℝ) :
    |p (ofAdd x, g) - p (ofAdd y, g)| ≤ 2 * p.weight 1 * |x-y| := by
  have h := p.jets g 1
  rw [pow_one] at h
  exact (h.relax (v := 0) (fun t => mul_nonneg (by norm_num) (abs_nonneg _))).lip x y

end Seam
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
