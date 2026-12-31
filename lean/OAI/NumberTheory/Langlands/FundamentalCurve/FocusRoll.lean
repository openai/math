module

public import OAI.NumberTheory.Langlands.FundamentalCurve.WindowRoll
public import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.Read
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ReadBasic

/-!
# The intrinsic tax of a focus lens

Targeting predicate `u`, pay the excess over its cylinder plus
the focus kernel, divided by the slot rank. Metered below, via
an actual quotient arrow on chambers. Here we give just the
intrinsic formula and a thinness estimate.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open scoped Ac

variable {C : Ac.{0}} [Tensor C] {S : WireSys C} {T W X : C}

namespace WinRead

variable (p : WinRead S)

def tax (k : S.pred W) (a : S.pred (X ⊗ₒ W)) (u : p.pred X) : ℝ :=
  gap (p.sp a) (p.ten.cyl W u ⊔ p.sp (S.ten.lcyl X k)) / (S.mass W - rk k)

structure Lens (k : S.pred W) : Prop where
  pos : 0 < S.mass W - rk k
  cost {X : C} (u : p.pred X) :
    gap (p.ten.cyl W u) (p.sp (S.ten.lcyl X k)) = rk u * (S.mass W - rk k)

namespace Lens

variable {p} {k : S.pred W} {d : ℝ} (h : p.Lens k) (g : p.Good d)
include h g
variable [S.Independent]

theorem sup (x : S.pred X) :
    p.sp (S.ten.cyl W x ⊔ S.ten.lcyl X k) =
      p.ten.cyl W (p.sp x) ⊔ p.sp (S.ten.lcyl X k) := by
  have h₁ := h.cost (p.sp x)
  have h₂ : gap (S.ten.cyl W x) (S.ten.lcyl X k) = rk x * (S.mass W - rk k) := by
    rw [gap, S.rk_cyl, mul_sub]
    rw [← S.rk_rect x k]
    rfl
  refine Eq.symm <| eq_of_le_of_rk_ge ?_ ?_
  · rw [← g.sp_cyl]
    exact sup_le (g.obs.mono le_sup_left) (g.obs.mono le_sup_right)
  · rw [gap_eq] at h₂
    rw [gap_eq, g.rk_sp, g.rk_sp, mul_assoc, ← h₂, mul_sub] at h₁
    rw [g.rk_sp]; linarith only [h₁]

theorem tax_le (a : S.pred (X ⊗ₒ W)) (x : S.pred X) {ε : ℝ}
    (ha : gap a (S.ten.cyl W x ⊔ S.ten.lcyl X k) ≤ (S.mass W - rk k) * ε) :
    p.tax k a (p.sp x) ≤ max d 0 * ε := by
  rw [tax, ← h.sup g, div_le_iff₀ h.pos, mul_assoc, mul_comm ε]
  exact (g.gap_sp ..).trans (mul_le_mul_of_nonneg_left ha (le_max_right ..))

end Lens
end WinRead

/-- Each member of the roll family uses one width, one kernel.
Its charges at the points are given by `WinRead.tax`. -/
abbrev lensRoll {Ω : Type*} (p : Ω → WinRead S) (H : S.Sub) (ρ : Mor T W)
    (k : S.pred W) : Roll S T (fun z => (p z).toRankPP) where
  W := W
  ρ := ρ
  H := H
  tax z := (p z).tax k

end OAI.NumberTheory.Langlands.FundamentalCurve
