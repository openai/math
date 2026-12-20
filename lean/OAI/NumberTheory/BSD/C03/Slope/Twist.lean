module

public import OAI.NumberTheory.BSD.C03.Form.Twist
public import OAI.NumberTheory.BSD.C03.Slope.Conv
import OAI.NumberTheory.BSD.C03.Grid.Basic
import OAI.NumberTheory.BSD.C03.Slope.BundleTilt
import OAI.NumberTheory.BSD.C03.Strict
import OAI.NumberTheory.BSD.Prob.Degree.Ops

/-!
# Slopes after twisting by a form of the unit

On good cuts this is a cylinder price formula. Under tilted convolution,
goodness also reflects along the cylinder, so the entire degree is shifted.
-/

noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.BSD.AC.Form

variable {A : AC} [A.Tensor] (L : A.Form A.G.unit) (B : A.Bundle) {X : B.Cut}

private theorem mapBox (X : B.Cut) :
    (L.twIso B).fiber.hom.map (⊤ ⊗ₛ X) = X :=
  map_unitLeft_tens X

private theorem good_tw_aux (X : B.Cut) :
    (L.tw B).Good X ↔ (L.bundle ⊗ᵦ B).Good (⊤ ⊗ₛ X) := by
  rw [← (L.twIso B).good_map, mapBox]

private theorem lineRank : L.bundle.rank = 1 := TensorVol.vol_unit

public section

theorem good_tw (hx : B.Good X) : (L.tw B).Good X :=
  (good_tw_aux ..).mpr (L.bundle.good_top.tens hx)

theorem price_tw (hx : B.Good X) :
    (L.tw B).price X = B.price X + L.mass * len X := by
  have e := (L.twIso B).price_map (⊤ ⊗ₛ X)
  rw [mapBox, L.bundle.price_top_tens B hx, lineRank, one_mul] at e
  exact e.trans (add_comm ..)

variable [A.Tilted]

theorem good_tw_iff (X : B.Cut) :
    (L.tw B).Good X ↔ B.Good X :=
  (good_tw_aux ..).trans (L.bundle.good_top_tens_iff B (by rw [lineRank]; exact zero_lt_one))

theorem deg_tw (X : B.Cut) :
    (L.tw B).deg X = B.deg X + ↑(L.mass * len X) := by
  by_cases hx : B.Good X
  · rw [(L.good_tw B hx).deg_eq, hx.deg_eq, price_tw _ _ hx, WithBot.coe_add]
  · rw [(L.tw B).deg_of_not_good ((L.good_tw_iff B X).not.mpr hx),
      B.deg_of_not_good hx, WithBot.bot_add]

theorem D_tw : (L.tw B).D = B.D.shift L.mass := by
  refine (Degree.ext _ _ (fun X => (L.good_tw_iff B X).symm) ?_).symm
  intro X hx
  rw [B.D.d_shift hx]
  exact (L.price_tw B hx).symm

theorem law_tw : (L.tw B).law = B.law.shift L.mass := by
  unfold Bundle.law
  rw [D_tw, B.closed_D.law_shift]

theorem call_tw (s : ℝ) : (L.tw B).call s = B.call (s - L.mass) := by
  unfold Bundle.call
  rw [D_tw, Degree.call_shift]

theorem put_tw (s : ℝ) : (L.tw B).put s = B.put (s - L.mass) := by
  unfold Bundle.put
  rw [D_tw, Degree.put_shift]

theorem strict_tw (s : ℝ) : (L.tw B).strict s = B.strict (s - L.mass) := by
  unfold Bundle.strict
  rw [D_tw, Degree.strict_shift]

theorem weak_tw (s : ℝ) : (L.tw B).weak s = B.weak (s - L.mass) := by
  unfold Bundle.weak
  rw [D_tw, Degree.weak_shift]

theorem slopesLE_tw (s : ℝ) : (L.tw B).SlopesLE s ↔ B.SlopesLE (s - L.mass) := by
  unfold Bundle.SlopesLE
  rw [call_tw]

theorem slopesGE_tw (s : ℝ) : (L.tw B).SlopesGE s ↔ B.SlopesGE (s - L.mass) := by
  unfold Bundle.SlopesGE
  rw [put_tw]

theorem semistable_tw (s : ℝ) : (L.tw B).Semistable s ↔ B.Semistable (s - L.mass) := by
  simp only [Bundle.semistable_iff_slopes, slopesLE_tw, slopesGE_tw]

end
end OAI.NumberTheory.BSD.AC.Form
