module

import all OAI.AlgebraicGeometry.ZilberPink.Coefficients.SignCharacter
public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.SignCharacter
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedSpreads

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Coefficients.Sign

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems

public lemma eps_mul_sq {H : Hall} (a b : H.Aˣ) :
    eps (a * b ^ 2) = eps a := by
  funext s t r
  let c := a * b ^ 2
  let g₀ := (E c).lift (algebraMap H.A (E a).Alg)
    ((E a).root * algebraMap _ _ b.val) (by
      change (_ * _) ^ (E a).n = algebraMap _ _ (a.val * b.val ^ (E a).n)
      rw [mul_pow, (E a).root_pow, map_mul, map_pow]
      rfl)
  let g := Sol.equivAlgHom g₀
  have gr x (u : Fiber a x) : u.comp g (E c).root =
      u (E a).root * H.eval x b.val := by
    change u (g₀ _) = _
    dsimp only [g₀]
    rw [(E c).lift_root, map_mul, u.commutes]
    rfl
  let v x : Fiber c x := (mark a x).comp g
  have hv : Continuous (fun x => v x (E c).root) := by
    simp_rw [v, gr]
    exact (continuous_root a).mul ((Sol.continuous_apply _).comp H.loc.continuous)
  apply Int.cast_injective (α := ℂ)
  apply mul_right_cancel₀ (ne c t (v t))
  rw [← action_alt c (s := fun x => x) continuous_id v hv]
  change EtalePathAction.sol r ((mark a s).comp g) _ = _ * (mark a t).comp g _
  rw [EtalePathAction.sol_comp r (mark a s) g, gr, gr]
  change r.sol (mark a s) _ * _ = _ * (root a t * _)
  rw [goes, mul_assoc]

end OAI.AlgebraicGeometry.ZilberPink.Coefficients.Sign
