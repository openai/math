module
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Coupon.ExistAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Coupon.Win
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Coupon.Skin.Light

/-!
Coupon voucher, closed.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Coupon

open Filter

public theorem voucherAPI : VoucherAPI where
  supply t _ _ hd hd' hm := by
    filter_upwards [ample hd hd' hm t] with M ham
    intro F S D R C I _ _ _ _ _ _ _ _ _ u fmt A σ s H hf gates card k pool
      law res pg supp hk B a N _ p l b z fit
    have d : Desk u fmt k := ⟨law, pg, _, res, supp⟩
    have bound : (gates.card : ℝ) + 1 ≤ M :=
      le_trans (by exact_mod_cast Nat.add_le_add_right card 1) ham.2
    obtain ⟨R', C', i, j, k', P, full, win⟩ := wins ham.1 hf bound d hk
    obtain ⟨f,hf⟩ := fit
    let v : Skin N p b D := ⟨z, f.trans (a.bathTape p b)⟩
    have reel (R) [Fintype R] [Nonempty R] :
        FitTape fmt (l.fmt a (v.line R).grade) (v.reel R) :=
      (hf.trans (l.bath a b)).trans (l.cast a (v.bath R).symm.grade_eq)
    obtain ⟨x,hx⟩ := v.print_exists full
    refine ⟨_, x, v.bath R', hx.etch.small, ?_⟩
    intro S₀ h bulk touch r T e rich ts G gentle dyad
    change Skin.Rich r e at rich
    have ceiling : v.Ceiling u fmt h := fun h ↦ bulk.dominates fmt h.etch (reel _)
    apply win (rich.light ceiling) gentle
    exact rich.good ceiling d dyad hx (touch fmt hx.etch (reel _))
      (fun hy k t _ ↦ bulk.lower fmt hy.etch hx.etch (reel _) k _)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Coupon
