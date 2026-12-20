module
public import OAI.NumberTheory.EllipticRank.XTR.Output

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq
set_option synthInstance.maxSize 4096

variable {I : NSA.Obj.{0}} [HFinite I]

theorem laneTest (small : accuracy.Mod (hcard I)) : Testable (Lane I lanes) := by
  have i : HFinite I := inferInstance
  have h : (hcard (Lane I lanes) : ℝˢ)
      = hexp (lanes * ((hcard I + (1:ℝˢ))*hlog 2)) := by
    standardize with i
    rw [Real.exp_nat_mul,add_mul,Real.exp_add,one_mul,
      Real.exp_nat_mul,Real.exp_log (by norm_num)]
    simp [Nat.card_fun]
  have b : (hcard (Lane I lanes):ℝˢ) ≤ Cloud 689000000 := by
    rw [h]; unfold Cloud
    have m : ∀ x y, x ≤ y → hexp x ≤ hexp y := by standardize; simp
    exact m _ _ (by unfold lanes; trop [hlog_two])
  rw [testable_iff_card]; trop
