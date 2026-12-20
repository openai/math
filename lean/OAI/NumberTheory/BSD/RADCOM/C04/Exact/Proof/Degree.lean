module
public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.Proof.Rates
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Affine

/-!
# From kernel rigidity to slot rigidity
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Table
open Ob Arr Filter Topology

variable {W : Coh} [W.Here] {P : GoodSet} {F G : W.C.RF}
variable [W.KD P]

lemma WeakRF.defect_rel (f : F.WeakRF P) (g : G.WeakRF P) (B w) :
    F.defect B w * G.ρ - G.defect B w * F.ρ =
      W.d (F.S B w) * G.ρ - W.d (G.S B w) * F.ρ := by
  unfold defect
  linear_combination Coh.deg_evalKer_prop f g B w

lemma WeakRF.full_of_defect (f : F.WeakRF P) (g : G.IsRF P) (p : G.ρ ≠ 0)
    (rel : ∀ B w, W.d (F.S B w) * G.ρ = W.d (G.S B w) * F.ρ) :
    F.IsRF P := by
  refine ⟨f, fun B => ?_⟩
  have e : F.defect B = fun w => G.defect B w * F.ρ / G.ρ := by
    funext w
    rw [eq_div_iff p, ← sub_eq_zero, f.defect_rel g.toWeakRF, rel, sub_self]
  rw [e]
  simpa using ((g.full B).mul_const F.ρ).div_const G.ρ

lemma sd_of_kd [SlotAffine] : W.SD P := by
  intro F G f g i
  cases i with
  | tape w =>
    change W.d (F.T _) * _ = W.d (G.T _) * _
    rw [(f.tape.neutral _).eq, (g.tape.neutral _).eq, zero_mul, zero_mul]
  | slot B w =>
    apply sub_eq_zero.mp
    refine tendsto_nhds_unique_of_eventuallyEq
      (tendsto_const_nhds (f := atTop (α := ℝ)))
      (show Tendsto (fun v => F.defect B v * G.ρ - G.defect B v * F.ρ) atTop (𝓝 0) from by
        simpa using ((f.full B).mul_const G.ρ).sub ((g.full B).mul_const F.ρ))
      (Eventually.of_forall fun v => ?_)
    dsimp only
    rw [f.defect_rel g.toWeakRF]
    change W.d (F.S B w) * _ - W.d (G.S B w) * _ = _
    linear_combination G.ρ * f.degree_slope B v w - F.ρ * g.degree_slope B v w

end OAI.NumberTheory.BSD.RADCOM.Sheet.Table
