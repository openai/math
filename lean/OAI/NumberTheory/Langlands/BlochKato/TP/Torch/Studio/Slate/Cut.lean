module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Slate.Decode
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Price
import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Join

/-!
# Laws of cuts

Calibrate the chart model. Tape cuts preserve lattice operations,
literal rate, and gaps.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Studio

open ArithmeticIntersections Toric Toric.Axis First OrdFrame
open Filter _root_.Topology OrderDual MPoly _root_.NumberField

variable {g : ℕ} {μ : Type} [Finite μ]

namespace Slate

variable (R S : Slate g μ) (F : GField) (V W : (frame g).Width)

variable {Λ : PlaceTower} (M : Machine (frame g) Λ)
variable [BookAPI]

lemma calibrated : Cal M := by
  refine calibrate (W := Poly (Fin g)) M fun r hr => ?_
  let R := custom (Nat.card_fin g) 0 1
  let F : GField := ⊥
  have hm : 0 < R.m.r F := by
    refine R.m.r_pos ?_ F
    rw [R.rho]
    change 0 < breadth 0 (1 : Fin g → ℝ)
    simp [breadth]
  let W := (frame g).width (r / R.m.r F)
  have he : cost g (R.pad F W) = r := by
    rw [R.cost_pad,width_w (div_nonneg hr hm.le), mul_div_cancel₀ _ hm.ne']
  exact ⟨_,_,R.tuned_pad F W,he,(R.len_pad F W M).trans he⟩

variable {X Y : Word μ U.ultra}

lemma cut_mono (h : X ≤ Y) : R.cut F W M X ≤ R.cut F W M Y :=
  fill_mono M _ h

lemma cut_top : R.cut F W M (R.pad F W) = ⊤ :=
  fill_all M _

variable {R F W}
variable (hx : Legal X) (ex : X ≤ R.pad F W)

include hx ex

lemma cut_rk : rk (R.cut F W M X) = F.d * rate F X :=
  ((calibrated M).fill_cost _ (R.tuned hx) ex).trans (R.cost_rate F X)

lemma cut_compl : IsComplemented (R.cut F W M X) :=
  (calibrated M).fill_compl _ (R.tuned hx) ex

variable (hy : Legal Y) (ey : Y ≤ R.pad F W)
include hy ey

lemma cut_sup :
    R.cut F W M (X ⊔ Y) = R.cut F W M X ⊔ R.cut F W M Y :=
  (calibrated M).fill_sup _ (R.tuned hx) (R.tuned hy) ex ey

lemma cut_inf :
    R.cut F W M (X ⊓ Y) = R.cut F W M X ⊓ R.cut F W M Y :=
  (calibrated M).fill_inf _ (R.tuned hx) (R.tuned hy) ex ey

lemma cut_gap : gap (R.cut F W M X) (R.cut F W M Y) = F.d * gapW F X Y := by
  rw [gap, ← cut_inf M hx ex hy ey, cut_rk M hx ex,
    cut_rk M (hx.inf hy) (inf_le_left.trans ex), gapW,mul_sub]

omit hx ex hy ey
variable (R F W)

lemma cut_bot : R.cut F W M ⊥ = ⊥ := by
  symm
  apply eq_of_le_of_rk_ge bot_le
  rw [cut_rk M legal_bot bot_le,rate_bot,mul_zero,rk_bot]


end Slate

end Studio
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
