module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Cloth
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Pad.PadCost
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Wedge

/-!
Gain for center upgrades.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator Filter
open _root_.MeasureTheory

variable {p : ℕ} [Fact p.Prime] {N L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}
variable {J : Type} [Finite L] [∀ n, Finite (Ls n)] [Fintype J]
variable {D : Stage p N κ} {w v : World D} {f : Loom J}

open Topology Literal

namespace Cloth

variable (C : Cloth w f)

def fee (n) := (C.pad n).cost (D.c n)

variable [Nontrivial N] [Process] [Helpers] [StripAPI] [GateAPI]

lemma bounded (b) : ∀ᶠ n in D.U,
    Bounded (D.c n) (D.bg n) (w.k n) ((C.over b).k n) (C.fee n) (C.fee n) := by
  filter_upwards [C.pad_good,C.pad_fresh,w.good] with n hg hf hk
  unfold fee
  rw [← hg.cost_tax _ b]
  exact (hg.tax b).bounded _ _ hk hf

omit [Nontrivial N] [Process] [Helpers] [StripAPI] [GateAPI] [Fintype J] in
private lemma tax_increment {n} (hs : 0 < C.span n) (b j y) :
    centerIncrement ((C.tax b n).port j) 0 y =
      wedge (f.lo j) (f.hi j) (f.d j + b) (C.span n) y := by
  refine centerIncrement_eq_wedge hs.le ?_ _
  simp only [tax,pad,Pad.tax,Loom.frame,Loom.port,Loom.far,Loom.near]
  split
  · left; refine ⟨?_,?_,?_,?_⟩ <;> ring
  · right; refine ⟨?_,?_,?_,?_⟩ <;> ring

/-- Price of the taxed pad upgrading its center (replace the center offer,
not taking both). -/
def price (b : ℝ) (d : J → ℝ) (n) := (C.upgrade b d n).cost (D.c n)

lemma tendsto_price (b d) :
    Tendsto (fun n => C.price b d n - C.fee n) D.U
      (𝓝 (∑ j, (d j - (f.d j + b)) * f.mass j)) := by
  have h (j) := (tendsto_wedge (C.good.out j) (f.d j + b) (d j)).comp C.grows
  refine (tendsto_finsetSum Finset.univ (fun j _ => h j)).congr' ?_
  filter_upwards [C.span_pos,C.pad_good,C.upgrade_good b d] with n hs hg hu
  rw [price,fee, ← hg.cost_tax _ b, hu.cost_eq,(hg.tax b).cost_eq,
    finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  change _ = (cutPrice _ ((C.tax b n).port j) +
      centerIncrement ((C.tax b n).port j) 0 (d j)) -
    (cutPrice _ ((C.tax b n).port j) +
      centerIncrement ((C.tax b n).port j) 0 (f.d j + b))
  rw [add_sub_add_left_eq_sub,C.tax_increment hs,C.tax_increment hs]
  rfl

end Cloth

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
