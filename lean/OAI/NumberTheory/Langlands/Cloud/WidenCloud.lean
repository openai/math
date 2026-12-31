module

public import OAI.NumberTheory.Langlands.Cloud.CloudScalar
public import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Eye.Slide
public import OAI.NumberTheory.Langlands.Wires.Lattice
import OAI.NumberTheory.Langlands.Wires.WindowPeriod
import OAI.NumberTheory.Langlands.Wires.Running.BankPeriod

/-!
# Slides between widths in a cloud
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Cloud

open LatticeModifications
open scoped Ac

variable (A : Cloud) [QLinear A.C] [Wires.ExtensionKit.{0,0}]
    {w v : {x : ℝ // 0 < x}} (h : w ≤ v)

abbrev slide : Bench.Eye.Slide (A.armor.eye w) (A.armor.eye v) :=
  ⟨A.broaden h, A.reduce h⟩

lemma slide_fits {X : A.armor.B.N} {p d : A.armor.B.Arr X X}
    (hp : A.W.Period (X := A.R.stored.orig X) (Y := A.R.stored.orig X) p w)
    (hd : A.W.Period (X := A.R.stored.orig X) (Y := A.R.stored.orig X) d ((v : ℝ) - w)) :
    (A.slide h).Fits p d := by
  have l : (w : ℝ) ≤ v := h
  exact ⟨hp.pane_exact_pair (le_refl v.val) hd (sub_sub_cancel _ _),
    hd.pane_exact_pair (le_refl v.val) hp rfl,
    hp.pane_exact (le_refl v.val) l, A.reduce_epic h X⟩

lemma slide_valid : (A.slide h).Valid ((w : ℝ) / v) where
  scales := {
    nonneg := div_nonneg w.property.le v.property.le
    exact := A.broaden_exact h
    len_mul X := by
      rw [← A.broaden_len h X, ← mul_assoc]
      rw [← inv_div v.val, inv_mul_cancel₀ (div_pos v.property w.property).ne', one_mul]
  }
  natural f := A.reduce_natural h f
  supply X R b := by
    obtain ⟨p, a, t⟩ := A.R.bank_period (r := R) b (A.R.stored.orig X) w
    obtain ⟨d, e, u⟩ := A.R.bank_period (r := R) b (A.R.stored.orig X) ((v : ℝ) - w)
    exact ⟨p,d,a,e,A.slide_fits h t u⟩

end OAI.NumberTheory.Langlands.Cloud
