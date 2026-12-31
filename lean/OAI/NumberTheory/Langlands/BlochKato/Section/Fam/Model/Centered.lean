module

public import OAI.NumberTheory.Langlands.BlochKato.Spectral
public import OAI.NumberTheory.Langlands.BlochKato.Section.RRAPI
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Model.FundCore
import OAI.NumberTheory.Langlands.BlochKato.Transverse.Stamp

/-!
# Bounds on centered twists

All finite cells have uniform upper bounds on degree-zero twists, by RR.
On an admissible model this makes `chiOn` two-sided bounded on spectral
balls (always twisting by a centered divisor).
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Model

open Transverse

section
variable {D : DivSys} {F : Fam D} [F.Sound] [RRAPI] {x y z : F.Generic} {M : F.Model}

lemma FiniteChi.subadd (hm : M.FiniteChi) (hc : F.Cell x y) (hd : F.Cell y z) :
    (M.chiOn x z).toReal ≤ (M.chiOn x y).toReal + (M.chiOn y z).toReal := by
  rw [← EReal.coe_le_coe_iff, EReal.coe_add, chi_finite hm hc, chi_finite hm hd,
    chi_finite hm (hc.trans hd)]
  exact F.rr.chiOn_subadd M hc hd

lemma bound_center [AxisAPI] (M : F.Model) (hc : F.Cell x y) :
    ∃ a : ℝ, ∀ d, D.deg d = 0 → (twist d M).FiniteChi →
      ((twist d M).chiOn x y).toReal ≤ a := by
  refine ⟨((M.mix 1 1).sliceEnergy hc.le).toReal / 4, fun d hd hf => ?_⟩
  have := center_twist hd hf hc zero_lt_one zero_lt_one 0
  simp at this
  linarith only [this]

end

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} {M : F.Model}

lemma Admissible.finite_center (hm : M.Admissible) {d} (hd : B.D.deg d = 0) :
    (twist d M).FiniteChi := by
  obtain ⟨a,h⟩ := hm (B.spread d)
  exact ((EReal.bot_lt_coe a).trans_le (h d hd le_rfl)).ne'

variable [F.Sound] [RRAPI] [AxisAPI] {x y : F.Generic}

lemma Admissible.lower (hm : M.Admissible) (hc : F.Cell x y) (r : ℝ) :
    ∃ a : ℝ, ∀ d, B.D.deg d = 0 → B.spread d ≤ r →
      a ≤ ((twist d M).chiOn x y).toReal := by
  have hx := F.rr.regular_bot.cell hc.left bot_le
  have hy := hc.right.cell F.rr.regular_top le_top
  obtain ⟨ax, ux⟩ := M.bound_center hx
  obtain ⟨ay, uy⟩ := M.bound_center hy
  obtain ⟨l, hl⟩ := hm r
  refine ⟨l - ax - ay, fun d hd hn => ?_⟩
  have hf := hm.finite_center hd
  have lo : l ≤ ((twist d M).chiOn ⊥ ⊤).toReal := by
    rw [← EReal.coe_le_coe_iff, chi_finite hf ((hx.trans hc).trans hy)]
    exact hl d hd hn
  linarith only [lo, ux d hd hf, uy d hd hf, hf.subadd hx hc, hf.subadd (hx.trans hc) hy]

end OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Model
