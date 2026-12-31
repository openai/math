module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Stamp

/-!
# The mixed defect on a cell

Two submodels with exact intersection on sections and matching
charge change give a finite stamp. In particular for two scalar twists.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Section Section.Fam

variable {D : DivSys} {F : Fam D}

namespace Section.Fam.Model

/-- Real χ on a cell. -/
@[expose] def euler (M : F.Model) (x y : F.Generic) : ℝ := (M.chiOn x y).toReal

variable [F.Sound] [RRAPI] {M : F.Model} {x y : F.Generic}

lemma coe_euler (hm : M.FiniteChi) (hc : F.Cell x y) :
    (M.euler x y : EReal) = M.chiOn x y :=
  Transverse.chi_finite hm hc

lemma euler_pr (hm : M.FiniteChi) (hc : F.Cell x y) (p : D.pr) :
    (twist p.val M).euler x y = M.euler x y +
      ((rk y - rk x) * quad (D.deg p) + polar (D.deg p) (M.chargesOn x y)) := by
  rw [euler, F.rr.chiOn_twist_pr M hc, ← coe_euler hm hc, ← EReal.coe_add, EReal.toReal_coe]

end Section.Fam.Model

namespace Transverse

variable [F.Sound] [RRAPI]
variable {x y : F.Generic} {M A B C : F.Model}

lemma stamp_mixed (hm : M.FiniteChi) (ha : A.FiniteChi) (hb : B.FiniteChi)
    (hc : C.FiniteChi) (h : F.Cell x y)
    (ham : A ≤ M) (hbm : B ≤ M) (hca : C ≤ A)
    (meet : A.sect x y ⊓ B.sect x y = C.sect x y)
    (ch : M.chargesOn x y - B.chargesOn x y = A.chargesOn x y - C.chargesOn x y) :
    Stamp (M.sect x y) (A.sect x y ⊔ B.sect x y) 0 0
      (C.euler x y + M.euler x y - (A.euler x y + B.euler x y)) := by
  have h' := stamp_change hc ha hca h
  rw [← meet] at h'
  refine ((stamp_change hb hm hbm h).sub h'.of_inf (fun w =>
    (F.ell w).split' (Model.sect_mono ham le_rfl le_rfl) _)).cast (sub_self _) ?_ ?_
  · exact sub_eq_zero.mpr ch
  · unfold Model.euler; abel

variable [AxisAPI]

lemma stamp_cross (hm : ∀ d, (twist d M).FiniteChi) (h : F.Cell x y) (d e) :
    Stamp ((twist (d ⊔ e) M).sect x y) ((twist d M).sect x y ⊔ (twist e M).sect x y) 0 0
      ((twist (d ⊓ e) M).euler x y + (twist (d ⊔ e) M).euler x y -
        ((twist d M).euler x y + (twist e M).euler x y)) := by
  refine stamp_mixed (hm _) (hm _) (hm _) (hm _) h (twist_mono le_sup_left _)
    (twist_mono le_sup_right _) (twist_mono inf_le_left _) (F.ax.koszul ..) ?_
  simp only [F.rr.chargesOn_twist M h, add_sub_add_left_eq_sub,
    ← smul_sub, ← map_sub]
  rw [show d ⊔ e - e = d - d ⊓ e by rw [sub_eq_sub_iff_add_eq_add, add_comm, inf_add_sup]]

lemma stamp_neg_cross (hm : ∀ d, (twist d M).FiniteChi) (h : F.Cell x y)
    {d e} (hde : d ⊓ e = 0) :
    Stamp (M.sect x y) ((twist (-d) M).sect x y ⊔ (twist (-e) M).sect x y) 0 0
      ((twist (-(d+e)) M).euler x y + M.euler x y -
        ((twist (-d) M).euler x y + (twist (-e) M).euler x y)) := by
  have hd : d ⊔ e = d + e := by rw [← inf_add_sup, hde, zero_add]
  simpa only [← neg_inf, hde, neg_zero, ← neg_sup, hd, twist_zero] using
    stamp_cross hm h (-d) (-e)

end Transverse

end OAI.NumberTheory.Langlands.BlochKato
