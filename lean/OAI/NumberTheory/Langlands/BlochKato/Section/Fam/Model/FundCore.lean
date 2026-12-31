module

public import OAI.NumberTheory.Langlands.BlochKato.Section.RRAPI

/-!
# Center bound

RR center bound inherited along centered twists.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Model

variable {D : DivSys} {F : Fam D} [F.Sound] [AxisAPI]

lemma axis_eq_of_center {d} (hd : D.deg d = 0) (M : F.Model) (i) :
    (twist d M).axis i = M.axis i :=
  Degree.ext fun x => by simp [F.ax.axis_twist, hd]

lemma mix_eq_of_center {d} (hd : D.deg d = 0) (M : F.Model) (a b) :
    (twist d M).mix a b = M.mix a b := by simp only [mix, axis_eq_of_center hd]

open scoped NNReal

variable [RRAPI]

theorem center_twist {M : F.Model} {d} (hd : D.deg d = 0)
    (hf : (twist d M).FiniteChi) {x y} (h : F.Cell x y)
    {a b : ℝ≥0} (ha : 0 < a) (hb : 0 < b) (s : ℝ) :
    4 * (a : ℝ) * (b : ℝ) * ((twist d M).chiOn x y).toReal +
      2 * s * ((a : ℝ) * M.chargesOn x y false - (b : ℝ) * M.chargesOn x y true) -
      s ^ 2 * (rk y - rk x) ≤ ((M.mix a b).sliceEnergy h.le).toReal := by
  have := F.rr.center hf h ha hb s
  rwa [mix_eq_of_center hd, F.rr.chargesOn_twist M h, hd, smul_zero, add_zero] at this

end OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Model
