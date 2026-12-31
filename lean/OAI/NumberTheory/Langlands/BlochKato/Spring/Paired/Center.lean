module

public import OAI.NumberTheory.Langlands.BlochKato.Spring.Paired
import OAI.NumberTheory.Langlands.BlochKato.Spring.Common
import OAI.NumberTheory.Langlands.BlochKato.S7.Radial
import OAI.NumberTheory.Langlands.BlochKato.Joint.Sheet.Recovery

/-!
# Euler characteristic as a cell budget on paired prices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Spring

open Filter Topology
open scoped NNReal ENNReal

open Joint Section Section.Fam
variable {D : DivSys} {F : Fam D}

namespace Paired

variable {M : F.Model} {R : F.Generic → Prop} {B : Weight → Degree F.Generic}
  (h : Paired M R B)
  {x y z : F.Generic}
include h
variable [Degree.EnergyAPI.{0}]

lemma estimate (hx : R x) (hy : R y) (xy : x ≤ y) :
    (h.page hx hy xy).Estimate := by
  obtain ⟨_,e⟩ := h.stage _
  exact e.estimate (h.mild hx hy xy)

lemma upper (hx : R x) (hy : R y) (xy : x ≤ y) : M.chiOn x y ≠ ⊤ :=
  ((h.estimate hx hy xy).upper.trans_lt (EReal.coe_lt_top _)).ne

lemma split (hx : R x) (hy : R y) (hz : R z) (xy : x ≤ y) (yz : y ≤ z) :
    M.chiOn x z ≤ M.chiOn x y + M.chiOn y z :=
  pass_sum (w := fun t _ => t) xy yz
    (h.estimate hx hz (xy.trans yz)).limit (h.estimate hx hy xy).limit
    (h.estimate hy hz yz).limit (h.upper hx hy xy) (h.upper hy hz yz)

variable (fin : M.FiniteChi)
include fin

lemma finite (hx : R x) (hy : R y) (xy : x ≤ y) : M.chiOn x y ≠ ⊥ := by
  have bd := ne_bot_of_le_ne_bot fin ((h.split h.bot hx h.top bot_le le_top).trans
    (add_le_add le_rfl (h.split hx hy h.top xy le_top)))
  simp at bd
  exact bd.2.1

lemma exact_chi (hx : R x) (hy : R y) (xy : x ≤ y) :
    (↑(M.chiOn x y).toReal : EReal) = M.chiOn x y :=
  EReal.coe_toReal (h.upper hx hy xy) (h.finite fin hx hy xy)

omit h fin [Degree.EnergyAPI] in
private lemma algebra {a b u v r c E : ℝ} (s) (ha : 0 < a) (hb : 0 < b)
    (test : ∀ t, c + (t * (v - a/b * u) - r * (a/b) * t^2) ≤ E / (4*a*b)) :
    4*a*b*c + 2*s*(a*u-b*v) - s^2*r ≤ E := by
  specialize test (-s/(2*a))
  rw [le_div_iff₀ (by positivity)] at test
  refine le_trans (le_of_eq ?_) test
  field_simp
  ring

lemma center (hx : R x) (hy : R y) (xy : x ≤ y) (p : Weight) (s : ℝ) :
    4 * p.a * p.b * (M.chiOn x y).toReal +
      2 * s * (p.a * M.chargesOn x y false - p.b * M.chargesOn x y true) -
      s ^ 2 * (rk y - rk x) ≤ ((B p).sliceEnergy xy).toReal := by
  obtain ⟨W,w⟩ := h.stage (h.page hx hy xy)
  have sun := w.sunny (h.mild hx hy xy) (h.finite fin hx hy xy)
  rw [← (h.price p).energy (h.regular p hx) (h.regular p hy) xy]
  refine algebra s p.ha p.hb fun t => ?_
  have pos := div_pos p.pa p.pb
  have T := sun.tilted (NNReal.coe_pos.mpr pos) t
  have f := (h.price p).finite (h.regular p hx) (h.regular p hy) xy
  rw [w.total, w.total, Call.E, w.square pos, (S7.normalized w p.pa p.pb f.ne).2] at T
  exact T

end Paired

end OAI.NumberTheory.Langlands.BlochKato.Spring
