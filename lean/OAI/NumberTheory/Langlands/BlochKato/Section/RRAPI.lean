module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.AxisAPI
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Regular

/-!
# RR and regular grids interface

Paper 9 S6–7. All energies here are second moments (not halved).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

open Filter Topology
open scoped ENNReal NNReal

/-- Widths tend to infinity within a bounded ratio. -/
def growing (C : ℝ) : Filter Width :=
  atTop ⊓ Filter.principal {w | ∀ i, w i ≤ C * w (!i)}

namespace Fam

variable {D : DivSys} (F : Fam D)

variable {F} in
/-- Positive combination of the two axis degrees. -/
def Model.mix (M : F.Model) (a b : ℝ≥0) :=
  a • M.axis false + b • M.axis true

structure RRFacts : Prop where
  regular_bot : F.Regular ⊥
  regular_top : F.Regular ⊤
  dense_regular : Dense {x | F.Regular x}
  regular_good {x} (h : F.Regular x) : F.Good x
  axis_regular (M : F.Model) (i) {x} (h : F.Regular x) : (M.axis i).Regular x
  mix_regular (M : F.Model) {a b} (ha : 0 < a) (hb : 0 < b) (x) :
    (M.mix a b).Regular x ↔ F.Regular x
  axis_charge (M : F.Model) (i) {x} (h : F.Regular x) : M.axis i x = M.charge i x
  hilb_finite (M : F.Model) {x y} (h : F.Cell x y) (w) :
    M.hilb x y w < ⊤
  chiOn_ne_top (M : F.Model) {x y} (h : F.Cell x y) :
    M.chiOn x y ≠ ⊤
  resid_limit (M : F.Model) {x y} (h : F.Cell x y) (C) :
    Tendsto (M.resid x y) (growing C) (𝓝 (M.chiOn x y))
  resid_uniform (M : F.Model) {x y} (h : F.Cell x y) (K : Width) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, ∀ d, K ≤ D.deg d →
      (twist d M).chiOn x y ≤ (twist d M).resid x y (fun _ => t) + ↑ε
  chiOn_finite {M : F.Model} (hm : M.FiniteChi) {x y} (h : F.Cell x y) :
    M.chiOn x y ≠ ⊥
  chiOn_subadd (M : F.Model) {x y z} (h : F.Cell x y) (k : F.Cell y z) :
    M.chiOn x z ≤ M.chiOn x y + M.chiOn y z
  chargesOn_twist (M : F.Model) {x y} (h : F.Cell x y) (d) :
    (twist d M).chargesOn x y = M.chargesOn x y + (rk y - rk x) • D.deg d
  chiOn_twist_pr (M : F.Model) {x y} (h : F.Cell x y) (p : D.pr) :
    (twist (p : D) M).chiOn x y = M.chiOn x y +
      ↑((rk y - rk x) * quad (D.deg p) + polar (D.deg p) (M.chargesOn x y))
  center {M : F.Model} (hm : M.FiniteChi) {x y} (h : F.Cell x y)
      {a b : ℝ≥0} (ha : 0 < a) (hb : 0 < b) (s : ℝ) :
    4 * (a : ℝ) * (b : ℝ) * (M.chiOn x y).toReal +
      2 * s * ((a : ℝ) * M.chargesOn x y false - (b : ℝ) * M.chargesOn x y true) -
      s ^ 2 * (rk y - rk x) ≤ ((M.mix a b).sliceEnergy h.le).toReal

class RRAPI : Prop where
  rr {D : DivSys} (F : Fam D) [F.Sound] : F.RRFacts

export RRAPI (rr)

end Fam

end OAI.NumberTheory.Langlands.BlochKato.Section
