module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Pencil
import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Swap
import OAI.NumberTheory.Langlands.ShortExactA.Three

/-!
# Compatibility of Čech identification including boundary sign
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cohom

open scoped Ac Topology ENNReal
open CategoryTheory.Langlands.Arrow CategoryTheory.Langlands.Prolongation Filter

variable [Serre.Available.{0}]
  {H : Ac.{0}} [Abel H] [Measured H] [Tensor H] [TensorMeasured H]
  {V : Ac.{0}} [Abel V] [Tensor V]
  {i : TFun H V} {t : CohomTape H} {c : Cohom i t}

/-- Before localization. The vertical boundary of the short exact
sequence equals **minus** the Koszul boundary of the Čech
difference lift.

Given a section `z` for Z, a lift `y` over the chart pair
(H⁰ of biproduct, i.e., biproduct of H⁰), whose difference comes
from the overlap section `x` for X. We express the relation on
these triples using language of elements, i.e. equality on a kernel.
Thus it passes to exact direct limits.
-/
theorem PencilCertificate.signed
    (h : c.PencilCertificate) {p q} (ne : p ≠ q) (w : ℝ) {u} (hu : 0 ≤ u)
    {X Y Z : V} {f : Mor X Y} {g : Mor Y Z} (s : ShortExactA f g)
    (x y z)
    (differ : (ker.map (bip.desc ((c.rad q (w+u) (w+2*u)).app Y)
        (-((c.rad p (w+u) (w+2*u)).app Y)))).act y =
      (c.H0 (w+2*u)).map f x)
    (lifts : (ker.map (bip.map ((c.Γ (w+u)).map g) ((c.Γ (w+u)).map g))).act y =
      ker.map (bip.lift ((c.rad p w (w+u)).app Z) ((c.rad q w (w+u)).app Z)) z) :
    (boundary (h.koszul ne) w X hu).act x =
      -(δ (h.good.exact w s)).act z := by
  have l := le_add_of_nonneg_right (a := w) hu
  have H := h.koszul ne l l (z := w+2*u) (by ring)
  have m := h.good.exact (w+u) s
  refine swap (H X) (H Y) (h.good.exact w s) (m.bip m)
    (h.good.exact (w+2*u) s).monic ?_ ?_ ?_ x y z differ lifts
  · apply bip.ext_in <;> simp [AT.natural]
  · apply bip.ext_out <;> simp [AT.natural]
  · apply bip.ext_in <;> simp [AT.natural]
end OAI.NumberTheory.Langlands.FundamentalCurve.Cohom
