module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Budget.GaugeAct
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Expense

/-!
# Expense balls from radius gauges
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Budget

open ED Scale Cap

variable {R : Type} [CommRing R]
variable {U : Type} [AddCommGroup U] [Lattice U] [Module ℝ U]
variable [IsOrderedAddMonoid U] [PosSMulMono ℝ U]
variable {B : Budget R U}
variable (E : Point) [Module E.R R]
variable [B.toSpectrum.Resonates E] [B.FiniteLength E]
variable [Label.Stage E B.Trunc] [Color.Safe E B.quiet]
variable (M : ℕ)
variable {G : Type} [AddCommGroup G] [Module E.R G]

variable [Algebra K0 R] [SMulCommClass K0 E.R R] [B.Scalar] [Quartic] [Package]

lemma gauge_ball (hc : B.Closed) (d : U) (f : G →ₗ[E.R] Pulse B (J M)) :
    Expense.Ball E (fun r => {x | B.Gauge d r (f x)}) where
  mono _ le _ hx := Gauge.mono hx hc le
  stable _ m x hx := by
    change B.Gauge _ _ _
    rw [E.equivar_linearMap f]
    exact Gauge.act E hx hc m
  zero hr := by
    change B.Gauge _ _ _
    rw [map_zero]
    exact Gauge.zero hc (zero_le_one.trans hr)
  zsmul hr z x hx := by
    change B.Gauge _ _ _
    rw [map_zsmul]
    exact (Gauge.zsmul hx hc z).mono hc (mul_le_mul_of_nonneg_right
      (by linarith [le_max_left |(z : ℝ)| 1, le_max_right |(z : ℝ)| 1]) (zero_le_one.trans hr))
  add {r s} hr _ x y hx hy := by
    change B.Gauge _ _ _
    rw [map_add]
    exact (Gauge.mono hx hc (le_max_left ..)).add (Gauge.mono hy hc (le_max_right ..)) hc

end OAI.NumberTheory.Langlands.BlochKato.TP.Budget
