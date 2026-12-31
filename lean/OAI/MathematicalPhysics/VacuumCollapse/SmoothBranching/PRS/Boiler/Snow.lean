module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.OutwardHouseBoilerBay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Boiler.Plate

/-!
# Certificates through shocks

Position and half-transport can be followed along rays despite concentration.
Hence we can prepare outward machines also at the new stations. The two
auxiliary equations are particularly tame. Here we record:

* chamber geometry and negative-rate test for all three equations;
* toll test on the two auxiliary equations;
* full first-order weather estimates for the constraint wave, even before
  good control of the constraint.

The machines meant specifically for solving rough and nonlinear corrections
also require their own regularization (including suppressing low modes).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Boiler

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Cyl EAlg EAlg.Reduced WJ Set Filter House Ultra Storm
open Render (VField)
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

/-- Geometric certificate; interval of rims is inward. -/
structure Snow {I : Type} [Fintype I] [DecidableEq I]
    (P : Hy ℝ) (L : Hy (Ground (LC I ℝ))) : Prop where
  coast {r : ℝ} (h : r ∈ Icc 0.115 0.13) : Ev (Coast false r P L)
  flux : Ev (Ha.Efflux (mach L .off).g (-1) (Icc 0.115 0.13))
  ice {r : ℝ} (h : r ∈ Icc 0.115 0.13) (j : ℝ) :
    Ev (Icicle false r P L j 0)

/-- Certificates for a station with geometry and damping. -/
structure Freeze (P : Hy ℝ) (g : Hy Fabric) (d : Hy VField) (toll : Hy ℝ) : Prop where
  freq (b : Bool) (k : ℕ) : Ev (Damping.Freq (step k) (gout b g) Damping.coreI)
  heat (b : Bool) : ∃ C : Hy ℝ, Std 1 C ∧ Ev (1 ≤ C ∧ Heat (Pof b g d) (-0.99) C)
  pde (b : Bool) : Snow P (Ground.curry (Pof b g d))
  c (b : Bool) : Snow P (Ground.curry (Cof b g d))
  x (b : Bool) : Snow P (Ground.curry (Xof b g d))
  lowC (b : Bool) : Ev (∀ β ≥ toll, Low P (Cof b g d) β)
  lowX (b : Bool) : Ev (∀ β ≥ toll, Low P (Xof b g d) β)

structure Sealed (D : Desk) (R : Bool → Hy (V 4 → ℝ)) (G : Hy Fabric) : Prop where
  c (b : Bool) : Snow D.P (Ground.curry (Cof b G D.d))
  across (b : Bool) : Across 1 D.K (R b)
    (Ground.curry (Cof b D.raw D.dRaw)) (Ground.curry (Cof b G D.d))

structure Winter (D : Desk) : Prop where
  raw : Freeze D.P D.raw D.dRaw D.toll
  exact : Freeze D.P D.exact D.d D.toll
  base : Freeze D.P D.base D.d D.toll
  one : D.WeightOK (fun _ => 1)
  exact_sealed : Sealed D (fun _ => 1) D.exact
  gust {R} {G : Hy Fabric} (hr : D.WeightOK R) (hg : D.Gust G R) (hd : D.Dew G) :
    Freeze D.P G D.d D.toll
  low {R} {G : Hy Fabric} (hr : D.WeightOK R)
      (hg : D.GustLow G R) (hc : Ev (IsCd 500000 G)) :
    Sealed D R G

class SnowAPI : Prop where
  winter {D : Desk} : D.RawOK → D.Stock → Winter D

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Boiler
