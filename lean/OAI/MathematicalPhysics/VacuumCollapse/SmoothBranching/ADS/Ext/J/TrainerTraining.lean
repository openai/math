module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldBand

/-!
# Station training condition

For the ADS junction anchor feedback. Conditions at a stationary
pilot geometry approved for neutral training.

* Use the **unscaled** rig coordinates.
* Widths are price exponents. `sleeve w` is open; at each point
  it contains the entire `disc w`.
* `Trains G w` is intended for a rest metric in Gaussian gauge,
  globally uniform and vacuum at least on `sleeve w`.
  In addition to the fixed losses in `Stage.Valid` and `timber`,
  it specifies frame regularity and pilot uniformity at width `w`.
  This width may have to be increased upon a pilot change.
* `Rest.Close` compares the global data of pilots to a price.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc

variable [Zoom]

def sleeve (w : ℝ) : Set K4 :=
  {y | High w (y 2)}

structure Stage.Trains [Request] [Design] [Forecast] (s : Stage) (G : Rest) (w : ℝ) : Prop where
  valid : s.Valid
  axial : IntK s.axial
  fast : IntK s.fast⁻¹
  timber : s.Timber G
  transverse : G.Transverse
  reversible : G.Reversible
  frame : s.frame.Valid w
  uniform : UniformZ w G.g
  vacuum : ∀ x ∈ sleeve w, G.Vacuum x

structure Rest.Close (G H : Rest) (r : ℝ) : Prop where
  g : Price r (G.g - H.g)
  lam : Price r (G.lam - H.lam)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
