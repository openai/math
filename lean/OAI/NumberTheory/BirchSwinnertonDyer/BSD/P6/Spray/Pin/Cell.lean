module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Pin.Light
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Pin.FiniteOpen
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Pin.Pencil
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Pin.Integrate

/-!
# The geometry of Pin

For a map `f` of smooth quasi-projective curves, a value is light if
the tangent map is bijective at every point above it. Suppose the
complex target is connected and `f` tends to a rational point `e` at
infinity. Then `Pin.exists_grid` gives a finite étale presentation over
the light values other than `e`. See `Pin.exists_stencil` for pencil
interpolation and `Pin.integral_of_sums` for the formula relating an
integral on the source to the integral of the fiberwise sum.
-/
