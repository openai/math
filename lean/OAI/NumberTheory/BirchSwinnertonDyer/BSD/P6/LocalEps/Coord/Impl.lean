module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Cube
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord.Codo
public import Mathlib.RingTheory.LocalRing.Length
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Dual.Algebra
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord.Slope
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord.Witness
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Dual.Mate

/-!
# Duality: assembly
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord
open Common Common.Hodge Band

variable {p : Nat.Primes} {V : CRep ℚ_[p] (Gp p)} (c : Coord V)

private noncomputable def dualSide : Dual.Side p (c.D (core p)) (c.D (pt Band.c)) where
  res := c.res (core_lo p)
  phi := c.phi (core_hi p)
  gam := c.gal (gamma p)
  gal := c.gal (gamma p)
  res_gam _ := c.res_gal ..
  phi_gam _ := c.phi_gal ..

local instance (J : Band) : IsUltrametricDist (c.D J) :=
  ⟨fun x y z => show dist x.val z.val ≤ max (dist x.val y.val) (dist y.val z.val) from
    (dist_pi_le_iff (by positivity)).mpr fun i =>
      (IsUltrametricDist.dist_triangle_max _ (y.val i) _).trans <|
        max_le_max (dist_le_pi_dist ..) (dist_le_pi_dist ..)⟩

variable [Module.Finite ℚ_[p] V] [IsModuleTopology ℚ_[p] V]

private lemma dualPairing (hc : c.Integral) :
    Dual.Pairing c.dualSide c.codo.dualSide c.cupCY c.cupCY where
  res := c.cupCY_res (core_lo p)
  phi := c.cupCY_phi (core_hi p)
  gam := c.cupCY_gal (gamma p)
  sep := c.cupCY_sep hc
  sep' := c.cupCY_sep hc
  dense_res := CY.res_dense c hc (core_lo p)
  dense_phi := c.cupCY_phi_dense hc (core_hi p)
  surj_gam := c.cupCY_gal_surj (gamma p)

variable {R : Type} [NormedCommRing R] [NormedAlgebra ℚ_[p] R] [IsUltrametricDist R]
  [FiniteDimensional ℚ_[p] R]

theorem cube_duality (hc : c.Integral) (a b : R) (hab : a*b=1)
    [hf : Module.Finite R (c.cube a 0).H2] :
    Nonempty (Module.Dual R (c.cube a 0).H2 ≃ₗ[R] (c.codo.cube b 0).H0) := by
  have := FiniteDimensional.complete ℚ_[p] R
  have : Module.Finite R (c.dualSide.cube a).H2 := hf
  exact (c.dualPairing hc).duality a b hab fun L h =>
    c.cupCY_wide a b L h.1 hab hc h.2

theorem dual_impl (hc : c.Integral) [IsLocalRing R] [IsPrincipalIdealRing R]
    (a b : R) (hab : a*b = 1) [Module.Finite R (c.cube a 0).H2] :
    Module.length R (c.cube a 0).H2 = Module.length R (c.codo.cube b 0).H0 := by
  obtain ⟨e⟩ := c.cube_duality hc a b hab
  exact (Dual.length_dual ℚ_[p] R _).symm.trans e.length_eq

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord
