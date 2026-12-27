module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Thews
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Y.Fleece.Brocade

/-!
# The Tate product and the vertical derivative
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Garden

open Edge Polar Y Fleece
open BSD.Modular GF Ell.Tate Tinsel UpperHalfPlane
open Filter _root_.Topology Topology

local notation "e" => Ell.Tate.v

variable {c D : ℕ} [NeZero D] {P : Tile D}

lemma thetaAt_tinsel (τ : ℍ) (hc : c.Coprime 6) (w : ℂ)
    (hw : c • per τ w ≠ 0) :
    thetaAt c τ (per τ w) = tinsel c (q τ) (e w) := by
  have := six_neZero hc
  rw [thetaAt_stencil,stencil_tinsel τ hc w]
  rwa [← Wave.per_lattice, ← nsmul_eq_mul, map_nsmul]

lemma tinsel_fiber (hc : c.Coprime 6) (hp : c • P ≠ 0) (M : Label D)
    (τ : ℍ) (w : ℂ) (he : per τ w = spot M P) :
    HasDerivAt (fun z => tinsel c (q τ) (e (w+z)))
      (thetaAt c τ (spot M P) * (rho * V c P M τ)) 0 := by
  refine (deriv_thetaAt hc hp M τ.2).congr_of_eventuallyEq ?_
  filter_upwards [nearby_low τ (nsmul_spot_ne hp M)] with z hz
  rw [← he, ← map_add,thetaAt_tinsel τ hc]
  rwa [map_add,he]

lemma V_tinsel (hc : c.Coprime 6) (hp : c • P ≠ 0) (M : Label D)
    (τ : ℍ) (w : ℂ) (he : per τ w = spot M P) :
    V c P M τ =
      c^2 * lfan (q τ) (e w) - c * lfan (q τ) (e w^c) - c * (((c-1)/2 : ℕ) : ℂ) := by
  have := six_neZero hc
  have hx : c • per τ w ≠ 0 := by rw [he]; exact nsmul_spot_ne hp _
  have a : c*w ∉ Ell.lattice τ := by rwa [← Wave.per_lattice, ← nsmul_eq_mul, map_nsmul]
  apply mul_left_cancel₀ rho_ne
  apply mul_left_cancel₀ (thetaAt_ne hc τ.2 (nsmul_spot_ne hp M))
  apply (tinsel_fiber hc hp M τ w he).unique
  rw [← he, thetaAt_tinsel τ hc w hx]
  simpa only [Function.comp_def,add_zero,mul_one] using
    (deriv_tinsel τ (w+0) (by simpa)).comp 0 ((hasDerivAt_id' (0:ℂ)).const_add w)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Garden
