module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIQuarticDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIBasics

/-!
# Global exact properties of the resonant operator

`QuarticTheory` collects these:

* The operator gives the actual quartic and reads from real representatives,
  and has the Hamiltonian symmetries.
* Bandwidth is preserved; likewise holomorphy and liftability on families.
* Covariance under the compact rotations, and corresponding identities for
  generators.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc Ultra
open scoped ComplexConjugate

class QuarticTheory [OptNorm] [SecNorm] : Prop where
  /-- Compatibility for Schwartz representatives. -/
  reads_B [Zoom] {x y z w : WallOsc} {a b c d : Hy GravOsc}
      (hx : RapLift x a) (hy : RapLift y b) (hz : RapLift z c) (hw : RapLift w d) :
    Reads (B x y z w) (actualB a b c d / (2*qOpt : ℂ))

  kip2_G3 [Zoom] {x y z w : WallOsc}
      (hx : SoftZ x) (hy : SoftZ y) (hz : SoftZ z) (hw : SoftZ w) :
    kip2 w (G3 x y z) = B x y z w

  B_conj [Zoom] {x y z w : WallOsc}
      (hx : SoftZ x) (hy : SoftZ y) (hz : SoftZ z) (hw : SoftZ w) :
    conj (B x y z w) = B z w x y

  G3_lin_left [Zoom] {y z : WallOsc} (hy : SoftZ y) (hz : SoftZ z) :
    CLinOn SoftZ (fun x => G3 x y z)
  G3_anti [Zoom] {x y : WallOsc} (hx : SoftZ x) (hy : SoftZ y) :
    CAntiOn SoftZ (G3 x y)
  G3_swap [Zoom] {x y z : WallOsc} (hx : SoftZ x) (hy : SoftZ y) (hz : SoftZ z) :
    G3 x y z = G3 y x z

  G3_pos [Zoom] {x y z : WallOsc} (hx : SoftZ x) (hy : SoftZ y) (hz : SoftZ z) :
    Pos (G3 x y z)
  band_G3 [Zoom] {p : ℝ} (hp : 0 ≤ p) {x y z : WallOsc}
      (hx : Band p x) (hy : Band p y) (hz : Band p z) :
    Band p (G3 x y z)
  price_G3 [Zoom] {p : ℝ} (hp : 0 ≤ p) {x y z : WallOsc}
      (hx : Band p x) (hy : Band p y) (hz : Band p z)
      {a b c : ℝ} (px : Price a x) (py : Price b y) (pz : Price c z) :
    Price (a+b+c - 100*p) (G3 x y z)
  arc_G3 [Zoom] {x y z : K → WallOsc} {p : ℝ}
      (hx : ∀ t ∈ delta, Band p (x t)) (hy : ∀ t ∈ delta, Band p (y t))
      (hz : ∀ t ∈ delta, Band p (z t)) (ax : Arc x) (ay : Arc y) (az : Arc z) :
    Arc (fun t => G3 (x t) (y t) (z t))
  lifts_G3 [Zoom] {X R : Type} [Reps X R] {s : Set X} {x y z : X → WallOsc} {p : ℝ}
      (hx : ∀ t ∈ s, Band p (x t)) (hy : ∀ t ∈ s, Band p (y t))
      (hz : ∀ t ∈ s, Band p (z t))
      (lx : LiftPacket x s) (ly : LiftPacket y s) (lz : LiftPacket z s) :
    LiftPacket (fun t => G3 (x t) (y t) (z t)) s

  G3_wtime [Zoom] {x y z : WallOsc} (hx : SoftZ x) (hy : SoftZ y) (hz : SoftZ z)
      (q : K) :
    G3 (wtime q x) (wtime q y) (wtime q z) = wtime q (G3 x y z)
  G3_wspin [Zoom] {x y z : WallOsc} (hx : SoftZ x) (hy : SoftZ y) (hz : SoftZ z)
      (r : KS3) :
    G3 (wspin r x) (wspin r y) (wspin r z) = wspin r (G3 x y z)
  G3_winvert [Zoom] {x y z : WallOsc} (hx : SoftZ x) (hy : SoftZ y) (hz : SoftZ z) :
    G3 (winvert x) (winvert y) (winvert z) = winvert (G3 x y z)
  wEnergy_G3 [Zoom] {x y z : WallOsc} (hx : SoftZ x) (hy : SoftZ y) (hz : SoftZ z) :
    wEnergy (G3 x y z) =
      G3 (wEnergy x) y z + G3 x (wEnergy y) z - G3 x y (wEnergy z)
  wAng_G3 [Zoom] {x y z : WallOsc} (hx : SoftZ x) (hy : SoftZ y) (hz : SoftZ z)
      (v : Fin 3 → K) :
    wAng v (G3 x y z) =
      G3 (wAng v x) y z + G3 x (wAng v y) z - G3 x y (wAng v z)

export QuarticTheory (reads_B kip2_G3 B_conj G3_lin_left G3_anti G3_swap G3_pos band_G3
  price_G3 arc_G3 lifts_G3 G3_wtime G3_wspin G3_winvert wEnergy_G3 wAng_G3)

variable [Zoom] [OptNorm] [SecNorm] [QuarticTheory] {x y z w : WallOsc}

theorem B_swap_left (hx : SoftZ x) (hy : SoftZ y) (hz : SoftZ z) (hw : SoftZ w) :
    B x y z w = B y x z w := by
  rw [← kip2_G3 hx hy hz hw, G3_swap hx hy hz, kip2_G3 hy hx hz hw]

theorem B_swap_right (hx : SoftZ x) (hy : SoftZ y) (hz : SoftZ z) (hw : SoftZ w) :
    B x y z w = B x y w z := by
  rw [← B_conj hz hw hx hy, B_swap_left hz hw hx hy, B_conj hw hz hx hy]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack
