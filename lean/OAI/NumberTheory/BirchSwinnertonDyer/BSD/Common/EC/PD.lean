module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Fetch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Scene
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Orientation.Trace

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.LuffAccess

/-!
Poincaré pairing on the elliptic curve, in terms of cycle coordinates.
Here `classic` is integration against the complex fundamental class.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open BSD Plate Sing _root_.Matrix Matrix

namespace BSD.Common.EC
open scoped Analytic
open GS

public noncomputable section
variable (E : EC ℚ) (b : ℚ →+* ℂ) {R : Type} [CommRing R]

/-- `port` is Poincaré duality. -/
theorem classic_port (a) (y : E.cofShape → R) :
    (E.space.scene b).orientation.classic (X := E.pt b) R (bCup _ R a (E.port b R y)) =
      E.skim b R a ⬝ᵥ y := by
  rw [← (E.deg_port b y).eq, ← unskim_skim, classic_unskim, ← luff_eq,
    ← fetch_apply, fetch_port]

theorem classic_port_fetch (a) (y : E.cofShape → R) :
    (E.space.scene b).orientation.classic (X := E.pt b) R (bCup _ R a (E.port b R y)) =
      -(y ⬝ᵥ E.luff.castInt R *ᵥ E.fetch b R a) := by
  rw [classic_port, skim_eq_fetch, ← mulVec_transpose, transpose_luff_cast,
    neg_mulVec, neg_dotProduct, dotProduct_comm]

theorem classic_port_port (x y : E.cofShape → R) :
    (E.space.scene b).orientation.classic (X := E.pt b) R
      (bCup _ R (E.port b R x) (E.port b R y)) =
    x ⬝ᵥ E.luff.castInt R *ᵥ y := by
  rw [classic_port, skim_port, dotProduct_mulVec]

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
