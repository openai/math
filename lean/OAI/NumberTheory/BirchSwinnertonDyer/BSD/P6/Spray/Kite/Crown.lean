module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Class
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Here
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Coat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Cross.Endow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Flag
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Integral
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Coronet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Trickle.GraceEndow

/-!
# Traced differential calculation for the modular curve
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray

open _root_.CategoryTheory CategoryTheory Common Plate
open Esis Garden Cross
open Vista (qq)
open scoped Analytic LocalNorm

variable {p : Nat.Primes} {s : Stair p} {g : Tail s} {a : ℕ}
variable {E : EC ℚ}

/-- Trace law for any integral compatible arithmetic edge. -/
public theorem Kite.endow (k : Kite g)
    {z : Sheet p (vine (s.D a) 0) here}
    (whole : Whole z) (sends : ∀ n, (k.pool qq a n).Sends (z n))
    {f : vine (s.D a) 0 ⟶ E.qp}
    (h : Fork here f)
    (j : Warp p) (y : E.cofShape → ℤ) :
    Endow j z h y (fun W =>
      ((vine (s.D a) 0).scene here).integral
        ((W • coat g.l.c g.r.c (k.P a) (s.Q a) here) *
          ((vine (s.D a) 0).scene here).pull (E.qp.scene here).toStage
            (f.pt here) (E.flageta here y))) := by
  exact (Drop.exists_aligned p).elim fun Φ eq =>
      (k.contains Φ eq whole sends).endow (Trickle.plain_from eq) whole (dim_vine ..)
        (Y.Fleece.garment_fin ..) (Y.Fleece.garment_b ..)
        ⟨coat_deg ..,coat_good _ _ _ _ _,coat_closed ..⟩
        (Y.Fleece.garment_match ..) h j y

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray
