module

public import OAI.NumberTheory.BSD.C15.Drop.RampLat
public import OAI.NumberTheory.BSD.C15.Mixed.Packet

/-!
# Sale modification

Modify the lattice for a centered line by continuously scoring depth
at origin. Dual price prefixes `H`. Tile sandwich and mass.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.BSD.Mixed
open ShaFiniteness HeckeWeil.AR OrderDual

variable {X : Case} {S : ArithSys} (F : Bank X S)

namespace Bank
variable (p : Nat.Primes) (R : ℝ) (x : Pair) (c w : ℚ)

def origin (d : ℝ) : (F.obj (x.line c w)).Cut :=
  ofDual (F.J (x.line c w) x.z.row 0 d)

def saleLat : (S.place p).Lat (F.obj (x.line c w)) :=
  rampLat (S.place p) R _ (F.origin x c w)

abbrev sale : S.A.Bundle :=
  (F.saleLat p R x c w).bundle

/-- Dual price prefix. -/
def H (s : ℝ) : (F.obj (x.line c w)).DCut :=
  toDual ((F.sale p R x c w).strict (R*s))

end Bank

class Sale : Prop where
  origin_ramp {X : Case} {S : ArithSys} (F : Bank X S)
    {x : Pair} (hx : x.Valid) (c : ℚ) {w : ℚ} (hw : 0 ≤ w) :
    IsRamp w (F.origin x c w)

namespace Bank

export Sale (origin_ramp)

variable [Sale] (p : Nat.Primes) {R : ℝ} {x : Pair} {w : ℚ}

lemma cap_saleLat (hR : 0 < R) (hx : x.Valid) (c : ℚ) (hw : 0 ≤ w) :
    InCap 0 (R*w) (F.saleLat p R x c w) :=
  (F.origin_ramp hx c hw).cap_rampLat _ hR

lemma mass_sale (hR : 0 < R) (hx : x.Valid) (c : ℚ) (hw : 0 ≤ w) :
    (F.sale p R x c w).mass = (F.obj (x.line c w)).mass + w * (R*w/2) := by
  unfold sale saleLat
  rw [(F.origin_ramp hx c hw).mass_rampLat _ hR, S.n_place p, one_mul]

lemma tile_le_saleLat (hR : 0 < R) (hx : x.Valid) (c : ℚ) (hw : 0 ≤ w) (d : ℝ) :
    (S.place p).tile (F.obj (x.line c w)) 0 (R*d) (F.origin x c w d) ≤
      F.saleLat p R x c w :=
  (F.origin_ramp hx c hw).tile_le_rampLat _ hR d

lemma saleLat_le_tile (hR : 0 < R) (hx : x.Valid) (c : ℚ) (hw : 0 ≤ w) (d : ℝ) :
    F.saleLat p R x c w ≤
      (S.place p).tile (F.obj (x.line c w)) (R*d) (R*w) (F.origin x c w d) :=
  (F.origin_ramp hx c hw).rampLat_le_tile _ hR d

end Bank
end OAI.NumberTheory.BSD.Mixed
