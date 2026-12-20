module
public import OAI.NumberTheory.BSD.RADCOM.C02.Anchor
public import OAI.NumberTheory.BSD.RADCOM.C02.Witt.Digit

/-!
# Raw local model maps
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Tape

open OAI.NumberTheory.HeckeWeil AR Ent G Witt

/-- An isometric map of the positive lattice model to a web with
specified anchors on the assigned registers. -/
structure ModelMaps {F : Frame} {M : WeightPlan} (p : Nat.Primes)
    (r : Recode (frame M.scale) F) {W : Web F}
    (c : ∀ A : Reg M.scale, ℝ → W (r A)) where
  send {D : Digit p M} : D.Pos → W (r D.reg)
  dist_send {D : Digit p M} (x y : D.Pos) :
    dist (send x) (send y) ^ 2 = PosLat.d2 x y
  center {D : Digit p M} (x : D.Pos) : Center (send x)
  prod {D E : Digit p M} (x : D.Pos) (y : E.Pos) :
    send (x.prod y) = r.zip D.reg E.reg ▷ᵍ (send x ⊗ᵍ send y)
  pull (D : Digit p M) {E : Digit p M} (g : RIso D.reg E.reg) (y : E.Pos) :
    r.map g.gate.up ▷ᵍ send (Digit.Pos.pull D g.hom y) = send y
  scalar (D : Digit p M) {t : ℝ} (ht : 0 ≤ t) :
    send (PosLat.shift (⊥ : D.Pos) t) = c D.reg t

end OAI.NumberTheory.BSD.RADCOM.Tape
