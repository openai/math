module
public import OAI.NumberTheory.BSD.RADCOM.C04.Fan.Defs
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.RFDefs
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Zonal
public import OAI.NumberTheory.BSD.RADCOM.EC.Local.Grid
public import OAI.NumberTheory.BSD.RADCOM.ST.Frob
public import OAI.NumberTheory.BSD.RADCOM.RatReal

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

/-- The generic kernel packet on each slot. -/
abbrev Coh.RFPacket (W : Coh) (E : Curve) :=
  Box → ℝ → E.dyadic → ℝ → W.G.Cut

/-- Frobenius relation holding on a zone.
The exponent `n` is the shift from target to source
for a (primal) crossing. -/
def Zone.Sends {p : Nat.Primes} {E : Curve} (S : Zone p)
    (n : ℤ) (g g' : E.dyadic) : Prop :=
  ∀ v ∈ S, E.gal (v.frob ^ n) g = g'

namespace Sheet.Table

variable {W : Coh} {E : Curve}

/-- Regularity at all depths. -/
def RFPacketReg (F : W.C.RF) (σ : W.RFPacket E) : Prop :=
  ∀ B w g b, W.Reg (F.S B w) (σ B w g b)

/-- Regularity at rational depths. -/
def RFPacketRat (F : W.C.RF) (σ : W.RFPacket E) : Prop :=
  ∀ B w g ⦃b⦄, RatReal b → W.Reg (F.S B w) (σ B w g b)

/-- The packets on reductions are given by specialization. -/
abbrev specPacket [W.Here] (F : W.C.RF) (p : Nat.Primes) (d : ℝ)
    (σ : W.RFPacket E) (B : Box) (w : ℝ) (g : E.dyadic) (b : ℝ) : W.C.Cut :=
  (W.place p).spec d (F.S B w) (σ B w g b)

variable [W.Zonal]

/-- Single packet axioms, at span `a`. -/
structure IsRFPacket (F : W.C.RF) (P : GoodSet) (a : ℝ) (σ : W.RFPacket E) : Prop where
  fan (B w) :
    IsFan ⊥ (W.η.ob (F.S B w)).full a (σ B w)
  spec_fan {p : Nat.Primes} : p ∈ P → ∀ {d : ℝ}, 0 ≤ d → ∀ B w,
    IsFan ⊥ ((W.place p).red d (F.S B w)).full a (F.specPacket p d σ B w)
  map_rad (B : Box) (p : Nat.Primes) (u v g b) :
    (W.η.arr ((F.slot B).rad p u v)).map (σ B u g b) ≤ σ B v g b
  map_res (B C : Box) (w g b) :
    (W.η.arr (F.res B C w)).map (σ B w g b) ≤ σ C w g b
  map_cross {p : Nat.Primes} {d : ℝ} {B C : Box} {n : ℤ} :
    p ∈ P → 0 ≤ d → Box.Aligned p d B C →
    C.band.translate (n * logPrime p) = B.band →
    ∀ {S : Zone p} {g g'}, S.Sends n g g' → ∀ w b,
    (F.cross p d B C w ⊚ W.project S ((W.place p).red d (F.S B w))).map
        (F.specPacket p d σ B w g b) ≤ F.specPacket p d σ C w g' b

/-- A family of compatible packets. -/
structure IsRFPacketFam (F : W.C.RF) (P : GoodSet) {ι : Type*} (s : Set ι)
    (a : ι → ℝ) (σ : ι → W.RFPacket E) : Prop where
  packet {i} : i ∈ s → F.IsRFPacket P (a i) (σ i)
  fam (B w) : IsFanFam ⊥ (W.η.ob (F.S B w)).full s a (fun i => σ i B w)

end Sheet.Table
end OAI.NumberTheory.BSD.RADCOM
