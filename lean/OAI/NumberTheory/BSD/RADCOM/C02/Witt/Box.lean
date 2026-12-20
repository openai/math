module

public import OAI.NumberTheory.BSD.RADCOM.C02.Witt.Digit
public import OAI.NumberTheory.BSD.RADCOM.C02.Witt.Jet
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.BoxDefs

set_option autoImplicit false
noncomputable section
@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.Witt
open Tape OAI.NumberTheory.RankCircuits NumberField

def Precise (p : Nat.Primes) (w : ℝ) (B : Box) (s : ℝ) : Prop :=
  B.h * lg p + s / B.band.nuLo < w

/-- Number of branch layers. -/
def layers (B : Box) (i : ℕ) : ℕ := ⌈(n i : ℝ) * B.h⌉₊

/-- Active shift of a band I at r. -/
def Active (p : Nat.Primes) (I : Band) (r : ℝ) (j : ℤ) : Prop :=
  -Real.log ((p.val : ℝ) ^ j * r) ∈ I.oc

variable {p : Nat.Primes} {M : WeightPlan} {F : Type} [Field F]
variable (σ : F →+* Cp p)

/-- Single O_F-coordinate before reducing modulo p^k.
On each sample at most one j contributes to the infimum. -/
def boxCoord (B : Box) (s : ℝ) {i : ℕ} (m : Mesh p i) : Lat p (𝓞 F) :=
  ⨅ (j : ℤ) (_ : Active p B.band m.r j), jet σ j (layers B i) (m.depth s)

/-- Lattice across coordinates. -/
def product {ι G : Type} [AddCommGroup G] (f : ι → Lat p G) : Lat p (ι → G) :=
  ⨅ i, (f i).comap (ambMap p (Pi.evalAddMonoidHom (fun _ => G) i))

variable [NumberField F]

/-- Raw kernel in digit coordinates. -/
def boxRaw (d : Dim M) (w : ℝ) (B : Box) (s : ℝ) : (tapeDigit p F d w).Raw :=
  fun i m => product (fun _ : d.idx i =>
    (boxCoord σ B s m).map (ambMap p (OAI.NumberTheory.HeckeWeil.Tile.code F ((radix p w).val i))))

/-- The box kernel; excludes non-valid data by construction, with validity
proved separately when used. -/
def box (d : Dim M) (w : ℝ) (B : Box) (s : ℝ) : (tapeDigit p F d w).Pos :=
  Digit.Pos.of (boxRaw σ d w B s)

end OAI.NumberTheory.BSD.RADCOM.Witt
