module
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Jet
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Defs
public import OAI.NumberTheory.BSD.RADCOM.EC.Local.Grid

/-!
# Horizontal packets on diagonal widths

Use `W.hjet` on diagonal widths and axes of the designated color.
`W.hdy` is notation for restriction to dyadic sites.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh

open Sheet
variable (W : Coh) [W.Coords] (E : Curve) (a : Color)

/-- Axis jet packet. -/
def hjet (A : HMat ℕ) (i : ℕ) (P : (a.curve E).Point KB) (b : ℝ) : W.G.Cut :=
  W.jet (a.curve E) i (A.diagonal i) P b *
    (W.η.ob (W.horiz E (A - A.diagonal i • HMat.diagId {i}))).full

abbrev hdy (A : HMat ℕ) (i : ℕ) (g : (a.curve E).dyadic) : ℝ → W.G.Cut :=
  W.hjet E a A i g

abbrev hjetAt (p : Nat.Primes) (h : ℝ) (A : HMat ℕ) (i : ℕ)
    (P : (a.curve E).Point KB) (b : ℝ) : W.C.Cut :=
  (W.place p).spec h (W.horiz E A) (W.hjet E a A i P b)

abbrev hdyAt (p : Nat.Primes) (h : ℝ) (A : HMat ℕ) (i : ℕ)
    (g : (a.curve E).dyadic) : ℝ → W.C.Cut :=
  W.hjetAt E a p h A i g

end OAI.NumberTheory.BSD.RADCOM.Coh
