module

public import OAI.NumberTheory.BSD.C05.Grid.Probe.Defs
public import OAI.NumberTheory.BSD.C05.Grid.Vol.Frame
public import OAI.NumberTheory.BSD.C05.Grid.Pad.Concrete

/-!
# Seeds for volume optimization

For some rational T ≥ 1, arbitrarily many pairs and a good family whose normalized
score on the first two pairs is better than 1 minus normalized high volume
on the first pair (with uniform positive gap).

The first freeze is at a point with factor one (hence mass remains one).
The second freeze uses the point specified by the probe.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.ShaFiniteness Stage
namespace OAI.NumberTheory.BSD.C05


abbrev SeedAxes (n : ℕ) := Fin 2 ⊕ Fin n

variable (M : MarkAlg) {C : Stage} [C.Tensor] (k : C.Scalars Kalg)
  {b : Type} [Finite b] (Y : Pad b C)

def HasSeed (T : ℚ) (ε : ℝ) (n : ℕ) : Prop :=
  ∃ (D : GFam M (SeedAxes n) (SeedAxes n) Y)
    (p : DFace (DPair (Fin n) (Fin n))) (hp : p.Point) (q : Probe),
    (∀ t, (D.tier t).Good k 1 (DPairing.pad (DPairing.std (SeedAxes n)) (t.left b _ _))) ∧
    (Vol.probe (Fin n)).factor p = 1 ∧
    q.OK M k ∧
    let d := (D.tier .lo).freeze (Vol.probe (Fin n)) hp 0
    1 - q.freq d 1 ((T : ℝ) ^ 2 • (1 : DWidth Probe.Line)) + ε < q.score d 1

def Seeds : Prop :=
  ∃ T : ℚ, 1 ≤ T ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ n, HasSeed M k Y T ε n

end OAI.NumberTheory.BSD.C05
