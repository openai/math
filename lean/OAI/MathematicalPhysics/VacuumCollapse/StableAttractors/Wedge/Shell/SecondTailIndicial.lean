module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Local
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Axis
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Shell.LocalProof -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Shell.WaveLimit

-- internal

/-!
# Testing the indicial operator

Metric and constraint operators at the tail ([V] H).
Specialize `WaveInput.leading` from `Third.Wedge.WaveLimit` to
cheap comoving derivatives on a single-event shell test (`Cradle`).

Specifically, after normalizing by depth `d` and the axis cross
coefficient, the operator applied to a field of size `s` is

`∂z (∂t - indicialL) (comoving field) + O(s * gain)`,

where `gain` is `d ^ shellGain`. Here `z` is the longitudinal coordinate
and components are Eulerian. Remainder symbol estimates in parameters
and comoving coordinates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Shell

set_option autoImplicit false

public section
noncomputable section

open Cyl Source ER
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Exact normalized output minus the leading term.
`ref`: time origin for depth;
`a`: axis coefficients;
`u` and `op`: field and output in aligned coordinates.
Evaluate in comoving coordinates. -/
@[expose] def mismatch (b : Rates) (ref : ℝ) (a : ℝ → Wave.Coeff ι)
    (u op : X 4 → ι → ℝ) (x : X 4) : ι → ℝ :=
  let h := com focus b ref
  let v := u ∘ h
  (depth b ref (x 0) / crossCoeff (a (x 0))) • op (h x) -
    pd 1 (fun y => pd 0 v y - indicialL b (a (y 0)) (v y)) x

variable {n : ℕ} {T : Shell n} {s : ℋ ℝ}
variable (hT : T.Cradle) (hc : T.G.Dom T.cap 1)
include hT hc

/-- The mismatch estimate in the abstract wave setting. -/
theorem WaveInput.mismatch {g g₀ L} {a : ℋ (X n → ℝ → Wave.Coeff ι)}
    (h : T.WaveInput g g₀ L a)
    {u} (hu : T.At ⊤ u s) :
    T.FieldSym (fun p => Shell.mismatch T.b T.τc (a p) (u p)
      (fun x => pds [0, 0] (u p) x - (L p x).acc (u p) x)) (s * T.gain) := /-impl-/ by
  have cost : ∀ i, T.G.Dom (T.cap i) 1 := fun i => hc.clm (.proj i)
  have h := h.leading hT.toOk hT.high le_rfl (fun _ => .refl) cost hu
  simpa only [one_pow, mul_one] using! h.lower (show T.k ≤ ⊤ from le_top)

variable {D : ℋ (X n → Desk T.c)} {B : ℋ (X n → TenF)} (h : T.Cribs D B) {g : ℋ (X n → TenF)}
variable (hg : T.Shifts ⊤ (g - B) (T.d^2))
include h hg

/-- Application to the metric operator. -/
theorem Cribs.linF_mismatch {u} (hu : T.At ⊤ u s) :
    T.FieldSym (fun p => mismatch T.b T.τc ((D p).eAxis (B p))
      (u p) ((D p).linF (g p) (u p))) (s * T.gain) := /-impl-/ by
  apply ((h.eWave' hT hg).mismatch hT hc hu).congr
  evt [(h.actual hT hg).linF_op (hT.shifts' (k := ⊤) hu).jet.reg] with e
  exact e.mono fun _ he => congrArg (fun z => _ • z - _) he

/-- Application to the constraint operator. -/
theorem Cribs.cF_mismatch {u} (hu : T.At ⊤ u s) :
    T.FieldSym (fun p => mismatch T.b T.τc ((D p).cAxis (B p))
      (u p) ((D p).cF (g p) (u p))) (s * T.gain) := /-impl-/ by
  apply ((h.cWave' hT hg).mismatch hT hc hu).congr
  evt [(h.actual hT hg).cF_op (hT.shifts' (k := ⊤) hu).jet.reg] with e
  exact e.mono fun _ he => congrArg (fun z => _ • z - _) he

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Shell
