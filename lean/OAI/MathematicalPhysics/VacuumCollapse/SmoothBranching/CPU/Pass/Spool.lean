module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPURibbon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CbDefs

/-!
# Format of a bridge transfer kernel

At two cuts near the ends of a bridge, pull the kernel into socket charts
(incorporating the volume change at input). Up to a scalar amplification
and negligible error, Ci2 represents it as a longitudinal Fourier integral
with matrix-valued symbol. Here we isolate its format.

Arguments are:

* `q`, the longitudinal frequency relative to `K` (positive-phase branch)
* `v`, the output label
* `X Y : V 3`: the triples of **relative time and transverse position**
  at the input and output respectively; away from gate cuts, the time
  argument can be unused

The anticipated correspondence of labels is `u ≈ v + δ`, where `u` is
the input label. In particular the symbol does not have `u` as an argument.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass

set_option autoImplicit false
@[expose] public section
noncomputable section

open Ultra Param
open scoped Matrix.Norms.Elementwise ContDiff

inductive Arg
  | q | v
  | src (i : Fin 3)
  | dst (i : Fin 3)
  deriving Inhabited, DecidableEq, Fintype

def pack (q v : ℝ) (X Y : V 3) : Arg → ℝ
  | .q => q
  | .v => v
  | .src i => X i
  | .dst i => Y i

def mark := pack 1 0 0 0

abbrev Spool := (Arg → ℝ) → Proc

def beam (K δ : ℝ) (B : Spool) (v : ℝ) (Y : V 3) (u : ℝ) (X : V 3) : Proc :=
  (K / (2 * Real.pi)) • ∫ q, Micro.cis (K * q * (v + δ - u)) • B (pack q v X Y)

/-- Derivative cost at very high orders; a little looser than Ci2. -/
@[upar_def] def fee : ℝ := 10^4 * b0

/-- Tame through all orders, no cost at low orders, compact coordinate
support, compact frequency support in a positive annulus. -/
structure SpoolOK [Scale] (B : Hy Spool) : Prop where
  smooth : Ev (ContDiff ℝ ∞ B)
  typed (z : Hy (Arg → ℝ)) : Typed fee 0 B z
  sharp (z : Hy (Arg → ℝ)) : Jet (giant 1410) 0 0 B z
  supp : ∃ r : Hy ℝ, Std YY r ∧ Ev (0 < r ∧ ∀ z, B z ≠ 0 → ‖z‖ ≤ r ∧ r⁻¹ ≤ z .q)

def Spool.Fits (B : Spool) (r : ℝ) : Prop :=
  ∀ q v X Y, B (pack q v X Y) ≠ 0 → |v| ≤ r ∧ ‖X‖ ≤ r ∧ ‖Y‖ ≤ r

def Spool.coeff (B : Spool) (s : Multiset Arg) : Proc :=
  pds s.toList (fun z ↦ B (mark + z)) 0

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass
