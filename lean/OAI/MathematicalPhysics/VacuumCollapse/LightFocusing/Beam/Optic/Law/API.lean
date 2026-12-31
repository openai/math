module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic.Law.Readout
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic.Law.Window
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.FreezeDef
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Regularity
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Readings

/-!
# Straight-line statistics for the optical proof

Analytic input:
* system and slot with good principal symbols;
* an estimate on the local target covariance;
* regular path, measured wave, and slow correction.

From just the system and slot one selects measurements
(the "query"). When these are requested of the solution one
gets, uniformly on small patches:
* first-derivative statistics (stable first and second moments)
  on short segments longer than a wavelength by a power;
* true boundedness of high moments of (scaled) metric derivatives.

Thus one query works for all patches read out from the same
slot.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic.Law

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open SmoothBranching.Ultra SmoothBranching.Micro SmoothBranching.Stat SmoothBranching.Stat.Rf Set
open scoped Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

local notation "N" => Freq.N

variable [Freq] {I J : Type} [Fintype I] [Fintype J] {ι : Indices}

/-- System data and slot hypotheses. -/
structure Rig (P : Paint) (s : Hy (Sys I ι)) (S : Hy (Slot I J)) : Prop where
  sys : SoundSys P s
  quad : QuadraticLength s
  slot : SoundSlot P (-1) S
  true_sys : TrueTop 1 (fun t => s.G t 0)
  true_slot : TrueTop (-1) S.top

local notation "Path" => ℝ → FSeq 3 I

/-- Leading wave A and solution u. -/
structure Run (s : Hy (Sys I ι)) (S : Hy (Slot I J)) (q : Hy (Spectrum I))
    (Q : Hy (Query I)) (u A A' : Hy (Path)) : Prop where
  regular : RegularSolution s u
  wave : MeasuredWave s q Q A A'
  slow (i : J) : Stat.Rf.Short.SlowDiff (S.watch N (-1) i A) (S.watch N (-1) i u)

def Works (s : Hy (Sys I ι)) (S : Hy (Slot I J)) (Q : Hy (Query I)) : Prop :=
  ∀ {q : Hy (Spectrum I)} {u A A' : Hy (Path)}, Run s S q Q u A A' →
    ∀ {U : Set (V 3)}, IsOpen U → Window s q U →
      ∀ {g : G} {a : Hy G}, Regular U g → Ev (Regular U a) →
        Reads U S u g a → Report U g a

class API : Prop where
  query [Freq] [Later] {I J : Type} [Fintype I] [Fintype J] {ι : Indices}
    {P : Paint} [P.Law] {s : Hy (Sys I ι)} {S : Hy (Slot I J)} :
    Rig P s S → ∃ Q : Hy (Query I), CheapQuery Q ∧ Works s S Q

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic.Law
