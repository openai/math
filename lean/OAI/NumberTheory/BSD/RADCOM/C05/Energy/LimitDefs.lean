module

public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.TailDefs
public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Bound
public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.BRep
public import OAI.NumberTheory.BSD.RADCOM.C04.Lift.ValCone
public import OAI.NumberTheory.BSD.RADCOM.C09.Relax.Basic

/-!
# Energy limits

Given a countably incomplete ultrafilter and a rank cone (scale one),
a family of scalar degrees has energy limit D (`ELimit` here) if
growth is uniformly bounded and D is their relaxation. For such
limits, regular flags can be recovered (`FlagRec`); calls pass to the limit;
real energy passes up to a possible escape term given by tail integrals,
even after charging.

`Flow` is the weaker package of bounded growth and slope-law convergence,
also useful without a cone. Slope convergence here is in the first-moment
topology of `SLaw`.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Deg
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Set MeasureTheory Filter
open scoped unitInterval Topology ENNReal

variable {ι : Type*}
variable {L : ι → Type*} [∀ i, RankLat (L i)]
variable {M : Type*} [RankLat M]

section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A family with uniform growth bound along the filter. -/
def ENet [One V] [LE V] (l : Filter ι) (d : ∀ i, Deg (L i) V) : Prop :=
  ∃ c, ∀ᶠ i in l, (d i).EBound c

/-- Bounded recovering flags, analogous to `Deg.Recover` for cuts. -/
structure FlagRec {l : Filter ι} (C : RankCone l L M)
    (d : ∀ i, Deg (L i) V) (D : Deg M V)
    (xs : ∀ i, F (L i)) (x : F M) : Prop where
  rep : C.BRep xs x
  reg : D.FinReg x
  ev : ∀ᶠ i in l, (d i).FinReg (xs i)
  lim : Tendsto (fun i => (d i).fd (xs i)) l (𝓝 (D.fd x))
end

/-- Scalar energy limit. -/
structure ELimit {l : Filter ι} (C : RankCone l L M)
    (d : ∀ i, Deg (L i) ℝ) (D : Deg M ℝ) : Prop where
  net : ENet l d
  relax : Relax l C.Rep d D

/-- Growth and slope convergence. -/
structure Flow (l : Filter ι) (d : ∀ i, Deg (L i) ℝ) (D : Deg M ℝ) : Prop where
  net : ENet l d
  fin : D.EFin
  tendsto_slope : Tendsto (fun i => (d i).slope) l (𝓝 D.slope)

/-- Escaped energy if the energy limit exists. -/
def escape (l : Filter ι) (d : ∀ i, Deg (L i) ℝ) (D : Deg M ℝ) : ℝ :=
  limUnder l (fun i => (d i).s) - D.s

end OAI.NumberTheory.BSD.RADCOM.Deg
