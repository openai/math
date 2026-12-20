module

public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.LimitDefs
public import OAI.NumberTheory.BSD.RADCOM.C05.EI.Defs
public import OAI.NumberTheory.BSD.RADCOM.C11.Graded.VRelax

/-!
# Matrix EI limits

Net and relaxation packages. As with scalar `ELimit`, no absence of
escapes is presumed. Inputs need not be closed. Test dimensions are
fixed across the family.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Deg
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Set MeasureTheory Filter
open scoped unitInterval Topology ENNReal

open Energy
variable {B : Blocks} {v : Dims B}
variable {ι : Type*}
variable {L : ι → Type*} [∀ i, RankLat (L i)]
variable {M : Type*} [RankLat M]

/-- Uniform growth for a net of EI systems, and convergence of Euler forms. -/
structure EINet (l : Filter ι) (d : ∀ i, Deg (L i) (Form v))
    (e : ι → Euler v) (E : Euler v) : Prop where
  net : ENet l d
  ei : ∀ᶠ i in l, (d i).EI (e i)
  tendsto : Tendsto e l (𝓝 E)

/-- Limit of EI systems. -/
structure EILimit {l : Filter ι} (C : RankCone l L M)
    (d : ∀ i, Deg (L i) (Form v)) (D : Deg M (Form v))
    (e : ι → Euler v) (E : Euler v) : Prop extends EINet l d e E where
  relax : VRelax l C.Rep d D

/-- Tightness at fixed probes. -/
def EITight (l : Filter ι) (d : ∀ i, Deg (L i) (Form v)) : Prop :=
  ∀ p : Probe v, ETight l (fun i => (d i).test p.sq)

end OAI.NumberTheory.BSD.RADCOM.Deg
