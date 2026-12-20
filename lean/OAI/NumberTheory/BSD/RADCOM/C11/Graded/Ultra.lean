module
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkDefs
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Column
public import OAI.NumberTheory.BSD.RADCOM.C11.Graded.VRelax

/-!
# Relaxation of vector-valued column charts (definitions)

`l` links upstream base objects `w i` to a downstream base object `W`.
`l.ColOver m a A e` says `m` similarly links column frames `a i` on `w i` to
column frame `A` on `W`, compatibly with `l` on column projections/inclusions
(using labeling equivalences `e`).

`Chart.UltraLink` says on every such column link, downstream degree is relaxed
ultralimit of upstream degrees. `Chart.ultra` chooses such downstream chart.

The chart values are from an ordered topological space. Typically, symmetric matrices
or functions valued therein.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet Filter

variable {ι : Type*} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
  {C : ι → Sheet} [∀ i, (C i).Length] {D : Sheet}
  {F : (UP U C).Map D}
  {w : ∀ i, (C i).Ob} {W : D.Ob}

namespace Sheet.Map.UPLink

/-- Column link compatibility, with index equivalences given everywhere. -/
structure ColOver (l m : F.UPLink) (a : ∀ i, (w i).Col) (A : W.Col)
    (e : ∀ i, A.I ≃ (a i).I) : Prop where
  baseSrc : ∀ᶠ i in (U : Filter ι), l.src i = w i
  baseTgt : l.tgt = W
  src : ∀ᶠ i in (U : Filter ι), m.src i = (a i).total
  tgt : m.tgt = A.total
  inc (j) : l.Arr m (fun i => (a i).inc (e i j)) (A.inc j)
  pr (j) : m.Arr l (fun i => (a i).pr (e i j)) (A.pr j)

/-- Compatibility, suppressing column index equivalences. -/
def Col (l m : F.UPLink) (a : ∀ i, (w i).Col) (A : W.Col) : Prop :=
  ∃ e, l.ColOver m a A e

end Sheet.Map.UPLink

namespace Chart
variable {V : Type*} [TopologicalSpace V] [PartialOrder V] [F.PP]

structure UltraLink (l : F.UPLink)
    (d : ∀ i, Chart (w i).columnShell V) (c : Chart W.columnShell V) : Prop where
  src : ∀ᶠ i in (U : Filter ι), l.src i = w i
  tgt : l.tgt = W
  relax {m} {a : ∀ i, (w i).Col} {A : W.Col} (h : l.Col m a A) :
    Deg.VRelax U m.Cut (fun i => (d i).D (a i)) (c.D A)

variable [Nonempty V]

opaque ultraChoice (l : F.UPLink) (d : ∀ i, Chart (l.src i).columnShell V) :
    {c : Chart l.tgt.columnShell V //
     (∃ c : Chart l.tgt.columnShell V, UltraLink l d c) → UltraLink l d c} := by
  have : Nonempty (Chart l.tgt.columnShell V) :=
    ⟨⟨fun _ => ⟨fun _ => False, fun _ => Classical.ofNonempty⟩⟩⟩
  exact ⟨Classical.epsilon (UltraLink l d), fun h => Classical.epsilon_spec h⟩

/-- Choice of relaxed column chart. -/
def ultra (l : F.UPLink) (d : ∀ i, Chart (l.src i).columnShell V) :
    Chart l.tgt.columnShell V :=
  (ultraChoice l d).val

theorem ultraLink_ultra_of_exists (l : F.UPLink) (d : ∀ i, Chart (l.src i).columnShell V)
    (h : ∃ c : Chart l.tgt.columnShell V, UltraLink l d c) : UltraLink l d (ultra l d) :=
  (ultraChoice l d).property h

end Chart
end OAI.NumberTheory.BSD.RADCOM
