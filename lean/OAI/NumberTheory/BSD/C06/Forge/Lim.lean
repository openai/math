module

public import OAI.NumberTheory.BSD.C06.Orient.RankStage
public import OAI.NumberTheory.BSD.Cat.Ultra.Linear
public import OAI.NumberTheory.BSD.Cat.Ultra.Accompanies

/-!
# Limit steps between rank stages

`RankStage.Lim` packages a single step, `RankStage.UltraClosed` is a closure
condition suitable to making multiple steps in obtaining quaternionic probes.
For the latter one applies with predicate "rank stage of neutrals in a further
extension".
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C06.RankStage

open ShaFiniteness Stage Filter
open scoped Topology

/-- A countable or other limit step. Only a forward ultralimit operation
is required, exact and tensor compatible. Admission for eventually bounded
volumes. -/
structure Lim (ι : Type*) (u : Ultrafilter ι) (S T : RankStage) where
  P : Transport (fun _ : ι => S.C) T.C
  [exact : P.Exact]
  [monoidal : P.Monoidal]
  linear : P.Linear (fun _ => S.k.toScalars) T.k.toScalars
  adm {X : ι → S.C.Obj} :
    (∃ r : ℝ, ∀ᶠ i in (u : Filter ι), (X i).vol ≤ r) → P.adm X
  limit : P.Limit u

attribute [instance] Lim.exact Lim.monoidal

def UltraClosed (R : RankStage → Prop) : Prop :=
  ∀ S, R S → ∃ T, R T ∧ ∃ u : Ultrafilter ℕ, (u : Filter ℕ) ≤ atTop ∧ Nonempty (Lim ℕ u S T)

namespace Lim

variable {ι : Type*} {u : Ultrafilter ι} {S T : RankStage} (p : Lim ι u S T)

theorem adm_const (X : S.C.Obj) : p.P.adm (fun _ => X) :=
  p.adm ⟨_, .of_forall fun _ => le_refl _⟩

theorem tendsto_vol {X x} (l : p.P.Link X x) : Tendsto (fun i => (X i).vol) u (𝓝 x.vol) := by
  simpa only [Pi.one_apply, one_mul] using p.limit.tendsto_vol l

def diag : Map S T where
  F := p.P.diag (fun _ => AddFun.id S.C) p.adm_const
  vol := p.P.diag_vol _ _ p.limit
  linear := (p.P.diagAccompanies _ _).linear p.linear fun _ => .id

def accompanies : p.P.Accompanies p.diag.F (fun _ => AddFun.id S.C) :=
  p.P.diagAccompanies (fun _ => AddFun.id S.C) p.adm_const

theorem isMonoidal : p.accompanies.IsMonoidal :=
  p.P.diag_isMonoidal (fun _ => AddFun.id S.C) p.adm_const

end Lim

end OAI.NumberTheory.BSD.C06.RankStage
