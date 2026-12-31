module

public import OAI.NumberTheory.Langlands.UFrame.SpotMean
public import OAI.NumberTheory.Langlands.BlochKato.SR.Solist

/-!
# Red solos interface

Endpoint and tightness conclusions. The latter uses small leakage on
relative probes from activated-chart comparisons (through the sky).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Filter
open scoped Topology

open _root_.MeasureTheory EN Lab Cal
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K}
  {T : Screen B S} {a : T.R}

namespace Duet
variable (s : Duet T)

/-- Relative reading at the private marker alone. -/
def onset (j : s.h.I) (i : T.I) (z : TimeGroup (T.Gr i)) (τ : ℝ) :=
  (T.view s.o i).rel.J
    (T.meter i (s.A.rep i s.seat) ⟨!s.o, s.shade,1,τ⟩)
    ((s.h.pod j).f (T.blur i z) • s.poster.leg i (T.record i z)) z

/-- Missed dose on a private marker: unit warming secant at the seat. -/
def deficit (j : s.h.I) :=
  T.U.mean (fun i => (s.A.light i).clockSlot (s.h.pod j).coat) fun i z =>
    (s.h.pod j).f (T.blur i z) - (s.onset j i z (s.τ - 1) - s.onset j i z s.τ)

end Duet

def Sky.Private (Y : Sky T) : Prop :=
  ∀ o (h : Harvest T.music false (refrain T.d)) ε, 0 < ε →
    ∃ τ, ∀ᶠ p in Y.U.f, ∀ j, Duet.deficit ⟨Y.A p,o,h,τ⟩ j ≤ ε

def Red : Prop :=
  ∀ {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    {n m : ℕ} {B : Movie K n m} {S : Roll K} {T : Screen B S} {Y : Sky T},
    Y.Ready → Y.Lead ∧ (Y.Private → Y.Tight)

end OAI.NumberTheory.Langlands.BlochKato.SR
