module

public import OAI.NumberTheory.Langlands.BlochKato.HS.Guard
public import OAI.NumberTheory.Langlands.BlochKato.HS.Trace
public import OAI.NumberTheory.Langlands.Degree.Potential
public import OAI.NumberTheory.Langlands.DegreeAlgebra
public import OAI.NumberTheory.Langlands.Degree.RegularCut
public import OAI.NumberTheory.Langlands.FlagScore

/-!
# Grid energy hypothesis

Ledger setup for P9 HS pullback lemma at grid stage (takes input from
the grid mixture lemma). Internal APIs to separate proofs into chunks.
The consumer-level result incorporating mixtures is in `HSSlate`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.HS

open scoped Topology NNReal
open Filter

variable {L H : Type} [CompleteLattice L] [Ranked L] [CutOK L]

/-- Axes, regular cuts, probe readings (net of bottom) and reserve. -/
structure Ledger (L H : Type) [CompleteLattice L] [Ranked L] where
  h : Degree L
  v : Degree L
  Regular : L → Prop
  d : L → H
  c : ℝ

namespace Ledger

variable (R : Ledger L H)

def pair := R.h.pairWith R.v
def cell {x y : L} (le : x ≤ y) := (R.h.slice' le).pairWith (R.v.slice' le)
def mix (a b : ℝ≥0) := a • R.h + b • R.v

/-- Bounded-cost controls for both tails. -/
def Capped (f : Degree L) : Prop :=
  ∃ C : ℝ, ∀ x, f x ≤ ↑(C * rk x) ∧ f x ≤ ↑(f.total + C * (rk (⊤ : L) - rk x))

variable [NormedAddCommGroup H]

/-- Grid energy input. -/
structure Valid : Prop where
  reg_bot : R.Regular ⊥
  h_reg {x} : R.Regular x → R.h.Regular x
  v_reg {x} : R.Regular x → R.v.Regular x
  mixed {a b} (ha : 0 < a) (hb : 0 < b) (x) :
    (R.mix a b).Regular x ↔ R.Regular x
  h_cap : Capped R.h
  v_cap : Capped R.v
  d_bot : R.d ⊥ = 0
  reserve : R.pair.HasReserve R.c
  grid {n} (C : FlagChain L n) (hc : ∀ i, R.Regular (C.cut i)) :
    ∃ r : Fin n → ℝ, (∀ i, (R.cell (C.le i)).HasReserve (r i)) ∧
      R.c + (∑ i, ‖R.d (C.hi i) - R.d (C.lo i)‖ ^ 2 / C.mass i) / 2 ≤ ∑ i, r i

variable [InnerProductSpace ℝ H]

structure Extension (w : Score2 L → H) : Prop where
  point {n} (C : FlagChain L n) (hc : ∀ i, R.Regular (C.cut i)) {s} (hs : Antitone s) :
    w (C.point s) = ∑ i, s i • (R.d (C.hi i) - R.d (C.lo i))
  tendsto {ι : Type} {u : ι → Score2 L} {l : Filter ι} {x}
      (hx : x ∈ R.pair.dom) (he : ∀ᶠ i in l, u i ∈ R.pair.dom)
      (hu : Tendsto u l (𝓝 x))
      (hh : Tendsto (fun i => R.pair.h (u i)) l (𝓝 (R.pair.h x)))
      (hv : Tendsto (fun i => R.pair.v (u i)) l (𝓝 (R.pair.v x))) :
    Tendsto (fun i => w (u i)) l (𝓝 (w x))
  trace : Trace R.pair w R.c
  guard : Guard R.pair w R.c

def Theorem : Prop :=
  ∀ {L H : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (R : Ledger L H), R.Valid → ∃ w, R.Extension w

end Ledger

end OAI.NumberTheory.Langlands.BlochKato.HS
