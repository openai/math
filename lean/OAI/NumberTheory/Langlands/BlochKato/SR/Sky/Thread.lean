module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Finale

/-!
# Thread

Interface: a sky is realized via baseline rendering with stake lotteries
spread sufficiently thinly. These renders will form devices for the
optimization Layers. We also name the desired pulse conclusion at a sky.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR
open Filter Lab EN
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    {n m : ℕ} {B : Movie K n m} {S : Roll K}
    {T : Screen B S}

namespace Sky
variable (Y : Sky T) (o : Bool) (a : T.R) (N : ℕ → ℕ+)

/-- Baseline render. -/
abbrev spool (p : ℕ) : Render a :=
  (Y.A p).render o 0 (N p)

abbrev spoolSpace (h : ℕ × T.I) :=
  State (T.E h.2).X ((Y.spool o a N h.1).full h.2).lab

def spoolPt (x : Y.g.X a) (h : ℕ × T.I) : Y.spoolSpace o a N h :=
  (Y.spool o a N h.1).ins h.2 (Y.rep h x) 0

def spoolPair (h : ℕ × T.I) : DegreePair (Y.spoolSpace o a N h) :=
  (T.view o h.2).obj ((Y.spool o a N h.1).plan h.2)

/-- Baseline render realizes distances. -/
def Rolled : Prop :=
  ∀ x y, Tendsto (fun h => dist (Y.spoolPt o a N x h) (Y.spoolPt o a N y h))
    Y.V.f (𝓝 (dist x y))


def realize {Y : Sky T} {o a N} (h : Y.Rolled o a N) :
    UltraRealization Y.V (Y.g.X a) (Y.spoolSpace o a N) where
  scale _ := 1
  rep := Y.spoolPt o a N
  pos _ := zero_lt_one
  tendsto_dist x y := by simpa only [one_mul] using h x y

/-- Baseline renders realize the sky degree pairs. -/
structure Thread : Prop where
  pricing o p (a : T.R) : (Y.A p).Guarantees o (0 : Edit T a) 0
  recover o a : ∃ N, ∃ h : Y.Rolled o a N, ∃ ch cv,
    (realize h).RecoversPair ((Y.G o).d a) (Y.spoolPair o a N) ch cv

/-- Realization with pulse data on both layers. -/
def Woven (A : Device T.music → Prop) : Prop :=
  ∀ {o} {p : Y.Ports} {k δ H}, 0 < δ → T.price * (mass n m + 4) ≤ H →
    Y.Colored o p k δ → p.Prepared A k δ H

end Sky
end OAI.NumberTheory.Langlands.BlochKato.SR
