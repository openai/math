module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fitting
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Exposure
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lags.FreshLag
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Assignment
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Yard
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Trip
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.WindOps

/-!
# Frozen probe terrain
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional

open LatticeModifications Supply Gig Latitude Clearance
open Filter Topology

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I : Type}

variable {J : Type} {U : UFrame I} {V : UFrame J}
variable {S : Finset Nat.Primes} {Pr : Price g K} {b : U.Branch V} {r : Stage g.d.N}
variable {a : Glade g K} {x : Ramp g.clock I} {s : Sign} {fc : Col → g.clock.Color}

abbrev probeTerrain {δ} (l : g.setup.Scope δ)
    (x : Ramp g.clock I) (b : U.Branch V) (k : J → r.Packet → ℤ) :
    J → AlleyTerrain l :=
  g.lagSites l k (x.reindex b.base)

theorem probe_yard {δ} (l : g.setup.Scope δ)
    (x : Ramp g.clock I) (b : U.Branch V) (k : J → r.Packet → ℤ) :
    Yard x b (probeTerrain l x b k) where
  colors := .of_forall fun _ => rfl
  side _ _ := rfl
  tags _ _ _ := rfl

namespace Glade.Hot

variable (h : a.Hot Pr S r U x s fc)
include h

theorem good : a.d.p ∉ S :=
  h.eligible.ok.prime

variable {k : J → r.Packet → ℤ} (fresh : Lags.Fresh b k)
include fresh

theorem exposure :
    (Excursion.straight g r I a.d).Exposure S b k x (x.reindex b.base) where
  eligible := h.eligible
  escapes := .of_forall fresh
  redo := by
    simp only [Excursion.hues, Excursion.straight, Config.relagRamp_one]
    refine ⟨rfl, fun c _ => .of_forall fun i => tendsto_const_nhds.congr' ?_⟩
    filter_upwards [b.back i] with j e
    exact congrArg (x.col c) e.symm

theorem fitting (l : g.setup.Scope a.d.p) :
    Terrain.Fitting V x.shape (probeTerrain l x b k) :=
  (h.exposure fresh).fitting _ rfl

end Glade.Hot

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional
