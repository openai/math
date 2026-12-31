module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Cordial
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Pass.Hot.Ratio
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Yard

/-!
# After any card in an R alley or G yard
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional

open LatticeModifications Supply Gig Latitude Clearance
open Filter Topology

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I : Type}

variable {U : UFrame I} {x : Ramp g.clock I}
variable {δ : Nat.Primes} {l : g.setup.Scope δ} {J : Type}
variable {V : UFrame J} {b : U.Branch V} {T : J → AlleyTerrain l}
variable {Pr : Price g K} {s : Sign} {fc : Col → g.clock.Color}

lemma Alley.cordial
    {c : County g K I} {p : Pass g K I} (h : p.Hot Pr U c x s fc)
    (z : Alley p.v x b.base T) (fit : Terrain.Fitting V x.shape T) (d : Deck U) :
    Cordial d x.shape (settlementSchedule c.r x) b T (g.clock.vol p.d) where
  season := fit.season
  after := fun _ _ => fit.seasonAfter b _
  quotients := h.quotients z

lemma Yard.cordial
    (z : Yard x b T) (fit : Terrain.Fitting V x.shape T) (d : Deck U) :
    Cordial d x.shape (settlementSchedule 0 x) b T (g.clock.vol 0) where
  season := fit.season
  after := fun _ _ => fit.seasonAfter b _
  quotients := z.current.briefing.quotients

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional
