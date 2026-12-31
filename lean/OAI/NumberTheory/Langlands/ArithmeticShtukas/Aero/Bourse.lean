module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Escrow
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Broadcast
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Drive
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Courses

/-!
# Issuance of velocity escrow
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero

open LatticeModifications

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

open Supply Emission Lab Filter

variable {L : Ac.{0}} [Tensor L] [Serre.Available.{0}]

/-- Street facts needed for velocity wallets. -/
structure OpenMarket (s : Street g K L) : Prop where
  law : s.D.Law
  market : Market s.R s.D s.q
  unary : ∀ z : AbsPlan g K, z.OK →
    s.R.Unary s.D mainU (County.absolute z).district
  ovation (p : Pole g K) : Nonempty ((s.Q _ p.good).ROvation p.d (s.r _ p.good))
  theta (p : Pole g K) : (s.Q _ p.good).scope.theta = g.frob p.d.F

variable {s : Street g K L}

/-- Wage facts for Velocity. -/
structure Wage.Bounded {R : RGov g K L} {D : Depot L} (w : Wage D R) : Prop where
  fair : w.o.Fair
  lim : ∀ q : Pole g K, w.o.Limit q.d q.good

/-- For the moving wage. -/
structure Earns (e : Estate s) (x : Wage s.D s.R) : Prop where
  lodge (p : Pole g K) : (s.Q _ p.good).LagLodge (e.a _ p.good)
  match_range (p : Pole g K) :
    (s.Q _ p.good).MatchesRange p.d (s.r _ p.good) (e.a _ p.good) x.o

variable [Theme.GrowLaw] [CableKit] [BookLaw] [Price.InitialAPI] [HasDonors g K]

theorem escrow (m : OpenMarket s)
    {e : Estate s} {y x : Wage s.D s.R}
    (by' : y.Bounded) (bx : x.Bounded) (earn : Earns e x)
    (opp : Opposite y.G x.G) : Escrow e y x := by
  intro b d h short hh test q N pos
  have c := currency m.market.tempo m.market.rush m.unary
  have ready : Ready (y.dues h) (x.dues h) b d :=
    ⟨short, opp,
      c.warrant _ _ _ by'.fair by'.lim hh,
      c.warrant _ _ _ bx.fair bx.lim hh, test⟩
  obtain ⟨W, hw, I, U, ci, routes⟩ := ready.response q
  refine ⟨max (2 * N) W, hw.trans_le (le_max_right ..), I, U, ci, ?_⟩
  intro p ne
  obtain ⟨w, good, echo⟩ := routes p ne
  refine ⟨w, good, ?_⟩
  filter_upwards [good.trim] with i t
  exact ⟨t.gain, fun _ hn _ pad =>
    broadcast m.law m.market (echo i) t pad (m.ovation p).some
      (m.theta p) (earn.lodge p) (earn.match_range p) hh hn pos hw
      (le_max_left ..) (le_max_right ..)⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero
