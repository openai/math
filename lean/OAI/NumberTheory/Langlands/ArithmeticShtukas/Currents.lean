module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Cordial
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Assignment
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Current
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Current.BriefCurrent
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Arrival
import OAI.NumberTheory.Langlands.ArithmeticShtukas.County.RArrival
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Trip

/-!
# Seasonal duty from drift
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas
open LatticeModifications Supply Filter Topology Gig

variable {F : Type} [Field F] [NumberField F] {I J : Type}
  {U : UFrame I} {V : UFrame J} {b : U.Branch V}

lemma Current.cordial {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
    {y : ℕ → S.QuakeShape} {f : Face} {s : I → Schedule S.clock}
    {T : J → Terrain l y} {δ}
    (h : Current b f s (fun j => (T j).sched) δ)
    (t : Terrain.Fitting V f T) (d : Deck U) :
    Cordial d f s b T (S.clock.vol δ) :=
  ⟨t.season,fun _ _ => t.seasonAfter b _,h.briefing.quotients⟩

variable {g : Config F} {K : Type}
  [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
  {x : Ramp g.clock I}

lemma County.Port.Arrives.cordial {c : County g K I} {p : c.Port}
    {d : Donor K} {l : g.setup.Scope d.p} {y} {T : J → Terrain l y}
    (h : p.Arrives d b x T) (theta : l.theta = g.frob d.F)
    {δ} (t : Tendsto p.offset U.f (𝓝 δ)) (deck) :
    Cordial deck x.shape (settlementSchedule c.r x) b T (g.clock.vol δ) :=
  (h.current t).cordial (h.fitting theta) deck

lemma Excursion.Exposure.cordial {S : Finset Nat.Primes} {s : Stage g.d.N}
    {e : Excursion g K s I} {k y}
    (h : e.Exposure S b k x y) {p} (l : g.setup.Scope p) (hp : p = e.d.p)
    {z} (t : Tendsto e.pre U.f (𝓝 z)) (d) :
    Cordial d x.shape (settlementSchedule 0 x) b (g.lagSites l k y)
      (g.clock.vol (g.lag s z)) :=
  (h.lagCurrent t l).cordial (h.fitting l hp) d

end OAI.NumberTheory.Langlands.ArithmeticShtukas
