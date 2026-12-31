module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alidade.Dawn
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alidade.Primed.Focus
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Fountain.SurfLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Fountain.Pays.Accrue

/-!
# Dawn via the zipper
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Rush Supply Emission Filter
open scoped _root_.Topology

variable {F : Type} [Field F] [NumberField F]
  {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
  {I : Type} {U : UFrame I}
  {L : Ac.{0}} [Tensor L] {R : RGov g K L}
  {d : Donor K} {Q : Service g.setup L d.p}


namespace Alidade
open AbsPlan

variable {p p' : AbsPlan g K} {x y : Palette g.clock mainU}
    {n : ℕ} {i j : R.Pad mainU} {X Y : Col → g.clock.Color}
    {l f : Fold g.d.Leg}

open Film.Fountain _root_.CategoryTheory Wall.Ordnance.ChartBook.Bounty
variable [Serre.Available.{0}] {D : Depot L} {r : Q.RHitch R} {q : Fuel} {m : Multiplier}
variable {t t' : Ray g d} {B C : Forecourt Q.scope} {c : Face}
    {border : Legend.Patch Q.scope}

open Lab

variable {o : Seal.Mode} {src : Q.film.Fountain (bareDepot L o)}
    [Theme.GrowLaw] [CableKit] [Price.InitialAPI] [BookLaw] [DayLaw] [SealLaw]

theorem Primed.rise (h : Primed r q)
    (hours : Hours (bareDepot L o) R q) (tell : Tells L o) (a : src.Annual border) :
    Dawn r border src m n (level r m src) := by
  refine ⟨h.focus hours a
    (a.surf ((grows m).eventually (eventually_ge_atTop 1)) hours.law tell), ?_⟩
  obtain ⟨_,pay⟩ := a.pays
  intro _ _ p x i ray y t aim eq
  cases eq
  intro _ _ _ _ _ s _ _ _ st z b ha
  have hwa := (grows m).eventually ha
  exact pay.income_flow hours.law (h.shot aim m) (grows m)
    s st z b hwa

end Alidade
end OAI.NumberTheory.Langlands.ArithmeticShtukas
