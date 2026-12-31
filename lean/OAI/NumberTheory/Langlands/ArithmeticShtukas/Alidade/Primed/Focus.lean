module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alidade.Level
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Fountain.Surf
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alidade.Primed.Moves
import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Fountain.Pays.Accrue

/-!
# Focus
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
    [Theme.GrowLaw] [CableKit] [Price.InitialAPI] [BookLaw]

theorem Primed.focus (h : Primed r q) (days : Hours (bareDepot L o) R q)
    (an : src.Annual border)
    (surf : src.Surf border (width m) (arrow r mainU m)) :
    (level r m src).Focused border n where
  pays _ _ _ a s :=
    let ⟨_, pay⟩ := an.pays
    ⟨_,pay.flow days.law (h.shot a m) (grows m) s⟩
  calm _ _ _ a s := an.calm s (grows m) (h.shot a m)
  rise _ _ _ _ _ a b le s s' := surf.rise _ s s' (h.reach days a b le m)
  turn t _ _ _ _ _ _ a b le s s' run :=
    surf.round s s' run (h.gybe days a.look b.look le _ m)
      (div_mul_cancel₀ _ (t.cost_pos _).ne').symm

end Alidade
end OAI.NumberTheory.Langlands.ArithmeticShtukas
