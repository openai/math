module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Nub.Breezy
public import OAI.NumberTheory.Langlands.LatticeModifications.RushWeather

/-!
# Activation weather
-/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Nub

open LatticeModifications Supply Travel Emission Rush

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  {p : Nat.Primes} (l : g.setup.Scope p)
  {s : Stage g.d.N} {y : s.Packet}
  {I J : Type} {U : UFrame I} {V : UFrame J} {b : U.Branch V}
  {k : J → s.Packet → ℤ} {z : J → Cyc.Pt p}
  {X : J → Col → g.clock.Color} {f : Face}

theorem DeepOver.goodStage (h : DeepOver b y k z) (hx : Breezy g p V f X)
    (β : TempoBand U) :
    GoodStage (fork b β) f (fun j => g.coast l y (k j) (z j) (X j)) :=
  goodStage_fork (h.all.season l hx) (fun _ _ => h.after l hx _)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Nub
