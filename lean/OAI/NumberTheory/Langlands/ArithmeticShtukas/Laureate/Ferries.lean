module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Crown.Fleets
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Crossing
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Pot.Fuel.Pull
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Throw.Serve

/-!
# Winch passports via boosters
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG
attribute [local irreducible] DGCat.Obj.h DGCat.Obj.post DGCat.instCategoryObj DGCat.Obj.comp
set_option backward.isDefEq.lazyProjDelta false

open LatticeModifications Supply Galley Hall

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type} {U : UFrame I} {V : UFrame J}
  [Serre.Available.{0}] {x : Brine K S U} {y : Brine K S V} {z : Galley.Bow x} {w : Galley.Bow y}
  {F : Face} {L : Layout S}
variable {r : Derby z w F L}
variable {g : SSP.Gate x.W y.W} {base : J → I} {core : S.Region} {Λ : Type}
  (p : SSP.Prize Λ g base core)
variable [Db.Law] {σ : Type} [Fintype σ] {d : σ → ℕ}

variable [Probe.PricingAPI]
variable {p} {b : U.Branch V} {H : Flight z w b g}
variable {ap : Aperture z F d} {ap' : Aperture w F d}
  {R : Antenna H ap ap'} {m : S.Move}

variable {L₀ : Layout S} {r₀ : Derby z w F L₀}
  {W₀ : Wake H r₀.a r₀.o r₀.η} {W : Wake H r.a r.o r.η}
  {k : Wind L₀ L}

variable {a : Chart p F d} {u : Cider p ap r.a m}
  {Q : towPot r W k R a u}
local notation "e" => tug r₀ r W₀ W k
local notation "basisC" => (castle r W R (Winch.word (tow k)) a u)

variable [S.Pulls] [U.CI] [V.CI] [InkLaw] [PIT.Rollout.Tools] [PrismLaw] [WakeLaw]
variable (q : King Q) (h : Barge r₀ r W₀ W k R m)

variable {v : Enamel p Q.c} (gl : v.Gleams (lakes p r.a W m))
  (l : Lyre p Q.c)


include q gl

theorem King.fleets : (Crown.mk Q.c l Q.γ).Fleets W m := by
  intro s fit n cn eq _ pay
  have hm := q.medal.royal.snug
  obtain ⟨y,g,_⟩ := (whale_lands p W W s cn eq hm hm fit).serve gl.nods
  exact q.fuel.haul (f := s.leg W W) fit.fits pay gl.clear
    ⟨y.reduce (basisC).s.ten, fun i z => g i _⟩

include h

theorem King.ferries : (Crown.mk Q.c l Q.γ).Ferries r₀ W₀ W e m := by
  intro s fit n cn eq f hf cmp _ pay
  obtain ⟨_,g,_⟩ :=
    (whale_lands p W₀ W s cn eq h.small.snug q.medal.royal.snug fit).serve gl.nods
  exact q.fuel.haul hf pay gl.clear (q.cross h gl.clear.fits hf ⟨_,g⟩ cmp)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
