module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Crown.Invested
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Barge
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.ArrayProof
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Ferries
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Pot.Fuel.Invoice
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Kite
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Striker

/-!
# Reducing the crown credentials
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

variable [S.Pulls] [U.CI] [V.CI] [InkLaw] [PIT.Rollout.Tools] [PrismLaw]
variable [WakeLaw] [AntennaLaw] [CertLaw] [SealLaw] [RoofLaw] [Price.Brody] [Probe.ComparisonAPI]
variable (q : King Q) (h : Barge r₀ r W₀ W k R m)

include q h

theorem King.invest {v : Enamel p Q.c} (gl : v.Gleams (lakes p r.a W m))
    {l : Lyre p Q.c} (t : l.Tuned) (s : (Crown.mk Q.c l Q.γ).Scores W ap m) :
    (Crown.mk Q.c l Q.γ).Invested r₀ W₀ W e R m where
  currency := a.currency
  shines := ⟨gl.clear,t⟩
  ordered := q.fuel.ordered q.medal.booth.cake
  halo := ⟨q.fuel.fits,q.fuel.root q.medal.route⟩
  arrays := q.arrays h l
  fleets := q.fleets gl l
  ferries := q.ferries h gl l
  hangs lx _ j ready _ agree eq :=
    Sings.lift (kite_sings p W lx j eq agree ready q.medal.royal.snug) gl ready.leg_fits
  scores := s
  strikes hm := tolls _ W hm gl

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
