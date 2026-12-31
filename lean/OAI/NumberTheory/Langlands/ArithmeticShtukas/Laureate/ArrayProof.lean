module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Crown.Nimbus
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Crossing
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.SprigPost

/-!
# Antenna passports via boosters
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

variable (q : King Q) (h : Barge r₀ r W₀ W k R m)
variable [S.Pulls] [U.CI] [V.CI] [InkLaw] [PIT.Rollout.Tools] [PrismLaw]
variable [WakeLaw] [AntennaLaw] [CertLaw] [SealLaw] [RoofLaw] [Price.Brody] [Probe.ComparisonAPI]

include q h

theorem King.arrays (l : Lyre p Q.c) :
    (Crown.mk Q.c l Q.γ).Arrays r₀ W₀ e m := by
  intro τ _ _ _ _ R₁ f x y fit cmp
  have r₁ : Royal r₀ R₁ m := ⟨h.small.snug,h.small.titled,h.small.titled',x,y⟩
  obtain ⟨a₁,_,med⟩ := r₁.medal W₀ a.currency
  obtain ⟨_,o⟩ := q.cross h (Chart.fits p _) fit ⟨_,med.offer⟩ cmp
  refine q.fuel.beam a₁ fit ⟨med.route.covers,?_⟩ o
  intro i v pos eq
  obtain ⟨_,_,c⟩ := cmp
  have speed : Speed r₀.priceO r.priceO 1 (e).o := tow_speed k h.ready.right
  have := h.equiv
  exact Pace.one.mp ((speed i).descends
    ((Pace.one.mpr (med.route.display i pos eq)).iso c.right.iso.symm))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
