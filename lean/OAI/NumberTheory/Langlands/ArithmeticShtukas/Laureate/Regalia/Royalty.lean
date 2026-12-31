module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Barge
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Kiln

/-!
# Ignition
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

variable [S.Pulls] [U.CI] [V.CI] [InkLaw] [PIT.Rollout.Tools] [PrismLaw]
variable [WakeLaw] [AntennaLaw] [CertLaw] [SealLaw] [RoofLaw]
variable [BUP.Law] [Price.Brody] [Probe.ComparisonAPI] [Carousel.TurnLaw]

theorem Regalia.launch {e} (h : Regalia r₀ r W₀ W e R m) (cur : Currency p) :
    ∃ k, e = tug r₀ r W₀ W k ∧ Barge r₀ r W₀ W k R m ∧
      ∃ (a : Chart p F d) (u : Cider p ap r.a m)
        (Q : towPot r W k R a u), King Q := by
  obtain ⟨k,motion,ready,rfl⟩ := h.boost.boost
  obtain ⟨_,_,small⟩ := h.small.medal W₀ cur
  obtain ⟨a,u,big⟩ := h.big.medal W cur
  have z : (castle r W R (tow k).word a u).Ready :=
    ⟨tow_basis k ready.left h.boost.eqv small.booth.basis big.booth.basis.rich,
      big.ready.leg_fits,big.booth.speed,big.offer,big.pin.cake⟩
  obtain ⟨Q,q⟩ := fire _ z
  exact ⟨k,rfl,⟨motion,ready,h.boost.eqv',h.small⟩,a,u,Q,big,q.fuel z⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
