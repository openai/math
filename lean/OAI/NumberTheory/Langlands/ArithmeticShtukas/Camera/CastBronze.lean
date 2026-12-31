module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.Flow
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.Bronze
import OAI.NumberTheory.Langlands.CatClimb

/-! # Raw casting -/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera
open LatticeModifications Emission PIT Supply Probe Galley DG
open Cuisine Tide Anchor UV
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

section

variable {K : Ac.{0}} [Tensor K] {S : Store} {I : Type} {U : UFrame I}
    [Serre.Available.{0}] {x : Brine K S U}
    {T : Theme I} {p : Port x T} {m : T.Records} {L : Layout S}
    {N : Type} [Field N] [NumberField N] {H : FieldSetup N} {ν : Nat.Primes}
    {l : H.Scope ν} {α : H.QuakeShape} {τ : Stereo.Twin} {σ : Strait τ}
    {o : Origin l α}

private lemma metallic {rx ry t fee}
    (h : Bronze p m L o σ rx ry t fee) :
    Metallic p m τ.fy L σ.right.Wide o ry := by
  intro f ok v
  refine ⟨_,(Bear.radio (p.years L) U .direct τ.fy m σ.right.Wide (ry f) v).arrow,
    ?_⟩
  intro q w wide D good sight
  have e : w = (Bear.mat (p.years L) U τ.fy m v q).tag.width :=
    congrArg (· + q.val.tag.width) (zero_add _).symm
  rw [e] at wide ⊢
  obtain ⟨j,sq⟩ := h.silver f ok v good sight q wide.1 wide
  exact ⟨wide.1,j,fun _ => sq⟩

end

public theorem castBronze [RoofLaw] [BrewLaw] [InkLaw] [Rollout.Tools]
    [SealLaw] [PrismLaw] [PricingAPI]
    (complete : ∀ {I : Type} (U : UFrame I) [U.CI] [Serre.Available.{0}]
      (C : I → Ac.{0}) [∀ i, Abel (C i)] [∀ i, Measured (C i)],
      LengthComplete (U.ranked C).cat) : BronzeLaw := by
  constructor
  intro K _ S I U _ _ _ _ x T p m L N _ _ H ν l α τ σ o rx ry t fee Ω q h collar
  let : LengthComplete x.Ws.C := complete U (fun i => (x.salt i).W.C)
  have loft : Climb (len x.Ws.C) (fun _ => True) :=
    U.ranked_climb fun i => (x.salt i).W.C
  exact positive_press loft collar h.valid (h.ripeY _ h.valid) h.sound
    (buoyant h.solo h.sound h.ripeX h.ripeY) h.left h.tx h.right h.ty
    (metallic h) ⟨_,h.price,h.value⟩ h.promo
