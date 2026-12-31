module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.Cross
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.Special
public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Career
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Ready

/-!
# Career appointments

Inputs licensing `Cross` at a common Fare threshold. Same
appointment at the two widths, same masks. Borrow the Era Auditions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf

open LatticeModifications Stereo Supply PIT Anchor Emission Cuisine Cuisine.Tide Filter _root_.Topology
open scoped Ac

variable {F : Type} [Field F] [NumberField F]
  {B : Backdrop} {S : FieldSetup F} {g : Foundry B S} {s : g.Shop}
  {I : Type} {W : I → WireSys B.N} {U : UFrame I}

variable (K : Career s U W)

abbrev Views := ∀ i, (K.studio i).x.a.View

abbrev peer (v : Views K) : Career s U W :=
  ⟨fun i => ⟨(K.studio i).x,v i⟩, K.m, K.f⟩

abbrev pair (v : Views K) : PairYears B.N.op (B.theme S W) :=
  ⟨K.years, fun i => ((peer K v).years i).lamp⟩

def Send (v : Views K) (σ : (pair K v).Slides) : Prop :=
  ∀ᶠ i in U.f, SpecialSend (K.studio i).x (σ i)

variable [Serre.Available.{0}]

abbrev Plan (Z : Type) := Recipe U (K.years.lamp K.m) Z

variable [GenericKit.{0}] [VelocityKit.{0}]

/-- Era-station authority at a single width. -/
structure Warranty {Z : Type} [GeneralizedBooleanAlgebra Z]
    (π : Z → Plaque S) (wide : Qty → Prop)
    (r : Plan K Z) (M : Meeting S W) : Prop where
  primed : ∃ (p : K.years.Buttons), ∃ s, Primed (x := K.years) U p s K.f K.m
  good : ∃ fee, r.Good K.st wide fee
  anchor : ∃ (k : K.Draft), ∃ μ, K.Resonates M wide μ k ∧
    ∀ t : Buoy I B.N.op, t.Valid K.lot → wide t.fare →
      ∀ z, k.k t (π z) = r.k t.fare (t.batch K.lot) z

def CrossLaw : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {B : Backdrop} {S : FieldSetup F} {g : Foundry B S} {s : g.Shop}
    {I : Type} {W : I → WireSys B.N} {U : UFrame I}
    (K : Career s U W) (v : Views K)
    {r : ℝ} {σ : (pair K v).Slides} (h : (pair K v).Regular U r σ),
    Send K v σ →
    ∀ {Z : Type} [GeneralizedBooleanAlgebra Z]
      {π : Z → Plaque S} {wide : Qty → Prop} {M : Meeting S W}
      {d : Plan K Z} {c : Plan (peer K v) Z},
      Warranty K π wide d M →
      Warranty (peer K v) π wide c M →
      Cross h K.m K.f wide c d

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf
