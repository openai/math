module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Origin.Azimuth
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.RubyChart
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Promo
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Radian.Recipe

/-! Chart to unary posed fleet. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.UV

open LatticeModifications PIT Supply Cuisine Emission

open Oasis Anchor Origin

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {a : S.QuakeShape} {I : Type}
  {p : Nat.Primes} {l : S.Scope p}

def poseRuby (z : Origin l a) (v : I → Venue l (fun _ => a)) (j : ℕ) (f : Pose l) : Ruby v j :=
  ⟨z.fleck f j v, f.price⟩

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {E : Costumer K} {s : Script}
  {U : UFrame I}
  {P : Lander.Plate l E s} {x : Well l a U s} {W : I → ℝ} {j : ℕ}

def confetti (z : Origin l a) (c : Chart P x W j) :
    Fleet l U ((P.film.years W).lamp x.m) :=
  fun f => (c (poseRuby z _ j f)).recipe U x.m

end OAI.NumberTheory.Langlands.ArithmeticShtukas.UV
