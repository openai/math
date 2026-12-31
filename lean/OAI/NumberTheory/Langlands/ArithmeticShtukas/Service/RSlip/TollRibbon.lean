module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Rosette
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Shot.DirectMileage
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Slip

/-!
# Ribbon at a visible stationary claim
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Service

open LatticeModifications Supply Emission Lab

variable {F : Type} [Field F] [NumberField F]
    {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
    {I : Type} {U : UFrame I}
    {L : Ac.{0}} [Tensor L]
    [Serre.Available.{0}]
    {R : RGov g K L}

variable {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]
  {k : TFun N L} {m : Seal.Mode}
  {P : Nat.Primes}
  {Q : Service g.setup L P} {r : Q.RHitch R}
  {a : Q.film.Tariff (bareDepot L m)}
  {α : r.Guide} {A : Face} {i : R.Pad U}
  {c : Multiplier} {v : ℝ}
  [U.CI] [BareLaw] [Theme.GrowLaw] [CableKit]
  [DriveLaw N] [CurtainLaw N] [SampleMileage N] [BookLaw]

lemma RSlip.ribbon {t Y} (light : Lights (g := g) P A A Y) (ht : 0 ≤ t)
    (h : R.year.Hum k)
    (good : ∀ w, (Q.film.year w).Hum k)
    (rose : Rosette P Q a k)
    (u : Q.RSlip α a (fun _ => c) A A (fun _ => g.plainLag Q.scope t Y) i v) :
    Q.rClaim r a (fun _ => c) A A (fun _ => g.plainLag Q.scope t Y) i ∈
      (Years.Hum.pad (fun _ => h) m A i).ribbon :=
  u.receipt.shot.ribbon (fun _ => h) (fun _ => good _) u.receipt.pocket
    ((Draw.wide U (fun _ => c)).mono fun _ wide => rose light t _ ht wide)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Service
