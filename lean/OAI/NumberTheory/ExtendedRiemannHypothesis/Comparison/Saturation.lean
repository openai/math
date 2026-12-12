module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Defs
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Read.Cost
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.Aperture
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.DigitIndex

/-!
# Standalone saturation predicate

See Definition "Full digit circuit" (a:full). Here kept independent
of low signals; just specify the view where we count read cost.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Primes NumberField

/-- Standalone saturation of the read of the observable `o` reduced
modulo the digit prime. Use the joint (all lanes) normalized read cost.
We do a **single read in the product group**, sharing the whole vector;
this gives tuples of shares exactly as in separate reads and with
additive baseline. -/
def Saturation {K : Type} [Field K] [NumberField K] {E : Type} [Finite E]
    (Q : DigitPrime K) (J : ColdPrice (ZMod Q.q)) (C : ℕ)
    {sa : ScaleParams} {s : Scale Q.q sa} (d : Digit s) (F : Profile)
    (V : View Plane E) {n : ℕ} (o : Fin n → E → 𝓞 K) : Prop :=
  n * (d.τ * apertureMass * Real.log Q.q - C / d.R) ≤
    J.readCost V (fun e i => Q.res (o i e)) (F.scale d.τ)

lemma Saturation.mono {K : Type} [Field K] [NumberField K] {E : Type} [Finite E]
    {Q : DigitPrime K} {J : ColdPrice (ZMod Q.q)} {C C' : ℕ}
    {sa : ScaleParams} {s : Scale Q.q sa} {d : Digit s} {F : Profile}
    {V : View Plane E} {n : ℕ} {o : Fin n → E → 𝓞 K}
    (h : Saturation Q J C d F V o) (hC : C ≤ C') :
    Saturation Q J C' d F V o := by
  unfold Saturation at *
  have := d.R_pos
  exact le_trans (by gcongr) h

end OAI.NumberTheory.ExtendedRiemannHypothesis
