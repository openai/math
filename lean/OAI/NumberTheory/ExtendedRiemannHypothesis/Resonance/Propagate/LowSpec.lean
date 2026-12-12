module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Circuit
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.TagTest
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Read.Certificates

/-!
# Propagation: low digit interface

For a pulse computing pairs (leading, full) of algebraic integers,
we propose

* `lead o` as digit output;
* `γ * full o` as activation signal.

Here `o` is the paired output as in `Pulse`, and `γ = β_j / α^k`.
We use the full input as low signals; their residues give the initial
residual 'full minus leading term'.
-/

public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

open OAI.NumberTheory.Transcendence.Tensor Primes NumberField

/-- Tag and Peel for low digits, from appropriate low signals.
See the section after (t:prop). -/
structure LowPropagation : Prop where
  /-- Tag: at horizontal momentum one we pass the final tag. -/
  tag {K : Type} [Field K] [NumberField K] {Q : DigitPrime K}
      {sa : ScaleParams} {s : Scale Q.q sa} {p : Params Q.q}
      {E : Type} {V : View Plane E} {n : ℕ}
      {setup : Setup p V n (𝓞 K × 𝓞 K)} {o} :
    Pulse setup o → p.k = s.m → (s.m : ℝ) ^ 100 ≤ p.B →
    ∀ {lows : Fin n → Low Q E},
      (∀ i, (lows i).x = full setup.Y i) →
      (∀ i, (lows i).v = 10 * p.k) →
      (∀ i (r : ℝ), r * p.k ∈ s.L.carrier → r ∈ (lows i).S.carrier) →
      ∀ {k : Type} [Field k] {A : SpectralAlgebra k s.m} (t : TagTest Q s A E), t.Good V lows →
        ∀ (γ : 𝓞 K) i (P : Momentum), P.s = 1 →
          A.Pass s.m (t.eval (fun e => γ * full o i e)) P
  /-- Peel: modulo any digit precision the discrepancy
  `activation − β_j * output` is freely readable. -/
  peel {K : Type} [Field K] [NumberField K] {Q : DigitPrime K} {p : Params Q.q}
      {E : Type} {V : View Plane E} {n : ℕ}
      {setup : Setup p V n (𝓞 K × 𝓞 K)} {o} :
    Pulse setup o →
    ∀ {lows : Fin n → Low Q E},
      (∀ i, (lows i).v = 10 * p.k) →
      (∀ i, ∃ f : ZMod Q.q → 𝓞 K, ∀ e,
        f ((lows i).res e) = full setup.Y i e - Q.α * lead setup.Y i e) →
      ∀ {γ : 𝓞 K} {j}, γ * Q.α ^ p.k = Q.β j →
        ∀ N i, (V.withLows lows).Knows Q.q
          (fun e => Q.red N (γ * full o i e - Q.β j * lead o i e))
          (fun P => max (P 0) 0)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
