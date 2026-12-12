module

public import OAI.NumberTheory.ABC.Decoder.Decode
public import OAI.NumberTheory.ABC.Decoder.PacketStrong
public import OAI.NumberTheory.ABC.Certificate
public import OAI.NumberTheory.ABC.Polar.Statement

/-!
# Decoder interface

See §6 and the elementary-line interpolation lemma in §7.

For fixed aperture and Witt length, for large `q`, we obtain a strong
system of packets (packet size bounds and interpolation on elementary
lines). It allows robust decoding whenever given a family of probe matrices,
certificates, polarization, and suitable degree and jet-order parameters.
-/

@[expose] public section

namespace OAI.NumberTheory.ABC.Decoder

open OAI.NumberTheory.ABC.Witt Polar Filter

/-- A packet decodes probe matrices admitting polarization of a Witt jet
certificate. The inequality on `radius` ensures enough jet order even
with a small fraction of arbitrary inputs. -/
def Packet.Robust {s p : ℕ} [NeZero s] [Fact p.Prime]
    (P : Packet (G s ℤ) p) (a : ℝ) (q : ℕ) : Prop :=
  ∀ {n : ℕ} {σ L Alt Row Col : Type}
    [Fintype σ] [Fintype Row] [DecidableEq Col]
    {A : Fin n → σ → ℤ}
    {z : L → σ → ℤ} {S : L → Alt → Matrix Row Col (ZMod p)} {first : Alt}
    {D degree radius β : ℝ},
    Polarization A p s D ((s : ℝ) * q * (p : ℝ) ^ (s-1)) →
    (∀ target, HasCert (fun i x => (z i x : W p s (ZMod p))) S first target degree radius) →
    0 ≤ D → degree ≤ D → 0 ≤ β →
    (a + β * (4 * (s : ℝ)^2)) * n * q * (p : ℝ) ^ (s-1) ≤ radius →
    HasDecode β S first P.π
      (fun i j mask => P.F (mask * central s (∑ x, A j x * z i x)))

/-- Strong packet systems with robust decoding exist for `q ≥ s³`. -/
def Spec : Prop :=
  ∀ (s : ℕ) [NeZero s], 2 ≤ s →
    ∀ (a : ℝ), 0 < a → a ≤ 1/4 →
      ∀ q : ℕ, s^3 ≤ q → ∃ P : PacketSys (G s ℤ),
        P.Strong a q ∧ ∀ (p : ℕ) [Fact p.Prime], (P p).Robust a q

end OAI.NumberTheory.ABC.Decoder
