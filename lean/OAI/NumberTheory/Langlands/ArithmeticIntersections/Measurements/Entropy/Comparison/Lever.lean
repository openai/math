module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Comparison.Hum
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Market.MarketBasic
import OAI.NumberTheory.Langlands.Mean.Mass

/-!
# Paying the statistical budget

## Amplifier

Measure a score whose price increment is charged at a fraction θ.
Get the corresponding Link for middle patterns with **no added
scores**. The amplified price transfer uses a coarse shield,
not special comparisons.

The fee for Link includes θ times the gap (mean upper bound minus
supporting lower-price bound); it will be moved across the final
inequality.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
namespace Comparison

open PF Meters Filter
open scoped RealInnerProductSpace ENNReal Topology
open Real (exp log)


variable [VerticalSystem] {N X Y : Type} [Nontrivial N] [Finite X] [Finite Y]
  {g : Show} {x : Story} {s : ℕ} {B : Samples N} {a : Apt N}
  {M : PF.Market B} [M.Law]

private lemma score_shield (a : Apt N) (π : X → Y) (u : Y → ℝ) :
    Shield M g.E (B.score 0 π u) (B.score 0 π u) 0 := by
  simpa using Shield.of_compatible (M.compatible_score g.R a 0 π u)

variable [ProfileAPI]

lemma Steer.pay
    {π : ∀ i : x.BoxSlot s, X → (x.box i.1).c.letters}
    {P Q : ℝ → B.Pack X} {key : X → Y} {y : Y → ℝ} {c d : ℝ}
    (h : Steer M g.R P Q key y c) (hs : Shield M g.E (P 1) (Q 1) d)
    {u : Y → ℝ} (hy : g.θ s • u = y)
    {f : ∀ p, B.sample p → ℝ} {k : ℝ}
    (hf : ∀ p ∈ g.E, HasBound (f p))
    (hu : ∀ p ∈ g.E, ∀ i,
      ((Q 1 * B.score 0 key u * requests g x s B a π 1) p i).price ≤ ↑(f p i + k))
    {p : Nat.Primes} {τ : ℝ}
    (hm : 0 < (B.mean p).mass {i | τ ≤ ((P g.z * requests g x s B a π g.z) p i).price}) :
    M.Link g.E P Q (Box.guards g x s B a π) (Box.toll g x s)
      (c + g.θ s *
        ((∑ p ∈ g.E, B.mean p (f p)) - (g.R / g.z)*τ +
          g.R * (k + (d + Box.toll g x s + Box.toll g x s)))) := by
  let U := (∑ p ∈ g.E, B.mean p (f p)) + g.R*k + g.R*(d + Box.toll g x s)
  rw [show (∑ p ∈ g.E, B.mean p (f p)) - (g.R / g.z)*τ +
          g.R * (k + (d + Box.toll g x s + Box.toll g x s)) =
    U - (g.R / g.z)*τ + g.R * Box.toll g x s by unfold U; ring]
  have guard := Box.compatible g x s B a π M
  apply h.link a guard.left _ (g.θ_pos s).le hy
  · have pos {s} (h : 0 < (B.mean p).mass s) : s.Nonempty := by
      by_contra! hn
      simp [hn] at h
    obtain ⟨i,hi⟩ := pos hm
    have hτ : (τ : EReal) ≤ B.price (P g.z * Box.guards g x s B a π g.z) :=
      le_trans hi <| (Probe.price_mono
        (mul_le_mul_right (Box.lower g x s B a π g.zpos p i) _)).trans
          (B.le_price (P g.z * Box.guards g x s B a π g.z) p i)
    rw [(h.left.mul guard.left).homogeneous g.zpos] at hτ
    rw [EReal.coe_mul]
    apply (mul_le_mul_of_nonneg_left hτ
      (EReal.coe_nonneg.mpr (div_pos g.R_pos g.zpos).le)).trans_eq
    rw [← mul_assoc, ← EReal.coe_mul, div_mul_cancel₀ _ g.zpos.ne']
  · have upper := (Shield.of_compatible guard).mono le_rfl (Box.upper g x s B a π)
    have bound := ((hs.mul (score_shield a key u)).mul upper).bound g.nonempty
      (f := fun p i => f p i + k) (fun p hp => (hf p hp).add (.const _)) hu
    simp only [Mean.add, Mean.const, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul, add_zero] at bound
    simpa only [U, Show.R, EReal.coe_natCast] using bound


end Comparison

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
