module
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Box.Coeff

/-!
# Balance of the public coefficients

To give the two-phase certificate:

* To test the first two logs, sum out all second-phase keys.
* To test the other two logs, freeze the first book and its
  supply endpoints. Pay also for possible first-phase exponents,
  within the looser budget allowed here (`boost`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Box
open Stamp
open scoped Classical

-- Large nested data types
set_option synthInstance.maxSize 2048

private lemma scalar {L H m : ℕ} {I : Type} [Fintype I]
    {l h : I → ℕ} {u : I → ℚ}
    (b : Balance L H m l h u)
    (z : ℤ) (s : SignType) (lp : 1 ≤ L) :
    Balance L H (z.natAbs + m) l h (fun i => (2 ^ z * (s : ℚ)) * u i) := by
  apply b.scalar
  · rw [abs_mul, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ z)]
    apply (mul_le_mul_of_nonneg_left (Coeff.sign s).bound (by positivity)).trans
    rw [pow_zero, mul_one, ← zpow_natCast]
    exact pow2_zmono (by omega)
  · apply (Ent.power.mul (Ent.whole (Coeff.sign s).whole)).mono
    have : z.natAbs ≤ L * z.natAbs := by oom
    omega

namespace Data
variable {c : Scale} (g : Data c) (f : Focus c)
variable [PairAPI]
variable (x : g.Input f) (π : Perm f)

private lemma first (matchP : g.Matches f x π) :
    Balance (L1 c) (H1 c) (boxGuess f)
      (fun s => s.meter false false) (fun s => s.meter false true)
      (fun s => 2 ^ s.exp.val * g.coeff f s x) := by
  have b := (g.outer f).balance (g.pins₁ f x π) (fun _ => g.sound₁ f)
  have b' := scalar b 0 (check (g.Paired₂ f x)) (by oom)
  rw [zpow_zero, one_mul] at b'
  apply (b'.mono (n := boxGuess f) (by simp only [Int.natAbs_zero]; oom)).transfer
  intro t
  apply (g.coeff_tests f x π matchP
    (fun s => t (s.meter false false) (s.meter false true))).trans
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [← g.integrate, Finset.sum_mul]
  rfl

private lemma freeze (K : g.Book₁ f) :
    Side (L2 c) (H2 c) (f.hop * c.r ^ ⌜10000⌝)
      (fun H => (g.score f K H).meter)
      (g.weighted f x π K) := by
  apply Side.fixed _ (fun j => ∑ i, if j then (K i).hi.val else (K i).lo.val)
    (fun _ => rfl)
  rw [funext (g.weighted_eq f x π K)]
  refine Balance.sum (fun Y => scalar
      ((g.inner f K).balance (g.pins₂ f x π K Y) (fun _ => g.sound₂ f _))
      (exponent K) ((g.outer f).panel (g.pins₁ f x π) K Y) (by oom)) ?_
  oom [Bus.card (g.Rolls f)]

theorem balance :
    Twin c (boxGuess f) Score.meter (fun s => 2 ^ s.exp.val * g.coeff f s x) := by
  by_cases h : Function.Bijective x.1.dst
  · obtain ⟨π, m⟩ := g.has_perm f x h
    refine ⟨first g f x π m, ?_⟩
    apply (Side.sigma (freeze g f x π) (n := boost c * boxGuess f)
      (by oom [Bus.card (g.Book₁ f)])).transfer
    intro t
    rw [Fintype.sum_sigma]
    exact g.coeff_tests f x π m _
  · simp only [g.coeff_bad _ _ h, mul_zero]
    exact Twin.zero

end OAI.NumberTheory.HeckeWeil.Flats.Speed.Box.Data
