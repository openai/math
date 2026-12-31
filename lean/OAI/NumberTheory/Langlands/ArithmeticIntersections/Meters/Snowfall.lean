module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Lantern
public import OAI.NumberTheory.Langlands.LMS.GaussMix
public import OAI.NumberTheory.Langlands.LMS.Centered
public import OAI.Geometry.Langlands.RelativeDisplacement
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Epoch.Wind

/-!
# Whiteness and Gaussian pairs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Geometry.Langlands

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Measurements ProbabilityTheory Epoch
open scoped SG

lemma White.both_tame
    {p : ℕ} [Fact p.Prime] {N : Type} {r : Epoch p N}
    {D : Type} [Finite D] {s} {x y} (h : White (D := D) r s x y) :
    r.Tame norming x ∧ r.Tame norming y := by
  induction h with
  | same h => exact ⟨h,h⟩
  | belt _ _ _ _ hx hy => exact ⟨.belt _ _ hx, .belt _ _ hy⟩
  | pair _ _ i k => exact ⟨i.1.pair k.1, i.2.pair k.2⟩

variable {p : Nat.Primes} {j : Lantern p}

lemma Lantern.Shines.center (w : j.Shines)
    (s : Bank j.n) {x : j.ear.r.Clip s.flat} (hx : j.ear.r.Tame norming x) :
    j.S.Centered (j.w.mark j.k s x) := by
  let := w.pure
  exact LMS.Pure.centered _ (w.scans.rank _ hx)

lemma Lantern.Shines.snow (w : j.Shines)
    {s : Bank j.n} {x y : j.ear.r.Clip s.flat} (h : White j.ear.r s x y) :
    Snow (j.w.mark j.k s x) (j.w.mark j.k s y) := by
  unfold Snow
  induction h with
  | same _ => simp [displacement_self]
  | belt B A x y hx hy h =>
    choose v h1 h2 using h
    exact w.scans.gauss B A hx hy h1 h2

  | pair f g i k =>
    obtain ⟨f1,f2⟩ := f.both_tame
    obtain ⟨g1,g2⟩ := g.both_tame
    rw [← w.scans.prod _ _ f1 g1, ← w.scans.prod _ _ f2 g2, LMS.displ_act,
      w.conv, i, k, gaussianReal_conv_gaussianReal, add_zero,
      LMS.dist_act, (w.center _ f1).dist_mul_sq_left (w.center _ f2),
      Real.toNNReal_add (sq_nonneg _) (sq_nonneg _)]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
