module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Crest
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Grant.WarmGrant

/-!
# Warmth kernel
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Filter Measurements Epoch Real
open scoped Topology

namespace Epoch

variable {p : ℕ} [Fact p.Prime] {N : Type} {r : Epoch p N}
variable {X : ℕ → Type} [∀ s, Finite (X s)]

/-- Two-coordinate grid of clips. -/
structure Glow (r : Epoch p N) (j : ℕ → ℝ)
    (x : ℝ → ℝ → r.Clip X) (a b c : ℝ) : Prop where
  tame {m t} : 0 ≤ m → 0 ≤ t → r.Tame j (x m t)
  law {m t m' t'} : 0 ≤ m → 0 ≤ t → 0 ≤ m' → 0 ≤ t' →
    r.Curve j (x m t) (x m' t') (warmth a b c (m-m') (t-t'))

lemma Glow.scaled {j} {x : ℝ → ℝ → r.Clip X} {a b c}
    (h : r.Glow j x a b c) {z} (hz : 0 ≤ z) :
    r.Glow j (fun m t => x (m*z) (t*z)) (z^2*a) (z^2*b) (z^2*c) where
  tame f g := h.tame (mul_nonneg f hz) (mul_nonneg g hz)
  law f g i k := by
    convert h.law (mul_nonneg f hz) (mul_nonneg g hz)
      (mul_nonneg i hz) (mul_nonneg k hz) using 1
    unfold warmth; ring

abbrev vol (A : Lab finiteKit) := log (Nat.card A)

lemma vol_power (I : Type) [Finite I] (A : Lab finiteKit) :
    vol (Power I A) = Nat.card I * vol A := by
  change log (Nat.card (I → A)) = _
  rw [Nat.card_fun,Nat.cast_pow,log_pow]

open Drawer

variable {J : ℕ} {A : Lab finiteKit}

structure Drawn (r : Epoch p N) (J : ℕ) (A : Lab finiteKit)
    (x : Drawer J → ℝ → ℝ → r.Clip (fun _ => A)) (a b : ℝ) : Prop where
  zero (d m) : x d m 0 = r.heat (reds m d)
  glow (d) : r.Glow (fun _ => 1) (x d)
    (red d ^ 2 * a) (red d ^ 2 * b) (red d ^ 2 * vol A)

variable {x : Drawer J → ℝ → ℝ → r.Clip (fun _ => A)} {a b : ℝ}

lemma Drawn.echo (h : Drawn r J A x a b) (I : Type) [Finite I] :
    Drawn r J (Power I A) (fun d m t => echo I (x d m t)) (Nat.card I * a) (Nat.card I * b) where
  zero d m := by rw [h.zero]; exact echo_heat ..
  glow d := {
    tame := fun f g => ((h.glow d).tame f g).echo I
    law := by
      intro m t m' t' f g i k
      convert ((h.glow d).law f g i k).echo I using 1
      rw [vol_power]
      unfold warmth; ring
  }

structure Swatch (r : Epoch p N) (S : Shelf (Drawer J))
    (x : ℝ → ℝ → r.Clip S.flat) (a b : ℝ) : Prop
    extends Glow r norming x a b (inertia S) where
  zero (m) : x m 0 = r.base m S
  white {m t m' t'} : 0 ≤ m → 0 ≤ t → 0 ≤ m' → 0 ≤ t' →
    White r S (x m t) (x m' t')

lemma Drawn.belt (h : Drawn r J A x a b) {B : Belt (Drawer J)} {w}
    (c : Calibrated B w) :
    r.Swatch (B.register A) (fun m t => belt B A (fun d => x d m t)) (w*a) (w*b) where
  zero m := by simp only [h.zero,belt_heat,base]
  white f g i k := .belt _ _ _ _
    (fun d => (h.glow d).tame f g)
    (fun d => (h.glow d).tame i k)
    (fun d => ⟨_,(h.glow d).law f g i k, by
      convert (h.glow d).law i k f g using 1
      unfold warmth
      ring⟩)
  tame f g := Tame.belt _ _ (fun d => (h.glow d).tame f g)
  law f g i k := by
    convert Curve.belt B A (fun d => (h.glow d).law f g i k) using 1
    rw [c.inertia]
    simp only [← warmth_scale, c.red_sum,vol]

end Epoch

namespace Grant

variable {E : Finset Nat.Primes} {F : Filter ℕ}
variable {S : ChainShelf} {x : Grant S} {n : ℕ} {l : Listener}

lemma runs_of_swatch {a b} (h : l.r.Swatch (S n) (x n l) a b) :
    Runs x n l 0 a where
  zero := h.zero
  tame g f := h.tame (by simpa using f) g
  white g f := by
    rw [← h.zero]; exact h.white (by simpa using f) le_rfl (by simpa using f) g
  travel {m t u} g k f i := by
    simpa [warmth,mul_comm] using
      h.law (m := m) (m' := m) (by simpa using f) g (by simpa using i) k
  hot g f i := by
    simpa [warmth,mul_comm] using
      h.law (by simpa using f) g (by simpa using i) g

def Illum (E : Finset Nat.Primes) (F : Filter ℕ) (x : Grant S) (a b : ℝ) : Prop :=
  ∃ u v : ℕ → ℝ, Tendsto u F (𝓝 a) ∧ Tendsto v F (𝓝 b) ∧
    ∀ᶠ n in F, ∀ l : Listener, l.p ∈ E → l.r.Swatch (S n) (x n l) (u n) (v n)

lemma Illum.sailed {a b} (h : Illum E F x a b) : Sailed E F x a := by
  obtain ⟨_,_,tu,-,e⟩ := h
  exact ⟨0,le_rfl,_,tu,e.mono fun _ f l hl => runs_of_swatch (f l hl)⟩

end Grant
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
