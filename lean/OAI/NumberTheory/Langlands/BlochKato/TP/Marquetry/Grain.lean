module

public import OAI.NumberTheory.Langlands.PlacesRational
public import OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry.Tablet

/-! Calibration of coefficient patch systems. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry

open FIN CMP Studio
open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {R I : Type} [Ring R] {p : ℕ} [Fact p.Prime]
  (T : Tablet K R) (J : Finset ℕ)

def primeHole (p : ℕ) [Fact p.Prime] : Place ℚ :=
  (FinPlace.ratEquiv.symm ⟨p, Fact.out⟩).toPlace

def tuples {M : Ob R} (I : Type) (p : Submodule R M) : Submodule R (I → M) :=
  ⨅ i, p.comap (LinearMap.proj i)

/-- Rectangles roomy for (x) at scale (c) (unit reference widths on J). -/
def Roomy (J : Finset ℕ) (x : ℕ) (c : ℝ) (d : Panel K) : Prop :=
  d.support ⊆ J ∧ (∀ i ∈ J, 0 ≤ Pole.width (d i)) ∧ c ≤ Pole.width (d x)

/-- Calibration of one family of coefficient lattices x (a p-only modification). -/
structure Patch (p : ℕ) [Fact p.Prime] (x : ℕ)
    (g : ∀ n, Lath K I (T.M n)) : Prop where
  mono (n) : Monotone (g n)
  sandwich : ∃ c : ℝ, 0 ≤ c ∧ ∀ (n : ℕ) d,
    let fee := boost K x (primeHole p) (c*n)
    tuples I (T.X n (d - fee)) ≤ g n d ∧ g n d ≤ tuples I (T.X n (d + fee))
  meet (n d i a b) (disj : a ⊓ b = 0) :
    g n (d + Finsupp.single i a) ⊓ g n (d + Finsupp.single i b) ≤ g n d
  red {m n} (le : m ≤ n) (d) (v) : v ∈ g n d → (fun i => T.down le (v i)) ∈ g m d
  lift : ∃ c : ℝ, ∀ {m n} (le : m ≤ n) (d), Roomy J x c d →
    ∀ v ∈ g m d, ∃ w ∈ g n d, ∀ i, T.down le (w i) = v i

structure Seasoned (ρ : AbsGal ℚ → Matrix I I ℤ_[p])
    (V : ∀ n, Veneer K I (T.M n)) : Prop where
  patch (x) (hx : x ∈ J) (l : Layer) : Patch T J p x (fun n => (V n).patch x l)
  step (x) (hx : x ∈ J) {l l'} (s : Step l l') (n d) :
    (V n).patch x l d ≤ (V n).patch x l' d
  glass (x) (hx : x ∈ J) (n d) :
    (V n).patch x .glass d = tuples I (T.X n d)
  color (n σ i j) :
    PadicInt.toZModPow n (ρ σ i j) = ((V n).table ((V n).field.proj σ) i j : ZMod (p^n))


end OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry
