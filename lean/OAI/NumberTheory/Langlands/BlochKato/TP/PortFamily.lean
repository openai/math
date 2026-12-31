module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Ports.PadicPack
public import OAI.NumberTheory.Langlands.BlochKato.TP.Bright
public import OAI.NumberTheory.Langlands.BlochKato.TP.Hit

/-!
# Input and output interfaces for doubled packing
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open ArithmeticGeometry.Langlands

open Matrix _root_.NumberField Wind TimeGroup

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
variable {p : ℕ} [Fact p.Prime] {D I : Type} [Fintype D] [DecidableEq D]
variable {E : Type} [Field E] [NumberField E]

namespace Ports

variable {S : Type}
  (σ : S ≃ (E →ₐ[ℚ] QpBar p)) (τ : S ≃ (E →ₐ[ℚ] ℂ))
  (A : S → AbsGal ℚ →* Matrix D D (QpBar p))
  (U : S → K → Matrix D D ℂ)
  (H : HilbRep (TimeGroup K)) (m : S → ℕ)

structure Match (q : Nat.Primes) (n : ℕ) (t : ℕ → 𝓞 E) : Prop where
  arch (j) (y : PlacePt K) : y.rational = (place q).toPlace →
    ∀ z ∈ y.D, scale z = (q.val : ℝ)^j →
      ∀ s, (scale z ^ n * Real.sqrt (scale z)) • (U s z.2).trace = τ s (t j)
  padic (j s) : ((q.val : QpBar p)^j)^n * (A s ((place q).aFrob ^ j)).trace = σ s (t j)

structure Family (bad : Finset Nat.Primes) (r : ℕ) : Prop where
  bright (s) : Bright H (U s) (m s)
  continuous (s) : Continuous (A s)
  integral (g i j) : (fun s => A s g i j) ∈
    closure (Set.range (fun (x : 𝓞 E) s => σ s x))
  pBad : ⟨p, Fact.out⟩ ∈ bad
  unram (q) : q ∉ bad →
    let v := place q
    ∀ g ∈ AbsGal.inertia v.Comp, ∀ s, A s (v.loc.galMap g) = 1
  compat (q) : q ∉ bad → ∀ n ≥ r, ∃ t, Match σ τ A U q n t

variable [Fintype S] [Fintype I] [DecidableEq I]

structure Plate (R : Rotor K p (D × I)) (bad : Finset Nat.Primes) (r : ℕ) : Prop where
  sound : R.Sound
  rate : R.rate = 1/2
  awake : R.Awake
  split : ∃ b : Module.Basis I (QpBar p) (Fin 2 × S → QpBar p),
    ∀ g, (R.P g).map (into p) = Pack.mat b (fun t => A t.2 g)
  pBad : ⟨p, Fact.out⟩ ∈ bad
  unram (q) : q ∉ bad → R.Unram (place q)
  winds (l) : R.Lesser l → ∀ n ≥ r, ∃ W : Wind I, W.Blow (R.twist n) l bad

end Ports

variable (p) in
def CycloGood (q : Nat.Primes) : Prop :=
  (cyclo ℚ p (place q).aFrob : ℤ_[p]) = q.val ∧
  ∀ g ∈ AbsGal.inertia (place q).Comp, cyclo ℚ p ((place q).loc.galMap g) = 1

end OAI.NumberTheory.Langlands.BlochKato.TP
