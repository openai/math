module

public import Mathlib.Topology.Instances.Real.Lemmas
public import OAI.NumberTheory.Langlands.AbelLength
public import OAI.NumberTheory.Langlands.UFrame.NSABasic

/-!
# Raw wire models at finite stage
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script

open Filter
open scoped Ac

/-- Master space with a wire for each context. -/
structure Raw (C : Ac.{0}) [Abel C] (P : Type) where
  Y : C
  w : P → Sb Y

variable {I : Type} {C : I → Ac.{0}} [∀ i, Abel (C i)]
variable [∀ i, Measured (C i)]
variable {P : Type} [SemilatticeInf P]

namespace Raw

/-- Asymptotic meet and volume. -/
structure Sound (U : UFrame I) (v : P → ℝ) (a : ∀ i, Raw (C i) P) : Prop where
  inf (p q : P) : ∀ᶠ i in U.f, (a i).w (p ⊓ q) = (a i).w p ⊓ (a i).w q
  vol (p : P) : Tendsto (fun i => (len (C i)).sb ((a i).w p)) U.f (nhds (v p))

variable {U : UFrame I} {v : P → ℝ} {a : ∀ i, Raw (C i) P}

theorem Sound.mono (h : Sound U v a) {p q : P} (hp : p ≤ q) :
    ∀ᶠ i in U.f, (a i).w p ≤ (a i).w q := by
  filter_upwards [h.inf p q] with i e
  rw [inf_of_le_left hp] at e
  exact e.le.trans inf_le_right

theorem Sound.reindex (h : Sound U v a) {J : Type} {V : UFrame J} (r : V.Reindex U) :
    Sound V v (C := fun j => C (r j)) (fun j => a (r j)) where
  inf p q := r.tendsto.eventually (h.inf p q)
  vol p := (h.vol p).comp r.tendsto

end Raw

end OAI.NumberTheory.Langlands.BlochKato.TP.Script
