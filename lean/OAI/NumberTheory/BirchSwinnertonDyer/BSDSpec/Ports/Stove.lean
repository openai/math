module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Merlin

/-!
# Rectangles used for arch anchoring

To anchor the arch Laurent band [k,l), k ≤ 0:
start at panel base, raise arch pin at root by -k,
raise away pins on active axes arbitrarily (so can get
as broad as desired). The anchoring requirement applies
to every such increase, once broad enough.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports

open Laurent SAC

variable {S : Finset Nat.Primes} {W : World S} {I : Finset ℝ} {w : Weights}

def Boost (a : Shape I) (v : W.V) (d e : Chart w I) : Prop :=
  d ≤ e ∧ ∃ i ∈ a.face, ∃ u, v ≠ u ∧ ∃ t : ℝ, 0 ≤ t ∧
    Chronicle.Shift d e i (t • W.pin u ⊤)

def Heated (a : Shape I) (v : W.V) (k r : ℝ) (d e : Chart w I) : Prop :=
  (∃ f, d ≤ f ∧ Chronicle.Shift d f a.root ((-k) • W.pin v ⊤) ∧
    Relation.ReflTransGen (Boost a v) f e) ∧
  ∀ i : I, i.val ∈ a.face → r ≤ w.width (e.val i)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports
