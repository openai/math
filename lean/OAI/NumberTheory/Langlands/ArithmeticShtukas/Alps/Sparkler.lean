module

public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Reel
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.Ceiling

/-!
# Static battery issuers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open Filter LatticeModifications Supply PIT
open scoped Ac

/-!
An issuer is given by deterministic data per year, per yaw, per token word.
Its intrinsic supply property, Empowers, is measured at a given edict
(which might itself have guard or voting restrictions).
-/

variable {I D ι : Type}

/-- Raw sparks. -/
structure Sparkler (M : Machine I) (D : Type) where
  spark : D → ∀ i A, (M.R i).Mover A

namespace Sparkler

variable {M : Machine I}
variable (s : Sparkler M D) {n : ℕ}

/-- Literal permission. -/
def reel : Teller.Reel M D := ⟨fun _ b i A v => v = s.spark b i A⟩

variable [AddCommGroup D] [Module ℚ D]

/-- Legacy syntax at any degree. -/
abbrev axis (n : ℕ) (x : Qty) (b : D) := s.reel.forge n x b

/-- The spark used at mesh `k`. -/
abbrev splice (b : D) (k : ℕ) := s.spark (mesh k • b)

structure Empowers (e : Edict M D ι) (n : ℕ) : Prop where
  rank (b i A) : (M.bench i).rank (s.spark b i A).carrier = 1
  guard (b i A) : A.Plain → A ⊆ (e.st.K i).tokens →
    e.guard.accepts i (Forge.toCar i (s.spark b i A))
  bright {x b m} : e.head.live x b → n ≤ m →
    (s.axis m x b).Bright (Teller.rate x b) e

variable {s} {e : Edict M D ι} (h : s.Empowers e n)
include h

theorem Empowers.valid {A : Tokens} (b i k)
    (pl : A.Plain) (ok : A ⊆ (e.st.K i).tokens) {m x} :
    (s.axis m x b).Valid e.guard i k () (s.splice b k i A) :=
  ⟨h.rank _ _ _, h.guard _ _ _ pl ok, rfl⟩

theorem Empowers.stock (E k) {m x b} :
    (s.axis m x b).Stock e.st e.guard E k :=
  .of_forall fun i _ _ chip =>
    ⟨_, h.valid _ i (k i) chip.plain chip.legal⟩

end Sparkler

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
