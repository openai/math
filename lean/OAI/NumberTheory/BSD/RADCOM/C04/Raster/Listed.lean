module

public import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Sim
public import OAI.NumberTheory.BSD.RADCOM.C04.Lift.FlagCone
public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.Push

/-!
# Expressions providing specified flags

First diagram uses flags that are `Listed`: ultralimits of expressions built
from fixed generators (the particular expression may vary with a slower
outer index `k`). This facilitates direct use of recognition in one common
trial.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C04.Raster

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Find Filter

variable {E : Curve} {g : ℕ}
variable {X : ℕ → Type 1} [∀ n, Flags (X n)]

/-- Expressions in the fixed generators, allowing modification at finitely
many `n`. -/
inductive Generated (s : ∀ n, Tuner E g (X n)) (W : ℝ) : (∀ n, X n) → Prop
| sim (a : Sim E g) (h : a.Fixed W) : Generated s W (fun n => (s n).sim a)
| digit (p : Nat.Primes) (h : E.PGood p) : Generated s W (fun n => (s n).digit p)
| const (c : ℝ) : Generated s W (fun _ => anchor c)
| dil {x c} : Generated s W x → (0 < c) → Generated s W (fun n => dil c (x n))
| shift {x} : Generated s W x → (c : ℝ) → Generated s W (fun n => shift (x n) c)
| sup {x y} : Generated s W x → Generated s W y → Generated s W (fun n => x n ⊔ y n)
| congr {x y} : Generated s W x → (∀ᶠ n in atTop, x n = y n) → Generated s W y

variable {Ω : Type} {l : Filter Ω}
variable {L : Type 1} [RankLat L]

/-- Flags listed for transfer. -/
def Listed (s : ∀ n, Tuner E g (X n)) (W : ℝ)
    (k n : Ω → ℕ) (c : RankCone l (fun i => Obj (X (n i))) L)
    (y : F L) : Prop :=
  ∃ x : ℕ → ∀ n, X n,
    (∀ j, Generated s W (x j)) ∧
    RankCone.Uniform l (fun i => canonical (x (k i) (n i))) ∧
    c.limF (fun i => canonical (x (k i) (n i))) = y

end OAI.NumberTheory.BSD.RADCOM.C04.Raster
