module

public import OAI.NumberTheory.Langlands.LatticeModifications.Weft
public import OAI.NumberTheory.Langlands.LatticeModifications.MatricesCross
public import OAI.NumberTheory.Langlands.LatticeModifications.Rotation
public import OAI.NumberTheory.Langlands.LatticeModifications.MarkCH.Action
public import OAI.NumberTheory.Langlands.LatticeModifications.MarkedStandard
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.RawTurn
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.Mosaic

/-!
# Interface: turn states on marked chain spaces

The raw `TurnSpaces` use a Tate-normalized rotation and action by
crossing correspondences. Generic success criterion for a system
of such states, including purity and normalization.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic

open AG AG.Space LatticeModifications MarkCH

variable {n : ℕ} [NeZero n] {E : Type}

lemma wordDim_letters (a : List (Letter E)) :
    wordDim (a.map (Letter.toStep n)) = a.length * (n - 1) := by
  induction a with
  | nil => simp
  | cons x xs ih =>
    simp [ih, add_mul, add_comm, Step.dim]

lemma wordDim_turned {d : Lists n E} {θ : Equiv.Perm E}
    (hn : 2 ≤ n) {a : List (Letter E)} (s : TurnConfig d θ a) :
    wordDim (a.map (Letter.toStep n)) = 2 * (d.mosaic hn).dim := by
  rw [← (d.mosaic hn).wordDim_eq]
  change _ = wordDim ((d.low ++ d.high).map _)
  rw [wordDim_letters, wordDim_letters, ← s.word, ← (d.initial θ).word,
    List.length_map, List.length_map, s.perm.length_eq]
  rfl

universe u

variable [Finite E] {θ : Equiv.Perm E} {p : ℕ} [Fact p.Prime] {k : Type}
  {W : Type u} [AddCommGroup W] [Module ℂ W]

section Turns
variable [CommRing k] [ZeroCast k p] [PerfectRing k p]
  [BM (Space k)] [Biv (Space k)] [Good (pt k)]
  [MarkActionLaws p k n E] [Crossing p k n E]
  (ρ : J p k n θ →* Module.End ℂ W)

/-- Marked chains as turn spaces. -/
abbrev markedTurns : TurnSpaces E θ :=
  let r := rawTurn θ p (MarkCH ρ) (transfer ρ) (MarkCH.rotate ρ)
    fun a x y b => act ρ (Corr.cross p k a (x.toStep n) (y.toStep n) b)
  -- Keep the cycle field reducible.
  { cycle := fun a => MarkCH ρ (a.map (Letter.toStep n))
    rotate := r.rotate
    swap := r.swap }

lemma markedTurns_rotate (a x) (z) :
    (markedTurns ρ).rotate a x z =
      tate p (n - 1) • MarkCH.rotate ρ (a.map (Letter.toStep n)) [x.toStep n]
        (transfer ρ (List.map_append ..) z) :=
  rfl

lemma markedTurns_swap (a x y b) (z) :
    (markedTurns ρ).swap a x y b z =
      transfer ρ (List.map_append ..).symm
        (act ρ (Corr.cross p k (a.map (Letter.toStep n)) (x.toStep n)
          (y.toStep n) (b.map (Letter.toStep n))) (transfer ρ (List.map_append ..) z)) :=
  rfl
end Turns

variable [Field k] [ZeroCast k p] [PerfectRing k p]
  [ChowBM k] [Biv (Space k)] [Good (pt k)]
  [MarkActionLaws p k n E] [Crossing p k n E]
  [ChainOrientation p k n E] [TileOrientation p k n E]
  {d : Lists n E} {roots : E → Fin n → ℂˣ}

/-- Desired purity and normalization for a system of turn states. -/
structure Successful (hn : 2 ≤ n) (ρ : J p k n θ →* Module.End ℂ W)
    (φ : W) (t : TurnStates d roots (markedTurns ρ)) : Prop where
  /-- Purity in middle grade. -/
  grade {a : List (Letter E)} (s : TurnConfig d θ a) (v) :
    t.state s v ∈ MarkCH.grade ρ (a.map (Letter.toStep n)) (d.mosaic hn).dim
  /-- State of distinguished vector at the initial configuration: creation cycle. -/
  creation :
    t.state (d.initial θ) t.orbit.z =
      act ρ ((d.mosaic hn).create p k) (std ρ φ)
  /-- Matrix coefficient identity via transposed creation. -/
  tear (v) :
    act ρ (Corr.transpose ((d.mosaic hn).create p k)) (t.state (d.initial θ) v) =
      ((d.mosaic hn).selfScalar * t.orbit.row v) • std ρ φ

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
