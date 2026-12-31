module

public import OAI.NumberTheory.Langlands.BlochKato.Kit.Valid
public import OAI.NumberTheory.Langlands.BlochKato.Kit.Engine
public import OAI.NumberTheory.Langlands.BlochKato.EngineReplica
public import OAI.NumberTheory.Langlands.BlochKato.EngineSplit
public import OAI.NumberTheory.Langlands.BlochKato.Theater.Defs
import OAI.ArithmeticGeometry.Langlands.Word.Card

/-!
# Theater capacity

Interface from constructors (Workshop and Calibration).
Input: quality, budget, workshop kits. Output: good theater.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato

open Lab EN Section Mark

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G}

def Cart.Fueled {F : Fam B.D} [Scene F] [Gates F] (C : Cart F) : Prop :=
  ∀ {A : Lab finiteKit} (p : Place A),
    dist (C.heat.line p.wires 1) 0 ^ 2 = Real.log (Nat.card A)

/-- Stage from a valid kit, replicated to scale d. -/
inductive Engine.Staged (d : PosReal) : Engine B → Prop
| of {F : Fam B.D} [Scene F] [Gates F] {K : Kit F} (h : K.Valid)
    (speed : K.toCart.Fueled) : Engine.Staged d (K.engine.repl d)

end

namespace Theater

open ArithmeticGeometry.Langlands

/-- Scale schedule, only constrained for positive widths. -/
def Scales (D : Hub) (r : ℝ) (d : ℕ → PosReal) : Prop :=
  ∀ k, 0 < k → (d k : ℝ)^2 * Real.log (Nat.card (D.W k)) = r

class CapacityAPI : Prop where
  good {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
      {C : Reel K} {S : Roll K} {D : Hub} {r : ℝ} {d : ℕ → PosReal}
      (quality : C.Quality D.ℓ) (budget : C.Budget S)
      (hr : 0 < r) (scales : Scales D r d) (R : Theater C S)
      (stage : ∀ k, Engine.Staged (d k) (R k)) :
      R.Good D r ∧ ∀ k, (R k).SplitOK

theorem exists_scales (D : Hub) {r : ℝ} (hr : 0 < r) : ∃ d, Scales D r d := by
  have h (k : ℕ) : ∃ a : PosReal, 0 < k → (a : ℝ)^2 * Real.log (Nat.card (D.W k)) = r := by
    by_cases hk : 0 < k
    · have hl : 0 < Real.log (Nat.card (D.W k)) := by
        apply Real.log_pos
        norm_cast
        rw [Nat.card_eq_fintype_card, Word.card]
        exact one_lt_pow₀ D.ℓ.property.one_lt (mul_pos hk (absDegree_pos _)).ne'
      exact ⟨⟨_, Real.sqrt_pos_of_pos (div_pos hr hl)⟩, fun _ =>
        (congrArg (· * _) (Real.sq_sqrt (div_pos hr hl).le)).trans
          (div_mul_cancel₀ r hl.ne')⟩
    · exact ⟨⟨1,one_pos⟩, fun p => (hk p).elim⟩
  exact Classical.skolem.mp h

end Theater

end OAI.NumberTheory.Langlands.BlochKato
