module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.MarkArena
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Arena.ArenaEigen
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.TurnTheorem
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Seeds
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.DetResult
public import OAI.NumberTheory.Langlands.LatticeModifications.CrossLaws
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.ArenaTurn
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.RealExchange
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.CreatorReal

/-!
# Creators and turn theorem from arena generation

Crossings realize ordinary flip, by the localization formula.
Apply determinant algebra to middle cycles then identify
creation and tearing.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic

open AG AG.Space LatticeModifications Step
open scoped Matrix

universe u
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {A B : Word n E}
  [ChowBM k] [Biv (Space k)]
  [CorrMatrix p k n E] [Crossing p k n E] [CrossingLaws p k n E]

/-- Bare exchange realizes the flip. -/
lemma realizes_bare {x y : Step n E} (hx : x.rank = 1) (hy : y.rank = 1) :
    Realizes (Corr.bare p k x y) (swap [x] [y]) := by
  refine realizes_swap (A := [x]) (B := [y]) (Corr.bare_degree hx hy) ?_
  intro a b i
  erw [Corr.loc_bare hx hy, Corr.swap2_join]

lemma hasSwapSeed [NeZero n] : SwapSeed p k n E :=
  fun _ _ _ _ => ⟨_, realizes_bare rfl rfl⟩

variable [ChainOrientation p k n E] [CorrMatrixLaws p k n E]

/-- Exchange in context. -/
lemma realizes_cross {x y : Step n E} (hx : x.rank = 1) (hy : y.rank = 1) :
    Realizes (Corr.cross p k A x y B) (crossing A x y B) :=
  (realizes_bare hx hy).right.left

variable [NeZero n] [Finite E] {θ : Equiv.Perm E}
  [ChainOrientationLaws p k n E] [PairProper p k n E]
  [TileOrientation p k n E] [InsertionLaws p k n E]
  [Good (pt k)] [MarkActionLaws p k n E] [ChowPointAPI k]
  {W : Type u} [AddCommGroup W] [Module ℂ W] {ρ : J p k n θ →* Module.End ℂ W}

theorem successful_of_generates
    (coord : CoordinateExists) (det : DeterminantStates.{max 1 u}) (hn : 2 ≤ n)
    (hc : ∃ c, (markArena ρ).Compatible c)
    {φ : W} {s} (h : (markArena ρ).Generates (vacuum ρ φ) s)
    {roots} (hs : Diagonal θ s roots) (d : Lists n E) :
    ∃ t : TurnStates d roots (markedTurns ρ), Successful hn ρ φ t := by
  let x : Crossings p k n E :=
    fun a x y b => Corr.cross p k a (x.toStep n) (y.toStep n) b
  have hx : Arena.CrossRealizes x := fun _ _ _ _ => realizes_cross rfl rfl
  obtain ⟨c, hc⟩ := hc
  obtain ⟨q, hq, ha, hb⟩ :=
    creator_identification ((d.mosaic hn).create_insertion p k)
  obtain ⟨t, mid, create, tear⟩ := h.turn coord det hx hc d hq ha hb hs
  refine ⟨t, ?_, create, ?_⟩
  · intro a s v
    have g := mid a s v
    rw [Arena.mid, centerPart_even] at g
    · exact g
    · exact_mod_cast (wordDim_turned hn s).symm
  · intro v; rw [list_selfScalar]; exact tear v

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
