module

public import OAI.NumberTheory.EffectiveVojta.Obstruction.TransportCosts
public import OAI.NumberTheory.ABC.Cost.Stack
public import OAI.NumberTheory.ABC.Cost.StackBoundSpec
import OAI.NumberTheory.Transcendence.Tensor.Layout.Basic

/-!
# The helper and target stacks

Same layout as in the earlier many-target obstruction. We use:
* `U`, containing the difference at each helper (target block zero);
* `B`, with just the target difference;
* `C`, with just the target first probe.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.Stage

open OAI.NumberTheory.ABC.Cost OAI.NumberTheory.Transcendence.Tensor

variable {P : ProbeParameters} {T : ℕ} (d : Stage P T)

abbrev MinusN := Fin P.σ.n → d.Minus
abbrev PlusN := Fin P.σ.n → d.Plus
abbrev DN := Fin P.σ.n → d.D

/-- Leg at M: block tag (label; the Unit factor for compatibility
with `Restore.IsStack`), transport row, probe column. -/
abbrev MLeg := Fin P.σ.N × Unit × d.DN × d.Col

/-- Index shape: input mask, transport column, M-leg, output mask, probe row. -/
abbrev Index := StackBound.Shape d.MinusN d.DN d.MLeg d.PlusN d.Row

/-- Input masks at A, transport columns at L, output masks and probe rows at T. -/
def layout : Layout Plane d.Index :=
  StackBound.layout P.σ.scene.A P.σ.scene.L P.σ.scene.M P.σ.scene.T ..

/-- Reference price. -/
def referencePrice : ℝ :=
  StackBound.benchmark P.σ.scene.A P.σ.scene.L P.σ.scene.M P.σ.scene.T
    d.MinusN d.DN d.PlusN d.Row

lemma layout_supp : d.layout.supp ⊆ P.σ.scene.sites := by
  unfold layout StackBound.layout
  repeat' first
  | refine (Layout.supp_prod ..).trans (Set.union_subset ?_ ?_)
  | refine (Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr ?_)
  all_goals simp

/-- A probe contribution per tag. -/
abbrev Blocks := Fin P.σ.N → Matrix d.Row d.Col ℤ

/-- Product of transport coefficients. -/
def coeff (i : Fin P.σ.N) (y x : d.DN) : ℤ :=
  ∏ j, d.R i j (y j) (x j)

/-- Stack transports tensored with their probe blocks, masks copied. -/
def stack (z : d.Blocks) : d.Index → ℤ :=
  fun ((a, x, (i, _, y, c), b), r) =>
    if a = d.minus ∘ x ∧ b = d.plus ∘ y then d.coeff i y x * z i r c else 0

lemma stack_apply (z : d.Blocks) (a x i u y c b r) :
    d.stack z ((a, x, (i, u, y, c), b), r) =
      if a = d.minus ∘ x ∧ b = d.plus ∘ y then d.coeff i y x * z i r c else 0 := rfl

/-- Works for embedding in ℚ or reduction at `p`. -/
lemma cast_stack_apply {k : Type} [CommRing k]
    (z : d.Blocks) (a x i u y c b r) :
    (Int.castRingHom k ∘ d.stack z) ((a, x, (i, u, y, c), b), r) =
      if a = d.minus ∘ x ∧ b = d.plus ∘ y then
        (∏ j, (d.R i j (y j) (x j) : k)) * (z i r c : k)
      else 0 := by
  simp only [Function.comp_apply, stack_apply, Int.coe_castRingHom,
    apply_ite Int.cast, coeff, Int.cast_mul, Int.cast_prod, Int.cast_zero]

/-- Probe difference. -/
def diff : d.Blocks :=
  fun i => d.probe i false - d.probe i true

/-- Differences except at target. -/
def helpers : d.Blocks :=
  fun i => if i = P.star then 0 else d.diff i

/-- Just one block, at target. -/
def spike (z : Matrix d.Row d.Col ℤ) : d.Blocks :=
  fun i => if i = P.star then z else 0

/-- Helper stack. -/
def U : d.Index → ℤ :=
  d.stack d.helpers

/-- Target difference stack. -/
def B : d.Index → ℤ :=
  d.stack (d.spike (d.diff P.star))

/-- Target first probe stack. -/
def C : d.Index → ℤ :=
  d.stack (d.spike (d.probe P.star false))

end OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.Stage
