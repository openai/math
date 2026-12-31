module

public import OAI.NumberTheory.Langlands.BlochKato.World.Poise
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.Nominal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.PrizeLaw

/-! ## Equivariance and continuity of price corrections -/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.World

open ArithmeticIntersections Packet Mega
open scoped Pointwise

variable {K₀ : Type} [Group K₀] [TopologicalSpace K₀] [GalCompact K₀]
  {C : Reel K₀} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} (W : World C k B E r s)

section tip

variable [LMS.CompletionTheory.{0}] [LMS.JTheory.{0}]
    (p : Nat.Primes)
    (z w : W.Visit p) (X Y : Cut W.mega.space) (K : Finset Key)

@[simp] theorem tip_axis : W.tip p z (Cut.axis K) = 0 := margin_axis ..

@[simp] theorem tip_bot : W.tip p z ⊥ = 0 := margin_bot ..

@[simp] theorem tip_zero : W.tip p 0 X = 0 := W.mega.margin_zero _ X

theorem tip_prod : W.tip p z (X.prod Y) = W.tip p z X + W.tip p z Y := margin_prod ..

@[simp] theorem tip_shift (t : ℝ) : W.tip p (shift z t) X = W.tip p z X :=
  margin_shift _ _ z.pt ..

@[simp] theorem tip_smul (g : Sym) : W.tip p (g • z) (g • X) = W.tip p z X := by
  obtain ⟨u,h⟩ := W.mega.quality.lifts g
  rw [tip, ← h.turn, turn_act]
  exact W.mega.margin_smul (W.spec p) z.pt h X

theorem abs_tip_sub {X : Cut W.mega.space} {K : Finset Key} (h : X ≤ Cut.axis K) :
    |W.tip p z X - W.tip p w X| ≤ √(K.card * X.rk) * dist z w :=
  W.mega.abs_margin_sub _ z.pt w.pt h

theorem continuous_tip : Continuous (fun z => W.tip p z X) :=
  (W.mega.continuous_margin _ X).comp Cell.isometry_pt.continuous

omit [LMS.JTheory] in
theorem supports_chop {z : W.Visit p} {u : Set Wire} (h : Supports u z) (t : ℝ) :
    Supports u (chop 0 z t) := by
  intro g hg
  refine ((Ref.similarity_smul g).chop 0 z t).trans ?_
  rw [h g hg, Ref.smul_zero]

end tip

variable [LMS.CompletionTheory.{0}] [LMS.JTheory.{0}]
    {I : Nat.Primes → Prop} [Fintype (Subtype I)]
    (z w : ∀ p : Subtype I, W.Visit p.1) (X Y : Cut W.mega.space) (K : Finset Key)

@[simp] theorem poise_axis : W.poise z (Cut.axis K) = 0 := by simp [poise]

@[simp] theorem poise_bot : W.poise z ⊥ = 0 := by simp [poise]

@[simp] theorem poise_zero : W.poise (I := I) 0 X = 0 := by simp [poise]

theorem poise_prod : W.poise z (X.prod Y) = W.poise z X + W.poise z Y := by
  simp only [poise, tip_prod, Finset.sum_add_distrib]

@[simp] theorem poise_smul (g : Sym) : W.poise (g • z) (g • X) = W.poise z X := by
  unfold poise
  exact Finset.sum_congr rfl (fun p _ => W.tip_smul _ (z p) X g)

theorem abs_poise_sub {X : Cut W.mega.space} {K : Finset Key} (h : X ≤ Cut.axis K) :
    |W.poise z X - W.poise w X| ≤ √(K.card * X.rk) * (∑ p, dist (z p) (w p)) := by
  rw [poise, poise, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum (fun p _ => ?_))
  exact W.abs_tip_sub _ (z p) (w p) h

theorem continuous_poise : Continuous (fun z => W.poise (I := I) z X) :=
  continuous_finsetSum _ fun p _ => (W.continuous_tip _ X).comp (continuous_apply p)

end OAI.NumberTheory.Langlands.BlochKato.World
