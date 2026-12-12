module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.Norms

/-!
# Depth scales
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

open Transport OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open scoped Matrix.Norms.Elementwise

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
variable {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι}
variable {n : Type} [DecidableEq n] [Fintype n]

open FlagGeneration.GrowthBounds

structure Depth where
  u : ℝ
  one : 1 ≤ u

def Depth.scale (d : Depth) : Scale :=
  ⟨Real.exp d.u, (by linarith [d.one] : 2 ≤ d.u + 1).trans (Real.add_one_le_exp _)⟩

def Depth.jar (d : Depth) (m : ℕ) : ThermalInput := ⟨m,d.scale⟩

def Depth.tall (d : Depth) (t : ℝ) : Depth :=
  ⟨d.u + √t, d.one.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))⟩

lemma Depth.raise {X : Type} [HeightBound X] {x : X} {m s d}
    (h : WithinBound (Depth.jar d m) x s) (t) :
    WithinBound ((d.tall t).jar m) x s :=
  h.rescale _ (Real.exp_le_exp.mpr (le_add_of_nonneg_right (Real.sqrt_nonneg _)))

lemma Depth.pay {m K u} (w : CostControl m K u) {d : Depth} {s x}
    (h : WithinBound (d.jar m) x s) (e : Slot s u := by find_slot) :
    x ≤ Real.exp (K * d.u) := by
  rw [Real.exp_nat_mul]
  exact h.zup.trans (pow_le_pow_right₀ d.scale.one_le (e w))

lemma Depth.tall_t : BoundExists fun s => ∀ m (d : Depth) {t}, 0 ≤ t →
    WithinBound ((d.tall t).jar m) t s := by
  start_ticket; intro m d t ht
  apply (WithinBound.scale.pow (WithinBound.fixed (x := 2))).of_le ht
  exact (Real.sq_sqrt ht).ge.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _)
    ((by linarith [d.one] : √t ≤ d.u + √t + 1).trans (Real.add_one_le_exp _)) 2)

lemma CostControl.lower {m K t} (w : CostControl m K t) (n : ℕ)
    (e : Slot (.const n) t := by find_slot) : n ≤ K := by
  simpa [CostControl,GrowthTerm.eval] using (e w)

lemma deep {s} : Generous fun m K => ∀ {d : Depth} {t},
    K * d.u ≤ t → ∀ {x}, WithinBound ((d.tall t).jar m) x s →
    x < Real.exp (t/2) := by
  start_wallet 2
  intro m K w d t ht x h
  let a := (s.eval m : ℝ)
  have j : WithinBound ⟨m,.two⟩ (s.eval m) s := le_rfl
  have j4 := (WithinBound.fixed (x := (4:ℝ))).mul j.castNat
  have g : 4*a + 1 ≤ K := (j4.add WithinBound.fixed).zpay w
  have p : (4*a)^2 ≤ K := (j4.pow WithinBound.fixed).zpay w
  apply lt_of_le_of_lt h.zup
  change (Real.exp (d.u + √t)) ^ s.eval m < _
  rw [← Real.exp_nat_mul]
  refine Real.exp_lt_exp.mpr ?_
  change a * _ < _
  have du := zero_lt_one.trans_le d.one
  have t0 : 0 ≤ t := (mul_nonneg (Nat.cast_nonneg _) du.le).trans ht
  have hp : 4*a ≤ √t := Real.le_sqrt_of_sq_le
    (p.trans ((le_mul_of_one_le_right (Nat.cast_nonneg _) d.one).trans ht))
  have l := (mul_le_mul_of_nonneg_right hp (Real.sqrt_nonneg t)).trans_eq (Real.mul_self_sqrt t0)
  have m := (mul_lt_mul_of_pos_right
    ((lt_add_one _).trans_le g) du).trans_le ht
  linarith

end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
