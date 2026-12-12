module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Defs

import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Rate
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.API

/-!
# Reindexing, labels and faces

These comparisons can be made directly on sectors. We include the
degenerate case of finite arrays (no degree legs).
-/

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

open OAI.NumberTheory.Transcendence.Tensor

/-- Equivalence on words induced by an additive equivalence. -/
def Word.congr {D D' : Type*} [AddCommMonoid D] [AddCommMonoid D']
    (g : D ≃+ D') (n : ℕ) (d : D) : Word n d ≃ Word n (g d) where
  toFun w := ⟨fun i => g (w i), by rw [← map_sum, w.sum_eq]⟩
  invFun w := ⟨fun i => g.symm (w i), by rw [← map_sum, w.sum_eq, g.symm_apply_apply]⟩
  left_inv _ := Word.ext fun _ => g.symm_apply_apply _
  right_inv _ := Word.ext fun _ => g.apply_symm_apply _

variable {K L X I L' Y J : Type} [Field K] [Finite X] [Finite I] [Finite Y] [Finite J]
    [Finite L] [Finite L'] {v : AbsoluteValue K ℝ} (p : PlanePrice v)
    (a : Graded K L X I) (b : Graded K L' Y J)

/-- For comparing different presentations. -/
theorem pressure_eq_of_cost_eq
    (g : Deg X I ≃ Deg Y J)
    (hc : ∀ n d, a.cost p n d = b.cost p n (g d))
    (hs : ∀ d, a.score d = b.score (g d)) :
    a.pressure p = b.pressure p := by
  simp only [pressure, ne_eq, ← a.cost_eq_bot p, ← b.cost_eq_bot p, rate, hc, hs]
  exact iSup_congr fun _ => iSup_congr fun _ => by rw [← g.iSup_comp]

theorem pressure_reindex
    (f : L ≃ L') (g : Deg X I ≃+ Deg Y J)
    (hl : a.label.center = b.label.center.comap f)
    (hg : a.degreeView = b.degreeView.comap g)
    (hcoeff : ∀ l d, a.coeff l d = b.coeff (f l) (g d))
    (hscore : ∀ d, a.score d = b.score (g d)) :
    a.pressure p = b.pressure p := by
  refine pressure_eq_of_cost_eq p a b g.toEquiv (fun n d => ?_) hscore
  refine p.cost_equiv (.prodCongr (.piCongrRight fun _ => f) (Word.congr g n d)) ?_ ?_
  · rw [sectorView, sectorView, hl, hg]
    rfl
  · intro x
    simp only [sector, hcoeff]
    rfl

theorem pressure_label (B : View Plane L) (h : B.center ≤ a.label.center) :
    ({ a with label := B }).pressure p ≤ a.pressure p := by
  exact pressure_le_of_cost_le rfl fun n _ _ =>
    p.cost_mono (View.prod_mono (View.pow_mono h n) le_rfl) _

theorem pressure_face
    (w : Deg X I →+ ℝ) (hw : ∀ l d, a.coeff l d ≠ 0 → 0 ≤ w d) :
    ({ a with coeff := fun l d => if w d = 0 then a.coeff l d else 0 }).pressure p
      ≤ a.pressure p := by
  let b := { a with coeff := fun l d => if w d = 0 then a.coeff l d else 0 }
  refine pressure_le_of_cost_le (a := b) rfl (fun n _ d => ?_)
  have hs : b.sector n d = if w d = 0 then a.sector n d else 0 := by
    funext x
    simp only [sector, b, Finset.prod_ite_zero, ite_apply, Pi.zero_apply]
    by_cases h : ∏ i, a.coeff (x.1 i) (x.2 i) = 0
    · simp [h]
    have := Finset.sum_eq_zero_iff_of_nonneg (fun i hi =>
      hw _ _ (Finset.prod_ne_zero_iff.mp h i hi))
    rw [← map_sum, x.2.sum_eq] at this
    split
    · rename_i h
      rw [ite_eq_left (this.mpr h)]
    · rename_i h
      rw [ite_eq_right (mt this.mp h)]
  rw [cost, cost, hs]
  split
  · exact le_rfl
  · rw [p.cost_zero]
    exact bot_le

theorem cost_finite [Subsingleton (Deg X I)] (n : ℕ) (d : Deg X I) :
    a.cost p n d = n • p.cost a.label.center (fun l => a.coeff l 0) := by
  let : Unique (Word n d) :=
    ⟨⟨⟨fun _ => 0, Subsingleton.elim ..⟩⟩, fun _ => Word.ext fun _ => Subsingleton.elim ..⟩
  rw [← p.cost_tpow]
  refine p.cost_equiv (.prodUnique _ _) ?_ ?_
  · ext s x y
    exact ⟨fun h => ⟨h, fun i => by rw [Subsingleton.elim x.2 y.2]⟩,
      fun h => h.1⟩
  · intro x
    exact Finset.prod_congr rfl fun i _ => congrArg _ (Subsingleton.elim ..)

theorem pressure_finite [Subsingleton (Deg X I)] (h : a.coeff ≠ 0) :
    a.pressure p = ((p.cost a.label.center (fun l => a.coeff l 0)).unbotD 0 : ℝ) := by
  cases hc : p.cost a.label.center (fun l => a.coeff l 0) with
  | bot =>
    have hz := (p.cost_eq_bot_of_separates (View.separates_center _)).mp hc
    exfalso
    apply h
    funext l d
    rw [Subsingleton.elim d 0]
    exact congrFun hz l
  | coe x =>
    rw [WithBot.unbotD_coe]
    apply le_antisymm
    · refine pressure_le _ fun n hn d _ => ?_
      rw [Subsingleton.elim d 0, rate, cost_finite, hc, ← WithBot.coe_nsmul,
        WithBot.unbotD_coe, nsmul_eq_mul, map_zero, add_zero, mul_div_cancel_left₀]
      exact_mod_cast hn.ne'
    · apply a.le_pressure p Nat.zero_lt_one (d := 0)
      simp [cost_finite, hc]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
