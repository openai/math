module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Wheel.Walk
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Wheel.Clock

/-! # Choosing an even winding and return geometry -/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Wheel
open _root_.CategoryTheory CategoryTheory Limits P2 P3 P4 SharedCat Haul Log BSD.Bound
open scoped SharedCat.Cut

open Real

variable {α : Type} {b : Budget α}

/-- Raise d, ensuring the outbound mass beats σ, the two heights
at y are comparable and the winding is even. -/
theorem launch (p : PinPrime b.u) {c d : α → ℝ} (hc : Lin b.u c)
    (hd : Lin b.u d) (le : c ≤ d) (σ : ℝ) :
    ∃ a : α → ℝ, Lin b.u a ∧ d ≤ a ∧ ∀ i,
      Even (dilate (p.p i) (c i) (a i)) ∧
      c i + dilate (p.p i) (c i) (a i) * log (p.p i) = a i + log 4 ∧
      σ ≤ exp (a i) * mass (rev Swoop.phi) := by
  let t := log ((|σ|+1) / mass (rev Swoop.phi))
  have area : σ ≤ exp t * mass (rev Swoop.phi) := by
    have m := Swoop.mass_phi
    rw [exp_log (by positivity),div_mul_cancel₀ _ m.ne']
    exact (le_abs_self σ).trans (le_add_of_nonneg_right zero_le_one)
  let r i := max (d i) t
  let f i := log (p.p i)
  let k i := dilate (p.p i) (c i) (r i)
  let n i := k i + k i % 2
  let g i := (n i : ℝ) * f i
  let a i := c i + g i - log 4
  have fp i : 0 < f i := log_pos (by exact_mod_cast (p.p i).property.one_lt)
  have lg : Lin b.u g := by
    have lr : Lin b.u r := hd.max (.const _ t)
    apply ((lin_dilate_log hc lr p.bound).add (lin_log_prime p.bound)).of_le'
    intro i
    change |(n i : ℝ) * f i| ≤ k i * f i + f i
    rw [abs_of_nonneg (mul_nonneg (by positivity) (fp i).le),← add_one_mul]
    apply mul_le_mul_of_nonneg_right _ (fp i).le
    exact_mod_cast (show n i ≤ k i + 1 by unfold n; omega)
  have ra i : r i ≤ a i := by
    have : log 4 + |r i - c i| ≤ g i :=
      (le_dilate _ _ _).trans (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Nat.le_add_right (k i) _)) (fp i).le)
    unfold a
    linarith [le_abs_self (r i - c i)]
  have da i : d i ≤ a i := (le_max_left ..).trans (ra i)
  refine ⟨a, (hc.add lg).sub (.const ..), da, fun i => ?_⟩
  have e : dilate (p.p i) (c i) (a i) = n i := by
    have : log 4 + (a i - c i) = n i * f i := by unfold a g; ring
    rw [dilate,abs_of_nonneg (sub_nonneg.mpr ((le i).trans (da i))),this]
    erw [mul_div_cancel_right₀ _ (fp i).ne',Nat.ceil_natCast]
  rw [e]
  exact ⟨⟨(k i + 1)/2, by unfold n; omega⟩, (sub_add_cancel ..).symm,
    area.trans (mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr ((le_max_right ..).trans (ra i))) Swoop.mass_phi.le)⟩

/-- Instead of c → d, can use c → a in this loop. -/
theorem lift_pass (u : Pass b) (σ : ℝ) :
    ∃ (a : α → ℝ) (la : Lin b.u a) (da : u.d ≤ a)
      (h : ∀ i, u.a.val i / log (u.p.p i) ≤ exp (min (u.c i) (a i)) / 2),
    let f : Loop b Bool :=
      ⟨⟨u.p,u.a,u.c,a,u.lc,la,u.le.trans da,h⟩,false,true,by decide,a,la⟩
    CloseBy f.H f.K ∧ (∀ i, Even (f.pt i).n) ∧
      ∀ i, σ ≤ exp (f.H i) * mass (rev Swoop.phi) := by
  obtain ⟨a,l,da,g⟩ := launch u.p u.lc u.ld u.le σ
  refine ⟨a,l,da,fun i => (u.small i).trans
    (div_le_div_of_nonneg_right (exp_le_exp.mpr (min_le_min le_rfl (da i))) (by norm_num)),
    ⟨log 4,fun i => ?_⟩,fun i => (g i).1,fun i => (g i).2.2⟩
  let k := u.c i + (a i - a i) + dilate (u.p.p i) (u.c i) (a i) * log (u.p.p i)
  change a i ≤ k + log 4 ∧ k ≤ a i + log 4
  dsimp only [k]
  rw [sub_self,add_zero,(g i).2.1]
  exact ⟨by linarith [log_pos (by norm_num : (1:ℝ) < 4)], le_rfl⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Wheel
