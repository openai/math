module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.PhaseDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.CapsDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cube
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Frac
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Cut
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky.Temperature

/-!
F.5. Finite-scale distance bounds and approximate uniqueness
of passing minimizers on a finite band.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky
open Labels Info CAT _root_.Filter Filter
variable {S : World} {α : Type} [Fintype α] {p n : ℕ}


theorem Lower.dist_step (hp : S.k = 2^p) (hn : p ≤ n)
    {x : S.Sky (Labels (window α n))} (hx : x.Lower 0) :
    √(Nat.card α * Real.log S.k) ≤ dist x (S.stepBand .unit (window α n) 0) +
      16 * ∑ i, (x.test (fun a => frac _ a i) + 9) := by
  let D : DigitCut α := ⟨0, fun _ => p, n, fun _ => by simpa⟩
  have hd := D.dist_left (x:=x) (D.left_rings hx rfl (fun _ => hp.ge)) rfl
  simp only [DigitCut.weight, ← Finset.mul_sum, ← mul_assoc, D.bits_eq] at hd
  rw [hp]
  simpa only [D, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc,
    Nat.card_eq_fintype_card, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow,
    show (2:ℝ) * 8 = 16 by norm_num] using hd

theorem Lower.dist_step_ell (hp : S.k = 2^p) (hn : p ≤ n)
    {x : S.Sky (Labels (window (Fin 2) n))} (hx : x.Lower 0) (τ : ℂ) :
    √(Real.log S.k) ≤ dist x (S.stepBand .unit (window (Fin 2) n) 0) +
      16 * (x.test (fun a => frac _ a 0 + τ * frac _ a 1) + 9 * (1 + ‖τ‖)) := by
  let D : DigitCut (Fin 2) := ⟨0, fun i => if i = 0 then p else 0, n, by
    intro; split <;> omega⟩
  rw [hp]
  have h := D.dist_ell hx rfl hp.ge rfl τ
  simpa [D.bits_eq,D, Real.log_pow] using h


private theorem collapse {X : Type*} [MetricSpace X] [CAT0 X]
    {R C ε : ℝ} (hc : 1 ≤ C) (he : 0 < ε)
    (hR : C ≤ R) (hR' : 32*C/ε^2 ≤ R)
    (x y a : X)
    (hx : dist x a ≤ R+C) (hy : dist y a ≤ R+C)
    (hm : R ≤ dist (mix (1/2) x y) a + C) : dist x y ≤ ε*R := by
  have hmid := dist_mix_sq_le in_half a x y
  rw [dist_comm a, dist_comm a, dist_comm a] at hmid
  have hr : 0 ≤ R := by linarith
  have h : dist x y ^ 2 ≤ (32*C)*R := by
    have h1 : dist x a ^ 2 ≤ (R+C)^2 := by gcongr
    have h2 : dist y a ^ 2 ≤ (R+C)^2 := by gcongr
    have h3 : (R-C)^2 ≤ dist (mix (1/2) x y) a ^ 2 := by gcongr; linarith
    linarith [show 0 ≤ C*R by positivity]
  apply le_of_sq_le_sq _ (by positivity)
  exact h.trans ((mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mp hR') hr).trans_eq (by ring))


theorem unique_ell {ε C : ℝ} (he : 0 < ε) (hc : 1 ≤ C) :
    ∃ k₀, ∀ S : World, k₀ ≤ S.k → ∀ p : ℕ, S.k = 2^p → ∀ n ≥ p,
      let b := window (Fin 2) n
      let s := S.stepBand .unit b 0
      ∀ τ : ℂ, ‖τ‖ ≤ C →
      let q := fun a => frac b a 0 + τ * frac b a 1
      ∀ x y : S.Sky (Labels b),
        x.Lower 0 → y.Lower 0 →
        x.test q ≤ C → y.test q ≤ C →
        dist x s ≤ √(Real.log S.k)+C →
        dist y s ≤ √(Real.log S.k)+C →
        dist x y ≤ ε * √(Real.log S.k) := by
  have tend : Tendsto (fun k : ℕ => √(Real.log k)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  let B := 16 * (C + 9 * (1+C))
  obtain ⟨k,hk⟩ := eventually_atTop.mp
    ((tend.eventually (eventually_ge_atTop B)).and
      (tend.eventually (eventually_ge_atTop (32*B/ε^2))))
  refine ⟨k,?_⟩
  intro S h p hp n hn b s τ hτ q x y hx hy tx ty dx dy
  have cb : C ≤ B := by unfold B; linarith
  refine collapse (hc.trans cb) he (hk _ h).1 (hk _ h).2 x y s (by linarith) (by linarith)
    ((Lower.dist_step_ell hp hn (hx.mix hy _) τ).trans (add_le_add le_rfl ?_))
  unfold B
  gcongr
  exact (x.test_mix q y in_half).trans (by linarith)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky
