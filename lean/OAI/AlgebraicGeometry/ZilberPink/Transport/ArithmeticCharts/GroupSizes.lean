module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.ArithmeticCharts.UniformCost
public import OAI.AlgebraicGeometry.ZilberPink.Transport.ArithmeticCharts.LocalCost
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds.FrameOrderProof
import OAI.AlgebraicGeometry.ZilberPink.Availability.ScaleBounds

/-!
ReturnEstimates/high group sizes by Dip (cf. also CompositeHeights.StageHeight for
logs in a different setting). High level levy on log scale.

This uses the chart conditions for transport.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Transport.Transit.Maps

open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds.PuiseuxBounds HodgeBounds.CompositeHeights
open Arith Port
open VolumeComparison.Puiseux

open Nonstandard

open Grid
open scoped Alphabet

private theorem size (L : TensorBand) (j : ℕ) :
    Nat.card (Level L j) ≤ 2 ^ (j * (Fintype.card L.n * Fintype.card L.n)) := by
  rw [← pow_two]
  exact DipFacts.of_prerequisites.card L.n j

open Real in
private theorem price (L : TensorBand) (m : ℕ) (y x : ℝ)
    (len : L.R.len ≤ m * y) (hy : 0 ≤ y) (hx : 1+y ≤ x) :
    log (hcard L) ≤
      (((m+1) * (Fintype.card L.n * Fintype.card L.n) : ℕ) : ℝ) * x := by
  let k := Fintype.card L.n * Fintype.card L.n
  calc
    _ ≤ log ((2 : ℝ) ^ ((L.R.len+1) * k)) := by
      apply log_le_log
      · exact_mod_cast (Nat.card_pos : 0 < hcard L)
      · exact_mod_cast size L (L.R.len+1)
    _ ≤ ((L.R.len+1 : ℕ) : ℝ) * k := by
      rw [log_pow,Nat.cast_mul]
      exact mul_le_of_le_one_right (by positivity)
        (by linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)])
    _ ≤ _ := by
      rw [Nat.cast_mul (m+1),mul_right_comm _ (_ : ℝ) x]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      push_cast
      linarith [mul_le_mul_of_nonneg_left (show y ≤ x by linarith) (Nat.cast_nonneg m)]

private theorem levy_low : ∀ᵂ M, ∀ {S : Scale}, S.Good →
    ∀ {n : ★ ℕ}, Standard n → LocalCostBound S ☆(weight n.factorial) := by
  eventually M =>
  intro S g n h
  -- cf. M.Feather
  have b : Standard ☆(n.factorial) :=
    (‡standard_pow h h).of_le (by transfer; exact Nat.factorial_le_pow _)
  have a := ‡LocalCostBound.tariff g b (show 0 < ☆(n.factorial) by transfer; exact Nat.factorial_pos _)
  rw [show ☆(weight n.factorial) = ☆(weight ⬡(☆(n.factorial))) by transfer; rfl]
  apply a
  have x := X_ONE g
  transfer [x]
  exact (Real.log_le_self (by positivity)).trans (le_mul_of_one_le_right (by positivity) x)

private theorem levels : ∀ᵂ M, ∀ {S : Scale}, S.Good →
    ∀ {L : ★ TensorBand}, Limited ((☆(L.R.len) : ★ ℕ) / S.ρ) →
      Standard ☆(Fintype.card L.n) →
      Standard ☆(lcard L) ∧ LocalCostBound S ☆(weight (hcard L)) := by
  eventually M =>
  intro S g L len h
  refine ⟨(‡standard_pow (standard_ofNat 2) (standard_one.mul (h.mul h))).of_le ?_, ?_⟩
  · transfer; exact size L 1
  obtain ⟨m,c⟩ := len.exists_nat_gt

  have b := ((standard_natCast m).add standard_one).mul (h.mul h)
  rw [show ☆(weight (hcard L)) = ☆(weight ⬡(☆(hcard L))) by transfer; rfl]
  refine ‡LocalCostBound.tariff g b (by transfer; exact Nat.card_pos) ?_
  have p := (div_le_iff₀ g.k.log.pos).mp c.le
  have x := g.log
  have y := g.k.log.nonneg
  transfer [p,x,y]
  exact price L _ _ _ p y x

theorem thrifty : ∀ᵂ M, ∀ {S : Scale}, S.Good →
    ∀ {L : ★ TensorBand}, Limited ((☆(L.R.len) : ★ ℕ) / S.ρ) →
      Standard ☆(Fintype.card L.n) →
      ∀ {d : ★ ℕ} {a : ★ AdelicCost}, Standard d → LocalCostBound S a → LocalCostBound S ☆(dye d L a) := by
  eventually M =>
  intro S g L len h d a ds t
  obtain ⟨low,high⟩ := ‡levels g len h
  have two := standard_ofNat (M := M) 2
  have u := ‡LocalCostBound.add (‡LocalCostBound.nsmul two (‡levy_low g low)) (‡LocalCostBound.nsmul two high)
  have v := ‡LocalCostBound.nsmul (two.add ((standard_ofNat 3).mul (‡standard_reach ds).1)) t
  have w := ‡LocalCostBound.add (‡LocalCostBound.add v (‡LocalCostBound.nsmul low u))
    (‡LocalCostBound.add (‡LocalCostBound.lit g) high)
  exact (fun {r} (hr : LocalCostBound S r) (e : r = ☆(dye d L a)) => e ▸ hr)
    (‡LocalCostBound.nsmul (standard_ofNat 25) w) (by transfer; rfl)

theorem tail : ∀ᵂ M, ∀ {S : Scale}, S.Good →
    ∀ {N : ★ ℕ}, Standard N →
      N * gain S < ☆(lead ⬡(S.k) ⬡(S.b₀)) := by
  eventually M =>
  intro S g N hn
  have p {r : ★ ℝ} (h : Limited r) (nn : 0 ≤ r) :
      Cost S.k (st S.γ) (r * gain S) := by
    simpa using (h.subpower g.k).cost.mul (g.γ.cost_rpow g.k) nn g.k
  have pos : 0 ≤ (N : ★ ℝ) := by transfer; positivity
  rw [show ☆(lead ⬡(S.k) ⬡(S.b₀)) = min (S.k ^ S.b₀) (S.k/4) by transfer; rfl]
  refine lt_min ((p hn.limited pos).lt_rpow g.k g.b₀ g.γb) ?_
  rw [lt_div_iff₀' (by norm_num),←mul_assoc]
  simpa using
    (p ((Limited.ofNat 4).mul hn.limited) (mul_nonneg (by norm_num) pos)).lt_rpow
      g.k Limited.one (by simpa using g.γ_lt)

end OAI.AlgebraicGeometry.ZilberPink.Transport.Transit.Maps
