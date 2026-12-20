module
public import OAI.NumberTheory.HeckeWeil.Flats.Stamp.Engine

/-!
# Gate count scale
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Stamp

open scoped Classical

namespace Market

variable (M : Market)

/-- Common cost denominator. -/
def denom : ℕ := ∏ a, (M.cost a).den

lemma denom_pos : 0 < M.denom := Finset.prod_pos fun _ _ => Rat.den_pos _

/-- Charge integer per bit. -/
def coin (a : M.A) : ℤ :=
  ↑(M.denom / (M.cost a).den) * (M.cost a).num

lemma coin_eq (a) : (M.coin a : ℝ) = M.denom * (M.cost a : ℝ) := by
  have dvd : (M.cost a).den ∣ M.denom :=
    Finset.dvd_prod_of_mem _ (Finset.mem_univ a)
  unfold coin
  rw [Int.cast_mul, Int.cast_natCast, show ((M.cost a).num : ℝ) = (M.cost a : ℝ) * (M.cost a).den by
    exact_mod_cast (Rat.mul_den_eq_num _).symm, mul_comm (M.cost a : ℝ),
    ← mul_assoc, ← Nat.cast_mul, Nat.div_mul_cancel dvd]

end Market

namespace Job

variable (J : Job)

/-- Core scale. -/
def base := 2 ^ shield 520 + J.s + Nat.card J.D + Nat.card J.M.A + J.N + J.M.denom +
  ∑ a, (J.M.coin a).natAbs

lemma base_large : J.base ≥ 2 ^ shield 520 := by unfold base; oom

/-- Scale covering truth table costs. -/
def fuel := 2 ^ (J.base ^ 6)

lemma base_fuel : J.base ≤ J.fuel := by
  have h := J.base_large
  exact le_trans (show J.base ≤ J.base ^ 6 by oom) (Nat.lt_two_pow_self.le)

lemma fuel_large : J.fuel ≥ 2 ^ shield 520 := J.base_large.trans J.base_fuel

end Job

namespace Engine

variable (E : Engine)

/-- Linear factor in gate budget. -/
def X := E.toJob.fuel * (1 + E.w + E.b)

/-- Logarithmic factor. -/
def Y := max E.toJob.fuel (Nat.clog 2 E.X)

lemma hw : E.w ≤ E.X := by unfold X; oom [Job.fuel_large]
lemma hb : E.b ≤ E.X := by unfold X; oom [Job.fuel_large]

lemma cost_hw : E.X * E.Y ^ 40 ≤ hardware E.w E.b (E.toJob.fuel ^ 100) := by
  unfold Y X
  oom [Job.fuel_large]

lemma higher : E.X ≥ E.Y :=
  max_le (by unfold X; oom) (by oom)

lemma logX : Nat.clog 2 E.X ≤ E.Y := le_max_right ..

lemma power : E.Y ≥ 2 ^ shield 500 := by unfold Y; oom [Job.fuel_large]

lemma cover : E.toJob.base ≤ E.Y := E.toJob.base_fuel.trans (le_max_left ..)

lemma bases : E.s ≤ E.toJob.base := by unfold Job.base; oom

lemma baseD : Nat.card E.D ≤ E.toJob.base := by unfold Job.base; oom

lemma baseA : Nat.card E.M.A ≤ E.toJob.base := by unfold Job.base; oom

lemma baseN : E.N ≤ E.toJob.base := by unfold Job.base; oom

lemma basedenom : E.M.denom ≤ E.toJob.base := by unfold Job.base; oom

lemma baseCoin (a) : (E.M.coin a).natAbs ≤ E.toJob.base :=
  (le_qty (fun i => (E.M.coin i).natAbs) a).trans (Nat.le_add_left ..)

lemma cellWidth (i j) : (E.T.req i).width j ≤ E.s :=
  ((E.T.req i).width_le _).trans (E.runs.fits i).mass

lemma mark : E.r.mark ≤ E.w := E.r.mark_le.trans E.mass

lemma oracle {A B : Type} [Bus A] [Finite A] [Finite (Pin A)] [Bus B] [Finite (Pin B)]
    (f : A → B) (hx : width A ≤ E.toJob.base ^ 6) (hy : width B ≤ E.toJob.base ^ 6) :
    Gates f (E.Y ^ 4) := by
  have p : E.toJob.base ^ 6 ≤ E.Y := Nat.lt_two_pow_self.le.trans (le_max_left ..)
  have a : Nat.card A ≤ E.Y :=
    (Bus.card A).trans ((Nat.pow_le_pow_right (by decide) hx).trans (le_max_left ..))
  have x := hx.trans p
  have y := hy.trans p
  exact (Gates.truth f).le (by oom -hyps [x, y, a, power])

end Engine

end OAI.NumberTheory.HeckeWeil.Flats.Stamp
