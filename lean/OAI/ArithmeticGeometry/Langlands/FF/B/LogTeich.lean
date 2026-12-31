module

public import OAI.ArithmeticGeometry.Langlands.FF.B.Basic
public import OAI.RingTheory.Langlands.LogDefs
import OAI.ArithmeticGeometry.Langlands.PadicBanachLog

/-!
# Logarithms of Teichmüller lifts

On elements close to one, the Teichmüller lift is also close to one at
every radius. There is then a convergent logarithm `B.logTeich`, additive
on products, which commutes with maps.
-/

@[expose] public noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.FF.B

open NumberTheory.Langlands RingTheory.Langlands

open Filter Topology

section
variable {S : Type*} [NormedCommRing S] [NormOneClass S] [IsUltrametricDist S]

private lemma int_of_near {x : S} (hx : ‖x - 1‖ < 1) : ‖x‖ ≤ 1 := by
  rw [← sub_add_cancel x 1]
  exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le hx.le (le_of_eq norm_one))

variable (p : ℕ) [Fact p.Prime] [NormPowClass S] [NormedAlgebra ℚ_[p] S]

private lemma near_of_pow {x : S} (hx : ‖x‖ ≤ 1) (n : ℕ)
    (hn : ‖x ^ (p ^ n) - 1‖ < 1) : ‖x - 1‖ < 1 := by
  let a : unitBall S := ⟨x, hx⟩
  obtain ⟨c, hc⟩ := exists_add_pow_prime_pow_eq (Fact.out : p.Prime) (a - 1) 1 n
  let e := (a - 1) * c
  rw [sub_add_cancel, one_pow, mul_one, mul_assoc, ← sub_eq_iff_eq_add, ← sub_eq_iff_eq_add,
    sub_right_comm] at hc
  have E := congrArg (unitBall S).subtype hc
  rw [map_sub, map_sub, map_one, map_pow, map_mul, map_natCast, map_pow, map_sub, map_one] at E
  change x ^ p ^ n - 1 - p * e.val = (x - 1) ^ p ^ n at E
  have he : ‖p * e.val‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] S), ← Algebra.smul_def, norm_smul, Padic.norm_p]
    exact (mul_le_of_le_one_right (inv_pos.mpr (p_pos p)).le e.2).trans_lt
      (inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt))
  have : ‖x ^ p ^ n - 1 - p * e.val‖ < 1 := by
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt hn (by rwa [norm_neg]))
  rw [E, norm_pow_eq] at this
  exact lt_of_not_ge (fun h => this.not_ge (one_le_pow₀ h))

end

variable [Theory] {p : ℕ} [Fact p.Prime]
variable {R : Type} [NormedCommRing R] [NormOneClass R] [NormPowClass R]
  [IsUltrametricDist R] [CharP R p] [PerfectRing R p]
variable {I J : Region}

variable (p I) in
/-- Logarithm on Teichmüller lifts; use for `‖x - 1‖ < 1`. -/
def logTeich (x : R) : B p R I := pLog (teich p I x)

variable {x y : R}

lemma norm_teich_sub_one_lt [I.IsBounded] (hx : ‖x - 1‖ < 1) : ‖teich p I x - 1‖ < 1 := by
  have hxi := int_of_near hx
  have ht : Tendsto (fun n : ℕ => x ^ p ^ n) atTop (𝓝 1) := by
    rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_norm_tendsto_zero]
    simp only [← show ∀ n : ℕ, (x - 1) ^ p ^ n = x ^ p ^ n - 1 from
      fun _ => by rw [sub_pow_char_pow, one_pow], norm_pow_eq]
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hx).comp
      (tendsto_pow_atTop_atTop_of_one_lt (Fact.out : p.Prime).one_lt)
  obtain ⟨n, hn⟩ := ((continuous_teich (p := p) (I := I)).tendsto 1 |>.comp ht |>.eventually
    (Metric.ball_mem_nhds _ one_pos)).exists
  rw [Function.comp_apply, teich_one, teich_pow _ (fun _ => hxi), dist_eq_norm] at hn
  refine near_of_pow p ((norm_le_iff ..).mpr (fun s hs => ?_)) n hn
  rw [gauss_teich hs _ (fun _ => hxi)]
  exact Real.rpow_le_one (norm_nonneg _) hxi (I.pos hs).le

lemma norm_res_circle {s : ℝ} {hs : 0 < s} (h : Region.circle s hs ≤ I) (z : B p R I) :
    ‖res p R h z‖ = gauss s z := by
  rw [norm_circle, gauss_res (by simp)]

lemma gauss_teich_sub_one_lt (hx : ‖x - 1‖ < 1) {s : ℝ} (hs : s ∈ I) :
    gauss s (teich p I x - 1) < 1 := by
  have h : Region.circle s (I.pos hs) ≤ I := Region.circle_le hs
  rw [← norm_res_circle h, map_sub, res_teich x (fun _ => int_of_near hx), map_one]
  exact norm_teich_sub_one_lt hx

omit [Theory] in
private lemma logTerm_decay (p : ℕ) [Fact p.Prime] {S : Type*} [NormedRing S]
    [NormedAlgebra ℚ_[p] S] [CompleteSpace S] {x : S} (hx : ‖x - 1‖ < 1) :
    Tendsto (fun n => ‖pLogTerm x n‖) cofinite (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mp (summable_pLogTerm p hx).tendsto_cofinite_zero

lemma summable_logTeich (hx : ‖x - 1‖ < 1) : Summable (pLogTerm (teich p I x)) := by
  refine summable_iff.mpr fun s hs => ?_
  have h : Region.circle s (I.pos hs) ≤ I := Region.circle_le hs
  have e (n : ℕ) :
      gauss s (pLogTerm (teich p I x) n) =
      ‖pLogTerm (teich p (.circle s (I.pos hs)) x) n‖ := by
    rw [← norm_res_circle h, map_pLogTerm, res_teich x (fun _ => int_of_near hx)]
    exact isUnit_natCast_of_algebra ℚ_[p] _ (Nat.succ_ne_zero _)
  simp only [e]
  exact logTerm_decay p (norm_teich_sub_one_lt hx)

variable {S : Type} [NormedCommRing S] [NormOneClass S] [NormPowClass S]
  [IsUltrametricDist S] [CharP S p] [PerfectRing S p]

lemma transport_logTeich {c : ℝ} {f : R →+* S} {hf : ∀ a, ‖f a‖ ≤ ‖a‖ ^ c}
    {h : Region.Fits c I J} (hx : ‖x - 1‖ < 1) :
    transport p c f hf h (logTeich p I x) = logTeich p J (f x) := by
  unfold logTeich
  rw [map_pLog_of_summable _ continuous_transport (isUnit_natCast_of_algebra ℚ_[p])
    (summable_logTeich hx), transport_teich x (fun _ => int_of_near hx)]

lemma res_logTeich {h : J ≤ I} (hx : ‖x - 1‖ < 1) :
    res p R h (logTeich p I x) = logTeich p J x :=
  transport_logTeich hx

lemma map_logTeich {f : R →+* S} {hf : ∀ a, ‖f a‖ ≤ ‖a‖} (hx : ‖x - 1‖ < 1) :
    map p I f hf (logTeich p I x) = logTeich p I (f x) :=
  transport_logTeich hx

@[simp] lemma logTeich_one : logTeich p I (1 : R) = 0 := by simp [logTeich]

lemma logTeich_mul (hx : ‖x - 1‖ < 1) (hy : ‖y - 1‖ < 1) :
    logTeich p I (x * y) = logTeich p I x + logTeich p I y := by
  obtain ⟨s, hs⟩ := I.nonempty
  apply res_injective (Region.circle_le hs : Region.circle s (I.pos hs) ≤ I)
  rw [map_add, res_logTeich (Sen.norm_mul_sub_one_lt_one hx hy), res_logTeich hx,
    res_logTeich hy]
  unfold logTeich
  rw [teich_mul x y (fun _ => int_of_near hx) (fun _ => int_of_near hy)]
  exact pLog_mul p (norm_teich_sub_one_lt hx) (norm_teich_sub_one_lt hy)

lemma logTeich_pow (hx : ‖x - 1‖ < 1) (n : ℕ) :
    logTeich p I (x ^ n) = n * logTeich p I x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, logTeich_mul (Sen.norm_pow_sub_one_lt_one hx _) hx, ih, Nat.cast_succ,
      add_mul, one_mul]

lemma continuousAt_logTeich (hx : ‖x - 1‖ < 1) :
    ContinuousAt (logTeich p I) x := by
  refine (tendsto_iff _).mpr fun s hs => ?_
  let J := Region.circle s (I.pos hs)
  have h : J ≤ I := Region.circle_le hs
  have hJ : ContinuousAt (logTeich p J) x :=
    (continuousAt_pLog p (norm_teich_sub_one_lt hx)).comp continuous_teich.continuousAt
  refine ((tendsto_iff _).mp hJ s (by simp [J])).congr' ?_
  have : ∀ᶠ y in 𝓝 x, ‖y - 1‖ < 1 :=
    (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).mem_nhds hx
  filter_upwards [this] with y hy
  rw [← gauss_res (h := h) (by simp [J]) (logTeich p I y - _), map_sub,
    res_logTeich hx, res_logTeich hy]

private lemma logTeich_frob_zpow (hx : ‖x - 1‖ < 1) (n : ℤ) :
    logTeich p I ((frobeniusEquiv R p ^ n) x) =
      ((p : ℚ_[p]) ^ n) • logTeich p I x := by
  let y (i : ℤ) := logTeich p I ((frobeniusEquiv R p ^ i) x)
  have step (i : ℤ) : y (i+1) = (p : ℚ_[p]) • y i := by
    unfold y
    rw [add_comm, zpow_add, zpow_one, RingAut.mul_apply, frobeniusEquiv_def,
      logTeich_pow _ p, Algebra.smul_def, map_natCast]
    rw [← map_one (frobeniusEquiv R p ^ i), ← map_sub, norm_frobenius]
    exact Real.rpow_lt_one (norm_nonneg _) hx (zpow_pos (p_pos p) _)
  have hp : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  change y n = _
  induction n using Int.induction_on with
  | zero => simp [y]
  | succ m ih =>
    rw [step, ih, add_comm, zpow_add₀ hp, zpow_one, mul_smul]
  | pred m ih =>
    apply (smul_right_injective _ hp)
    dsimp only
    rw [← step, sub_add_cancel, ih, ← mul_smul, sub_eq_add_neg, add_comm, zpow_add₀ hp,
      zpow_neg_one, mul_inv_cancel_left₀ hp]

lemma phi_logTeich {n : ℤ} {h : Region.Fits ((p : ℝ)^n) I J} (hx : ‖x - 1‖ < 1) :
    phi p R n h (logTeich p I x) = ((p : ℚ_[p]) ^ n) • logTeich p J x :=
  (transport_logTeich hx).trans (logTeich_frob_zpow hx n)

lemma frob_logTeich (hx : ‖x - 1‖ < 1) :
    frob p R (logTeich p .allPlus x) = p * logTeich p .allPlus x := by
  rw [frob_apply, phi_logTeich hx, zpow_one, Algebra.smul_def, map_natCast]

end OAI.ArithmeticGeometry.Langlands.FF.B
