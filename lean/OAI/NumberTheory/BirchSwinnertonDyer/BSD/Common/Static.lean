module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Index
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Marks
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Primary
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Determinant
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.B
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEulerDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEuler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Special

/-!
# The strict Selmer index formula and its product over primes

These are the rational expressions **predicted** for the lengths;
matching them to the lengths is separate. We also do variation
in punctures.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open Filter

lemma hasSum_nat_log (n : ℕ) :
    HasSum (fun p : Nat.Primes => padicValNat p n * Real.log (p : ℝ)) (Real.log n) := by
  let f (p : ℕ) := (n.factorization p : ℝ) * Real.log p
  have h : HasSum f (Real.log n) := by
    rw [Real.log_nat_eq_sum_factorization, Finsupp.sum]
    exact hasSum_sum_of_ne_finset_zero fun p hp => by
      rw [Finsupp.notMem_support_iff] at hp
      simp [f, hp]
  have h' : HasSum (fun p : Nat.Primes => f p.val) (Real.log n) :=
    (Subtype.val_injective.hasSum_iff ?_).mpr h
  · exact h'.congr_fun (fun p => by simp [f, Nat.factorization_def _ p.prop])
  · intro p hp
    have : ¬p.Prime := fun h => hp ⟨⟨p, h⟩, rfl⟩
    simp [f, (Nat.factorization_eq_zero_iff n p).mpr (.inl this)]

lemma hasSum_rat_log (r : ℚ) (hr : 0 < r) :
    HasSum (fun p : Nat.Primes => padicValRat p r * Real.log (p : ℝ)) (Real.log (r : ℝ)) := by
  have npx : 0 < r.num := Rat.num_pos.mpr hr
  obtain ⟨m, hm⟩ : ∃ m : ℕ, r.num = m := ⟨r.num.toNat, by omega⟩
  have : 0 < m := by omega
  let n := r.den
  have : 0 < n := r.den_pos
  have e : r = (m : ℚ)/n := by simpa only [hm, Int.cast_natCast] using (Rat.num_div_den r).symm
  rw [e]
  push_cast
  rw [Real.log_div (by positivity) (by positivity)]
  apply ((hasSum_nat_log m).sub (hasSum_nat_log n)).congr_fun
  intro p
  rw [padicValRat.div (by positivity) (by positivity), padicValRat.of_nat, padicValRat.of_nat]
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, sub_mul]

namespace AV
variable (A : AV ℚ) [A.BlochSetup] (S : Finset Nat.Primes) (p q : Nat.Primes)

/-- Predicted global Selmer index (before subtracting local indices), as a rational, omitting Sha. -/
def selBeta : ℚ :=
  A.realComponents /
    ((2 * A.blochMult : ℚ) ^ A.rank * A.torsCount * A.dual.torsCount)

omit [A.BlochSetup] in
lemma sel_arch_ne : A.realComponents ≠ 0 := by
  intro h
  have := A.abs_det_perG
  simp [h, A.det_perG_ne_zero] at this

lemma selBeta_pos : 0 < A.selBeta := by
  have := Nat.pos_of_ne_zero A.sel_arch_ne
  have := A.blochMult_pos
  have := A.torsCount_pos
  have := A.dual.torsCount_pos
  unfold selBeta; positivity

/-- Local Selmer denominator correction. -/
def selLocal : ℚ :=
  A.countFactor p * torCountFactor A.rank p

omit [A.BlochSetup] in
lemma countFactor_pos : 0 < A.countFactor p :=
  (A.hasLocalIndex A.isNeronBasis_basisAb p).pos

omit [A.BlochSetup] in
lemma selLocal_pos : 0 < A.selLocal p :=
  mul_pos (A.countFactor_pos p) (GS.hasLocalIndex_splitTorus p A.rank).pos

def selBase : ℚ :=
  A.selBeta * ∏ q ∈ S, A.selLocal q

lemma selBase_pos : 0 < A.selBase S :=
  mul_pos A.selBeta_pos (Finset.prod_pos fun _ _ => A.selLocal_pos _)

/-- Predicted net index in coefficient `p`. -/
def selIndex : ℤ :=
  padicValNat p (Nat.card (A.ShaPrimary p)) + padicValRat p (A.selBase S)

def selFactor : ℚ := Nat.card A.Sha * A.selBase S

lemma selFactor_pos [Finite A.Sha] : 0 < A.selFactor S :=
  mul_pos (by exact_mod_cast (Nat.card_pos (α := A.Sha))) (A.selBase_pos S)

lemma selIndex_eq [Finite A.Sha] : A.selIndex S p = padicValRat p (A.selFactor S) := by
  have : 0 < Nat.card A.Sha := Nat.card_pos
  rw [selIndex, selFactor, A.card_sha_primary,
    padicValRat.mul (by positivity) (A.selBase_pos S).ne', padicValRat.of_nat]

/-- Inverse central Euler factor with toric powers. -/
def selEuler : ℚ :=
  A.selLocal p / A.tamagawa p

omit [A.BlochSetup] in
lemma selEuler_pos : 0 < A.selEuler p :=
  div_pos (A.selLocal_pos _) (by exact_mod_cast A.tamagawa_pos p)

private abbrev neutralCard :=
  Nat.card ((A.locAV p).special.neutral.pts (LocalRes ℚ_[p]))

private lemma D_zero_aux {ι : Type} [Euler.Base ι] (E : Euler ι) (v : ι) :
    E.D v 0 = (E v).eval 1 := by
  let : Invertible (1 : ℂ) := invertibleOne
  rw [Euler.D, neg_zero, Complex.cpow_zero]
  simpa only [invOf_one, one_pow, mul_one, Polynomial.eval₂_at_apply, Polynomial.eval] using
    Polynomial.eval₂_reverse_mul_pow (.id ℂ) 1 (E v)

lemma D_zero_Gm :
    (GS.Gm ℚ).euler.D p 0 = 1 - (p : ℂ)⁻¹ := by
  rw [D_zero_aux, GS.euler_Gm, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  rfl

omit [A.BlochSetup] in
lemma countFactor_eq :
    (A.countFactor p : ℂ) = A.tamagawa p * A.euler.D p 0 := by
  have ha : A.euler.D p 0 = A.neutralCard p / (p : ℂ) ^ A.dim :=
    (D_zero_aux ..).trans (A.euler_eval_one _)
  have hc : Nat.card ((A.locAV p).special.pts (LocalRes ℚ_[p])) =
      A.tamagawa p * A.neutralCard p :=
    (A.locAV p).card_special
  rw [countFactor,hc,ha]
  push_cast
  rw [mul_div_assoc]

omit [A.BlochSetup] in
lemma selEuler_eq :
    (A.selEuler p : ℂ) = A.euler.D p 0 * (GS.Gm ℚ).euler.D p 0 ^ A.rank := by
  have : (A.tamagawa p : ℂ) ≠ 0 := by exact_mod_cast (A.tamagawa_pos p).ne'
  rw [selEuler,selLocal,torCountFactor,D_zero_Gm]
  push_cast
  rw [countFactor_eq,mul_assoc,mul_div_cancel_left₀ _ this]

omit [A.BlochSetup] in
lemma cast_selEuler :
    (A.selEuler p : ℝ) = ‖A.euler.D p 0‖ * ‖(GS.Gm ℚ).euler.D p 0‖ ^ A.rank := by
  rw [← norm_pow, ← norm_mul, ← selEuler_eq, Complex.norm_ratCast,
    abs_of_pos (by exact_mod_cast A.selEuler_pos p)]

omit [A.BlochSetup] in
lemma selLocal_eq :
    A.selLocal p = A.tamagawa p * A.selEuler p := by
  have : (A.tamagawa p : ℚ) ≠ 0 := by exact_mod_cast (A.tamagawa_pos p).ne'
  unfold selEuler
  field_simp

lemma selBeta_mul_det :
    (Nat.card A.Sha * (A.selBeta : ℝ)) * |A.perG.det| =
      (A.period * A.regulator * Nat.card A.Sha) / (A.torsCount * (A.dual.torsCount : ℝ)) := by
  rw [selBeta]
  push_cast
  have hm : (2 * A.blochMult : ℝ) ^ A.rank ≠ 0 := by
    have := A.blochMult_pos; positivity
  rw [← mul_div_assoc, mul_comm _ (A.realComponents : ℝ), div_mul_eq_mul_div,
    mul_right_comm (A.realComponents : ℝ), component_mul_det,
    mul_assoc _ (A.torsCount : ℝ), mul_comm A.period]
  simp only [mul_assoc]
  exact mul_div_mul_left _ _ hm

omit [A.BlochSetup] in
lemma eventually_off_good :
    ∀ᶠ S : Finset Nat.Primes in atTop, ∀ q ∉ S, A.GoodAt (ratPlace q) := by
  have h : Set.Finite {q | ¬ A.GoodAt (ratPlace q)} := A.eventually_goodAt
  filter_upwards [eventually_ge_atTop h.toFinset] with S hs q hq
  exact by_contra fun hn => hq (hs (h.mem_toFinset.mpr hn))

/-- Exact multiplicative volume formula with punctures. -/
theorem sel_factor_volume_good {S : Finset Nat.Primes} (g : ∀ p ∉ S, A.GoodAt (ratPlace p)) :
    (A.selFactor S : ℝ) * |A.perG.det| =
      A.B * ‖A.euler.DS S 0‖ * ‖(GS.Gm ℚ).euler.DS S 0‖ ^ A.rank := by
  have h : Function.mulSupport A.tamagawa ⊆ (S : Set (FPlace ℚ)) :=
    fun q hn => by_contra fun hq => hn (g _ hq).tamagawa_eq_one
  rw [B, finprod_eq_prod_of_mulSupport_subset _ h, selFactor, selBase, ← mul_assoc]
  simp_rw [selLocal_eq]
  rw [Rat.cast_mul, mul_right_comm _ _ |A.perG.det|, Rat.cast_mul, Rat.cast_natCast, selBeta_mul_det]
  simp only [Rat.cast_prod, Rat.cast_mul, Rat.cast_natCast, cast_selEuler,
    Euler.DS, norm_prod, Nat.cast_prod, Finset.prod_mul_distrib, Finset.prod_pow, mul_assoc]
  rfl

/-- Sum-of-logs form of the volume formula, to combine with
absolute comparison for the marked potential. -/
theorem sel_volume_good [Finite A.Sha] {S : Finset Nat.Primes} (g : ∀ p ∉ S, A.GoodAt (ratPlace p)) :
    HasSum
      (fun p : Nat.Primes => (A.selIndex S p : ℝ) * Real.log (p : ℝ))
      (Real.log (A.B * ‖A.euler.DS S 0‖ * ‖(GS.Gm ℚ).euler.DS S 0‖ ^ A.rank)
        - Real.log |A.perG.det|) := by
  have h := A.sel_factor_volume_good g
  have hf := A.selFactor_pos S
  rw [← h, Real.log_mul (by positivity) (abs_ne_zero.mpr A.det_perG_ne_zero), add_sub_cancel_right]
  simp_rw [selIndex_eq]
  exact hasSum_rat_log _ hf

theorem sel_volume [Finite A.Sha] :
    ∀ᶠ S in atTop, HasSum
      (fun p : Nat.Primes => (A.selIndex S p : ℝ) * Real.log (p : ℝ))
      (Real.log (A.B * ‖A.euler.DS S 0‖ * ‖(GS.Gm ℚ).euler.DS S 0‖ ^ A.rank)
        - Real.log |A.perG.det|) := by
  exact A.eventually_off_good.mono fun _ g => A.sel_volume_good g

lemma selIndex_empty :
    A.selIndex ∅ p = padicValNat p (Nat.card (A.ShaPrimary p)) + padicValRat p A.selBeta := by
  simp [selIndex, selBase]

lemma selIndex_insert (h : q ∉ S) :
    A.selIndex (insert q S) p = A.selIndex S p + padicValRat p (A.selLocal q) := by
  rw [selIndex, selIndex, add_assoc, ← padicValRat.mul (A.selBase_pos S).ne' (A.selLocal_pos q).ne',
    selBase, Finset.prod_insert h, selBase, mul_assoc, mul_comm (A.selLocal q)]

/-- Puncture variation. -/
theorem sel_variation_good {S : Finset Nat.Primes} (g : ∀ p ∉ S, A.GoodAt (ratPlace p)) :
    ∀ q ∉ S, ∀ p,
      A.selIndex (insert q S) p = A.selIndex S p + padicValRat p (A.selEuler q) := by
  intro q hq p
  have : A.tamagawa q = 1 := (g _ hq).tamagawa_eq_one
  rw [selIndex_insert _ _ _ _ hq, selLocal_eq, this, Nat.cast_one, one_mul]

theorem sel_variation :
    ∀ᶠ S in atTop, ∀ q ∉ S, ∀ p,
      A.selIndex (insert q S) p = A.selIndex S p + padicValRat p (A.selEuler q) := by
  exact A.eventually_off_good.mono fun _ g => A.sel_variation_good g

lemma selIndex_sum :
    A.selIndex S p = padicValNat p (Nat.card (A.ShaPrimary p)) + padicValRat p A.selBeta +
      ∑ q ∈ S, padicValRat p (A.selLocal q) := by
  induction S using Finset.induction_on with
  | empty => simp [selIndex_empty]
  | @insert q S h ih =>
    rw [selIndex_insert _ _ _ _ h, ih, Finset.sum_insert h, add_assoc,
      add_comm _ (padicValRat p (A.selLocal q))]

/-- The β-index in the form given by descent. -/
lemma val_selBeta :
    padicValRat p A.selBeta =
      - ((A.rank : ℤ) * padicValNat p 2 + padicValNat p (2 ^ A.rank * A.torsCount))
      + padicValNat p A.G.realComponents
      - padicValNat p (A.blochMult ^ A.rank * A.dual.torsCount) := by
  have := A.blochMult_pos
  have := A.torsCount_pos
  have := A.dual.torsCount_pos
  have := Nat.pos_of_ne_zero A.sel_arch_ne
  rw [selBeta, show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num,
    ← Nat.cast_mul, ← Nat.cast_pow,
    ← Nat.cast_mul, ← Nat.cast_mul,
    padicValRat.div (by positivity) (by positivity), padicValRat.of_nat, padicValRat.of_nat,
    realComponents_G]
  simp (disch := positivity) only [padicValNat.mul, padicValNat.pow, Nat.cast_mul, Nat.cast_add]
  ring

private lemma eventually_val_zero (x : ℚ) (hx : 0 < x) :
    ∀ᶠ p : Nat.Primes in cofinite, padicValRat p x = 0 := by
  have h := (hasSum_rat_log x hx).summable.tendsto_cofinite_zero
  have he : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [Metric.tendsto_nhds.mp h _ he] with p hp
  rw [dist_zero_right, Real.norm_eq_abs, abs_mul] at hp
  by_contra hn
  apply hp.not_ge
  apply (one_mul (Real.log 2)).symm.le.trans
  exact mul_le_mul (by exact_mod_cast Int.one_le_abs hn)
    ((Real.log_le_log (by norm_num) (by exact_mod_cast p.prop.two_le)).trans (le_abs_self _))
    he.le (abs_nonneg _)

lemma finite_selIndex [Finite A.Sha] :
    Function.HasFiniteSupport (A.selIndex S) := by
  change ∀ᶠ p in cofinite, A.selIndex S p = 0
  simp_rw [selIndex_eq]
  exact eventually_val_zero _ (A.selFactor_pos S)

/-- Recover finiteness from primary finiteness and the finite support
of the positive part of the predicted index, for one choice of punctures. -/
lemma finite_of_selIndex (h : ∀ p, Finite (A.ShaPrimary p))
    (h' : ∀ᶠ p in cofinite, A.selIndex S p ≤ 0) : Finite A.Sha := by
  apply A.finite_sha_of_primary h
  filter_upwards [h', eventually_val_zero _ (A.selBase_pos S)] with p hp hq
  rw [selIndex, hq, add_zero] at hp
  omega

end AV
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
