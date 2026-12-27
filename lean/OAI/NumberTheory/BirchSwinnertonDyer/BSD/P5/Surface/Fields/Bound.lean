module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Surface.Fields.Radical

/-!
# A two-descent bound

For curves $Y^2=X(X-a)(X-b)$ with $a,b$ units and $a-b$ supported at the
(unique) dyadic place with valuation one.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Surface.Fields

open P6.Star.Two NumberField InfinitePlace WithZero

variable {F : Type} [Field F]

/-- A pair of square classes from evaluating $x,x-a$ at an ordinary point
(away from the roots and infinity). -/
@[expose] def Witness (a b : F) (g : Sq F × Sq F) : Prop :=
  ∃ x y : F, y ≠ 0 ∧ y ^ 2 = x * (x - a) * (x - b) ∧ g = (sc x, sc (x - a))

namespace Witness

private lemma pos {a b : ℝ} {g : Sq ℝ × Sq ℝ} (h : Witness a b g)
    (ha : 0 < a) (hb : 0 < b) : Sq.sign g.1 = 0 := by
  obtain ⟨x, y, _, eq, rfl⟩ := h
  rw [Sq.sign_sc, _root_.ite_eq_right]
  intro neg
  exact (sq_nonneg y).not_gt (eq.trans_lt
    (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg neg (by linarith)) (by linarith)))

variable {a b : F} {g : Sq F × Sq F}

private lemma first (h : Witness a b g)
    (v : Valuation F ℤᵐ⁰) (ha : v a = 1) (hb : v b = 1) :
    Sq.parity v g.1 = 0 := by
  obtain ⟨x, y, n, eq, rfl⟩ := h
  exact Sq.parity_triple v ((isSquare_iff_exists_sq _).mpr ⟨y, eq.symm⟩)
    (eq ▸ pow_ne_zero _ n) (by simpa) (by simpa)

private lemma second (h : Witness a b g)
    (v : Valuation F ℤᵐ⁰) (ha : v a = 1) (hd : v (b - a) = 1) :
    Sq.parity v g.2 = 0 := by
  obtain ⟨x, y, n, eq, rfl⟩ := h
  rw [mul_comm x] at eq
  exact Sq.parity_triple v ((isSquare_iff_exists_sq _).mpr ⟨y, eq.symm⟩)
    (eq ▸ pow_ne_zero _ n)
    (by rw [show x - a - x = -a by ring, v.map_neg, ha])
    (by rw [show x - a - (x - b) = b - a by ring, hd])

-- Product a uniformizer ⇒ valuations distinct, one nonpositive.
-- That's the valuation of their sum.
private lemma sum (v : Valuation F ℤᵐ⁰) {m n : F} (h : v (m * n) = exp (-1)) :
    1 ≤ v (m + n) := by
  rw [map_mul] at h
  have nz : v m ≠ 0 ∧ v n ≠ 0 := mul_ne_zero_iff.mp (by rw [h]; simp)
  obtain ⟨u, hu⟩ : ∃ u, exp u = v m := ⟨_, exp_log nz.1⟩
  obtain ⟨w, hw⟩ : ∃ w, exp w = v n := ⟨_, exp_log nz.2⟩
  rw [← hu, ← hw, ← exp_add, exp_inj] at h
  rw [v.map_add_of_distinct_val, ← hu, ← hw, le_max_iff, ← exp_zero, exp_le_exp, exp_le_exp]
  · omega
  · rw [← hu, ← hw, Ne, exp_inj]
    omega

private lemma large {x c u w : F}
    (hu : x - a = c * u ^ 2) (hw : x - b = c * w ^ 2)
    (v : Valuation F ℤᵐ⁰) (two : v 2 < 1)
    (ha : v a = 1) (hd : v (b - a) = exp (-1)) (hc : v c = 1) :
    v (x - a) = v x ∧ 1 ≤ v 4 * v x := by
  have sum : 1 ≤ v (2 * u) := by
    rw [show 2 * u = (u - w) + (u + w) by ring]
    apply sum
    rw [← one_mul (v _), ← hc, ← map_mul]
    convert hd using 2
    linear_combination hw - hu
  have big : 1 < v u := by
    rw [map_mul] at sum
    exact lt_of_not_ge (fun le => two.not_ge (sum.trans (mul_le_of_le_one_right zero_le le)))
  have eq : v x = v (x - a) := by
    have lt : v a < v (x - a) := by
      rw [ha, hu, map_mul, hc, one_mul, map_pow]
      exact one_lt_pow₀ big (by decide)
    simpa using v.map_add_eq_of_lt_left lt
  refine ⟨eq.symm, ?_⟩
  rw [eq, hu, map_mul, hc, one_mul, ← map_mul, show (4 : F) = 2 ^ 2 by ring, ← mul_pow, map_pow]
  exact one_le_pow₀ sum

private lemma dyadic {F : Type} [NontriviallyNormedField F] [LocalFld F]
    {a b : F} {g : Sq F × Sq F} (h : Witness a b g)
    (two : LocalFld.val F 2 < 1) (ha : LocalFld.val F a = 1)
    (hd : LocalFld.val F (b - a) = exp (-1))
    (first : g.1 = 0) (even : Sq.parity (LocalFld.val F) g.2 = 0) : Primary g.2 := by
  obtain ⟨x, y, n, eq, rfl⟩ := h
  change sc x = 0 at first
  have ne := pow_ne_zero 2 n
  rw [eq, mul_ne_zero_iff, mul_ne_zero_iff] at ne
  obtain ⟨⟨nx, na⟩, nb⟩ := ne
  have k : sc (x - a) = sc (x - b) := by
    rw [← Sq.add_eq_zero, ← zero_add (sc (x - a)), ← first, ← sc_mul nx na,
      ← sc_mul (mul_ne_zero nx na) nb, ← eq, sc_sq, first]
  obtain ⟨c, hc, s⟩ := (Sq.parity_eq_zero _ (LocalFld.val_surjective F) _).mp even
  have nc : c ≠ 0 := fun z => one_ne_zero (hc.symm.trans (by rw [z, map_zero]))
  obtain ⟨u, hu⟩ := (sc_eq_iff na nc).mp s.symm
  obtain ⟨w, hw⟩ := (sc_eq_iff nb nc).mp (k.symm.trans s.symm)
  obtain ⟨same, big⟩ := large hu hw _ two ha hd hc
  refine ⟨(x - a) / x, by rw [sc_div na nx, first, add_zero], ?_, ?_⟩
  · rw [map_div₀, same, div_self ((map_ne_zero _).mpr nx)]
  · rw [div_sub_one nx, show x - a - x = -a by ring, map_div₀, Valuation.map_neg, ha]
    exact div_le_of_le_mul₀ zero_le zero_le big

end Witness

variable {K : Type} [Field K] [NumberField K] [Places K]

structure Close (a b : K) : Prop where
  unitA (v : FPlace K) : val v a = 1
  unitB (v : FPlace K) : val v b = 1
  dyadic : ∃! v : FPlace K, (v.p : ℕ) = 2
  uniform (v : FPlace K) : (v.p : ℕ) = 2 → val v (b - a) = exp (-1)
  other (v : FPlace K) : (v.p : ℕ) ≠ 2 → val v (b - a) = 1

lemma close {b : K} {q : ℕ} (h : BadPrimes b q) : Close 1 b where
  unitA _ := map_one _
  unitB := h.unit
  dyadic := h.dyadic
  uniform := h.uniform
  other := h.other

lemma close_sq {b : K} {q : ℕ} (h : BadPrimes b q) : Close b (b ^ 2) :=
  have unit : ∀ v, val v b = 1 := h.unit
  have eq (v) : val v (b ^ 2 - b) = val v (b - 1) := by
    rw [show b ^ 2 - b = b * (b - 1) by ring, map_mul, unit, one_mul]
  { unitA := unit
    unitB v := by rw [map_pow, unit, one_pow]
    dyadic := h.dyadic
    uniform v hv := (eq v).trans (h.uniform v hv)
    other v hv := (eq v).trans (h.other v hv) }

private lemma two (v : FPlace K) : LocalFld.val v.Completion 2 < 1 ↔ (v.p : ℕ) = 2 := by
  rw [LocalFld.val_lt_one, ← map_ofNat (algebraMap ℚ_[v.p] v.Completion),
    norm_algebraMap', ← Nat.cast_ofNat, Padic.norm_natCast_lt_one_iff,
    Nat.prime_dvd_prime_iff_eq v.p.prop Nat.prime_two]

private lemma odd_unit (v : FPlace K) (h : (v.p : ℕ) ≠ 2) : LocalFld.val v.Completion 2 = 1 := by
  have lo := le_of_not_gt ((two v).not.mpr h)
  refine le_antisymm ?_ lo
  rw [← one_add_one_eq_two]
  exact (LocalFld.val _).map_add_le (map_one _).le (map_one _).le

private abbrev FinWitness (a b : K) (g : Sq K × Sq K) (v : FPlace K) :=
  Witness (algebraMap K _ a) (algebraMap K _ b) (Sq.pairMap (algebraMap K v.Completion) g)

variable [IsPrincipalIdealRing (𝓞 K)] {a b : K}

private lemma detect (h : Close a b) (signs : AllSigns K)
    (d : FPlace K) (hd : (d.p : ℕ) = 2) (g : Sq K × Sq K)
    (w : ∀ v, FinWitness a b g v)
    (zero : g.1 = 0) (even : Sq.parity (val d) g.2 = 0) : g = 0 := by
  refine Prod.ext zero (zero_of_primary signs _ (fun v => ?_))
  have ua : LocalFld.val v.Completion (algebraMap K _ a) = 1 := (v.val_algebraMap a).trans (h.unitA v)
  by_cases hv : (v.p : ℕ) = 2
  · have eq : d = v := h.dyadic.unique hd hv
    subst d
    refine (w v).dyadic ((two v).mpr hv) ua ?_ ?_ ?_
    · rw [← map_sub, v.val_algebraMap]
      exact h.uniform v hv
    · rw [Sq.pairMap_apply, zero, map_zero]
    · rw [Sq.pairMap_apply]
      exact (Sq.parity_map _ _ _ v.val_algebraMap _).trans even
  · refine primary_of_odd (odd_unit v hv) _ ((w v).second _ ua ?_)
    rw [← map_sub, v.val_algebraMap]
    exact h.other v hv

lemma boundSel (h : Close a b) (signs : AllSigns K) {ι : Type} [Finite ι]
    (j : ι → K →+* ℝ) (hj : Function.Injective j)
    (ha : ∀ s, 0 < j s a) (hb : ∀ s, 0 < j s b)
    (S : AddSubgroup (Sq K × Sq K))
    (f : ∀ g ∈ S, ∀ v : FPlace K,
      Witness (algebraMap K _ a) (algebraMap K _ b) (Sq.pairMap (algebraMap K v.Completion) g))
    (r : ∀ g ∈ S, ∀ i : K →+* ℝ, Witness (i a) (i b) (Sq.pairMap i g)) :
    Nat.card S * 2 ^ Nat.card ι ≤ 2 ^ (nrRealPlaces K + nrComplexPlaces K) * 2 := by
  let P : S →+ Sq K := (AddMonoidHom.fst _ _).comp S.subtype
  have ker : Nat.card P.ker ≤ 2 := by
    obtain ⟨d, hd, -⟩ := h.dyadic
    let snd : S →+ Sq K := (AddMonoidHom.snd _ _).comp S.subtype
    let test := (Sq.parity (val d)).comp (snd.comp P.ker.subtype)
    have inj : Function.Injective test := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      exact Subtype.ext (Subtype.ext (detect h signs d hd x.1.1 (f _ x.1.2) x.2 hx))
    exact (Nat.card_le_card_of_injective test inj).trans (Nat.card_zmod 2).le
  rw [P.ker.card_eq_card_quotient_mul_card_addSubgroup,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange P).toEquiv, mul_right_comm]
  refine Nat.mul_le_mul (card_units_with_signs signs j hj P.range ?_ ?_) ker
  · rintro _ ⟨x, rfl⟩ v
    rw [← Sq.parity_map _ _ _ v.val_algebraMap]
    exact (f _ x.2 v).first _ ((v.val_algebraMap a).trans (h.unitA v))
      ((v.val_algebraMap b).trans (h.unitB v))
  · rintro _ ⟨x, rfl⟩ s
    exact (r _ x.2 (j s)).pos (ha s) (hb s)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Surface.Fields
