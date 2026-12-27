module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Lift.Complete

/-!
# Two-point seed

The rational unit cannot supply a binary wire. This special case
of the flattening-rank obstruction (all we need) follows simply by
pigeonhole with digital restrictions: their flattening has rank
one with tiny integral factors, so for a sparse family there is
a short common null vector. Use the half-scaled target, then after
applying this vector a half integer remains, contradicting even
very modest error bounds.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Lift

open Filter

open BSD.H

def powWire {P : Type} (K : Type) [Field K] (a b : P) (I : Type) [Finite I] (n : ℕ) :
    Ten.Iso (Ten.wire K a b I ^ n) (Ten.wire K a b (Fin n → I)) where
  toEquiv := Equiv.arrowProdEquivProdArrow (Fin n) (fun _ ↦ I) (fun _ ↦ I)
  agrees_iff := by
    intro p i j
    change ((a = p → (fun l ↦ (i l).1) = (fun l ↦ (j l).1)) ∧
      (b = p → (fun l ↦ (i l).2) = (fun l ↦ (j l).2))) ↔
      ∀ l, (a = p → (i l).1 = (j l).1) ∧ (b = p → (i l).2 = (j l).2)
    simp only [funext_iff]
    grind
  val_eq := by
    classical
    intro i
    rw [Ten.wire_val, Ten.pow_val]
    change (if (fun l ↦ (i l).1) = (fun l ↦ (i l).2) then 1 else 0) = _
    simp [Ten.wire_val, funext_iff]
    split
    · rename_i h; simp [h]
    · rename_i h
      obtain ⟨x,h⟩ := not_forall.mp h
      exact (Finset.prod_eq_zero (Finset.mem_univ x) (_root_.ite_eq_right h)).symm

lemma small_rat {I : Type} {r : ℝ} {v : I → ℚ} (h : Small r v) (i : I) :
    |(v i : ℝ)| ≤ r := by
  simpa only [eq_ratCast, ← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]
    using h i (algebraMap ℚ ℂ)

namespace Seed

abbrev W (I : Type) [Finite I] : Ten Bool ℚ := Ten.wire ℚ true false I

variable {I J : Type}

lemma rank_one [Finite I] {v : I × I → ℚ} (h : Term 1 (W I).toBox v) (i₀ : I) :
    ∃ (a : I → ℤ) (b : I → ℚ), (∀ i, |a i| ≤ 1) ∧ ∀ i j, v (i,j) = ↑(a i) * b j := by
  obtain ⟨k,s,hk,rfl⟩ := h
  obtain ⟨f,hf,rfl⟩ := hk.factor
  let c p i j := f p ((Box.unit Bool).coord p ()) ((W I).coord p (i,j))
  choose a ha ea using (fun i ↦ (dig_size (show c true i i₀ ∈ _ from hf ..)))
  refine ⟨a,fun j ↦ s * c false i₀ j, fun i ↦ by exact_mod_cast ha i, fun i j ↦ ?_⟩
  have ct : c true i j = c true i i₀ :=
    by unfold c; apply congrArg; exact (Box.coord_eq.mpr ⟨fun _ ↦ rfl, fun h ↦ by cases h⟩)
  have cf : c false i j = c false i₀ j :=
    by unfold c; apply congrArg; exact (Box.coord_eq.mpr ⟨fun h ↦ (by cases h), fun _ ↦ rfl⟩)
  change s * ∑ᶠ u : Unit, 1 * (Ker.ofFactors f).val u (i,j) = _ * (s * c false i₀ j)
  rw [finsum_eq_sum_of_fintype, Fintype.sum_unique, one_mul,
    Ker.ofFactors_val, Fintype.prod_bool]
  change s * (c true i j * c false i j) = _
  rw [ct,cf,ea,mul_left_comm]

lemma pigeon [Fintype I] [Fintype J] (a : J → I → ℤ) (ha : ∀ j i, |a j i| ≤ 1)
    (hc : (2 * Fintype.card I + 1) ^ Fintype.card J < 2 ^ Fintype.card I) :
    ∃ v : I → ℤ, (∀ i, |v i| ≤ 1) ∧ (∃ i, v i ≠ 0) ∧ ∀ j, ∑ i, v i * a j i = 0 := by
  classical
  let n : ℤ := Fintype.card I
  let f (x : I → Fin 2) (j : J) : Set.Icc (-n) n :=
    ⟨∑ i, (x i : ℤ) * a j i, abs_le.mp <|
      (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum (g := fun _ ↦ 1)
        (fun i _ ↦ by
          rw [abs_mul]
          exact (mul_le_mul (by rw [abs_le]; omega) (ha j i) (abs_nonneg _) (by decide)).trans
            (one_mul (1:ℤ)).le)).trans (by simp [n]))⟩
  obtain ⟨x,y,h,e⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by
    rw [Fintype.card_fun, Fintype.card_Icc, Int.card_Icc,
      show (n+1- -n).toNat = 2 * Fintype.card I + 1 by unfold n; omega]
    simpa)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  refine ⟨fun i ↦ x i - (y i : ℤ), fun i ↦ by rw [abs_le]; dsimp; omega, ⟨i,by dsimp; omega⟩, fun j ↦ ?_⟩
  simp only [sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
  exact congrArg Subtype.val (congrFun e j)

lemma obstruction [Fintype I] [Fintype J] [Nonempty I] (g : J → I × I → ℚ)
    (hg : ∀ j, Term 1 (W I).toBox (g j))
    (hc : (2 * Fintype.card I + 1) ^ Fintype.card J < 2 ^ Fintype.card I)
    {r : ℝ} (hr : (Fintype.card I : ℝ)*r < 1/2) :
    ¬ Torus r (((1/2:ℚ) • (W I).val : I × I → ℚ) - ∑ j, g j) := by
  classical
  rintro ⟨e,he,se⟩
  choose a b ha eq using fun j ↦ rank_one (hg j) Classical.ofNonempty
  obtain ⟨v,hv,⟨i,hi⟩,null⟩ := pigeon a ha hc
  let p : (I × I → ℚ) →+ ℚ :=
    AddMonoidHom.mk' (fun u ↦ ∑ k, (v k : ℚ) * u (k,i)) (by
      intros
      simp [mul_add, Finset.sum_add_distrib])
  have gp j : p (g j) = 0 := by
    have h : ∑ k, (v k : ℚ) * a j k = 0 := by exact_mod_cast null j
    change ∑ k, (v k : ℚ) * g j (k,i) = 0
    simp only [eq, ← mul_assoc, ← Finset.sum_mul, h, zero_mul]
  have wp : p ((1/2:ℚ) • (W I).val) = (v i : ℚ) / 2 := by
    change ∑ k, (v k : ℚ) * (1/2 * (W I).val (k,i)) = _
    simp [W, Ten.wire_val]; ring
  have hp (u : I × I → ℚ) (hu : Whole u) : IsIntegral ℤ (p u) :=
    IsIntegral.sum _ fun _ _ ↦ (isIntegral_intCast (R := ℤ) _).mul (hu _)
  obtain ⟨z,hz⟩ : ∃ z : ℤ, (z:ℚ) = v i / 2 - p e := by
    apply IsIntegrallyClosed.isIntegral_iff.mp
    simpa [-one_div,gp,wp] using hp _ he
  have bd : |(p e : ℝ)| < 1/2 := by
    change |(↑(∑ k, (v k : ℚ) * e (k,i)) : ℝ)| < _
    push_cast
    refine lt_of_le_of_lt ((Finset.abs_sum_le_sum_abs ..).trans ?_) hr
    refine (Finset.sum_le_sum (g := fun _ ↦ 1*r) ?_).trans (by simp)
    intro k _
    rw [abs_mul]
    exact mul_le_mul (by exact_mod_cast hv k) (small_rat se _) (abs_nonneg _) zero_le_one
  have h : |v i - 2*z| < (1:ℤ) := by
    have t := congrArg (fun x : ℚ ↦ (x:ℝ)) hz
    push_cast at t
    exact_mod_cast (show |(v i : ℝ) - 2*z| < 1 by
      rw [abs_lt] at bd ⊢
      constructor <;> linarith)
  rw [abs_lt] at h
  have := abs_le.mp (hv i)
  omega

lemma blocked : ¬ Ten.Supplies 1 (W Bool) := by
  intro h
  obtain ⟨n, hn, hn2, n2⟩ :=
    ((h.2 (3/2) (by norm_num) (1/4) (by norm_num)).and
      (((cheap_id.add (cheap_const 3)).absorb (a := 3/2) (b := 2) (by norm_num) (by norm_num)).and
        (eventually_ge_atTop 2))).exists
  obtain ⟨J, _, g, hc, hg, tor⟩ :=
    (hn n le_rfl).iso (.piOne _ _ (Fin n)) (powWire ..) (1/2)
  let I := Fin n → Bool
  have e : Fintype.card I = 2^n := by simp [I]
  refine obstruction (I := I) g hg ?_ ?_ tor
  · rw [e]
    have h₁ : 2 * 2^n + 1 ≤ (2:ℕ)^(n+2) := by
      rw [pow_add]
      have : 0 < (2:ℕ)^n := by positivity
      omega
    refine (Nat.pow_le_pow_left h₁ _).trans_lt ?_
    rw [← pow_mul]
    refine pow_lt_pow_right₀ (by decide) ?_
    exact_mod_cast ((show (n+2 : ℝ)*Fintype.card J < (n+3)*(3/2)^n from
      (mul_le_mul_of_nonneg_left hc (by positivity)).trans_lt (by gcongr; norm_num)).trans_le hn2)
  · rw [e, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]
    exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) n2).trans_lt (by norm_num)

end Seed

lemma seed : ∃ F : TF Bool ℚ, F.Modular ∧ F.dist true false = 1 := by
  by_contra h
  refine Seed.blocked (complete Ten.one_nz fun F hm hn ↦ (h ⟨F, hm, ?_⟩).elim)
  rw [← TF.width_pair, show ({true,false} : Finset Bool) = full Bool by ext b; cases b <;> simp]
  exact hn.2

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Lift
