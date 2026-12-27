module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Split.Glass.Dirichlet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Orbit.Mass

/-!
# Proof of circular index formula
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Split.Glass

open BSD.Common Orbit NumberField Finset
variable {p : Nat.Primes} {ξ : G p →* ℂˣ} {d : Bool}

private theorem logs (a : G p) :
    logVec (spin p) (arch p) (β p) a =
      ∑ d, ∑ t, (M p d a t : ℝ) * ray p d t := by
  have m : (arch p).mult = 1 :=
    InfinitePlace.mult_isReal ⟨_, IsTotallyReal.isReal _⟩
  rw [logVec, m, Nat.cast_one, one_mul, spin_β, arch_apply, val_βa]
  simp only [map_prod, norm_prod, map_zpow₀, norm_zpow]
  have h d t : ‖qbarComplex (1 - root t)‖ ^ M p d a t ≠ 0 :=
    zpow_ne_zero _ (norm_ne_zero_iff.mpr ((map_ne_zero _).mpr (sub_root_ne p d t)))
  rw [Real.log_prod (fun d _ => prod_ne_zero_iff.mpr (fun t _ => h d t))]
  refine sum_congr rfl fun d _ => ?_
  rw [Real.log_prod (fun t _ => h d t)]
  simp only [Real.log_zpow, ray]

private theorem mode (hc : Color ξ d) (b : Bool) (t : (ZMod (N p b))ˣ) :
    ∑ a, (ξ a : ℂ) * ((M p b a t : ℂ) * ray p b t) =
      (if b = d then 2 else 0) * ((ξ (cap p b t) : ℂ) * ray p b t) := by
  have h := sum_M p b ((Units.coeHom _).comp ξ) t
  simp only [MonoidHom.comp_apply, Units.coeHom_apply] at h
  simp only [← mul_assoc, ← sum_mul]
  rw [h]
  have h' : 1 + (if b then -1 else 1) * (ξ (-1) : ℂ) =
      if b = d then 2 else 0 := by
    unfold Color at hc
    rw [hc]
    cases b <;> cases d <;> norm_num
  rw [h']

theorem coeff_value (hne : ξ ≠ 1) :
    coeff (spin p) (arch p) (β p) ξ = -2 * packet ℚ (ξ.comp (cut p)) 0 := by
  obtain ⟨d, hc⟩ := exists_color ξ
  rw [packet_log hc hne, neg_mul_neg]
  simp only [coeff, logs, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast,
    mul_sum]
  rw [sum_comm, sum_eq_single_of_mem d (mem_univ d)]
  · rw [sum_comm]
    refine sum_congr rfl fun t _ => ?_
    rw [mode hc, _root_.ite_eq_left rfl]
  · intro b _ hbd
    rw [sum_comm]
    refine sum_eq_zero fun t _ => ?_
    rw [mode hc, _root_.ite_eq_right hbd, zero_mul]

private theorem ratio (hne : ξ ≠ 1) :
    ‖coeff (spin p) (arch p) (β p) ξ‖ /
      token ℚ (ξ.comp (project (spin p) (incl p))) = 2 := by
  have pr : project (spin p) (incl p) = cut p := MonoidHom.ext fun g => by
    change (spin p).symm (GalAbs.quotient (incl p) g) = _
    rw [← spin_eq_quotient, MulEquiv.symm_apply_apply]
  rw [coeff_value hne, norm_mul, norm_neg, Complex.norm_ofNat, packet_zero, pr,
    mul_div_cancel_right₀ _ (token_pos _ _).ne']

theorem index_aux (p : Nat.Primes) :
    (aug (u p)).index = 2 ^ (2 * (p.val - 2)) * classNumber (K p) := by
  classical
  have cardG : Fintype.card (G p) = p.val - 2 + 1 := by
    rw [Glass.card]
    have := p.prop.two_le
    omega
  have cardA : Fintype.card (Away (Ch (G p))) = p.val - 2 := by
    unfold Away
    rw [Fintype.card_subtype_compl (· = 1), Fintype.card_subtype_eq, card_Ch, cardG,
      Nat.add_sub_cancel]
  have h := mass (spin p) (incl p) (arch p) ((IsTotallyReal.isReal _).isUnramified ℚ)
    (Units.ne_zero (β p)) (u p) (fun g => by rw [val_u, spin_β])
  rw [torsionOrder, Nat.cast_ofNat, token_rat, mul_one,
    prod_congr (g := fun _ => (2 : ℝ)) rfl (fun ξ _ => ratio ξ.property),
    prod_const, card_univ, cardA, cardG] at h
  apply Nat.cast_injective (R := ℝ)
  apply mul_right_cancel₀ (two_ne_zero' ℝ)
  rw [h, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_succ, two_mul, pow_add]
  ring

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Split.Glass
