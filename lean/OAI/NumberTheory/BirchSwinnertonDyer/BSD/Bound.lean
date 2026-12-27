module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Coeff
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RamificationDistance
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalRam
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldFactor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Frame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Strong
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# Level bounds from wild inertia

For local wild conductors we use residual representations and a bound for
the last upper break. Use an auxiliary Tate prime p = 2 or 3 away from the
residue characteristic q.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

section
/-!
## A ramification bound from the top monomial

For a subgroup H of inertia, evaluate the derivative of the orbit polynomial
of a uniformizer. With the top monomial one bounds the total jump.
-/

open Polynomial Finset WithZero BSD LocalFld IntermediateField Common.Herbrand

namespace BSD.Speed
open scoped LocalNorm

variable (F E : Type*) [NontriviallyNormedField F] [NontriviallyNormedField E]
  [LocalFld F] [LocalFld E] [NormedAlgebra F E] [FiniteDimensional F E] [IsGalois F E]

private lemma no_cancel (H : Subgroup Gal(E/F)) (h : H ≤ localLower F E 0)
    (c : ℕ → E) (hc : ∀ i, c i ∈ fixedField H)
    (π : E) (hπ : val E π = exp (-1))
    {k : ℕ} (hk : k < Nat.card H) :
    val E (c k * π ^ k) ≤ val E (∑ i ∈ range (Nat.card H), c i * π ^ i) := by
  let s := range (Nat.card H)
  let v i := val E (c i * π ^ i)
  have kh : k ∈ s := mem_range.2 hk
  obtain ⟨j,hj,max⟩ := exists_max_image s v ⟨k,kh⟩
  apply (max k kh).trans
  by_cases hz : v j = 0
  · rw [hz]; exact zero_le
  have recovery (i : ℕ) (hi : i ∈ s) (h0 : v i ≠ 0) :
      (-log (v i)) % (Nat.card H : ℤ) = i := by
    unfold v at *
    rw [map_mul] at h0 ⊢
    rw [log_mul (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0), map_pow, hπ, log_pow, log_exp]
    have step := val_algebraMap (fixedField H) E ⟨c i, hc i⟩
    rw [localRam_fixed F E H h] at step
    change val E (c i) = _ at step
    rw [step, log_pow]
    simp only [nsmul_eq_mul, mul_neg_one, neg_add_rev, neg_neg]
    rw [← sub_eq_add_neg, Int.sub_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast mem_range.mp hi)
  apply ge_of_eq
  apply Valuation.map_sum_eq_of_lt _ hj
  intro i hi
  simp only [mem_sdiff, mem_singleton] at hi
  refine lt_of_le_of_ne (max i hi.1) ?_
  intro (he : v i = v j)
  apply hi.2
  apply Nat.cast_injective (R := ℤ)
  rw [← recovery i hi.1 (by rwa [he]), he, recovery j hj hz]

/-- Top-monomial estimate for the sum of jumps in any subgroup of inertia. -/
private lemma velocity (H : Subgroup Gal(E/F)) (h : H ≤ localLower F E 0)
    [Fintype H] (v : ℕ) (hv : val F (Nat.card H) = exp (-(v:ℤ))) :
    (∑ σ : H, jump (localLower F E) σ) + 1 ≤ Nat.card H + localRam F E * v := by
  classical
  obtain ⟨π,hπ⟩ : ∃ π : E, val E π = exp (-1) :=
    (exists_uniformizer E).elim fun _ hπ => ⟨_,hπ⟩
  have pos : 0 < Nat.card H := Nat.card_pos
  let f (σ : H) := X - C (σ.val π)
  let g := ∏ σ, f σ
  have hm (σ : H) : Monic (f σ) := monic_X_sub_C _
  have hg : Monic g := monic_prod_of_monic _ _ fun σ _ ↦ hm σ
  have deg : g.natDegree = Nat.card H := by
    rw [natDegree_prod_of_monic _ f fun σ _ => hm σ]
    simp [f, Nat.card_eq_fintype_card]
  have top : (derivative g).coeff (Nat.card H - 1) = Nat.card H := by
    rw [coeff_derivative, Nat.sub_add_cancel pos, ← deg, hg.coeff_natDegree]
    rw [one_mul, deg, Nat.cast_sub pos, Nat.cast_one, sub_add_cancel]
  have fixed i : (derivative g).coeff i ∈ fixedField H := by
    rw [mem_fixedField_iff]
    intro σ hσ
    have he : g.map σ.toRingEquiv.toRingHom = g := by
      rw [Polynomial.map_prod]
      exact Fintype.prod_equiv (Equiv.mulLeft (⟨σ,hσ⟩ : H)) _ _ (by
        intro τ
        simp [f])
    change σ.toRingEquiv.toRingHom _ = _
    rw [← coeff_map, ← derivative_map, he]
  have prod : (derivative g).eval π = ∏ σ ∈ univ.erase (1 : H), (π - σ.val π) := by
    unfold g
    rw [← mul_prod_erase univ f (mem_univ (1 : H)), derivative_mul]
    simp [f, eval_prod]
  let j (σ : H) := jump (localLower F E) σ.val
  have norm (s : Finset H) (hs : 1 ∉ s) :
      val E (∏ σ ∈ s, (π - σ.val π)) = exp (-((∑ σ ∈ s, j σ : ℕ) : ℤ)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert σ s hσ ih =>
      simp only [mem_insert, not_or] at hs
      rw [prod_insert hσ, sum_insert hσ, map_mul, ih hs.2, Valuation.map_sub_swap,
        val_displacement F E σ.val (h σ.property)
          (fun ne => hs.1 (Subtype.ext ne.symm)) π hπ,
        ← exp_add, Nat.cast_add, neg_add]
  have eval := no_cancel F E H h _ fixed π hπ (Nat.sub_lt pos Nat.one_pos)
  have hlt : (derivative g).natDegree < Nat.card H :=
    (natDegree_derivative_lt (by omega)).trans_eq deg
  have erase := add_sum_erase univ j (mem_univ (1 : H))
  rw [show j 1 = 0 from jump_one _, zero_add] at erase
  rw [← eval_eq_sum_range' hlt, prod, norm _ (by simp), erase, top, map_mul, ← map_natCast (algebraMap F E),
      val_algebraMap, hv, map_pow, hπ, ← exp_nsmul, ← exp_nsmul,
      ← exp_add, exp_le_exp] at eval
  simp only [nsmul_eq_mul, mul_neg, mul_one, j, ← Nat.cast_mul] at eval
  omega

variable (p : ℕ) (hp : 1 < p)
  (base : ∀ n : ℕ, 0 < n → val F n = exp (-(n.factorization p : ℤ)))

include hp base
local notation "L" => localLower F E
local notation "e" => localRam F E

private lemma single (σ : Gal(E/F)) :
    (jump L σ : ℝ) ≤ 1 + (e : ℝ) / ((p:ℝ)-1) := by
  classical
  have hp' : (0 : ℝ) < p - 1 := sub_pos.mpr (by exact_mod_cast hp)
  cases hi : jump L σ with
  | zero => rw [Nat.cast_zero]; positivity
  | succ i =>
    have hσ : σ ≠ 1 := by rintro rfl; simp at hi
    let H := L i
    have hh : σ ∈ H := ((isLower_localLower F E).lt_jump hσ i).mp (by omega)
    let : Nontrivial H := ⟨⟨⟨_,hh⟩,1,fun h => hσ (congr_arg Subtype.val h)⟩⟩
    let n := Nat.card H
    let v := n.factorization p
    let := Fintype.ofFinite H
    have lower : ((n : ℝ)-1) * ((i:ℝ)+1) ≤ ∑ g : H, (jump L g : ℝ) := by
      have hc : (#(univ.erase (1 : H)) : ℝ) = (n:ℝ)-1 := by
        simp [n, Nat.card_eq_fintype_card, Nat.cast_sub (show 1 ≤ Fintype.card H from Fintype.card_pos)]
      rw [← hc, ← nsmul_eq_mul, ← sum_const, ← sum_erase_add _ _ (mem_univ (1 : H))]
      refine (sum_le_sum ?_).trans (le_add_of_nonneg_right (by positivity))
      intro g hg
      have hs : g.val ≠ 1 := fun eq => (mem_erase.mp hg).1 (Subtype.ext eq)
      exact_mod_cast (show i+1 ≤ jump L g from
        ((isLower_localLower F E).lt_jump hs i).mpr g.property)
    have upper : (∑ g : H, (jump L g : ℝ)) + 1 ≤ n + (e : ℝ) * v := by
      exact_mod_cast velocity F E H ((isLower_localLower F E).anti i.zero_le) v
        (base _ Nat.card_pos)
    have vin : (v:ℝ) * ((p:ℝ)-1) ≤ (n:ℝ)-1 := by
      have s := one_add_mul_le_pow (show (-2:ℝ) ≤ p-1 by linarith) v
      rw [add_sub_cancel] at s
      have t : (p:ℝ)^v ≤ n := by exact_mod_cast Nat.le_of_dvd Nat.card_pos (Nat.ordProj_dvd n p)
      linarith
    rw [Nat.cast_succ, add_comm (i:ℝ), add_le_add_iff_left, le_div_iff₀ hp']
    have hn : (0:ℝ) < n-1 := sub_pos.mpr (by
      unfold n; rw [Nat.card_eq_fintype_card]; exact_mod_cast Fintype.one_lt_card (α := H))
    apply le_of_mul_le_mul_left _ hn
    calc ((n:ℝ)-1) * (i * ((p:ℝ)-1)) = ((n:ℝ)-1)*i * ((p:ℝ)-1) := by ring
         _ ≤ (e:ℝ) * v * ((p:ℝ)-1) := by
            apply mul_le_mul_of_nonneg_right _ hp'.le
            linarith only [upper, lower]
         _ ≤ ((n:ℝ)-1) * e := by rw [mul_assoc, mul_comm _ (e:ℝ)]; gcongr

/-- A bound on the last upper break. For the last lower group we apply
`velocity` using all its elements (`single`), then apply again to inertia
when switching numbering (using mass as in
`OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalCyclo`). -/
private lemma shift {r : ℝ} (hr : (e).factorization p + 1 / ((p:ℝ)-1) < r) :
    localUpperOver F E r = ⊥ := by
  classical
  apply bot_unique
  intro σ hσ
  apply Subgroup.mem_bot.mpr
  by_contra hs
  have hp' : (0:ℝ) < p - 1 := sub_pos.mpr (by exact_mod_cast hp)
  have he : (0:ℝ) < e := Nat.cast_pos.mpr (localRam_pos ..)
  have hr' : -1 < r := (by positivity : (0:ℝ) ≤ _).trans_lt hr |>.trans' (by norm_num)
  have mass_le := ((isLower_localLower F E).isUpper.mem_iff hs hr').mp hσ
  let j (g : Gal(E/F)) : ℝ := jump L g
  have up : r + 1 ≤ ∑ g, (j g + if g = 1 then j σ else 0) / e := by
    refine mass_le.trans (sum_le_sum ?_)
    intro g _
    split
    · subst g
      rw [(isLower_localLower F E).mass_eq hs, card_localLower_zero]
      simp [j]
    · rename_i hg
      refine (min_le_right ..).trans ?_
      rw [(isLower_localLower F E).mass_eq hg, card_localLower_zero, add_zero]
  rw [← sum_div, le_div_iff₀ he, sum_add_distrib, sum_ite_eq' univ,
      _root_.ite_eq_left (mem_univ _)] at up
  have sum : (∑ g, j g) + 1 ≤ (e:ℝ) + e * (e).factorization p := by
    rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ L 0), sum_eq_zero
      (s := (univ : Finset {g // g ∉ L 0})), add_zero]
    · have h := velocity F E (L 0) le_rfl _ (base _ Nat.card_pos)
      rw [card_localLower_zero] at h
      unfold j
      exact_mod_cast h
    · intro g _
      simp [j, jump_of_notMem g.2]
  have solo : j σ ≤ 1 + (e:ℝ) * (1 / ((p:ℝ)-1)) := by
    rw [← mul_div_assoc, mul_one]; exact single F E p hp base _
  linarith only [sum, solo, up, mul_lt_mul_of_pos_left hr he]

end BSD.Speed
end

/-! ## Application via a residual representation -/

open BSD Common Modular Speed Matrix MeasureTheory
open scoped LocalNorm

namespace BSD.Common.EC

variable (E : EC ℚ) (p q : Nat.Primes)

private def slmult (a : ℕ) := (a^2-1)*a

private lemma residual (F : Type) [NontriviallyNormedField F] [LocalFld F]
    (base : ∀ n : ℕ, 0 < n → LocalFld.val F n = WithZero.exp (-(n.factorization q : ℤ)))
    (s : GRep (GalAbs F) (ZMod p))
    (det : ∀ σ ∈ localInertia F, (s σ).det = 1)
    {r : ℝ} (hr : (slmult p).factorization q + 1 / ((q.val:ℝ)-1) < r)
    {σ} (hσ : σ ∈ localUpper F r) : s σ = 1 := by
  obtain ⟨L,hL⟩ := GalAbs.exists_quotient_ker_eq s.toMonoidHom.ker
    ((isOpen_discrete {1}).preimage s.continuous)
  have : IsGalois F L := inferInstance
  -- Record the same instance for typeclass search in the normed formulation too.
  have : @IsGalois F _ L (NontriviallyNormedField.toNormedField.toField)
      (NormedAlgebra.toAlgebra) := this
  let Q := (GalAbs.quotient L.val).toMonoidHom
  have surj : Function.Surjective Q := GalAbs.quotient_surjective _
  obtain ⟨t,ht⟩ := exists_factor_of_surjective Q surj _ hL.le
  have ts g : t (Q g) = s g := (DFunLike.congr_fun ht g).symm
  let I := localLower F L 0
  let D : GL (Fin 2) (ZMod p) →* (ZMod p)ˣ := GeneralLinearGroup.det
  have card : Nat.card D.ker = slmult p := by
    have hd : D.range = ⊤ := MonoidHom.range_eq_top.mpr GeneralLinearGroup.det_surjective
    have h := D.ker.card_mul_index
    rw [Subgroup.index_ker, hd, Subgroup.card_top, Nat.card_units, Nat.card_eq_fintype_card (α := ZMod p),
      card_GL_field, Fin.prod_univ_two, ZMod.card] at h
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one] at h
    apply Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt p.prop.one_lt)
    rw [h, slmult, mul_assoc, Nat.mul_sub p.val, mul_one, sq]
  have div : localRam F L ∣ slmult p := by
    let φ : I →* D.ker := (t.toHomUnits.comp I.subtype).codRestrict _ fun g => by
      change D _ = 1
      apply Units.ext; change (t g.val).det = 1
      obtain ⟨x,hx,h⟩ := (map_localInertia_quotient _ _ L.val).symm.le g.property
      change Q x = g.val at h
      rw [← h, ts, det x hx]
    rw [← card_localLower_zero, ← card]
    apply Subgroup.card_dvd_of_injective φ
    apply (injective_iff_map_eq_one φ).mpr
    intro g hg
    apply Subtype.ext
    obtain ⟨x,hx⟩ := surj g.val
    rw [← hx]; apply hL.ge; change s x = 1
    rw [← ts, hx]
    exact congr_arg (fun u : D.ker => u.val.val) hg
  apply hL.le
  have mem := (mem_localUpper ..).mp hσ L
  rw [shift _ _ _ q.prop.one_lt base] at mem
  · exact Subgroup.mem_bot.mp mem
  · apply lt_of_le_of_lt _ hr
    gcongr
    exact (Nat.factorization_le_iff_dvd (localRam_pos ..).ne'
      (by rw [← card]; exact Nat.card_pos.ne')).mpr div _

private lemma leveling (h : q ≠ p) :
    (E.conductor.factorization q : ℝ) ≤
      2 * (((slmult p).factorization q : ℝ) + 1 / ((q.val:ℝ)-1) + 1) := by
  let b := (((slmult p).factorization q : ℝ) + 1 / ((q.val:ℝ)-1))
  have q1 : (0:ℝ) < q.val-1 := sub_pos.mpr (by exact_mod_cast q.prop.one_lt)
  have bp : 0 < b := by unfold b; positivity
  have bm : -1 ≤ b := by linarith
  obtain ⟨ρ,f,-⟩ := exists_framed E p
  let s := (ρ.extend (ZMod p)).loc q
  have cyc := (f.cyclo.extend (ZMod p)).loc q
  have zero {r} (hr : b < r) : E.codim q r = 0 := by
    rw [f.codim_eq h (bp.trans hr), _root_.ite_eq_left]
    rintro _ ⟨σ,hσ,rfl⟩
    have one : s σ = 1 := by
      apply residual p q ℚ_[q] _ s (fun _ => cyc.Iq h) hr hσ
      intro n hn
      let u := Units.mk0 (n : ℚ_[q]) (by exact_mod_cast hn.ne')
      change LocalFld.val _ (u : ℚ_[q]) = _
      rw [LocalFld.val_eq_exp_neg_ord, LocalFld.ord_padic, Nat.factorization_def _ q.prop]
      rw [show (u : ℚ_[q]) = n from rfl, Padic.valuation_natCast]
    change trace (s σ) = 2; simp [one]
  have sub : Set.Ioc (-1) b ⊆ Set.Ioi (-1) := Set.Ioc_subset_Ioi_self
  rw [E.hasConductor.factorization q, conductorExp,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi sub
      (fun _ h => zero (lt_of_not_ge (fun he => h.2 ⟨h.1,he⟩)))]
  have step : (∫ _ in Set.Ioc (-1) b, (2:ℝ)) = 2 * (b+1) := by
    rw [← intervalIntegral.integral_of_le bm, intervalIntegral.integral_const,
      sub_neg_eq_add, smul_eq_mul, mul_comm]
  apply le_trans _ step.le
  exact setIntegral_mono_on ((E.codim_integrableOn q _).mono_set sub)
    (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc
    (fun x _ => sub_le_self _ (Nat.cast_nonneg _))

private lemma local_bound :
    E.conductor.factorization q ≤ 2 + (if q.val = 2 then 8 else if q.val = 3 then 3 else 0) := by
  have v24 : (slmult 3).factorization 2 = 3 := by
    rw [show slmult 3 = 2 ^ 3 * 3 from rfl,
      Nat.factorization_mul (by decide) (by decide), Nat.factorization_pow,
      Nat.prime_two.factorization, (show Nat.Prime 3 from by decide).factorization]
    simp
  have q2 := q.prop.two_le
  split
  · rename_i h
    have a := leveling E ⟨3, by decide⟩ q (ne_of_apply_ne Subtype.val (by simp [h]))
    rw [h] at *
    change (E.conductor.factorization 2 : ℝ) ≤
      2 * (((slmult 3).factorization 2 : ℝ) + 1 / (((2:ℕ):ℝ)-1) + 1) at a
    rw [v24] at a; norm_num at a
    exact_mod_cast a
  rename_i h
  have b := leveling E ⟨2, by decide⟩ q (ne_of_apply_ne Subtype.val h)
  have f : (slmult 2).factorization q = if q.val = 3 then 1 else 0 := by
    rw [show slmult 2 = 2 * 3 from rfl, Nat.factorization_mul (by decide) (by decide),
      Nat.prime_two.factorization, (show Nat.Prime 3 from by decide).factorization]
    simp [Finsupp.single_apply, Ne.symm h, eq_comm]
  erw [f] at b
  split
  · rename_i h3
    rw [_root_.ite_eq_left h3,h3] at b
    rw [h3]
    norm_num at b
    exact_mod_cast b
  · rename_i h3
    rw [_root_.ite_eq_right h3] at b
    have h4 : (3:ℝ) ≤ q.val - 1 := by
      have : (4:ℝ) ≤ q.val := by exact_mod_cast (show 4 ≤ q.val by omega)
      linarith
    have c := one_div_le_one_div_of_le (by norm_num) h4
    have : (E.conductor.factorization q : ℝ) < 3 := by linarith
    exact Nat.le_of_lt_succ (by exact_mod_cast this)

public lemma conductor_bounds (m : ℕ) (hm : 0 < m)
    (good : ∀ q : Nat.Primes, ¬ q.val ∣ m → E.degree q = 2) :
    E.conductor ≤ 2^8 * 3^5 * m^2 := by
  apply Nat.le_of_dvd (by positivity)
  rw [← Nat.factorization_le_iff_dvd E.conductor_pos.ne' (by positivity)]
  intro q
  by_cases hq : Nat.Prime q
  · by_cases hd : q ∣ m
    · have pos : 1 ≤ m.factorization q := by
        have b := (Nat.factorization_le_iff_dvd hq.ne_zero hm.ne').mpr hd q
        simpa [hq.factorization] using b
      have b := local_bound E ⟨q,hq⟩
      rw [Nat.factorization_mul (by positivity) (by positivity), Nat.factorization_mul
        (by positivity) (by positivity)]
      simp only [Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
        Nat.prime_two.factorization, (show Nat.Prime 3 from by decide).factorization, Finsupp.single_apply]
      change E.conductor.factorization q ≤ 2 + (if q = 2 then _ else if q = 3 then _ else _) at b
      split_ifs at * <;> omega
    · have z := (E.hasConductor.factorization ⟨q,hq⟩).trans
        ((E.degree_two_iff _).mp (good _ hd))
      rw [Nat.cast_eq_zero] at z
      change E.conductor.factorization q = 0 at z
      simp [z]
  · simp [Nat.factorization_eq_zero_of_not_prime _ hq]

end BSD.Common.EC

end OAI.NumberTheory.BirchSwinnertonDyer
