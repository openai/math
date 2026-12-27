module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Coat
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ByPlace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.CardLocal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalDegree
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic

/-!
# Finding the second tape via Kummer theory

Given a returning tape w, `returning_second` chooses a returning
tape q such that w donates to q and q donates to both w and p.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD Common

namespace BSD.P6.Patch

open Nat (Primes)
open Topology Filter Brand

namespace Kummer

variable {p q w : Primes}

section
open Polynomial

private theorem eisen (w : Primes) (n : ℕ) (hn : n ≠ 0) :
    Irreducible (X ^ n - C (w.val : ℚ)) := by
  let a : ℤ := w.val
  have ha : Prime a := Nat.prime_iff_prime_int.mp w.prop
  have hp := (Ideal.span_singleton_prime ha.ne_zero).mpr ha
  have hd : (X ^ n - C a).natDegree = n := natDegree_X_pow_sub_C ..
  have hm := monic_X_pow_sub_C a hn
  have he : (X ^ n - C a).IsEisensteinAt (Ideal.span {a}) := by
    refine ⟨?_,?_,?_⟩
    · rw [hm.leadingCoeff]
      exact hp.one_notMem
    · rw [hd]
      intro i hi
      rw [coeff_sub, coeff_X_pow, _root_.ite_eq_right hi.ne, coeff_C, Ideal.mem_span_singleton]
      split <;> simp
    · have nd : ¬a ^ 2 ∣ a ^ 1 := by rw [pow_dvd_pow_iff ha.ne_zero ha.not_isUnit]; decide
      simpa [coeff_X_pow, Ne.symm hn, Ideal.span_singleton_pow, Ideal.mem_span_singleton] using nd
  have hi := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm.isPrimitive).mp
    (he.irreducible hp hm.isPrimitive (by rw [hd]; exact Nat.pos_of_ne_zero hn))
  simpa [a] using hi

private theorem trans {n : ℕ} (hn : n ≠ 0) {x y : AlgebraicClosure ℚ}
    (hx : x ^ n = w.val) (hy : y ^ n = w.val) :
    ∃ g : Γ, g x = y := by
  apply (Normal.minpoly_eq_iff_mem_orbit _).mp
  rw [← minpoly.eq_of_irreducible (eisen w n hn),
    ← minpoly.eq_of_irreducible (eisen w n hn)] <;> simp [hx,hy]

private theorem real_root (w : Primes) (n : ℕ) (hn : n ≠ 0) :
    ∃ x : AlgebraicClosure ℚ, x ^ n = w.val ∧ qbarConj x = x := by
  let t := (w.val : ℝ) ^ (n : ℝ)⁻¹
  have ht : (t : ℂ)^n = w.val := by
    exact_mod_cast (Real.rpow_inv_natCast_pow (x := w.val) (by positivity) hn)
  let f : Polynomial (AlgebraicClosure ℚ) := X^n - C (w.val : AlgebraicClosure ℚ)
  have hx : (t : ℂ) ∈ (f.map qbarComplex.toRingHom).roots :=
    (mem_roots ((monic_X_pow_sub_C _ hn).map _).ne_zero).mpr (by simp [IsRoot, ht])
  rw [(IsAlgClosed.splits f).roots_map, Multiset.mem_map] at hx
  obtain ⟨x,-,hx⟩ := hx
  change qbarComplex x = _ at hx
  exact ⟨x,qbarComplex.injective (by simp [hx,ht]), qbarComplex.injective (by simp [hx])⟩

end

private theorem comm_image {T : Type} [CommGroup T] (φ : Γ →* T) (g c : Γ) :
    φ (g⁻¹ * c * g * c⁻¹) = 1 := by
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_comm _ (φ c)]
  simp

private theorem mover (p w q : Primes) {n : ℕ} (hn : 4 < n) :
    ∃ x : AlgebraicClosure ℚ, x^n = q.val ∧ ∃ h : Γ,
      cyc ℚ p h = 1 ∧ tip p w h = 1 ∧ h x ≠ x ∧ h (h x) ≠ x := by
  have hn' : n ≠ 0 := by omega
  have : Fact (1 < n) := ⟨by omega⟩
  obtain ⟨x,hx,hc⟩ := real_root q n hn'
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure ℚ) n
  obtain ⟨g,hg⟩ := trans hn' hx (y := ζ⁻¹*x) (by rw [mul_pow, inv_pow, hζ.pow_eq_one, hx]; simp)
  let h := g⁻¹ * qbarConj * g * qbarConj⁻¹
  refine ⟨x,hx,h,comm_image ..,comm_image ..,?_⟩
  have cc : qbarConj ζ = ζ⁻¹ := by
    apply qbarComplex.injective
    change qbarComplex _ = qbarComplex _
    rw [qbarComplex_qbarConj,map_inv₀]
    exact (Complex.inv_eq_conj ((hζ.map_of_injective qbarComplex.injective).norm'_eq_one hn')).symm
  let α := g⁻¹ ζ
  have ha : IsPrimitiveRoot α n := hζ.map_of_injective g⁻¹.injective
  have hf : h α = α := by
    rw [cycMod_spec h ha.pow_eq_one,
      show cycMod ℚ n h = 1 from comm_image .., Units.val_one, ZMod.val_one, pow_one]
  have hd : h x = α ^ 2 * x := by
    apply g.injective
    simp only [h, AlgEquiv.mul_apply, inv_qbarConj, hc, hg, map_mul, map_inv₀, cc,
      inv_inv, map_pow, α]
    have hz := hζ.ne_zero hn'
    simp
    field_simp
  have hnz : x ≠ 0 := fun e => (by
    rw [e,zero_pow hn'] at hx
    exact (Nat.cast_ne_zero.mpr q.prop.ne_zero) hx.symm)
  have h2 : h (h x) ≠ x := by
    rw [hd, map_mul, map_pow, hf, hd, ← mul_assoc, ← pow_add]
    intro e
    exact Nat.not_dvd_of_pos_of_lt (by decide) hn (ha.dvd_of_pow_eq_one 4
      (mul_right_cancel₀ hnz (e.trans (one_mul x).symm)))
  exact ⟨fun e => h2 (by rw [e,e]), h2⟩

private def Moves (q : Primes) (n : ℕ) (g : Γ) : Prop :=
  ∃ x : AlgebraicClosure ℚ, x ^ n = q.val ∧ g x ≠ x

private theorem movers {n : ℕ} (hn : 4 < n) (hw : w ≠ p) :
    ∃ g : Γ, cyc ℚ p g = 1 ∧ tip p w g = cog p w ∧ Moves p n g ∧ Moves w n g := by
  obtain ⟨x,hx,f,hf,hft,hfx,-⟩ := mover p w p hn
  obtain ⟨y,hy,k,hk,hkt,hky,hkky⟩ := mover p w w hn
  obtain ⟨g,hg,hgt,hgx⟩ : ∃ g : Γ, cyc ℚ p g = 1 ∧ tip p w g = cog p w ∧ g x ≠ x := by
    have he : cyc ℚ p (rotor p w) = 1 := cyc_inertia (ratPlace w) hw (rotor_mem p w)
    by_cases e : rotor p w x = x
    · exact ⟨rotor p w * f,by simp [he,hf], by simp [hft],
        fun h => hfx ((rotor p w).injective (h.trans e.symm))⟩
    exact ⟨_,he,tip_rotor ..,e⟩
  by_cases e : g y ≠ y
  · exact ⟨g,hg,hgt,⟨_,hx,hgx⟩,⟨_,hy,e⟩⟩
  replace e : g y = y := not_ne_iff.mp e
  by_cases e₁ : (g*k) x ≠ x
  · exact ⟨g*k, by simp [hg,hk], by simp [hgt,hkt], ⟨_,hx,e₁⟩,
      ⟨_,hy,fun h => hky (g.injective (h.trans e.symm))⟩⟩
  replace e₁ : (g*k) x = x := not_ne_iff.mp e₁
  refine ⟨g*k*k, by simp [hg,hk], by simp [hgt,hkt], ⟨_,hx,?_⟩,
    ⟨_,hy,fun h => hkky (g.injective (h.trans e.symm))⟩⟩
  intro he
  have hfix : k x = x := (g*k).injective (he.trans e₁.symm)
  exact hgx (by simpa only [AlgEquiv.mul_apply,hfix] using e₁)

private theorem Moves.of_conj {n : ℕ} {u g} (h : Moves q n (u*g*u⁻¹)) : Moves q n g := by
  obtain ⟨x,hx,hn⟩ := h
  refine ⟨u⁻¹ x,by rw [← map_pow, hx, map_natCast], fun e => hn ?_⟩
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply,e]
  simp

private theorem Moves.eventually {n : ℕ} {g} (h : Moves q n g) :
    ∀ᶠ h in 𝓝 g, Moves q n h := by
  obtain ⟨x,hx,hn⟩ := h
  exact (gal_eventually_eq g x).mono fun _ e => ⟨x,hx,e.trans_ne hn⟩

open scoped BSD.LocalNorm

private theorem norm_nat_q (q : Primes) (a : ℕ) :
    ‖(a : AlgebraicClosure (ratPlace q).Completion)‖ = ‖(a : ℚ_[q])‖ := by
  have e := norm_algebraMap (ratPlace q).Completion (a : ℚ_[q])
  have d := norm_algebraMap (AlgebraicClosure (ratPlace q).Completion)
    (a : (ratPlace q).Completion)
  rw [map_natCast,norm_one,mul_one] at e d
  exact d.trans e

private theorem Moves.nonresidue {n : ℕ} [NeZero n]
    (h : Moves w n (ratPlace q).arithFrob) (hw : w ≠ q) (hn : n ∣ q.val-1) :
    (w.val : ZMod q.val) ^ ((q.val-1)/n) ≠ 1 := by
  intro hr
  obtain ⟨x,hx,hm⟩ := h
  let v := ratPlace q
  let y := v.prolong x
  let σ := localFrob v.Completion
  have hy : y^n = w.val := by rw [← map_pow, hx, map_natCast]
  have hyn : ‖y‖ = 1 := by
    apply pow_left_inj₀ (norm_nonneg _) zero_le_one (NeZero.ne n) |>.mp
    rw [← norm_pow, hy, norm_nat_q, one_pow]
    exact Padic.norm_natCast_eq_one_iff.mpr ((Nat.coprime_primes q.prop w.prop).mpr
      (fun e => hw (Subtype.ext e.symm)))
  have hy0 : y ≠ 0 := norm_ne_zero_iff.mp (hyn ▸ one_ne_zero)
  let b := (q.val-1)/n
  have e : ‖σ y - y ^ q.val‖ < 1 := by
    have := localFrob_spec v.Completion y hyn.le
    rw [v.card_localRes] at this
    exact this
  have d : ‖y ^ q.val - y‖ < 1 := by
    have eh : q.val = n*b+1 := by rw [Nat.mul_div_cancel' hn, Nat.sub_add_cancel q.prop.pos]
    have pos : 1 ≤ w.val ^ b := pow_pos w.prop.pos _
    conv_lhs => arg 1; arg 1; arg 2; rw [eh]
    rw [pow_succ,pow_mul,hy, ← sub_one_mul,norm_mul,hyn,mul_one,
      ← Nat.cast_pow, ← Nat.cast_one, ← Nat.cast_sub pos,
      norm_nat_q, Padic.norm_natCast_lt_one_iff, ← ZMod.natCast_eq_zero_iff,
      Nat.cast_sub pos, Nat.cast_pow, hr]
    simp
  apply hm
  apply v.prolong.injective
  change v.prolong (v.arithFrob x) = v.prolong x
  rw [FPlace.arithFrob,v.loc_apply]
  change σ y = y
  apply (div_eq_one_iff_eq hy0).mp
  apply root_eq_one (n := n)
  · rw [norm_nat_q]
    apply Padic.norm_natCast_eq_one_iff.mpr
    exact q.prop.coprime_iff_not_dvd.mpr fun k =>
      Nat.not_dvd_of_pos_of_lt (Brand.less_yield q)
        (Nat.sub_lt q.prop.pos (by decide)) (k.trans hn)
  · rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ hy0), ← map_pow, hy, map_natCast]
  · rw [div_sub_one hy0, norm_div,hyn,div_one,
      ← sub_add_sub_cancel _ (y ^ q.val) _]
    exact (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt e d)

private theorem Moves.red_teeth_ne {i : ℕ} (h : Moves w (p.val ^ i) (ratPlace q).arithFrob)
    (hw : w ≠ q) (hi : i ≤ power p q) :
    red p i (teeth p q (ratPlace w).arithFrob) ≠ 0 := by
  obtain ⟨u, hu⟩ : IsUnit (w.val : ZMod q.val) :=
    (ZMod.isUnit_iff_coprime ..).mpr
      ((Nat.coprime_primes w.prop q.prop).mpr (fun e => hw (Subtype.ext e)))
  rw [red_teeth _ _ _ _ hi, tip_frob p q hw u hu,
    Ne, discLog_power p q hi]
  intro e
  apply h.nonresidue hw (depth_dvd p q hi)
  rw [← hu, ← Units.val_pow_eq_pow_val, e, Units.val_one]

end Kummer
open Kummer

variable {p : Primes} {w q : Tape}

private theorem move_dial {i : ℕ} (hq : Returning p q) (hw : Apart w q)
    (hm : ∀ᶠ n in haze, Moves (w n) (p.val ^ i) (frob q n)) :
    dial p q (frob w) ≠ 0 := by
  intro h
  obtain ⟨n,hm',hw',hi,e⟩ := (hm.and (hw.and
    ((hq.power i).and (red_dial hq (frob w) i)))).exists
  rw [h,map_zero] at e
  exact hm'.red_teeth_ne hw' hi e

private theorem fine_moves (w : Tape) (d : ℕ) (g : G)
    (hm : ∀ᶠ n in haze, Moves (w n) d (g n)) :
    ∀ᶠ h in fine g, ∀ᶠ n in haze, Moves (w n) d (h n) := by
  refine eventually_fine.mpr
    ⟨fun n => {x | Moves (w n) d (g n) → Moves (w n) d x}, fun n => ?_,
      fun _ hh => hm.mp hh⟩
  by_cases h : Moves (w n) d (g n)
  · exact h.eventually.mono fun _ he _ => he
  simp [h]

/-- Every returning w extends to a guarded mobile by adjoining one tape.
In particular w donates to the second tape q (the direction needed in descent). -/
theorem returning_second (hw : Returning p w) :
    ∃ q, q ≠ w ∧ Mobile p {q,w} ∧ Guarded p {q,w} ∧ Donor p {w} q := by
  let d := p.val ^ 3
  have hd : 4 < d := lt_of_lt_of_le (show 4 < 2^3 from by decide)
    (Nat.pow_le_pow_left p.prop.two_le _)
  obtain ⟨g,hg⟩ := haze_exists.mp ((hw.moving.apart p).mono fun _ hn => movers (p := p) hd hn)
  have hc : cycG p g = 1 :=
    tendsto_nhds_unique (tendsto_cycG p g)
      (tendsto_const_nhds.congr' (hg.mono fun _ he => congrArg Units.val he.1.symm))
  have hdg : dial p w g = 1 := dial_of_tip hw (hg.mono fun _ he => by rw [he.2.1,map_one]; rfl)
  obtain ⟨q,hq,ha,u,hu,hmp,hmw⟩ := returning_frob hc ((fine_dial p w g).and
    ((fine_moves (tape p) d g (hg.mono fun _ he => he.2.2.1)).and
      (fine_moves w d g (hg.mono fun _ he => he.2.2.2)))) {w}
  have hp := hq.moving.apart p
  have haw := ha.apart (Finset.mem_singleton_self _)
  have hdq : dial p w (frob q) ≠ 0 := by
    rw [← dial_conj p w u,hu,hdg]
    exact one_ne_zero
  refine ⟨q, haw.ne, (Mobile.singleton hw).insert ha hq, ?_,
    w, Finset.mem_singleton_self _, haw.symm.ne, hdq⟩
  simp only [Guarded, Finset.mem_insert, Finset.mem_singleton]
  rintro _ (rfl|rfl|rfl)
  · exact ⟨_, Finset.mem_insert_self .., hp.ne, move_dial (i := 3) hq hp.symm
      (hmp.mono fun n hn => Moves.of_conj (u := u n) hn)⟩
  · exact ⟨w, by simp, haw.symm.ne, hdq⟩
  · exact ⟨_, Finset.mem_insert_self .., haw.ne, move_dial (i := 3) hq haw.symm
      (hmw.mono fun n hn => Moves.of_conj (u := u n) hn)⟩

end BSD.P6.Patch

end OAI.NumberTheory.BirchSwinnertonDyer
