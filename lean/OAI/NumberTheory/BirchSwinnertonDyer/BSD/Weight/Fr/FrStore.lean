module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Fr
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TensorInertia
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# The valuation ring and Frobenius

For `f : Fr`, valuation ring `f.R`, with `f.gen` to the fraction field
`K` and `f.red` to the residue field `f.k`. The Galois element
induces the q-power Frobenius on `f.k`.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open IsLocalRing

namespace BSD.Weight.Fr

variable (f : Fr)

private abbrev w := f.v.absClosure

private def S : ValuationSubring K where
  carrier := {x | f.w x ≤ 1}
  one_mem' := (map_one f.w).le
  zero_mem' := (map_zero f.w).trans_le zero_le_one
  add_mem' hx hy := (f.v.isNonarchimedean_absClosure _ _).trans (max_le hx hy)
  neg_mem' hx := (f.w.map_neg _).trans_le hx
  mul_mem' hx hy := (map_mul f.w _ _).trans_le (_root_.le_trans (_root_.mul_le_of_le_one_left (f.w.nonneg _) hx) hy)
  mem_or_inv_mem' x := by
    change f.w x ≤ 1 ∨ f.w x⁻¹ ≤ 1
    rcases le_total (f.w x) 1 with h|h
    · exact .inl h
    · exact .inr ((map_inv₀ ..).trans_le (inv_le_one_of_one_le₀ h))

def R : Type := f.S

@[no_expose] instance : CommRing f.R := inferInstanceAs (CommRing f.S)
instance : IsDomain f.R := inferInstanceAs (IsDomain f.S)
instance : ValuationRing f.R := inferInstanceAs (ValuationRing f.S)
@[no_expose] instance : Algebra f.R K := inferInstanceAs (Algebra f.S K)
instance : IsFractionRing f.R K := inferInstanceAs (IsFractionRing f.S K)
instance : IsIntegrallyClosed f.R := inferInstanceAs (IsIntegrallyClosed f.S)
instance : CharZero f.R := inferInstanceAs (CharZero f.S)

abbrev gen : f.R →+* K := algebraMap _ _

theorem gen_injective : Function.Injective f.gen := IsFractionRing.injective ..

abbrev k := ResidueField f.R

abbrev red : f.R →+* f.k := residue _

private theorem w_le (x : f.R) : f.w (f.gen x) ≤ 1 := x.property

private theorem red_of_lt (x : f.R) (h : f.w (f.gen x) < 1) : f.red x = 0 := by
  by_contra h'
  have : IsUnit x := (isUnit_map_iff f.red x).mp (isUnit_iff_ne_zero.mpr h')
  obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp this
  have hh := mul_le_of_le_one_right (f.w.nonneg (f.gen x)) (f.w_le y)
  rw [← map_mul, ← map_mul, hy, map_one, map_one] at hh
  exact h.not_ge hh

private theorem w_p : f.w f.p < 1 := by
  have := f.v.absClosure_algebraMap f.p
  simp only [map_natCast, FPlace.abs_apply] at this
  exact this.trans_lt (Padic.norm_p_lt_one (p := f.p))

instance : CharP f.k f.p := by
  rw [CharP.charP_iff_prime_eq_zero f.p_prime, ← map_natCast f.red]
  exact f.red_of_lt _ (by rw [map_natCast]; exact f.w_p)

theorem isUnit_natCast_iff (n : ℕ) : IsUnit (n : f.R) ↔ ¬ f.p ∣ n := by
  rw [← isUnit_map_iff f.red, map_natCast, isUnit_iff_ne_zero, Ne,
    CharP.cast_eq_zero_iff _ f.p]

theorem isUnit_of_ne_p (ℓ : ℕ) [Fact ℓ.Prime] (h : ℓ ≠ f.p) : IsUnit (ℓ : f.R) :=
  (f.isUnit_natCast_iff ℓ).mpr fun hd =>
    h ((Nat.prime_dvd_prime_iff_eq f.p_prime Fact.out).mp hd).symm

theorem away_p : IsLocalization.Away (f.p : f.R) K := by
  refine .mk _ ?_ (fun x => ?_) (fun _ _ h => ⟨0, by rw [f.gen_injective h]⟩)
  · rw [map_natCast]
    exact isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr f.p_prime.ne_zero)
  · rw [map_natCast]
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (f.w.nonneg _) f.w_p).const_mul (f.w x)
    rw [mul_zero] at h
    obtain ⟨n, hn⟩ := (h.eventually (ge_mem_nhds zero_lt_one)).exists
    refine ⟨n, ⟨x * (f.p : K)^n, ?_⟩, rfl⟩
    change f.w _ ≤ 1
    rw [map_mul, map_pow]
    exact hn

private theorem frobenius : f.g ∈ f.v.decomp ∧
    ∀ x, f.w x ≤ 1 → f.w (f.σ x - x ^ f.q) < 1 :=
  (f.v.mul_arithFrob_pow_inv_mem_iff f.g f.n).mp (by simp [g])

private theorem w_σ (x : K) : f.w (f.σ x) = f.w x := by
  obtain ⟨τ, hτ⟩ := f.frobenius.1
  change f.w (f.g x) = _
  rw [← hτ]
  exact (Place.finite f.v).absClosure_loc τ x

def σR : f.R →+* f.R :=
  (f.σ.comp f.gen).codRestrict f.S (fun x => (f.w_σ _).trans_le (f.w_le x))

theorem gen_σR : f.gen.comp f.σR = f.σ.comp f.gen := by rfl

theorem bijective_σR : Function.Bijective f.σR := by
  constructor
  · intro x y h
    exact f.gen_injective (f.bijective_σ.injective (congrArg f.gen h))
  · intro x
    obtain ⟨y, hy⟩ := f.bijective_σ.surjective (f.gen x)
    have : f.w y ≤ 1 := by rw [← f.w_σ y, hy]; exact f.w_le x
    exact ⟨⟨y, this⟩, f.gen_injective hy⟩

def σk : f.k →+* f.k := iterateFrobenius f.k f.p f.n

theorem σk_apply (x : f.k) : f.σk x = x ^ f.q := iterateFrobenius_def ..

theorem red_σR : f.red.comp f.σR = f.σk.comp f.red := by
  apply RingHom.ext; intro x
  rw [RingHom.comp_apply, RingHom.comp_apply, σk_apply, ← sub_eq_zero, ← map_pow, ← map_sub]
  apply f.red_of_lt
  rw [map_sub, map_pow]
  exact f.frobenius.2 _ (f.w_le x)

theorem bijective_σk : Function.Bijective f.σk := by
  refine ⟨f.σk.injective, fun x => ?_⟩
  obtain ⟨y, rfl⟩ := residue_surjective x
  obtain ⟨z, rfl⟩ := f.bijective_σR.surjective y
  exact ⟨_, (RingHom.congr_fun f.red_σR z).symm⟩

open Polynomial

private theorem root (P : f.R[X]) (hm : P.Monic) (hd : P.degree ≠ 0) :
    ∃ x, P.eval x = 0 := by
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_aeval_eq_zero K P hd
  have : IsIntegral f.R x := ⟨P,hm,hx⟩
  obtain ⟨y,rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp this
  rw [aeval_algebraMap_apply_eq_algebraMap_eval,
    map_eq_zero_iff _ f.gen_injective] at hx
  exact ⟨y,hx⟩

instance : IsAlgClosed f.k := by
  apply IsAlgClosed.of_exists_root
  intro P hm h
  have hl : P ∈ lifts f.red := Polynomial.map_surjective _ residue_surjective _
  obtain ⟨Q,rfl,d,hq⟩ := lifts_and_degree_eq_and_monic hl hm
  obtain ⟨x,hx⟩ := f.root Q hq (by rw [d]; exact h.degree_pos.ne')
  exact ⟨f.red x, by rw [eval_map_apply, hx, map_zero]⟩

theorem lift_root (P : f.R[X]) (hm : P.Monic) (x : f.k)
    (h : (P.map f.red).eval x = 0) : ∃ y, f.red y = x ∧ P.eval y = 0 := by
  induction P using (measure natDegree).wf.induction with
  | h P ih =>
    have hdeg : 0 < P.natDegree := hm.natDegree_pos.mpr (by rintro rfl; simp at h)
    obtain ⟨z,hz⟩ := f.root P hm (natDegree_pos_iff_degree_pos.mp hdeg).ne'
    obtain ⟨Q,rfl⟩ := dvd_iff_isRoot.mpr (show P.IsRoot z from hz)
    rw [Polynomial.map_mul, Polynomial.map_sub, map_X, map_C, eval_mul, eval_sub,
      eval_X, eval_C, mul_eq_zero, sub_eq_zero] at h
    rcases h with eq|hQ
    · exact ⟨z,eq.symm,hz⟩
    have qm := (monic_X_sub_C z).of_mul_monic_left hm
    have lt : Q.natDegree < ((X - C z)*Q).natDegree := by
      rw [(monic_X_sub_C z).natDegree_mul qm, natDegree_X_sub_C]; omega
    obtain ⟨y,hy,hy'⟩ := ih Q lt qm hQ
    exact ⟨y,hy,by rw [eval_mul, hy', mul_zero]⟩

abbrev fixedField := RingHom.eqLocusField f.σk (.id _)

abbrev F : Type := f.fixedField

abbrev incl : f.F →+* f.k := f.fixedField.subtype

theorem σk_incl : f.σk.comp f.incl = f.incl := RingHom.ext fun x => x.property

theorem fixedField_mem (x : f.k) : x ∈ f.fixedField ↔ x ^ f.q = x := by
  rw [← f.σk_apply]; rfl

theorem cast_q : (f.q : f.k) = 0 := by
  rw [q, Nat.cast_pow, CharP.cast_eq_zero, zero_pow f.n_pos.ne']

private theorem monic {A : Type} [CommRing A] [Nontrivial A] :
    (X^f.q - X : A[X]).Monic :=
  monic_X_pow_sub (by rw [degree_X]; exact_mod_cast f.one_lt_q)

private theorem deriv : derivative (X^f.q - X : f.k[X]) = -1 := by
  simp [derivative_X_pow, f.cast_q]

theorem card_F : Nat.card f.F = f.q := by
  let P : f.k[X] := X^f.q - X
  have hs : P.Separable := by
    unfold P Separable; rw [deriv]; exact ⟨0,-1,by simp⟩
  have hd : P.natDegree = f.q := by
    rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
    rw [natDegree_X, natDegree_X_pow]; exact f.one_lt_q
  let roots : Finset f.k := ⟨P.roots,nodup_roots hs⟩
  have he : (f.fixedField : Set f.k) = roots := by
    ext x
    change x ∈ f.fixedField ↔ x ∈ (X^f.q - X : f.k[X]).roots
    rw [fixedField_mem, mem_roots f.monic.ne_zero]
    simp [IsRoot.def, sub_eq_zero]
  change Nat.card (f.fixedField : Set f.k) = _
  rw [he, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  change P.roots.card = _
  rw [← (IsAlgClosed.splits P).natDegree_eq_card_roots, hd]

instance : Finite f.F := Nat.finite_of_card_ne_zero (by rw [card_F]; exact f.q_pos.ne')

theorem fixed_lift (x : f.F) : ∃ y, f.red y = f.incl x ∧ f.σR y = y := by
  have hp : (f.incl x)^f.q = f.incl x := (f.fixedField_mem _).mp x.property
  obtain ⟨y,hy,hy'⟩ := f.lift_root _ f.monic (f.incl x) (by simpa using sub_eq_zero.mpr hp)
  refine ⟨y,hy,?_⟩
  have hy2 : (X^f.q - X : f.R[X]).eval (f.σR y) = 0 := by
    simpa using congrArg f.σR hy'
  refine eq_of_eval_eq_zero_of_not_isUnit_sub hy2 hy' ?_ ?_
  · have h : f.red (f.σR y) = f.red y :=
      (RingHom.congr_fun f.red_σR y).trans (by
        rw [RingHom.comp_apply, hy, f.σk_apply, hp])
    rw [← isUnit_map_iff f.red, map_sub,h,sub_self]
    exact not_isUnit_zero
  · rw [← isUnit_map_iff f.red, ← eval_map_apply, ← derivative_map,
      Polynomial.map_sub, Polynomial.map_pow, map_X, deriv]
    simp

open Filter
open scoped nonZeroDivisors
attribute [local instance high] kalg

theorem eventually_gen (x : K) : ∀ᶠ f in filter, x ∈ f.gen.range := by
  obtain ⟨m,hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
    ℤ⁰ x (show IsIntegral ℚ x from Algebra.IsIntegral.isIntegral x)
  have hm0 := nonZeroDivisors.ne_zero m.property
  filter_upwards [tendsto_p.eventually (eventually_gt_atTop (m:ℤ).natAbs)] with f hf
  have hu : IsUnit ((m:ℤ) : f.R) := by
    rw [← isUnit_map_iff f.red, map_intCast, isUnit_iff_ne_zero, Ne, CharP.intCast_eq_zero_iff _ f.p]
    intro hd
    have hd := Int.natAbs_dvd_natAbs.mpr hd
    rw [Int.natAbs_natCast] at hd
    exact hf.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hm0) hd)
  have h : IsIntegral f.R (m • x) := hm.tower_top
  obtain ⟨y,hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
  obtain ⟨z,rfl⟩ := (hu.dvd : _ ∣ y)
  rw [map_mul, map_intCast] at hy
  change _ = (m:ℤ) • x at hy
  rw [zsmul_eq_mul] at hy
  exact ⟨z, mul_left_cancel₀ (Int.cast_ne_zero.mpr hm0) hy⟩

theorem lift_gen {A : Type} [CommRing A] (a : A →+* K)
    (ha : ∀ x, a x ∈ f.gen.range) : ∃ i : A →+* f.R, f.gen.comp i = a := by
  choose i hi using ha
  exact ⟨{ toFun := i
           map_one' := f.gen_injective (by rw [hi, map_one, map_one])
           map_zero' := f.gen_injective (by rw [hi, map_zero, map_zero])
           map_mul' := fun x y => f.gen_injective (by rw [hi, map_mul, map_mul, hi, hi])
           map_add' := fun x y => f.gen_injective (by rw [hi, map_add, map_add, hi, hi]) },
    RingHom.ext hi⟩

variable {A : Type} [CommRing A] [Algebra.FiniteType ℤ A]

private theorem finite_generate (A : Type) [CommRing A] [Algebra.FiniteType ℤ A] :
    ∃ s : Finset A, ∀ D : Subring A, (∀ x ∈ s, x ∈ D) → ∀ x : A, x ∈ D := by
  obtain ⟨s,hs⟩ := Algebra.FiniteType.out (R := ℤ) (A := A)
  rw [Algebra.adjoin_int] at hs
  refine ⟨s, fun D h x => ((Subring.closure_le (s := (s : Set A)) (t := D)).mpr (fun _ => h _)) ?_⟩
  change x ∈ subalgebraOfSubring (Subring.closure (s : Set A))
  rw [hs]
  trivial

open scoped Topology in
theorem eventually_fixed_comp (a : A →+* K) :
    ∀ᶠ g : GalAbs ℚ in 𝓝 1, g.toRingHom.comp a = a := by
  obtain ⟨s,hs⟩ := finite_generate A
  have : ∀ᶠ g : GalAbs ℚ in 𝓝 1, ∀ x ∈ s, g (a x) = a x :=
    (eventually_all_finset _).mpr fun _ _ => eventually_fixed _
  exact this.mono fun g hg => RingHom.ext (hs (RingHom.eqLocus _ _) hg)

theorem eventually_lift_fixed (a : A →+* K) :
    ∀ᶠ f in filter, ∃ i : A →+* f.R, f.gen.comp i = a ∧ f.σR.comp i = i := by
  obtain ⟨s,hs⟩ := finite_generate A
  have : ∀ᶠ f in filter, ∀ x ∈ s, a x ∈ f.gen.range :=
    (eventually_all_finset _).mpr fun _ _ => eventually_gen _
  filter_upwards [this, tendsto_g.eventually (eventually_fixed_comp a)] with f hf hσ
  obtain ⟨i,rfl⟩ := f.lift_gen a (hs (f.gen.range.comap a) hf)
  refine ⟨i,rfl,RingHom.ext fun x => f.gen_injective ?_⟩
  exact (RingHom.congr_fun f.gen_σR _).trans (RingHom.congr_fun hσ x)

theorem eventually_unit_lift (x : K) (hx : x ≠ 0) :
    ∀ᶠ f in filter, ∀ y, f.gen y = x → IsUnit y := by
  filter_upwards [eventually_gen x⁻¹] with f h y hy
  obtain ⟨z,hz⟩ := h
  exact isUnit_iff_exists_inv.mpr ⟨z, f.gen_injective (by rw [map_mul,hy,hz,map_one,mul_inv_cancel₀ hx])⟩

theorem exists_power_R (n : ℕ) (hn : 0 < n) :
    ∃ a : f.R →+* (f.power n hn).R, (f.power n hn).gen.comp a = f.gen :=
  ⟨RingHom.id _, rfl⟩

end BSD.Weight.Fr

end OAI.NumberTheory.BirchSwinnertonDyer
