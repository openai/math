module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Conductor.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Root
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalResidue
public import OAI.NumberTheory.BirchSwinnertonDyer.Frobenius
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalDegree


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Conductor

open IntermediateField
open Nat (Primes)

open BSD BSD.Common IsLocalRing
open scoped LocalNorm

attribute [local instance_reducible] Primes

variable (q : Primes) {n : ℕ} [NeZero n]

private abbrev Ω (q : Primes) := AlgebraicClosure ℚ_[q.val]

private abbrev ι : AlgebraicClosure ℚ →+* Ω q :=
  (ratPlace q).prolong.toRingHom

theorem micro_pow_val (a : ZMod n) : (micro ℚ a : AlgebraicClosure ℚ) ^ n = 1 := by
  rw [← Units.val_pow_eq_pow_val, micro_pow]; rfl

private theorem ι_pow (a : ZMod n) : ι q (micro ℚ a) ^ n = 1 := by
  rw [← map_pow, micro_pow_val, map_one]

def microInt (a : ZMod n) : LocalInt (AlgebraicClosure ℚ_[q.val]) :=
  ⟨(ratPlace q).prolong (micro ℚ a), by
    change ‖ι q (micro ℚ a)‖ ≤ 1
    by_contra! h
    have hh := one_lt_pow₀ h (NeZero.ne n)
    rw [← norm_pow, ι_pow, norm_one] at hh
    exact lt_irrefl _ hh⟩

def microRes (a : ZMod n) : LocalRes (AlgebraicClosure ℚ_[q.val]) :=
  residue _ (microInt q a)

theorem microRes_zero : microRes q (0 : ZMod n) = 1 := by
  have h : microInt q (0 : ZMod n) = 1 := by
    ext1
    change ι q (micro ℚ _) = 1
    simp
  rw [microRes, h, map_one]

theorem microRes_add (a b : ZMod n) :
    microRes q (a+b) = microRes q a * microRes q b := by
  have h : microInt q (a+b) = microInt q a * microInt q b := by
    ext1
    change ι q (micro ℚ _) = ι q _ * ι q _
    rw [micro_add, Units.val_mul, map_mul]
  unfold microRes
  rw [h, map_mul]

theorem microRes_injective (h : ¬ q.val ∣ n) :
    Function.Injective (microRes q (n := n)) := by
  have hn : ‖(n : Ω q)‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[q.val] _), norm_algebraMap',
      Padic.norm_natCast_eq_one_iff]
    exact q.prop.coprime_iff_not_dvd.mpr h
  intro a b hab
  apply micro_injective ℚ
  apply Units.ext
  apply (ι q).injective
  exact roots_eq hn (ι_pow q a) (ι_pow q b)
    (show ‖microInt q a - microInt q b‖ < 1 from LocalInt.residue_eq.mp hab)

theorem microRes_nsmul (k : ℕ) (a : ZMod n) :
    microRes q (k • a) = microRes q a ^ k := by
  induction k with
  | zero => rw [zero_smul, microRes_zero, pow_zero]
  | succ k ih => rw [succ_nsmul, microRes_add, ih, pow_succ]

theorem microRes_primitive (h : ¬ q.val ∣ n) :
    IsPrimitiveRoot (microRes q (1 : ZMod n)) n := by
  have t (i : ℕ) : microRes q (1 : ZMod n) ^ i = 1 ↔ n ∣ i := by
    rw [← microRes_nsmul, nsmul_eq_mul, mul_one, ← microRes_zero q (n := n),
      (microRes_injective q h).eq_iff, ZMod.natCast_eq_zero_iff]
  exact ⟨(t n).mpr dvd_rfl, fun i => (t i).mp⟩

private def toResidue : ZMod q.val →+* LocalRes (Ω q) :=
  letI := charP_localRes (Ω q) q.val
  ZMod.castHom (dvd_refl _) _

theorem exists_power (h : 2*n ∣ q.val - 1) :
    ∃ χ : Character q n, ∀ x : (ZMod q.val)ˣ,
      microRes q (χ x) = ZMod.cast x.val ^ ((q.val - 1) / n) := by
  obtain ⟨x, hx⟩ := IsCyclic.exists_monoid_generator (α := (ZMod q.val)ˣ)
  have ho : orderOf x = q.val - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers, Nat.card_units, Nat.card_zmod]
    intro y
    obtain ⟨i, rfl⟩ := hx y
    exact ⟨(i : ℤ), zpow_natCast ..⟩
  obtain ⟨χ, hχ⟩ := Character.exists_generator h x ho
  have hz : IsPrimitiveRoot (toResidue q x ^ ((q.val - 1) / n)) n := by
    rw [← map_pow]
    refine IsPrimitiveRoot.map_of_injective ?_ (toResidue q).injective
    rw [IsPrimitiveRoot.iff_orderOf, ← Units.val_pow_eq_pow_val, orderOf_units, ← ho]
    exact orderOf_pow_orderOf_div (orderOf_pos x).ne' (ho.symm ▸ χ.dvd)
  have hm := microRes_primitive q (Nat.not_dvd_of_pos_of_lt χ.pos χ.lt)
  obtain ⟨i, -, hi⟩ := hm.eq_pow_of_pow_eq_one hz.pow_eq_one
  have u : IsUnit (i : ZMod n) := by
    rwa [ZMod.isUnit_iff_coprime, ← hm.pow_iff_coprime χ.pos, hi]
  have s : χ.scale u.unit x = i • (1 : ZMod n) := by
    rw [Character.scale_apply, hχ, nsmul_eq_mul]
    rfl
  refine ⟨χ.scale u.unit, fun y => ?_⟩
  change _ = toResidue q y ^ _
  obtain ⟨k, hk⟩ := hx y
  rw [← (show x ^ k = y from hk), Character.apply_pow, s, microRes_nsmul, microRes_nsmul,
    hi, Units.val_pow_eq_pow_val, map_pow, pow_right_comm]

/-- The power residue character with the prolongation picked at q. -/
def power (q) (n : ℕ) [NeZero n] (h : 2*n ∣ q.val - 1) : Character q n :=
  (exists_power q h).choose

variable {q}

theorem power_formula (h : 2*n ∣ q.val - 1) (x : (ZMod q.val)ˣ) :
    microRes q (power q n h x) = ZMod.cast x.val ^ ((q.val - 1) / n) :=
  (exists_power q h).choose_spec x

theorem exists_motion (g : GalAbs ℚ) {b : ℕ} {r : AlgebraicClosure ℚ} (hr : r ^ n = b) :
    ∃ a : ZMod n, g r = (micro ℚ a : AlgebraicClosure ℚ) * r := by
  by_cases h : r = 0
  · exact ⟨0, by simp [h]⟩
  let u := Units.mk0 (g r / r) (div_ne_zero ((map_ne_zero_iff _ g.injective).mpr h) h)
  have t : u ^ n = 1 := by
    ext1
    change (g r / r) ^ n = 1
    rw [div_pow, div_eq_iff (pow_ne_zero n h), ← map_pow, hr, map_natCast, one_mul]
  obtain ⟨a, ha⟩ := exists_micro t
  exact ⟨a, by rw [ha]; exact (div_mul_cancel₀ _ h).symm⟩

theorem power_frob (h : 2*n ∣ q.val - 1)
    (b : ℕ) (x : (ZMod q.val)ˣ) (hx : x.val = b)
    (r : AlgebraicClosure ℚ) (hr : r ^ n = b) :
    (ratPlace q).arithFrob r = (micro ℚ (power q n h x) : AlgebraicClosure ℚ) * r := by
  let χ := power q n h
  obtain ⟨a, ha⟩ := exists_motion (ratPlace q).arithFrob hr
  have t : ι q r ^ n = b := by rw [← map_pow, hr, map_natCast]
  let y : LocalInt (AlgebraicClosure ℚ_[q.val]) := ⟨ι q r, by
    change ‖ι q r‖ ≤ 1
    by_contra! h
    have s := one_lt_pow₀ h (NeZero.ne n)
    rw [← norm_pow, t] at s
    exact (LocalInt.norm_le_one (b : LocalInt (Ω q))).not_gt s⟩
  have ypow : residue _ y ^ n = toResidue q x := by
    rw [hx, map_natCast, ← map_pow, show y ^ n = b from Subtype.ext t, map_natCast]
  have yne : residue _ y ≠ 0 := by
    intro hy
    rw [hy, zero_pow χ.pos.ne'] at ypow
    exact (x.isUnit.map (toResidue q)).ne_zero ypow.symm
  have yf : localFrob ℚ_[q.val] • y = microInt q a * y := by
    ext1
    change localFrob ℚ_[q.val] (ι q r) = ι q _ * ι q r
    rw [← map_mul, ← ha]
    exact (Place.loc_apply (.finite (ratPlace q)) _ r).symm
  have ya : residue _ y ^ q.val = microRes q a * residue _ y := by
    have s := (isLocalArithFrob_iff_residue ..).mp (localFrob_spec ℚ_[q.val]) (residue _ y)
    rw [← LocalInt.residue_smul, yf, map_mul, card_localRes_padic] at s
    exact s.symm
  have he : a = power q n h x := by
    apply microRes_injective q (Nat.not_dvd_of_pos_of_lt χ.pos χ.lt)
    apply mul_right_cancel₀ yne
    rw [← ya, power_formula]
    change _ = toResidue q x ^ _ * _
    rw [← ypow, ← pow_mul, Nat.mul_div_cancel' χ.dvd, ← pow_succ,
      Nat.sub_add_cancel q.prop.one_lt.le]
  rw [ha, he]

section Kummer

variable (p : Primes) (s : Finset Primes)

private theorem norm_descent (x : AlgebraicClosure ℚ) (y : ℕ)
    (hx : x ^ p.val = y) (hf : ∀ g, cycMod ℚ p.val g = 1 → g x = x) :
    ∃ z : ℚ, z ^ p.val = (y : ℚ) ^ (p.val - 1) := by
  let ζ : AlgebraicClosure ℚ := micro ℚ (1 : ZMod p.val)
  let E := ℚ⟮ζ⟯
  have h : IsPrimitiveRoot ζ p.val := primitive_micro_val ..
  have : IsCyclotomicExtension {p.val} ℚ E :=
    h.intermediateField_adjoin_isCyclotomicExtension ℚ
  have he : x ∈ E := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup E, mem_fixedField_iff]
    intro g hg
    apply hf
    ext1
    rw [Units.val_one, cycMod_unique g h, ZMod.val_one, pow_one]
    exact (E.mem_fixingSubgroup_iff _).mp hg _ (mem_adjoin_simple_self _ ζ)
  let w : E := ⟨x, he⟩
  have hw : w ^ p.val = algebraMap ℚ E y := by
    apply E.val.injective
    rw [map_pow, map_natCast, map_natCast]
    exact hx
  use Algebra.norm ℚ w
  rw [← map_pow, hw, Algebra.norm_algebraMap, IsCyclotomicExtension.finrank E
    (Polynomial.cyclotomic.irreducible_rat p.prop.pos), Nat.totient_prime p.prop]

variable (r : s → AlgebraicClosure ℚ)

private theorem root_independence (hr : ∀ i, r i ^ p.val = i.val.val)
    (c : s → ZMod p.val) (hf : ∀ g, cycMod ℚ p.val g = 1 →
      g (∏ i, r i ^ (c i).val) = ∏ i, r i ^ (c i).val) :
    ∀ i, c i = 0 := by
  let y : ℕ := ∏ i : s, i.val.val ^ (c i).val
  have hx : (∏ i, r i ^ (c i).val) ^ p.val = y := by
    rw [← Finset.prod_pow]
    unfold y
    rw [Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro i _
    rw [pow_right_comm, hr, Nat.cast_pow]
  obtain ⟨z, hz⟩ := norm_descent p _ _ hx hf
  intro i
  have hi : y.factorization i.val.val = (c i).val := by
    unfold y
    rw [Nat.factorization_prod, Finsupp.finsetSum_apply,
      Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp [Nat.factorization_pow, i.val.prop.factorization]
    · intro j _ h
      have hne : j.val.val ≠ i.val.val := fun e => h (Subtype.ext (Subtype.ext e))
      simp [Nat.factorization_pow, j.val.prop.factorization, hne]
    · exact fun j _ => pow_ne_zero _ j.val.prop.ne_zero
  have e := congrArg (padicValRat i.val.val) hz
  rw [padicValRat.pow, padicValRat.pow, padicValRat.of_nat,
    ← Nat.factorization_def y i.val.prop, hi] at e
  have E := congrArg (fun z : ℤ => (z : ZMod p.val)) e
  simpa [Nat.cast_sub p.prop.one_lt.le] using E.symm

/-- The independent shifts on p-th roots of distinct primes can all
be realized fixing the p-th roots of unity. -/
theorem kummer_freedom (hr : ∀ i, r i ^ p.val = i.val.val)
    (a : s → ZMod p.val) :
    ∃ g : GalAbs ℚ, cycMod ℚ p.val g = 1 ∧
      ∀ i, g (r i) = (micro ℚ (a i) : AlgebraicClosure ℚ) * r i := by
  let S : AddSubmonoid (s → ZMod p.val) :=
    { carrier := {a | ∃ g : GalAbs ℚ, cycMod ℚ p.val g = 1 ∧
        ∀ i, g (r i) = (micro ℚ (a i) : AlgebraicClosure ℚ) * r i}
      zero_mem' := ⟨1, map_one _, by simp⟩
      add_mem' := by
        rintro a b ⟨g, hg, h⟩ ⟨f, hf, t⟩
        exact ⟨f*g, by rw [map_mul, hf, hg, one_mul], fun i => by
          change f (g _) = _; rw [h, map_mul, t, galois_micro, hf,
            Units.val_one, one_mul, ← mul_assoc, Pi.add_apply, micro_add, Units.val_mul]⟩ }
  let V : Submodule (ZMod p.val) (s → ZMod p.val) :=
    { S with
      smul_mem' := by
        intro x b hb
        rw [← ZMod.natCast_zmod_val x, Nat.cast_smul_eq_nsmul]
        exact S.nsmul_mem hb _ }
  change a ∈ V
  by_contra hne
  obtain ⟨f, hfa, hf⟩ := Submodule.exists_le_ker_of_notMem hne
  let c (i : s) := f (Pi.single i 1)
  have rep (b) : ∑ i, c i * b i = f b := by
    conv_rhs => rw [← Finset.univ_sum_single b, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold c
    rw [mul_comm, ← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
  suffices hc : ∀ i, c i = 0 from hfa (by simp [← rep, hc])
  apply root_independence p s r hr
  intro g hg
  choose b hb using fun i => exists_motion g (hr i)
  have e : f b = 0 := hf (show b ∈ V from ⟨g, hg, hb⟩)
  have m (u : Finset (↥s)) : (∏ i ∈ u, (micro ℚ (b i) : AlgebraicClosure ℚ) ^ (c i).val) =
      (micro ℚ (∑ i ∈ u, c i * b i) : AlgebraicClosure ℚ) := by
    induction u using Finset.induction_on with
    | empty => simp
    | @insert i u hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, micro_add, Units.val_mul, micro_mul,
        Units.val_pow_eq_pow_val, ih]
  simp only [map_prod, map_pow, hb, mul_pow, Finset.prod_mul_distrib]
  rw [m, rep, e, micro_zero, Units.val_one, one_mul]

end Kummer

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Conductor
