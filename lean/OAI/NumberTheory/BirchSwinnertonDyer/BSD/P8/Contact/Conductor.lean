module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Contact.Formula
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Br.Accessor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT.Reciprocity
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldWeights

/-!
# The local conductors

We use the finite part of the conductor, via precision of the norm
symbols on units. Its exponents are positive exactly at the ramified
primes. They are at least two in the wild case (n a power of p).
The power of p to use in D also involves vₚ(n).

We make some definitions in terms of the character (without fixing a
wheel), since we will have to choose a suitable elliptic curve and wheel
using these definitions.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Contact

open BSD.Common Cubic _root_.CategoryTheory CategoryTheory AlgebraicGeometry


open Function

variable {A : AV ℚ} {n : ℕ} [NeZero n]
variable (W : Wheel A n) (ψ : Br.Char ℚ) (p : Nat.Primes)

def Calm := (ratPlace p).inertia ≤ ψ.hom.ker

lemma calm : Calm W.weight p ↔ W.Unram p := by
  unfold Calm Wheel.Unram
  refine forall_congr' fun σ => imp_congr_right fun _ => ?_
  rw [W.weight.mem_ker, W.weight_val, map_eq_zero_iff _ (QModZ.ofZMod_injective n)]

lemma calm_tail : ∀ᶠ p in Filter.cofinite, Calm ψ p :=
  FPlace.eventually_inertia_le ψ.open_ker

lemma ram_finite : {p | ¬ Calm ψ p}.Finite := calm_tail ψ

def ram := (ram_finite ψ).toFinset

lemma mem_ram : p ∈ ram W.weight ↔ ¬ W.Unram p := by
  simp [ram,calm]


def Agree (c : ℕ) : Prop :=
  ∀ s t : (O p)ˣ, cut p c s = cut p c t →
    let H := fun (s : (O p)ˣ) =>
      Br.bhn.inv ℚ_[p] ((ψ.restrict (E := ℚ_[p]) (finite p).prolong).symbol (incU p s))
    H s = H t

def conductor := sInf {c | Agree ψ p c}

lemma agree_iff (c : ℕ) :
    Agree W.weight p c ↔ ∀ s t : (O p)ˣ, cut p c s = cut p c t →
      W.symbol (finite p) (incU p s) = W.symbol (finite p) (incU p t) := Iff.rfl

lemma agree_depth {c : ℕ} (hc : Thick p n c) : Agree W.weight p (depth p n c) := by
  rw [agree_iff]
  intro s t h
  let j := Units.map (cut p (depth p n c)).toMonoidHom
  have e : j (s/t) = 1 := by rw [map_div, div_eq_one]; exact Units.ext h
  obtain ⟨x,hx⟩ := lift_unit p hc (s/t) (congrArg Units.val e)
  erw [← sub_eq_zero, ← W.symbol_div, ← map_div (incU p), ← hx, map_pow,
    W.symbol_pow, W.nsmul_symbol]

theorem agree : Agree W.weight p (conductor W.weight p) :=
  Nat.sInf_mem (s := {c | Agree W.weight p c})
    ⟨_, agree_depth W p (c := 2) ⟨by decide, fun _ => le_rfl⟩⟩

lemma conductor_le {c} (h : Agree ψ p c) : conductor ψ p ≤ c := Nat.sInf_le h

lemma symbol_one (v : Place ℚ) : W.symbol v 1 = 0 := by simpa using W.symbol_div v 1 1

lemma unram_iff : W.Unram p ↔ ∀ s, W.symbol (finite p) (incU p s) = 0 := by
  rw [← calm,Calm, ← Br.unram_finite,
    Br.Char.unram_iff_units (F := ℚ_[p])]
  simp only [Wheel.symbol]
  constructor
  · intro h s
    erw [h _ (PadicInt.isUnit_iff.mp s.isUnit), map_zero]
  · intro h x hx
    let a : ℤ_[p] := ⟨x,hx.le⟩
    obtain ⟨s,e⟩ := PadicInt.isUnit_iff.mpr (show ‖a‖ = 1 from hx)
    obtain rfl : incU p s = x := Units.ext (congrArg Subtype.val e)
    apply (Br.bhn.bijective_local ℚ_[p]).1
    rw [map_zero]; exact h s

theorem conductor_zero : conductor W.weight p = 0 ↔ W.Unram p := by
  rw [unram_iff]
  constructor
  · intro h s
    have g := agree W p
    rw [h, agree_iff] at g
    have j : (1 : Level p 0) = 0 := by simpa using vanishes p (D := 1) (c := 0) (by simp)
    have := subsingleton_of_zero_eq_one j.symm
    rw [g s 1 (Subsingleton.elim ..),map_one,symbol_one]
  · exact fun h => Nat.eq_zero_of_le_zero (conductor_le _ _ (fun s t _ => (h s).trans (h t).symm))

lemma cut_one_unit (s : (O p)ˣ) :
    cut p 1 (s^(p.val - 1) : (O p)ˣ) = cut p 1 1 := by
  rw [← sub_eq_zero, ← map_sub]
  have := complete p
  apply (Neron.Congruence.mk_eq_zero _ _ _).mpr
  rw [pow_one, ← Ideal.mem_span_singleton]
  change _ ∈ Ideal.span {(p.val : ℤ_[p])}
  rw [← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker]
  change modP p _ = 0
  rw [map_sub,Units.val_pow_eq_pow_val,map_pow,map_one,
    ZMod.pow_card_sub_one_eq_one (s.isUnit.map (modP p)).ne_zero, sub_self]

lemma unram_of_one (cop : n.Coprime (p.val - 1)) (h : Agree W.weight p 1) :
    W.Unram p := by
  rw [unram_iff]
  rw [agree_iff] at h
  intro s
  erw [← one_smul ℕ (W.symbol _ _), ← cop, gcd_nsmul_eq_zero,
      ← W.symbol_pow _ _ (p.val - 1), ← map_pow (incU p),
      h _ 1 (cut_one_unit p s),map_one,symbol_one]
  exact ⟨W.nsmul_symbol .., rfl⟩

omit [NeZero n] in
lemma prime_power {ℓ : ℕ} (hn : IsPrimePow n) (hp : ℓ.Prime) (hd : ℓ ∣ n) :
    ∃ k, n = ℓ ^ k := by
  obtain ⟨q,k,hq,-,rfl⟩ := (isPrimePow_nat_iff _).mp hn
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hd)
  exact ⟨_,rfl⟩

lemma thick (hn : IsPrimePow n) (h : ¬ W.Unram p) :
    Thick p n (conductor W.weight p) := by
  have hp : conductor W.weight p ≠ 0 := mt (conductor_zero W p).mp h
  refine ⟨Nat.pos_of_ne_zero hp, fun hd => ?_⟩
  by_contra! hlt
  have e : conductor W.weight p = 1 := by omega
  refine h (unram_of_one W p ?_ (e ▸ agree W p))
  obtain ⟨k,r⟩ := prime_power hn p.prop hd
  rw [r]
  have := p.prop.two_le
  exact (p.prop.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).pow_left k

lemma not_two (hn : Odd n) (h : ¬ W.Unram p) : ¬ p.val ∣ 2 := by
  intro d
  have e := (Nat.prime_dvd_prime_iff_eq p.prop Nat.prime_two).mp d
  have hp : ¬ p.val ∣ n := by rw [e,← even_iff_two_dvd]; exact Nat.not_even_iff_odd.mpr hn
  have H := agree_depth W p (c := 1) ⟨by decide, fun h => (hp h).elim⟩
  rw [depth,Nat.factorization_eq_zero_of_not_dvd hp,add_zero] at H
  exact h (unram_of_one W p (by simp [e]) H)

def modulus (ψ : Br.Char ℚ) (n : ℕ) :=
  ∏ p ∈ ram ψ, p.val ^ depth p n (conductor ψ p)

omit [NeZero n] in
lemma modulus_pos : 0 < modulus ψ n := Finset.prod_pos fun p _ => pow_pos p.prop.pos _

lemma depth_dvd (h : ¬ W.Unram p) :
    p.val ^ depth p n (conductor W.weight p) ∣ modulus W.weight n :=
  Finset.dvd_prod_of_mem _ ((mem_ram W p).mpr h)

lemma dvd_modulus : p.val ∣ modulus W.weight n ↔ ¬ W.Unram p := by
  constructor
  · intro d
    obtain ⟨q,hq,dq⟩ := (Prime.dvd_finsetProd_iff p.prop.prime _).mp d
    obtain rfl : p = q := Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.prop q.prop).mp
      (p.prop.dvd_of_dvd_pow dq))
    exact (mem_ram W p).mp hq
  · intro h
    refine dvd_trans (dvd_pow_self _ ?_) (depth_dvd W p h)
    simp [depth,conductor_zero,h]

/-!
## Artin values

For b coprime to the conductor we need the sum of the Frobenius
contributions. To prescribe it we use that in the prime-power case
the character takes a generator value at some unramified prime away
from 2; here we use Frobenius detection (a character trivial on
almost all Frobenii is trivial).
-/

def frobenius := ψ.val (ratPlace p).arithFrob

def digit (b : ℕ) : Place ℚ → QModZ
  | .finite p => b.factorization p.p.val • frobenius ψ p
  | .infinite _ => 0

def artin (b : ℕ) := ∑ᶠ v, digit ψ b v

lemma artin_power (e : ℕ) : artin ψ (p.val^e) = e • frobenius ψ p := by
  rw [artin,finsum_eq_single _ (finite p)]
  · change (p.val^e).factorization p.val • _ = _
    simp [Nat.factorization_pow,p.prop.factorization]
  · rintro (q|i) h
    · have d : p.val ≠ q.p.val := fun e => h (congrArg _ (Subtype.ext e.symm))
      simp [digit,Nat.factorization_pow,p.prop.factorization,d]
    · rfl

variable {b : ℕ}

lemma digit_zero (h : ¬ p.val ∣ b) : digit ψ b (finite p) = 0 := by
  change b.factorization p.val • _ = _
  rw [Nat.factorization_eq_zero_of_not_dvd h,zero_smul]

lemma digit_support (b : ℕ) : (support (digit ψ b)).Finite := by
  have s := b.factorization.support.finite_toSet.preimage
    (f := fun q : Nat.Primes => q.val) Subtype.val_injective.injOn
  refine (s.image finite).subset ?_
  rintro (p|i) h
  · refine ⟨p, ?_, rfl⟩
    change p.p.val ∈ b.factorization.support
    refine Finsupp.mem_support_iff.mpr fun g => h ?_
    rw [digit,g,zero_smul]
  · exact (h rfl).elim

abbrev atPlace (v : Place ℚ) := Units.map (algebraMap ℚ v.Completion).toMonoidHom

def coin (hb : 0 < b) : ℚˣ := Units.mk0 b (by positivity)

lemma coin_value (v : Place ℚ) (hb : 0 < b) :
    (atPlace v (coin hb)).val = b :=
  map_natCast (algebraMap ℚ v.Completion) _

lemma read_digit (h : W.Unram p) (hb : 0 < b) :
    W.symbol (finite p) (atPlace _ (coin hb)) = digit W.weight b (finite p) := by
  let x := atPlace (finite p) (coin hb)
  have e : ((LocalFld.ord (ratPlace p).Completion) x).toAdd = b.factorization p.val := by
    rw [← Br.norm_iff,FPlace.localDegree_rat,pow_one,coin_value]
    change ‖(b : ℚ_[p])‖ = _
    rw [Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast hb.ne'),Padic.valuation_natCast,
        Nat.factorization_def b p.prop]
    rfl
  rw [Wheel.symbol,Br.bhn_eq]
  exact (Br.frob_formula _ _ ((calm W p).mpr h) x).trans
    (by rw [e,natCast_zsmul]; rfl)

open Filter

lemma primitive_frequently (surj : Surjective W.χm) (hn : IsPrimePow n) :
    ∃ᶠ p in cofinite, addOrderOf (frobenius W.weight p) = n := by
  obtain ⟨ℓ,k,hℓ,hk,e⟩ := (isPrimePow_nat_iff _).mp hn
  cases k with
  | zero => omega
  | succ k =>
    have : Fact ℓ.Prime := ⟨hℓ⟩
    let m : CFT.GChar ℚ := ⟨W.weight.hom,W.weight.open_ker⟩
    intro h
    have d : n ∣ m.order := by
      obtain ⟨σ,s⟩ := surj 1
      have g : m.order • W.weight.val σ = 0 := m.pow_order σ
      rwa [W.weight_val,s,← map_nsmul,map_eq_zero_iff _ (QModZ.ofZMod_injective n),
          ← addOrderOf_dvd_iff_nsmul_eq_zero,ZMod.addOrderOf_one] at g
    have lt : ℓ^k < n := by rw [← e]; exact pow_lt_pow_right₀ hℓ.one_lt (by omega)
    apply Nat.not_dvd_of_pos_of_lt (pow_pos hℓ.pos _) lt
    refine d.trans (m.frob_order_dvd _ ?_)
    change ∀ᶠ p in cofinite, ℓ^k • frobenius W.weight p = 0
    filter_upwards [h] with p hp
    by_contra g
    apply hp
    refine (addOrderOf_eq_prime_pow g ?_).trans e
    rw [e,frobenius,W.weight_val,← map_nsmul,nsmul_eq_mul,
      ZMod.natCast_self,zero_mul,map_zero]

lemma primitive_prime (surj : Surjective W.χm) (hn : IsPrimePow n) :
    ∃ p, addOrderOf (frobenius W.weight p) = n ∧ W.Unram p ∧ Odd p.val := by
  let q : Nat.Primes := ⟨2,Nat.prime_two⟩
  refine ((primitive_frequently W surj hn).and_eventually ?_).exists
  filter_upwards [calm_tail W.weight,eventually_cofinite_ne q] with p hp e
  exact ⟨(calm W p).mp hp,p.prop.odd_of_ne_two fun h => e (Subtype.ext h)⟩

lemma big_multiple {x y : QModZ} (h : addOrderOf x = n) (hy : n • y = 0) (M : ℕ) :
    ∃ e, M ≤ e ∧ e • x = y := by
  have : Finite (AddSubgroup.zmultiples x) := Nat.finite_of_card_ne_zero (by
    rw [Nat.card_zmultiples,h]; exact NeZero.ne n)
  obtain ⟨z,hz⟩ : y ∈ AddSubgroup.zmultiples x := by
    rwa [Br.eq_torsion (AddSubgroup.zmultiples x),Nat.card_zmultiples,h,QModZ.mem_torsion]
  let a := (M:ℤ) + |z|
  let b := z + a * n
  have k : (M:ℤ) ≤ b := by
    have : (1:ℤ) ≤ n := by exact_mod_cast NeZero.pos n
    linarith [mul_le_mul_of_nonneg_left this (show 0 ≤ a by unfold a; positivity), neg_le_abs z]
  refine ⟨b.toNat, by omega, ?_⟩
  rw [← natCast_zsmul, Int.toNat_of_nonneg (by omega)]
  change z • x = y at hz
  unfold b
  rw [add_smul,hz,mul_smul,natCast_zsmul,← h,addOrderOf_nsmul_eq_zero,smul_zero,add_zero]

/-- Prescribe the Artin value at a large odd representative coprime to D. -/
theorem prescribe_artin (surj : Surjective W.χm) (hn : IsPrimePow n)
    {x : QModZ} (hx : n • x = 0) (M : ℕ) :
    ∃ b, M < b ∧ Odd b ∧ b.Coprime (modulus W.weight n) ∧ artin W.weight b = x := by
  obtain ⟨p,h,g,o⟩ := primitive_prime W surj hn
  obtain ⟨e,k,y⟩ := big_multiple h hx M
  exact ⟨p.val^e,k.trans_lt (Nat.lt_pow_self p.prop.one_lt),o.pow,
    (p.prop.coprime_iff_not_dvd.mpr (by rwa [dvd_modulus, not_not])).pow_left _,
    (artin_power ..).trans y⟩

lemma split (hn : Odd n) : W.Split infinity := by
  change ∀ σ : GalAbs ratInf.Completion, W.χm (ratInf.loc σ) = 0
  intro σ
  have e : σ^2 = 1 := by
    rcases ratInf.local_eq_or σ with h | h <;> rw [h]
    · exact one_pow _
    · exact ratInf.localConj_sq
  have sq : 2 • W.χm (ratInf.loc σ) = 0 := by
    rw [two_smul, ← W.χm_mul, ← map_mul, ← pow_two,e,map_one,W.χm_one]
  rw [← one_smul ℕ (W.χm _)]
  have g : n • W.χm (ratInf.loc σ) = 0 := by simp [nsmul_eq_mul]
  simpa [Nat.coprime_two_right.mpr hn] using (gcd_nsmul_eq_zero.mpr ⟨g,sq⟩)

lemma symbol_pos (u : ℝˣ) (h : 0 < (u : ℝ)) : W.symbol infinity u = 0 := by
  let s := Units.mk0 _ (Real.rpow_pos_of_pos h (n : ℝ)⁻¹).ne'
  have e : s ^ n = u := Units.ext (Real.rpow_inv_natCast_pow h.le (NeZero.ne _))
  rw [← e,W.symbol_pow,W.nsmul_symbol]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Contact
