module
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.Topology.MetricSpace.Ultra.Basic
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.GroupTheory.Sylow
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal

/-!
Counting Kummer classes with divisibility of the divisor.

In terms of subgroup indices. In effect: q-divisible divisor
↔ a lifting along q on ideals, and we count via its induced ideal
class and the residual units.
-/

@[expose] public noncomputable section

set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Rill
open Function Subgroup NumberField

private abbrev P (q : ℕ) (A : Type*) [CommGroup A] : Subgroup A :=
  (powMonoidHom q).range

section Index

variable {A B C T : Type*} [CommGroup A] [CommGroup B] [CommGroup C] [CommGroup T]
variable (q : ℕ)

private lemma mapPtop (f : A →* B) :
    (P q A).map f = f.range.map (powMonoidHom q) := by
  ext y
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, rfl⟩, (map_pow f x _).symm⟩
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, rfl⟩, map_pow f x _⟩

private lemma index_cut (H : Subgroup A) :
    (P q A).relIndex H * (P q (A ⧸ H)).index = (P q A).index := by
  have h := index_map (P q A) (QuotientGroup.mk' H)
  rw [mapPtop, QuotientGroup.ker_mk', QuotientGroup.range_mk', ← MonoidHom.range_eq_map,
    index_top, mul_one] at h
  change (P q _).index = _ at h
  rw [h, ← relIndex_sup_left H (P q A)]
  exact relIndex_mul_index le_sup_left

private lemma cut_pure (i : T →* A) (f : A →* B)
    (hi : Injective i) (h : i.range = f.ker) (hq : Injective (powMonoidHom q : B →* B)) :
    (P q A).comap i = P q T := by
  ext t
  rw [mem_comap]
  constructor
  · rintro ⟨x,hx⟩
    have hf : f (i t) = 1 := show i t ∈ f.ker by rw [← h]; exact ⟨_, rfl⟩
    obtain ⟨y,rfl⟩ : x ∈ i.range := by
      rw [h, MonoidHom.mem_ker]
      apply hq
      rw [map_one, ← hf, ← hx]
      exact (map_pow f x _).symm
    exact ⟨y, hi ((map_pow i y _).trans hx)⟩
  · rintro ⟨y,rfl⟩
    exact ⟨i y, (map_pow i y _).symm⟩

private lemma Vle (f : A →* B) : P q A ≤ (P q B).comap f := by
  rintro _ ⟨x,rfl⟩
  exact mem_comap.mpr ⟨f x, (map_pow f x _).symm⟩

private lemma free_cut (H : Subgroup A) [NeZero q] [Module.Free ℤ (Additive (A ⧸ H))] :
    (P q A).relIndex H = (P q H).index := by
  apply congrArg index
  refine cut_pure q _ (QuotientGroup.mk' H) Subtype.val_injective (by simp) ?_
  change Injective (fun x : Additive (A ⧸ H) => q • x)
  simpa using smul_right_injective (Additive (A ⧸ H))
    (show (q:ℤ) ≠ 0 from NeZero.ne _)

variable (A)

private lemma free_index [Module.Free ℤ (Additive A)] [Module.Finite ℤ (Additive A)] [NeZero q] :
    (P q A).index = q ^ Module.finrank ℤ (Additive A) := by
  let f : Additive A →ₗ[ℤ] Additive A := (q:ℤ) • LinearMap.id
  have h := f.range.natAbs_det_equiv (LinearEquiv.ofInjective f
    (smul_right_injective (Additive A) (show (q:ℤ) ≠ 0 from NeZero.ne _)))
  have he : f.range.toAddSubgroup = (P q A).toAddSubgroup := by
    ext
    simp [f, P]
    rfl
  change (LinearMap.det f).natAbs = f.range.toAddSubgroup.index at h
  rw [he, index_toAddSubgroup] at h
  rw [← h]
  unfold f
  rw [LinearMap.det_smul]
  simp

lemma card_ker [Finite A] (p : Nat.Primes) (n : ℕ)
    (h : (Nat.card A).factorization p.val ≤ n) :
    Nat.card (powMonoidHom (p.val ^ n) : A →* A).ker =
      p.val ^ (Nat.card A).factorization p.val := by
  let : Fact p.val.Prime := ⟨p.property⟩
  have hp : IsPGroup p.val (powMonoidHom (p.val ^ n) : A →* A).ker :=
    fun x => ⟨n, Subtype.ext x.2⟩
  obtain ⟨S,hS⟩ := hp.exists_le_sylow
  have hs := S.card_eq_multiplicity
  have hb : (S : Subgroup A) ≤ (powMonoidHom (p.val ^ n) : A →* A).ker := by
    obtain ⟨k,hk⟩ : Nat.card (S : Subgroup A) ∣ p.val ^ n := hs ▸ pow_dvd_pow _ h
    intro x hx
    have hz := pow_card_eq_one' (x := (⟨x,hx⟩ : (S : Subgroup A)))
    rw [MonoidHom.mem_ker, powMonoidHom_apply, hk, pow_mul]
    rw [show x ^ _ = 1 from congrArg Subtype.val hz, one_pow]
  rwa [le_antisymm hS hb]

end Index

open scoped nonZeroDivisors

variable (K : Type*) [Field K]

/-- Multiplicative group modulo q-th powers. -/
abbrev Modulus (q : ℕ) := Kˣ ⧸ (powMonoidHom q).range

def rise : (𝓞 K)ˣ →* Kˣ :=
  Units.map (algebraMap (𝓞 K) K : _ →* _)

def ray (q : ℕ) : (𝓞 K)ˣ →* Modulus K q :=
  (QuotientGroup.mk' _).comp (rise K)

variable [NumberField K]

/-- Classes with q-divisible divisor. -/
def V (q : ℕ) : Subgroup (Modulus K q) :=
  (((powMonoidHom q).range).comap (toPrincipalIdeal (𝓞 K) K)).map (QuotientGroup.mk' _)

open FractionalIdeal

lemma mem_V {q : ℕ} {x : Kˣ} :
    (x : Modulus K q) ∈ V K q ↔ ∃ I, toPrincipalIdeal (𝓞 K) K x = I ^ q := by
  change x ∈ (V K q).comap (QuotientGroup.mk' _) ↔ _
  rw [V, comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.mpr (Vle _ _), mem_comap,
    MonoidHom.mem_range]
  exact exists_congr fun _ => eq_comm

omit [NumberField K] in
lemma rise_inj : Injective (rise K) :=
  Units.map_injective (FaithfulSMul.algebraMap_injective _ _)

private lemma rise_range : (rise K).range = (toPrincipalIdeal (𝓞 K) K).ker := by
  ext x
  rw [MonoidHom.mem_range, MonoidHom.mem_ker, toPrincipalIdeal_eq_iff, Units.val_one,
    ← spanSingleton_one, eq_comm (a := spanSingleton _ _), spanSingleton_eq_spanSingleton]
  refine exists_congr fun u => ?_
  rw [Units.ext_iff, Units.smul_def, Algebra.smul_def, mul_one]
  rfl

private lemma ideal_inj (q : ℕ) [NeZero q] :
    Injective (powMonoidHom q : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* _) := by
  intro I J e
  have e' : I.val ^ q = J.val ^ q := congrArg Units.val e
  refine Units.ext ?_
  rw [← finprod_heightOneSpectrum_factorization' K I.ne_zero,
    ← finprod_heightOneSpectrum_factorization' K J.ne_zero]
  refine finprod_congr fun v => ?_
  have h := congrArg (count K v) e'
  rw [count_pow, count_pow] at h
  rw [mul_left_cancel₀ (show (q:ℤ) ≠ 0 from NeZero.ne _) h]

lemma ray_le (q : ℕ) : (ray K q).range ≤ V K q := by
  rintro _ ⟨u,rfl⟩
  have hu : rise K u ∈ (rise K).range := ⟨_, rfl⟩
  rw [rise_range, MonoidHom.mem_ker] at hu
  exact (mem_V K).mpr ⟨1, hu.trans (one_pow q).symm⟩

private lemma ray_ker (q : ℕ) [NeZero q] : (ray K q).ker = P q (𝓞 K)ˣ := by
  rw [← cut_pure q _ _ (rise_inj K) (rise_range K) (ideal_inj K q)]
  ext x
  exact QuotientGroup.eq_one_iff _

lemma ray_ker_eq (q : ℕ) [NeZero q] : (ray K q).ker = (powMonoidHom q).range := ray_ker K q

private lemma tors_index (q : ℕ) [NeZero q] :
    (P q (𝓞 K)ˣ).relIndex (Units.torsion K) =
      Nat.card (powMonoidHom q : Units.torsion K →* _).ker := by
  rw [free_cut]
  exact index_range

private lemma unit_index (q : ℕ) [NeZero q] :
    (P q (𝓞 K)ˣ).index =
      q ^ Units.rank K * Nat.card (powMonoidHom q : Units.torsion K →* _).ker := by
  rw [← index_cut q (Units.torsion K), free_index, Units.finrank_modTorsion,
    tors_index, mul_comm]


section
local notation "Fr" => (FractionalIdeal (𝓞 K)⁰ K)ˣ
local notation "Cl" => ClassGroup (𝓞 K)
local notation "principal" => toPrincipalIdeal (𝓞 K) K

/-- Fractional ideal to class group. -/
def ofFraction : Fr →* Cl :=
  ((ClassGroup.equiv (R := 𝓞 K) K).symm).toMonoidHom.comp (QuotientGroup.mk' _)

private lemma ker_ofFraction : (ofFraction K).ker = (principal).range := by
  unfold ofFraction
  rw [MonoidHom.ker_comp_of_injective, QuotientGroup.ker_mk']
  exact MulEquiv.injective _

private lemma ofFraction_principal (x : Kˣ) : ofFraction K (principal x) = 1 := by
  rw [← MonoidHom.mem_ker, ker_ofFraction]
  exact ⟨x, rfl⟩

variable (q : ℕ)

private def Division (z : V K q) (c : Cl) : Prop :=
  ∃ (x : Kˣ) (I : Fr), (x : Modulus K q) = z ∧ principal x = I ^ q ∧ ofFraction K I = c

private lemma div_exists (z : V K q) : ∃ c, Division K q z c := by
  obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective (powMonoidHom q : Kˣ →* _).range z.1
  change (x : Modulus K q) = _ at hx
  have hv : (x : Modulus K q) ∈ V K q := by rw [hx]; exact z.2
  obtain ⟨I, hI⟩ := (mem_V K).mp hv
  exact ⟨_, x, I, hx, hI, rfl⟩

variable [NeZero q]

private lemma div_unique (z : V K q) {a b} (ha : Division K q z a) (hb : Division K q z b) :
    a = b := by
  obtain ⟨x, I, hx, hI, rfl⟩ := ha
  obtain ⟨y, J, hy, hJ, rfl⟩ := hb
  have h : ((x/y : Kˣ) : Modulus K q) = 1 := by
    rw [QuotientGroup.mk_div, hx, hy, div_self']
  obtain ⟨t, ht⟩ := (QuotientGroup.eq_one_iff _).mp h
  have e : I / J = principal t := ideal_inj K q (by
    change (I / J)^q = (principal t)^q
    rw [div_pow, ← hI, ← hJ, ← map_div, ← map_pow]
    exact congrArg _ ht.symm)
  rw [← div_eq_one, ← map_div, e, ofFraction_principal]

/-- Class of the q-th root fractional ideal. -/
@[no_expose] def connect : V K q →* Cl where
  toFun z := (div_exists K q z).choose
  map_one' := div_unique K q _ (div_exists K q _).choose_spec
    ⟨1, 1, rfl, by simp, by simp⟩
  map_mul' z w := by
    refine div_unique K q _ (div_exists K q _).choose_spec ?_
    obtain ⟨x, I, hx, hI, hi⟩ := (div_exists K q z).choose_spec
    obtain ⟨y, J, hy, hJ, hj⟩ := (div_exists K q w).choose_spec
    exact ⟨x*y, I*J, by rw [QuotientGroup.mk_mul, hx, hy]; rfl,
      by rw [map_mul, hI, hJ, mul_pow], by rw [map_mul, hi, hj]⟩

private lemma connect_spec (z : V K q) : Division K q z (connect K q z) :=
  (div_exists K q z).choose_spec

lemma connect_eq (z : V K q) {x : Kˣ} {I : Fr} (hx : (x : Modulus K q) = z)
    (hI : principal x = I ^ q) :
    connect K q z = ofFraction K I :=
  div_unique K q _ (connect_spec ..) ⟨x, I, hx, hI, rfl⟩

lemma connect_range : (connect K q).range = (powMonoidHom q).ker := by
  ext c
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨x, I, -, hI, hi⟩ := connect_spec K q z
    rw [MonoidHom.mem_ker, ← hi, powMonoidHom_apply, ← map_pow, ← hI, ofFraction_principal]
  · intro hc
    have surj : Surjective (ofFraction K) :=
      (ClassGroup.equiv (R := 𝓞 K) K).symm.surjective.comp (QuotientGroup.mk'_surjective _)
    obtain ⟨I, rfl⟩ := surj c
    rw [MonoidHom.mem_ker, powMonoidHom_apply, ← map_pow, ← MonoidHom.mem_ker,
      ker_ofFraction] at hc
    obtain ⟨x, hx⟩ := hc
    exact ⟨⟨x, (mem_V K).mpr ⟨_, hx⟩⟩, connect_eq _ _ _ rfl hx⟩

lemma connect_trivial (z : V K q) :
    connect K q z = 1 ↔ z.1 ∈ (ray K q).range := by
  constructor
  · intro h
    obtain ⟨x, I, hx, hI, hi⟩ := connect_spec K q z
    rw [h, ← MonoidHom.mem_ker, ker_ofFraction] at hi
    obtain ⟨y, rfl⟩ := hi
    have h' : x/y^q ∈ (rise K).range := by
      rw [rise_range, MonoidHom.mem_ker, map_div, hI, map_pow, div_self']
    obtain ⟨u, hu⟩ := h'
    refine ⟨u, ?_⟩
    have hq : ((y^q : Kˣ) : Modulus K q) = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨y, rfl⟩
    change ((rise K u : Kˣ) : Modulus K q) = z
    rw [hu, QuotientGroup.mk_div, hx, hq, _root_.div_one]
  · rintro ⟨u, hu⟩
    have h : rise K u ∈ (principal).ker := by
      rw [← rise_range]
      exact ⟨u, rfl⟩
    rw [connect_eq K q z (x := rise K u) (I := 1) hu (by rw [one_pow]; exact h), map_one]

private lemma connect_ker :
    (connect K q).ker = (ray K q).range.subgroupOf (V K q) := by
  ext
  rw [MonoidHom.mem_ker, connect_trivial]
  rfl

end


lemma card_V (q : ℕ) [NeZero q] :
    Nat.card (V K q) = q ^ Units.rank K *
      Nat.card (powMonoidHom q : Units.torsion K →* _).ker *
      Nat.card (powMonoidHom q : ClassGroup (𝓞 K) →* _).ker := by
  rw [← card_mul_index (connect K q).ker, index_ker, connect_range, connect_ker,
    Nat.card_congr (subgroupOfEquivOfLe (ray_le K q)).toEquiv, ← index_ker, ray_ker, unit_index]

instance (q : ℕ) [NeZero q] : Finite (V K q) :=
  Nat.finite_of_card_ne_zero (by
    rw [card_V]
    exact mul_ne_zero (mul_ne_zero (NeZero.ne _) Nat.card_pos.ne') Nat.card_pos.ne')

variable (p : Nat.Primes)

lemma card_V_pow (n : ℕ)
    (ht : (Units.torsionOrder K).factorization p.val ≤ n)
    (hc : (classNumber K).factorization p.val ≤ n) :
    Nat.card (V K (p.val ^ n)) =
      p.val ^ (n * Units.rank K +
        (Units.torsionOrder K).factorization p.val + (classNumber K).factorization p.val) := by
  let : NeZero p.val := ⟨p.property.ne_zero⟩
  rw [classNumber, ← Nat.card_eq_fintype_card] at hc ⊢
  rw [card_V, card_ker _ p n ht, card_ker _ p n hc, Units.torsionOrder, pow_add,
    pow_add, pow_mul]

lemma card_image (H : Subgroup (𝓞 K)ˣ) (hi : H.index ≠ 0) {n : ℕ}
    (hn : H.index.factorization p.val ≤ n)
    (ht : (Units.torsionOrder K).factorization p.val ≤ n) :
    Nat.card (H.map (ray K (p.val ^ n))) * p.val ^ H.index.factorization p.val =
      p.val ^ (n * Units.rank K + (Units.torsionOrder K).factorization p.val) := by
  let : NeZero p.val := ⟨p.property.ne_zero⟩
  let := index_ne_zero_iff_finite.mp hi
  rw [← relIndex_ker, ray_ker, index_eq_card,
    ← card_ker _ p n hn, ← index_range,
    index_cut, unit_index, card_ker _ p n ht, Units.torsionOrder, pow_add, pow_mul]

lemma card_image_torsion {n : ℕ} (ht : (Units.torsionOrder K).factorization p.val ≤ n) :
    Nat.card ((Units.torsion K).map (ray K (p.val ^ n))) =
      p.val ^ (Units.torsionOrder K).factorization p.val := by
  let : NeZero p.val := ⟨p.property.ne_zero⟩
  rw [← relIndex_ker, ray_ker, tors_index, card_ker _ p n ht, Units.torsionOrder]

variable {K}

lemma mem_V_norm {q : ℕ} {x : Kˣ}
    {L : Type*} [NormedField L] [IsUltrametricDist L]
    (j : K →+* L) (hx : (x : Modulus K q) ∈ V K q) :
    ∃ y : Kˣ, ‖j x‖ = ‖j y‖ ^ q := by
  obtain ⟨I,hI⟩ := (mem_V K).mp hx
  have hm : 1 ∈ I.val * (I⁻¹).val := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    exact one_mem_one _
  obtain ⟨y,hy,z,hz,h⟩ : ∃ y ∈ I.val, ∃ z ∈ (I⁻¹).val, 1 ≤ ‖j (y*z)‖ := by
    by_contra! hn
    suffices ‖j 1‖ < 1 by simp at this
    refine FractionalIdeal.mul_induction_on (C := fun a => ‖j a‖ < 1) hm hn (fun a b ha hb => ?_)
    rw [map_add]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max ..) (max_lt ha hb)
  rw [map_mul, norm_mul] at h
  have ynz : y ≠ 0 := by rintro rfl; norm_num at h
  have bound {u : Kˣ} {J : (FractionalIdeal (𝓞 K)⁰ K)ˣ} {a : K}
      (e : toPrincipalIdeal (𝓞 K) K u = J ^ q) (ha : a ∈ J.val) :
      ‖j a‖ ^ q ≤ ‖j u‖ := by
    have allpow (n : ℕ) : a ^ n ∈ (J ^ n).val := by
      induction n with
      | zero => simp
      | succ _ ih => rw [pow_succ, pow_succ, Units.val_mul]; exact mul_mem_mul ih ha
    have hu := allpow q
    rw [← e, coe_toPrincipalIdeal, mem_spanSingleton] at hu
    obtain ⟨b,hb⟩ := hu
    rw [← norm_pow, ← map_pow, ← hb, Algebra.smul_def, map_mul, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (norm_le_one_of_integral_int (b.2.map j.toIntAlgHom))
  have bi := bound (u := x⁻¹) (by rw [map_inv, hI, inv_pow]) hz
  rw [Units.val_inv_eq_inv_val, map_inv₀, norm_inv, ← one_div,
    le_div_iff₀ (norm_pos_iff.mpr ((_root_.map_ne_zero j).mpr x.ne_zero))] at bi
  refine ⟨Units.mk0 y ynz, le_antisymm ?_ (bound hI hy)⟩
  calc
    ‖j x‖ ≤ (‖j y‖ * ‖j z‖)^q * ‖j x‖ :=
      le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ h)
    _ ≤ ‖j y‖^q := by rw [mul_pow, mul_assoc]; exact mul_le_of_le_one_right (by positivity) bi

private lemma boost_aux {A : Type*} [CommGroup A] {q : ℕ} {x : A}
    {H J : Subgroup A} (le : H ≤ J) (ord : ∀ k : ℕ, x ^ k ∈ J → q ∣ k) :
    Injective (fun g : H × Fin q => (g.1 : A) * x ^ g.2.val) := by
  intro ⟨y,i⟩ ⟨z,j⟩ h
  dsimp only at h
  have ij : i = j := by
    wlog e : j.val ≤ i.val generalizing y i z j
    · exact (this z j y i h.symm (le_of_not_ge e)).symm
    have eq : x ^ (i.val - j.val) = z.val / y.val := by
      rw [eq_div_iff_mul_eq'', ← mul_right_cancel_iff (a := x ^ j.val),
        mul_assoc, ← pow_add, Nat.sub_add_cancel e]
      exact h
    have hd := ord _ (eq ▸ le (H.div_mem z.property y.property))
    exact Fin.ext (by
      have := Nat.eq_zero_of_dvd_of_lt hd (by omega)
      omega)
  subst j
  exact Prod.ext (Subtype.ext (mul_right_cancel h)) rfl

/-- Gain an extra factor q over any subgroup of V at low cost:
adjoin powers of an appropriate rational. -/
lemma boost {a q : ℕ} {x : Kˣ} (hx : (x : K) = p.val ^ a)
    (cop : q.Coprime (a * Module.finrank ℚ K))
    {H : Subgroup (Modulus K q)} (le : H ≤ V K q) :
    Injective (fun g : H × Fin q => (g.1 : Modulus K q) * (x : Modulus K q) ^ g.2.val) := by
  let : Fact p.val.Prime := ⟨p.property⟩
  have ord (k : ℕ) (h : (x : Modulus K q) ^ k ∈ V K q) : q ∣ k := by
    rw [← QuotientGroup.mk_pow, mem_V] at h
    obtain ⟨I,hI⟩ := h
    have e := congrArg FractionalIdeal.absNorm (toPrincipalIdeal_eq_iff.mp hI)
    rw [absNorm_span_singleton, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
      hx, map_pow, map_pow, Algebra.norm_natCast, map_pow, abs_of_nonneg (by positivity)] at e
    have f := congrArg (padicValRat p.val) e
    rw [padicValRat.pow, padicValRat.pow, padicValRat.pow, padicValRat.self p.property.one_lt,
      mul_one, mul_comm (k:ℤ), padicValRat.pow] at f
    apply cop.dvd_of_dvd_mul_left
    rw [← Int.natCast_dvd_natCast, Nat.cast_mul, Nat.cast_mul]
    exact ⟨_, f⟩
  exact boost_aux (A := Modulus K q) (H := H) (J := V K q)
    (x := x) (q := q) le ord

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Rill
