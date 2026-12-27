module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ram
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Degree
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Admissible
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import OAI.NumberTheory.BirchSwinnertonDyer.Frobenius
import OAI.NumberTheory.BirchSwinnertonDyer.Inertia
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldWeights

/-!
# Growing local degrees with restricted ramification

Over a given number field, given a nonempty finite set of primes and a natural number
supported there, construct an extension unramified elsewhere, totally complex, with
every local degree at those primes divisible by that number. We use cyclotomic extensions.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common


theorem exists_order_level {q p : ℕ} (hq : 1 < q) (hp : p.Prime) (hc : q.Coprime p) (a : ℕ) :
    ∃ k : ℕ, ∀ d : ℕ, (q : ZMod (p^k)) ^ d = 1 → p^a ∣ d := by
  have : Fact p.Prime := ⟨hp⟩
  have hone : 1 < (q ^ (p-1)) ^ (p^a) :=
    one_lt_pow₀ (one_lt_pow₀ hq (Nat.sub_pos_of_lt hp.one_lt).ne') (NeZero.ne _)
  obtain ⟨k,-,hk⟩ := exists_nat_pow_near hone.le hp.one_lt
  refine ⟨k+1, fun d hd ↦ ?_⟩
  let x := (q : ZMod (p^(k+1))) ^ (p-1)
  have e : x ^ (p^k) = 1 := by
    let u := ((ZMod.isUnit_iff_coprime ..).mpr (hc.pow_right (k+1))).unit
    unfold x
    rw [← pow_mul, mul_comm, ← Nat.totient_prime_pow_succ hp]
    exact congrArg Units.val (ZMod.pow_totient u)
  obtain ⟨j,-,hj⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_iff_pow_eq_one.mpr e)
  have h : orderOf x ∣ d := orderOf_dvd_iff_pow_eq_one.mpr
    (by unfold x; rw [pow_right_comm, hd, one_pow])
  refine dvd_trans ?_ h
  rw [hj]
  refine pow_dvd_pow _ (le_of_not_gt fun lt ↦ hone.ne' ?_)
  refine (ZMod.val_natCast_of_lt hk).symm.trans (Eq.trans ?_ (ZMod.val_natCast_of_lt (hone.trans hk)))
  rw [Nat.cast_one, Nat.cast_pow, Nat.cast_pow]
  exact congrArg ZMod.val (orderOf_dvd_iff_pow_eq_one.mp (hj.symm ▸ pow_dvd_pow p lt.le))

private theorem cyc_trivial {K : Type*} [Field K] [CharZero K] {ζ : K} {n : ℕ} [NeZero n]
    (h : IsPrimitiveRoot ζ n) (g : GalAbs K) : cycMod K n g = 1 :=
  Units.ext (by
    rw [Units.val_one, ← Nat.cast_one,
      cycMod_unique_nat _ (h.map_of_injective (algebraMap K (AlgebraicClosure K)).injective),
      pow_one, AlgEquiv.commutes])

open NumberField

/-- Sufficiently high ℓ-power roots of unity force all absolute local degrees at p to be
divisible by a given power of ℓ. -/
theorem exists_mu_level_localDegree (p ℓ : Nat.Primes) (a : ℕ) :
    ∃ k : ℕ, ∀ {K : Type} [Field K] [NumberField K] [Places K] (v : FPlace K), v.p = p →
      ∀ ζ : K, IsPrimitiveRoot ζ (ℓ.val^k) → ℓ.val^a ∣ v.localDegree := by
  by_cases h : p = ℓ
  · subst p
    refine ⟨a+1, ?_⟩
    rintro K _ _ _ v rfl ζ hζ
    apply dvd_trans _ (index_inertia_cycMod v a)
    rw [(Subgroup.map_eq_bot_iff _).mpr (fun g _ ↦ cyc_trivial hζ g),
      Subgroup.index_bot, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime_pow_succ v.p.2]
    exact dvd_mul_right ..
  have hd : ¬ p.val ∣ ℓ.val := fun d ↦ h <| Subtype.ext
    ((Nat.prime_dvd_prime_iff_eq p.2 ℓ.2).mp d)
  obtain ⟨k,hk⟩ := exists_order_level p.2.one_lt ℓ.2 (p.2.coprime_iff_not_dvd.mpr hd) a
  refine ⟨k, ?_⟩
  rintro K _ _ _ v rfl ζ hζ
  rw [v.localDegree_eq]
  apply dvd_mul_of_dvd_right
  refine hk _ ?_
  rw [← Nat.cast_pow, ← v.q_eq_p_pow,
    ← cycMod_arithFrob v (n := ℓ.val^k) (fun d ↦ hd (v.p.2.dvd_of_dvd_pow d)),
    cyc_trivial hζ, Units.val_one]


variable {K : Type} [Field K] [NumberField K] [Places K]
variable {s : Finset Nat.Primes}

private theorem supported_majorant (hs : s.Nonempty) {ι : Type*} [Finite ι]
    (f : ι → ℕ) (hf : ∀ i, SupportedOn s (f i)) :
    ∃ m, SupportedOn s m ∧ 2 < m ∧ ∀ i, f i ∣ m := by
  obtain ⟨p,hp⟩ := hs
  classical
  let := Fintype.ofFinite ι
  suffices ∀ t : Finset ι, ∃ m, SupportedOn s m ∧ 2 < m ∧ ∀ i ∈ t, f i ∣ m from
    by simpa using this Finset.univ
  intro t
  induction t using Finset.induction with
  | empty =>
      exact ⟨p.val^2, (SupportedOn.prime hp).pow _, by nlinarith [p.2.two_le], by simp⟩
  | @insert i t _ ih =>
      obtain ⟨m,hm,h2,h⟩ := ih
      refine ⟨m*f i, hm.mul (hf i), h2.trans_le
        (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (hf i).ne_zero)), ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact dvd_mul_left ..
      · exact dvd_mul_of_dvd_left (h _ hj) _

variable (K) in
private theorem finite_places (s : Finset Nat.Primes) : Finite {v : FPlace K // v.p ∈ s} := by
  let t := {v : FPlace K | v.p ∈ s}
  change Finite t
  rw [Set.finite_coe_iff, ← compl_compl t, ← Filter.mem_cofinite]
  exact FPlace.tendsto_p (K := K) s.finite_toSet.compl_mem_cofinite

variable (K) in
theorem exists_mu_level_relDegree (hs : s.Nonempty) {n : ℕ} (hn : SupportedOn s n) :
    ∃ m, SupportedOn s m ∧ 2 < m ∧
      ∀ {L : Type} [Field L] [NumberField L] [Places L] [Algebra K L]
        (ζ : L), IsPrimitiveRoot ζ m → ∀ w : FPlace L, w.p ∈ s → n ∣ w.relDegree K := by
  have := finite_places K s
  let I := {v : FPlace K // v.p ∈ s} × s
  choose k hk using fun i : I ↦ exists_mu_level_localDegree i.1.val.p i.2.val
    (i.1.val.localDegree.factorization i.2.val + n.factorization i.2.val)
  obtain ⟨m,hm,h2,h⟩ := supported_majorant hs (fun i : I ↦ i.2.val.val ^ k i)
    (fun i ↦ (SupportedOn.prime i.2.property).pow _)
  refine ⟨m,hm,h2,?_⟩
  intro L _ _ _ _ ζ hζ w hw
  rw [← Nat.factorization_le_iff_dvd hn.ne_zero (w.relDegree_pos K).ne']
  intro p
  by_cases hp : p.Prime ∧ p ∣ n
  swap
  · rw [(Nat.factorization_eq_zero_iff ..).mpr (by tauto)]
    exact Nat.zero_le _
  let i : I := (⟨w.below K, by rwa [w.p_below K]⟩, ⟨⟨p,hp.1⟩, hn ⟨p,hp.1⟩ hp.2⟩)
  obtain ⟨t,ht⟩ := h i
  rw [mul_comm] at ht
  have H := hk i w (w.p_below K).symm (ζ^t) (hζ.pow (by omega) ht)
  change p^((w.below K).localDegree.factorization p + n.factorization p) ∣ _ at H
  rwa [hp.1.pow_dvd_iff_le_factorization w.localDegree_pos.ne', w.localDegree_tower K,
    Nat.factorization_mul (w.below K).localDegree_pos.ne' (w.relDegree_pos K).ne',
    Finsupp.add_apply, add_le_add_iff_left] at H

open IntermediateField

variable (K)

theorem exists_fieldUnram_mu {m : ℕ} (hm : SupportedOn s m) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Places L) (_ : Algebra K L),
      FieldUnram K L s ∧ ∃ ζ : L, IsPrimitiveRoot ζ m := by
  have : NeZero m := ⟨hm.ne_zero⟩
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure K) m
  have hint : IsIntegral K ζ := Algebra.IsIntegral.isIntegral _
  have := adjoin.finiteDimensional hint
  have := NumberField.of_module_finite K K⟮ζ⟯
  let x := (adjoin.powerBasis hint).gen
  have hx : IsPrimitiveRoot x m := IsPrimitiveRoot.of_map_of_injective hζ K⟮ζ⟯.val.injective
  refine ⟨_, _, inferInstance, inferInstance, inferInstance, ?_, x, hx⟩
  rw [fieldUnram_iff_inertia]
  intro v hv i g hg y
  change (g.toAlgHom.comp i) y = _
  refine DFunLike.congr_fun ((adjoin.powerBasis hint).algHom_ext ?_) y
  have h : cycMod K m g = 1 := cycMod_inertia v (mt (hm v.p) hv) hg
  have := (cycMod_unique_nat g (hx.map_of_injective i.injective) 1).mp
    (by rw [h, Units.val_one, Nat.cast_one])
  rw [pow_one] at this
  exact this

theorem exists_fieldUnram_relDegree (hs : s.Nonempty) {n : ℕ} (hn : SupportedOn s n) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Places L) (_ : Algebra K L),
      FieldUnram K L s ∧ IsTotallyComplex L ∧
      ∀ w : FPlace L, w.p ∈ s → n ∣ w.relDegree K := by
  obtain ⟨m,hm,h2,h⟩ := exists_mu_level_relDegree K hs hn
  obtain ⟨L,_,_,_,_,hu,ζ,hζ⟩ := exists_fieldUnram_mu K hm
  exact ⟨_, _, _, _, _, hu, nrRealPlaces_eq_zero_iff.mp
    (InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt h2 hζ), h ζ hζ⟩

theorem exists_extension_isTotallyComplex :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Places L) (_ : Algebra K L),
      IsTotallyComplex L := by
  obtain ⟨L,f,n,p,a,-,h,-⟩ := exists_fieldUnram_relDegree K
    (Finset.singleton_nonempty ⟨2,Nat.prime_two⟩) SupportedOn.one
  exact ⟨L,f,n,p,a,h⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
