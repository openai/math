module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Core

/-!
# Algebraic levels

The fields `level` exhaust `Sky`. On each field `spin` factors through the finite deck group.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur

open BSDSpec.Mazur BSDSpec.Kato
open Nat (Primes)
open Common P6 IntermediateField
open scoped PowerSeries.WithPiTopology

variable {p : Primes}

variable {m n : ℕ}

lemma ζ_primitive (p : Primes) (n : ℕ) :
    IsPrimitiveRoot ((dial p).ζ n) (p.val ^ n) :=
  IsPrimitiveRoot.of_map_of_injective
    (show IsPrimitiveRoot ((sky p).val ((dial p).ζ n)) _ from Hodge.zeta_primitive p n)
    (sky p).val.injective

lemma ζ_zero (p : Primes) : (dial p).ζ 0 = 1 :=
  Subtype.ext (Hodge.zeta_zero p)

lemma ζ_pow (p : Primes) (n : ℕ) :
    (dial p).ζ (n+1) ^ p.val = (dial p).ζ n :=
  Subtype.ext (Hodge.zeta_succ_pow p n)

lemma ζ_pow_pow (p : Primes) (n k : ℕ) :
    (dial p).ζ n ^ (p.val ^ k) = (dial p).ζ (n-k) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    cases n
    · simp [ζ_zero]
    rw [pow_succ', pow_mul, ζ_pow, ih, Nat.succ_sub_succ_eq_sub]

lemma ζ_mem (p : Primes) (n : ℕ) :
    (dial p).ζ n ∈ level p n :=
  mem_adjoin_simple_self (K p) _

lemma level_mono (p : Primes) : Monotone (level p) :=
  monotone_nat_of_le_succ fun n =>
    adjoin_simple_le_iff.mpr (ζ_pow p n ▸ _root_.pow_mem (ζ_mem p (n+1)) p.val)

lemma level_zero (p : Primes) : level p 0 = ⊥ := by
  rw [eq_bot_iff, level, adjoin_simple_le_iff, ζ_zero]
  exact one_mem _

lemma seat_ζ_inj (p : Primes) (n : ℕ) :
    Function.Injective fun d => (dial p).seat n d ((dial p).ζ n) := by
  intro c d h
  dsimp only at h
  rw [(dial p).acts, (dial p).acts] at h
  exact Units.ext (ZMod.val_injective _
    ((ζ_primitive p n).pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h))

lemma seat_reduce (a : A p) {x : Sky p} (hx : x ∈ level p n) :
    (dial p).seat n (reduce p n a) x = spin p a x := by
  have : ((dial p).seat n (reduce p n a)).toAlgHom.comp (level p n).val =
      (spin p a).toAlgHom.comp (level p n).val := by
    apply adjoin_algHom_ext
    rintro _ (rfl : _ = _)
    exact ((dial p).acts n _).trans (act_zeta n a).symm
  exact DFunLike.congr_fun this ⟨x,hx⟩

lemma spin_eq {a b : A p} (he : reduce p n a = reduce p n b)
    {x : Sky p} (hx : x ∈ level p n) :
    spin p a x = spin p b x := by
  rw [← seat_reduce a hx, he, seat_reduce b hx]

lemma surj_spin (p : Primes) : Function.Surjective (spin p) := by
  intro s
  obtain ⟨g,rfl⟩ := AlgEquiv.restrictNormalHom_surjective (Closure p) s
  refine ⟨cyc (K p) p g, AlgEquiv.ext fun x => Subtype.ext ?_⟩
  rw [spin_cyc]
  exact (g.restrictNormal_commutes (Sky p) x).symm

lemma seat_one {x : Sky p} (hx : x ∈ level p n) :
    (dial p).seat n 1 x = x := by
  rw [← map_one (reduce p n), seat_reduce 1 hx, map_one]
  rfl

lemma seat_down (h : m ≤ n) (d : Deck p n) {x : Sky p} (hx : x ∈ level p m) :
    (dial p).seat m (down h d) x = (dial p).seat n d x := by
  rw [dial_seat n d, ← seat_reduce (up n d) hx, ← down_reduce h, reduce_up]

lemma seat_mul (c d : Deck p n) {x : Sky p} (hx : x ∈ level p n) :
    (dial p).seat n (c * d) x = (dial p).seat n c ((dial p).seat n d x) := by
  have := seat_reduce (up n c * up n d) hx
  rwa [map_mul, reduce_up, reduce_up, map_mul] at this

lemma level_fixed {x : Sky p}
    (h : ∀ a, reduce p n a = 1 → spin p a x = x) :
    x ∈ level p n := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup (level p n), mem_fixedField_iff]
  intro s hs
  obtain ⟨a,rfl⟩ := surj_spin p s
  apply h
  apply seat_ζ_inj
  dsimp only
  rw [seat_reduce a (ζ_mem p n), seat_one (ζ_mem p n)]
  exact (IntermediateField.mem_fixingSubgroup_iff ..).mp hs _ (ζ_mem p n)

lemma level_exists (x : Sky p) : ∃ n, x ∈ level p n := by
  let L := ⨆ n, level p n
  have : x ∈ L := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup L, mem_fixedField_iff]
    intro s hs
    obtain ⟨a,rfl⟩ := surj_spin p s
    have e : a = 1 := by
      apply Units.ext
      rw [← PadicInt.ext_of_toZModPow]
      intro n
      suffices reduce p n a = reduce p n 1 from congrArg Units.val this
      rw [map_one]
      apply seat_ζ_inj
      dsimp only
      rw [seat_reduce a (ζ_mem p n), seat_one (ζ_mem p n)]
      exact (IntermediateField.mem_fixingSubgroup_iff ..).mp hs _ (le_iSup (level p) n (ζ_mem p n))
    rw [e, map_one]; rfl
  unfold L at this
  rwa [← SetLike.mem_coe, coe_iSup_of_directed (level_mono p).directed_le, Set.mem_iUnion] at this

lemma spin_lc (x : Sky p) :
    IsLocallyConstant fun a => spin p a x := by
  obtain ⟨n,hx⟩ := level_exists x
  simp_rw [← seat_reduce _ hx]
  have : IsLocallyConstant (reduce p n) :=
    fun _ => (Brand.continuous_ρ p n).isOpen_preimage _ (isOpen_discrete _)
  exact this.comp (fun d => (dial p).seat n d x)

scoped instance (p : Primes) (n : ℕ) : FiniteDimensional (K p) (level p n) :=
  adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)

scoped instance (p : Primes) (n : ℕ) : IsGalois (K p) (level p n) := by
  rw [← InfiniteGalois.normal_iff_isGalois]
  constructor
  intro s hs t
  obtain ⟨a,rfl⟩ := surj_spin p s
  obtain ⟨b,rfl⟩ := surj_spin p t
  rwa [← map_mul, mul_comm b, map_mul, mul_inv_cancel_right]

def onLevel (d : Deck p n) : Gal(level p n/K p) :=
  ((dial p).seat n d).restrictNormal _

lemma onLevel_val (d : Deck p n) (x : level p n) :
    (onLevel d x).val = (dial p).seat n d x :=
  ((dial p).seat n d).restrictNormal_commutes _ x

lemma onLevel_bij (p : Primes) (n : ℕ) :
    Function.Bijective (onLevel (p := p) (n := n)) := by
  constructor
  · intro c d e
    apply seat_ζ_inj
    calc
      _ = (onLevel c ⟨_,ζ_mem p n⟩).val := (onLevel_val ..).symm
      _ = _ := by rw [e, onLevel_val]
  · intro s
    obtain ⟨t,rfl⟩ := AlgEquiv.restrictNormalHom_surjective (Sky p) s
    obtain ⟨a,rfl⟩ := surj_spin p t
    refine ⟨reduce p n a, AlgEquiv.ext fun x => Subtype.ext ?_⟩
    rw [onLevel_val, seat_reduce a x.property]
    exact ((spin p a).restrictNormal_commutes _ x).symm

lemma finrank_level (p : Primes) (n : ℕ) :
    Module.finrank (K p) (level p n) = Fintype.card (Deck p n) := by
  rw [← IsGalois.card_aut_eq_finrank,
    ← Nat.card_congr (Equiv.ofBijective _ (onLevel_bij p n)), Nat.card_eq_fintype_card]

lemma seat_mem (d : Deck p n) {x : Sky p} (hx : x ∈ level p n) :
    (dial p).seat n d x ∈ level p n := by
  have := (onLevel d ⟨x,hx⟩).property
  rwa [onLevel_val] at this

lemma spin_mem (a : A p) {x : Sky p} (hx : x ∈ level p n) :
    spin p a x ∈ level p n := by
  rw [← seat_reduce a hx]
  exact seat_mem _ hx

/-! ### Fibres -/

lemma deck_size (p : Primes) (n : ℕ) :
    Fintype.card (Deck p (n+1)) = p.val ^ n * (p.val - 1) :=
  (ZMod.card_units_eq_totient _).trans (Nat.totient_prime_pow_succ p.property n)

lemma fiber_card (n : ℕ) (b : Deck p (n+1)) :
    (Finset.univ.filter (fun d => drop (n+1) d = b)).card = p.val := by
  let f := drop (p := p) (n+1)
  have s : Function.Surjective f := fun c =>
    ⟨reduce p _ (up _ c), (down_reduce _ _).trans (reduce_up ..)⟩
  obtain ⟨d,rfl⟩ := s b
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  refine (Nat.card_congr (f.fiberEquivKer d)).trans ?_
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := Deck p (n+1)))
  have := f.ker.card_eq_card_quotient_mul_card_subgroup
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f s).toEquiv] at this
  rw [← this, Nat.card_eq_fintype_card, deck_size, Nat.card_eq_fintype_card, deck_size, pow_succ]
  ring

lemma ζ_one_primitive (p : Primes) :
    IsPrimitiveRoot ((dial p).ζ 1) p.val :=
  by simpa only [pow_one] using ζ_primitive p 1

private lemma roots_sum {F : Finset (Sky p)} (a : Sky p)
    (hc : F.card = p.val) (h : ∀ x ∈ F, x ^ p.val = a) :
    ∑ x ∈ F, x = 0 := by
  classical
  have eq : F = Polynomial.nthRootsFinset p.val a := by
    refine Finset.eq_of_subset_of_card_le
      (fun x hx => (Polynomial.mem_nthRootsFinset p.property.pos _).mpr (h x hx)) ?_
    rw [Polynomial.nthRootsFinset, hc]
    exact (@Multiset.toFinset_card_le _ (Classical.decEq _) _).trans (Polynomial.card_nthRoots ..)
  let z := (dial p).ζ 1
  have nz := (ζ_one_primitive p).ne_zero p.property.ne_zero
  have perm : F.image (z * ·) = F := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      rw [eq, Polynomial.mem_nthRootsFinset p.property.pos, mul_pow, h y hy,
        (ζ_one_primitive p).pow_eq_one, one_mul]
    · exact (Finset.card_image_iff.mpr (mul_right_injective₀ nz).injOn).ge
  by_contra hn
  apply (ζ_one_primitive p).ne_one p.property.one_lt
  refine mul_right_cancel₀ hn ?_
  rw [Finset.mul_sum, one_mul]
  exact (Finset.sum_image (f := fun x => x) (mul_right_injective₀ nz).injOn).symm.trans
    (congrArg (fun G => ∑ x ∈ G, x) perm)

lemma fiber_ζ_one (p : Primes) :
    ∑ b : Deck p 1, (dial p).seat 1 b⁻¹ ((dial p).ζ 1) = -1 := by
  classical
  let f (b : Deck p 1) := (dial p).seat 1 b⁻¹ ((dial p).ζ 1)
  have inj : Function.Injective f := (seat_ζ_inj p 1).comp inv_injective
  have nmem : 1 ∉ Finset.univ.image f := by
    intro h
    obtain ⟨b,_,eq⟩ := Finset.mem_image.mp h
    exact (ζ_one_primitive p).ne_one p.property.one_lt
      (((dial p).seat 1 b⁻¹).injective (eq.trans (map_one _).symm))
  have s : ∑ x ∈ insert 1 (Finset.univ.image f), x = 0 := by
    apply roots_sum 1
    · rw [Finset.card_insert_of_notMem nmem, Finset.card_image_iff.mpr inj.injOn,
        Finset.card_univ, deck_size p 0, pow_zero, one_mul]
      exact Nat.sub_add_cancel p.property.pos
    · intro x hx
      obtain rfl|hx := Finset.mem_insert.mp hx
      · exact one_pow _
      obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hx
      unfold f
      rw [← map_pow, (ζ_one_primitive p).pow_eq_one, map_one]
  rw [Finset.sum_insert nmem, Finset.sum_image inj.injOn] at s
  exact eq_neg_of_add_eq_zero_right s

lemma seat_drop_inv (n : ℕ) (d : Deck p (n+1)) {x : Sky p} (hx : x ∈ level p n) :
    (dial p).seat n (drop n d)⁻¹ x = (dial p).seat (n+1) d⁻¹ x := by
  rw [← map_inv]
  exact seat_down _ _ hx

lemma fiber_ζ (n : ℕ) (b : Deck p (n+1)) :
    ∑ d with drop (n+1) d = b, (dial p).seat (n+2) d⁻¹ ((dial p).ζ (n+2)) = 0 := by
  classical
  let f (d : Deck p (n+2)) := (dial p).seat (n+2) d⁻¹ ((dial p).ζ (n+2))
  have inj : Function.Injective f := (seat_ζ_inj p _).comp inv_injective
  refine (Finset.sum_image (f := fun x => x) inj.injOn).symm.trans ?_
  apply roots_sum ((dial p).seat (n+1) b⁻¹ ((dial p).ζ (n+1)))
  · rw [Finset.card_image_iff.mpr inj.injOn, fiber_card]
  · intro x hx
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hx
    have e := (Finset.mem_filter.mp hd).2
    unfold f
    rw [← map_pow, ζ_pow, ← e, seat_drop_inv (n+1) d (ζ_mem p (n+1))]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur
