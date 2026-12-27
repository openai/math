module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Pattern.Pattern
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TracePlusFrame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TensorInertia
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalRam

/-!
# Sign groups and Kummer characters

Every quotient represented by product coordinates. For independent
squareclasses, construct a surjective joint sign map with required
disjointness; Legendre symbol as arithmetic Frobenius value. Also a
ramification criterion used to produce independence.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Pattern

open Abelian BSD Function
open scoped Classical

variable {k : ℕ}

lemma card_signs (k : ℕ) : Nat.card (Signs k) = 2^k := by
  simp [Signs, Fintype.card_units_int]

lemma signs_sq (a : Signs k) : a^2 = 1 := by
  funext i
  exact Int.units_sq (a i)

private lemma elementary (G : Type) [CommGroup G] [Finite G]
    (h : ∀ x : G, x^2 = 1) :
    ∃ l, Nonempty (G ≃* Signs l) := by
  let : Module (ZMod 2) (Additive G) := AddCommGroup.zmodModule fun x => h x.toMul
  let l := Module.finrank (ZMod 2) (Additive G)
  let : Module (ZMod 2) (Additive (Signs l)) := AddCommGroup.zmodModule
    fun x => signs_sq x.toMul
  have eq : l = Module.finrank (ZMod 2) (Additive (Signs l)) := by
    apply (pow_right_strictMono₀ (show (1 : ℕ) < 2 by decide)).injective
    simpa [ZMod.card, Signs, Fintype.card_units_int] using
      (Module.card_eq_pow_finrank (K := ZMod 2) (V := Additive (Signs l)))
  let e := LinearEquiv.ofFinrankEq (Additive G) (Additive (Signs l)) eq
  exact ⟨l, ⟨MulEquiv.toAdditive.symm e.toAddEquiv⟩⟩

private lemma character (f : Signs k →* ℤˣ) :
    ∃ s : Finset (Fin k), ∀ a, f a = ∏ i ∈ s, a i := by
  refine ⟨Finset.univ.filter (fun i => f (Pi.mulSingle i (-1)) = -1), fun a => ?_⟩
  have e : (∏ i, (Pi.mulSingle i (a i) : Signs k)) = a := by
    funext i
    rw [Finset.prod_apply]
    exact Fintype.prod_pi_mulSingle i a
  conv_lhs => rw [← e, map_prod]
  rw [Finset.prod_filter]
  refine Finset.prod_congr rfl fun i _ => ?_
  rcases Int.units_eq_one_or (a i) with h | h
  · simp [h]
  · rw [h]
    rcases Int.units_eq_one_or (f (Pi.mulSingle i (-1))) with he | he
    · simp [he, show (1 : ℤˣ) ≠ -1 by decide]
    · simp [he]

lemma signs_quotient (J : Subgroup (Signs k)) :
    ∃ l ≤ k, 2^k = 2^l * Nat.card J ∧
      ∃ (τ : Signs k →* Signs l) (s : Fin l → Finset (Fin k)),
        Surjective τ ∧ τ.ker = J ∧
        ∀ a j, τ a j = ∏ i ∈ s j, a i := by
  have sq (x : Signs k ⧸ J) : x^2 = 1 := by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective J x
    rw [← map_pow, signs_sq, map_one]
  obtain ⟨l, ⟨e⟩⟩ := elementary _ sq
  let τ := e.toMonoidHom.comp (QuotientGroup.mk' J)
  choose s hs using fun j => character ((Pi.evalMonoidHom (fun _ => ℤˣ) j).comp τ)
  have card := J.card_eq_card_quotient_mul_card_subgroup
  rw [card_signs, Nat.card_congr e.toEquiv, card_signs] at card
  refine ⟨l, ?_, card, τ, s, e.surjective.comp (QuotientGroup.mk'_surjective J),
    ?_, fun a j => hs j a⟩
  · rw [← Nat.pow_le_pow_iff_right (show 1 < 2 by decide), card]
    exact Nat.le_mul_of_pos_right _ Nat.card_pos
  · ext a
    change e ((QuotientGroup.mk' J) a) = 1 ↔ _
    rw [← e.map_one, e.injective.eq_iff, ← MonoidHom.mem_ker,
      QuotientGroup.ker_mk']

private lemma obstruction {J : Subgroup (Signs k)} (h : J ≠ ⊤) :
    ∃ s : Finset (Fin k), s.Nonempty ∧ ∀ a ∈ J, ∏ i ∈ s, a i = 1 := by
  obtain ⟨l, _, _, τ, s, _, hk, e⟩ := signs_quotient J
  have ne : ∃ a j, τ a j ≠ 1 := by
    by_contra! hn
    apply h
    rw [← hk]
    exact top_unique fun a _ => (show τ a = 1 from funext (hn a))
  obtain ⟨a, j, hj⟩ := ne
  refine ⟨s j, Finset.nonempty_iff_ne_empty.mpr fun h0 => hj ?_, ?_⟩
  · simp [e, h0]
  · intro b hb
    have hb' : τ b = 1 := show b ∈ τ.ker by rwa [hk]
    rw [← e, hb']; rfl

section Kummer

open IntermediateField

variable {kc : IntermediateField ℚ (AlgebraicClosure ℚ)}
  {d : Fin k → ℤ} {y : Fin k → AlgebraicClosure ℚ}

private lemma signs_map (hd : Independent kc d) (hy : ∀ i, y i ^ 2 = d i) :
    ∃ π : Galois ℚ →* Signs k,
      IsOpen (π.ker : Set (Galois ℚ)) ∧
      ∀ (σ : Galois ℚ) i, σ (y i) = ((π σ i : ℤ) : AlgebraicClosure ℚ) * y i := by
  have nz (i) : y i ≠ 0 := by
    intro h0
    have hi : d i = 0 := by simpa [h0] using (hy i).symm
    exact hd {i} (Finset.singleton_nonempty _) (by simp [hi])
  have ex (σ : Galois ℚ) (i) :
      ∃ e : ℤˣ, σ (y i) = ((e : ℤ) : AlgebraicClosure ℚ) * y i := by
    have sq : σ (y i) ^ 2 = y i ^ 2 := by rw [← map_pow, hy, map_intCast]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with h | h
    · exact ⟨1, by simp [h]⟩
    · exact ⟨-1, by simp [h]⟩
  choose f hf using ex
  have uniq (σ : Galois ℚ) (i) (e : ℤˣ)
      (he : σ (y i) = ((e : ℤ) : AlgebraicClosure ℚ) * y i) : f σ i = e :=
    Units.ext (Int.cast_injective (mul_right_cancel₀ (nz i) ((hf σ i).symm.trans he)))
  let π : Galois ℚ →* Signs k :=
    { toFun := f
      map_one' := funext fun i => uniq _ _ 1 (by simp)
      map_mul' := fun σ τ => funext fun i => uniq _ _ (f σ i * f τ i) (by
        rw [AlgEquiv.mul_apply, hf τ, map_mul, map_intCast, hf σ,
          Units.val_mul, Int.cast_mul]; ring) }
  refine ⟨π, ?_, hf⟩
  have e : (π.ker : Set (Galois ℚ)) = ⋂ i, {σ | σ (y i) = y i} := by
    ext σ
    rw [Set.mem_iInter]
    change f σ = 1 ↔ ∀ i, σ (y i) = y i
    exact ⟨fun h i => by rw [hf, h]; simp,
      fun h => funext fun i => uniq _ _ 1 (by simp [h])⟩
  rw [e]
  exact isOpen_iInter_of_finite fun i => stabilizer_isOpen_of_isIntegral (K := ℚ) (y i)

private lemma disjoint_signs (hd : Independent kc d) (hy : ∀ i, y i ^ 2 = d i)
    (π : Galois ℚ →* Signs k)
    (act : ∀ (σ : Galois ℚ) i, σ (y i) = ((π σ i : ℤ) : AlgebraicClosure ℚ) * y i) :
    Surjective π ∧ kc ⊓ fixedField π.ker = ⊥ := by
  have full : kc.fixingSubgroup.map π = ⊤ := by
    by_contra hn
    obtain ⟨s, hs, bad⟩ := obstruction hn
    apply hd s hs
    have mem : (∏ i ∈ s, y i) ∈ kc := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup kc, mem_fixedField_iff]
      intro σ hσ
      simp_rw [map_prod, act, Finset.prod_mul_distrib]
      rw [← Int.cast_prod, ← Units.coe_prod, bad _ ⟨σ,hσ,rfl⟩]
      simp
    refine ⟨⟨_, mem⟩, ?_⟩
    apply kc.val.injective
    simp_rw [← sq, map_pow, map_prod, map_intCast]
    change _ = (∏ i ∈ s, y i)^2
    simp_rw [← Finset.prod_pow, hy]
  have lift (a : Signs k) : ∃ σ ∈ kc.fixingSubgroup, π σ = a :=
    show a ∈ kc.fixingSubgroup.map π by rw [full]; trivial
  refine ⟨fun a => (lift a).imp fun _ => And.right, bot_unique ?_⟩
  intro z hz
  obtain ⟨hc, he⟩ := mem_inf.mp hz
  rw [← InfiniteGalois.fixedField_fixingSubgroup ⊥, mem_fixedField_iff]
  intro σ _
  obtain ⟨τ, hτ, eq⟩ := lift (π σ)
  have withτ : τ z = z := (mem_fixingSubgroup_iff _ _).mp hτ z hc
  have mem : τ⁻¹ * σ ∈ π.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, eq, inv_mul_cancel]
  rw [← mul_inv_cancel_left τ σ, AlgEquiv.mul_apply,
    (mem_fixedField_iff _ _).mp he _ mem, withτ]

end Kummer

section Local

variable {d : ℤ} {y : AlgebraicClosure ℚ} (v : FPlace ℚ)

private lemma abs_int (a : ℤ) :
    v.absClosure a = ‖(a : ℚ_[v.p.val])‖ := by
  rw [← map_intCast (algebraMap ℚ (AlgebraicClosure ℚ)),
    v.absClosure_algebraMap, v.abs_apply, map_intCast]

private lemma abs_root (hy : y ^ 2 = d) :
    v.absClosure y ^ 2 = ‖(d : ℚ_[v.p.val])‖ := by
  rw [← map_pow, hy, abs_int]

private lemma unit_root (hy : y ^ 2 = d) (good : ¬ (v.p.val : ℤ) ∣ d) :
    v.absClosure y = 1 := by
  have h : ‖(d : ℚ_[v.p.val])‖ = 1 := by
    refine le_antisymm ?_ (not_lt.mp (mt Padic.norm_intCast_lt_one_iff.mp good))
    simpa using (Padic.norm_int_le_pow_iff_dvd (p := v.p.val) d 0).mpr (by simp)
  nlinarith [(abs_root v hy).trans h, v.absClosure.nonneg y]

private lemma reduce (unit : v.absClosure y = 1) (a b : ℤ)
    (small : v.absClosure (a * y - b * y) < 1) :
    (a : ZMod v.p.val) = b := by
  rw [← sub_mul, map_mul, unit, mul_one, ← Int.cast_sub, abs_int] at small
  rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact Padic.norm_intCast_lt_one_iff.mp small

private lemma reduce_inj (odd : v.p.val ≠ 2) (e : ℤˣ) (b : ℤ)
    (hb : b = 1 ∨ b = -1)
    (h : ((e : ℤ) : ZMod v.p.val) = b) : (e : ℤ) = b := by
  rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  have he : (e : ℤ) = 1 ∨ (e : ℤ) = -1 := by
    rcases Int.units_eq_one_or e with he | he <;> simp [he]
  by_contra hn
  have less := Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr hn)) ((dvd_abs _ _).mpr h)
  have ge := v.p.property.two_le
  have : |(e : ℤ) - b| ≤ 2 := abs_le.mpr ⟨by omega, by omega⟩
  omega

private lemma unram (hy : y ^ 2 = d) (odd : v.p.val ≠ 2)
    (good : ¬ (v.p.val : ℤ) ∣ d)
    {σ : Galois ℚ} (hσ : σ ∈ v.inertia) (e : ℤˣ)
    (act : σ y = ((e : ℤ) : AlgebraicClosure ℚ) * y) :
    e = 1 := by
  have unit := unit_root v hy good
  apply Units.ext
  apply reduce_inj v odd e 1 (.inl rfl)
  apply reduce v unit
  rw [← act, Int.cast_one, one_mul]
  exact (v.mem_inertia_iff.mp hσ).2 y unit.le

private lemma frob_sign (hy : y ^ 2 = d) (odd : v.p.val ≠ 2)
    (good : ¬ (v.p.val : ℤ) ∣ d) (e : ℤˣ)
    (act : v.arithFrob y = ((e : ℤ) : AlgebraicClosure ℚ) * y) :
    (e : ℤ) = legendreSym v.p.val d := by
  have unit := unit_root v hy good
  apply reduce_inj v odd e _ (legendreSym.eq_one_or_neg_one _
    (mt (ZMod.intCast_zmod_eq_zero_iff_dvd d v.p.val).mp good))
  rw [legendreSym.eq_pow, ← Int.cast_pow]
  apply reduce v unit
  have q : 2 * (v.p.val / 2) + 1 = v.q := by
    change _ = v.p.val
    have := v.p.property.mod_two_eq_one_iff_ne_two.mpr odd
    omega
  rw [← act, Int.cast_pow, ← hy, ← pow_mul, ← pow_succ, q]
  exact v.arithFrob_spec y unit.le

/-- If p divides the radicand to order one, the square root ramifies
there: inertia can't fix it. -/
lemma sq_dvd_of_fixed (hy : y ^ 2 = d) (hp : (v.p.val : ℤ) ∣ d)
    (fixed : ∀ (σ : Galois ℚ), σ ∈ v.inertia → σ y = y) :
    (v.p.val : ℤ)^2 ∣ d := by
  obtain ⟨z, hz⟩ := exists_norm_eq_of_inertia_fixed (v.prolong y) (by
    intro σ hσ
    rw [← v.loc_apply, fixed _ ((v.loc_mem_inertia σ).mpr hσ)])
  have hz' : v.absClosure y = ‖(z : ℚ_[v.p.val])‖ := hz
  have small : v.absClosure y < 1 := by
    have h : v.absClosure y ^ 2 < 1 := by
      rwa [abs_root v hy, Padic.norm_intCast_lt_one_iff]
    nlinarith
  have h := (Padic.norm_lt_pow_iff_norm_le_pow_sub_one (p := v.p.val) z 0).mp
    (by rw [← hz', zpow_zero]; exact small)
  rw [← Padic.norm_int_le_pow_iff_dvd, ← abs_root v hy, hz']
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _) h 2)
  norm_num [inv_pow]

end Local

lemma kummer_signs
    {kc : IntermediateField ℚ (AlgebraicClosure ℚ)}
    {R : Finset Nat.Primes} {d : Fin k → ℤ}
    (hd : Independent kc d) (hR : Excludes R d) :
    ∃ π : Galois ℚ →* Signs k,
      Surjective π ∧ IsOpen (π.ker : Set (Galois ℚ)) ∧
      kc ⊓ IntermediateField.fixedField π.ker = ⊥ ∧
      (∀ v : FPlace ℚ, v.p ∉ R → v.inertia ≤ π.ker) ∧
      ∀ v : FPlace ℚ, v.p ∉ R → ∀ i,
        legendreSym v.p.val (d i) = π v.arithFrob i := by
  choose y hy using fun i => IsAlgClosed.exists_pow_nat_eq
    (d i : AlgebraicClosure ℚ) (show 0 < 2 by decide)
  obtain ⟨π, ho, act⟩ := signs_map hd hy
  obtain ⟨hs, disj⟩ := disjoint_signs hd hy π act
  refine ⟨π, hs, ho, disj, ?_, ?_⟩
  · intro v hv σ hσ
    obtain ⟨odd, good⟩ := hR _ hv
    change π σ = 1
    exact funext fun i => unram v (hy i) odd (good i) hσ _ (act _ i)
  · intro v hv i
    obtain ⟨odd, good⟩ := hR _ hv
    exact (frob_sign v (hy i) odd (good i) _ (act _ i)).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Pattern
