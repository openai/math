module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Voyager.Sea
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.PRNorm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSDSpec Conductor Polynomial _root_.Function Function

namespace BSD.P8.Voyager
open Common Shoal

theorem norm_card (G : Type) [AddCommGroup G] [Finite G] (p : Nat.Primes) :
    ‖(Nat.card G : ℚ_[p])‖ = (Nat.card (PPrimary.part G p) : ℝ)⁻¹ := by
  have h : IsPGroup p.val (Multiplicative (PPrimary.part G p)) :=
    fun x => let ⟨k,hk⟩ := x.toAdd.property; ⟨k,Multiplicative.toAdd.injective (Subtype.ext hk)⟩
  obtain ⟨k,hk⟩ := h.exists_card_eq
  change Nat.card (PPrimary.part G p) = _ at hk
  rw [Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast Nat.card_pos.ne'),
    Padic.valuation_natCast,← PPrimary.card,hk,padicValNat.prime_pow,
    zpow_neg,zpow_natCast,Nat.cast_pow]

def ink (p : Nat.Primes) (Θ : Polynomial ℤ) : RingOf p :=
  Θ.map (algebraMap ℤ ℤ_[p])

structure Hop (p : Nat.Primes) (n m : ℕ) : Prop where
  pow : PP p m
  eq : n = m * p.val

variable {p : Nat.Primes} {n m : ℕ}

namespace Hop
variable (a : Hop p n m)
include a

theorem d : m ∣ n := ⟨_,a.eq⟩

theorem lt : m < n :=
  a.eq.symm ▸ lt_mul_of_one_lt_right a.pow.pos p.prop.one_lt

theorem one : 1 < n := lt_of_le_of_lt a.pow.pos a.lt

theorem both : ∃ k, m = p.val ^ k ∧ n = p.val ^ (k+1) :=
  let ⟨k,e⟩ := a.pow; ⟨_,e,by rw [a.eq,e,pow_succ]⟩
end Hop

theorem hop (hn : PP p n) (e : 1 < n) : Hop p n (n / p.val) := by
  obtain ⟨_ | k,rfl⟩ := hn
  · simp at e
  rw [pow_succ,Nat.mul_div_cancel _ p.prop.pos]
  exact ⟨pp ..,rfl⟩

namespace Chart

variable [NeZero n] [NeZero m]
    {E : AV ℚ} {P : Biext E.toGS E.toGS} {y : E.pts ℚ}
    {q : Nat.Primes} {χ : Character q n} {Θ : Polynomial ℤ}
    (c : Chart P y p χ Θ)
include c

section
omit [NeZero n]

theorem theta_eval (hne : 1 < n) (ι : ℂ →+* PadicAlgCl p) {z : ℂ} (hz : IsPrimitiveRoot z n) :
    aeval (ι z) (ink p Θ) = ι (χ.theta E.spec z) := by
  rw [←c.theta.2 z hz.pow_eq_one (hz.ne_one hne),ink,aeval_map_algebraMap]
  exact aeval_algHom_apply ι.toIntAlgHom _ _

theorem theta_norm (hne : 1 < n) {v : ℚ} (hv : χ.V E.spec = v)
    (ι : ℂ →+* PadicAlgCl p) {z : ℂ} (hz : IsPrimitiveRoot z n) :
    size n (ι z) (ink p Θ) = ‖(v : ℚ_[p])‖ := by
  rw [size,c.theta_eval hne ι hz]
  refine norm_pow_totient p c.pp ⟨Θ.map (algebraMap ℤ ℚ),fun z hz => ?_⟩
    ((χ.prod_theta E hne c.dim).trans hv) ι hz
  rw [aeval_map_algebraMap, c.theta.2 z hz.pow_eq_one (hz.ne_one hne)]

theorem theta_zero (hne : 1 < n) {z : ℂ} (hz : IsPrimitiveRoot z n) :
    χ.theta E.spec z = 0 ↔ fac p n ∣ ink p Θ := by
  obtain ⟨ι⟩ := nonempty_padicAlgCl p
  rw [←map_eq_zero_iff ι ι.injective, ←c.theta_eval hne ι hz]
  exact aeval_zero c.pp (hz.map_of_injective ι.injective)

end

theorem fac_iff (hne : 1 < n) :
    fac p n ∣ ink p Θ ↔ χ.V E.spec = 0 := by
  rw [←χ.prod_theta E hne c.dim,Finset.prod_eq_zero_iff]
  constructor
  · intro h
    have hz := Complex.isPrimitiveRoot_exp n (NeZero.ne n)
    exact ⟨_,(mem_primitiveRoots (NeZero.pos n)).mpr hz,(c.theta_zero hne hz).mpr h⟩
  · rintro ⟨_,hz,h⟩
    exact (c.theta_zero hne (isPrimitiveRoot_of_mem_primitiveRoots hz)).mp h

variable (a : Hop p n m)
local notation "W" => χ.wheel E
local notation "U" => Character.wheel (χ.lower a.d) E
local notation "L" => χ.layer E a.d

theorem steady : χ.V E.spec ≠ 0 ↔ (W).X.rank = (U).X.rank := by
  obtain ⟨k,hk,hk'⟩ := a.both
  rw [χ.pier_rank, (χ.lower _).pier_rank]
  exact c.prices.ne_over p k hk hk' χ c.good

theorem still : χ.V E.spec ≠ 0 ↔ (L).A.rank = 0 :=
  (c.steady a).trans (L).stable_iff

variable (hv : χ.V E.spec ≠ 0)

theorem points (hv : χ.V E.spec ≠ 0) : Surjective ((L).Δ.onPts ℚ) :=
  (c.firm L).point_eq ((c.steady a).mp hv)

include hv

theorem trace (z) :
    (∃ x, (L).tr.onPts ℚ x = z) ↔ ∃ u, p.val • u = z := by
  rw [Wheel.Step.trace_range (c.points a hv), (L).prime_degree a.eq]

theorem value : χ.V E.spec = Nat.card (L).A.Sha := by
  let := Places.canonical (K q m)
  let := Places.canonical (K q n)
  obtain ⟨k,hk,hk'⟩ := a.both
  have bill : χ.V E.spec * Nat.card (U).X.Sha =
      ((L).degree : ℂ) ^ (U).X.rank * Nat.card (W).X.Sha := by
    rw [Nat.card_congr ((χ.lower _).pierSha E).toEquiv,Nat.card_congr (χ.pierSha E).toEquiv,
      (L).prime_degree a.eq, (χ.lower _).pier_rank]
    exact c.prices.clean p k hk hk' χ c.good c.cruise.iso c.clean (c.free χ) hv
  apply mul_right_cancel₀ (show (Nat.card (U).X.Sha : ℂ) ≠ 0 by exact_mod_cast Nat.card_pos.ne')
  rw [bill]
  exact_mod_cast ((c.hushed L).ratio (χ.sound_layer E a.d) c.stage c.dual (c.points a hv)).symm

theorem index_theta :
    index (both (fac p n) (ink p Θ)) = Nat.card ((L).A.ShaPrimary p) := by
  obtain ⟨ι⟩ := nonempty_padicAlgCl p
  have hz := Complex.isPrimitiveRoot_exp n (NeZero.ne n)
  have e : χ.V E.spec = ((Nat.card (L).A.Sha : ℚ) : ℂ) := by
    rw [Rat.cast_natCast,c.value a hv]
  apply Nat.cast_injective (R := ℝ)
  rw [index_size c.pp (hz.map_of_injective ι.injective),c.theta_norm a.one e ι hz,
    Rat.cast_natCast,norm_card,inv_inv]

omit hv

theorem j_primitive : (L).JA p = ad ((W).J p) (fac p n) := by
  rw [c.j_norm L (χ.sound_layer E a.d),(L).prime_norm c.stage a.eq]

theorem cycled_primitive : ((L).rotorA p).Cycled :=
  (c.norm_slice L (χ.sound_layer E a.d)).cycled c.cycled

theorem primitive_mem : fac p n ∈ (L).JA p := by
  rw [c.j_primitive a]; exact ad_in

theorem growth (hz : χ.V E.spec = 0) :
    (L).JA p = line (fac p n) ∧ NoP (L).A.Sha p ∧ (L).A.rank = n.totient :=
  (c.cycled_primitive a).positive_primitive (c.stage.noP_A L)
    (fun e => (c.still a).mpr e hz) c.pp (c.primitive_mem a)

theorem trace_onto (hz : χ.V E.spec = 0) : Surjective ((L).tr.onPts ℚ) :=
  (c.hushed L).trace_onto c.stage (c.growth a hz).2.1

theorem primitive :
    (L).JA p = both (fac p n) (ink p Θ) := by
  by_cases e : χ.V E.spec = 0
  · exact (c.growth a e).1.trans (ad_eq (mem_line.mpr ((c.fac_iff a.one).mpr e))).symm
  · exact index_inj c.pp (c.primitive_mem a) both_fst
      (((c.cycled_primitive a).zero (c.stage.noP_A L) ((c.still a).mp e)).trans
        (c.index_theta a e).symm)

omit [NeZero n] in
theorem augmentation : T p 1 ∣ ink p Θ := by
  rw [T_one, ← C_1,dvd_iff_isRoot,IsRoot,ink,
    ←map_one (algebraMap ℤ ℤ_[p]),eval_map_apply,c.theta.1,map_zero]

theorem top_match : ad ((W).J p) (fac p n) = both (fac p n) (ink p Θ) := by
  rcases (show 1 ≤ n from NeZero.pos n).eq_or_lt with e | e
  · subst n
    rw [(c.singleton rfl).1, fac_one,←T_one]
    exact (ad_eq (line_le.mp le_rfl)).trans (ad_eq (mem_line.mpr c.augmentation)).symm
  have g := hop c.pp e
  have : NeZero (n / p.val) := ⟨g.pow.pos.ne'⟩
  rw [←c.j_primitive g, c.primitive g]

theorem all_match : Match n ((W).J p) (ink p Θ) := by
  refine ⟨c.pp,Wheel.mem_J,fun d hd => ?_⟩
  have pd := c.pp.of_dvd hd
  have : NeZero d := ⟨pd.pos.ne'⟩
  rw [← (c.lower hd).top_match,c.j_lower hd,ad_ad (fac_dvd pd)]

/-- The hypothesis for an integral presentation. -/
theorem presentation (hs : NoP (U).X.Sha p) :
    (W).J p = both (T p n) (ink p Θ) := by
  apply c.all_match.splice a.eq
  rw [←c.j_lower a.d]
  exact (c.lower a.d).cycled.saturated.mpr hs

end Chart
end BSD.P8.Voyager

end OAI.NumberTheory.BirchSwinnertonDyer
