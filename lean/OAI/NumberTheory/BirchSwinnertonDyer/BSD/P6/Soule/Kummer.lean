module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Soule.Roots
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CycloDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ByPlace

/-!
Kummer cocycles in cyclotomic coordinates. Coordinate lemmas parallel
`Common.Hodge.Flat` and `Common.Hodge.Kappa` (here on the global side).
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Soule

open Common Finset

/-! ## Cyclotomic coordinates -/

variable (p : Nat.Primes)

/-- Root-of-unity coordinate, at precision `n`. -/
def eps (n : ℕ) (x : ℤ_[p]) : Ω :=
  bettiRoot (p.val ^ n) ^ (PadicInt.toZModPow n x).val

lemma eps_def (n : ℕ) (x : ℤ_[p]) :
    eps p n x = bettiRoot (p.val ^ n) ^ (PadicInt.toZModPow n x).val := by rfl

private lemma prim (n : ℕ) :
    IsPrimitiveRoot (bettiRoot (p.val ^ n)) (p.val ^ n) :=
  bettiRoot_primitive (pow_ne_zero _ p.prop.ne_zero)

lemma eps_eq (n : ℕ) (x : ℤ_[p]) (m : ℕ) (hm : PadicInt.toZModPow n x = m) :
    eps p n x = bettiRoot (p.val ^ n) ^ m := by
  rw [eps_def, hm, ZMod.val_natCast, ← pow_eq_pow_mod _ (prim p n).pow_eq_one]

lemma eps_zero (n : ℕ) : eps p n 0 = 1 := by
  simp [eps_def]

lemma eps_add (n : ℕ) (x y : ℤ_[p]) :
    eps p n (x + y) = eps p n x * eps p n y := by
  rw [eps_def p n x, eps_def p n y, ← pow_add]
  exact eps_eq p n _ _ (by simp)

lemma eps_map (n : ℕ) (x : ℤ_[p]) (g : ΓQ) :
    g (eps p n x) = eps p n ((cyc ℚ p g).val * x) := by
  rw [eps_def p n x, map_pow, cycMod_spec _ (prim p n).pow_eq_one, ← pow_mul]
  exact (eps_eq _ _ _ _ (by rw [map_mul, cyc_toZModPow]; simp)).symm

lemma eps_next (n : ℕ) (x : ℤ_[p]) :
    eps p (n + 1) x ^ p.val = eps p n x := by
  rw [eps_def, pow_right_comm,
    show bettiRoot (p.val ^ (n + 1)) ^ p.val = bettiRoot (p.val ^ n) by
      rw [pow_succ, bettiRoot_mul_pow _ _ p.prop.ne_zero]]
  symm
  apply eps_eq
  rw [← PadicInt.cast_toZModPow n (n + 1) (Nat.le_succ n)]
  exact ZMod.cast_eq_val _

lemma eps_iff (n : ℕ) (x y : ℤ_[p]) :
    eps p n x = eps p n y ↔ dist x y ≤ (p.val : ℝ) ^ (-(n : ℤ)) := by
  rw [eps_def, eps_def, dist_eq_norm, PadicInt.norm_le_pow_iff_mem_span_pow,
    ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero]
  refine ⟨fun h => ZMod.val_injective _ ((prim p n).pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h),
    fun h => ?_⟩
  rw [h]

open Filter Topology

lemma small : Tendsto (fun n : ℕ => (p.val : ℝ)^(-(n : ℤ))) atTop (𝓝 0) := by
  simp only [zpow_neg, zpow_natCast]
  exact (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast p.prop.one_lt)).inv_tendsto_atTop

lemma ext_eps {x y : ℤ_[p]} (h : ∀ n, eps p n x = eps p n y) : x = y :=
  dist_le_zero.mp (ge_of_tendsto' (small p) (fun n => (eps_iff p n x y).mp (h n)))

lemma exists_eps (z : ℕ → Ω) (h : ∀ n, z (n + 1) ^ p.val = z n)
    (hz : ∀ n, z n ^ (p.val ^ n) = 1) : ∃ x, ∀ n, eps p n x = z n := by
  let S n := {x | eps p n x = z n}
  have ne (n) : (S n).Nonempty := by
    obtain ⟨k, _, hk⟩ := (prim p n).eq_pow_of_pow_eq_one (hz n)
    exact ⟨k, (eps_eq p n _ _ (map_natCast ..)).trans hk⟩
  have cl (n) : IsClosed (S n) := by
    obtain ⟨x, hx : eps p n _ = _⟩ := ne n
    rw [show S n = Metric.closedBall x ((p.val : ℝ)^(-(n : ℤ))) from
      Set.ext fun y => by rw [Metric.mem_closedBall, ← eps_iff, hx]; rfl]
    exact Metric.isClosed_closedBall
  have nest (n) : S (n + 1) ⊆ S n :=
    fun x (hx : eps p (n + 1) x = _) =>
      show eps p n x = z n by rw [← eps_next, hx, h]
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S
    nest ne (cl 0).isCompact cl
  exact ⟨x, Set.mem_iInter.mp hx⟩

/-! ## Kummer -/

variable {ζ : Ω}

/-- Kummer cocycle on roots, in Betti coordinates. -/
def kum (g : ΓQ) (ζ : Ω) : ℤ_[p] :=
  Classical.epsilon fun x => ∀ n, g (path p (g⁻¹ ζ) n) = path p ζ n * eps p n x

lemma kum_rule (h : Good ζ) (g : ΓQ) :
    ∀ n, g (path p (g⁻¹ ζ) n) = path p ζ n * eps p n (kum p g ζ) := by
  refine Classical.epsilon_spec (p := fun x => ∀ n,
    g (path p (g⁻¹ ζ) n) = path p ζ n * eps p n x) ?_
  obtain ⟨x, hx⟩ := exists_eps p (fun n => g (path p (g⁻¹ ζ) n) / path p ζ n)
    (fun n => by rw [div_pow, ← map_pow, path_next p h, path_next p (h.map _)])
    (fun n => by
      rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ (path_ne p h _)), ← map_pow,
        path_pow p (h.map _), path_pow p h, map_sub, map_one]
      congr 1
      exact g.apply_symm_apply _)
  exact ⟨x, fun n => by rw [hx, mul_div_cancel₀ _ (path_ne p h _)]⟩

private lemma kum_eq (h : Good ζ) (g : ΓQ) (x : ℤ_[p])
    (he : ∀ n, g (path p (g⁻¹ ζ) n) = path p ζ n * eps p n x) :
    kum p g ζ = x :=
  ext_eps p (fun n => mul_left_cancel₀ (path_ne p h n)
    ((kum_rule p h g n).symm.trans (he n)))

lemma kum_mul (h : Good ζ) (g g' : ΓQ) :
    kum p (g * g') ζ = kum p g ζ + (cyc ℚ p g).val * kum p g' (g⁻¹ ζ) := by
  refine kum_eq p h _ _ fun n => ?_
  change g (g' (path p (g'⁻¹ (g⁻¹ ζ)) n)) = _
  rw [kum_rule p (h.map _), map_mul, kum_rule p h, eps_add, eps_map, mul_assoc]

lemma kum_conj (h : Good ζ) : kum p qbarConj ζ = 0 := by
  refine kum_eq p h _ _ fun n => ?_
  rw [eps_zero, mul_one, inv_qbarConj, conj_path p (h.map _), qbarConj_qbarConj]

private lemma eps_sum (n : ℕ) (s : Finset Ω) (f : Ω → ℤ_[p]) :
    eps p n (∑ ξ ∈ s, f ξ) = ∏ ξ ∈ s, eps p n (f ξ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [eps_zero]
  | @insert ξ s h ih => rw [sum_insert h, eps_add, ih, prod_insert h]

lemma kum_dist (q : Nat.Primes) (h : Good ζ) (g : ΓQ) :
    ∑ ξ ∈ kids q ζ, kum p g ξ = kum p g ζ := by
  symm
  refine kum_eq p h _ _ fun n => ?_
  rw [eps_sum, ← prod_path p q h, ← prod_mul_distrib, ← prod_path p q (h.map _),
    ← prod_kids_map, map_prod]
  exact prod_congr rfl fun ξ hξ => kum_rule p (h.kid q hξ) g n

-- Same principle as `Common.eventually_gal_fixed`, here at any point.
open IntermediateField in
lemma gal_around {K : Type} [Field K] (x : AlgebraicClosure K) (g : GalAbs K) :
    ∀ᶠ h in 𝓝 g, h x = g x := by
  have := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := K) x)
  have he : g⁻¹ * g ∈ K⟮x⟯.fixingSubgroup := by simp
  filter_upwards [
    (tendsto_const_nhds.mul tendsto_id) (K⟮x⟯.fixingSubgroup_isOpen.mem_nhds he)] with h hh
  apply (g⁻¹).injective
  change (g⁻¹ * h) x = (g⁻¹ * g) x
  rw [inv_mul_cancel]
  exact (mem_fixingSubgroup_iff K⟮x⟯ (g⁻¹ * h)).mp hh x (mem_adjoin_simple_self K x)

lemma kum_continuous (h : Good ζ) : Continuous (fun g => kum p g ζ) := by
  refine continuous_iff_continuousAt.mpr fun g => Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨n, hn⟩ := ((small p).eventually_lt_const hε).exists
  filter_upwards [continuous_inv.continuousAt.eventually (gal_around ζ (g⁻¹)),
    gal_around (path p (g⁻¹ ζ) n) g] with g' h₁ h₂
  refine lt_of_le_of_lt ((eps_iff p n _ _).mp ?_) hn
  apply mul_left_cancel₀ (path_ne p h n)
  rw [← kum_rule p h, ← kum_rule p h, h₁, h₂]

/-! ## Unramifiedness -/

open scoped BSD.LocalNorm

lemma stays {F : Type} [NontriviallyNormedField F] [LocalFld F]
    {g : GalAbs F} (hg : g ∈ localInertia F)
    {x y : AlgebraicClosure F} {n : ℕ} [NeZero n]
    (hy : ‖y‖ = 1) (hgy : g y = y) (h : x ^ n = y) (hn : ‖(n : AlgebraicClosure F)‖ = 1) :
    g x = x := by
  have hx : ‖x‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (NeZero.ne n)).mp
    rw [← norm_pow, h, hy, one_pow]
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (hx ▸ one_ne_zero)
  rw [← div_eq_one_iff_eq hx0]
  apply root_eq_one hn
  · rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ hx0), ← map_pow, h, hgy]
  · rw [div_sub_one hx0, norm_div, hx, div_one]
    exact hg x hx.le

private lemma unit_norm {F : Type} [NormedField F] [IsUltrametricDist F] (f : Ω →+* F)
    (h : Good ζ) {n : ℕ} [NeZero n] (hζ : ζ ^ n = 1) (hn : ‖(n : F)‖ = 1) :
    ‖1 - f ζ‖ = 1 := by
  apply le_antisymm
  · rw [sub_eq_add_neg]
    apply (IsUltrametricDist.norm_add_le_max ..).trans
    rw [norm_one, norm_neg, h.norm, max_self]
  · rw [norm_sub_rev]
    refine le_of_not_gt fun he => h.ne_one (f.injective ?_)
    rw [map_one]
    exact root_eq_one hn _ (by rw [← map_pow, hζ, map_one]) he

lemma kum_unram {N : ℕ} (hN : 1 < N) (hζ : ζ ∈ level N)
    (v : FPlace ℚ) (hv : v.p ≠ p) (hn : ¬ v.p.val ∣ N)
    (g : ΓQ) (hg : g ∈ v.inertia) : kum p g ζ = 0 := by
  have h := good hN hζ
  have hζ' := ((level_iff (by omega)).mp hζ).pow_eq_one
  have : NeZero N := ⟨by omega⟩
  obtain ⟨σ, hσ, rfl⟩ := hg
  let f : Ω →+* AlgebraicClosure v.Completion := v.prolong.toRingHom
  have comm (x) : f (v.loc σ x) = σ (f x) :=
    GalAbs.restrict_apply v.prolong σ x
  have hon : ‖(N : AlgebraicClosure v.Completion)‖ = 1 := by
    simpa [norm_nat_one v hn] using norm_algebraMap (AlgebraicClosure v.Completion)
      (N : v.Completion)
  have hop : ‖(p.val : AlgebraicClosure v.Completion)‖ = 1 := by
    simpa [norm_prime_one v hv] using norm_algebraMap (AlgebraicClosure v.Completion)
      (p.val : v.Completion)
  have he : σ (f ζ) = f ζ :=
    stays hσ norm_one (map_one _) (by rw [← map_pow, hζ', map_one]) hon
  have he' : (v.loc σ)⁻¹ ζ = ζ := by
    apply (v.loc σ).injective
    rw [show (v.loc σ) ((v.loc σ)⁻¹ ζ) = ζ from (v.loc σ).apply_symm_apply _]
    exact f.injective (by rw [comm, he])
  refine kum_eq p h (v.loc σ) _ fun n => ?_
  rw [eps_zero, mul_one, he']
  apply f.injective
  rw [comm]
  exact stays hσ (unit_norm f h hζ' hon) (by rw [map_sub, map_one, he])
    (by rw [← map_pow, path_pow p h n, map_sub, map_one])
    (show ‖((p.val ^ n : ℕ) : AlgebraicClosure v.Completion)‖ = 1 by
      rw [Nat.cast_pow, norm_pow, hop, one_pow])

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Soule
