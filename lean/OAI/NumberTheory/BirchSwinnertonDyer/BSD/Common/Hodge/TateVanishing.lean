module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Ax
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.PeriodAction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DRFil
import OAI.NumberTheory.BirchSwinnertonDyer.Inertia
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.BaseExtension

/-!
# Tate's vanishing of twisted invariants

An elementary normalized trace bound on the cyclotomic tower shows
that a character admitting a Cp eigenvector and factoring via χ
must have finite order. Thus vanishing for nonzero powers of χ. The eigenvector is in the
closure of the tower by Ax. We can suppose it's near 1 by first
working over an open subgroup and then forming a product of conjugates.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge
open IntermediateField Polynomial

variable (p : Nat.Primes)

private lemma exists_gamma (i : ℕ) : ∃ g : Gp p, (cyc ℚ_[p] p g).val = ↑(1 + p.val * i) := by
  have hu : IsUnit (↑(1 + p.val * i) : ℤ_[p]) := by
    by_contra hn
    change _ ∈ IsLocalRing.maximalIdeal ℤ_[p] at hn
    rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_natCast] at hn
    simp at hn
  obtain ⟨g, -, hg⟩ := cyc_surjective_localInertia p hu.unit
  exact ⟨g, by rw [hg, IsUnit.unit_spec]⟩

private def gamma (i : ℕ) : Gp p := (exists_gamma p i).choose

private lemma cyc_gamma (i : ℕ) :
    (cyc ℚ_[p] p (gamma p i)).val = ↑(1 + p.val * i) :=
  (exists_gamma p i).choose_spec

variable {p}

private lemma gamma_apply (i : ℕ) {n : ℕ} {x : PadicAlgCl p} (hx : x^(p.val^n) = 1) :
    gamma p i x = x * (x^p.val)^i := by
  rw [cycMod_spec _ hx, ← cyc_toZModPow, cyc_gamma, map_natCast, ZMod.val_natCast,
    ← pow_eq_pow_mod _ hx, pow_add, pow_one, pow_mul]

/-- Normalized trace down to the p-th cyclotomic field, on a layer.
(The extension outside that layer is not important.) -/
private def av (p : Nat.Primes) (n : ℕ) : Module.End ℚ_[p] (PadicAlgCl p) :=
  (↑(p.val^n) : ℚ_[p])⁻¹ •
    ∑ i ∈ Finset.range (p.val^n), (gamma p i).toLinearMap

private lemma av_root (n : ℕ) (x : PadicAlgCl p) (hx : x^(p.val^(n+1)) = 1) :
    x^p.val = 1 ∧ av p n x = x ∨ x^p.val ≠ 1 ∧ av p n x = 0 := by
  have hxn : (x^p.val)^(p.val^n) = 1 := by rw [← pow_mul, ← pow_succ', hx]
  rw [av, LinearMap.smul_apply, LinearMap.sum_apply]
  simp only [AlgEquiv.toLinearMap_apply, gamma_apply _ hx]
  rw [← Finset.mul_sum]
  by_cases h : x^p.val = 1
  · refine Or.inl ⟨h, ?_⟩
    simp only [h, one_pow, Finset.sum_const, Finset.card_range, nsmul_one]
    rw [Algebra.smul_def, map_inv₀, map_natCast, mul_comm x, inv_mul_cancel_left₀]
    exact Nat.cast_ne_zero.mpr (pow_ne_zero _ p.2.ne_zero)
  · exact Or.inr ⟨h, by rw [geom_sum_eq h, hxn]; simp⟩

private lemma av_root_norm (n : ℕ) (x : PadicAlgCl p) (hx : x^(p.val^(n+1)) = 1) :
    ‖av p n x‖ ≤ 1 := by
  rcases av_root n x hx with ⟨he, h⟩ | ⟨-, h⟩
  · rw [h]
    by_contra! hn
    exact (one_lt_pow₀ hn p.2.ne_zero).ne (by rw [← norm_pow, he, norm_one])
  · simp [h]

private lemma av_pi (p : Nat.Primes) (n j : ℕ) (x : PadicAlgCl p)
    (hx : x^(p.val^(n+1)) = 1) :
    ‖av p n (x * (zeta p (n+1) - 1)^j)‖ ≤ 1 := by
  induction j generalizing x with
  | zero => rw [pow_zero, mul_one]; exact av_root_norm _ _ hx
  | succ j ih =>
    rw [pow_succ', ← mul_assoc, mul_sub, mul_one, sub_mul, map_sub, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (ih _ ?_) ?_)
    · rw [mul_pow, hx, (zeta_primitive _ _).pow_eq_one, one_mul]
    · rw [norm_neg]
      exact ih x hx

@[expose] def layer (p : Nat.Primes) (n : ℕ) : IntermediateField ℚ_[p] (PadicAlgCl p) :=
  adjoin _ {zeta p (n+1)}

variable {n : ℕ}

private lemma expansion {x : PadicAlgCl p} (hx : x ∈ layer p n) :
    ∃ P : ℚ_[p][X], aeval (zeta p (n+1)) P = x ∧ P.degree < ↑(Nat.totient (p.val^(n+1))) := by
  change x ∈ (adjoin ℚ_[p] {zeta p (n+1)}).toSubalgebra at hx
  rw [adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic _),
    Algebra.adjoin_singleton_eq_range_aeval] at hx
  obtain ⟨P, rfl⟩ := hx
  have hroot : aeval (zeta p (n+1)) (cyclotomic (p.val^(n+1)) ℚ_[p]) = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic]
    exact isRoot_cyclotomic_iff.mpr (zeta_primitive _ _)
  refine ⟨_, aeval_modByMonic_eq_self_of_root hroot, ?_⟩
  exact (degree_modByMonic_lt _ (cyclotomic.monic _ _)).trans_eq (degree_cyclotomic _ _)

/-- Uniform bound by orthogonality of the powers of the uniformizer. -/
private lemma expansion_bound {x : PadicAlgCl p} (hx : x ∈ layer p n) :
    ∃ P : ℚ_[p][X],
      ∑ i ∈ P.support, P.coeff i • (zeta p (n+1)-1)^i = x ∧
      ∀ i ∈ P.support, ‖P.coeff i‖ < p.val * ‖x‖ := by
  have hp : (1 : ℝ) < p.val := by exact_mod_cast p.2.one_lt
  let π := zeta p (n+1) - 1
  let d := Nat.totient (p.val^(n+1))
  have hn : ‖π‖^d = (p.val : ℝ)⁻¹ := by
    unfold π d
    rw [norm_sub_rev, norm_one_sub_primitive _ _ (zeta_primitive _ _),
      ← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap', Padic.norm_p]
  have hpos : 0 < ‖π‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr ((zeta_primitive _ _).ne_one
      (one_lt_pow₀ p.2.one_lt (by omega))))
  have hlt : ‖π‖ < 1 := by
    by_contra! h
    exact (hn.trans_lt (inv_lt_one_of_one_lt₀ hp)).not_ge (one_le_pow₀ h)
  obtain ⟨P, he, hd⟩ : ∃ P : ℚ_[p][X], aeval π P = x ∧ P.degree < ↑d := by
    obtain ⟨P, rfl, hd⟩ := expansion hx
    refine ⟨taylor 1 P, ?_, by rw [degree_taylor]; exact hd⟩
    unfold π
    rw [taylor_apply, aeval_comp, map_add, aeval_X, aeval_C, map_one, sub_add_cancel]
  have hi (i : ℕ) (h : i ∈ P.support) : i < d := WithBot.coe_lt_coe.mp
    ((le_degree_of_ne_zero (mem_support_iff.mp h)).trans_lt hd)
  let f := fun i => P.coeff i • π^i
  have hf (i : ℕ) (h : i ∈ P.support) :
      ‖f i‖ = ‖π‖ ^ ((i : ℤ) + d * (P.coeff i).valuation) := by
    unfold f
    rw [norm_smul, norm_pow, zpow_add₀ hpos.ne', zpow_natCast, zpow_mul, zpow_natCast, hn,
      Padic.norm_eq_zpow_neg_valuation (mem_support_iff.mp h), zpow_neg, inv_zpow, mul_comm]
  have hdif : Set.Pairwise ↑P.support (fun i j => ‖f i‖ ≠ ‖f j‖) := by
    intro i hai j haj ne eq
    rw [hf i hai, hf j haj] at eq
    have h := congrArg (· % (d : ℤ)) ((zpow_right_strictAnti₀ hpos hlt).injective eq)
    rw [Int.add_mul_emod_self_left, Int.add_mul_emod_self_left,
      Int.emod_eq_of_lt (by omega) (by exact_mod_cast hi i hai),
      Int.emod_eq_of_lt (by omega) (by exact_mod_cast hi j haj)] at h
    exact ne (by omega)
  have hs : ∑ i ∈ P.support, f i = x := by
    rw [← he]
    conv_rhs => rw [P.as_sum_support_C_mul_X_pow]
    simp only [map_sum, map_mul, map_pow, aeval_C, aeval_X, f, Algebra.smul_def]
  refine ⟨P,hs,fun i h => ?_⟩
  rw [←hs, IsUltrametricDist.norm_sum_eq_sup'_of_pairwise_ne ⟨i, h⟩ hdif]
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left
    (Finset.le_sup' (fun i => ‖f i‖) h) (by positivity))
  unfold f
  rw [norm_smul,norm_pow,mul_left_comm]
  apply lt_mul_of_one_lt_right (norm_pos_iff.mpr (mem_support_iff.mp h))
  rw [mul_comm, ← inv_lt_iff_one_lt_mul₀ (by positivity), ←hn]
  exact (pow_right_strictAnti₀ hpos hlt) (hi i h)

private lemma av_bound {x : PadicAlgCl p} (hx : x ∈ layer p n) :
    ‖av p n x‖ ≤ p.val * ‖x‖ := by
  obtain ⟨P,h,hb⟩ := expansion_bound hx
  conv_lhs => rw [← h,map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) (fun i h => ?_)
  rw [map_smul, norm_smul]
  refine le_trans (mul_le_of_le_one_right (norm_nonneg _) ?_) (hb i h).le
  simpa using av_pi p n i 1 (one_pow _)

lemma layer.integral {x : PadicAlgCl p} (hx : x ∈ layer p n) (bx : ‖x‖ ≤ 1) :
    x ∈ Subring.closure ({zeta p (n+1)} ∪
      algebraMap ℚ_[p] (PadicAlgCl p) '' {a | ‖a‖ ≤ 1}) := by
  obtain ⟨P,he,hb⟩ := expansion_bound hx
  rw [← he]
  refine Subring.sum_mem _ (fun i h => ?_)
  rw [Algebra.smul_def]
  refine mul_mem (Subring.subset_closure <| Or.inr ⟨_, ?_,rfl⟩)
    (by apply pow_mem; apply sub_mem _ (one_mem _); exact Subring.subset_closure (Or.inl rfl))
  have lt := (hb i h).trans_le (mul_le_of_le_one_right (by positivity) bx)
  have hp : (1 : ℝ) < p.val := by exact_mod_cast p.2.one_lt
  change ‖_‖ ≤ 1
  rw [Padic.norm_eq_zpow_neg_valuation (mem_support_iff.mp h)] at lt ⊢
  have t := (zpow_right_strictMono₀ hp).lt_iff_lt.mp (lt.trans_eq (zpow_one _).symm)
  exact zpow_le_one_of_nonpos₀ hp.le (by omega)


private lemma av_gamma {x : PadicAlgCl p} (hx : x ∈ layer p n)
    (g : Gp p) (hg : ∀ x, x^p.val = 1 → g x = x) :
    g x ∈ layer p n ∧ av p n (g x) = av p n x := by
  obtain ⟨P, rfl, -⟩ := expansion hx
  rw [aeval_eq_sum_range, map_sum]
  have hs (a : ℚ_[p]) (y : PadicAlgCl p) : g (a • y) = a • g y :=
    g.toLinearMap.map_smul _ _
  constructor
  · refine (layer p n).sum_mem (fun i _ => ?_)
    rw [hs, map_pow, cycMod_spec _ (zeta_primitive _ _).pow_eq_one]
    have h : zeta p (n+1) ∈ layer p n := mem_adjoin_simple_self _ _
    exact (layer p n).smul_mem (pow_mem (pow_mem h _) _)
  · rw [map_sum, map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hs, map_smul, map_smul]
    congr 1
    have he : (zeta p (n+1)^i)^(p.val^(n+1)) = 1 := by
      rw [pow_right_comm, (zeta_primitive _ _).pow_eq_one, one_pow]
    generalize (zeta p (n+1)^i) = y at he ⊢
    rcases av_root _ _ he with ⟨h, -⟩ | ⟨h, hv⟩
    · rw [hg y h]
    · rw [hv]
      rcases av_root n (g y) (by rw [← map_pow, he, map_one]) with ⟨hy, -⟩ | ⟨-, hy⟩
      · exact (h (g.injective (by rw [map_pow, hy, map_one]))).elim
      · exact hy

lemma approx_layer {x : Cp p}
    (hx : ∀ g : Gp p, cyc ℚ_[p] p g = 1 → g • x = x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ), ∃ y ∈ layer p n, dist x (algebraMap _ _ y) < ε := by
  let L := ⨆ n, layer p n
  have ho (g : Gp p) (hg : g ∈ L.fixingSubgroup) : g • x = x := by
    have h : (cyc ℚ_[p] p g).val = 1 := by
      refine PadicInt.ext_of_toZModPow.mp (fun n => ?_)
      rw [cyc_toZModPow, map_one, ← Nat.cast_one, cycMod_unique_nat g (zeta_primitive p n),
        pow_one]
      apply (mem_fixingSubgroup_iff _ _).mp hg
      cases n with
      | zero => rw [zeta_zero]; exact L.one_mem
      | succ n => exact le_iSup (layer p) n (mem_adjoin_simple_self _ _)
    exact hx g (Units.ext h)
  obtain ⟨y, hy, hd⟩ := Cp.ax _ ho hε
  rw [← mem_fixedField_iff, InfiniteGalois.fixedField_fixingSubgroup] at hy
  have hm : Monotone (layer p) := by
    refine monotone_nat_of_le_succ (fun n => adjoin_simple_le_iff.mpr ?_)
    rw [← zeta_succ_pow]
    exact pow_mem (mem_adjoin_simple_self _ _) _
  change y ∈ (↑(iSup (layer p)) : Set _) at hy
  rw [coe_iSup_of_directed hm.directed_le, Set.mem_iUnion] at hy
  obtain ⟨n, hy⟩ := hy
  exact ⟨n, y, hy, hd⟩

private lemma chi_gamma (p : Nat.Primes) {k : ℤ} (hk : k ≠ 0) :
    chiQp p (gamma p 1)^k ≠ 1 := by
  rw [chiQp_apply, cyc_gamma, map_natCast]
  intro h
  have hq : (↑(1 + p.val * 1) : ℚ)^k = 1 := by
    apply (algebraMap ℚ ℚ_[p]).injective
    rw [map_zpow₀, map_natCast, map_one]
    exact h
  have hp : 1 < (↑(1 + p.val * 1) : ℚ) := by
    have := p.2.pos
    exact_mod_cast show 1 < 1 + p.val * 1 by omega
  exact hk ((zpow_right_strictMono₀ hp).injective (hq.trans (zpow_zero _).symm))

private lemma norm_eq {E : Type*} [SeminormedAddCommGroup E] [IsUltrametricDist E]
    {x y : E} (h : dist x y < ‖y‖) : ‖x‖ = ‖y‖ := by
  rw [dist_eq_norm] at h
  simpa only [sub_add_cancel, max_eq_right h.le] using
    IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne

lemma Cp.obstruction {x : Cp p}
    (hx : ∀ g : Gp p, cyc ℚ_[p] p g = 1 → g • x = x)
    (g : Gp p) (hg : ∀ x, x^p.val = 1 → g x = x) :
    (p.val : ℝ)⁻¹ ≤ dist (g • x - x) 1 := by
  have hp : (0 : ℝ) < p.val := by exact_mod_cast p.2.pos
  have cl : IsClosed {x : Cp p | (p.val : ℝ)⁻¹ ≤ dist (g • x - x) 1} :=
    isClosed_le continuous_const (by fun_prop)
  refine cl.closure_subset (Metric.mem_closure_iff.mpr (fun ε hε => ?_))
  obtain ⟨n, y, hy, hdist⟩ := approx_layer hx hε
  refine ⟨_,?_,hdist⟩
  rw [_root_.Set.mem_ofPred, dist_comm, dist_eq_norm, Cp.smul_algebraMap,
    ← map_one (algebraMap (PadicAlgCl p) (Cp p)), ← map_sub, ← map_sub, norm_algebraMap']
  obtain ⟨hgy,hg⟩ := av_gamma hy g hg
  have hone : av p n 1 = 1 := by
    rcases av_root (p := p) n 1 (one_pow _) with ⟨-, hv⟩ | ⟨hv, -⟩
    · exact hv
    · exact (hv (one_pow _)).elim
  have t := av_bound ((layer p n).sub_mem (layer p n).one_mem ((layer p n).sub_mem hgy hy))
  rwa [map_sub,map_sub,hg,sub_self,sub_zero,hone,norm_one,mul_comm,
    ← inv_le_iff_one_le_mul₀ hp] at t


private lemma if_near {x : Cp p}
    (hx : ∀ g : Gp p, cyc ℚ_[p] p g = 1 → g • x = x)
    (hx' : dist x 1 < (p.val : ℝ)⁻¹)
    (g : Gp p) (hg : ∀ x, x^p.val = 1 → g x = x)
    {a : ℚ_[p]} (ha : g • x = a • x) : a = 1 := by
  by_contra hn
  have h := Cp.obstruction (x := (a-1)⁻¹ • x)
    (fun g t => by rw [smul_comm g,hx g t]) g hg
  have e : a • x - x = (a-1) • x := by rw [sub_smul,one_smul]
  rw [smul_comm g, ha, ← smul_sub, e, inv_smul_smul₀ (sub_ne_zero.mpr hn)] at h
  exact hx'.not_ge h

private lemma induced_eigen (H : Subgroup (Gp p)) [Fintype (Gp p ⧸ H)]
    (a : Gp p →* ℚ_[p]) {x : Cp p} (hx : ∀ g ∈ H, g • x = a g • x) (g : Gp p) :
    g • (∏ q : Gp p ⧸ H, q.out • x) =
      a g ^ Fintype.card (Gp p ⧸ H) • (∏ q : Gp p ⧸ H, q.out • x) := by
  let e : Equiv.Perm (Gp p ⧸ H) := MulAction.toPerm g
  let t (q : Gp p ⧸ H) := (e q).out⁻¹ * (g * q.out)
  have ht (q) : t q ∈ H := by
    apply QuotientGroup.eq.mp
    calc
      _ = e q := Quotient.out_eq _
      _ = e ↑(q.out) := congrArg e (Quotient.out_eq _).symm
      _ = _ := rfl
  have hmul (q) : g * q.out = (e q).out * t q := (mul_inv_cancel_left _ _).symm
  have hprod : ∏ q, a (t q) = a g ^ Fintype.card (Gp p ⧸ H) := by
    have hne : ∏ q : Gp p ⧸ H, a q.out ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun _ _ => ((Group.isUnit _).map a).ne_zero)
    apply mul_left_cancel₀ hne
    conv_lhs => rw [← Equiv.prod_comp e (fun q => a q.out)]
    conv_rhs => rw [mul_comm, ← Finset.card_univ, ← Finset.prod_const]
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun q _ => by rw [← map_mul, ← map_mul, ← hmul])
  calc
    _ = ∏ q : Gp p ⧸ H, g • q.out • x :=
      map_prod (MulSemiringAction.toRingHom _ (Cp p) g) _ _
    _ = ∏ q, a (t q) • ((e q).out • x) :=
      Finset.prod_congr rfl (fun q _ => by
        rw [← mul_smul, hmul, mul_smul, hx _ (ht q), smul_comm])
    _ = _ := by
      rw [Finset.prod_smul, hprod, Equiv.prod_comp e (fun q => q.out • x)]

lemma Cp.eigen_finite_open (H : Subgroup (Gp p)) (hH : IsOpen (H : Set (Gp p)))
    (η : Gp p →* ℚ_[p]) (hη : ∀ g, cyc ℚ_[p] p g = 1 → η g = 1)
    {x : Cp p} (hne : x ≠ 0) (hx : ∀ g ∈ H, g • x = η g • x) :
    ∃ m : ℕ, 0 < m ∧ ∀ g, η g ^ m = 1 := by
  have hp : (1 : ℝ) < p.val := by exact_mod_cast p.2.one_lt
  have hp' : 0 < (p.val : ℝ)⁻¹ := by positivity
  let U := {y | dist (x * y) 1 < (p.val : ℝ)⁻¹}
  have ho : IsOpen U :=
    isOpen_lt ((continuous_const.mul continuous_id).dist continuous_const) continuous_const
  have hu : U.Nonempty := ⟨x⁻¹, by simp [U, hne, hp']⟩
  obtain ⟨-, hy, a, rfl⟩ := (Cp.denseRange p).inter_open_nonempty U ho hu
  let y := x * algebraMap _ _ a
  change dist y 1 < _ at hy
  let T := H ⊓ MulAction.stabilizer (Gp p) a
  have := T.quotient_finite_of_isOpen (hH.inter (stabilizer_isOpen_of_isIntegral a))
  let := Fintype.ofFinite (Gp p ⧸ T)
  have hgy (g) (hg : g ∈ T) : g • y = η g • y := by
    unfold y
    rw [smul_mul', hx _ hg.1, Cp.smul_algebraMap, show g a = a from hg.2, smul_mul_assoc]
  let m := Nat.card (ZMod p)ˣ
  refine ⟨m * Fintype.card (Gp p ⧸ T), Nat.mul_pos Nat.card_pos Fintype.card_pos, fun g => ?_⟩
  rw [pow_mul, ← map_pow]
  have hg (u) (hu : u ^ p.val = 1) : (g^m) u = u := by
    rw [cycMod_spec _ hu, map_pow, pow_card_eq_one', Units.val_one, ZMod.val_one, pow_one]
  have he := induced_eigen T η hgy
  apply if_near (fun g' h => (he g').trans (by rw [hη g' h,one_pow,one_smul])) _ _ hg (he _)
  refine Finset.prod_induction _ (fun z => dist z 1 < (p.val : ℝ)⁻¹) ?_ ?_ ?_
  · intro b c hb hc
    have hn : ‖b‖ = 1 := (norm_eq (show dist b 1 < ‖(1 : Cp p)‖ by
      rw [norm_one]; exact hb.trans (inv_lt_one_of_one_lt₀ hp))).trans (norm_one)
    refine (dist_triangle_max _ b _).trans_lt (max_lt ?_ hb)
    rw [dist_eq_norm, ← mul_sub_one, norm_mul, hn, one_mul]
    exact (dist_eq_norm ..).symm.trans_lt hc
  · simpa using hp'
  · intro q _
    rw [← smul_one q.out, dist_smul]
    exact hy

lemma Cp.tate (H : Subgroup (Gp p)) (hH : IsOpen (H : Set (Gp p))) {x : Cp p} {k : ℤ}
    (hk : k ≠ 0) (hx : ∀ g ∈ H, g • x = chiQp p g ^ k • x) : x = 0 := by
  by_contra hn
  let η : Gp p →* ℚ_[p] :=
    { toFun g := chiQp p g ^ k
      map_one' := by simp
      map_mul' _ _ := by rw [map_mul,mul_zpow] }
  obtain ⟨m,hm,he⟩ := Cp.eigen_finite_open H hH η (fun g h => by simp [η,chiQp_apply,h]) hn hx
  apply chi_gamma p (mul_ne_zero hk (Nat.cast_ne_zero.mpr hm.ne'))
  rw [zpow_mul,zpow_natCast]
  exact he _

/-! ## Constants in Cp and B_dR -/

variable (K : Base p)

lemma Cp.fixed {x : Cp p} (hx : ∀ g, K.iota g • x = x) :
    ∃ c : K, algebraMap _ _ c = x := by
  have hc : IsClosed (Set.range (algebraMap K (Cp p))) := by
    have hi : Isometry (algebraMap K (Cp p)) := Isometry.of_dist_eq (fun a b => by
      rw [dist_eq_norm, ← map_sub, norm_algebraMap', dist_eq_norm])
    exact hi.isClosedEmbedding.isClosed_range
  apply hc.closure_subset
  refine Metric.mem_closure_iff.mpr (fun ε hε => ?_)
  obtain ⟨y, hy, hd⟩ := Cp.ax K.iota.toMonoidHom.range (by rintro _ ⟨g, rfl⟩; exact hx g) hε
    (x := x)
  rw [K.iota_range, ← mem_fixedField_iff, InfiniteGalois.fixedField_fixingSubgroup] at hy
  obtain ⟨c, rfl⟩ := hy
  exact ⟨_, ⟨c, IsScalarTower.algebraMap_apply _ _ _ c⟩, hd⟩

lemma Cp.tate_base {x : Cp p} {k : ℤ}
    (hk : k ≠ 0) (hx : ∀ g, K.iota g • x = chiQp p (K.iota g) ^ k • x) : x = 0 :=
  Cp.tate K.iota.toMonoidHom.range K.openEmbedding_iota.isOpen_range hk (by
    rintro _ ⟨g, rfl⟩
    exact hx g)

namespace BDR

private lemma fil_improve {i : ℤ} {x : BDR p}
    (hx : x ∈ fil p i) (hc : K.constant x = 0)
    (hg : ∀ g, K.iota g • x - x ∈ fil p (i+1)) : x ∈ fil p (i+1) := by
  by_cases hi : i = 0
  · subst i
    rw [mem_fil_zero] at hx
    obtain ⟨c, he⟩ := Cp.fixed K (x := residue x) (fun g => by
      rw [← residue_smul _ hx, ← sub_eq_zero, ← map_sub]
      exact residue_eq_zero (hg g))
    have hp : algebraMap _ (BDR p) c ∈ plus p :=
      (mem_fil_zero _).mp ((K.algebraMap_mem_fil_iff _ _).mpr (Or.inl le_rfl))
    have hd : x - algebraMap _ (BDR p) c ∈ fil p 1 := by
      rw [← residue_eq_zero_iff ((plus p).sub_mem hx hp), map_sub, K.residue_algebraMap,
        he, sub_self]
    have hec := K.constant_eq_zero hd
    rw [map_sub, K.constant_algebraMap, hc, sub_eq_zero] at hec
    rwa [← hec, map_zero, sub_zero] at hd
  rw [← residue_div_t_eq_zero_iff hx]
  refine Cp.tate_base K (neg_ne_zero.mpr hi) (fun g => ?_)
  rw [zpow_neg, eq_inv_smul_iff₀ (chiQp_zpow_ne_zero _ _),
    ← residue_smul _ ((mem_fil _ _).mp hx),
    ← residue.map_smul_of_tower, ← smul_div_t, ← sub_eq_zero, ← map_sub, ← sub_div]
  exact residue_eq_zero ((div_t_mem_fil_iff ..).mpr (by rw [add_comm]; exact hg _))

lemma fixed_extract {i : ℤ} {x : BDR p} (h : ∀ g, K.iota g • x - x ∈ fil p i) :
    x - algebraMap _ _ (K.constant x) ∈ fil p i := by
  let y := x - algebraMap _ _ (K.constant x)
  change y ∈ _
  by_contra hy
  obtain ⟨j, hj, hj'⟩ := exists_exact_fil (x := y) (fun e => hy (e.symm ▸ (fil p i).zero_mem))
  have hjlt : j < i := lt_of_not_ge (fun hle => hy (fil_anti p hle hj))
  refine hj' (fil_improve K hj ?_ (fun g => ?_))
  · unfold y
    rw [map_sub, K.constant_algebraMap, sub_self]
  · unfold y
    rw [smul_sub, K.smul_algebraMap, sub_sub_sub_cancel_right]
    exact fil_anti p (by omega) (h _)

lemma fixed_impl {x : BDR p} (h : ∀ g, K.iota g • x = x) :
    ∃ y : K, algebraMap _ _ y = x :=
  ⟨_, (sub_eq_zero.mp (fil_sep (fun _ => fixed_extract K
    (fun g => by rw [h g, sub_self]; exact (fil p _).zero_mem)))).symm⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.BDR
