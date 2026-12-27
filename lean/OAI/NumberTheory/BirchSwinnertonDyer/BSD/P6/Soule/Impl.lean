module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SouleDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Split.Consts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RationalCupInvariant
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Soule.Branches
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Soule.Jet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.PeriodAction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Reciprocity

/-!
Limits of jet primitives; calculation of the local evaluation.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Soule

open Common Common.Hodge Finset Filter Topology Split

variable (p : Nat.Primes) (t : ℕ) (d : Bool)

/-! ## A nearly equivariant period -/

private def step (n : ℕ) (r : Ω → ΓQ) : J p t :=
  ∑ ζ ∈ level (tower p d n), emb p t (flag p d n ζ) * B p t (tower p d n) ζ (r ζ)

private def mainStep (n : ℕ) : J p t := step p t d n (label (tower p d n))

private lemma step_change {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ r : Ω → ΓQ,
      (∀ ζ ∈ level (tower p d (n+1)), r ζ (bettiRoot (tower p d n)) = ζ ^ p.val) →
      dist (step p t d (n+1) r) (mainStep p t d (n+1)) ≤ ε := by
  let M := ‖emb p t (seed d)‖ + 1
  have hM : 0 < M := by dsimp [M]; positivity
  filter_upwards [B_var p t d (div_pos hε hM)] with n hn
  intro r hr
  rw [dist_eq_norm, mainStep, step, step, ← sum_sub_distrib]
  refine bound_sum hε.le (fun ζ hζ => ?_)
  rw [← mul_sub]
  have le : ‖emb p t (flag p d (n+1) ζ)‖ ≤ M := by
    rw [flag_eq hζ]
    rcases χ_cases d (label (tower p d (n+1)) ζ) with e|e <;> simp [e, M]
  rw [mul_comm]
  exact (norm_mul_le ..).trans ((mul_le_mul_of_nonneg_left le (norm_nonneg _)).trans
    ((le_div_iff₀ hM).mp (hn ζ hζ _ _
      (by rw [← root_next n, labelled pos hζ]) (hr ζ hζ))))

private lemma step_repeat {n : ℕ} (hn : 1 ≤ n) (r : Ω → ΓQ) :
    step p t d (n+1) (fun ξ => r (ξ ^ p.val)) = step p t d n r := by
  rw [step, ← sum_down_p hn]
  refine sum_congr rfl fun ζ hζ => ?_
  rw [← B_sum (good (high hn) hζ), mul_sum]
  exact sum_congr rfl fun ξ hξ => by rw [flag_next, (kids_iff p).mp hξ, tower_next]

private lemma step_lim : ∃ Y, Tendsto (mainStep p t d) atTop (𝓝 Y) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.mpr fun ε hε => ?_)
  obtain ⟨n,hn⟩ := eventually_atTop.mp
    ((step_change p t d (half_pos hε)).and (eventually_ge_atTop 1))
  refine ⟨n, fun i hi => ?_⟩
  induction i, hi using Nat.le_induction with
  | base => simpa
  | succ i hi ih =>
    refine (IsUltrametricDist.dist_triangle_max ..).trans_lt (max_lt ?_ ih)
    rw [dist_comm, mainStep, ← step_repeat p t d (hn i hi).2]
    exact ((hn i hi).1 _ (fun ζ hζ => labelled pos ((down (hn i hi).2).mp hζ))).trans_lt
      (half_lt_self hε)

-- Relabel before acting by g.
private def relabel (n : ℕ) (g : ΓQ) (ζ : Ω) : ΓQ :=
  g⁻¹ * label (tower p d n) (g ζ)

private lemma relabel_rule (n : ℕ) (g : ΓQ) (ζ : Ω) (hζ : ζ ∈ level (tower p d (n+1))) :
    relabel p d (n+1) g ζ (bettiRoot (tower p d n)) = ζ ^ p.val := by
  rw [← root_next n]
  congr 1
  change g⁻¹ (label _ _ _) = ζ
  rw [labelled pos (level_map pos hζ _)]
  exact g.symm_apply_apply _

private lemma relabel_lim {Y} (hy : Tendsto (mainStep p t d) atTop (𝓝 Y)) (g : ΓQ) :
    Tendsto (fun n => step p t d n (relabel p d n g)) atTop (𝓝 Y) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨n,hn⟩ := eventually_atTop.mp (step_change p t d (half_pos hε))
  filter_upwards [eventually_gt_atTop n, Metric.tendsto_nhds.mp hy ε hε] with i hi ei
  cases i with
  | zero => omega
  | succ i =>
    exact (IsUltrametricDist.dist_triangle_max ..).trans_lt (max_lt
      ((hn i (Nat.le_of_lt_succ hi) _ (relabel_rule p d i g)).trans_lt (half_lt_self hε))
      ei)

private def zStep (n : ℕ) (g : ΓQ) : ℚ_[p] :=
  ∑ ζ ∈ level (tower p d n),
    χ d (label (tower p d n) ζ) * arg p (label (tower p d n) ζ) ^ (-(t:ℤ)) * (kum p g ζ : ℚ_[p])

private lemma zStep_lim (g : ΓQ) :
    Tendsto (fun n => zStep p t d n g) atTop (𝓝 (w p d t g : ℚ_[p])) := by
  have c : Continuous (algebraMap ℤ_[p] ℚ_[p]) := continuous_algebraMap _ _
  refine ((c.tendsto _).comp (tendsto_w d t g)).congr fun n => ?_
  rw [Function.comp_apply, map_sum]
  refine sum_congr rfl fun ζ _ => ?_
  dsimp only
  rw [map_mul, map_mul, map_intCast, arg_eq]
  congr 2
  let f := Units.map (algebraMap ℤ_[p] ℚ_[p]).toMonoidHom
  change (f _).val = (f _).val ^ _
  rw [map_zpow, Units.val_zpow_eq_zpow_val]

private lemma transform (ht : 2 ≤ t) (g : Gp p) (n : ℕ) (hn : 1 ≤ n) :
    arg p (glob g) ^ (-(t:ℤ)) • σ t g (step p t d n (relabel p d n (glob g))) =
      mainStep p t d n + zStep p t d n (glob g) • (emb p t (seed d) * τ p t) +
        (ulog p (arg p (glob g)) * (pValue p d t : ℚ_[p])) • (τ p t) ^ t := by
  rw [step, ← sum_level_map pos _ (glob g)⁻¹, map_sum, smul_sum,
    mainStep, step, zStep, sum_smul, mul_smul, ← sum_top p t d ht hn,
    smul_sum, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun ζ hζ => by
    rw [relabel, map_mul, σ_emb, flag_galois, show glob g ((glob g)⁻¹ ζ) = ζ from (glob g).apply_symm_apply _,
      ← mul_smul_comm, B_galois ht (good (high hn) hζ), mul_add, mul_add,
      mul_smul_comm _ _ ((t : ℚ_[p]) • _)]
    congr 2
    rw [flag_eq hζ, map_mul, map_intCast, mul_assoc, mul_smul_comm _ (emb p t _),
      mul_assoc, mul_smul ((χ d _ : ℤ) : ℚ_[p]), Algebra.smul_def ((χ d _ : ℤ) : ℚ_[p]), map_intCast]

private lemma period (ht : 2 ≤ t) :
    ∃ Y, ∀ g : Gp p,
      arg p (glob g) ^ (-(t:ℤ)) • σ t g Y =
        Y + (w p d t (glob g) : ℚ_[p]) • (emb p t (seed d) * τ p t) +
          (ulog p (arg p (glob g)) * (pValue p d t : ℚ_[p])) • (τ p t) ^ t := by
  obtain ⟨Y,hy⟩ := step_lim p t d
  refine ⟨Y, fun g => ?_⟩
  apply tendsto_nhds_unique _
    ((hy.add ((zStep_lim p t d (glob g)).smul_const _)).add_const _)
  exact ((((continuous_σ t g).tendsto _).comp (relabel_lim p t d hy (glob g))).const_smul
    (arg p (glob g) ^ (-(t:ℤ)))).congr'
    ((eventually_ge_atTop 1).mono (transform p t d ht g))

/-! ## Divide by the period and apply reciprocity -/

private lemma seed_lift :
    ∃ x : BDRPlus p, algebraMap _ (J p t) x = emb p t (seed d) ∧
      algebraMap _ (BDR p) x = ramp p d := by
  refine ⟨algebraMap (PadicAlgCl p) _ ((ratPlace p).prolong (seed d)), ?_, ?_⟩
  · rw [← IsScalarTower.algebraMap_apply]
    rfl
  · rw [← IsScalarTower.algebraMap_apply]
    cases d <;> simp [seed_eq, ramp]

private lemma divide (g : Gp p) (y : BDRPlus p) (z₀ L : ℚ_[p])
    (h : chiQp p g ^ (-(t:ℤ)) • σ t g (algebraMap _ _ y) =
      algebraMap _ _ y + z₀ • (emb p t (seed d) * τ p t) - L • (τ p t) ^ t) :
    let b := algebraMap _ (BDR p) y / BDR.t p ^ (↑(t+1 : ℕ) : ℤ)
    z₀ • (ramp p d * BDR.t p ^ (-(t:ℤ))) - L • (BDR.t p)⁻¹ -
      (chiQp p g • g • b - b) ∈ BDR.plus p := by
  obtain ⟨x,hx,hx'⟩ := seed_lift p t d
  let err :=
    z₀ • (x * BDRPlus.t p) - L • BDRPlus.t p ^ t -
      (chiQp p g ^ (-(t:ℤ)) • g • y - y)
  have dv : BDRPlus.t p ^ (t+1) ∣ err := by
    unfold err
    rw [← Jet.eq_zero, map_sub, map_sub, map_sub, algebraMap.smul, algebraMap.smul, algebraMap.smul,
      map_mul, hx, map_pow, Jet.algebraMap_smul, ← τ_eq, ← σ_eq, h]
    abel
  have m := (BDR.mem_fil_nat _ _).mpr dv
  have nz := BDR.t_ne_zero p
  have a : BDR.t p / BDR.t p ^ (↑(t+1 : ℕ) : ℤ) = BDR.t p ^ (-(t:ℤ)) := by
    rw [show -(t:ℤ) = 1 - ↑(t+1 : ℕ) by omega, zpow_sub₀ nz, zpow_one]
  have c : (BDR.t p)^t / BDR.t p ^ (↑(t+1 : ℕ) : ℤ) = (BDR.t p)⁻¹ := by
    rw [← zpow_natCast _ t, ← zpow_sub₀ nz]
    simp
  unfold err at m
  rw [BDR.mem_fil, map_sub, map_sub, map_sub, algebraMap.smul, algebraMap.smul, algebraMap.smul,
    map_mul, hx', map_pow, BDRPlus.algebraMap_smul, ← BDR.t, sub_div, sub_div, sub_div,
    smul_div_assoc, mul_div_assoc, a, smul_div_assoc, c, smul_div_assoc, BDR.smul_div_t, smul_smul,
    ← zpow_add₀ (chiQp_ne_zero g),
    show -(t:ℤ)+↑(t+1 : ℕ) = 1 by omega, zpow_one] at m
  exact m

public theorem evaluation (p : Nat.Primes) (d : Bool) (t : ℕ) (ht : 2 ≤ t)
    {V W : CRep ℚ_[p] (Gp p)}
    [Module.Finite ℚ_[p] V] [IsModuleTopology ℚ_[p] V]
    [Module.Finite ℚ_[p] W] [IsModuleTopology ℚ_[p] W]
    (P : CRep.Pair V W (tateQ ℚ_[p] p 1))
    (x : DR (base p) V) (y : W.Z1) (v : V)
    (hx : x.val = (ramp p d * BDR.t p ^ (-(t:ℤ))) • Periods.pure p V v)
    (hy : ∀ g, (P.map v (y g) : ℚ_[p]) = w p d t ((ratPlace p).loc g)) :
    tateQ.inv p (ratPlace p).prolong.toRingHom
      (P.cup (bkExp (base p) _ (Tangent.mk (base p) _ x)) (.mk y)) = (pValue p d t : ℚ_[p]) := by
  obtain ⟨Y,hY⟩ := period p t d ht
  obtain ⟨z,rfl⟩ := Jet.surjective _ _ Y
  let a : ℚ_[p] := pValue p d t
  have tr : -Algebra.trace ℚ_[p] ℚ_[p] (-a) = a := by rw [Algebra.trace_self_apply, neg_neg]
  refine (P.reciprocity_of_period (base p) x y (-a)
    (algebraMap _ (BDR p) z / BDR.t p ^ (↑(t+1 : ℕ) : ℤ)) ?_).trans tr
  intro g
  specialize hY g
  have e : arg p (glob g) = chiQp p g := by rw [arg_eq, glob_cyc]; rfl
  have l : logChi (base p) g = ulog p (chiQp p g) := by
    change ulog p (tateChar ℚ_[p] p ℚ_[p] 1 g) = _
    rw [tateChar_one, chiQp_apply]
  rw [hx, map_smul, LinearMap.smul_apply, CRep.Pair.per_pure_left, Periods.pure_apply, hy, smul_eq_mul,
    mul_comm _ (algebraMap _ _ _), ← Algebra.smul_def, ← Algebra.smul_def, ← mul_smul,
    tateChar_one, ← chiQp_apply]
  apply divide p t d g
  rw [l, mul_neg, neg_smul, sub_neg_eq_add]
  rw [e] at hY
  exact hY

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Soule
