module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.B.Parameter
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.PeriodAction

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

open Common.Hodge

variable {p : Nat.Primes}

namespace B
open Stock Filter
open scoped Topology

variable {I J : Band}


/-!
# Evaluation on the de Rham jets

First evaluate at radius one; all jets admit continuous extension there.
Restriction to a larger band gives the maps for that band.
-/

attribute [local instance] nt nzd

variable {n : ℕ}

def r : Rad := ⟨1, one_pos⟩

lemma good_teich (a : TiltInt p) (ha : a ≠ 0) :
    IsUnit (algebraMap _ (BDRPlus p) (AInf.teich a)) := by
  rw [BDRPlus.isUnit_iff, BDRPlus.θ_teich]
  exact (map_ne_zero Tilt.sharp).mpr (show a.val ≠ 0 from fun h => ha (Subtype.ext h))

def rawPlus (p : Nat.Primes) : Raw p →ₐ[ℚ_[p]] BDRPlus p where
  __ := Stock.lift _ good_teich
  commutes' c := lift_commutes _ (fun z => by
    rw [lift_witt, ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply _ ℚ_[p]]
    rfl) c

lemma rawPlus_witt (z : AInf p) : rawPlus p (witt z) = algebraMap _ _ z :=
  lift_witt _ good_teich z

def rawJet (p : Nat.Primes) (n : ℕ) : Raw p →ₐ[ℚ_[p]] Jet p n :=
  (IsScalarTower.toAlgHom _ _ _).comp (rawPlus p)

lemma rawJet_witt (n : ℕ) (z : AInf p) :
    rawJet p n (witt z) = algebraMap _ _ z := by
  change algebraMap _ _ (rawPlus p _) = _
  rw [rawPlus_witt, ← IsScalarTower.algebraMap_apply]

lemma rawJet_bound (n : ℕ) (z : AInf p) : ‖rawJet p n (witt z)‖ ≤ 1 := by
  rw [rawJet_witt]
  exact Jet.norm_ainf_le n z

open IsUltrametricDist

private lemma unipotent {E : Type*} [NormedCommRing E] [IsUltrametricDist E]
    (f : ℤ → E) (d : E) (hd : d ^ n = 0)
    (h : ∀ i, f (i+1) = f i * (1 + d)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖f i‖ ≤ C := by
  suffices ∀ k ≤ n, ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖f i * d^k‖ ≤ C by
    simpa using this 0 (Nat.zero_le _)
  intro k hk
  induction hk using Nat.decreasingInduction with
  | self => exact ⟨0, le_rfl, by simp [hd]⟩
  | @of_succ k _ ih =>
    obtain ⟨C, hC, ih⟩ := ih
    refine ⟨max ‖f 0 * d^k‖ C, le_max_of_le_right hC, int_induction (le_max_left ..) ?_⟩
    intro i
    rw [h, show f i * (1+d) * d^k = f i * d^k + f i * d^(k+1) by ring]
    constructor
    · exact fun hi => (norm_add_le_max ..).trans (max_le hi (le_max_of_le_right (ih i)))
    · intro hi
      rw [← add_sub_cancel_right (f i * d^k) (f i * d^(k+1))]
      rw [sub_eq_add_neg]
      refine (norm_add_le_max ..).trans (max_le hi ?_)
      rw [norm_neg]
      exact le_max_of_le_right (ih i)

lemma flat_ne (p : Nat.Primes) : (pFlat p).val ≠ 0 :=
  norm_pos_iff.mp (by rw [norm_flat]; exact q_pos p)

lemma jet_flat_bound (p : Nat.Primes) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i : ℤ, ‖rawJet p n (τ ((pFlat p).val ^ i))‖ ≤ q p ^ i * C := by
  let c := (p : ℚ_[p])
  let f (i : ℤ) := (c ^ (-i)) • rawJet p n (τ ((pFlat p).val ^ i))
  have hc : ‖c‖ = q p := Padic.norm_p
  have hc' : c ≠ 0 := norm_pos_iff.mp (hc ▸ q_pos p)
  let z := c⁻¹ • algebraMap _ (BDRPlus p) (AInf.z p) - 1
  have hz : BDRPlus.t p ∣ z := by
    rw [Jet.t_dvd_iff, map_sub, map_one, AlgHom.map_smul_of_tower, BDRPlus.θ_z]
    change c⁻¹ • ((p : ℕ) : Cp p) - 1 = _
    rw [← map_natCast (algebraMap ℚ_[p] (Cp p)), Algebra.algebraMap_eq_smul_one,
      inv_smul_smul₀ hc', sub_self]
  let d := algebraMap _ (Jet p n) z
  have hd : d ^ n = 0 := by
    rw [← map_pow, Jet.eq_zero]
    exact pow_dvd_pow_of_dvd hz _
  have h : ∀ i, f (i+1) = f i * (1+d) := by
    intro i
    unfold f d z AInf.z
    rw [map_sub, map_one, add_sub_cancel, smul_mul_assoc,
      neg_add, zpow_add₀ hc', zpow_neg_one,
      zpow_add₀ (flat_ne p), zpow_one, map_mul, map_mul, τ_int, rawJet_witt]
    have H (y : BDRPlus p) : algebraMap _ (Jet p n) (c⁻¹ • y) = c⁻¹ • algebraMap _ _ y :=
      map_smul (IsScalarTower.toAlgHom ℚ_[p] (BDRPlus p) (Jet p n)) ..
    rw [H, ← IsScalarTower.algebraMap_apply,
      mul_smul, mul_smul_comm]
  obtain ⟨C, hC, hf⟩ := unipotent f d hd h
  refine ⟨C, hC, fun i => ?_⟩
  specialize hf i
  rwa [norm_smul, norm_zpow, hc, zpow_neg, inv_mul_le_iff₀ (zpow_pos (q_pos p) _)] at hf

lemma bracket (p : Nat.Primes) (a : ℝ) (ha : 0 < a) :
    ∃ i : ℤ, a ≤ q p ^ i ∧ q p ^ i < p.val * a := by
  obtain ⟨i, hi, hi'⟩ := exists_mem_Ioc_zpow ha (pone p)
  refine ⟨-(i+1), ?_⟩
  rw [zpow_neg, q, inv_zpow, inv_inv]
  refine ⟨hi', ?_⟩
  rw [zpow_add₀ (ppos p).ne', zpow_one, mul_comm]
  exact mul_lt_mul_of_pos_left hi (ppos p)

lemma jet_τ_bound (p : Nat.Primes) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : Tilt p, ‖rawJet p n (τ a)‖ ≤ C * w r a := by
  obtain ⟨C, hC, hf⟩ := jet_flat_bound p n
  refine ⟨C * p.val, mul_nonneg hC (ppos p).le, fun a => ?_⟩
  by_cases ha : a = 0
  · simp [ha]
  obtain ⟨i, hi, hi'⟩ := bracket p ‖a‖ (norm_pos_iff.mpr ha)
  let z := (pFlat p).val ^ i
  have hz : z ≠ 0 := zpow_ne_zero _ (flat_ne p)
  let b : TiltInt p := ⟨a / z, show ‖a/z‖ ≤ 1 by
    rw [norm_div, div_le_one (norm_pos_iff.mpr hz)]
    rw [norm_zpow, norm_flat]
    exact hi⟩
  conv_lhs =>
    rw [show a = b.val * z from (div_mul_cancel₀ _ hz).symm, map_mul, map_mul, τ_int]
  apply (norm_mul_le ..).trans
  apply (mul_le_of_le_one_left (norm_nonneg _) (rawJet_bound ..)).trans
  apply (hf i).trans
  rw [mul_assoc, mul_comm (_^_), w, show r.val = 1 from rfl, Real.rpow_one]
  exact mul_le_mul_of_nonneg_left hi'.le hC

private lemma jet_exists (p : Nat.Primes) (h : Band.pt r ≤ J) (n : ℕ) :
    ∃ f : B p J →ₐ[ℚ_[p]] Jet p n, Continuous f ∧ ∀ x, f (center J x) = rawJet p n x := by
  obtain ⟨C, hC, hf⟩ := jet_τ_bound p n
  refine extend_alg _ (dense_center p J) _ C fun x => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (norm_res h _) hC)
  rw [res_center, norm_pt_center]
  obtain ⟨c,a,z,rfl⟩ := raw_shape x
  apply le_of_tendsto' (raw_limit _ (rawJet_bound n) c a z).norm
  intro k
  refine finite_le _ _ (mul_nonneg hC (cost_nonneg ..)) fun i _ => ?_
  rw [norm_smul]
  apply (mul_le_mul_of_nonneg_left (hf _) (norm_nonneg _)).trans
  rw [mul_left_comm, norm_mul, norm_pow, Padic.norm_p]
  exact mul_le_mul_of_nonneg_left ((cost_digit_iff ..).mp le_rfl i) hC

@[no_expose]
def expan (h : Band.pt r ≤ J) (n : ℕ) : B p J →ₐ[ℚ_[p]] Jet p n :=
  (jet_exists p h n).choose

@[fun_prop] lemma continuous_expan (h : Band.pt r ≤ J) (n : ℕ) :
    Continuous (expan (p:=p) h n) :=
  (jet_exists p h n).choose_spec.1

lemma expan_center (h : Band.pt r ≤ J) (n : ℕ) (x : Raw p) :
    expan h n (center J x) = rawJet p n x :=
  (jet_exists p h n).choose_spec.2 x

lemma expan_W (h : Band.pt r ≤ J) (n : ℕ) (z : AInf p) :
    expan h n (W J z) = algebraMap _ _ z := by
  rw [← center_witt, expan_center, rawJet_witt]

lemma expan_res (h : Band.pt r ≤ J) (k : J ≤ I) (n : ℕ) (x : B p I) :
    expan h n (res k x) = expan (h.trans k) n x := by
  induction x using (dense_center p I).induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih x => rw [res_center, expan_center, expan_center]

lemma center_clear (J : Band) (x : Raw p) :
    ∃ a b : AInf p, center J x * W J b = W J a ∧ IsUnit (W J b) := by
  obtain ⟨⟨a,b⟩, h⟩ := IsLocalization.surj (den p) x
  refine ⟨a, b, ?_, ?_⟩
  · rw [← center_witt, ← center_witt, ← map_mul]
    exact congrArg _ h
  · rw [← center_witt]
    exact (IsLocalization.map_units (Raw p) b).map _

lemma trunc_expan (h : Band.pt r ≤ J) {m : ℕ} (k : m ≤ n) (x : B p J) :
    Jet.trunc k (expan h n x) = expan h m x := by
  induction x using (dense_center p J).induction_on with
  | hp =>
    exact isClosed_eq ((Jet.continuous_trunc p k).comp (continuous_expan ..))
      (continuous_expan ..)
  | ih x =>
    rw [expan_center, expan_center]
    exact (Jet.trunc k).commutes (rawPlus p x)

lemma expan_gal (h : Band.pt r ≤ J) (n : ℕ) (g : Gp p) (x : B p J) :
    expan h n (g • x) = g • expan h n x := by
  have H (a : AInf p) : expan h n (g • W J a) = g • expan h n (W J a) := by
    rw [gal_W, expan_W, expan_W, IsScalarTower.algebraMap_apply _ (BDRPlus p),
      IsScalarTower.algebraMap_apply _ (BDRPlus p) _ a, ← BDRPlus.smul_ainf,
      Jet.algebraMap_smul]
  induction x using (dense_center p J).induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih x =>
    obtain ⟨a, b, h1, h2⟩ := center_clear J x
    apply ((h2.map (MulSemiringAction.toRingHom _ _ g)).map (expan h n)).mul_right_cancel
    change _ * expan h n (g • W J b) = _ * expan h n (g • W J b)
    rw [← map_mul, ← smul_mul', h1, H a, H b, ← smul_mul', ← map_mul, h1]

lemma expan_leg_pow (h : Band.pt r ≤ J) (n : ℕ) :
    expan h n (leg p J ^ n) = 0 := by
  rw [leg, ← map_pow, expan_W, Jet.ainf_eq_zero]

lemma mul_closed (x : B p J) : IsClosed {y | x ∣ y} := by
  by_cases hx : x = 0
  · simp [hx]
  let L : B p J →+ B p J := AddMonoidHom.mulLeft x
  let c := max ‖res J.pt_lo x‖⁻¹ ‖res J.pt_hi x‖⁻¹
  have hc : 0 ≤ c := by unfold c; positivity
  have hpt {s : Rad} (h : Band.pt s ≤ J) (b : ‖res h x‖⁻¹ ≤ c) (y : B p J) :
      ‖res h y‖ ≤ c * ‖L y‖ := by
    have hn : ‖res h x‖ ≠ 0 := by
      rw [Ne, norm_eq_zero, (res_injective_impl h).eq_iff' (map_zero _)]
      exact hx
    apply le_trans _ (mul_le_mul b (norm_res h _) (norm_nonneg _) hc)
    change _ ≤ _ * ‖res h (x*y)‖
    rw [map_mul, norm_mul, inv_mul_cancel_left₀ hn]
  have hL : AntilipschitzWith ⟨c,hc⟩ L := by
    refine AntilipschitzWith.of_le_mul_dist fun y z => ?_
    rw [dist_eq_norm_sub, dist_eq_norm_sub, ← map_sub, norm_boundary]
    exact max_le (hpt _ (le_max_left ..) _) (hpt _ (le_max_right ..) _)
  have hcont : Continuous L := continuous_const.mul continuous_id
  convert hL.isClosed_range (uniformContinuous_of_continuousAt_zero L hcont.continuousAt) using 1
  ext y
  exact exists_congr (fun _ => eq_comm)

lemma jet_small_lift (h : Band.pt r ≤ J) (x : Jet p n) :
    ∃ y, expan h n (center J y) = x ∧ ‖center J y‖ ≤ ‖x‖ := by
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx]⟩
  obtain ⟨c,hc⟩ := Jet.norm_mem x
  have hc' : c ≠ 0 := by rwa [← norm_ne_zero_iff, ← hc, norm_ne_zero_iff]
  obtain ⟨z,hz⟩ := (Jet.unitBall (c⁻¹ • x)).mp (by
    rw [norm_smul, norm_inv, hc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hc')])
  refine ⟨c • witt z, ?_⟩
  rw [map_smul, center_witt, map_smul, expan_W, hz, smul_inv_smul₀ hc', norm_smul, hc]
  exact ⟨rfl, mul_le_of_le_one_right (norm_nonneg _) (W_bound ..)⟩

lemma jet_surj (h : Band.pt r ≤ J) (n : ℕ) :
    Function.Surjective (expan (p:=p) h n) := by
  intro x
  obtain ⟨y,hy,_⟩ := jet_small_lift h x
  exact ⟨_,hy⟩

private lemma center_leg_dvd (h : Band.pt r ≤ J) (x : Raw p)
    (hx : expan h n (center J x) = 0) : leg p J ^ n ∣ center J x := by
  obtain ⟨a,b,h1,h2⟩ := center_clear J x
  rw [← h2.dvd_mul_right, h1, leg, ← map_pow]
  apply map_dvd
  rw [← Jet.ainf_eq_zero, ← expan_W h, ← h1, map_mul, hx, zero_mul]

lemma expan_ker (h : Band.pt r ≤ J) (n : ℕ) (x : B p J) :
    expan h n x = 0 ↔ leg p J ^ n ∣ x := by
  constructor
  · intro hx
    apply (mul_closed _).closure_subset
    rw [Metric.mem_closure_iff]
    intro ε hε
    let S := {y : B p J | ‖x-y‖ < ε} ∩ {y | ‖expan h n y‖ < ε}
    have hs : IsOpen S := (isOpen_lt (by fun_prop) continuous_const).inter
      (isOpen_lt (by fun_prop) continuous_const)
    have hxs : x ∈ S := by simp [S,hx,hε]
    obtain ⟨_, ⟨hy,hy'⟩, y,rfl⟩ := (dense_center p J).inter_open_nonempty S hs ⟨_,hxs⟩
    obtain ⟨z,hz,hz'⟩ := jet_small_lift h (expan h n (center J y))
    refine ⟨center J (y-z), center_leg_dvd h _ (by rw [map_sub,map_sub,hz,sub_self]), ?_⟩
    rw [dist_eq_norm_sub, map_sub, ← sub_add]
    exact (norm_add_le_max ..).trans_lt (max_lt hy (hz'.trans_lt hy'))
  · intro hx
    have := map_dvd (expan h n) hx
    rwa [expan_leg_pow, zero_dvd_iff] at this

/-! ## Separation on the core -/

lemma has_core (p : Nat.Primes) : Band.pt r ≤ Band.core p :=
  ⟨by change (3/4:ℝ) ≤ 1; norm_num,
   by change 1 ≤ p.val * (3/4:ℝ); linarith [ptwo p]⟩

lemma expan_sep (x : B p (Band.core p))
    (h : ∀ n, expan (has_core p) n x = 0) : x = 0 := by
  let J := Band.core p
  let s : Rad := ⟨5/4, by norm_num⟩
  have hi : Band.pt s ≤ J :=
    ⟨by change (3/4:ℝ) ≤ 5/4; norm_num,
     by change 5/4 ≤ p.val * (3/4:ℝ); linarith [ptwo p]⟩
  have lo : Band.pt Band.c ≤ J := J.pt_lo
  have mi := has_core p
  let d := size p Band.c.val
  have hd : q p < d := q_small p (by change (3/4:ℝ) < 1; norm_num)
  have hs : size p s.val ≤ q p := by
    rw [← size_one]
    exact (size_anti p).antitone (by change (1:ℝ) ≤ 5/4; norm_num)
  have qd : q p / d < 1 := (div_lt_one (size_pos ..)).mpr hd
  have le (n : ℕ) :
      ‖res mi x‖ ^ 2 ≤ (q p / d) ^ n * (‖res lo x‖ * ‖res hi x‖) := by
    obtain ⟨y, hy⟩ := (expan_ker mi n x).mp (h n)
    subst J
    simp only [hy, map_mul, map_pow, res_leg, norm_mul, norm_pow, norm_leg]
    rw [show r.val = 1 from rfl, size_one, max_self, max_eq_left hd.le, max_eq_right hs,
      mul_pow]
    apply (mul_le_mul_of_nonneg_left (norm_res_mid lo mi hi
      (by norm_num [Band.c,r,s]) y) (sq_nonneg _)).trans
    apply le_of_eq
    rw [div_pow]
    have hd' : 0 < d := size_pos ..
    field_simp
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg (q_pos p).le (size_pos ..).le) qd
  have hz := ge_of_tendsto' (ht.mul_const _) le
  rw [zero_mul] at hz
  have he := hz.antisymm (sq_nonneg _)
  apply res_injective_impl mi
  rw [map_zero, ← norm_eq_zero]
  nlinarith

/-! ## The complete de Rham expansion -/

private lemma dr_exists (p : Nat.Primes) (h : Band.pt r ≤ J) :
    ∃ f : B p J →ₐ[ℚ_[p]] BDRPlus p, ∀ x n, algebraMap _ _ (f x) = expan h n x := by
  choose f hf using fun x : B p J =>
    Jet.lift_compatible (fun n => expan h n x) (fun _ => trunc_expan ..)
  exact ⟨{
    toFun := f
    map_zero' := Jet.ext_plus fun n => by rw [hf, map_zero, map_zero]
    map_one' := Jet.ext_plus fun n => by rw [hf, map_one, map_one]
    map_mul' x y := Jet.ext_plus fun n => by rw [hf, map_mul, map_mul, hf, hf]
    map_add' x y := Jet.ext_plus fun n => by rw [hf, map_add, map_add, hf, hf]
    commutes' x := Jet.ext_plus fun n => by
      rw [hf, AlgHom.commutes, ← IsScalarTower.algebraMap_apply] }, hf⟩

@[no_expose]
def dr (h : Band.pt r ≤ J) : B p J →ₐ[ℚ_[p]] BDRPlus p :=
  (dr_exists p h).choose

lemma dr_expan (h : Band.pt r ≤ J) (n : ℕ) (x : B p J) :
    algebraMap _ _ (dr h x) = expan h n x :=
  (dr_exists p h).choose_spec x n

lemma dr_gal (h : Band.pt r ≤ J) (g : Gp p) (x : B p J) :
    dr h (g • x) = g • dr h x :=
  Jet.ext_plus fun n => by rw [dr_expan, Jet.algebraMap_smul, dr_expan, expan_gal]

lemma dr_W (h : Band.pt r ≤ J) (z : AInf p) :
    dr h (W J z) = algebraMap _ _ z :=
  Jet.ext_plus fun n => by rw [dr_expan, expan_W, ← IsScalarTower.algebraMap_apply]

lemma dr_res (h : Band.pt r ≤ J) (k : J ≤ I) (x : B p I) :
    dr h (res k x) = dr (h.trans k) x :=
  Jet.ext_plus fun n => by rw [dr_expan, dr_expan, expan_res]

lemma dr_core_inj (p : Nat.Primes) : Function.Injective (dr (p:=p) (has_core p)) := by
  rw [injective_iff_map_eq_zero]
  exact fun x hx => expan_sep x (fun _ => by rw [← dr_expan, hx, map_zero])

lemma dr_super_inj (h : Band.core p ≤ J) :
    Function.Injective (dr (p:=p) ((has_core p).trans h)) := by
  intro x y hx
  rw [← dr_res (has_core p) h, ← dr_res (has_core p) h y] at hx
  exact res_injective_impl h (dr_core_inj p hx)

/-! ## The period formula -/

lemma t_partial (p : Nat.Primes) (J : Band) (n : ℕ) :
    logJet (n+1) (W J (AInf.u p)) =
      ∑ i ∈ Finset.range n, -(coeff p i • (-X p J 0) ^ (i+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [logJet_succ, Finset.sum_range_succ, ih]
    congr 1
    have he := map_inverse_natCast (natUnits ℚ_[p]) (algebraMap ℚ_[p] (B p J)) (n+1)
    rw [Ring.inverse_eq_inv, Nat.cast_add_one] at he
    rw [← he, coeff, Algebra.smul_def]
    have hx : X p J 0 = W J (AInf.u p) - 1 := by simp [X, AInf.d_one]
    rw [← hx, neg_pow (X ..)]
    ring

lemma map_t_log (h : Band.pt r ≤ J) (f : B p I →ₐ[ℚ_[p]] B p J)
    (cf : Continuous f)
    (hu : BDRPlus.θ (dr h (f (W I (AInf.u p)))) = 1) :
    dr h (f (t p I)) = BDRPlus.log (dr h (f (W I (AInf.u p)))) := by
  apply Jet.ext_plus
  intro n
  rw [dr_expan, BDRPlus.jet_log n hu]
  have ct := ((continuous_expan h n).comp cf).tendsto _
    |>.comp (t_sum p I).tendsto_sum_nat
  refine tendsto_nhds_unique ct (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop n] with m hm
  simp only [Function.comp_def]
  rw [← t_partial, map_logJet (natUnits ℚ_[p]), map_logJet (natUnits ℚ_[p]), ← dr_expan]
  exact (logJet_eq (hm.trans (Nat.le_succ m)) (BDRPlus.jet_nil n hu)).symm

lemma dr_t (p : Nat.Primes) (h : Band.pt r ≤ J) :
    dr h (t p J) = BDRPlus.t p := by
  have hu : BDRPlus.θ (dr h (W J (AInf.u p))) = 1 := by rw [dr_W, BDRPlus.θ_u]
  have hh := map_t_log h (AlgHom.id ..) continuous_id hu
  simp only [AlgHom.coe_id, id_eq, dr_W] at hh
  exact hh

lemma t_gal_impl (g : Gp p) : g • t p (Band.core p) = chiQp p g • t p (Band.core p) := by
  apply dr_core_inj p
  rw [dr_gal, map_smul, dr_t]
  apply BDRPlus.inj p
  rw [BDRPlus.algebraMap_smul]
  change g • BDR.t p = IsScalarTower.toAlgHom ℚ_[p] _ _ _
  rw [map_smul, BDR.smul_t']
  rfl

lemma phi_t_super (k : Band.core p ≤ J) (h : J.shift p ≤ I) :
    phi h (t p I) = p.val * t p J := by
  apply dr_super_inj k
  have hu : BDRPlus.θ (dr ((has_core p).trans k) (phi h (W I (AInf.u p)))) = 1 := by
    rw [phi_W, dr_W, AInf.phi_u, map_pow, map_pow, BDRPlus.θ_u, one_pow]
  rw [map_t_log _ _ (continuous_phi h) hu, phi_W, dr_W, AInf.phi_u, map_pow,
    BDRPlus.log_pow (BDRPlus.θ_u p), map_mul, map_natCast, dr_t]
  rfl

lemma widen (I J : Band) : ∃ K, I ≤ K ∧ J ≤ K :=
  ⟨⟨min I.lo J.lo, max I.hi J.hi,
    (min_le_left ..).trans (I.le.trans (le_max_left ..))⟩,
    ⟨min_le_left .., le_max_left ..⟩, ⟨min_le_right .., le_max_right ..⟩⟩

lemma phi_t_all (h : J.shift p ≤ I) : phi h (t p I) = p.val * t p J := by
  obtain ⟨K, j, k⟩ := widen J (Band.core p)
  obtain ⟨L, i, h'⟩ := widen I (K.shift p)
  rw [← res_t_all i, phi_res, ← res_phi h' j, phi_t_super k h', map_mul, map_natCast, res_t_all]

lemma phi_t_impl (h : J.shift p ≤ Band.core p) :
    phi h (t p (Band.core p)) = p.val * t p J := by
  exact phi_t_all h

end B
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
