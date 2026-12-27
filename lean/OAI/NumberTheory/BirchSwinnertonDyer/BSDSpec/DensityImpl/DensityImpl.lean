module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.StatementsDensity
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalGalois
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.Relative
public import Mathlib.MeasureTheory.Measure.Haar.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Chebotarev
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Factor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Degree
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldFactor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Partition
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalGlobal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical
import Mathlib.NumberTheory.Chebyshev

/-!
# Natural density

Pass from multiplicative-window asymptotics to prime counts:
small primes are controlled by Chebyshev's bound; large primes
in a fixed window have logarithm uniformly equivalent to log x.
Relate finite-level Chebotarev tests to clopens of the absolute group.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.DensityImpl

open BSD Filter Topology Set Real MeasureTheory

variable {K : Type} [Field K] [NumberField K] [Places K]

private theorem pt :
    Tendsto (fun p : Nat.Primes => (p : ℝ)) cofinite atTop :=
  tendsto_natCast_atTop_atTop.comp
    (by
      rw [← Nat.cofinite_eq_atTop]
      exact Subtype.val_injective.tendsto_cofinite)

private def win (s : Set Nat.Primes) (a b x : ℝ) :=
  {p | p ∈ s ∧ (p : ℝ) ∈ Ioo (a*x) (b*x)}

private def wt (p : Nat.Primes) := log p

private def window (s : Set Nat.Primes) (a b x : ℝ) : ℝ :=
  ∑' p, (win s a b x).indicator wt p

variable (K) in
private theorem regroup (f : Nat.Primes → ℝ) (hf : ∀ᶠ p in cofinite, f p = 0) :
    ∑' v : FPlace K, v.localDegree / (Module.finrank ℚ K : ℝ) * f v.p =
    ∑' p, f p := by
  have hs : Summable fun v : FPlace K =>
      v.localDegree / (Module.finrank ℚ K : ℝ) * f v.p := by
    apply summable_of_hasFiniteSupport
    change ∀ᶠ v : FPlace K in cofinite, v.localDegree / (Module.finrank ℚ K : ℝ) * f v.p = 0
    filter_upwards [FPlace.tendsto_p.eventually hf] with v hv
    rw [hv, mul_zero]
  let e := Equiv.sigmaFiberEquiv (FPlace.below ℚ (K := K))
  refine (e.tsum_eq _).symm.trans ((hs.comp_injective e.injective).tsum_sigma.trans ?_)
  unfold Function.comp
  simp only [e, Equiv.sigmaFiberEquiv_apply]
  refine tsum_congr fun p => ?_
  have pm (v : {v : FPlace K // v.below ℚ = p}) : v.val.p = p.p := by
    exact (FPlace.p_below ℚ v.val).symm.trans (congrArg FPlace.p v.prop)
  simp_rw [pm, ← FPlace.relDegree_rat]
  rw [tsum_fintype, ← Finset.sum_mul, ← Finset.sum_div, ← Nat.cast_sum,
    FPlace.sum_relDegree, div_self (by exact_mod_cast Module.finrank_pos.ne'), one_mul]
  rfl

private theorem win_small (s : Set Nat.Primes) (a b x : ℝ) :
    ∀ᶠ p in cofinite, (win s a b x).indicator wt p = 0 := by
  filter_upwards [pt.eventually (eventually_ge_atTop (b*x))] with p hp
  exact indicator_of_notMem (fun hm => not_lt_of_ge hp hm.2.2) _

private theorem window_lim [IsGalois ℚ K]
    {s : Set Nat.Primes} {S : Set Gal(K/ℚ)}
    (h : ∀ᶠ v : FPlace K in cofinite, v.frobOver ℚ ∈ S ↔ v.p ∈ s)
    {a b : ℝ} (ha : 0 < a) (hb : a ≤ b) :
    Tendsto (fun x => window s a b x / x) atTop
      (𝓝 ((b-a) * ((S.ncard : ℝ) / Module.finrank ℚ K))) := by
  classical
  obtain ⟨C, hC⟩ := ((eventually_cofinite.mp h).image
    (fun v => (v.p : ℝ))).bddAbove
  have t := tendsto_finsetSum S.toFinset
    fun g _ => P1.chebotarev_mul (S := univ) univ_mem g ha hb
  rw [Finset.sum_const, nsmul_eq_mul, toFinset_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at t
  rw [mul_div_left_comm (b-a)]
  refine t.congr' ?_
  filter_upwards [(tendsto_id.const_mul_atTop ha).eventually
    (eventually_ge_atTop C)] with x hx
  rw [← Finset.sum_div, ← Summable.tsum_finsetSum, window, ← regroup K _ (win_small ..)]
  · congr 1
    refine tsum_congr fun v => ?_
    by_cases hw : (v.p : ℝ) ∈ Ioo (a*x) (b*x)
    · have hv : v.frobOver ℚ ∈ S ↔ v.p ∈ s := by
        by_contra z
        exact not_lt_of_ge (hC ⟨v,z,rfl⟩) (lt_of_le_of_lt hx hw.1)
      simp only [indicator, win, _root_.Set.mem_ofPred, mem_univ, hw, true_and, and_true]
      simp [Finset.sum_ite_eq, hv, wt, mul_ite]
    · simp only [indicator, win, _root_.Set.mem_ofPred, mem_univ, hw, true_and, and_false]
      simp
  · intro g _
    apply summable_of_hasFiniteSupport
    refine eventually_cofinite.mp ?_
    filter_upwards [FPlace.tendsto_p.eventually
      (pt.eventually (eventually_ge_atTop (b*x)))] with v hv
    exact indicator_of_notMem (fun hm => not_lt_of_ge hv hm.2.2.2) _

variable (s : Set Nat.Primes)

private def seg (x : ℝ) : Set Nat.Primes :=
  s ∩ {p | (p : ℝ) ≤ x}

private def cnt (x : ℝ) : ℝ := (seg s x).ncard

private theorem csum (x y : ℝ) :
    HasSum ((seg s x).indicator (fun _ => y)) (cnt s x * y) := by
  have h : ∀ᶠ p in cofinite, p ∉ seg s x := by
    filter_upwards [pt.eventually (eventually_gt_atTop x)] with p hp
    exact fun hm => not_le_of_gt hp hm.2
  have : Finite (seg s x) := by
    rw [finite_coe_iff]
    simpa using eventually_cofinite.mp h
  rw [← hasSum_subtype_iff_indicator]
  let := Fintype.ofFinite (seg s x)
  rw [cnt, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  simpa [Function.comp_def] using
    hasSum_fintype (fun _ : seg s x => y)

private theorem c_le (x : ℝ) :
    cnt s x ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
  have := Set.ncard_le_ncard_of_injOn (s := seg s x) (t := ↑(Nat.primesLE ⌊x⌋₊))
    Subtype.val (fun p hp => Nat.mem_primesLE.mpr ⟨Nat.le_floor hp.2, p.2⟩)
    Subtype.val_injective.injOn
  simpa [cnt] using this

private theorem wsum (a b x : ℝ) :
    HasSum ((win s a b x).indicator wt) (window s a b x) :=
  (summable_of_hasFiniteSupport (win_small s a b x)).hasSum

private theorem lo (a : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    window s a 1 x ≤ cnt s x * log x := by
  refine hasSum_le (fun p => ?_) (wsum ..) (csum ..)
  by_cases hp : p ∈ win s a 1 x
  · have hlt := hp.2.2
    rw [one_mul] at hlt
    rw [indicator_of_mem hp, indicator_of_mem (show p ∈ seg s x from ⟨hp.1,hlt.le⟩)]
    exact log_le_log (by exact_mod_cast p.2.pos) hlt.le
  rw [indicator_of_notMem hp]
  exact indicator_nonneg (fun _ _ => log_nonneg hx) _

private theorem hi {a : ℝ} (ha : 0 < a) :
    ∀ᶠ x in atTop, cnt s x * log (a*x) ≤
      window s a (1+a) x + (log 4 + 1) * a * x := by
  have t := tendsto_id.const_mul_atTop ha
  filter_upwards [eventually_gt_atTop 0, t.eventually (eventually_gt_atTop 1),
    t.eventually (Chebyshev.eventually_primeCounting_le zero_lt_one)] with x hx hx' hc
  have hc' := (le_div_iff₀ (log_pos hx')).mp ((c_le s _).trans hc)
  simp only [id_eq, ← mul_assoc] at hc'
  refine le_trans ?_ (add_le_add le_rfl hc')
  refine hasSum_le (fun p => ?_) (csum ..) ((wsum ..).add (csum ..))
  have hw : 0 ≤ (win s a (1+a) x).indicator wt p :=
    indicator_nonneg (fun q _ => log_nonneg (by exact_mod_cast q.2.one_le)) _
  have hz : 0 ≤ (seg s (a*x)).indicator (fun _ => log (a*x)) p :=
    indicator_nonneg (fun _ _ => (log_pos hx').le) _
  by_cases hp : p ∈ seg s x
  · rw [indicator_of_mem hp]
    rcases le_or_gt (p : ℝ) (a*x) with h|h
    · apply le_add_of_nonneg_of_le hw
      exact (indicator_of_mem (show p ∈ seg s (a*x) from ⟨hp.1,h⟩) (fun _ => log (a*x))).symm.le
    · apply le_add_of_le_of_nonneg _ hz
      have hm : p ∈ win s a (1+a) x :=
        ⟨hp.1, h, hp.2.trans_lt (by nlinarith)⟩
      rw [indicator_of_mem hm]
      exact log_le_log (mul_pos ha hx) h.le
  rw [indicator_of_notMem hp]
  exact add_nonneg hw hz

private theorem log_ratio {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x => log x / log (a*x)) atTop (𝓝 1) := by
  have t := tendsto_id.const_mul_atTop ha
  have h := (tendsto_log_atTop.comp t).const_div_atTop (log a)
  have h' := h.const_sub 1
  rw [sub_zero] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_gt_atTop 0, t.eventually (eventually_gt_atTop 1)] with x hx hn
  simp only [Function.comp_apply, id_eq] at hn ⊢
  rw [one_sub_div (log_pos hn).ne', log_mul ha.ne' hx.ne']
  ring

private theorem count_lim [IsGalois ℚ K] {S : Set Gal(K/ℚ)}
    (h : ∀ᶠ v : FPlace K in cofinite, v.frobOver ℚ ∈ S ↔ v.p ∈ s) :
    Tendsto (fun x => cnt s x * log x / x) atTop
      (𝓝 ((S.ncard : ℝ) / Module.finrank ℚ K)) := by
  set r := (S.ncard : ℝ) / Module.finrank ℚ K
  have ti : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hp : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a ∧ a < 1 := Ioo_mem_nhdsGT zero_lt_one
  rw [tendsto_order]
  constructor
  · intro y hy
    have t := (ti.const_sub 1).mul_const r
    rw [sub_zero, one_mul] at t
    obtain ⟨a,⟨ha,ha'⟩,hy'⟩ := (hp.and (t.eventually (lt_mem_nhds hy))).exists
    filter_upwards [eventually_gt_atTop 1,
      (window_lim h ha ha'.le).eventually (lt_mem_nhds hy')] with x hx hl
    exact hl.trans_le (div_le_div_of_nonneg_right (lo s a hx.le) (by linarith))
  · intro y hy
    have t := (ti.const_mul (log 4 + 1)).const_add r
    rw [mul_zero, add_zero] at t
    obtain ⟨a,⟨ha,_⟩,hy'⟩ := (hp.and (t.eventually (gt_mem_nhds hy))).exists
    have t' := ((window_lim h ha (b := 1+a) (by linarith)).add_const
      ((log 4 + 1) * a)).mul (log_ratio ha)
    rw [add_sub_cancel_right, one_mul, mul_one] at t'
    filter_upwards [hi s ha, eventually_gt_atTop 1,
      (tendsto_id.const_mul_atTop ha).eventually (eventually_gt_atTop 1),
      t'.eventually (gt_mem_nhds hy')] with x hle hx hx' hx''
    refine lt_of_le_of_lt ?_ hx''
    have hx0 : 0 < x := by linarith
    rw [div_add' _ _ _ hx0.ne', div_mul_div_comm]
    rw [mul_comm x, div_mul_eq_div_div, div_le_div_iff_of_pos_right hx0]
    rw [le_div_iff₀ (show 0 < log (a*x) from log_pos hx'), mul_right_comm]
    exact mul_le_mul_of_nonneg_right hle (log_pos hx).le

variable {s} in
public theorem finite_test [IsGalois ℚ K] {S : Set Gal(K/ℚ)}
    (h : ∀ᶠ v : FPlace K in cofinite, v.frobOver ℚ ∈ S ↔ v.p ∈ s) :
    HasPrimeDensity s ((S.ncard : ℝ) / Module.finrank ℚ K) := by
  have t := count_lim (K := K) univ (S := univ) (by simp)
  rw [ncard_univ, IsGalois.card_aut_eq_finrank, div_self
    (by exact_mod_cast Module.finrank_pos.ne')] at t
  have t' := ((count_lim s h).div t one_ne_zero).comp tendsto_natCast_atTop_atTop
  rw [div_one] at t'
  refine t'.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with n hn
  simp only [Function.comp_apply, Pi.div_apply]
  rw [div_div_div_cancel_right₀ (by exact_mod_cast (show 0 < n by omega).ne'), mul_div_mul_right _ _
    (log_pos (by exact_mod_cast hn)).ne']
  simp [cnt, seg]

variable {s}

public theorem finite_test_any [a : Algebra ℚ K] [IsGalois ℚ K] {S : Set Gal(K/ℚ)}
    (h : ∀ᶠ v : FPlace K in cofinite, v.frobOver ℚ ∈ S ↔ v.p ∈ s) :
    HasPrimeDensity s ((S.ncard : ℝ) / Module.finrank ℚ K) := by
  obtain rfl : a = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  exact finite_test h

public theorem infinite {r : ℝ} (h : HasPrimeDensity s r) (hr : r ≠ 0) :
    s.Infinite := by
  intro fin
  apply hr
  refine tendsto_nhds_unique h ?_
  have : IsGalois ℚ ℚ := ⟨⟩
  change HasPrimeDensity s 0
  simpa using finite_test_any (s := s) (K := ℚ) (S := ∅) (by
    have t : ∀ᶠ p in cofinite, p ∉ s := eventually_cofinite.mpr (by simpa)
    simpa using FPlace.tendsto_p.eventually t)

open Abelian

public theorem arithFrob_iff (p : Nat.Primes) (σ : GalAbs ℚ) :
    ArithFrob p σ ↔ ∃ g, ∃ i ∈ (ratPlace p).inertia,
      σ = g * (i * (ratPlace p).arithFrob) * g⁻¹ := by
  constructor
  · rintro ⟨v,hp,w,hw⟩
    obtain ⟨v,rfl⟩ := FPlace.equivPrime.surjective v
    cases (Prolong.dvd_q_iff v p).mp hp
    obtain ⟨g,hg⟩ := Prolong.conjugate v w
    exact ⟨g⁻¹, _, (Prolong.arithmetic_iff v w hg _).mp hw, by
      change σ = _ * ((_ * v.arithFrob⁻¹) * v.arithFrob) * _
      group⟩
  · rintro ⟨g,i,hi,rfl⟩
    let v := ratPlace p
    let w := Prolong.canon v
    let u : Prolong v.toPrime :=
      { abs := w.abs.comp g⁻¹.toRingHom.injective
        nonarch := by
          intro x y
          change w.abs (g⁻¹ (x+y)) ≤ _
          rw [map_add]
          exact w.nonarch _ _
        above := by
          intro x
          change w.abs (g⁻¹ _) ≤ _ ↔ _
          rw [AlgEquiv.commutes]
          exact w.above x
        normalization := by
          intro q h
          change w.abs (g⁻¹ _) = _
          rw [map_natCast]
          exact w.normalization q h }
    refine ⟨_, (Prolong.dvd_q_iff v p).mpr rfl, u,
      (Prolong.arithmetic_iff v u (σ := g⁻¹) (fun _ => rfl) _).mpr ?_⟩
    convert! hi using 1
    change g⁻¹ * (g * (i * v.arithFrob) * g⁻¹) * g⁻¹⁻¹ * v.arithFrob⁻¹ = i
    group

open GalAbs

omit [Places K] in
private theorem factor {S : Set (GalAbs K)} (hc : IsClopen S) :
    ∃ (L : Type) (_inst : Field L) (_inst : NumberField L) (_inst : Algebra K L)
      (_inst : IsGalois K L) (i : L →ₐ[K] AlgebraicClosure K) (T : Set Gal(L/K)),
      S = quotient i ⁻¹' T := by
  let f : GalAbs K × GalAbs K → GalAbs K := fun x => x.1 * x.2⁻¹
  have h : (f '' (S ×ˢ Sᶜ))ᶜ ∈ 𝓝 1 := by
    refine (((hc.isClosed.isCompact.prod hc.compl.isClosed.isCompact).image
      (by fun_prop : Continuous f)).isClosed.isOpen_compl.mem_nhds ?_)
    rintro ⟨⟨x,y⟩,⟨hx,hy⟩,he⟩
    obtain rfl : x = y := mul_inv_eq_one.mp he
    exact hy hx
  obtain ⟨L,hL⟩ := exists_quotient_ker_subset h
  refine ⟨L, inferInstance, NumberField.of_module_finite K L, inferInstance,
    inferInstance, L.val, (quotient L.val) '' S, Set.Subset.antisymm (subset_preimage_image ..) ?_⟩
  rintro y ⟨x,hx,e⟩
  by_contra hy
  have hm : quotient L.val (x * y⁻¹) = 1 := by rw [map_mul, map_inv, e, mul_inv_cancel]
  exact hL (a := x * y⁻¹) hm ⟨(x,y), ⟨hx,hy⟩, rfl⟩

variable {S : Set (GalAbs ℚ)}

public theorem arithFrob_of_clopen
    (hc : IsClopen S)
    (h : ∀ᶠ p in cofinite, ∀ g, g * (ratPlace p).arithFrob * g⁻¹ ∈ S ↔ p ∈ s) :
    ∀ᶠ p in cofinite, ∀ σ, ArithFrob p σ → (σ ∈ S ↔ p ∈ s) := by
  obtain ⟨L, _, _, _, _, j, T, rfl⟩ := factor hc
  have hi : ∀ᶠ p in cofinite, (ratPlace p).inertia ≤ (quotient j).ker :=
    FPlace.eventually_inertia_le (quotient_openKer j)
  filter_upwards [h, hi] with p hp hi σ hσ
  obtain ⟨g,i,hi',rfl⟩ := (arithFrob_iff ..).mp hσ
  have : quotient j i = 1 := hi hi'
  rw [← hp g]
  simp only [mem_preimage, map_mul, this, one_mul]

public theorem isChebotarev_of_clopen
    (hc : IsClopen S)
    (h : ∀ᶠ p in cofinite, ∀ g, g * (ratPlace p).arithFrob * g⁻¹ ∈ S ↔ p ∈ s) :
    IsChebotarev s := by
  let B := {x | ∀ g, g * x * g⁻¹ ∈ S}
  have hb : IsClopen B := by
    obtain ⟨L, _, _, _, _, j, T, hT⟩ := factor hc
    have he : B = quotient j ⁻¹' {x | ∀ g : GalAbs ℚ,
        quotient j g * x * (quotient j g)⁻¹ ∈ T} := by
      ext
      simp [B, hT]
    rw [he]
    exact (isClopen_discrete _).preimage (quotient j).continuous
  refine ⟨B, hb, ?_, arithFrob_of_clopen hb ?_⟩
  · intro g x h g'
    convert h (g' * g) using 1
    group
  filter_upwards [h] with p hp g
  constructor
  · intro h
    exact (hp g).mp (by simpa using h 1)
  · intro h g'
    convert (hp (g' * g)).mpr h using 1
    group

public theorem weight
    {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [Group H] [TopologicalSpace H]
    [Finite H] [DiscreteTopology H]
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (f : G →ₜ* H) (hf : Function.Surjective f) (T : Set H) :
    μ.real (f ⁻¹' T) = T.ncard / (Nat.card H : ℝ) := by
  classical
  let := Fintype.ofFinite H
  let w := μ.real (f ⁻¹' {1})
  have hw (y : H) : μ.real (f ⁻¹' {y}) = w := by
    obtain ⟨x,rfl⟩ := hf y
    have : f ⁻¹' {f x} = (fun z => x⁻¹ * z) ⁻¹' (f ⁻¹' {1}) := by
      ext
      simp only [mem_preimage, mem_singleton_iff, map_mul, map_inv, inv_mul_eq_one]
      exact eq_comm
    rw [this, measureReal_def, measure_preimage_mul]
    rfl
  have h (T : Set H) : μ.real (f ⁻¹' T) = T.ncard * w := by
    rw [show f ⁻¹' T = ⋃ y ∈ T.toFinset, f ⁻¹' {y} by ext; simp,
      measureReal_biUnion_finset]
    · simp_rw [hw]
      rw [Finset.sum_const, nsmul_eq_mul, toFinset_card, ← Nat.card_eq_fintype_card,
        Nat.card_coe_set_eq]
    · exact fun y _ z _ h => (disjoint_singleton.mpr h).preimage _
    · exact fun _ _ => ((isOpen_discrete _).preimage f.continuous).measurableSet
  have hu := h univ
  rw [ncard_univ, preimage_univ, probReal_univ] at hu
  rw [h, eq_div_iff (by exact_mod_cast Nat.card_pos.ne'), mul_assoc, mul_comm w, ← hu, mul_one]

private theorem below [a : Algebra ℚ K] (v : FPlace K) :
    v.below ℚ = ratPlace v.p := by
  obtain rfl : a = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  exact v.below_rat

public theorem hasPrimeDensity_of_clopen
    [MeasurableSpace (GalAbs ℚ)] [BorelSpace (GalAbs ℚ)]
    (μ : Measure (GalAbs ℚ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (hc : IsClopen S)
    (h : ∀ᶠ p in cofinite, ∀ g, g * (ratPlace p).arithFrob * g⁻¹ ∈ S ↔ p ∈ s) :
    HasPrimeDensity s (μ.real S) := by
  obtain ⟨L, _, _, _, _, j, T, rfl⟩ := factor hc
  let := Places.canonical L
  rw [weight _ _ (quotient_surjective j), IsGalois.card_aut_eq_finrank]
  apply finite_test_any
  filter_upwards [FPlace.tendsto_p.eventually (arithFrob_of_clopen hc h)] with v hv
  obtain ⟨k,hk⟩ := FPlace.exists_over _ (below v)
  obtain ⟨i,hi,e⟩ := (ratPlace v.p).exists_frobOver_lift k
  obtain ⟨σ,hσ⟩ := quotient_conj k j
  obtain ⟨g,rfl⟩ := quotient_surjective j σ
  rw [hk, hσ, ← map_inv, ← map_mul, ← map_mul] at e
  rw [← e]
  exact hv _ ((arithFrob_iff ..).mpr ⟨g,i,hi,rfl⟩)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.DensityImpl
