module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Pollen.Formal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Series
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Analytic.Polynomial

/-!
## Uniform analytic expansions and compact period estimates

On a compactum the Taylor coefficients of a branch of the holomorphic
inverse square root have uniform bounds, as do its Taylor tails. Thus
their periods give the Taylor coefficients after applying period functionals
controlled on that compactum.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Pollen

open Filter Topology
open scoped Polynomial
open PowerSeries
open Ad.Door

/-- The branch used on tubes. -/
def branch (z : ℂ) : ℂ := z^(-1/2:ℂ)

theorem branch_sq {z : ℂ} (hz : z ≠ 0) : z * branch z ^ 2 = 1 := by
  rw [branch, ← Complex.cpow_mul_nat]
  norm_num
  rw [Complex.cpow_neg, Complex.cpow_one]
  exact mul_inv_cancel₀ hz

theorem branch_bound {z : ℂ} (hz : ‖z-1‖ < 1/2) :
    AnalyticAt ℂ branch z ∧ ‖branch z‖ ≤ 2 := by
  have e := Complex.abs_re_le_norm (z-1)
  rw [Complex.sub_re, Complex.one_re, abs_le] at e
  have hre : 0 < z.re := by linarith
  refine ⟨analyticAt_id.cpow analyticAt_const (Complex.mem_slitPlane_iff.mpr (Or.inl hre)), ?_⟩
  have hz0 : z ≠ 0 := by rintro rfl; simp at hre
  have b := congrArg norm (branch_sq hz0)
  rw [norm_mul, norm_pow, norm_one] at b
  have : (1/2:ℝ) < ‖z‖ := by linarith [Complex.re_le_norm z]
  by_contra! hgt
  nlinarith

private lemma branch_jet (p : ℂ[X]) (hp : p.eval 0 = 1) :
    AnalyticAt ℂ (fun z => branch (p.eval z)) 0 ∧
      IsRoot (p : PowerSeries ℂ) (series (fun z => branch (p.eval z))) := by
  have h : AnalyticAt ℂ (fun z => p.eval z) 0 :=
    AnalyticOnNhd.eval_polynomial p _ (Set.mem_univ _)
  have b : AnalyticAt ℂ (fun z => branch (p.eval z)) 0 :=
     (branch_bound (z := p.eval 0) (by rw [hp]; norm_num)).1.comp (f := fun z => p.eval z) h
  refine ⟨b, ?_, ?_⟩
  · rw [constantCoeff_series b]
    simp [hp, branch]
  · rw [← series_poly, ← series_pow b,
      ← series_fun_mul h (b.pow 2), ← series_one]
    apply series_congr
    filter_upwards [h.continuousAt.eventually_ne (by rw [hp]; norm_num :
      p.eval 0 ≠ 0)] with z hz
    exact branch_sq hz

variable {R : Type*} [CommRing R]

private lemma calc_window (q : R[X]) (x : R →+* ℂ) {f : PowerSeries R}
    (h : IsRoot ↑q f)
    {r : ℝ} (hr : 0 < r) (hnear : ∀ z : ℂ, ‖z‖ ≤ r → ‖q.eval₂ x z - 1‖ < 1/2) :
    (∀ n, ‖x (coeff n f)‖ ≤ r ^ (-(n:ℤ)) * 2) ∧
    ∀ (z : ℂ), z ≠ 0 → ‖z‖ ≤ r → ∀ N : ℕ,
      ‖branch (q.eval₂ x z) - ∑ n ∈ Finset.range N, x (coeff n f) * z^n‖ ≤
        (‖z‖/r)^N * ((1+(N:ℝ))*2) := by
  let g (z) := branch ((q.map x).eval z)
  have near z hz := branch_bound (by rw [← Polynomial.eval₂_eq_eval_map]; exact hnear z hz :
    ‖(q.map x).eval z - 1‖ < 1/2)
  have ha z hz : AnalyticAt ℂ g z :=
    (near z hz).1.comp (f := fun z => (q.map x).eval z)
      (AnalyticOnNhd.eval_polynomial _ _ (Set.mem_univ _))
  have hm := h.map x
  have eq : map x ↑q = (q.map x : PowerSeries ℂ) := by ext; simp
  rw [eq] at hm
  have eq0 : (q.map x).eval 0 = 1 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero]
    exact hm.start
  have gc (n : ℕ) : Ad.Laurent.coeff n g = x (coeff n f) := by
    have hser : series g = map x f := (branch_jet _ eq0).2.unique hm
    rw [← coeff_series, hser, coeff_map]
  constructor
  · intro n
    rw [← gc]
    exact Ad.Laurent.norm_coeff_le _ hr (fun z _ => ha z) (fun z e => (near z e.le).2)
  intro z hz hle N
  let e (i : Fin N) : ℤ := i.val
  have inj : Function.Injective e := fun i j h => Fin.ext (Int.ofNat_inj.mp h)
  have t := Ad.Laurent.norm_tail (m := (N:ℤ)) inj
    (Ad.Laurent.starts_holo (ha 0 (by simpa using hr.le)))
    (fun k h0 h1 => ⟨⟨k.toNat, by omega⟩, Int.toNat_of_nonneg h0⟩)
    hr (fun z _ => ha z) (fun z e => (near z e.le).2) z hz hle
  rw [Polynomial.eval₂_eq_eval_map, ← Fin.sum_univ_eq_sum_range]
  simpa [Ad.Laurent.poly, e, gc, mul_comm] using t

variable {M : Type*} [TopologicalSpace M]

private lemma tube_near (q : R[X]) (h : constantCoeff (q : PowerSeries R) = 1)
    (ev : M → R →+* ℂ) (hc : ∀ a, Continuous fun x => ev x a)
    {K : Set M} (hk : IsCompact K) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ K, ∀ z : ℂ, ‖z‖ ≤ r → ‖q.eval₂ (ev x) z - 1‖ < 1/2 := by
  have cont (p : R[X]) : Continuous (fun x : M × ℂ => p.eval₂ (ev x.1) x.2) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simpa using! hp.add hq
    | monomial n a =>
      simpa using! ((hc a).comp continuous_fst).mul (continuous_snd.pow n)
  have op : IsOpen {x : M × ℂ | ‖q.eval₂ (ev x.1) x.2 - 1‖ < 1/2} :=
    isOpen_lt ((cont q).sub continuous_const).norm continuous_const
  obtain ⟨_, V, _, hv, sk, sv, inc⟩ := generalized_tube_lemma hk
    (isCompact_singleton (x := (0:ℂ))) op (by
      rintro ⟨x, z⟩ ⟨_, rfl : z = 0⟩
      have : q.eval 0 = 1 := by rw [← Polynomial.coeff_zero_eq_eval_zero]; exact h
      simp [Polynomial.eval₂_eq_eval_map, this])
  obtain ⟨r, hr, le⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hv.mem_nhds (sv (Set.mem_singleton 0)))
  exact ⟨r, hr, fun x hx z hz => @inc (x, z) ⟨sk hx, le (by simpa using hz)⟩⟩

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {T : Type*}

/-- Scalar-tested analytic extension of a vector observable in parameter
`z`, with specified coefficients. -/
def Tracks (l : Filter T) (z : T → ℂ) (target : T → V) (a : ℕ → V) : Prop :=
  ∀ L : V →ₗ[ℂ] ℂ, ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧
    (∀ n, coeff n (series g) = L (a n)) ∧ ∀ᶠ t in l, L (target t) = g (z t)

/-- Compact period bound. The relation `s` links a function on
`M` to a cohomology class by periods after restriction to a
neighborhood. -/
def Controlled (L : V →ₗ[ℂ] ℂ) (s : Submodule ℂ ((M → ℂ) × V)) : Prop :=
  ∃ K : Set M, IsCompact K ∧ ∃ C : ℝ, ∀ f y, (f, y) ∈ s → ∀ b : ℝ, 0 ≤ b →
    (∀ x ∈ K, ‖f x‖ ≤ b) → ‖L y‖ ≤ C * b

theorem tracks_of_controlled {l : Filter T} {z : T → ℂ}
    (hz : Tendsto z l (𝓝[≠] 0)) (target : T → V) (a : ℕ → V)
    (q : R[X]) (f : PowerSeries R) (h : IsRoot ↑q f)
    (ev : M → R →+* ℂ) (hc : ∀ u, Continuous fun x => ev x u)
    (control : ∀ L : V →ₗ[ℂ] ℂ, ∃ s : Submodule ℂ ((M → ℂ) × V),
      Controlled L s ∧
      (∀ n, (fun x => ev x (coeff n f), a n) ∈ s) ∧
      ∀ᶠ t in l, (fun x => branch (q.eval₂ (ev x) (z t)), target t) ∈ s) :
    Tracks l z target a := by
  intro L
  obtain ⟨s, ⟨K, hk, C, est⟩, cf, near⟩ := control L
  obtain ⟨r, hr, hnear⟩ := tube_near q h.start ev hc hk
  have calcK x hx := calc_window q (ev x) h hr (hnear x hx)
  have bnd (n) : ‖coeff n (mk (L ∘ a))‖ * r^n ≤ C*2 := by
    have he := est _ _ (cf n) (r ^ (-(n:ℤ)) * 2) (by positivity)
      (fun x hx => (calcK x hx).1 n)
    rw [coeff_mk, Function.comp_apply]
    apply (mul_le_mul_of_nonneg_right he (pow_nonneg hr.le _)).trans
    rw [zpow_neg, zpow_natCast]
    exact le_of_eq (by field_simp)
  obtain ⟨g, hg, hs⟩ := exists_series hr bnd
  refine ⟨g, hg, by simp [hs], ?_⟩
  have hz' := hz.mono_right nhdsWithin_le_nhds
  filter_upwards [near, hz' (Metric.ball_mem_nhds (0:ℂ) hr),
    hz self_mem_nhdsWithin, hz'.eventually (eventually_hasSum hg)] with
    t ht hd (hne : z t ≠ 0) hsum
  have hd' : ‖z t‖ < r := by simpa using hd
  have step (N : ℕ) :
      ‖L (target t) - ∑ n ∈ Finset.range N, coeff n (series g) * z t ^ n‖ ≤
      C * ((‖z t‖/r)^N * ((1+(N:ℝ))*2)) := by
    let pair : (M → ℂ) × V :=
      (fun x => branch (q.eval₂ (ev x) (z t)), target t) -
      ∑ n ∈ Finset.range N, (z t ^ n) • ((fun x => ev x (coeff n f)), a n)
    have hp : pair ∈ s :=
      s.sub_mem ht (s.sum_mem fun n _ => s.smul_mem _ (cf n))
    suffices ‖L pair.2‖ ≤ C * ((‖z t‖/r)^N * ((1+(N:ℝ))*2)) by
      simpa [pair, Prod.snd_sum, hs, mul_comm] using this
    apply est pair.1 pair.2 hp _ (by positivity)
    intro x hx
    simpa [pair, Prod.fst_sum, Finset.sum_apply, mul_comm] using (calcK x hx).2 (z t) hne hd'.le N
  have lim : Tendsto (fun N : ℕ => C * ((‖z t‖/r)^N * ((1+(N:ℝ))*2))) atTop (𝓝 0) := by
    have a0 (k) := tendsto_pow_const_mul_const_pow_of_lt_one k
      (by positivity) ((div_lt_one hr).mpr hd')
    convert (((a0 0).add (a0 1)).mul_const 2).const_mul C using 1
    · ext; ring
    · simp
  have := le_of_tendsto_of_tendsto'
    (tendsto_const_nhds.sub hsum.tendsto_sum_nat).norm lim step
  simpa [sub_eq_zero] using this

namespace Tracks
variable {l : Filter T} {z : T → ℂ} {y : T → V} {a : ℕ → V}
    {W : Type*} [AddCommGroup W] [Module ℂ W]

lemma map (h : Tracks l z y a) (u : V →ₗ[ℂ] W) :
    Tracks l z (u ∘ y) (u ∘ a) :=
  fun L => h (L.comp u)

lemma shift (h : Tracks l z y a) (h0 : a 0 = 0) (hz : ∀ᶠ t in l, z t ≠ 0) :
    Tracks l z (fun t => (z t)⁻¹ • y t) (fun n => a (n+1)) := by
  intro L
  obtain ⟨g, hg, ag, near⟩ := h L
  have g0 : g 0 = 0 := by
    rw [← constantCoeff_series hg, ← coeff_zero_eq_constantCoeff, ag, h0, map_zero]
  have eq := series_step hg
  rw [g0, map_zero, zero_add] at eq
  refine ⟨dslope g 0, analytic_dslope hg, fun n => ?_, ?_⟩
  · rw [← ag, eq, coeff_succ_X_mul]
  filter_upwards [near, hz] with t he ht
  rw [map_smul, he, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ ht]
  simpa [g0] using (sub_smul_dslope g 0 (z t)).symm

lemma detects (h : Tracks l z y a) (hz : Tendsto z l (𝓝[≠] 0))
    (L : V →ₗ[ℂ] ℂ) (n : ℕ) (hne : L (a n) ≠ 0) :
    ∃ k ≤ n, L (a k) ≠ 0 ∧
      Tendsto (fun t => L (y t) / z t ^ k) l (𝓝 (L (a k))) := by
  obtain ⟨g, hg, ag, near⟩ := h L
  have notnull : ¬ g =ᶠ[𝓝[≠] 0] 0 := by
    intro e
    apply hne
    rw [← ag, series_congr_ne e, map_zero, map_zero]
  obtain ⟨k, b, hb, b0, eq, c⟩ := Ad.Laurent.leading hg.meromorphicAt notnull
  have hk : 0 ≤ k := by
    by_contra! neg
    rw [Ad.Laurent.coeff_negative hg neg] at c
    exact b0 c.symm
  lift k to ℕ using hk
  rw [← coeff_series, ag] at c
  refine ⟨k, ?_, c ▸ b0, ?_⟩
  · by_contra! hn
    have starts : Ad.Laurent.Starts (k:ℤ) g := ⟨_, hb, eq⟩
    apply hne
    rw [← ag, coeff_series]
    exact starts.coeff_eq_zero (by omega)
  rw [c]
  refine (hb.continuousAt.tendsto.comp (hz.mono_right nhdsWithin_le_nhds)).congr' ?_
  filter_upwards [near, hz self_mem_nhdsWithin, hz.eventually eq] with t he
      (hne' : z t ≠ 0) e
  rw [Function.comp_apply, he, e, zpow_natCast, eq_div_iff (pow_ne_zero _ hne')]
  exact mul_comm ..

variable [Module.Finite ℂ V]

lemma eventually_ne (h : Tracks l z y a) (hz : Tendsto z l (𝓝[≠] 0))
    (n : ℕ) (hne : a n ≠ 0) : ∀ᶠ t in l, y t ≠ 0 := by
  obtain ⟨L, hL⟩ : ∃ L : V →ₗ[ℂ] ℂ, L (a n) ≠ 0 := by
    by_contra! e
    apply hne
    refine (Module.finBasis ℂ V).ext_elem fun i => ?_
    simpa using e ((Module.finBasis ℂ V).coord i)
  obtain ⟨_, -, hn, lim⟩ := h.detects hz L n hL
  filter_upwards [lim.eventually_ne hn] with t ht
  intro e
  simp [e] at ht

/-- Upgrade scalar-tested expansion to vector columns and their derivatives,
still avoiding any choice of topology. -/
lemma column (h : Tracks l z y a) :
    ∃ c dc : ℂ → V, c 0 = a 0 ∧ dc 0 = a 1 ∧
      (∀ L : V →ₗ[ℂ] ℂ, AnalyticAt ℂ (fun w => L (c w)) 0 ∧
        (∀ n, coeff n (series (fun w => L (c w))) = L (a n)) ∧
        ∀ᶠ w in 𝓝 0, HasDerivAt (fun u => L (c u)) (L (dc w)) w) ∧
      ∀ᶠ t in l, y t = c (z t) := by
  let b := Module.finBasis ℂ V
  choose g hg ag near using fun i => h (b.coord i)
  refine ⟨fun x => ∑ i, g i x • b i, fun x => ∑ i, deriv (g i) x • b i,
    ?_, ?_, ?_, ?_⟩
  · refine Eq.trans ?_ (b.sum_repr (a 0))
    apply Finset.sum_congr rfl
    intro i _
    rw [← constantCoeff_series (hg i), ← coeff_zero_eq_constantCoeff, ag,
      Module.Basis.coord_apply]
  · refine Eq.trans ?_ (b.sum_repr (a 1))
    apply Finset.sum_congr rfl
    intro i _
    rw [← coeff_one_series (hg i), ag, Module.Basis.coord_apply]
  · intro L
    simp only [map_sum, map_smul, smul_eq_mul]
    refine ⟨Finset.analyticAt_fun_sum _ (fun i _ => (hg i).mul analyticAt_const), ?_, ?_⟩
    · intro n
      refine Eq.trans ?_ (congrArg L (b.sum_repr (a n)))
      rw [series_fun_sum, map_sum, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [coeff_series, Ad.Laurent.coeff_mul_const, ← coeff_series, ag,
        Module.Basis.coord_apply, map_smul, smul_eq_mul]
    · filter_upwards [eventually_all.mpr (fun i => (hg i).eventually_analyticAt)] with w hw
      exact HasDerivAt.fun_sum fun i _ =>
        (hw i).differentiableAt.hasDerivAt.mul_const _
  · filter_upwards [eventually_all.mpr near] with t ht
    simp [← ht]

end Tracks
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Pollen
