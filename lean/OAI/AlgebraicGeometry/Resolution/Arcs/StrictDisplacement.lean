module

public import OAI.AlgebraicGeometry.Resolution.Arcs.DefectField
public import OAI.Analysis.Nonarchimedean.BoundedSeries.CoefficientReduction
public import OAI.Analysis.Nonarchimedean.BoundedSeries.TateSubring
public import OAI.Analysis.Nonarchimedean.ContractiveRadius
public import OAI.Analysis.Nonarchimedean.Reduction.ZeroExtension
public import OAI.RingTheory.Frobenius.OrthonormalBasis
import OAI.Analysis.Nonarchimedean.Saturation.PBasis
import OAI.Analysis.Nonarchimedean.Ultrametric.Units
import OAI.RingTheory.Frobenius.AlmostOrthogonal
import OAI.RingTheory.Frobenius.Field
import OAI.RingTheory.Frobenius.Perturbation
import OAI.RingTheory.Frobenius.PowerSeries

/-!
# Strict displacement of motions over a defect field

For motions on the rational field of a `DefectField`, constant reduction on
the markers and Tate images of the coordinates imply Tate images of the whole
field. The absence of potent arcs then forces the distance from the constant
motion to be strictly less than one.

We extend this bound to Frobenius-twisted motions over intermediate fields in
the ultrapower. The main steps are uniform approximation of the coefficients,
specialization at the largest contractive radius, and perturbation of a p-basis
with small distortion. The conclusion `exists_strict_bound_of_frobenius_twist`
bounds displacement uniformly and gives Tate images for the twisted motion.
-/

public section

namespace OAI.AlgebraicGeometry.Resolution.Arcs

open OAI.RingTheory.Frobenius OAI.RingTheory
open OAI.Analysis.Nonarchimedean BoundedSeries Reduction Topology
open Filter hiding map

/-! ## Uniform approximation of coefficients over a smaller field -/

section Approximation

/-- For a family of tests indexed by natural numbers, satisfying properties
analogous to testing the size of coefficients of convergent series,
on a finite dimensional space: some finite prefix controls the rest.
Note we only require scalar multiplication to respect prefixes, so
e.g. it can act by multiplication by series. -/
private theorem prefix_controls (K : Type*) [NormedField K]
    {V : Type*} [AddCommGroup V] [Module K V] [Module.Finite K V]
    (P : ℕ → V → ℝ → Prop)
    (zero : ∀ i d, 0 < d → P i 0 d)
    (mono : ∀ {i x d e}, P i x d → d ≤ e → P i x e)
    (sub : ∀ {i x y d}, P i x d → P i y d → P i (x - y) d)
    (tail : ∀ x d, 0 < d → ∀ᶠ i in atTop, P i x d)
    (scale : ∀ (a : K) {i x d}, 0 < d → (∀ j ≤ i, P j x d) → P i (a • x) (‖a‖ * d)) :
    ∃ n, ∀ x d, 0 < d → (∀ j ≤ n, P j x d) → ∀ i, P i x d := by
  classical
  let WoundReduction n x := ∀ d, 0 < d → (∀ j ≤ n, P j x d) → ∀ i, P i x d
  suffices h : ∀ S : Finset V, ∃ n, ∀ x ∈ Submodule.span K (S : Set V), WoundReduction n x by
    obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := K) (M := V)
    simpa [hS, WoundReduction] using h S
  intro S
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨0, ?_⟩
    simp only [Finset.coe_empty, Submodule.span_empty, Submodule.mem_bot]
    rintro _ rfl d hd _ i
    exact zero i d hd
  | @insert v S _ ih =>
    let W := Submodule.span K (S : Set V)
    obtain ⟨n, hn⟩ := ih
    -- Extend to the new coset.
    have : ∃ m ≥ n, ∀ x, x + v ∈ W → WoundReduction m x := by
      by_cases h : ∀ x, x + v ∈ W → WoundReduction n x
      · exact ⟨n, le_rfl, h⟩
      unfold WoundReduction at h
      push Not at h
      obtain ⟨x, hx, d, hd, xp, j, xj⟩ := h
      obtain ⟨t, ht⟩ := eventually_atTop.1 (tail x d hd)
      let m := max n (max j t)
      refine ⟨m, le_max_left .., ?_⟩
      intro y hy e he yp i
      rcases le_or_gt i m with hi | hi
      · exact yp i hi
      have yp' k (hk : k ≤ n) := yp k (hk.trans (le_max_left ..))
      rcases le_total e d with h | h
      · have hmem : y - x ∈ W := by simpa using W.sub_mem hy hx
        have hyx := hn _ hmem d hd (fun k hk => sub (mono (yp' k hk) h) (xp k hk)) j
        exact (xj (by simpa using sub (mono (yp j (by unfold m; omega)) h) hyx)).elim
      · have hmem : x - y ∈ W := by simpa using W.sub_mem hx hy
        have hxy := hn _ hmem e he (fun k hk => sub (mono (xp k hk) h) (yp' k hk)) i
        simpa using sub (mono (ht i (by unfold m at hi; omega)) h) hxy
    obtain ⟨m, hm, hg⟩ := this
    -- And all scalar multiples.
    refine ⟨m, ?_⟩
    rw [Finset.coe_insert]
    intro x hx d hd xp i
    obtain ⟨a, hx⟩ := Submodule.mem_span_insert'.mp hx
    rcases eq_or_ne a 0 with rfl | ha
    · simp only [zero_smul, add_zero] at hx
      exact hn x hx d hd (fun k hk => xp k (hk.trans hm)) i
    have hx' : a⁻¹ • x + v ∈ W := by simpa [smul_add, ha] using W.smul_mem a⁻¹ hx
    have hd' : 0 < ‖a⁻¹‖ * d := mul_pos (norm_pos_iff.mpr (inv_ne_zero ha)) hd
    have h := hg _ hx' _ hd' fun k hk =>
      scale a⁻¹ hd (fun j hj => xp j (hj.trans hk))
    simpa [ha] using scale a (i := i) hd' fun k _ => h k

variable {M : Type*} [NormedField M] [IsUltrametricDist M]

/-- Given a Tate movement which stays over L when applied to K, some prefix
already controls the size of all coefficients modulo L. -/
private theorem horizontal_prefix
    {E : Type*} [NormedField E] (σ : E →+*₁ BoundedSeries M) (ht : ∀ x, IsTate (σ x))
    (K : Subfield E) [Module.Finite K E] (L : Subfield M)
    (hK : ∀ (a : K) n, coeff n (σ a) ∈ L) :
    ∃ N : ℕ, ∀ x d, 0 < d →
      (∀ n ≤ N, ∃ y ∈ L, ‖y - coeff n (σ x)‖ ≤ d) →
      ∀ n, ∃ y ∈ L, ‖y - coeff n (σ x)‖ ≤ d := by
  apply prefix_controls K (fun n x d => ∃ y ∈ L, ‖y - coeff n (σ x)‖ ≤ d)
  · exact fun i d hd => ⟨0, L.zero_mem, by simpa using hd.le⟩
  · rintro i x d e ⟨y, hy, hd⟩ h
    exact ⟨y, hy, hd.trans h⟩
  · rintro i x y d ⟨a, ha, ha'⟩ ⟨b, hb, hb'⟩
    refine ⟨a-b, L.sub_mem ha hb, ?_⟩
    rw [map_sub, map_sub, sub_sub_sub_comm]
    exact Ultrametric.sub ha' hb'
  · intro x d hd
    filter_upwards [(isTate_iff_norm.mp (ht x)).eventually_lt_const hd] with i hi
    exact ⟨0, L.zero_mem, by simpa using hi.le⟩
  · intro a n x d hd h
    choose! y hy hy' using h
    have hle : ∀ i ∈ Finset.antidiagonal n, i.2 ≤ n := fun i hi =>
      (Nat.le_add_left ..).trans_eq (Finset.mem_antidiagonal.mp hi)
    refine ⟨∑ i ∈ Finset.antidiagonal n, coeff i.1 (σ a) * y i.2,
      sum_mem (fun i hi => L.mul_mem (hK ..) (hy _ (hle i hi))), ?_⟩
    rw [show a • x = ↑a * x from rfl, map_mul, coeff_mul, ← Finset.sum_sub_distrib]
    refine Ultrametric.sum (by positivity) (fun i hi => ?_)
    rw [← mul_sub, norm_mul]
    exact mul_le_mul ((norm_coeff_le ..).trans (σ.norm_le a))
      (hy' _ (hle i hi)) (norm_nonneg _) (norm_nonneg _)

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [Finite ι]

private theorem finite_over_iterateFrobenius
    {E : Type*} [Field E] [CharP E p] {b : ι → E} (hb : IsPBasis p b) (e : ℕ) :
    Module.Finite (iterateFrobenius E p e).fieldRange E := by
  have iff (f : E →+* E) : Module.Finite f.fieldRange E ↔ f.Finite := by
    rw [← RingHom.finite_algebraMap]
    let g := f.rangeRestrictFieldEquiv
    exact ⟨fun h => h.comp (.of_surjective _ g.surjective),
      fun h => RingHom.Finite.of_comp_finite (f := g.toRingHom) h⟩
  rw [iff]
  induction e with
  | zero => rw [iterateFrobenius_zero]; exact RingHom.Finite.id _
  | succ e ih =>
    rw [iterateFrobenius_add, iterateFrobenius_one]
    exact ih.comp ((iff _).mp hb.spanning.finite_over_frobenius)

/-! ### Applying the prefix principle -/

variable [CharP M p] {L : Subfield M}

/-- A lift back into L with pointwise coefficient errors below one
on an orthonormal p-basis gives a uniform bound below one on each prefix.
Apply the known p-basis coefficient bound with radius very slightly below one,
to control the chosen prefix without worrying about the infinite tail. -/
private theorem finite_error
    (σ : L →+*₁ BoundedSeries M) (hc : ∀ x, constantCoeff (σ x) = x)
    {b : ι → L} (hb : IsOrthonormalPBasis p b)
    (hbσ : ∀ i n, ∃ y : L, ‖(y : M) - coeff n (σ (b i))‖ < 1)
    (N : ℕ) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ (x : L), ∀ n ≤ N,
      ∃ y ∈ L, ‖y - coeff n (σ x)‖ ≤ r * ‖x‖ := by
  choose y hy using hbσ
  obtain ⟨α, hα, hαb⟩ := (hb.pBasis.existsUnique_powerSeriesLift (RingHom.id L)
    (fun i => PowerSeries.mk fun n => if n = 0 then b i else y i n)
    (by simp)).exists
  let g := (PowerSeries.map L.subtype).comp α
  let f := toPowerSeries.comp σ.toRingHom
  have he (i n) : ‖PowerSeries.coeff n (g (b i) - f (b i))‖ < 1 := by
    rw [map_sub, show g (b i) = PowerSeries.map L.subtype (α (b i)) from rfl,
      PowerSeries.coeff_map, hαb, PowerSeries.coeff_mk]
    split
    · next hn => subst n; simp [f, coeff_zero_eq, hc]
    · exact hy i n
  have : ∀ᶠ r in 𝓝 (1 : ℝ), ∀ i, ∀ n : Fin (N+1),
      ‖PowerSeries.coeff n (g (b i) - f (b i))‖ < r ^ (N+1) :=
    eventually_all.mpr fun i => eventually_all.mpr fun n =>
      (continuous_id'.pow _).continuousAt.eventually_const_lt (by simpa using he i n)
  obtain ⟨r, hr, hr₀, her⟩ := ((lt_mem_nhds zero_lt_one).and this).exists_lt
  have rp (n : ℕ) := pow_le_one₀ hr₀.le hr.le (n := n)
  have err : ∀ x n, ‖PowerSeries.coeff n (g x - f x)‖ * r ^ n ≤ 1 * r ^ (N+1) * ‖x‖ := by
    refine hb.pBasis.norm_coeff_sub_le hb.bound hr₀.le (pow_nonneg hr₀.le _)
      (by simpa using rp (N+1)) (fun x n => ?_) (fun x => ?_) (fun i n => ?_)
    · exact (mul_le_of_le_one_right (norm_nonneg _) (rp n)).trans
        ((norm_coeff_le (σ x) n).trans (σ.norm_le x))
    · simp [f, g, PowerSeries.constantCoeff_map_series, hα, hc]
      exact mul_nonneg (pow_nonneg hr₀.le _) (norm_nonneg _)
    · rw [hb.unit, mul_one]
      rcases lt_or_ge n (N+1) with hn | hn
      · exact (mul_le_of_le_one_right (norm_nonneg _) (rp n)).trans (her i ⟨n,hn⟩).le
      · exact (mul_le_of_le_one_left (pow_nonneg hr₀.le n) (he i n).le).trans
          (pow_le_pow_of_le_one hr₀.le hr.le hn)
  refine ⟨r, hr₀, hr, fun x n hn => ⟨_, (PowerSeries.coeff n (α x)).property, ?_⟩⟩
  specialize err x n
  rw [map_sub, show g x = PowerSeries.map L.subtype (α x) from rfl,
    PowerSeries.coeff_map, one_mul] at err
  apply le_of_mul_le_mul_right _ (pow_pos hr₀ n)
  rw [mul_comm (r * ‖x‖), ← mul_assoc, ← pow_succ]
  exact err.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one hr₀.le hr.le (Nat.add_le_add_right hn 1)) (norm_nonneg _))

/-- For a movement over M with a Frobenius power descending to L,
a residual criterion on a p-basis of L ensures uniform approximate descent
on any subfield where the movement is Tate (and p-rank finite). -/
theorem exists_uniform_coeff_approximation
    (σ : L →+*₁ BoundedSeries M) (hc : ∀ x, constantCoeff (σ x) = x)
    {b : ι → L} (hb : IsOrthonormalPBasis p b)
    (hbσ : ∀ i n, ∃ y : L, ‖(y : M) - coeff n (σ (b i))‖ < 1)
    (e : ℕ) (hpow : ∀ x n, coeff n (σ (x ^ p ^ e)) ∈ L)
    {E : Type*} [NormedField E] [CharP E p] (j : E →+*₁ L)
    {κ : Type*} [Finite κ] {u : κ → E} (hu : IsPBasis p u)
    (ht : ∀ x, IsTate (σ (j x))) :
    ∃ d : ℝ, 0 < d ∧ d < 1 ∧ ∀ x n, ∃ y ∈ L, ‖y - coeff n (σ (j x))‖ ≤ d * ‖x‖ := by
  have := finite_over_iterateFrobenius hu e
  obtain ⟨N, hN⟩ := horizontal_prefix (σ.comp j) ht
    (iterateFrobenius E p e).fieldRange L (by
      rintro ⟨_, a, rfl⟩ n
      simpa [iterateFrobenius_def] using hpow (j a) n)
  obtain ⟨d, hd₀, hd, herr⟩ := finite_error σ hc hb hbσ N
  refine ⟨d, hd₀, hd, fun x n => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨0, L.zero_mem, by simp⟩
  exact hN x _ (mul_pos hd₀ (norm_pos_iff.mpr hx))
    (by simpa [j.norm_map] using herr (j x)) n

end Approximation

/-! ## From constant marker reduction to strict displacement -/

section Specialization

variable {M : Type*} [NormedField M] [IsUltrametricDist M]

private theorem dist_le_of_coeff {F : Type*} [NormedField F]
    {j : F →+*₁ M} {σ : F →+*₁ BoundedSeries M}
    (hc : ∀ x, constantCoeff (σ x) = j x)
    {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ x i, i ≠ 0 → ‖coeff i (σ x)‖ ≤ d * ‖x‖) :
    dist σ (C.comp j) ≤ d := by
  refine (ContractiveHom.dist_le_iff hd).mpr fun x => norm_le_iff.mpr fun i => ?_
  cases i with
  | zero =>
    simp [coeff_zero_eq, hc]
    positivity
  | succ i =>
    simpa [coeff_C] using h x (i+1) (by simp)

variable {p n : ℕ} [Fact p.Prime]
  {Z : Type*} [NormedField Z] [IsUltrametricDist Z] [CharP Z p]
  (s : DefectField p n Z)

private def generator (i : Fin n) : s.rational := ⟨_, s.coordinates_mem i⟩

/-! ### The marker principle -/

section Marker

variable {j : s.rational →+*₁ M} {σ : s.rational →+*₁ BoundedSeries M}

private theorem marker_residue
    (hc : ∀ x, constantCoeff (σ x) = j x)
    (hμ : ∀ i, reduceCoeff (σ (s.markers i)) = PowerSeries.C (residue (j (s.markers i)))) :
    ∀ x, ‖x‖ ≤ 1 → reduceCoeff (σ x) = PowerSeries.C (residue (j x)) := by
  have eqn : reduceCoeffHom σ = PowerSeries.C.comp (ResidueRing.map j) := by
    apply s.markers_pBasis.spanning.powerSeries_ext
    · intro z
      obtain ⟨x, hx, rfl⟩ := exists_residue z
      rw [reduceCoeffHom_residue σ hx, constantCoeff_reduceCoeff ((σ.norm_le _).trans hx),
        hc, residue_map j hx]
      simp
    · intro i
      have hx := (s.markers i).norm_le
      rw [show ResidueRing.mk (s.markers i) = residue (s.markers i :
        s.rational) from (residue_of_le hx).symm,
        reduceCoeffHom_residue σ hx, hμ, residue_map j hx]
      rfl
  intro x hx
  rw [← reduceCoeffHom_residue σ hx, eqn, residue_map j hx]
  rfl

private theorem unit_inverse [CompleteSpace M]
    {F : Type*} [NormedField F]
    (j : F →+*₁ M) {σ : F →+*₁ BoundedSeries M}
    {x : F} (hx : ‖x‖ = 1)
    (ht : IsTate (σ x))
    (hr : reduceCoeff (σ x) = PowerSeries.C (residue (j x))) :
    IsTate (σ x⁻¹) := by
  have hx₀ : x ≠ 0 := norm_pos_iff.mp (hx.symm ▸ zero_lt_one)
  have hσ := (σ.norm_le x).trans hx.le
  have hj := (j.norm_le x).trans hx.le
  have hj' : ‖j x⁻¹‖ ≤ 1 := by rw [j.norm_map, norm_inv, hx, inv_one]
  have hC : ‖C (j x⁻¹)‖ ≤ 1 := (C.norm_le _).trans hj'
  have : CompleteSpace (tateSubring (R := M)) := isClosed_tateSubring.completeSpace_coe
  let f : tateSubring := ⟨σ x, ht⟩
  have : ‖f * ⟨C (j x⁻¹), isTate_C _⟩ - 1‖ < 1 := by
    change ‖σ x * C (j x⁻¹) - 1‖ < 1
    rw [← (ht.mul (isTate_C _)).reduceCoeff_eq_reduceCoeff .one
      ((norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) hσ).trans hC)) norm_one_le,
      reduceCoeff_mul hσ hC, hr, reduceCoeff_C, ← map_mul, ← residue_mul hj hj',
      ← map_mul, mul_inv_cancel₀ hx₀]
    simp
  obtain ⟨g, hg⟩ := (Ultrametric.isUnit_of_approx_right_inverse this).1.exists_right_inv
  have hfg : σ x * g = 1 := congrArg Subtype.val hg
  rw [left_inv_eq_right_inv (b := σ x⁻¹) (by rw [← map_mul, inv_mul_cancel₀ hx₀, map_one]) hfg]
  exact g.property

/-- Based contractive movement: to check it is Tate, it suffices to know this
on generators and check trivial residue movement on the markers. -/
theorem isTate_of_marker_reduction [CompleteSpace M]
    (hc : ∀ x, constantCoeff (σ x) = j x)
    (hμ : ∀ i, reduceCoeff (σ (s.markers i)) = PowerSeries.C (residue (j (s.markers i))))
    (hr : ∀ i, IsTate (σ ⟨_, s.coordinates_mem i⟩)) :
    ∀ x, IsTate (σ x) := by
  let i := Subfield.inclusion s.ground_le
  have := s.perfect
  have hk (a) : IsTate (σ (i a)) := by
    apply IsPolynomial.isTate
    rw [← isPolynomial_toPowerSeries]
    change PowerSeries.IsPolynomial ((toPowerSeries.comp σ.toRingHom) (i a))
    rw [powerSeries_apply_of_perfect p i]
    exact PowerSeries.isPolynomial_C _
  have hinv (x : s.rational) (h : IsTate (σ x)) : IsTate (σ x⁻¹) := by
    rcases eq_or_ne x 0 with rfl | hx
    · simpa using h
    obtain ⟨a, ha⟩ := AllRadii.exists_norm_eq (R := s.ground) ‖x‖⁻¹ (by positivity)
    change ‖i a‖ = _ at ha
    have hx' : ‖i a * x‖ = 1 := by rw [norm_mul, ha, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
    have ht := unit_inverse j hx' (by rw [map_mul]; exact (hk _).mul h)
      (marker_residue s hc hμ _ hx'.le)
    have hai : i a ≠ 0 := norm_ne_zero_iff.mp (by rw [ha]; positivity)
    simpa [← map_mul, hai] using ht.mul (hk a)
  let T : Subfield s.rational := { tateSubring.comap σ.toRingHom with inv_mem' := hinv }
  have hT : IsClosed (T : Set s.rational) := isClosed_tateSubring.preimage σ.continuous
  have hE : IsClosed (s.rational : Set Z) := s.completedField_ground ▸ s.isClosed_completedField _
  have h : s.rational ≤ T.map s.rational.subtype := by
    refine s.completedField_ground.symm.trans_le (s.completedField_le s.ground ?_ ?_ ?_)
    · exact fun a ha => ⟨_, hk ⟨a, ha⟩, rfl⟩
    · exact fun j => ⟨_, hr j, rfl⟩
    · exact hE.isClosedEmbedding_subtypeVal.isClosedMap _ hT
  intro x
  obtain ⟨y, hy, he⟩ := h x.property
  exact (show y = x from Subtype.ext he) ▸ hy

end Marker

private theorem reduceCoeff_const_iff {g : BoundedSeries M} (hg : ‖g‖ ≤ 1) :
    reduceCoeff g = PowerSeries.C (residue (constantCoeff g)) ↔
      ∀ n, n ≠ 0 → ‖coeff n g‖ < 1 := by
  rw [← reduceCoeff_C, reduceCoeff_eq_reduceCoeff hg
    ((C.norm_le _).trans ((constantCoeff.norm_le _).trans hg))]
  apply forall_congr'
  intro n
  cases n <;> simp [coeff_C, coeff_zero_eq]

/-! ### Self movements -/

omit [Fact p.Prime] [CharP Z p] in
private theorem self_strict {σ : s.rational →+*₁ BoundedSeries s.rational}
    (hc : ∀ x, constantCoeff (σ x) = x)
    (ht : ∀ x, IsTate (σ x)) :
    dist σ C < 1 := by
  by_contra! hd
  refine s.no_potent_arc ⟨toPowerSeries.comp σ.toRingHom, zero_lt_one, hc, ?_, ?_, ?_⟩
  · intro x k
    simpa using (norm_coeff_le (σ x) k).trans (σ.norm_le x)
  · intro x
    simpa using isTate_iff_norm.mp (ht x)
  · intro c hc₁
    by_contra! h
    have hdist := dist_le_of_coeff (j := ContractiveHom.id _) hc
      (le_max_left (0 : ℝ) c) (fun x k hk => by
        refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right 0 c) (norm_nonneg _))
        simpa using h x k hk)
    exact hd.not_gt (hdist.trans_lt (max_lt zero_lt_one hc₁))

variable [CompleteSpace Z]

/-- Testing boundedness on the markers. -/
private theorem contractiveRadius_of_marker_bound {σ : s.rational →+* PowerSeries s.rational}
    (hc : ∀ x, PowerSeries.constantCoeff (σ x) = x)
    (hr : ∀ i, PowerSeries.IsPolynomial (σ (generator s i)))
    {R : ℝ} (hR : 0 < R)
    (hμ : ∀ i k, k ≠ 0 → ‖PowerSeries.coeff k (σ (s.markers i))‖ * R ^ k < 1) :
    ContractiveRadius R σ := by
  by_contra hnot
  obtain ⟨c, g, -, -, hclt, -, hgc, he, hp, h⟩ :=
    ContractiveRadius.exists_boundary_rescaling hc s.pBasis hr (fun _ => True)
      (fun r hr => by simpa using AllRadii.exists_norm_eq (R := s.rational) r hr) hR hnot
  have ht : ∀ x, IsTate (g x) := by
    refine isTate_of_marker_reduction s (j := ContractiveHom.id _) hgc (fun i => ?_)
      (fun i => (hp i).isTate)
    rw [← show constantCoeff (g (s.markers i)) =
      ContractiveHom.id s.rational (s.markers i) from hgc _,
      reduceCoeff_const_iff ((g.norm_le _).trans (s.markers i).norm_le)]
    intro k hk
    rw [← coeff_toPowerSeries, he, PowerSeries.coeff_rescale,
      norm_mul, norm_pow, mul_comm]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hclt.le k)
      (norm_nonneg _)).trans_lt (hμ i k hk)
  exact h (self_strict s hgc ht) ht

/-! ### Specialization -/

variable {A : Type*} [CommRing A]

omit [CompleteSpace Z] in
private theorem marker_polynomial (α : s.rational →+* PowerSeries A)
    (hr : ∀ i, PowerSeries.IsPolynomial (α (generator s i)))
    (i : Fin s.residueRank) : PowerSeries.IsPolynomial (α (s.markers i)) := by
  have h : s.CoordinateBasis s.coordinates s.rational := ⟨s.poweredCoordinates_self, s.coordinates_mem,
      s.pBasis, s.ground_le, s.rational_le⟩
  refine h.coordinateRing_ind (PowerSeries.polynomialSubring.comap α) ?_ ?_ _ (s.markers_mem i)
  · intro x hx
    change PowerSeries.IsPolynomial (α (Subfield.inclusion s.ground_le ⟨_, hx⟩))
    have := s.perfect
    rw [powerSeries_apply_of_perfect p (Subfield.inclusion s.ground_le)]
    exact PowerSeries.isPolynomial_C _
  · rintro x ⟨j, hj⟩
    exact (show generator s j = x from Subtype.ext hj) ▸ hr j

local notation "inclE" => ContractiveHom.subtype s.rational

private theorem specialized_strict
    (f : ℕ → A →+* s.rational) (h : A →+* Z) (F : Filter ℕ) [F.NeBot]
    (lim : ∀ a, Tendsto (fun j => ‖f j a‖) F (𝓝 ‖h a‖))
    {σ : s.rational →+*₁ BoundedSeries Z}
    (hc : ∀ x, constantCoeff (σ x) = inclE x)
    (hμ : ∀ i, reduceCoeff (σ (s.markers i)) = PowerSeries.C (residue (s.marker i)))
    (α : s.rational →+* PowerSeries A)
    (hα : ∀ x, PowerSeries.map h (α x) = toPowerSeries (σ x))
    (hαc : ∀ j x, f j (PowerSeries.constantCoeff (α x)) = x)
    (hr : ∀ i, PowerSeries.IsPolynomial (α (generator s i))) :
    dist σ (C.comp inclE) < 1 := by
  -- Specialize the finite list of strict bounds, even at some larger radius.
  have ev : ∀ᶠ t in (𝓝 (1 : ℝ)) ×ˢ F, ∀ i k, k ≠ 0 →
      ‖f t.2 (PowerSeries.coeff k (α (s.markers i)))‖ * t.1 ^ k < 1 := by
    refine eventually_all.mpr fun i => ?_
    have hb := (reduceCoeff_const_iff ((σ.norm_le _).trans (s.markers i).norm_le)).mp
      (by rw [hc]; exact hμ i)
    obtain ⟨N, hN⟩ := PowerSeries.isPolynomial_iff_coeff.mp (marker_polynomial s α hr i)
    have : ∀ᶠ t in (𝓝 (1 : ℝ)) ×ˢ F, ∀ k ∈ Set.Ioo 0 N,
        ‖f t.2 (PowerSeries.coeff k (α (s.markers i)))‖ * t.1 ^ k < 1 := by
      refine (eventually_all_finite (Set.finite_Ioo _ _)).mpr fun k hk =>
        (((lim _).comp tendsto_snd).mul (tendsto_fst.pow k)).eventually_lt_const ?_
      rw [← PowerSeries.coeff_map, hα, coeff_toPowerSeries, one_pow, mul_one]
      exact hb k hk.1.ne'
    filter_upwards [this] with t ht k hk
    rcases lt_or_ge k N with hk' | hk'
    · exact ht k ⟨Nat.pos_of_ne_zero hk, hk'⟩
    · simp [hN k hk']
  obtain ⟨R, hR, hev⟩ := ev.curry.exists_gt
  have hR₀ := zero_lt_one.trans hR
  have hbd : ∀ᶠ j in F, ContractiveRadius R ((PowerSeries.map (f j)).comp α) := by
    filter_upwards [hev] with j hj
    exact contractiveRadius_of_marker_bound s
      (fun x => by simp [PowerSeries.constantCoeff_map_series, hαc])
      (fun i => (hr i).map _) hR₀ (fun i k hk => by simpa using hj i k hk)
  refine (dist_le_of_coeff hc (inv_nonneg.mpr hR₀.le) (fun x k hk => ?_)).trans_lt
    (inv_lt_one_of_one_lt₀ hR)
  rw [← coeff_toPowerSeries, ← hα, PowerSeries.coeff_map, le_inv_mul_iff₀' hR₀]
  refine le_of_tendsto ((lim _).mul_const _) ?_
  filter_upwards [hbd] with j hj
  refine le_trans (mul_le_mul_of_nonneg_left (le_self_pow₀ hR.le hk) (norm_nonneg _)) ?_
  simpa using hj x k

/-- Choose a p-basis whose distortion preserves the strict error bound `d < 1`. -/
theorem exists_low_distortion_pBasis {d : ℝ} (hd : d < 1) :
    ∃ (x : Fin n → s.rational) (a : ℝ), IsPBasis p x ∧ PMonomialBound p x a ∧ a ^ 2 * d < 1 := by
  have : ∀ᶠ a in 𝓝 (1 : ℝ), a ^ 2 * d < 1 :=
    ((continuous_id'.pow 2).mul continuous_const).continuousAt.eventually_lt_const
      (by simpa using hd)
  obtain ⟨a, ha, h⟩ := this.exists_gt
  obtain ⟨x, hp, hb⟩ := exists_isPBasis_pMonomialBound
    (show pRank p s.rational = ↑n by simpa using s.pBasis.pRank_eq) ha
  exact ⟨x, a, hp, hb, h⟩

private theorem dist_trans {X : Type*} [PseudoMetricSpace X] [IsUltrametricDist X]
    {x y z : X} {r : ℝ} (h : dist x y < r) (h' : dist y z < r) : dist x z < r :=
  (IsUltrametricDist.dist_triangle_max x y z).trans_lt (max_lt h h')

/-- A Tate motion with constant reduction on the markers has displacement
strictly below one if its coefficients are uniformly approximable in the ultrapower. -/
theorem dist_lt_one_of_approximation
    (σ : s.rational →+*₁ BoundedSeries Z)
    (hc : ∀ x, constantCoeff (σ x) = inclE x)
    (ht : ∀ x, IsTate (σ x))
    (hμ : ∀ i, reduceCoeff (σ (s.markers i)) = PowerSeries.C (residue (s.marker i)))
    {d : ℝ} (hd₀ : 0 < d) (hd : d < 1)
    (happrox : ∀ x k, ∃ y ∈ s.ultrapower, ‖y - coeff k (σ x)‖ ≤ d * ‖x‖) :
    dist σ (C.comp inclE) < 1 := by
  obtain ⟨A, _, j, f, g, F, hg, hf, surj, hF, lim⟩ := s.isMetricUltrapower.hasNormApproximation
  let h := s.ultrapower.subtype.comp g
  have hj (x) : h (j x) = inclE x := by rw [show h _ = (g (j x) : Z) from rfl, hg]; rfl
  -- First adjustment: use liftability up to error d on a low-distortion p-basis.
  obtain ⟨x, a, hx, ha, had⟩ := exists_low_distortion_pBasis s hd
  obtain ⟨τ, β, hτc, hτt, -, hβ, -, -, hστ⟩ :=
    exists_polynomial_tate_lift j h ht (by simpa only [hj] using hc) hx ha hd₀ had (by
      intro i k
      obtain ⟨y, hy, hy'⟩ := happrox (x i) k
      obtain ⟨z, hz⟩ := surj ⟨y, hy⟩
      exact ⟨z, by simpa [h, hz] using hy'⟩)
  -- Adjust again, now with respect to the generator p-basis.
  obtain ⟨b, hb⟩ := s.pBasis.independent.exists_pMonomialBound
  have : ∀ᶠ t in 𝓝 (0 : ℝ), b ^ 2 * t < 1 :=
    (continuous_const.mul continuous_id').continuousAt.eventually_lt_const (by simp)
  obtain ⟨t, ht₀, hbt⟩ := this.exists_gt
  obtain ⟨σ', α, hc', -, hαc, hα, hr, -, hτσ⟩ :=
    exists_polynomial_tate_lift j h hτt hτc s.pBasis hb ht₀ hbt (by
      intro i k
      refine ⟨PowerSeries.coeff k (β ⟨_, s.coordinates_mem i⟩), ?_⟩
      rw [← PowerSeries.coeff_map, hβ, coeff_toPowerSeries, sub_self, norm_zero]
      positivity)
  have hdist := dist_trans hστ hτσ
  simp only [hj] at hc'
  refine dist_trans hdist (specialized_strict s f h F lim hc' (fun i => ?_)
    α hα (fun k x => by rw [hαc, hf]) hr)
  rw [← hμ]
  refine (reduceCoeff_eq_of_norm_sub_lt ?_).symm
  exact (σ.norm_sub_le σ' _).trans_lt ((mul_le_of_le_one_right dist_nonneg
    (s.markers i).norm_le).trans_lt hdist)

end Specialization

/-! ## Untwisting over an intermediate field in the ultrapower -/

section

variable {p n : ℕ} [Fact p.Prime] {Z : Type*}
  [NormedField Z] [IsUltrametricDist Z] [CharP Z p] [CompleteSpace Z]
  (s : DefectField p n Z) {L : Subfield Z}

local notation "inclL" => ContractiveHom.subtype L

private theorem dist_lt_one_of_descent
    (hEL : s.rational ≤ L) (hLΩ : L ≤ s.ultrapower)
    {b : Fin n → L} (hb : IsOrthonormalPBasis p b)
    (τ : L →+*₁ BoundedSeries Z) (hc : ∀ x, constantCoeff (τ x) = x)
    (hbτ : ∀ i k, ∃ y : L, ‖(y : Z) - coeff k (τ (b i))‖ < 1)
    (hr : ∀ i, IsTate (τ ⟨_, hEL (s.coordinates_mem i)⟩))
    (hμ : ∀ i,
      reduceCoeff (τ (Subfield.inclusion hEL (s.markers i))) = PowerSeries.C (residue (s.marker i)))
    (e : ℕ) (hpow : ∀ x k, coeff k (τ (x ^ p ^ e)) ∈ L) :
    (∀ x, IsTate (τ x)) ∧ dist τ (C.comp inclL) < 1 := by
  let j : s.rational →+*₁ L := ⟨Subfield.inclusion hEL, fun _ => le_refl _⟩
  let τ₀ := τ.comp j
  let i := ContractiveHom.subtype s.rational
  have hc₀ (x) : constantCoeff (τ₀ x) = i x := hc (j x)
  have ht := isTate_of_marker_reduction s hc₀ hμ hr
  obtain ⟨d, hd₀, hd, h⟩ := exists_uniform_coeff_approximation τ hc hb hbτ e hpow j s.pBasis ht
  have hs : dist τ₀ (C.comp i) < 1 := by
    refine dist_lt_one_of_approximation s τ₀ hc₀ ht hμ hd₀ hd fun x k => ?_
    obtain ⟨y, hy, hy'⟩ := h x k
    exact ⟨y, hLΩ hy, hy'⟩

  -- Extend strictness along a low-distortion p-basis.
  obtain ⟨x, a, hx, ha, had⟩ := exists_low_distortion_pBasis s hs
  have ha' : PMonomialBound p (j ∘ x) a :=
    .of_map (Subfield.inclusion hLΩ) (fun _ => rfl)
      (s.isMetricUltrapower.hasNormApproximation.monomialBound ha)
  have hx' : IsPBasis p (j ∘ x) :=
    (ha'.independent (fun k => j.injective.ne (hx.ne_zero k) |>.trans_eq (map_zero j))).isPBasis
      hb.pBasis.pRank_eq.le
  let f := C.comp inclL
  have hfc (z) : constantCoeff (f z) = z := by simp [f]
  obtain ⟨g, hgc, hg, hgt, -, hfg⟩ :=
    BoundedSeries.exists_tate_perturbation hx' ha' dist_nonneg had (f := f) (fun _ => isTate_C _)
      (fun k => τ₀ (x k))
      (fun k => τ₀.norm_sub_le (C.comp i) (x k)) (fun _ => ht _)
      (fun _ => by rw [hc₀, hfc]; rfl)
  have : τ = g :=
    hx'.spanning.boundedSeries_ext (fun z => by rw [hc, hgc, hfc]) (fun k => (hg k).symm)
  rw [this, dist_comm]
  exact ⟨hgt, hfg⟩

omit [CompleteSpace Z] in
private theorem untwist [IsAlgClosed Z]
    (e : ℕ) (σ : L →+* BoundedSeries L) (hσ : ∀ x, ‖σ x‖ ≤ ‖x‖ ^ p ^ e) :
    ∃ τ : L →+*₁ BoundedSeries Z, ∀ x, mapFrobenius p e (τ x) = map inclL (σ x) := by
  have hq := pow_pos (Fact.out : p.Prime).pos e
  let F := iterateFrobenius Z p e
  let G := RingEquiv.ofBijective F ⟨F.injective, fun z => by
    simpa [F, iterateFrobenius_def] using IsAlgClosed.exists_pow_nat_eq z hq⟩
  let j := G.symm.toRingHom.comp L.subtype
  have hj (x) : j x ^ p ^ e = x := (iterateFrobenius_def ..).symm.trans (G.apply_symm_apply x)
  let g := (PowerSeries.map j).comp (toPowerSeries.comp σ)
  have hg (x k) : (PowerSeries.coeff k (g x)) ^ p ^ e = coeff k (σ x) := by simp [g, hj]
  have hb (x k) : ‖PowerSeries.coeff k (g x)‖ ≤ ‖x‖ := by
    apply le_of_pow_le_pow_left₀ hq.ne' (norm_nonneg _)
    rw [← norm_pow, hg]
    exact (norm_coeff_le ..).trans (hσ x)
  refine ⟨mkHom g hb, fun x => BoundedSeries.ext fun k => ?_⟩
  rw [coeff_mapFrobenius, coeff_map]
  exact hg x k

end

/-- A Frobenius-twisted motion with constant reduction on the markers and
descended p-basis coefficients is Tate valued. Its normalized displacement
from the constant Frobenius map has a uniform bound strictly below one. -/
theorem exists_strict_bound_of_frobenius_twist.{u} {p n : ℕ} [Fact p.Prime] {Z : Type u}
    [NormedField Z] [IsUltrametricDist Z] [CharP Z p]
    [IsAlgClosed Z] [CompleteSpace Z]
    (s : DefectField p n Z)
    {L : Subfield Z} [CompleteSpace L]
    (hEL : s.rational ≤ L) (hLΩ : L ≤ s.ultrapower)
    {b : Fin n → L} (hb : IsOrthonormalPBasis p b)
    (e : ℕ) (σ : L →+* BoundedSeries L)
    (hσ : ∀ x, ‖σ x‖ ≤ ‖x‖ ^ p ^ e)
    (hσ0 : ∀ x, constantCoeff (σ x) = x ^ p ^ e)
    (hr : ∀ i, IsTate (σ ⟨s.coordinates i, hEL (s.coordinates_mem i)⟩))
    (hμ : ∀ i,
      let x : L := Subfield.inclusion hEL (s.markers i)
      reduceCoeff (σ x) = PowerSeries.C (residue x ^ p ^ e))
    (hbσ : ∀ i, ∃ f, PowerSeries.map (iterateFrobenius (ResidueRing L) p e) f =
      reduceCoeff (σ (b i))) :
      (∀ x, IsTate (σ x)) ∧
      ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ x, ‖σ x - C (x ^ p ^ e)‖ ≤ c * ‖x‖ ^ p ^ e := by
  let j := ContractiveHom.subtype L
  obtain ⟨τ, he⟩ := untwist e σ hσ
  change ∀ x, mapFrobenius p e (τ x) = map j (σ x) at he
  have hc (x) : constantCoeff (τ x) = x := by
    apply iterateFrobenius_inj Z p e
    rw [iterateFrobenius_def, iterateFrobenius_def, ← constantCoeff_mapFrobenius,
      he, constantCoeff_map, hσ0, map_pow]
    rfl
  have hpow (x k) : coeff k (τ (x ^ p ^ e)) ∈ L := by
    rw [map_pow, coeff_pow_prime_pow]
    split
    · rw [← coeff_mapFrobenius, he, coeff_map]
      exact (coeff _ (σ x)).property
    · exact L.zero_mem
  have ht (x) : IsTate (τ x) ↔ IsTate (σ x) := by
    rw [← isTate_mapFrobenius_iff p e, he, isTate_map_iff j.isometry]

  -- Untwist residual conditions.
  have reduction (x) (hx : ‖x‖ ≤ 1) (f : PowerSeries (ResidueRing L))
      (hf : PowerSeries.map (iterateFrobenius (ResidueRing L) p e) f = reduceCoeff (σ x)) :
      reduceCoeff (τ x) = PowerSeries.map (ResidueRing.map j) f := by
    apply PowerSeries.map_injective _ (iterateFrobenius_inj _ p e)
    rw [← reduceCoeff_mapFrobenius p e ((τ.norm_le x).trans hx), he,
      reduceCoeff_map _ ((hσ x).trans (pow_le_one₀ (norm_nonneg _) hx)), ← hf]
    ext
    simp [iterateFrobenius_def]
  have hμτ (i) :
      reduceCoeff (τ (Subfield.inclusion hEL (s.markers i))) =
        PowerSeries.C (residue (s.marker i)) := by
    let x := Subfield.inclusion hEL (s.markers i)
    have hx : ‖x‖ ≤ 1 := (s.markers i).norm_le
    change reduceCoeff (τ x) = PowerSeries.C (residue (j x))
    rw [reduction x hx (PowerSeries.C (residue x)), PowerSeries.map_C, residue_map j hx]
    rw [PowerSeries.map_C, iterateFrobenius_def]
    exact (hμ i).symm
  have hbτ (i k) : ∃ y : L, ‖(y : Z) - coeff k (τ (b i))‖ < 1 := by
    obtain ⟨f, hf⟩ := hbσ i
    obtain ⟨y, hy, hy'⟩ := exists_residue (PowerSeries.coeff k f)
    have hτ := (τ.norm_le _).trans (hb.unit i).le
    refine ⟨y, (residue_eq_residue ((j.norm_le _).trans hy)
      ((norm_coeff_le ..).trans hτ)).mp ?_⟩
    rw [← coeff_reduceCoeff hτ, reduction _ (hb.unit i).le f hf, PowerSeries.coeff_map,
      residue_map j hy, hy']

  obtain ⟨hT, hd⟩ := dist_lt_one_of_descent s hEL hLΩ hb τ hc hbτ
    (fun i => (ht _).mpr (hr i)) hμτ e hpow
  obtain ⟨c, hc, hc'⟩ := exists_between hd
  have hc₀ := dist_nonneg.trans_lt hc
  refine ⟨fun x => (ht x).mp (hT x), c ^ p ^ e, pow_pos hc₀ _,
    pow_lt_one₀ hc₀.le hc' (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), fun x => ?_⟩
  have hj : Isometry (map j) := MvBoundedSeries.isometry_map j.isometry
  rw [← (AddMonoidHomClass.isometry_iff_norm (map j)).mp hj, map_sub, ← he, map_C,
    map_pow, ← mapFrobenius_C, ← map_sub, norm_mapFrobenius, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((τ.norm_sub_le (C.comp j) x).trans
    (mul_le_mul_of_nonneg_right hc.le (norm_nonneg _))) _

end OAI.AlgebraicGeometry.Resolution.Arcs
