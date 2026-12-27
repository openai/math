module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BoundedArray.BoundedArray
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Round
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldArch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal
import Mathlib.Analysis.AbsoluteValue.Equivalence


namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BoundedArray

open IntermediateField IsDedekindDomain NumberField

local notation "Ω" => AlgebraicClosure ℚ

local instance : Algebra.IsAlgebraic ℚ Ω := AlgebraicClosure.isAlgebraic ℚ

variable {K : Type} [Field K] [NumberField K] {J : Type} [Fintype J]

section

omit [NumberField K] in
lemma extend {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
    (ι : K →+* Ω) (σ : K →+* F) :
    ∃ τ : Ω →ₐ[ℚ] F, ∀ x, τ (ι x) = σ x := by
  let : CharZero K := ι.charZero
  let := ι.toAlgebra
  let := σ.toAlgebra
  have : Algebra.IsAlgebraic K Ω := .tower_top (K := ℚ) K
  let τ : Ω →ₐ[K] F := IsAlgClosed.lift
  exact ⟨τ.restrictScalars ℚ, fun x ↦ τ.commutes x⟩

lemma finiteEmb (v : HeightOneSpectrum (𝓞 K)) (ι : K →+* Ω) :
    ∃ (p : Nat.Primes) (σ : Ω →ₐ[ℚ] ℂ_[p]),
      ∀ x : K, ‖σ (ι x)‖ ≤ 1 ↔ v.valuation K x ≤ 1 := by
  let := Places.canonical K
  obtain ⟨w, rfl⟩ := FPlace.equivPrime.surjective v
  let i : w.Completion →ₐ[ℚ_[w.p]] ℂ_[w.p] := IsAlgClosed.lift
  obtain ⟨σ, h⟩ := extend ι (i.toRingHom.comp (algebraMap K w.Completion))
  refine ⟨w.p, σ, fun x ↦ ?_⟩
  rw [h]
  change ‖i _‖ ≤ 1 ↔ _
  rw [norm_algHom_of_finite]
  exact w.norm_le_one_iff x

/-- Fixed denominator Bézout at once from all finite places. -/
lemma finiteSpan (ι : K →+* Ω) (x : J → K) (z : K)
    (h : ∀ (p : Nat.Primes) (σ : Ω →ₐ[ℚ] ℂ_[p]), ∃ j, ‖σ (ι z)‖ ≤ ‖σ (ι (x j))‖) :
    ∃ y : J → K, (∀ j, IsIntegral ℤ (y j)) ∧ ∑ j, x j * y j = z := by
  let M := Submodule.span (𝓞 K) (Set.range x)
  suffices z ∈ M by
    obtain ⟨y, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp this
    exact ⟨_, fun j ↦ (y j).property, Finset.sum_congr rfl fun j _ ↦ mul_comm _ _⟩
  by_cases hz : z = 0
  · simp [hz]
  refine M.mem_of_span_top_of_smul_mem {s | s • z ∈ M} ?_ z fun s ↦ s.property
  by_contra hs
  obtain ⟨m, hm, hm'⟩ := Ideal.exists_le_maximal _ hs
  let v : HeightOneSpectrum (𝓞 K) :=
    ⟨m, hm.isPrime, (m.bot_lt_of_maximal (RingOfIntegers.not_isField K)).ne'⟩
  obtain ⟨p, σ, hv⟩ := finiteEmb v ι
  obtain ⟨j, hj⟩ := h p σ
  have hpos : 0 < ‖σ (ι (x j))‖ := lt_of_lt_of_le (by simpa) hj
  have hne : x j ≠ 0 := by simpa using hpos
  obtain ⟨n, s, he⟩ := v.exists_primeCompl_mul_eq_of_integer (z / x j)
    (by rwa [← hv, map_div₀, map_div₀, norm_div, div_le_one hpos])
  apply (show ↑s ∉ m from s.property)
  refine hm' (Ideal.subset_span ?_)
  change s.val • z ∈ M
  have he' : s.val • z = n • x j := by
    rw [Algebra.smul_def, Algebra.smul_def, ← he]
    field_simp
  rw [he']
  exact M.smul_mem _ (Submodule.subset_span (Set.mem_range_self _))

lemma integralNorm {F : Type} [NormedField F] [IsUltrametricDist F] [Algebra ℚ F]
    (σ : Ω →ₐ[ℚ] F) {x} (hx : IsIntegral ℤ (x : Ω)) : ‖σ x‖ ≤ 1 :=
  norm_le_one_of_integral_int (hx.map σ)

lemma integralCrit (x : Ω) : IsIntegral ℤ x ↔
    ∀ (p : ℕ) [Fact p.Prime] (σ : Ω →ₐ[ℚ] ℂ_[p]), ‖σ x‖ ≤ 1 := by
  refine ⟨fun hx _ _ σ ↦ integralNorm σ hx, fun h ↦ ?_⟩
  have := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ) x)
  have : NumberField ℚ⟮x⟯ := ⟨⟩
  let ι := ℚ⟮x⟯.val
  let z := AdjoinSimple.gen ℚ x
  obtain ⟨y, hy, he⟩ := finiteSpan ι.toRingHom (fun _ : Unit ↦ 1) z (fun p σ ↦ ⟨(), by
    simp only [map_one, norm_one]
    exact h p σ⟩)
  let := Ring.toIntAlgebra ↥ℚ⟮x⟯
  have hz : IsIntegral ℤ z := by
    rw [← he]
    simpa using hy ()
  exact hz.map ι

end

noncomputable section
variable {R : Type} [Field R]

def correct (x y : J → R) (w : J → J → R) (j : J) : R :=
  y j + ∑ k, x k * (w j k - w k j)

lemma dot_correct (x y : J → R) (w : J → J → R) :
    ∑ j, x j * correct x y w j = ∑ j, x j * y j := by
  simp only [correct, mul_add, Finset.mul_sum, ← mul_assoc, mul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [add_eq_left, sub_eq_zero, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm (x j)]

lemma correct_to {x y z : J → R}
    (hy : ∑ j, x j * y j = 1) (hz : ∑ j, x j * z j = 1) (j : J) :
    correct x y (fun j k ↦ z j * y k) j = z j := by
  have h (k : J) :
      x k * (z j * y k - z k * y j) = z j * (x k * y k) - (x k * z k) * y j := by ring
  simp [correct, h, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hy, hz]

lemma map_correct {S : Type} [Field S] (φ : R →+* S)
    (x y : J → R) (w : J → J → R) (j : J) :
    φ (correct x y w j) = correct (φ ∘ x) (φ ∘ y) (fun j k ↦ φ (w j k)) j := by
  simp [correct]

lemma correct_norm {x y : J → ℂ} {w v : J → J → ℂ} {H D : ℝ}
    (hx : ∀ j, ‖x j‖ ≤ H) (hv : ∀ j, ‖correct x y v j‖ ≤ D)
    (hw : ∀ j k, ‖w j k - v j k‖ ≤ 3) (j : J) :
    ‖correct x y w j‖ ≤ D + Fintype.card J * (H * 6) := by
  have h :
      ‖correct x y w j - correct x y v j‖ ≤ Fintype.card J * (H * 6) := by
    rw [correct, correct, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    apply (norm_sum_le ..).trans
    apply (Finset.sum_le_sum (g := fun _ ↦ H * 6) (fun k _ ↦ ?_)).trans (by simp)
    rw [← mul_sub, norm_mul, sub_sub_sub_comm]
    have h6 : ‖(w j k - v j k) - (w k j - v k j)‖ ≤ 6 :=
      (norm_sub_le ..).trans ((add_le_add (hw j k) (hw k j)).trans (by norm_num))
    exact mul_le_mul (hx k) h6 (norm_nonneg _) ((norm_nonneg _).trans (hx k))
  linarith [hv j, norm_sub_norm_le (correct x y w j) (correct x y v j)]

end

/-- Approximate arbitrary archimedean
targets by a common algebraic integer. -/
lemma approx (ι : K →+* Ω) (a : InfinitePlace K → K) :
    ∃ z, IsIntegral ℤ z ∧ ∀ σ : Ω →+* ℂ,
      ‖σ z - σ (ι (a (.mk (σ.comp ι))))‖ ≤ 3 := by
  obtain ⟨b, hb⟩ := (Metric.denseRange_iff.mp (InfinitePlace.denseRange_algebraMap_pi K))
    (fun v ↦ algebraMap K _ (a v)) 1 zero_lt_one
  obtain ⟨z, hz, hz'⟩ := round_algInt (ι b)
  refine ⟨z, hz, fun σ ↦ ?_⟩
  let v := InfinitePlace.mk (σ.comp ι)
  have ha : ‖σ (ι (a v)) - σ (ι b)‖ ≤ 1 := by
    rw [← map_sub, ← map_sub]
    have h := (dist_pi_lt_iff zero_lt_one).mp hb v
    rw [dist_eq_norm] at h
    exact h.le
  rw [norm_sub_rev]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (σ (ι b)) _).trans
    ((add_le_add ha (hz' σ)).trans (by norm_num))

omit [NumberField K] in
lemma archRep (x : J → K) (v : InfinitePlace K) {c : ℝ}
    (hc : 0 < c) (hx : ∃ j, c ≤ v (x j)) :
    ∃ z : J → K, ∑ j, x j * z j = 1 ∧ ∀ j, v (z j) ≤ c⁻¹ := by
  classical
  obtain ⟨j, hj⟩ := hx
  have hne : x j ≠ 0 := fun h ↦ by rw [h, map_zero] at hj; linarith
  refine ⟨fun k ↦ if j = k then (x j)⁻¹ else 0, by simp [hne], fun k ↦ ?_⟩
  beta_reduce
  split
  · rw [map_inv₀]
    exact inv_anti₀ hc hj
  · rw [map_zero]; positivity

def CanCorrect (x : J → Ω) (d : ℤ) (C : ℝ) : Prop :=
  ∃ (y : J → Ω) (w : J → J → Ω), (∀ j, IsIntegral ℤ (d * y j)) ∧
    (∀ j k, IsIntegral ℤ (w j k)) ∧ ∑ j, x j * y j = 1 ∧
    ∀ (σ : Ω →ₐ[ℚ] ℂ) j, ‖σ (correct x y w j)‖ ≤ C

lemma canCorrect_aux (ι : K →ₐ[ℚ] Ω) (x : J → K) {H c : ℝ} {d : ℤ}
    (hH : ∀ (σ : Ω →ₐ[ℚ] ℂ) j, ‖σ (ι (x j))‖ ≤ H)
    (hc : 0 < c)
    (hx : ∀ σ : Ω →ₐ[ℚ] ℂ, ∃ j, c ≤ ‖σ (ι (x j))‖)
    (hd : d ≠ 0)
    (hp : ∀ (p : Nat.Primes) (σ : Ω →ₐ[ℚ] ℂ_[p]), ∃ j, ‖(d : ℂ_[p])‖ ≤ ‖σ (ι (x j))‖) :
    CanCorrect (ι ∘ x) d (c⁻¹ + Fintype.card J * (H * 6)) := by
  obtain ⟨y', hi, he⟩ := finiteSpan ι.toRingHom x d (fun p σ ↦ by simpa using hp p σ)
  let y (j : J) := y' j / d
  have hdK : (d : K) ≠ 0 := by exact_mod_cast hd
  have hy : ∑ j, x j * y j = 1 := by
    simp only [y, ← mul_div_assoc, ← Finset.sum_div, he, div_self hdK]
  have harch (v : InfinitePlace K) : ∃ j, c ≤ v (x j) := by
    obtain ⟨σ, h⟩ := extend ι.toRingHom v.embedding
    obtain ⟨j, hj⟩ := hx σ
    exact ⟨j, by rw [← v.norm_embedding_eq, ← h]; exact hj⟩
  choose z hzx hz using fun v ↦ archRep x v hc (harch v)
  choose w hwi hw using fun j k ↦ approx ι.toRingHom (fun v ↦ z v j * y k)
  refine ⟨ι ∘ y, w, fun j ↦ ?_, hwi, ?_, fun σ j ↦ ?_⟩
  · rw [Function.comp_apply, ← map_intCast ι, ← map_mul, show (d : K) * y j = y' j from
      mul_div_cancel₀ _ hdK]
    exact (hi j).map ι
  · simpa using congrArg ι hy
  · let τ := σ.toRingHom.comp ι.toRingHom
    let v := InfinitePlace.mk τ
    change ‖σ.toRingHom _‖ ≤ _
    rw [map_correct σ.toRingHom]
    refine correct_norm (v := fun j k ↦ τ (z v j * y k)) (hH σ) (fun j ↦ ?_)
      (fun j k ↦ hw j k σ.toRingHom) j
    have h := congrArg τ (correct_to hy (hzx v) j)
    rw [map_correct] at h
    change ‖correct (τ ∘ x) (τ ∘ y) _ j‖ ≤ _
    rw [h]
    exact hz v j

lemma canCorrect (x : J → Ω) {H c : ℝ} {d : ℤ}
    (hH : ∀ (σ : Ω →ₐ[ℚ] ℂ) j, ‖σ (x j)‖ ≤ H)
    (hc : 0 < c)
    (hx : ∀ σ : Ω →ₐ[ℚ] ℂ, ∃ j, c ≤ ‖σ (x j)‖)
    (hd : d ≠ 0)
    (hp : ∀ (p : Nat.Primes) (σ : Ω →ₐ[ℚ] ℂ_[p]), ∃ j, ‖(d : ℂ_[p])‖ ≤ ‖σ (x j)‖) :
    CanCorrect x d (c⁻¹ + Fintype.card J * (H * 6)) := by
  let L := adjoin ℚ (Set.range x)
  have : FiniteDimensional ℚ L :=
    finiteDimensional_adjoin (fun z _ ↦ Algebra.IsIntegral.isIntegral z)
  have : NumberField L := ⟨⟩
  exact canCorrect_aux L.val (fun j ↦ ⟨x j, subset_adjoin ℚ _ (Set.mem_range_self j)⟩)
    hH hc hx hd hp

variable {I : Type}

/-- A common denominator for a tuple of bounded arrays. -/
lemma common_den (x : J → I → Ω) (hx : ∀ j, IsBounded (x j)) :
    ∃ D : ℤ, D ≠ 0 ∧ ∀ j i, IsIntegral ℤ (D * x j i) := by
  choose d hd hi using fun j ↦ (hx j).2
  refine ⟨∏ j, d j, Finset.prod_ne_zero_iff.mpr (fun j _ ↦ hd j), fun j i ↦ ?_⟩
  obtain ⟨e, he⟩ := Finset.dvd_prod_of_mem d (Finset.mem_univ j)
  rw [he, mul_comm (d j), Int.cast_mul, mul_assoc]
  exact (isIntegral_intCast (R := ℤ) _).mul (hi j i)

lemma bezout_aux (x : J → I → Ω) (hx : ∀ j, IsBounded (x j)) (ha : Away x) :
    ∃ y : J → I → Ω, (∀ j, IsBounded (y j)) ∧ ∀ i, ∑ j, x j i * y j i = 1 := by
  obtain ⟨D, hD, hix⟩ := common_den x hx
  choose H' _ hH' using fun j ↦ (hx j).1
  obtain ⟨H, hH⟩ := (Set.finite_range H').bddAbove
  obtain ⟨⟨c, hc, harch⟩, d, hd, hp⟩ := ha
  let C := c⁻¹ + Fintype.card J * (H * 6)
  let z := fun i j ↦ x j i
  have h (i : I) : CanCorrect (z i) d C :=
    canCorrect _ (fun σ j ↦ (hH' j i σ).trans (hH (Set.mem_range_self j))) hc
      (harch i) hd (fun p ↦ hp p i)
  unfold CanCorrect at h
  choose y w hy hw he hb using h
  refine ⟨fun j i ↦ correct (z i) (y i) (w i) j, fun j ↦ ?_,
    fun i ↦ (dot_correct (z i) (y i) (w i)).trans (he i)⟩
  refine ⟨⟨max 0 C, le_max_left _ _, fun i σ ↦ (hb i σ j).trans (le_max_right _ _)⟩,
    D * d, mul_ne_zero hD hd, fun i ↦ ?_⟩
  beta_reduce
  rw [correct, Int.cast_mul, mul_add, mul_assoc]
  apply IsIntegral.add ((isIntegral_intCast (R := ℤ) D).mul (hy i j))
  rw [mul_comm (D : Ω), mul_assoc, Finset.mul_sum (a := (D : Ω))]
  refine (isIntegral_intCast (R := ℤ) d).mul (.sum _ (fun k _ ↦ ?_))
  rw [← mul_assoc]
  exact (hix k i).mul ((hw i j k).sub (hw i k j))

public theorem factsProof : Facts where
  integral_iff := integralCrit
  bezout {I J} _ x h := by
    obtain ⟨y, hy, he⟩ := bezout_aux (fun j ↦ (x j).1) (fun j ↦ (x j).2) h
    refine ⟨fun j ↦ ⟨y j, hy j⟩, Subtype.ext (funext (fun i ↦ ?_))⟩
    simpa using he i

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BoundedArray
