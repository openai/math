module

public import OAI.AlgebraicGeometry.Resolution.Arcs.AdditiveRelations
public import OAI.AlgebraicGeometry.Resolution.Arcs.Decimation
public import OAI.AlgebraicGeometry.Resolution.Arcs.WoundReduction
public import OAI.Analysis.Nonarchimedean.BoundedSeries.FractionField
public import OAI.Analysis.Nonarchimedean.SphericalCompleteness
public import OAI.LinearAlgebra.Unitriangular.CoefficientReduction
public import OAI.LinearAlgebra.Unitriangular.Superdiagonal
public import OAI.RingTheory.AdditiveSubstitution.Integral
public import OAI.RingTheory.AdditiveSubstitution.Reduction
public import OAI.RingTheory.Frobenius.OrthonormalBasis
public import OAI.RingTheory.PowerSeries.PolynomialReduction
import OAI.AlgebraicGeometry.Resolution.Arcs.AlgebraicFrames
import OAI.RingTheory.Frobenius.NormedLift

/-!
# Factoring a frame under an arc with trivial reduction

Let `g` be a unitriangular frame taking a tuple `l` to wound reduction. Suppose
`τ` translates the p-generators, has trivial reduction and sends `l` to polynomials.
Then `exists_frame_factorization` factors `τ g` into an integral matrix and a
matrix polynomial after an additive substitution.

The proof works up the superdiagonals. Algebraic descent in the completed
fraction field of bounded series gives an approximate additive relation for
each new entry of the quotient. Comparing two shifts controls the reduction
after rescaling. Thus a polynomial in an extended substitution ring approximates
the entry to within one. The same comparison proves that the translation ratio
of the final reduced quotient is polynomial.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Resolution.Arcs

open OAI.LinearAlgebra OAI.RingTheory OAI.RingTheory.Frobenius
open OAI.Analysis.Nonarchimedean BoundedSeries Decimation

universe u

/-! ## Algebraic descent on the next superdiagonal -/

section Descent

variable {p n : ℕ} {D : Type u} [NormedField D] [IsUltrametricDist D]

lemma algebraic_of_mem_polynomialSubring [Fact p.Prime] [CharP D p]
    (A : AdditiveSubstitution.Integral p D)
    {M : Type u} [Field M] (f : BoundedSeries D →+* M)
    {H : Subfield M} (hc : ∀ a, f (C a) ∈ H) (hx : f X ∈ H) :
    Set.MapsTo f A.polynomialSubring (Subalgebra.algebraicClosure H M) := by
  let S := Subalgebra.algebraicClosure H M
  have sub {x : M} (h : x ∈ H) : x ∈ S := S.algebraMap_mem ⟨x, h⟩
  change A.polynomialSubring ≤ S.toSubring.comap f
  refine A.polynomialSubring_le (fun a => sub (hc a)) (sub hx) ?_
  suffices IsAlgebraic H (f A.coordinate) from (Subalgebra.mem_algebraicClosure H M).mpr this
  let r := (f.comp C.toRingHom).codRestrict H hc
  let b : H := ⟨f (X ^ (p ^ A.twist)), by rw [map_pow]; exact H.pow_mem hx _⟩
  refine ⟨A.cover.map r - Polynomial.C b, ?_, ?_⟩
  · rw [sub_ne_zero]
    intro he
    have h : r (A.cover.coeff 1) = 0 := by rw [← Polynomial.coeff_map, he]; simp
    exact A.linear_ne_zero (r.injective (h.trans (map_zero r).symm))
  · rw [map_sub, Polynomial.aeval_C, sub_eq_zero, Polynomial.aeval_def, Polynomial.eval₂_map]
    change A.cover.eval₂ (f.comp C.toRingHom) (f A.coordinate) = f (X ^ (p ^ A.twist))
    rw [← Polynomial.hom_eval₂, A.eval₂_coordinate_cover]

lemma norm_div_sub_le_one_of_integralThrough {M : Type u} [NormedField M] [IsUltrametricDist M]
    {g g' h : Unitriangular n M} (hg : ‖g' / g‖ ≤ 1)
    {i j : Fin n} (hlow : (g / h).IntegralThrough (j.val - i.val)) :
    ‖(g / h) i j - (g' / h) i j‖ ≤ 1 := by
  have h := (Unitriangular.integralThrough_of_norm_le_one hg _).norm_mul_sub hlow rfl
  rw [div_mul_div_cancel, sub_right_comm] at h
  rw [norm_sub_rev]
  simpa only [sub_add_cancel] using Ultrametric.add h (Unitriangular.norm_le_one_iff.mp hg i j)

variable [Fact p.Prime] [CharP D p]
  [SphericallyComplete D] [AllRadii D] [Infinite (ResidueRing D)]
  {ι σ : Type} [Fintype ι] [Finite σ]

/-- If the lower superdiagonals of the frame quotient are integral, each entry
on the next superdiagonal satisfies an approximate additive relation. -/
theorem approximateAdditiveRelation_of_integralThrough
    {x : σ → D} (hx : IsOrthonormalPBasis p x)
    (τ : D →+*₁ BoundedSeries D) (hb : ∀ a, constantCoeff (τ a) = a)
    {U : FrameAction.{u} n ι} {l : ι → D} (hl : ∀ i, (τ (l i)).IsPolynomial)
    {g : Unitriangular n D} (hg : U.WoundReduction (U.act g l))
    (A : AdditiveSubstitution.Integral p D) (h : Unitriangular n (BoundedSeries D))
    (hh : h.EntriesIn A.polynomialSubring) (i j : Fin n)
    (hlow : (Unitriangular.map τ.toRingHom g / h).IntegralThrough (j.val - i.val)) :
    ApproximateAdditiveRelation p ((Unitriangular.map τ.toRingHom g / h) i j) := by
  obtain ⟨M, _, _, _, _, f, hf, hy, hτx⟩ := exists_complete_extension_with_pBasis hx τ hb
  let τ' := f.comp τ
  let g₀ := Unitriangular.map τ'.toRingHom g
  have good₀ : U.WoundReduction (U.act g₀ (τ' ∘ l)) := by
    change U.WoundReduction (U.act (Unitriangular.map τ'.toRingHom g) (τ'.toRingHom ∘ l))
    rw [← U.map_act]
    exact hg.map_of_orthonormalPBasis hx τ' hτx
  -- Field of rational functions.
  let c := f.comp C
  let y (k) := f (Option.elim' X (fun i => C (x i)) k)
  let H := Subfield.closure (Set.range c ∪ Set.range y)
  have hc (a) : f (C a) ∈ H := Subfield.subset_closure (Or.inl ⟨a, rfl⟩)
  have hX : f X ∈ H := Subfield.subset_closure (Or.inr ⟨none, rfl⟩)
  have hl' (i) : τ' (l i) ∈ H :=
    polynomialSubring_le (A := H.toSubring.comap f.toRingHom) hc hX (hl i)
  have hxy : Set.range (c ∘ x) ⊆ Set.range y := by
    rintro _ ⟨i, rfl⟩
    exact ⟨some i, rfl⟩
  -- Descend. g' is algebraic over H, close to g₀ up to left multiplication.
  obtain ⟨g', hd, ha⟩ :=
    exists_algebraic_frame c hx.pBasis.spanning hy hxy (H := H) rfl hl' good₀
  -- Apply the approximate relation lemma to the (i,j) discrepancy.
  let h₀ := Unitriangular.map f.toRingHom h
  refine approximateAdditiveRelation_of_algebraic f hf (H := H) ?_ (w := (g' / h₀) i j) ?_ ?_
  · refine Subfield.closure_le.mpr fun v hv => Subfield.subset_closure ?_
    rcases hv with ⟨a, rfl⟩ | ⟨_ | k, rfl⟩
    · exact ⟨⟨C a, isPolynomial_C a⟩, rfl⟩
    · exact ⟨⟨X, isPolynomial_X⟩, rfl⟩
    · exact ⟨⟨C (x k), isPolynomial_C _⟩, rfl⟩
  · have ha' : g'.EntriesIn (Subalgebra.algebraicClosure H M) :=
      fun i j => (Subalgebra.mem_algebraicClosure H M).mpr (ha i j)
    have hh' := hh.map f.toRingHom (algebraic_of_mem_polynomialSubring A f.toRingHom hc hX)
    exact (Subalgebra.mem_algebraicClosure H M).mp (ha'.div hh' i j)
  · have hlow' := hlow.map f.toRingHom (fun z hz => (hf z).trans_le hz)
    change ‖Unitriangular.map f.toRingHom (Unitriangular.map τ.toRingHom g / h) i j - _‖ ≤ 1
    rw [map_div] at hlow' ⊢
    exact norm_div_sub_le_one_of_integralThrough hd hlow'

end Descent

/-!
## Comparing two shifts into two-variable series

Fix an integral substitution `A`, writing `α` for its series endomorphism, `c` for
its substitution polynomial. We compare two maps into series in the outer
variable `X` and inner variable `Y`.

* `shiftVar` translates `X` to `X+Y` after applying `α`.
* `shiftCoeffs` maps the coefficients into the inner series ring using `τ`
  followed by `α` and maps `X` to `c(X)`.

They agree on the image of `τ`. After reduction of integral series, both
perform the substitution, and the first then translates.

Both maps send the polynomial subring of the substitution into `shiftRing`.
Integral elements there reduce to polynomials in `X` by the Frobenius
recursion and Artin–Rees argument of `PowerSeries.PolynomialReduction`.
-/

section Shifts

variable {K : Type*} [NormedField K] [IsUltrametricDist K]
  {p : ℕ} [Fact p.Prime] [CharP K p] (A : AdditiveSubstitution.Integral p K) (τ : K →+*₁ BoundedSeries K)

/-- Apply the twisted substitution and translate the resulting series in a new variable. -/
def shiftVar : BoundedSeries K →+* BoundedSeries (BoundedSeries K) :=
  translate.toRingHom.comp A.twistedMap

theorem norm_twistedMap_apply_le (x : K) :
    ‖(A.twistedMap.comp τ.toRingHom) x‖ ≤ ‖x‖ ^ p ^ A.twist := by
  rw [RingHom.comp_apply, A.norm_twistedMap]
  exact pow_le_pow_left₀ (norm_nonneg _) (τ.norm_le x) _

/-- Apply the motion to the coefficients and use the covering polynomial for `X`. -/
def shiftCoeffs : BoundedSeries K →+* BoundedSeries (BoundedSeries K) :=
  (reparam (map C (ofPolynomial A.cover))).toRingHom.comp (mapHolder _ (norm_twistedMap_apply_le A τ))

variable {f : BoundedSeries K}

theorem norm_shiftVar (hf : ‖f‖ ≤ 1) : ‖shiftVar A f‖ ≤ 1 :=
  (translate.norm_le _).trans (A.norm_twistedMap_le_one hf)

theorem norm_shiftCoeffs (hf : ‖f‖ ≤ 1) : ‖shiftCoeffs A τ f‖ ≤ 1 :=
  ((reparam _).norm_le _).trans (norm_mapHolder_le_one _ _ hf)

theorem reduceCoeff₂_shiftVar (hf : ‖f‖ ≤ 1) :
    reduceCoeff₂ (shiftVar A f) = PowerSeries.translate (reduceCoeff (A.twistedMap f)) :=
  reduceCoeff₂_translate (A.norm_twistedMap_le_one hf)

theorem shiftVar_C (x : K) : shiftVar A (C x) = C (C (x ^ p ^ A.twist)) := by simp [shiftVar]

theorem shiftCoeffs_C (x : K) : shiftCoeffs A τ (C x) = C (A.twistedMap (τ x)) := by simp [shiftCoeffs]

omit [CharP K p] in
private theorem c_zero : constantCoeff (map C (ofPolynomial A.cover)) = 0 := by
  rw [constantCoeff_map, A.constantCoeff_cover, map_zero]

omit [Fact p.Prime] [CharP K p] in
private theorem norm_c : ‖map C (ofPolynomial A.cover)‖ ≤ 1 := ((map C).norm_le _).trans A.integral

theorem shiftCoeffs_X : shiftCoeffs A τ X = map C (ofPolynomial A.cover) := by
  simp [shiftCoeffs, reparam_X (c_zero A) (norm_c A), -map_ofPolynomial]

theorem reduceCoeff₂_shiftCoeffs (hg : HasTrivialReduction τ) (hf : ‖f‖ ≤ 1) :
    reduceCoeff₂ (shiftCoeffs A τ f) = PowerSeries.map PowerSeries.C (reduceCoeff (A.twistedMap f)) := by
  rw [← reduceCoeff₂_map_C (A.norm_twistedMap_le_one hf), A.twistedMap_apply,
    map_reparam C A.constantCoeff_cover A.integral]
  change reduceCoeff₂ (reparam _ (mapHolder _ (norm_twistedMap_apply_le A τ) f)) = _
  have h1 := norm_mapHolder_le_one _ (norm_twistedMap_apply_le A τ) hf
  have h2 := ((map C).norm_le _).trans (norm_mapFrobenius_le_one p A.twist hf)
  rw [reduceCoeff₂_reparam (c_zero A) (norm_c A) h1, reduceCoeff₂_reparam (c_zero A) (norm_c A) h2]
  apply congrArg (PowerSeries.reparam _)
  ext i : 1
  rw [coeff_reduceCoeff₂ h1, coeff_reduceCoeff₂ h2, coeff_mapHolder, coeff_map, coeff_mapFrobenius,
    ← A.twistedMap_C, RingHom.comp_apply, A.reduceCoeff_twistedMap, A.reduceCoeff_twistedMap,
    reduceCoeff_C]
  exact congrArg A.reduction.twistedMap (hg _ ((norm_coeff_le f i).trans hf))

theorem translate_additive {P : Polynomial K} (hP : IsAdditivePolynomial p P) :
    translate (ofPolynomial P) = map C (ofPolynomial P) + C (ofPolynomial P) := by
  refine hP.induction ?_ ?_ ?_
  · simp
  · intro _ _ h h'; simp only [map_add, h, h']; exact add_add_add_comm ..
  · intro a i
    simp only [map_mul, ofPolynomial_C, map_pow, ofPolynomial_X, translate_C, translate_X,
      add_pow_char_pow, map_C, map_X, mul_add]

/-- The two shifts agree on the image of a motion translating p-generators. -/
theorem shiftVar_eq_shiftCoeffs {κ : Type} [Finite κ] {y : κ → K} (hy : IsPSpanning p y)
    (hb : ∀ a, constantCoeff (τ a) = a)
    (hshift : ∀ i, ∃ c : K, τ c = C c ∧ τ (y i) = C (y i) + C c * X) :
    ∀ a, shiftVar A (τ a) = shiftCoeffs A τ (τ a) := by
  suffices (shiftVar A).comp τ.toRingHom = (shiftCoeffs A τ).comp τ.toRingHom from DFunLike.congr_fun this
  apply hy.boundedSeries_ext'
  · intro a; simp [shiftVar, shiftCoeffs, hb]
  intro i
  obtain ⟨c, hc, hi⟩ := hshift i
  change shiftVar A (τ (y i)) = shiftCoeffs A τ (τ (y i))
  have hx : shiftVar A X = map C (ofPolynomial A.cover) + C (ofPolynomial A.cover) := by
    simpa [shiftVar] using translate_additive A.isAdditive
  rw [hi, map_add, map_mul, map_add, map_mul, shiftVar_C, shiftVar_C, hx,
    shiftCoeffs_C, shiftCoeffs_C, shiftCoeffs_X, hc, hi, map_add,
      map_mul, A.twistedMap_X, A.twistedMap_C, A.twistedMap_C,
    map_add, map_mul, mul_add]
  abel

/-! ### The common subring -/

/-- Subring generated by the outer polynomials and the shifted substitution coordinate. -/
def shiftRing : Subring (BoundedSeries (BoundedSeries K)) :=
  Subring.closure (insert (shiftCoeffs A τ A.coordinate) {f | IsPolynomial f})

theorem polynomial_mem_shiftRing {z : BoundedSeries (BoundedSeries K)}
    (h : IsPolynomial z) : z ∈ shiftRing A τ :=
  Subring.subset_closure (Set.mem_insert_of_mem _ h)

theorem shiftVar_mem_shiftRing (h : f ∈ A.polynomialSubring) : shiftVar A f ∈ shiftRing A τ :=
  polynomial_mem_shiftRing _ _ (IsPolynomial.translate h)

theorem shiftCoeffs_mem_shiftRing (h : f ∈ A.polynomialSubring) : shiftCoeffs A τ f ∈ shiftRing A τ := by
  apply A.polynomialSubring_le (S := (shiftRing A τ).comap (shiftCoeffs A τ)) _ _ _ h
  · intro x
    rw [Subring.mem_comap, shiftCoeffs_C]
    exact polynomial_mem_shiftRing _ _ (isPolynomial_C _)
  · rw [Subring.mem_comap, shiftCoeffs_X]
    exact polynomial_mem_shiftRing _ _ ((isPolynomial_ofPolynomial _).map C)
  · exact Subring.subset_closure (Set.mem_insert _ _)

private def reduction_hom : UnitBall.subring (BoundedSeries K) →+* PowerSeries (ResidueRing K) where
  toFun x := reduceCoeff x
  map_one' := reduceCoeff_one
  map_zero' := reduceCoeff_zero
  map_add' x y := reduceCoeff_add x.property y.property
  map_mul' x y := reduceCoeff_mul x.property y.property

private theorem tail_iff {z : BoundedSeries (BoundedSeries K)} (hz : ‖z‖ ≤ 1) :
    toPowerSeries z ∈ PowerSeries.polynomialMod (UnitBall.subring _) (RingHom.ker reduction_hom) ↔
      PowerSeries.IsPolynomial (reduceCoeff₂ z) := by
  simp only [PowerSeries.mem_polynomialMod, coeff_toPowerSeries, RingHom.mem_ker,
    PowerSeries.isPolynomial_iff_eventually, coeff_reduceCoeff₂ hz]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨fun i => (norm_coeff_le _ i).trans hz, h⟩⟩

private theorem recursion :
    let y := toPowerSeries (shiftCoeffs A τ A.coordinate)
    PowerSeries.GeneratedOver (UnitBall.subring _) (y ^ p) y := by
  intro y T hx hc hy
  apply A.coordinate_p_induction (T.comap (toPowerSeries.comp (shiftCoeffs A τ)))
  · rw [Subring.mem_comap, RingHom.comp_apply, shiftCoeffs_X]
    let F := toPowerSeries.comp (map (R := K) C).toRingHom
    change F (ofPolynomial A.cover) ∈ T
    rw [hom_ofPolynomial, Polynomial.eval₂_eq_sum_range]
    apply sum_mem
    intro i _
    apply mul_mem
    · have h : C (A.cover.coeff i) ∈ UnitBall.subring _ :=
        (C.norm_le _).trans (A.norm_coeff_le_one _)
      simpa [F] using hc _ h
    · exact pow_mem (by simpa [F]) _
  · intro a ha
    rw [Subring.mem_comap, RingHom.comp_apply, shiftCoeffs_C, toPowerSeries_C]
    exact hc _ (A.norm_twistedMap_le_one ((τ.norm_le _).trans ha))
  · rw [Subring.mem_comap, map_pow]; exact hy

variable [AllRadii K]

/-- Reduction in both variables sends integral elements of the common subring to
polynomials in the outer variable. -/
theorem polynomialReduction_of_mem_shiftRing
    (hg : HasTrivialReduction τ) {z : BoundedSeries (BoundedSeries K)}
    (hm : z ∈ shiftRing A τ) (hz : ‖z‖ ≤ 1) : PowerSeries.IsPolynomial (reduceCoeff₂ z) := by
  rw [← tail_iff hz]
  have := NoZeroDivisors.to_isDomain (BoundedSeries K)
  refine PowerSeries.mem_polynomialMod_of_generatedOver p ?_ ?_ (recursion A τ) ?_
    (fun i => (norm_coeff_le z i).trans hz)
  · -- Clear a scalar denominator.
    intro b
    obtain ⟨a, ha⟩ : ∃ a : K, ‖a‖ = (max 1 ‖b‖)⁻¹ :=
      AllRadii.exists_norm_eq _ (by positivity)
    have hc := (norm_C a).trans ha
    refine ⟨C a, UnitBall.mem_subring.mpr ?_, norm_pos_iff.mp ?_, UnitBall.mem_subring.mpr ?_⟩
    · exact hc.trans_le (inv_le_one_of_one_le₀ (le_max_left ..))
    · rw [hc]; positivity
    · rw [norm_mul, hc, inv_mul_le_iff₀ (by positivity), mul_one]
      exact le_max_right ..
  · rw [tail_iff (norm_shiftCoeffs A τ A.norm_coordinate_le),
      reduceCoeff₂_shiftCoeffs A τ hg A.norm_coordinate_le, A.twistedMap_coordinate,
      reduceCoeff_pow norm_X_le, reduceCoeff_X, map_pow, PowerSeries.map_X]
    exact PowerSeries.isPolynomial_X.pow _
  · intro T hx hc hy
    suffices shiftRing A τ ≤ T.comap toPowerSeries from this hm
    apply Subring.closure_le.mpr
    rintro _ (rfl | hf)
    · exact hy
    · apply PowerSeries.polynomialSubring_le (fun a => hc a trivial) hx
      exact isPolynomial_toPowerSeries.mpr hf

/-! ### Comparing on matrices -/

variable {n : ℕ} {e : Unitriangular n (BoundedSeries K)}

/-- The ratio comparing the two maps on `e` is defined over the common subring. -/
def RatioOverShiftRing (e : Unitriangular n (BoundedSeries K)) : Prop :=
  ((Unitriangular.map (shiftCoeffs A τ) e)⁻¹ * Unitriangular.map (shiftVar A) e).EntriesIn (shiftRing A τ)

omit [AllRadii K] in
/-- Dividing a transported frame by a substitution-polynomial frame gives a
quotient whose two shifts differ by a matrix over the common subring. -/
theorem ratioOverShiftRing (ha : ∀ x, shiftVar A (τ x) = shiftCoeffs A τ (τ x)) (g : Unitriangular n K)
    {f : Unitriangular n (BoundedSeries K)} (hf : f.EntriesIn A.polynomialSubring) :
    RatioOverShiftRing A τ (Unitriangular.map τ.toRingHom g / f) := by
  let G := Unitriangular.map τ.toRingHom g
  have he : Unitriangular.map (shiftVar A) G = Unitriangular.map (shiftCoeffs A τ) G :=
    Unitriangular.ext fun i j => ha (g i j)
  rw [RatioOverShiftRing, map_div, map_div, he, div_eq_mul_inv, div_eq_mul_inv,
    mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
  exact (hf.map _ (fun _ => shiftCoeffs_mem_shiftRing A τ)).mul
    (hf.map _ (fun _ => shiftVar_mem_shiftRing A τ)).inv

/-- For an integral quotient, the reduced matrix has polynomial translation ratio
after applying the reduced substitution. -/
theorem polynomialTranslationRatio_of_norm_le_one (hg : HasTrivialReduction τ)
    (he : RatioOverShiftRing A τ e) (hle : ‖e‖ ≤ 1) :
    PolynomialTranslationRatio (Unitriangular.map A.reduction.twistedMap e.reduceCoeff) := by
  have hl := Unitriangular.integralThrough_of_norm_le_one hle n
  have hx := (hl.map _ (fun _ => norm_shiftVar A)).norm_le_one
  have hs := hl.map _ (fun _ => norm_shiftCoeffs A τ)
  have hsi := hs.inv.norm_le_one
  let e' := Unitriangular.map A.reduction.twistedMap e.reduceCoeff
  have eξ : (Unitriangular.map (shiftVar A) e).reduceCoeff₂ = Unitriangular.map PowerSeries.translate e' :=
    Unitriangular.ext fun i j => (reduceCoeff₂_shiftVar A (Unitriangular.norm_le_one_iff.mp hle i j)).trans
      (congrArg PowerSeries.translate (A.reduceCoeff_twistedMap _))
  have eσ : (Unitriangular.map (shiftCoeffs A τ) e).reduceCoeff₂ =
      Unitriangular.map (PowerSeries.map PowerSeries.C) e' :=
    Unitriangular.ext fun i j => (reduceCoeff₂_shiftCoeffs A τ hg
      (Unitriangular.norm_le_one_iff.mp hle i j)).trans
      (congrArg (PowerSeries.map PowerSeries.C) (A.reduceCoeff_twistedMap _))
  intro i j
  rw [← eσ, ← eξ, ← Unitriangular.reduceCoeff₂_inv hs.norm_le_one,
    ← Unitriangular.reduceCoeff₂_mul hsi hx, Unitriangular.reduceCoeff₂_apply]
  exact polynomialReduction_of_mem_shiftRing A τ hg (he i j) (Unitriangular.norm_le_one_iff.mp
    ((Unitriangular.norm_mul_le_max ..).trans (max_le hsi hx)) i j)

/-- Integrality on the lower superdiagonals gives sparse rescalings on the next one.
After multiplying an entry by a scalar of norm less than one, the difference
of its two shifts lies in the common subring up to an error of norm less than one. -/
theorem sparseRescaling_of_integralThrough (hg : HasTrivialReduction τ) (he : RatioOverShiftRing A τ e)
    {i j : Fin n} (hl : e.IntegralThrough (j.val - i.val)) :
    SparseRescaling A τ (e i j) := by
  let H := (Unitriangular.map (shiftCoeffs A τ) e)⁻¹ * Unitriangular.map (shiftVar A) e
  have hs := hl.map _ (fun _ => norm_shiftCoeffs A τ)
  have hH := hs.inv.mul (hl.map _ (fun _ => norm_shiftVar A))
  have herr : ‖shiftVar A (e i j) - shiftCoeffs A τ (e i j) - H i j‖ ≤ 1 := by
    have := hs.norm_mul_sub (i := i) (j := j) hH rfl
    rw [mul_inv_cancel_left] at this
    exact this
  intro a ha hfix d hd hle
  rw [PolynomialTranslationDifference, ← reduceCoeff₂_shiftCoeffs A τ hg hle,
    ← reduceCoeff₂_shiftVar A hle,
    ← reduceCoeff₂_sub (norm_shiftVar A hle) (norm_shiftCoeffs A τ hle)]
  let v := C a * e i j - d
  let Δ := shiftVar A v - shiftCoeffs A τ v
  let b := C (C (a ^ p ^ A.twist))
  let w := b * H i j - (shiftVar A d - shiftCoeffs A τ d)
  have hw : w ∈ shiftRing A τ :=
    sub_mem (mul_mem (polynomial_mem_shiftRing _ _ (isPolynomial_C _)) (he i j))
      (sub_mem (shiftVar_mem_shiftRing _ _ hd) (shiftCoeffs_mem_shiftRing _ _ hd))
  have hΔ : ‖Δ‖ ≤ 1 := Ultrametric.sub (norm_shiftVar A hle) (norm_shiftCoeffs A τ hle)
  have hlt : ‖Δ - w‖ < 1 := by
    have E : Δ - w = b * (shiftVar A (e i j) - shiftCoeffs A τ (e i j) - H i j) := by
      unfold Δ v w b
      rw [map_sub, map_sub, map_mul, map_mul, shiftVar_C,
        shiftCoeffs_C, hfix, A.twistedMap_C, mul_sub, mul_sub]
      abel
    rw [E, norm_mul, norm_C, norm_C, norm_pow]
    have := pow_lt_one₀ (norm_nonneg a) ha A.q_ne_zero
    exact (mul_le_of_le_one_right (by positivity) herr).trans_lt this
  have E : reduceCoeff₂ Δ = reduceCoeff₂ w := by rw [reduceCoeff₂,
      reduceCoeff₂, reduceCoeff_eq_of_norm_sub_lt hlt]
  rw [E]
  exact polynomialReduction_of_mem_shiftRing _ _ hg hw
    (Ultrametric.norm_le (by rw [norm_sub_rev]; exact hlt.le) hΔ)

end Shifts

/-! ## Factorization by induction on the superdiagonals -/

/-- Under trivial reduction, factor `τ g` as `e * f` with `e` integral, `f` based at
`g` and polynomial after substitution, and the transformed reduction of `e` having
polynomial translation ratio. -/
theorem exists_frame_factorization {p n : ℕ} [Fact p.Prime] {D : Type u}
    [NormedField D] [IsUltrametricDist D] [CharP D p]
    [SphericallyComplete D] [AllRadii D] [Infinite (ResidueRing D)]
    {ι σ κ : Type} [Fintype ι] [Finite σ] [Finite κ]
    {x : σ → D} (hx : IsOrthonormalPBasis p x)
    (τ : D →+*₁ BoundedSeries D) (htrivial : HasTrivialReduction τ)
    (hb : ∀ a, constantCoeff (τ a) = a)
    (hscale : ∀ r : ℝ, 0 < r → ∃ c : D, ‖c‖ = r ∧ τ c = C c)
    {X : κ → D} (hX : IsPSpanning p X)
    (hshift : ∀ i, ∃ c : D, τ c = C c ∧ τ (X i) = C (X i) + C c * BoundedSeries.X)
    {U : FrameAction.{u} n ι}
    {l : ι → D} (hl : ∀ i, (τ (l i)).IsPolynomial)
    {g : Unitriangular n D} (hg : U.WoundReduction (U.act g l)) :
    ∃ (A : AdditiveSubstitution.Integral p D) (f : Unitriangular n (BoundedSeries D)),
      Unitriangular.map constantCoeff.toRingHom f = g ∧ f.EntriesIn A.polynomialSubring ∧
      ‖Unitriangular.map τ.toRingHom g / f‖ ≤ 1 ∧
      PolynomialTranslationRatio (Unitriangular.map A.reduction.twistedMap
        (Unitriangular.map τ.toRingHom g / f).reduceCoeff) := by
  let G := Unitriangular.map τ.toRingHom g
  have hratio {A : AdditiveSubstitution.Integral p D} {f : Unitriangular n (BoundedSeries D)}
      (hf : f.EntriesIn A.polynomialSubring) : RatioOverShiftRing A τ (G / f) :=
    ratioOverShiftRing A τ (shiftVar_eq_shiftCoeffs A τ hX hb hshift) g hf
  have hfactor : ∃ (A : AdditiveSubstitution.Integral p D) (f : Unitriangular n (BoundedSeries D)),
      f.EntriesIn A.polynomialSubring ∧ ‖G / f‖ ≤ 1 := by
    apply Unitriangular.exists_integral_ratio_of_entries _ (AdditiveSubstitution.Integral.id p D) G
    intro A f hf i j _ hlower
    apply exists_polynomial_approximation_in_extension hx hscale
    · exact approximateAdditiveRelation_of_integralThrough hx τ hb hl hg A f hf i j hlower
    · intro A' hA'
      exact sparseRescaling_of_integralThrough A' τ htrivial
        (hratio (fun i j => hA' (hf i j))) hlower
  obtain ⟨A, f, hf, hle⟩ := hfactor
  -- Adjust the constant term.
  let π : Unitriangular n (BoundedSeries D) →* Unitriangular n D :=
    Unitriangular.map constantCoeff.toRingHom
  let b := Unitriangular.map C.toRingHom (π (G / f))
  have hb0 : π b = π (G / f) := Unitriangular.ext (fun _ _ => constantCoeff_C _)
  have hG0 : π G = g := Unitriangular.ext (fun _ _ => hb _)
  have hbn : ‖b‖ ≤ 1 :=
    (Unitriangular.norm_map_le C _).trans ((Unitriangular.norm_map_le constantCoeff _).trans hle)
  have hb' : (b * f).EntriesIn A.polynomialSubring :=
    Unitriangular.EntriesIn.mul (fun _ _ => A.C_mem_polynomialSubring _) hf
  have hn : ‖G / (b * f)‖ ≤ 1 := by
    rw [div_eq_mul_inv, mul_inv_rev, ← mul_assoc]
    exact (Unitriangular.norm_mul_le_max ..).trans (max_le hle (by rwa [Unitriangular.norm_inv]))
  refine ⟨A, b * f, ?_, hb', hn,
    polynomialTranslationRatio_of_norm_le_one A τ htrivial (hratio hb') hn⟩
  change π (b * f) = _
  rw [map_mul, hb0, ← map_mul, div_mul_cancel, hG0]

end OAI.AlgebraicGeometry.Resolution.Arcs
