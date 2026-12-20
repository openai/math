module

public import OAI.Analysis.Nonarchimedean.MvTate.Evaluation
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# The Tate algebra of a closed disc

We index coefficients by natural numbers and express restriction, coefficient
maps and evaluation in one variable. The Gauss norm at the given radius is
the supremum of the weighted coefficient norms.
-/

@[expose] public section

noncomputable section

namespace OAI.Analysis.Nonarchimedean

/-- The Tate algebra in one variable on the closed disc of radius `r`. -/
abbrev Tate (R : Type*) [NormedCommRing R] [IsUltrametricDist R] (r : Radius) :=
  MvTate R (fun _ : Unit => r)

namespace Tate

/-! ## Coefficients and the Gauss norm -/

section

open Filter
open scoped Topology

private abbrev exponentEquiv : ℕ ≃ (Unit →₀ ℕ) := (Finsupp.uniqueEquiv ()).symm

variable {R : Type*} [NormedCommRing R] [IsUltrametricDist R] {r : Radius}

/-- PowerSeries view (also definitional via `.toSeries`). -/
def toPowerSeries : Tate R r →+* PowerSeries R := MvTate.toSeriesHom

theorem toPowerSeries_injective :
    Function.Injective (toPowerSeries : Tate R r →+* PowerSeries R) :=
  MvTate.toSeries_injective

/-- Evaluate a coefficient as a continuous linear function of the series. -/
def coeff (n : ℕ) : Tate R r →L[R] R :=
  MvTate.coeff (Finsupp.single () n)

theorem coeff_def (n : ℕ) :
    (coeff n : Tate R r →L[R] R) = MvTate.coeff (Finsupp.single () n) := rfl

@[simp] theorem coeff_toPowerSeries (f : Tate R r) (n : ℕ) :
    PowerSeries.coeff n (toPowerSeries f) = coeff n f := rfl

/-- Univariate extensionality (the `ext` tactic uses multivariate). -/
theorem ext {f g : Tate R r} (h : ∀ n, coeff n f = coeff n g) : f = g :=
  toPowerSeries_injective (PowerSeries.ext h)

omit [IsUltrametricDist R] in
theorem isRestricted_iff (f : PowerSeries R) :
    MvPowerSeries.IsRestricted (fun _ : Unit => (r : ℝ)) f ↔
      Tendsto (fun n => ‖PowerSeries.coeff n f‖ * (r : ℝ) ^ n) atTop (𝓝 0) := by
  let g d := ‖MvPowerSeries.coeff d f‖ * MvTate.weight (fun _ => r) d
  have hg : g ∘ exponentEquiv =
      (fun n => ‖PowerSeries.coeff n f‖ * (r : ℝ) ^ n) := by
    funext n
    simp only [Function.comp_apply, g, exponentEquiv, Finsupp.uniqueEquiv_symm_apply, MvTate.weight_single]
    rfl
  rw [← hg, ← Nat.cofinite_eq_atTop]
  change Tendsto g _ _ ↔ _
  constructor
  · exact fun h => h.comp exponentEquiv.injective.tendsto_cofinite
  · intro h; simpa [Function.comp_assoc] using h.comp exponentEquiv.symm.injective.tendsto_cofinite

def ofPowerSeries (f : PowerSeries R)
    (hf : Tendsto (fun n => ‖PowerSeries.coeff n f‖ * (r : ℝ) ^ n) atTop (𝓝 0)) :
    Tate R r :=
  ⟨f, (isRestricted_iff f).mpr hf⟩

@[simp] theorem toPowerSeries_ofPowerSeries (f : PowerSeries R) (hf) :
    toPowerSeries (ofPowerSeries (r := r) f hf) = f := rfl

@[simp] theorem coeff_ofPowerSeries (f : PowerSeries R) (hf) (n : ℕ) :
    coeff n (ofPowerSeries (r := r) f hf) = PowerSeries.coeff n f := rfl

theorem tendsto_norm_coeff_mul_weight (f : Tate R r) :
    Tendsto (fun n => ‖coeff n f‖ * (r : ℝ)^n) atTop (𝓝 0) :=
  (isRestricted_iff (toPowerSeries f)).mp f.isRestricted

theorem norm_coeff_le (f : Tate R r) (n : ℕ) :
    ‖coeff n f‖ * (r : ℝ)^n ≤ ‖f‖ := by
  simpa only [coeff_def, MvTate.weight_single]
    using MvTate.norm_coeff_le f (Finsupp.single () n)

theorem norm_le_iff {f : Tate R r} {c : ℝ} :
    ‖f‖ ≤ c ↔ ∀ n, ‖coeff n f‖ * (r : ℝ)^n ≤ c := by
  rw [MvTate.norm_le_iff, ← exponentEquiv.forall_congr_right]
  simp only [exponentEquiv, Finsupp.uniqueEquiv_symm_apply, MvTate.weight_single, coeff_def]

theorem norm_lt_iff {f : Tate R r} {c : ℝ} :
    ‖f‖ < c ↔ ∀ n, ‖coeff n f‖ * (r : ℝ)^n < c := by
  rw [MvTate.norm_lt_iff, ← exponentEquiv.forall_congr_right]
  simp only [exponentEquiv, Finsupp.uniqueEquiv_symm_apply, MvTate.weight_single, coeff_def]

theorem coeff_mul (n : ℕ) (f g : Tate R r) :
    coeff n (f * g) = ∑ p ∈ Finset.antidiagonal n, coeff p.1 f * coeff p.2 g :=
  PowerSeries.coeff_mul n _ _

@[simp] theorem coeff_smul {A : Type*} [CommSemiring A] [Algebra A R]
    (n : ℕ) (a : A) (f : Tate R r) :
    coeff n (a • f) = a • coeff n f := rfl

theorem coeff_lt_of_isUnit [NormMulClass R] [Nontrivial R] {f : Tate R r} (hf : IsUnit f)
    {n : ℕ} (hn : n ≠ 0) :
    ‖coeff n f‖ * (r : ℝ)^n < ‖f‖ := by
  have : Finsupp.single () n ≠ 0 := by simp [hn]
  simpa only [coeff_def, MvTate.weight_single] using MvTate.coeff_lt_of_isUnit hf this

def monomial (n : ℕ) : R →ₗ[R] Tate R r :=
  MvTate.monomial (Finsupp.single () n)

@[simp] theorem toPowerSeries_monomial (n : ℕ) (a : R) :
    toPowerSeries (monomial n a : Tate R r) = PowerSeries.monomial n a := rfl

theorem coeff_monomial (m n : ℕ) (a : R) :
    coeff m (monomial n a : Tate R r) = if m = n then a else 0 :=
  PowerSeries.coeff_monomial ..

@[simp] theorem norm_monomial (n : ℕ) (a : R) :
    ‖(monomial n a : Tate R r)‖ = ‖a‖ * (r : ℝ)^n := by simp [monomial]

theorem hasSum (f : Tate R r) : HasSum (fun n => monomial n (coeff n f)) f :=
  (exponentEquiv.hasSum_iff (f := fun d => MvTate.monomial d (MvTate.coeff d f))).mpr (MvTate.hasSum f)

def X : Tate R r := MvTate.X ()

@[simp] theorem toPowerSeries_X :
    toPowerSeries (X : Tate R r) = PowerSeries.X := rfl

theorem coeff_X (n : ℕ) :
    coeff n (X : Tate R r) = if n = 1 then 1 else 0 :=
  PowerSeries.coeff_X n

theorem norm_X_eq : ‖(X : Tate R r)‖ = ‖(1 : R)‖ * (r : ℝ) := MvTate.norm_X_eq ()

@[simp] theorem norm_X [NormOneClass R] : ‖(X : Tate R r)‖ = (r : ℝ) := MvTate.norm_X ()

/-- The embedding of polynomials as series with finite support. -/
def ofPolynomial (r : Radius) :
    Polynomial R →ₐ[R] Tate R r where
  toFun p := ofPowerSeries p (by
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [eventually_gt_atTop p.natDegree] with n hn
    simp [Polynomial.coeff_eq_zero_of_natDegree_lt hn])
  map_add' p q := toPowerSeries_injective (Polynomial.coe_add p q)
  map_zero' := toPowerSeries_injective Polynomial.coe_zero
  map_mul' p q := toPowerSeries_injective (Polynomial.coe_mul p q)
  map_one' := toPowerSeries_injective Polynomial.coe_one
  commutes' a := toPowerSeries_injective (Polynomial.coe_C a)

@[simp] theorem toPowerSeries_ofPolynomial (p : Polynomial R) :
    toPowerSeries (ofPolynomial r p) = p := rfl

@[simp] theorem coeff_ofPolynomial (p : Polynomial R) (n : ℕ) :
    coeff n (ofPolynomial r p) = p.coeff n :=
  Polynomial.coeff_coe ..

theorem ofPolynomial_injective :
    Function.Injective (ofPolynomial (R := R) r) :=
  fun _ _ h => Polynomial.coe_injective R (congrArg toPowerSeries h)

@[simp] theorem ofPolynomial_X :
    ofPolynomial r (Polynomial.X : Polynomial R) = X :=
  toPowerSeries_injective Polynomial.coe_X

theorem ofPolynomial_C_eq_constantHom (a : R) :
    ofPolynomial r (Polynomial.C a) = MvTate.constantHom a :=
  toPowerSeries_injective (Polynomial.coe_C a)

@[simp] theorem ofPolynomial_monomial (n : ℕ) (a : R) :
    ofPolynomial r (Polynomial.monomial n a) = monomial n a :=
  toPowerSeries_injective (Polynomial.coe_monomial n a)

theorem denseRange_ofPolynomial : DenseRange (ofPolynomial (R := R) r) := by
  intro f
  refine mem_closure_of_tendsto (hasSum f) (Eventually.of_forall fun s => ?_)
  exact ⟨∑ n ∈ s, Polynomial.monomial n (coeff n f), by simp⟩

def lift {A : Type*} [CommRing A] (a : A →+* PowerSeries R)
    (h : ∀ x, Tendsto (fun n => ‖PowerSeries.coeff n (a x)‖ * (r : ℝ)^n) atTop (𝓝 0)) :
    A →+* Tate R r where
  toFun x := ofPowerSeries (a x) (h x)
  map_zero' := toPowerSeries_injective (map_zero a)
  map_add' x y := toPowerSeries_injective (map_add a x y)
  map_one' := toPowerSeries_injective (map_one a)
  map_mul' x y := toPowerSeries_injective (map_mul a x y)

@[simp] theorem toPowerSeries_lift {A : Type*} [CommRing A] (a : A →+* PowerSeries R) (h) (x) :
    toPowerSeries (lift (r := r) a h x) = a x := rfl

theorem coeff_lt_of_field {E : Type*} [NormedField E] [NormMulClass R] [Nontrivial R]
    {s : ℝ} (hs : 0 < s) (a : E →+* PowerSeries R)
    (hb : ∀ x n, ‖PowerSeries.coeff n (a x)‖ * s ^ n ≤ ‖x‖)
    (ht : ∀ x, Tendsto (fun n => ‖PowerSeries.coeff n (a x)‖ * s ^ n) atTop (𝓝 0))
    {x} (hx : x ≠ 0) {n} (hn : n ≠ 0) :
    ‖PowerSeries.coeff n (a x)‖ * s ^ n < ‖x‖ := by
  let φ := lift (r := ⟨s, hs⟩) a ht
  exact (coeff_lt_of_isUnit ((isUnit_iff_ne_zero.mpr hx).map φ) hn).trans_le
    (norm_le_iff.mpr (hb x))

end

/-! ## Restriction and coefficient maps -/

section

open Filter
open scoped Topology

variable {R S T : Type*}
  [NormedCommRing R] [IsUltrametricDist R]
  [NormedCommRing S] [IsUltrametricDist S]
  [NormedCommRing T] [IsUltrametricDist T]

variable {r s : Radius}

theorem norm_X_le [NormOneLeOne R] : ‖(X : Tate R r)‖ ≤ r := MvTate.norm_X_le ()

abbrev C : R →+*₁ Tate R r := MvTate.C

abbrev constantCoeff : Tate R r →+*₁ R := MvTate.constantCoeff

abbrev restrict (h : s ≤ r) : Tate R r →+*₁ Tate R s :=
  MvTate.restrict fun _ => h

abbrev map (φ : R →+*₁ S) : Tate R r →+*₁ Tate S r := MvTate.map φ

@[simp] theorem toPowerSeries_C (a : R) :
    toPowerSeries (C a : Tate R r) = PowerSeries.C a := rfl

theorem coeff_C (n : ℕ) (a : R) :
    coeff n (C a : Tate R r) = if n = 0 then a else 0 := PowerSeries.coeff_C ..

theorem ofPolynomial_C (a : R) :
    ofPolynomial r (Polynomial.C a) = C a := ofPolynomial_C_eq_constantHom a

theorem monomial_eq (n : ℕ) (a : R) :
    (monomial n a : Tate R r) = C a * X ^ n := by
  rw [← ofPolynomial_monomial, ← ofPolynomial_C, ← ofPolynomial_X,
    ← map_pow, ← map_mul, Polynomial.C_mul_X_pow_eq_monomial]

@[simp] theorem coeff_C_mul (n : ℕ) (a : R) (f : Tate R r) :
    coeff n (C a * f) = a * coeff n f := MvTate.coeff_C_mul ..

@[simp] theorem coeff_mul_C (n : ℕ) (a : R) (f : Tate R r) :
    coeff n (f * C a) = coeff n f * a := MvTate.coeff_mul_C ..

theorem coeff_zero_eq (f : Tate R r) :
    coeff 0 f = constantCoeff f := by
  rw [coeff_def, Finsupp.single_zero, MvTate.coeff_zero_eq]

@[simp] theorem constantCoeff_toPowerSeries (f : Tate R r) :
    PowerSeries.constantCoeff (toPowerSeries f) = constantCoeff f := rfl

@[simp] theorem constantCoeff_X :
    constantCoeff (X : Tate R r) = 0 := MvTate.constantCoeff_X ()

variable (h : s ≤ r)

@[simp] theorem toPowerSeries_restrict (f : Tate R r) :
    toPowerSeries (restrict h f) = toPowerSeries f := rfl

@[simp] theorem coeff_restrict (n : ℕ) (f : Tate R r) :
    coeff n (restrict h f) = coeff n f := rfl

@[simp] theorem restrict_monomial (n : ℕ) (a : R) :
    restrict h (monomial n a) = monomial n a := rfl

@[simp] theorem restrict_X : restrict (R := R) h X = X := rfl

@[simp] theorem restrict_ofPolynomial (p : Polynomial R) :
    restrict h (ofPolynomial r p) = ofPolynomial s p := rfl

variable (φ : R →+*₁ S)

@[simp] theorem toPowerSeries_map (f : Tate R r) :
    toPowerSeries (map φ f) = PowerSeries.map φ.toRingHom (toPowerSeries f) := rfl

@[simp] theorem coeff_map (f : Tate R r) (n : ℕ) :
    coeff n (map φ f) = φ (coeff n f) := rfl

@[simp] theorem map_monomial (n : ℕ) (a : R) :
    map (r := r) φ (monomial n a) = monomial n (φ a) :=
  MvTate.map_monomial ..

@[simp] theorem map_X : map (r := r) φ X = X := MvTate.map_X φ ()

@[simp] theorem map_ofPolynomial (p : Polynomial R) :
    map φ (ofPolynomial r p) = ofPolynomial r (p.map φ.toRingHom) := by
  apply Tate.ext; simp [Polynomial.coeff_map]

end

/-! ## Evaluation -/

section

variable {R S T : Type*}
  [NormedCommRing R] [IsUltrametricDist R]
  [NormedCommRing S]
  [NormedCommRing T]

variable {r : Radius}

@[simp] theorem norm_mul_X (f : Tate R r) :
    ‖f * X‖ = ‖f‖ * (r : ℝ) := MvTate.norm_mul_X () f

@[elab_as_elim] theorem induction_on {motive : Tate R r → Prop} (f : Tate R r)
    (closed : IsClosed {f | motive f})
    (C : ∀ a, motive (C a))
    (add : ∀ f g, ‖f + g‖ = max ‖f‖ ‖g‖ → motive f → motive g → motive (f + g))
    (mul_X : ∀ f, motive f → motive (f * X)) : motive f :=
  MvTate.induction_on f closed C add (fun f _ => mul_X f)

theorem hom_ext {D : Type*} [NormedRing D] {f g : Tate R r →+*₁ D}
    (hC : ∀ a, f (C a) = g (C a))
    (hX : f X = g X) : f = g :=
  MvTate.hom_ext hC (fun _ => hX)

variable [IsUltrametricDist S] [CompleteSpace S]
  (φ : R →+*₁ S) (x : S) (hx : ‖x‖ ≤ (r : ℝ))

/-- Evaluate on a closed disc. -/
def eval₂ : Tate R r →+*₁ S :=
  MvTate.eval₂ φ (fun _ => x) (fun _ => hx)

@[simp] theorem eval₂_C (a : R) : eval₂ φ x hx (C a) = φ a :=
  MvTate.eval₂_C ..

@[simp] theorem eval₂_comp_C : (eval₂ φ x hx).comp C = φ :=
  ContractiveHom.ext (eval₂_C φ x hx)

@[simp] theorem eval₂_algebraMap {A : Type*} [CommSemiring A] [Algebra A R] (a : A) :
    eval₂ φ x hx (algebraMap _ _ a) = φ (algebraMap _ _ a) :=
  eval₂_C φ x hx _

@[simp] theorem eval₂_X : eval₂ φ x hx X = x := MvTate.eval₂_X ..

theorem eval₂_monomial (n) (a : R) :
    eval₂ φ x hx (monomial n a) = φ a * x ^ n := by simp [monomial_eq]

theorem hasSum_eval₂ (f : Tate R r) :
    HasSum (fun n => φ (coeff n f) * x ^ n) (eval₂ φ x hx f) := by
  simpa only [Function.comp_def, eval₂_monomial]
    using (Tate.hasSum f).map (eval₂ φ x hx) (map_continuous _)

@[simp] theorem eval₂_ofPolynomial (p : Polynomial R) :
    eval₂ φ x hx (ofPolynomial r p) = Polynomial.eval₂ φ.toRingHom x p := by
  have h : (eval₂ φ x hx).toRingHom.comp (ofPolynomial r).toRingHom =
      Polynomial.eval₂RingHom φ.toRingHom x := by
    ext <;> simp [ofPolynomial_C]
  exact DFunLike.congr_fun h p

theorem comp_eval₂ [IsUltrametricDist T] [CompleteSpace T] (ψ : S →+*₁ T) :
    ψ.comp (eval₂ φ x hx) =
      eval₂ (ψ.comp φ) (ψ x) ((ψ.norm_le _).trans hx) := by
  apply hom_ext <;> simp

theorem eval₂_comp_restrict {s} (hrs : r ≤ s) :
    (eval₂ φ x hx).comp (restrict hrs) =
      eval₂ φ x (hx.trans hrs) := by
  apply hom_ext <;> simp

theorem eval₂_comp_map [IsUltrametricDist T] (ψ : T →+*₁ R) :
    (eval₂ φ x hx).comp (map ψ) = eval₂ (φ.comp ψ) x hx := by
  apply hom_ext <;> simp

@[simp] theorem eval₂_zero (h) :
    eval₂ (r := r) φ 0 h = φ.comp constantCoeff := by
  apply hom_ext <;> simp

@[simp] theorem eval₂_C_X [CompleteSpace R] (h) :
    eval₂ (C : R →+*₁ Tate R r) X h = ContractiveHom.id (Tate R r) := by
  apply hom_ext <;> simp

end

end Tate

end OAI.Analysis.Nonarchimedean
