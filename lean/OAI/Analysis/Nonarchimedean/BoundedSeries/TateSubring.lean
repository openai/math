module

public import OAI.Analysis.Nonarchimedean.BoundedSeries.Substitution
public import OAI.Analysis.Nonarchimedean.ContractiveHom.Metric

/-!
# Polynomial and Tate subrings of bounded power series

The bounded series whose coefficients tend to zero form the closure of the
polynomial subring. Both subrings are stable under Hölder maps on coefficients
with positive integral exponent. In particular they are stable under powers of
Frobenius.
-/

@[expose] public section

noncomputable section

namespace OAI.Analysis.Nonarchimedean.BoundedSeries

variable {R S T : Type*}
  [NormedCommRing R] [IsUltrametricDist R]
  [NormedCommRing S] [IsUltrametricDist S]
  [NormedCommRing T] [IsUltrametricDist T]

open OAI.RingTheory
open Filter
open scoped Topology

section Tate

/-! ### Polynomial series -/

/-- The embedding of polynomials as series with finite support. -/
def ofPolynomial : Polynomial R →+* BoundedSeries R :=
  ofTate.toRingHom.comp (Tate.ofPolynomial 1).toRingHom

theorem ofPolynomial_eq (p : Polynomial R) : ofPolynomial p = ofTate (Tate.ofPolynomial _ p) := rfl

@[simp] theorem toPowerSeries_ofPolynomial (p : Polynomial R) :
    toPowerSeries (ofPolynomial p) = p := rfl

@[simp] theorem coeff_ofPolynomial (i : ℕ) (p : Polynomial R) :
    coeff i (ofPolynomial p) = p.coeff i :=
  Polynomial.coeff_coe ..

theorem constantCoeff_ofPolynomial (p : Polynomial R) :
    constantCoeff (ofPolynomial p) = p.coeff 0 := by
  rw [← coeff_zero_eq, coeff_ofPolynomial]

theorem ofPolynomial_injective : Function.Injective (ofPolynomial (R := R)) :=
  fun _ _ h => Polynomial.coe_injective R (congrArg toPowerSeries h)

@[simp] theorem ofPolynomial_C (a : R) : ofPolynomial (Polynomial.C a) = C a := by
  apply toPowerSeries_injective; simp

@[simp] theorem ofPolynomial_X : ofPolynomial Polynomial.X = (X : BoundedSeries R) := by
  apply toPowerSeries_injective; simp

@[simp] theorem ofPolynomial_monomial (i : ℕ) (a : R) :
    ofPolynomial (Polynomial.monomial i a) = monomial i a := by
  apply toPowerSeries_injective; simp

@[simp] theorem map_ofPolynomial (φ : R →+*₁ S) (p : Polynomial R) :
    map φ (ofPolynomial p) = ofPolynomial (p.map φ.toRingHom) := ext (by simp)

theorem ofPolynomial_eq_aeval (p : Polynomial R) : ofPolynomial p = Polynomial.aeval X p := by
  have : ofPolynomial = (Polynomial.aeval (X : BoundedSeries R)).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro a; rw [ofPolynomial_C]; simp; rfl
    · simp
  exact DFunLike.congr_fun this p

theorem hom_ofPolynomial {A : Type*} [CommRing A] (φ : BoundedSeries R →+* A) (p : Polynomial R) :
    φ (ofPolynomial p) = Polynomial.eval₂ (φ.comp C.toRingHom) (φ X) p := by
  have : φ.comp ofPolynomial = Polynomial.eval₂RingHom (φ.comp C.toRingHom) (φ X) := by
    apply Polynomial.ringHom_ext <;> simp
  exact DFunLike.congr_fun this p

theorem reparam_ofPolynomial {x : BoundedSeries R}
    (hx : constantCoeff x = 0) (hx' : ‖x‖ ≤ 1) (p : Polynomial R) :
    reparam x (ofPolynomial p) = Polynomial.aeval x p := by
  have : (reparam x).toRingHom.comp ofPolynomial = (Polynomial.aeval x).toRingHom := by
    apply Polynomial.ringHom_ext <;> simp [reparam_X hx hx']
    intro; rfl
  exact DFunLike.congr_fun this p

/-- Series with finite support, as a subring of the bounded series. -/
def polynomialSubring : Subring (BoundedSeries R) := ofPolynomial.range

/-- A bounded series comes from a polynomial. -/
def IsPolynomial (f : BoundedSeries R) : Prop := ∃ p, ofPolynomial p = f

theorem mem_polynomialSubring {f : BoundedSeries R} : f ∈ polynomialSubring ↔ IsPolynomial f := .rfl

theorem isPolynomial_iff {f : BoundedSeries R} : IsPolynomial f ↔ ∃ p, ofPolynomial p = f := .rfl

@[simp] theorem isPolynomial_toPowerSeries {f : BoundedSeries R} :
    PowerSeries.IsPolynomial (toPowerSeries f) ↔ IsPolynomial f :=
  ⟨fun ⟨p,h⟩ => ⟨p,toPowerSeries_injective h⟩, by rintro ⟨p,rfl⟩; exact ⟨p,rfl⟩⟩

theorem isPolynomial_iff_coeff {f : BoundedSeries R} :
    IsPolynomial f ↔ ∃ n : ℕ, ∀ m ≥ n, coeff m f = 0 := by
  rw [← isPolynomial_toPowerSeries, PowerSeries.isPolynomial_iff_coeff]
  rfl

theorem isPolynomial_iff_eventually {f : BoundedSeries R} :
    IsPolynomial f ↔ ∀ᶠ n in atTop, coeff n f = 0 :=
  isPolynomial_iff_coeff.trans eventually_atTop.symm

theorem isPolynomial_ofPolynomial (p : Polynomial R) : IsPolynomial (ofPolynomial p) := ⟨p,rfl⟩
theorem isPolynomial_C (a : R) : IsPolynomial (C a) := ⟨_, ofPolynomial_C a⟩
theorem isPolynomial_X : IsPolynomial (X : BoundedSeries R) := ⟨_, ofPolynomial_X⟩

theorem IsPolynomial.add {f g : BoundedSeries R} (hf : IsPolynomial f) (hg : IsPolynomial g) :
    IsPolynomial (f + g) :=
  polynomialSubring.add_mem hf hg

theorem IsPolynomial.mul {f g : BoundedSeries R} (hf : IsPolynomial f) (hg : IsPolynomial g) :
    IsPolynomial (f * g) :=
  polynomialSubring.mul_mem hf hg

theorem IsPolynomial.sub {f g : BoundedSeries R} (hf : IsPolynomial f) (hg : IsPolynomial g) :
    IsPolynomial (f - g) :=
  polynomialSubring.sub_mem hf hg

theorem IsPolynomial.neg {f : BoundedSeries R} (hf : IsPolynomial f) :
    IsPolynomial (-f) :=
  polynomialSubring.neg_mem hf

theorem IsPolynomial.pow {f : BoundedSeries R} (hf : IsPolynomial f) (n : ℕ) :
    IsPolynomial (f ^ n) :=
  polynomialSubring.pow_mem hf n

theorem IsPolynomial.zero : IsPolynomial (0 : BoundedSeries R) :=
  polynomialSubring.zero_mem

theorem IsPolynomial.one : IsPolynomial (1 : BoundedSeries R) :=
  polynomialSubring.one_mem

theorem polynomialSubring_le {A : Subring (BoundedSeries R)} (hC : ∀ a, C a ∈ A) (hX : X ∈ A) :
    polynomialSubring ≤ A := by
  intro f hf
  obtain ⟨p,rfl⟩ := mem_polynomialSubring.mp hf
  clear hf
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact A.add_mem hp hq
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, ofPolynomial_C, map_pow, ofPolynomial_X]
    exact A.mul_mem (hC _) (A.pow_mem hX _)

theorem IsPolynomial.apply {f : BoundedSeries R} (hf : IsPolynomial f)
    (φ : BoundedSeries R →+* BoundedSeries S) (hC : ∀ a, IsPolynomial (φ (C a)))
    (hX : IsPolynomial (φ X)) :
    IsPolynomial (φ f) :=
  polynomialSubring_le (A := polynomialSubring.comap φ) hC hX hf

theorem IsPolynomial.map {f : BoundedSeries R} (hf : IsPolynomial f) (φ : R →+*₁ S) :
    IsPolynomial (map φ f) := by
  obtain ⟨p,rfl⟩ := hf
  rw [map_ofPolynomial]
  exact isPolynomial_ofPolynomial _

theorem isPolynomial_map_iff {φ : R →+*₁ S} (hφ : Function.Injective φ) (f) :
    IsPolynomial (map φ f) ↔ IsPolynomial f := by
  simp [isPolynomial_iff_coeff, map_eq_zero_iff _ hφ]

theorem IsPolynomial.reparam {f x : BoundedSeries R} (hf : IsPolynomial f)
    (hx : constantCoeff x = 0) (hx' : ‖x‖ ≤ 1)
    (hp : IsPolynomial x) : IsPolynomial (reparam x f) :=
  hf.apply (BoundedSeries.reparam x).toRingHom (by simp [isPolynomial_C])
    (by simpa [reparam_X hx hx'])

theorem IsPolynomial.translate {f : BoundedSeries R} (hf : IsPolynomial f) :
    IsPolynomial (translate f) :=
  hf.apply BoundedSeries.translate.toRingHom (by simp [isPolynomial_C]) (by
    simp; exact isPolynomial_X.add (isPolynomial_C _))

theorem isPolynomial_reparam_X_pow [NormOneLeOne R] {q : ℕ} (hq : q ≠ 0) (f : BoundedSeries R) :
    IsPolynomial (reparam (X^q) f) ↔ IsPolynomial f := by
  rw [← isPolynomial_toPowerSeries, toPowerSeries_reparam_X_pow hq,
    ← PowerSeries.reparam_X_pow hq, PowerSeries.isPolynomial_reparam_X_pow hq, isPolynomial_toPowerSeries]

/-! ### Tate series -/

@[simp] theorem ofTate_C (a : R) : ofTate (Tate.C a) = C a := rfl

theorem norm_ofTate (f : Tate R 1) : ‖ofTate f‖ = ‖f‖ := MvBoundedSeries.norm_ofTate f

theorem isometry_ofTate : Isometry (ofTate (R := R)) := MvBoundedSeries.isometry_ofTate

/-- The image of the closed unit disc algebra in the bounded series. -/
def tateSubring : Subring (BoundedSeries R) := ofTate.toRingHom.range

/-- A bounded series belongs to the closed unit disc algebra. -/
def IsTate (f : BoundedSeries R) : Prop := ∃ g, ofTate g = f

theorem mem_tateSubring {f : BoundedSeries R} : f ∈ tateSubring ↔ IsTate f := .rfl

theorem isTate_iff {f : BoundedSeries R} : IsTate f ↔ ∃ g, ofTate g = f := .rfl

theorem IsPolynomial.isTate {f : BoundedSeries R} (hf : IsPolynomial f) : IsTate f := by
  obtain ⟨p,rfl⟩ := hf; exact ⟨_, (ofPolynomial_eq p).symm⟩

theorem polynomialSubring_le_tateSubring :
    polynomialSubring (R := R) ≤ tateSubring := fun _ => IsPolynomial.isTate

theorem isTate_ofTate (g : Tate R 1) : IsTate (ofTate g) := ⟨g,rfl⟩

theorem isTate_ofPolynomial (p : Polynomial R) :
    IsTate (ofPolynomial p) := (isPolynomial_ofPolynomial _).isTate
theorem isTate_C (a : R) : IsTate (C a) := (isPolynomial_C _).isTate
theorem isTate_X : IsTate (X : BoundedSeries R) := isPolynomial_X.isTate

theorem IsTate.add {f g : BoundedSeries R} (hf : IsTate f) (hg : IsTate g) :
    IsTate (f + g) :=
  tateSubring.add_mem hf hg

theorem IsTate.mul {f g : BoundedSeries R} (hf : IsTate f) (hg : IsTate g) :
    IsTate (f * g) :=
  tateSubring.mul_mem hf hg

theorem IsTate.sub {f g : BoundedSeries R} (hf : IsTate f) (hg : IsTate g) :
    IsTate (f - g) :=
  tateSubring.sub_mem hf hg

theorem IsTate.neg {f : BoundedSeries R} (hf : IsTate f) :
    IsTate (-f) :=
  tateSubring.neg_mem hf

theorem IsTate.pow {f : BoundedSeries R} (hf : IsTate f) (n : ℕ) :
    IsTate (f ^ n) :=
  tateSubring.pow_mem hf n

theorem IsTate.zero : IsTate (0 : BoundedSeries R) :=
  tateSubring.zero_mem

theorem IsTate.one : IsTate (1 : BoundedSeries R) :=
  tateSubring.one_mem

theorem isTate_iff_norm {f : BoundedSeries R} :
    IsTate f ↔ Tendsto (fun n => ‖coeff n f‖) atTop (𝓝 0) := by
  constructor
  · rintro ⟨g,rfl⟩; simpa using Tate.tendsto_norm_coeff_mul_weight g
  · intro h
    exact ⟨Tate.ofPowerSeries (toPowerSeries f) (by simpa), rfl⟩

theorem isTate_iff_coeff {f : BoundedSeries R} :
    IsTate f ↔ Tendsto (fun n => coeff n f) atTop (𝓝 0) :=
  isTate_iff_norm.trans tendsto_zero_iff_norm_tendsto_zero.symm

theorem IsTate.norm_lt_iff {f : BoundedSeries R} (hf : IsTate f) {c : ℝ} :
    ‖f‖ < c ↔ ∀ n, ‖coeff n f‖ < c := by
  obtain ⟨g,rfl⟩ := hf
  rw [norm_ofTate, Tate.norm_lt_iff]
  simp

theorem IsTate.tail {f : BoundedSeries R} (hf : IsTate f) : IsTate (tail f) := by
  rw [isTate_iff_coeff] at hf ⊢
  simp only [coeff_tail]
  exact hf.comp (tendsto_add_atTop_nat 1)

theorem IsTate.approx {f : BoundedSeries R} (hf : IsTate f) {ε : ℝ} (hε : 0 < ε) :
    ∃ p, dist f (ofPolynomial p) < ε := by
  obtain ⟨g,rfl⟩ := hf
  obtain ⟨p,hp⟩ := Tate.denseRange_ofPolynomial.exists_dist_lt g hε
  exact ⟨p, by rw [ofPolynomial_eq, isometry_ofTate.dist_eq]; exact hp⟩

theorem isTate_iff_closure {f : BoundedSeries R} :
    IsTate f ↔ f ∈ closure (polynomialSubring (R := R) : Set (BoundedSeries R)) := by
  rw [Metric.mem_closure_iff]
  constructor
  · intro h ε hε
    obtain ⟨p,hp⟩ := h.approx hε
    exact ⟨_, isPolynomial_ofPolynomial _, hp⟩
  · intro h
    rw [isTate_iff_coeff, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨g,hg,hfg⟩ := h _ hε
    rw [dist_eq_norm_sub] at hfg
    filter_upwards [isPolynomial_iff_eventually.mp hg] with n hn
    simpa [hn] using (norm_coeff_le _ n).trans_lt hfg

theorem tateSubring_eq_closure :
    (tateSubring (R := R) : Set (BoundedSeries R)) =
      closure (polynomialSubring (R := R) : Set (BoundedSeries R)) :=
  Set.ext (fun _ => isTate_iff_closure)

theorem isClosed_tateSubring : IsClosed (tateSubring (R := R) : Set (BoundedSeries R)) := by
  rw [tateSubring_eq_closure]; exact isClosed_closure

theorem tateSubring_le {A : Subring (BoundedSeries R)} (ha : IsClosed (A : Set (BoundedSeries R)))
    (hC : ∀ a, C a ∈ A) (hX : X ∈ A) : tateSubring ≤ A :=
  fun _ hf => closure_minimal (polynomialSubring_le hC hX) ha (isTate_iff_closure.mp hf)

theorem IsTate.apply_continuous {f : BoundedSeries R} (hf : IsTate f)
    (φ : BoundedSeries R →+* BoundedSeries S) (hc : Continuous φ)
    (hC : ∀ a, IsTate (φ (C a))) (hX : IsTate (φ X)) :
    IsTate (φ f) :=
  tateSubring_le (A := tateSubring.comap φ) (isClosed_tateSubring.preimage hc) hC hX hf

theorem IsTate.apply {f : BoundedSeries R} (hf : IsTate f)
    (φ : BoundedSeries R →+*₁ BoundedSeries S)
    (hC : ∀ a, IsTate (φ (C a))) (hX : IsTate (φ X)) :
    IsTate (φ f) :=
  hf.apply_continuous φ.toRingHom φ.continuous hC hX

theorem IsTate.map {f : BoundedSeries R} (hf : IsTate f) (φ : R →+*₁ S) :
    IsTate (map φ f) :=
  hf.apply _ (by simp [isTate_C]) (by rw [map_X]; exact isTate_X)

theorem isTate_map_iff {φ : R →+*₁ S} (hφ : Isometry φ) (f) :
    IsTate (map φ f) ↔ IsTate f := by
  simp [isTate_iff_norm, (AddMonoidHomClass.isometry_iff_norm _).mp hφ]

theorem IsTate.reparam {f x : BoundedSeries R} (hf : IsTate f)
    (hx : constantCoeff x = 0) (hx' : ‖x‖ ≤ 1)
    (ht : IsTate x) : IsTate (reparam x f) :=
  hf.apply _ (by simp [isTate_C]) (by rwa [reparam_X hx hx'])

theorem IsTate.translate {f : BoundedSeries R} (hf : IsTate f) : IsTate (translate f) :=
  hf.apply _ (by simp [isTate_C])
    (by rw [translate_X]; exact isTate_X.add (isTate_C _))

theorem isTate_reparam_X_pow [NormOneLeOne R] {q : ℕ} (hq : q ≠ 0) (f : BoundedSeries R) :
    IsTate (reparam (X^q) f) ↔ IsTate f := by
  constructor
  · rw [isTate_iff_coeff, isTate_iff_coeff]
    intro h
    have hm : Tendsto (fun n : ℕ => q*n) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n (Nat.pos_of_ne_zero hq)) tendsto_id
    simpa [Function.comp_def, coeff_reparam_X_pow hq,
      Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hq)] using h.comp hm
  · intro h
    exact h.reparam (by simp [hq]) ((norm_pow_le' _ (Nat.pos_of_ne_zero hq)).trans
      (pow_le_one₀ (norm_nonneg _) norm_X_le)) (isTate_X.pow q)

theorem hom_ofTate [CompleteSpace S] (φ : BoundedSeries R →+*₁ S) (hx : ‖φ X‖ ≤ 1)
    (f : Tate R 1) :
    φ (ofTate f) = Tate.eval₂ (φ.comp C) (φ X) hx f := by
  have : φ.comp ofTate = Tate.eval₂ (φ.comp C) (φ X) hx := by
    apply Tate.hom_ext <;> simp
  exact DFunLike.congr_fun this f

/-- Factor a ring homomorphism through the Tate subring. -/
def liftTateHom {A : Type*} [CommRing A] (φ : A →+* BoundedSeries R)
    (h : ∀ a, IsTate (φ a)) : A →+* Tate R 1 :=
  Tate.lift (toPowerSeries.comp φ) (fun a => by simpa using isTate_iff_norm.mp (h a))

@[simp] theorem ofTate_liftTateHom {A : Type*} [CommRing A] (φ : A →+* BoundedSeries R)
    (h : ∀ a, IsTate (φ a)) (a) :
    ofTate (liftTateHom φ h a) = φ a := rfl

/-- Factor a contractive homomorphism through the Tate subring. -/
def liftTate {A : Type*} [NormedCommRing A] (φ : A →+*₁ BoundedSeries R)
    (h : ∀ a, IsTate (φ a)) : A →+*₁ Tate R 1 :=
  ⟨liftTateHom φ.toRingHom h, fun a => by
    rw [← norm_ofTate]
    exact φ.norm_le a⟩

@[simp] theorem ofTate_liftTate {A : Type*} [NormedCommRing A] (φ : A →+*₁ BoundedSeries R)
    (h : ∀ a, IsTate (φ a)) (a) :
    ofTate (liftTate φ h a) = φ a := rfl

end Tate

section CoefficientMaps

/-! ### Hölder maps -/

section

variable {q : ℕ} (φ : R →+* S) (hφ : ∀ x, ‖φ x‖ ≤ ‖x‖^q)

/-- Map coefficients by φ, with boundedness from a Hölder estimate with exponent q. -/
def mapHolder : BoundedSeries R →+* BoundedSeries S where
  toFun f := ofPowerSeries (PowerSeries.map φ (toPowerSeries f)) ⟨‖f‖^q, fun n => by
    rw [PowerSeries.coeff_map, coeff_toPowerSeries]
    exact (hφ _).trans (pow_le_pow_left₀ (norm_nonneg _) (norm_coeff_le ..) _)⟩
  map_one' := by apply toPowerSeries_injective; simp
  map_zero' := by apply toPowerSeries_injective; simp
  map_add' _ _ := by apply toPowerSeries_injective; simp
  map_mul' _ _ := by apply toPowerSeries_injective; simp

@[simp] theorem toPowerSeries_mapHolder (f) :
    toPowerSeries (mapHolder φ hφ f) = PowerSeries.map φ (toPowerSeries f) := rfl

@[simp] theorem coeff_mapHolder (i) (f) : coeff i (mapHolder φ hφ f) = φ (coeff i f) := rfl

@[simp] theorem constantCoeff_mapHolder (f) :
    constantCoeff (mapHolder φ hφ f) = φ (constantCoeff f) := rfl

@[simp] theorem mapHolder_C (a) : mapHolder φ hφ (C a) = C (φ a) := by
  apply toPowerSeries_injective; simp

@[simp] theorem mapHolder_X : mapHolder φ hφ X = X := by
  apply toPowerSeries_injective; simp

@[simp] theorem mapHolder_ofPolynomial (p : Polynomial R) :
    mapHolder φ hφ (ofPolynomial p) = ofPolynomial (p.map φ) := ext (by simp)

theorem norm_mapHolder_le (f) : ‖mapHolder φ hφ f‖ ≤ ‖f‖^q :=
  norm_le_iff.mpr (fun _ =>
    (hφ _).trans (pow_le_pow_left₀ (norm_nonneg _) (norm_coeff_le ..) _))

theorem norm_mapHolder_le_one {f} (hf : ‖f‖ ≤ 1) : ‖mapHolder φ hφ f‖ ≤ 1 :=
  (norm_mapHolder_le ..).trans (pow_le_one₀ (norm_nonneg _) hf)

theorem norm_mapHolder (hq : q ≠ 0) (he : ∀ x, ‖φ x‖ = ‖x‖^q) (f) :
    ‖mapHolder φ hφ f‖ = ‖f‖^q := by
  have : ‖f‖ ≤ ‖mapHolder φ hφ f‖^((q : ℝ)⁻¹) := by
    refine norm_le_iff.mpr fun i => ?_
    rw [← Real.pow_rpow_inv_natCast (norm_nonneg (coeff i f)) hq, ← he, ← coeff_mapHolder φ hφ]
    exact Real.rpow_le_rpow (norm_nonneg _) (norm_coeff_le ..) (by positivity)
  exact le_antisymm (norm_mapHolder_le ..)
    ((pow_le_pow_left₀ (norm_nonneg _) this _).trans_eq
      (Real.rpow_inv_natCast_pow (norm_nonneg _) hq))

theorem continuous_mapHolder (hq : q ≠ 0) : Continuous (mapHolder φ hφ) := by
  apply continuous_of_continuousAt_zero
  rw [ContinuousAt, map_zero]
  apply squeeze_zero_norm (norm_mapHolder_le φ hφ)
  simpa [hq] using! ((continuous_id' (X := BoundedSeries R)).norm.pow q).tendsto 0

theorem IsPolynomial.mapHolder {f} (hf : IsPolynomial f) : IsPolynomial (mapHolder φ hφ f) := by
  obtain ⟨p,rfl⟩ := hf
  rw [mapHolder_ofPolynomial]
  exact isPolynomial_ofPolynomial _

theorem IsTate.mapHolder {f} (hf : IsTate f) (hq : q ≠ 0) : IsTate (mapHolder φ hφ f) :=
  hf.apply_continuous _ (continuous_mapHolder φ hφ hq) (by simp [isTate_C]) (by simp [isTate_X])

theorem isPolynomial_mapHolder_iff (he : Function.Injective φ) (f) :
    IsPolynomial (mapHolder φ hφ f) ↔ IsPolynomial f := by
  simp [isPolynomial_iff_coeff, map_eq_zero_iff _ he]

theorem isTate_mapHolder_iff (hq : q ≠ 0) (he : ∀ x, ‖φ x‖ = ‖x‖^q) (f) :
    IsTate (mapHolder φ hφ f) ↔ IsTate f := by
  constructor
  · rw [isTate_iff_norm, isTate_iff_norm]
    intro h
    simp only [coeff_mapHolder, he] at h
    rw [Metric.tendsto_nhds] at h ⊢
    intro ε hε
    filter_upwards [h _ (pow_pos hε q)] with i hi
    rw [Real.dist_0_eq_abs, abs_of_nonneg (by positivity)] at hi ⊢
    exact lt_of_not_ge fun hh => hi.not_ge (pow_le_pow_left₀ hε.le hh q)
  · intro h
    exact h.mapHolder φ hφ hq

theorem mapHolder_reparam {x : BoundedSeries R}
    (hx : constantCoeff x = 0) (hx' : ‖x‖ ≤ 1) (f) :
    mapHolder φ hφ (reparam x f) = reparam (mapHolder φ hφ x) (mapHolder φ hφ f) := by
  apply toPowerSeries_injective
  rw [toPowerSeries_reparam (x := mapHolder φ hφ x) (by simp [hx]) (norm_mapHolder_le_one _ _ hx'),
    toPowerSeries_mapHolder, toPowerSeries_reparam hx hx',
    PowerSeries.map_reparam φ (show PowerSeries.constantCoeff (toPowerSeries x) = 0 from hx)]
  rfl

theorem mapHolder_translate (f) :
    mapHolder (mapHolder φ hφ) (norm_mapHolder_le φ hφ) (translate f) =
      translate (mapHolder φ hφ f) :=
  ext fun _ => ext (by simp [coeff_coeff_translate])

end

/-! ### Frobenius twist -/

variable (p : ℕ) [Fact p.Prime] [CharP R p]

private theorem prime_pow_ne_zero (n : ℕ) : p^n ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero

omit [IsUltrametricDist R] in
theorem norm_iterateFrobenius_le (n : ℕ) (x : R) :
    ‖iterateFrobenius R p n x‖ ≤ ‖x‖^(p^n) := by
  rw [iterateFrobenius_def]
  exact norm_pow_le' _ (Nat.pos_of_ne_zero (prime_pow_ne_zero p n))

/-- Apply the `n`-fold Frobenius to each coefficient, keeping the variable fixed. -/
def mapFrobenius (n : ℕ) : BoundedSeries R →+* BoundedSeries R :=
  mapHolder _ (norm_iterateFrobenius_le p n)

variable (n : ℕ)

@[simp] theorem toPowerSeries_mapFrobenius (f : BoundedSeries R) :
    toPowerSeries (mapFrobenius p n f) =
      PowerSeries.map (iterateFrobenius R p n) (toPowerSeries f) := rfl

@[simp] theorem coeff_mapFrobenius (i) (f : BoundedSeries R) :
    coeff i (mapFrobenius p n f) = coeff i f ^ (p^n) :=
  iterateFrobenius_def ..

@[simp] theorem constantCoeff_mapFrobenius (f : BoundedSeries R) :
    constantCoeff (mapFrobenius p n f) = constantCoeff f ^ (p^n) :=
  iterateFrobenius_def ..

@[simp] theorem mapFrobenius_C (a : R) : mapFrobenius p n (C a) = C (a^(p^n)) := by
  rw [mapFrobenius, mapHolder_C, iterateFrobenius_def]

@[simp] theorem mapFrobenius_X : mapFrobenius p n (X : BoundedSeries R) = X := mapHolder_X ..

@[simp] theorem mapFrobenius_ofPolynomial (f : Polynomial R) :
    mapFrobenius p n (ofPolynomial f) = ofPolynomial (f.map (iterateFrobenius R p n)) :=
  mapHolder_ofPolynomial ..

theorem norm_mapFrobenius_le (f : BoundedSeries R) : ‖mapFrobenius p n f‖ ≤ ‖f‖^(p^n) :=
  norm_mapHolder_le ..

theorem norm_mapFrobenius_le_one {f : BoundedSeries R} (hf : ‖f‖ ≤ 1) : ‖mapFrobenius p n f‖ ≤ 1 :=
  norm_mapHolder_le_one _ _ hf

theorem continuous_mapFrobenius : Continuous (mapFrobenius (R := R) p n) :=
  continuous_mapHolder _ _ (prime_pow_ne_zero p n)

theorem IsPolynomial.mapFrobenius {f : BoundedSeries R} (hf : IsPolynomial f) :
    IsPolynomial (mapFrobenius p n f) := hf.mapHolder ..

theorem IsTate.mapFrobenius {f : BoundedSeries R} (hf : IsTate f) : IsTate (mapFrobenius p n f) :=
  hf.mapHolder _ _ (prime_pow_ne_zero p n)

theorem mapFrobenius_reparam {x : BoundedSeries R}
    (hx : constantCoeff x = 0) (hx' : ‖x‖ ≤ 1) (f) :
    mapFrobenius p n (reparam x f) = reparam (mapFrobenius p n x) (mapFrobenius p n f) :=
  mapHolder_reparam _ _ hx hx' f

theorem reparam_X_pow_mapFrobenius [NormOneLeOne R] (f : BoundedSeries R) :
    reparam (X^(p^n)) (mapFrobenius p n f) = f^(p^n) := by
  apply toPowerSeries_injective
  rw [toPowerSeries_reparam_X_pow (prime_pow_ne_zero p n), map_pow, toPowerSeries_mapFrobenius,
    ← PowerSeries.reparam_X_pow, PowerSeries.reparam_map_iterateFrobenius]

theorem coeff_pow_prime_pow (f : BoundedSeries R) (i) :
    coeff i (f^(p^n)) =
      if p^n ∣ i then coeff (i / p^n) f ^ (p^n) else 0 := by
  rw [← coeff_toPowerSeries, map_pow, OAI.RingTheory.PowerSeries.coeff_char_pow_iterate,
    coeff_toPowerSeries]

@[simp] theorem mapFrobenius_zero : mapFrobenius (R := R) p 0 = RingHom.id _ :=
  RingHom.ext fun _ => ext (by simp)

theorem mapFrobenius_add (m : ℕ) (f : BoundedSeries R) :
    mapFrobenius p (n+m) f = mapFrobenius p n (mapFrobenius p m f) :=
  ext (by simp [pow_add, pow_mul'])

theorem mapFrobenius_commutes [CharP S p] (φ : R →+*₁ S) (f) :
    map φ (mapFrobenius p n f) = mapFrobenius p n (map φ f) :=
  ext (by simp)

variable [NormMulClass R]

omit [IsUltrametricDist R] in
private theorem norm_iterateFrobenius (x : R) :
    ‖iterateFrobenius R p n x‖ = ‖x‖^(p^n) := by
  rw [iterateFrobenius_def]
  suffices ∀ m : ℕ, ‖x^(m+1)‖ = ‖x‖^(m+1) by
    obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (prime_pow_ne_zero p n)
    rw [hm]; exact this m
  intro m
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, norm_mul, ih, pow_succ _ (m+1)]

@[simp] theorem norm_mapFrobenius (f : BoundedSeries R) : ‖mapFrobenius p n f‖ = ‖f‖^(p^n) :=
  norm_mapHolder _ _ (prime_pow_ne_zero p n) (norm_iterateFrobenius p n) f

theorem mapFrobenius_injective : Function.Injective (mapFrobenius (R := R) p n) :=
  (injective_iff_map_eq_zero _).mpr fun f hf => by
    by_contra hn
    have : ‖mapFrobenius p n f‖ ≠ 0 := (norm_mapFrobenius _ _ _).trans_ne
      (pow_ne_zero _ (norm_ne_zero_iff.mpr hn))
    exact this (by rw [hf, norm_zero])

theorem isTate_mapFrobenius_iff (f : BoundedSeries R) : IsTate (mapFrobenius p n f) ↔ IsTate f :=
  isTate_mapHolder_iff _ _ (prime_pow_ne_zero p n) (norm_iterateFrobenius p n) f

theorem isPolynomial_mapFrobenius_iff (f : BoundedSeries R) :
    IsPolynomial (mapFrobenius p n f) ↔ IsPolynomial f := by
  apply isPolynomial_mapHolder_iff
  intro a b h
  have : C a = C b := (mapFrobenius_injective p n) (by
    rw [mapFrobenius, mapHolder_C, mapHolder_C, h])
  exact MvBoundedSeries.C_injective this

end CoefficientMaps

end OAI.Analysis.Nonarchimedean.BoundedSeries
