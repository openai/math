module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import Mathlib.LinearAlgebra.Determinant

/-!
# Oscillatory integrals in the Zoom calculus

* `NonstationaryZ` recognizes microscopic cancellation via analytic arcs.
* `volumeZ_eq_zero_of_nonstationary`: sharp nonstationary phase, no
  uniformity hypotheses on scales or frequencies.
* `fresnelZ`: normalized Fresnel integral; determinant gives its magnitude.
* `stationaryZ`: stationary phase with exact power exponents; a central
  value approximation and nonstationarity off the core suffice.

Use `[OscTheory]` for the main theorems.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

set_option autoImplicit false
noncomputable section

-- Speed up common typeclass searches on abstract Cartesian variables.

attribute [local instance 1001] AddCommGroup.toAddCommMonoid

section Defs
variable [Zoom]
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

/-- Nonstationarity at `x`: modulation by a linear frequency, faster
than the scale of observation, leaves an amplitude regular on the associated
disc. Observation scale can be `q` or finer. -/
@[expose] def NonstationaryZ {B : Type} [SMul KC B] [Arcs B] (q : ℝ)
    (f : A → B) (x : A) : Prop :=
  ∃ r ≥ q, ∃ ξ : A, ¬ Price (-r) ξ ∧
    Hol (fun y => KC.phase (-pairZ ξ y) • f y) (disc r x)

/-- Unimodular symmetric Hessian (in price). -/
structure MorseZ (H : A →ₗ[K] A) : Prop where
  symm (x y : A) : pairZ (H x) y = pairZ x (H y)
  price_zero (x : A) : Price 0 (H x) ↔ Price 0 x

/-- Quadratic form with given Hessian (when symmetric). -/
@[expose] def quadZ (H : A →ₗ[K] A) (x : A) : K :=
  pairZ (H x) x / 2

/-- A smooth cutoff on a coordinate ball, with plateau. -/
def radialCutZ (r : ℝ) (x : A) : K :=
  let y := mon (-r) • x
  K.smoothTransition (2 - pairZ y y)

theorem radialCutZ_eq (r : ℝ) (x : A) :
    radialCutZ r x = K.smoothTransition (2 - pairZ (mon (-r) • x) (mon (-r) • x)) := by rfl

/-- Fresnel integral, normalized with the `fourierScale`. -/
def fresnelZ (H : A →ₗ[K] A) : KC :=
  fourierScale A • ∫ᶻ x, radialCutZ (-1) x • KC.phase (quadZ H x)

theorem fresnelZ_eq (H : A →ₗ[K] A) :
    fresnelZ H = fourierScale A • ∫ᶻ x, radialCutZ (-1) x • KC.phase (quadZ H x) := by rfl

end Defs

/-! ## Contract -/

local macro "∀shape " A:ident ", " e:term : term =>
  `(∀ {$A : Type} [AddCommGroup $A] [Module K $A] [Prices $A] [Arcs $A] [Cart $A], $e)
local macro "∀cart " A:ident R:ident ", " e:term : term =>
  `(∀shape $A, ∀ {$R : Type}
      [Reps $A $R] [AddCommGroup $R] [Module ℝ $R] [RepsCart $A $R], $e)
local macro "∀ccart " A:ident R:ident ", " e:term : term =>
  `(∀cart $A $R, ∀ [Module KC $A] [IsScalarTower K KC $A], $e)

/-- Oscillatory integral results. -/
class OscTheory : Prop where
  /-- Nonlinear phase. On an ambient `r` disc, phase variation costs
  `-p`. Thus quadratic and higher variation is slow on `q` scale if
  `0 ≤ p + 2 * (q-r)`. A sufficiently large first derivative gives
  nonstationarity, also after multiplying by any amplitude regular there.

  No liftability needed for this test. -/
  nonstationaryZ_of_phase : ∀ [Zoom], ∀shape A, ∀shape B, ∀ [Module KC B]
      [IsScalarTower K KC B] {φ : A → K} {f : A → B} {x : A} {p q r : ℝ},
    r ≤ q → 0 ≤ p + 2 * (q - r) →
    Hol φ (disc r x) → (∀ y ∈ disc r x, Price p (φ y - φ x)) →
    Hol f (disc q x) →
    ∀ {v}, Price 0 v → ¬ Price (-q) (difZ φ x v) →
    NonstationaryZ q (fun y => KC.phase (φ y) • f y) x

  /-- Sharp nonstationary phase, quantitative. Suppose `f` supported in a
  price ball. At each point of that ball where `f` is too large, nonstationary
  at some scale (possibly different at every point). -/
  price_volumeZ_of_nonstationary : ∀ [Zoom], ∀cart A R, ∀ccart B S,
    ∀ {f : A → B} {c : A} {a s : ℝ},
    Lifts f → (∀ x, f x ≠ 0 → Price s (x - c)) →
    (∀ x, ¬ Price a (f x) → ∃ q, NonstationaryZ q f x) →
    Price (a + Nat.card (Cart.Index A) * s) (∫ᶻ x, f x)

  /-- Fresnel independence of cutoff. -/
  fresnelZ_eq_volume : ∀ [Zoom], ∀cart A R, ∀ {H : A →ₗ[K] A},
    MorseZ H → ∀ {χ : A → K}, Lifts χ → BoundSupportZ χ →
    (∀ x, Hol χ (disc 0 x)) →
    (∀ x, Price 0 x → χ x = 1) →
    fresnelZ H = fourierScale A • ∫ᶻ x, χ x • KC.phase (quadZ H x)

  /-- Fresnel normalization. -/
  normSq_fresnelZ : ∀ [Zoom], ∀cart A R, ∀ {H : A →ₗ[K] A},
    MorseZ H → KC.normSq (fresnelZ H) = |LinearMap.det H|⁻¹

  /-- Fresnel stability. -/
  price_sub_fresnelZ : ∀ [Zoom], ∀cart A R, ∀ {H H' : A →ₗ[K] A} {p : ℝ},
    MorseZ H → MorseZ H' → (∀ x, Price 0 x → Price p (H x - H' x)) →
    Price p (fresnelZ H - fresnelZ H')

  liftsOn_fresnelZ : ∀ [Zoom], ∀cart A R, ∀ {D T : Type} [Reps D T]
      {H : D → A →ₗ[K] A} {s : Set D},
    (∀ x, LiftsOn (fun d => H d x) s) →
    LiftsOn (fun d => fresnelZ (H d)) s

  /-- Stationary phase with central value `b` (usually take `b=f x`).
  On the stationary core of price `t`, require an approximation by
  `b` times the quadratic oscillation. Everywhere else in support,
  require nonstationarity at scale `t` or finer. -/
  stationaryZ : ∀ [Zoom], ∀cart A R, ∀ccart B S,
    ∀ {f : A → B} {x : A} {H : A →ₗ[K] A} {τ : K} {t a : ℝ} {b : B},
    Lifts f → BoundSupportZ f → MorseZ H → ExactPrice t τ →
    (∀ y, Price t (y - x) →
      Price a (f y - KC.phase (quadZ H (τ⁻¹ • (y - x))) • b)) →
    (∀ y, f y ≠ 0 → ¬ Price t (y - x) → NonstationaryZ t f y) →
    Price a ((fourierScale A / |τ| ^ Nat.card (Cart.Index A)) • (∫ᶻ y, f y)
      - fresnelZ H • b)

export OscTheory (
  nonstationaryZ_of_phase
  price_volumeZ_of_nonstationary
  fresnelZ_eq_volume
  normSq_fresnelZ
  price_sub_fresnelZ
  liftsOn_fresnelZ
  stationaryZ)

variable [Zoom]
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {p q r : ℝ} {x y : A}

/-! ## Radial cutoffs -/

theorem radialCutZ_nonneg (r : ℝ) (x : A) : 0 ≤ radialCutZ r x :=
  K.smoothTransition.nonneg _

theorem radialCutZ_le_one (r : ℝ) (x : A) : radialCutZ r x ≤ 1 :=
  K.smoothTransition.le_one _

theorem price_radialCutZ (r : ℝ) (x : A) : Price 0 (radialCutZ r x) :=
  Price.smoothTransition _

theorem radialCutZ_one (h : High r x) : radialCutZ r x = 1 := by
  have hy : High 0 (mon (-r) • x) := neg_add_cancel r ▸ (Price.mon (-r)).smul_high h
  have hq : High 0 (pairZ (mon (-r) • x) (mon (-r) • x)) :=
    zero_add (0 : ℝ) ▸ high_pairZ_self.mpr hy
  rw [radialCutZ_eq]
  apply K.smoothTransition.one_of_one_le
  rw [le_sub_comm, show (2:K) - 1 = 1 by ring]
  simpa only [mon_zero] using le_of_lt ((le_abs_self _).trans_lt hq.abs_lt_mon)

@[simp] theorem radialCutZ_zero (r : ℝ) : radialCutZ r (0 : A) = 1 := radialCutZ_one High.zero

theorem radialCutZ_support (h : radialCutZ r x ≠ 0) : Price r x := by
  have hp : pairZ (mon (-r) • x) (mon (-r) • x) < 2 := by
    by_contra! ge
    exact h (K.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ge))
  have hy : Price 0 (mon (-r) • x) := by
    rw [← price_pairZ_self, add_zero]
    have h2 : Price 0 (2 : K) := by simpa using (Price.natCast 2 : Price 0 (_ : K))
    exact h2.of_abs_le <| (abs_of_nonneg (pairZ_self_nonneg _)).le.trans
      (hp.le.trans (le_abs_self _))
  simpa only [mon_neg, smul_inv_smul₀ (mon_pos r).ne', add_zero] using (Price.mon r).smul hy

@[simp] theorem radialCutZ_neg (r : ℝ) (x : A) : radialCutZ r (-x) = radialCutZ r x := by
  simp [radialCutZ_eq]

theorem lifts_radialCutZ {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
    (r : ℝ) : Lifts (radialCutZ (A := A) r) := by
  have h : Lifts (fun x : A => mon (-r) • x) := LiftsOn.smul (.const _) .id
  exact ((LiftsOn.const 2).sub (h.pairZ h)).smoothTransition

theorem hol_radialCutZ [ArcTheory] [ElemTheory] (r : ℝ) (x : A) :
    Hol (radialCutZ r) (disc r x) := by
  by_cases hx : Price r x
  · have h : Hol (fun y => mon (-r) • y) (disc r x) := Hol.smul (.const _) .id
    let p (y : A) := 2 - pairZ (mon (-r) • y) (mon (-r) • y)
    have hp : Hol p (disc r x) := (Hol.const _).sub (h.bilinear h pairZLinear)
    apply (hol_smoothTransition (p x)).comp hp (hp.mapsTo_disc ?_)
    intro y hy
    have hy' := (Price.mon (-r)).smul ((mem_disc.mp hy).price.add hx)
    rw [sub_add_cancel, neg_add_cancel] at hy'
    have h2 : Price 0 (2 : K) := by simpa using (Price.natCast 2 : Price 0 (_ : K))
    exact h2.sub (add_zero (0 : ℝ) ▸ price_pairZ_self.mpr hy')
  · refine (Hol.const 0).congr ?_
    intro y hy
    symm
    by_contra h
    have := (mem_disc.mp hy).price.sub_symm.add (radialCutZ_support h)
    rw [sub_add_cancel] at this
    exact hx this

theorem phaseBand_radialCutZ [ArcTheory] [ElemTheory]
    {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R] (r : ℝ) :
    PhaseBand (-r) r (radialCutZ (A := A) r) :=
  ⟨lifts_radialCutZ r, by rw [neg_neg]; exact fun _ => radialCutZ_support, hol_radialCutZ r⟩

/-! ## Nonstationarity -/

section Basic

variable {B : Type} [SMul KC B] [Arcs B] {f g : A → B}

theorem NonstationaryZ.mono (hf : NonstationaryZ q f x) (hp : p ≤ q) :
    NonstationaryZ p f x :=
  let ⟨_, hr, h⟩ := hf
  ⟨_, hp.trans hr, h⟩

theorem NonstationaryZ.of_demod {ξ : A} (hξ : ¬ Price (-q) ξ)
    (h : Hol (fun y => KC.phase (-pairZ ξ y) • f y) (disc q x)) :
    NonstationaryZ q f x :=
  ⟨q, le_rfl, ξ, hξ, h⟩

theorem NonstationaryZ.congr (hf : NonstationaryZ q f x)
    (hfg : Set.EqOn f g (disc q x)) : NonstationaryZ q g x := by
  obtain ⟨r, hr, ξ, hξ, hf⟩ := hf
  exact ⟨r, hr, ξ, hξ, hf.congr (fun y hy =>
    congrArg (KC.phase (-pairZ ξ y) • ·) (hfg (disc_anti hr hy)))⟩

theorem NonstationaryZ.of_demod_k {f : K → B} {x ξ : K}
    (hξ : ¬ Price (-q) ξ)
    (h : Hol (fun y => KC.phase (-ξ * y) • f y) (disc q x)) :
    NonstationaryZ q f x :=
  .of_demod hξ (by simpa only [pairZ_k, neg_mul] using h)

end Basic

section Nonstationary
variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [Module KC B] [IsScalarTower K KC B] {f : A → B}

theorem NonstationaryZ.smul {c : A → K} (hf : NonstationaryZ q f x)
    (hc : Hol c (disc q x)) : NonstationaryZ q (fun y => c y • f y) x := by
  obtain ⟨r, hr, ξ, hξ, hf⟩ := hf
  refine ⟨r, hr, ξ, hξ, ?_⟩
  exact ((hc.mono (disc_anti hr)).smul hf).congr (fun _ _ => smul_comm ..)

theorem NonstationaryZ.csmul {c : A → KC} (hf : NonstationaryZ q f x)
    (hc : Hol c (disc q x)) : NonstationaryZ q (fun y => c y • f y) x := by
  obtain ⟨r, hr, ξ, hξ, hf⟩ := hf
  refine ⟨r, hr, ξ, hξ, ?_⟩
  exact ((hc.mono (disc_anti hr)).smul' hf).congr (fun _ _ => smul_comm ..)

variable {R S : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
  [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]

/-- Sharp nonstationary phase. -/
theorem volumeZ_eq_zero_of_nonstationary [OscTheory]
    (hf : Lifts f) (hs : BoundSupportZ f)
    (hn : ∀ x, f x ≠ 0 → ∃ q, NonstationaryZ q f x) :
    ∫ᶻ x, f x = 0 := by
  obtain ⟨s, hs⟩ := hs
  apply zero_of_price
  intro p
  rw [← sub_add_cancel p (Nat.card (Cart.Index A) * s)]
  exact price_volumeZ_of_nonstationary hf (c := 0)
    (by simpa only [sub_zero] using hs)
    (fun x h => hn x <| fun e => h (e ▸ Price.zero))

end Nonstationary

/-! ## Hessian algebra -/

variable {H H' : A →ₗ[K] A}

@[simp] theorem quadZ_zero (H : A →ₗ[K] A) : quadZ H 0 = 0 := by
  simp [quadZ]

@[simp] theorem quadZ_neg (H : A →ₗ[K] A) (x : A) : quadZ H (-x) = quadZ H x := by
  simp [quadZ]

theorem quadZ_smul (H : A →ₗ[K] A) (c : K) (x : A) : quadZ H (c • x) = c^2 * quadZ H x := by
  simp only [quadZ, map_smul, pairZ_smul_left, pairZ_smul_right]
  ring

namespace MorseZ

theorem quadZ_add (h : MorseZ H) (x y : A) :
    quadZ H (x+y) = quadZ H x + pairZ (H x) y + quadZ H y := by
  simp only [quadZ, map_add, pairZ_add_left, pairZ_add_right]
  rw [h.symm y x, pairZ_comm y (H x)]
  ring

private theorem price_rescale_iff (x : A) (p : ℝ) :
    Price 0 (mon (-p) • x) ↔ Price p x := by
  constructor
  · intro hx
    simpa only [add_zero, mon_neg, smul_inv_smul₀ (mon_pos p).ne']
      using (Price.mon p).smul hx
  · intro hx
    simpa only [neg_add_cancel] using (Price.mon (-p)).smul hx

theorem price_iff (h : MorseZ H) : Price p (H x) ↔ Price p x := by
  simpa only [map_smul, price_rescale_iff] using h.price_zero (mon (-p) • x)

theorem high_iff (h : MorseZ H) : High p (H x) ↔ High p x := by
  simp only [High, h.price_iff]

theorem price_quadZ (h : MorseZ H) (hx : Price p x) :
    Price (p+p) (quadZ H x) := by
  have htwo : ExactPrice 0 (2 : K) := by
    simpa only [map_ofNat] using ExactPrice.real (c := 2) (by norm_num)
  rw [quadZ, div_eq_mul_inv]
  simpa only [neg_zero, add_zero] using
    ((h.price_iff.mpr hx).pairZ hx).mul htwo.inv.price

theorem bijective (h : MorseZ H) : Function.Bijective H := by
  have hinj : Function.Injective H := by
    intro x y hxy
    rw [← sub_eq_zero]
    apply zero_of_price
    intro p
    rw [← h.price_iff, map_sub, hxy, sub_self]
    exact Price.zero
  let : FiniteDimensional K A := Cart.coord.symm.finiteDimensional
  exact ⟨hinj, LinearMap.surjective_of_injective hinj⟩

/-- Linear equivalence given by the Hessian. -/
@[expose] def equiv (h : MorseZ H) : A ≃ₗ[K] A :=
  LinearEquiv.ofBijective H h.bijective

theorem equiv_apply (h : MorseZ H) (x) : h.equiv x = H x := rfl

@[simp] theorem equiv_apply_symm (h : MorseZ H) (y) : H (h.equiv.symm y) = y :=
  h.equiv.apply_symm_apply _

@[simp] theorem equiv_symm_apply (h : MorseZ H) (x) : h.equiv.symm (H x) = x :=
  h.equiv.symm_apply_apply _

theorem inv (h : MorseZ H) : MorseZ h.equiv.symm.toLinearMap where
  symm x y := by
    simpa only [h.equiv_apply_symm] using! (h.symm (h.equiv.symm x) (h.equiv.symm y)).symm
  price_zero x := by
    simpa only [h.equiv_apply_symm] using! (h.price_zero (h.equiv.symm x)).symm

/-- Stability of the Morse condition under positive-price perturbation. -/
theorem nearby (h : MorseZ H) (hs : ∀ x y, pairZ (H' x) y = pairZ x (H' y))
    (hn : ∀ x, Price 0 x → High 0 (H x - H' x)) : MorseZ H' where
  symm := hs
  price_zero x := by
    by_cases hx : x = 0
    · rw [hx, map_zero]
    obtain ⟨p, hp⟩ := exists_exact hx
    have hdiff : High p (H x - H' x) := by
      have := (Price.mon p).smul_high (hn _ ((price_rescale_iff x p).mpr hp.price))
      rwa [add_zero, map_smul, map_smul, ← smul_sub, mon_neg,
          smul_inv_smul₀ (mon_pos p).ne'] at this
    have hHx : ExactPrice p (H x) :=
      ⟨h.price_iff.mpr hp.price, fun g => hp.low (h.high_iff.mp g)⟩
    have hH' := hHx.sub hdiff
    rw [sub_sub_cancel] at hH'
    exact hH'.price_iff.trans hp.price_iff.symm

/-! ### Determinant criterion -/

open scoped Matrix

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι K}

private theorem price_det_matrix (h : Price 0 M) : Price 0 M.det := by
  rw [Matrix.det_apply']
  apply Price.sum
  intro σ _
  have hp : Price 0 (∏ i, M (σ i) i) := by
    simpa only [Finset.sum_const_zero] using
      Price.prod (s := Finset.univ) (fun i _ => h.entry (σ i) i)
  simpa only [add_zero] using (Price.intCast (σ.sign : ℤ)).mul hp

private theorem price_of_mulVec (h : Price 0 M) (hd : Low 0 M.det)
    {v : ι → K} (hv : Price 0 (M *ᵥ v)) : Price 0 v := by
  have ha : Price 0 M.adjugate := by
    apply price_matrix_iff.mpr
    intro i j
    rw [Matrix.adjugate_apply]
    apply price_det_matrix
    apply price_matrix_iff.mpr
    intro l k
    rw [Matrix.updateRow_apply, Pi.single_apply]
    split
    · split
      · exact Price.one
      · exact Price.zero
    · exact h.entry l k
  have := hd.inv.smul (ha.mulVec hv)
  rwa [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
    Matrix.one_mulVec, inv_smul_smul₀ hd.ne_zero, neg_zero, add_zero, add_zero] at this
end

private theorem det_aux (T : A →ₗ[K] A) (hp : ∀ x, Price 0 x → Price 0 (T x)) :
    Price 0 (LinearMap.det T) ∧
    (Low 0 (LinearMap.det T) → ∀ x, Price 0 (T x) → Price 0 x) := by
  classical
  let := Fintype.ofFinite (Cart.Index A)
  let e := Cart.coord (A := A)
  let J := e.toLinearMap.comp (T.comp e.symm.toLinearMap)
  let M := LinearMap.toMatrix' J
  have he (x) : Price 0 (e x) ↔ Price 0 x := Cart.price_iff.symm
  have hM : Price 0 M := by
    apply price_matrix_iff.mpr
    intro i j
    rw [show M = LinearMap.toMatrix' J from rfl, LinearMap.toMatrix'_apply]
    refine Price.apply ((he _).mpr (hp _ ((he _).mp ?_))) i
    change Price 0 (e (e.symm _))
    rw [e.apply_symm_apply]
    intro k
    rw [Pi.single_apply]
    split
    · exact Price.one
    · exact Price.zero
  have hdet : M.det = LinearMap.det T :=
    (LinearMap.det_toMatrix' J).trans (LinearMap.det_conj T e)
  rw [← hdet]
  refine ⟨price_det_matrix hM, fun hd x hx => (he x).mp <| price_of_mulVec hM hd ?_⟩
  rw [show M = LinearMap.toMatrix' J from rfl, LinearMap.toMatrix'_mulVec]
  change Price 0 (e (T (e.symm (e x))))
  rwa [he, e.symm_apply_apply]

theorem of_det (hs : ∀ x y, pairZ (H x) y = pairZ x (H y))
    (hp : ∀ x, Price 0 x → Price 0 (H x)) (hd : Low 0 (LinearMap.det H)) :
    MorseZ H :=
  ⟨hs, fun x => ⟨(det_aux H hp).2 hd x, hp x⟩⟩

theorem of_matrix {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι K}
    (hs : M.IsSymm) (hp : Price 0 M) (hd : Low 0 M.det) :
    MorseZ (Matrix.toLin' M) := by
  apply of_det
  · intro x y
    simp only [pairZ_pi, pairZ_k]
    change dotProduct (M *ᵥ x) y = dotProduct x (M *ᵥ y)
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hs.eq]
  · intro x hx
    exact zero_add (0 : ℝ) ▸ hp.mulVec hx
  · rwa [LinearMap.det_toLin']

theorem exactPrice_det (h : MorseZ H) : ExactPrice 0 (LinearMap.det H) := by
  let J := h.equiv.symm.toLinearMap
  have hp := (det_aux H (fun x => (h.price_zero x).mpr)).1
  have hp' := (det_aux J (fun x => (h.inv.price_zero x).mpr)).1
  have hid : H.comp J = LinearMap.id :=
    LinearMap.ext fun x => h.equiv_apply_symm x
  refine ⟨hp, fun high => ?_⟩
  have := high.mul_price hp'
  rw [add_zero, ← LinearMap.det_comp, hid, LinearMap.det_id] at this
  exact ExactPrice.one.low this

theorem exactPrice_fresnelZ [OscTheory]
    {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
    (h : MorseZ H) : ExactPrice 0 (fresnelZ H) := by
  have hs : ExactPrice 0 (KC.normSq (fresnelZ H)) := by
    rw [normSq_fresnelZ h]
    exact neg_zero (G := ℝ) ▸ h.exactPrice_det.abs.inv
  have hn : fresnelZ H ≠ 0 := fun e => hs.ne_zero (by rw [e]; simp)
  obtain ⟨p, hp⟩ := exists_exact hn
  have e := hp.normSq.uniq hs
  exact (show p = 0 by linarith only [e]) ▸ hp

end MorseZ

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc
