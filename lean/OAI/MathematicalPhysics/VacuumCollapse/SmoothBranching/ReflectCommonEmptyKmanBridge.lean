module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonKVec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyFrameNorm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferFilterAPI

/-!
# Zoom manifold calculus: transfer and integration

Sphere fields have the same smooth transfer dictionary as Cartesian
fields. This API also supports the converse practice of using raw
smooth models even to prove results entirely *within* symbolic calculus
(such as integration by parts).

* `KAreaRender`: real readings of spherical integrals;
  `KAreaSym`, `KAreaPolar`, `KAreaDetect`, `KAreaPrice`: tools for
  working purely symbolically.
* `KAnnulus`: radial volume integrals.
* `KFrameIBP`: brackets and boundary flux.
* `KFrameTransfer`: the dictionary. For example with `eBridge`
  (the ESU frame):
  - `TameE` raw model → symbolic shadow; raw `Ederivs` read
    `kEderivs` of any matching symbol.
  - On a ball, `RateE` ↔ holomorphic with given price.
  - `RegularZ` → smooth tame model, using `realizeE`.
* `KPeriodize`: can also render with exact time-periodicity.

Overall contract `[KBridgeTheory]` for assembly.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

public section
noncomputable section

namespace ADS

open Ultra ZoomCalc MeasureTheory
open scoped Matrix ContDiff

local macro "∀Space " S:ident ", " t:term : term =>
  `(∀ {$S : Type} [NormedAddCommGroup $S] [NormedSpace ℝ $S], $t)

local macro "∀Cart " B:ident ", " t:term : term =>
  `(∀ {$B : Type} [AddCommGroup $B] [Module K $B] [Prices $B] [Arcs $B] [Cart $B], $t)

local macro "∀Norm " B:ident S:ident ", " t:term : term =>
  `(∀Cart $B, ∀Space $S, ∀ [Reps $B $S] [RepsCart $B $S], $t)

local macro "∀RepsCart " B:ident ", " t:term : term =>
  `(∀Cart $B, ∀ {raw : Type} [Reps $B raw] [AddCommGroup raw] [Module ℝ raw]
      [RepsCart $B raw], $t)

/-! ## Sphere measures -/

@[expose] def kCircle [Zoom] (θ : K) : KSph 1 :=
  ⟨arr2 θ.cos θ.sin, by
    rw [dotProduct, Fin.sum_univ_two, add_comm]
    change θ.sin * θ.sin + θ.cos * θ.cos = 1
    simpa only [sq] using K.sin_sq_add_cos_sq θ⟩

class KAreaRender : Prop where
  finite_kArea [Zoom] (n : ℕ) : (kArea n).Finite
  finite_kProb [Zoom] (n : ℕ) : (kProb n).Finite
  finite_kHalf3 [Zoom] : kHalf3.Finite

  reads_kArea [Zoom] : ∀Norm B S, ∀ {n : ℕ} {f : KSph n → B} {g : Hy (sph n → S)},
    ModelsOn f g Set.univ → Ev (Integrable g (sph.area n)) →
    Reads (integralZ (kArea n) f) (∫ x, g x ∂sph.area n)
  reads_kProb [Zoom] : ∀Norm B S, ∀ {n : ℕ} {f : KSph n → B} {g : Hy (sph n → S)},
    ModelsOn f g Set.univ → Ev (Integrable g (sph.prob n)) →
    Reads (integralZ (kProb n) f) (∫ x, g x ∂sph.prob n)
  /-- For the hemisphere, we only need agreement on raw points on the correct side. -/
  reads_kHalf3 [Zoom] : ∀Norm B S, ∀ {f : KS3 → B} {g : Hy (S3 → S)},
    (∀ q (x : Hy S3), Reads q x → Ev (0 ≤ S3.z x) → Reads (f q) (g x)) →
    Ev (IntegrableOn g {x | 0 ≤ S3.z x} area3) →
    Reads (integralZ kHalf3 f) (∫ x in {x | 0 ≤ S3.z x}, g x ∂area3)

  continuous_model_ksph [Zoom] : ∀Norm B S, ∀ {n : ℕ} {f : KSph n → B} {s}, LiftsOn f s →
    ∃ g : Hy (sph n → S), ModelsOn f g s ∧ Ev (Continuous g)

  kProb_integral [Zoom] : ∀RepsCart B, ∀ {n : ℕ} {f : KSph n → B}, Lifts f →
    integralZ (kProb n) f = (kArea n).mass⁻¹ • integralZ (kArea n) f

attribute [instance] KAreaRender.finite_kArea KAreaRender.finite_kProb KAreaRender.finite_kHalf3

export KAreaRender (
  reads_kArea reads_kProb reads_kHalf3 continuous_model_ksph kProb_integral)

class KAreaSym : Prop where
  kArea_comp_matrix [Zoom] : ∀RepsCart B, ∀ {n : ℕ} {f : KSph n → B}
      (M : Matrix (Fin (n+1)) (Fin (n+1)) K) (v : KSph n → KSph n), Lifts f →
    (∀ q, (v q).1 = M *ᵥ q.1) →
    (∫ᶻ q, f (v q) ∂kArea n) = integralZ (kArea n) f

  kArea3_mul_left [Zoom] : ∀RepsCart B, ∀ {f : KS3 → B} (p : KS3), Lifts f →
    (∫ᶻ q, f (p * q) ∂kArea3) = integralZ kArea3 f
  kArea3_mul_right [Zoom] : ∀RepsCart B, ∀ {f : KS3 → B} (p : KS3), Lifts f →
    (∫ᶻ q, f (q * p) ∂kArea3) = integralZ kArea3 f
  kArea3_inv [Zoom] : ∀RepsCart B, ∀ {f : KS3 → B}, Lifts f →
    (∫ᶻ q, f q⁻¹ ∂kArea3) = integralZ kArea3 f

  kArea3_split [Zoom] : ∀RepsCart B, ∀ {f : KS3 → B}, Lifts f →
    integralZ kArea3 f = integralZ kHalf3 f + ∫ᶻ q, f (KS3.mirror q) ∂kHalf3
  kArea3_split_neg [Zoom] : ∀RepsCart B, ∀ {f : KS3 → B}, Lifts f →
    integralZ kArea3 f = integralZ kHalf3 f + ∫ᶻ q, f (-q) ∂kHalf3
  kHalf3_inv [Zoom] : ∀RepsCart B, ∀ {f : KS3 → B}, LiftsOn f KS3.half →
    (∫ᶻ q, f q⁻¹ ∂kHalf3) = integralZ kHalf3 f
  kHalf3_comp_matrix [Zoom] : ∀RepsCart B, ∀ {f : KS3 → B}
      (M : Matrix (Fin 4) (Fin 4) K) (v : KS3 → KS3), LiftsOn f KS3.half →
    (∀ q, (v q).1 = M *ᵥ q.1) → (∀ q, KS3.z (v q) = KS3.z q) →
    (∫ᶻ q, f (v q) ∂kHalf3) = integralZ kHalf3 f

  kArea_neg [Zoom] : ∀RepsCart B, ∀ {n : ℕ} {f : KSph n → B}, Lifts f →
    (∫ᶻ q, f (-q) ∂kArea n) = integralZ (kArea n) f

export KAreaSym (kArea_comp_matrix kArea3_mul_left kArea3_mul_right kArea3_inv kArea3_split
  kArea3_split_neg kHalf3_inv kHalf3_comp_matrix kArea_neg)

class KAreaPolar : Prop where
  kArea1_circle [Zoom] : ∀RepsCart B, ∀ {f : KSph 1 → B}, Lifts f →
    integralZ (kArea 1) f = ∫ᶻ θ in 0..2 * K.pi, f (kCircle θ)
  kArea2_longitude [Zoom] : ∀RepsCart B, ∀ {f : KS2 → B}, Lifts f →
    integralZ kArea2 f = ∫ᶻ z in -1..1, ∫ᶻ θ in 0..2 * K.pi, f (KS2.longitude θ z)

  kArea3_polar [Zoom] : ∀RepsCart B, ∀ {f : KS3 → B}, Lifts f →
    integralZ kArea3 f = ∫ᶻ r in 0..K.pi, K.sin r ^ 2 • ∫ᶻ u, f (KS3.polar r u) ∂kArea2
  kHalf3_polar [Zoom] : ∀RepsCart B, ∀ {f : KS3 → B}, LiftsOn f KS3.half →
    integralZ kHalf3 f = ∫ᶻ r in 0..K.pi / 2, K.sin r ^ 2 • ∫ᶻ u, f (KS3.polar r u) ∂kArea2

  kArea_stereo [Zoom] : ∀RepsCart B, ∀ {n : ℕ} {f : KSph n → B} (b : Bool) (p : ℝ), Lifts f →
    (∀ q, f q ≠ 0 → Low p (KSph.denom b q)) →
    integralZ (kArea n) f = ∫ᶻ x, KSph.factor x ^ n • f (KSph.unstereo b x)

export KAreaPolar (kArea1_circle kArea2_longitude kArea3_polar kHalf3_polar kArea_stereo)

class KAreaPrice : Prop where
  kArea_price [Zoom] : ∀RepsCart B, ∀ {n : ℕ} {f : KSph n → B} {q : KSph n} {p r : ℝ},
    Lifts f → (∀ x, Price p (f x)) → (∀ x, f x ≠ 0 → kClose r x q) →
    Price (p + n * r) (integralZ (kArea n) f)

export KAreaPrice (kArea_price)

class KAreaDetect : Prop where
  kArea_pos [Zoom] {n : ℕ} {f : KSph n → K} {q} : Lifts f → (∀ q, 0 ≤ f q) → 0 < f q →
    0 < integralZ (kArea n) f
  kHalf3_pos [Zoom] {f : KS3 → K} {q} : LiftsOn f KS3.half → (∀ q ∈ KS3.half, 0 ≤ f q) →
    q ∈ KS3.half → 0 < f q → 0 < integralZ kHalf3 f

  kArea_detect [Zoom] : ∀RepsCart B, ∀ {n : ℕ} {f : KSph n → B}, Lifts f →
    (∀ h : KSph n → K, SmoothZ h Set.univ → (∫ᶻ q, h q • f q ∂kArea n) = 0) →
    f = 0
  kHalf3_detect [Zoom] : ∀RepsCart B, ∀ {f g : KS3 → B}, LiftsOn f KS3.half → LiftsOn g KS3.half →
    (∀ h : KS3 → K, SmoothZ h Set.univ →
      (∫ᶻ q, h q • f q ∂kHalf3) + (∫ᶻ q, h (-q) • g q ∂kHalf3) = 0) →
    ∀ q ∈ KS3.half, f q = 0 ∧ g q = 0

export KAreaDetect (kArea_pos kHalf3_pos kArea_detect kHalf3_detect)

/-! ## Radial integrals

For an annulus we use an explicit iterated integral, not a special measure. -/

class KAnnulus : Prop where
  reads_kAnnulus [Zoom] : ∀Norm B S, ∀ {n : ℕ} {f : (Fin (n+1) → K) → B} {a b : K}
      {g : Hy (V (n+1) → S)} {u v : Hy ℝ},
    Reads a u → Reads b v → Ev (0 ≤ u ∧ u ≤ v) →
    Ev (ContinuousOn g (rad ⁻¹' Set.Icc u v)) →
    (∀ x (y : Hy (V (n+1))), Reads x y → Ev (rad y ∈ Set.Icc u v) → Reads (f x) (g y)) →
    Reads (∫ᶻ r in a..b, r ^ n • ∫ᶻ q, f (r • q.1) ∂kArea n)
      (∫ y in rad ⁻¹' Set.Icc u v, g y)

  volumeZ_polar [Zoom] : ∀RepsCart B, ∀ {n : ℕ} {f : (Fin (n+1) → K) → B} {b : K},
    Lifts f → 0 ≤ b → (∀ x, b ≤ krad x → f x = 0) →
    integralZ volumeZ f = ∫ᶻ r in 0..b, r ^ n • ∫ᶻ q, f (r • q.1) ∂kArea n

  kAnnulus_div [Zoom] : ∀RepsCart B, ∀ {n : ℕ} {f : (Fin (n+1) → K) → Fin (n+1) → B}
      {a b : K}, SmoothZ f (krad ⁻¹' Set.Icc a b) → 0 ≤ a → a ≤ b →
    (∫ᶻ r in a..b, r ^ n • ∫ᶻ q, ∑ i, difZ f (r • q.1) (Pi.single i 1) i ∂kArea n) =
      b ^ n • (∫ᶻ q, ∑ i, q.1 i • f (b • q.1) i ∂kArea n) -
      a ^ n • (∫ᶻ q, ∑ i, q.1 i • f (a • q.1) i ∂kArea n)

export KAnnulus (reads_kAnnulus volumeZ_polar kAnnulus_div)

/-! ## Brackets and flux -/

class KFrameIBP : Prop where
  kQderiv_comm [Zoom] : ∀RepsCart B, ∀ {f : KS3 → B} {s x} (i j : Fin 3), SmoothZ f s → x ∈ s →
    kQderiv i (kQderiv j f) x - kQderiv j (kQderiv i f) x =
      ∑ k, K.real (-2 * eps3 i j k) • kQderiv k f x

  kRderiv_comm [Zoom] : ∀RepsCart B, ∀ {f : KS2 → B} {s x} (i j : Fin 3), SmoothZ f s → x ∈ s →
    kRderiv i (kRderiv j f) x - kRderiv j (kRderiv i f) x =
      ∑ k, K.real (-eps3 i j k) • kRderiv k f x
  kEderiv_comm [Zoom] : ∀RepsCart B, ∀ {f : KESU → B} {s x} (i j : Fin 4), SmoothZ f s → x ∈ s →
    kEderiv i (kEderiv j f) x - kEderiv j (kEderiv i f) x =
      ∑ k, K.real (bracketE i j k) • kEderiv k f x

  kArea3_kQderiv [Zoom] : ∀RepsCart B, ∀ {f : KS3 → B} (i : Fin 3),
    SmoothZ f Set.univ → integralZ kArea3 (kQderiv i f) = 0
  kHalf3_kQderiv [Zoom] : ∀RepsCart B, ∀ {f : KS3 → B} (i : Fin 3), SmoothZ f KS3.half →
    integralZ kHalf3 (kQderiv i f) = ∫ᶻ u, u.1 i • f (KS3.equator u) ∂kArea2
  kArea2_kRderiv [Zoom] : ∀RepsCart B, ∀ {f : KS2 → B} (i : Fin 3),
    SmoothZ f Set.univ → integralZ kArea2 (kRderiv i f) = 0

export KFrameIBP (kQderiv_comm kRderiv_comm kEderiv_comm kArea3_kQderiv kHalf3_kQderiv
  kArea2_kRderiv)

/-! ## Elementary consequences -/

section

variable [Zoom]

section

variable [KAreaRender]

theorem kArea_mass (n : ℕ) : (kArea n).mass = K.real ((sph.area n).real Set.univ) := by
  have h : ModelsOn (fun _ : KSph n => (1 : K)) (fun _ => (1 : ℝ)) Set.univ :=
    fun _ _ _ _ => .one
  refine (reads_kArea h (.of_forall (integrable_const _))).eq (.real _) (.of_forall ?_)
  intro
  simp only [integral_const, smul_eq_mul, mul_one]

theorem mass_kArea_pos (n : ℕ) : 0 < (kArea n).mass := by
  rw [kArea_mass, ← map_zero K.real]
  exact K.real_strictMono (ENNReal.toReal_pos sph.area_univ_pos.ne' (measure_ne_top _ _))

theorem exactPrice_mass_kArea (n : ℕ) : ExactPrice 0 (kArea n).mass := by
  rw [kArea_mass]
  exact .real (ENNReal.toReal_pos sph.area_univ_pos.ne' (measure_ne_top _ _)).ne'

theorem kArea2_mass : kArea2.mass = 4 * K.pi := by
  rw [kArea_mass, sph.area_two_real, map_mul, map_ofNat]
  rfl

theorem kArea3_mass : kArea3.mass = 2 * K.pi ^ 2 := by
  rw [kArea_mass, sph.area_three_real, map_mul, map_ofNat, map_pow]
  rfl

@[simp] theorem kProb_mass (n : ℕ) : (kProb n).mass = 1 := by
  rw [MeasureZ.mass, kProb_integral (LiftsOn.const _)]
  exact inv_mul_cancel₀ (mass_kArea_pos _).ne'

instance [GenericTheory] (n : ℕ) : (kArea n).Pos := pos_of_mass_nonneg (mass_kArea_pos _).le
instance [GenericTheory] (n : ℕ) : (kProb n).Pos := pos_of_mass_nonneg (by simp)

theorem compactZ_ks3_half : CompactZ KS3.half := MeasureZ.Finite.compact_set (μ := kHalf3)

variable [KAreaSym]

theorem kHalf3_mass : kHalf3.mass = K.pi ^ 2 := by
  have h : kArea3.mass = kHalf3.mass + kHalf3.mass := kArea3_split (LiftsOn.const 1)
  rwa [kArea3_mass, ← two_mul, mul_right_inj' (by norm_num : (2 : K) ≠ 0), eq_comm] at h

instance [GenericTheory] : kHalf3.Pos := pos_of_mass_nonneg (by rw [kHalf3_mass]; exact sq_nonneg _)

end

theorem kArea2_rotate [KAreaSym] : ∀RepsCart B, ∀ {f : KS2 → B} (q : KS3), Lifts f →
    (∫ᶻ u, f (KS2.rotate q u) ∂kArea2) = integralZ kArea2 f := by
  intros
  exact kArea_comp_matrix _ _ ‹_› (fun _ => rfl)

section

variable {B : Type} [AddCommGroup B] [SMul K B] [Prices B] [PriceGroup B]

theorem kEderiv_succ (f : KESU → B) (x : KESU) (i : Fin 3) :
    kEderiv i.succ f x = kQderiv i (fun q => f (x.1, q)) x.2 := by
  unfold kEderiv kQderiv
  apply difZ_congr_line
  refine .of_forall fun t => ?_
  simp only [kEframe, Fin.cases_succ, Prod.fst_add,
    Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_zero, add_zero]

theorem kEderiv_zero (f : KESU → B) (x : KESU) :
    kEderiv 0 f x = difZ (fun t => f (t, x.2)) x.1 1 := by
  unfold kEderiv
  apply difZ_congr_line
  refine .of_forall fun t => ?_
  simp only [kEframe, Fin.cases_zero, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_zero, add_zero, KSph.toSph_val_self]

end

end

/-! ## Smooth transfer

The definitions are parallel to Cartesian `TameZ` and `RateZ`, in
terms of the frame-word norms `frNorm`. This section is generic to
avoid duplication across frames and spaces. There are specializations
`qBridge : FrameBridge KS3 S3 3`, `eBridge`, `rBridge`, `bBridge` below.
-/

/-- Real frame, symbolic derivative, and renderer. -/
structure FrameBridge [Zoom] (A : Type) {n : ℕ} (M : Mfd n) (m : ℕ) where
  fr : M → Mat n m
  co : M → Mat m n
  frame : IsDFrame M fr co
  kD : ∀ {B : Type} [Sub B] [SMul K B] [Prices B], Fin m → (A → B) → A → B
  realize : ∀Space S, ℝ → (M → S) → M → S

namespace FrameBridge

variable [Zoom] {n m : ℕ} {A : Type} {M : Mfd n} (F : FrameBridge A M m)

/-- Symbolic frame word. -/
@[expose] def kDs {B : Type} [Sub B] [SMul K B] [Prices B]
    (is : List (Fin m)) (f : A → B) : A → B :=
  is.foldr F.kD f

variable [Reps A M]

section

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- Smoothness and moderateness through every standard order. -/
@[expose] def Tame (g : Hy (M → S)) (U : Set A) : Prop :=
  ∀ ⦃a⦄, a ∈ U → ∀ ⦃x : Hy M⦄, Reads a x → ∀ k : ℕ,
    Ev (CmAt M k g x) ∧ Moderate (frNorm M F.fr k g x)

/-- Smoothness and sharp norm bounds, with width price `r` (to be nonnegative). -/
@[expose] def Rate (g : Hy (M → S)) (U : Set A) (p r : ℝ) : Prop :=
  ∀ ⦃a⦄, a ∈ U → ∀ ⦃x : Hy M⦄, Reads a x → ∀ k : ℕ,
    Ev (CmAt M k g x) ∧ frNorm M F.fr k g x ≲[thin] stepR (p - k * r)

variable {F} {g : Hy (M → S)} {U V : Set A} {p q r s : ℝ} {a : A} {x : Hy M}

theorem Tame.mono (h : F.Tame g U) (m : V ⊆ U) : F.Tame g V :=
  fun _ ha => h (m ha)

theorem Rate.mono (h : F.Rate g U p r) (m : V ⊆ U) : F.Rate g V p r :=
  fun _ ha => h (m ha)

theorem Rate.tame (h : F.Rate g U p r) : F.Tame g U :=
  fun _ ha _ hx k => ⟨(h ha hx k).1, Moderate.of_thin (h ha hx k).2⟩

theorem Rate.weaken (h : F.Rate g U p r) (hp : q ≤ p) (hr : r ≤ s) : F.Rate g U q s :=
  fun _ ha _ hx k =>
    ⟨(h ha hx k).1, (h ha hx k).2.trans (stepR_thin_iff.mpr
      (sub_le_sub hp (mul_le_mul_of_nonneg_left hr k.cast_nonneg)))⟩

theorem Tame.frDs (h : F.Tame g U) (is : List (Fin m)) :
    F.Tame (frDs M F.fr is g) U := by
  intro a ha x hx k
  obtain ⟨h₁, h₂⟩ := h ha hx (k + is.length)
  exact ⟨h₁.mono fun cd => cd.frDs F.frame is (by rw [Nat.cast_add]),
    h₂.of_bound (.of_le (.of_forall frNorm_nonneg) (.of_forall (frNorm_frDs le_rfl)))⟩

theorem Rate.frDs (h : F.Rate g U p r) (is : List (Fin m)) :
    F.Rate (frDs M F.fr is g) U (p - is.length * r) r := by
  intro a ha x hx k
  obtain ⟨h₁, h₂⟩ := h ha hx (k + is.length)
  rw [Nat.cast_add, add_comm (k : ℝ), add_mul, ← sub_sub] at h₂
  exact ⟨h₁.mono fun cd => cd.frDs F.frame is (by rw [Nat.cast_add]),
    Budget.Bound.trans
      (.of_le (.of_forall frNorm_nonneg) (.of_forall (frNorm_frDs le_rfl))) h₂⟩

theorem Tame.word (h : F.Tame g U) (ha : a ∈ U) (hx : Reads a x) (is : List (Fin m)) :
    Moderate ‖ADS.frDs M F.fr is g x‖ :=
  (h ha hx is.length).2.of_bound (.of_le (.of_forall (norm_nonneg _))
    (.of_forall (norm_frDs_le_frNorm le_rfl)))

theorem Rate.word (h : F.Rate g U p r) (ha : a ∈ U) (hx : Reads a x) (is : List (Fin m)) :
    ‖ADS.frDs M F.fr is g x‖ ≲[thin] stepR (p - is.length * r) :=
  Budget.Bound.trans
    (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_frDs_le_frNorm le_rfl)))
    (h ha hx is.length).2

omit [Zoom] in
private theorem sup'_bound {ι : Type} {s : Finset ι} (hs : s.Nonempty) {b : Budget} {y : Hy ℝ}
    (g : Hy (ι → ℝ)) (h : ∀ i ∈ s, g i ≲[b] y) : s.sup' hs g ≲[b] y := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simpa only [Finset.sup'_singleton] using h i (Finset.mem_singleton_self i)
  | cons i s hi hs ih =>
    simp only [Finset.sup'_cons hs]
    exact .max (h i (Finset.mem_cons_self ..)) (ih fun j hj => h _ (Finset.mem_cons.mpr (.inr hj)))

theorem Tame.of_word (h : ∀ a ∈ U, ∀ x : Hy M, Reads a x →
    (∀ k : ℕ, Ev (CmAt M k g x)) ∧ (∀ is, Moderate ‖ADS.frDs M F.fr is g x‖)) :
    F.Tame g U := by
  intro a ha x hx k
  obtain ⟨h₁, h₂⟩ := h a ha x hx
  exact ⟨h₁ k, sup'_bound _ _ (fun _ _ => h₂ _)⟩

theorem Rate.of_word (hr : 0 ≤ r) (h : ∀ a ∈ U, ∀ x : Hy M, Reads a x →
    (∀ k : ℕ, Ev (CmAt M k g x)) ∧ (∀ is,
      ‖ADS.frDs M F.fr is g x‖ ≲[thin] stepR (p - is.length * r))) :
    F.Rate g U p r := by
  intro a ha x hx k
  obtain ⟨h₁, h₂⟩ := h a ha x hx
  exact ⟨h₁ k, sup'_bound _ _ (fun _ hi => (h₂ _).trans (stepR_thin_iff.mpr
    (sub_le_sub_left (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (mem_frWords.mp hi)) hr) _)))⟩

end

variable [Arcs A] [KClose A]

class Law : Prop where
  shadow : ∀Norm B S, ∀ {g : Hy (M → S)} {U},
    F.Tame g U → ModelsOn (shadowZ A B g) g U
  deriv : ∀Norm B S, ∀ {f : A → B} {g : Hy (M → S)} {r a},
    ModelsOn f g (kBall r a) → F.Tame g (kBall r a) →
    ∀ i, ModelsOn (F.kD i f) (frD M F.fr i g) (kBall r a)

  rateHol : ∀Norm B S, ∀ {f : A → B} {g : Hy (M → S)} {r a p},
    ModelsOn f g (kBall r a) → F.Tame g (kBall r a) → 0 ≤ r →
    (F.Rate g (kBall r a) p r ↔ Hol f (kBall r a) ∧ ∀ x ∈ kBall r a, Price p (f x))

  realizeCm : ∀Space S, ∀ [FiniteDimensional ℝ S] (s : ℝ) (g : M → S), Cm M ∞ (F.realize s g)
  realized : ∀Norm B S, ∀ {f : A → B} {g : Hy (M → S)} {r a} {s : Hy ℝ} {t},
    ModelsOn f g (kBall r a) → Hol f (kBall r a) →
    max r 0 < t → Ev (0 < s) → s ≐[thin] stepR t →
    ModelsOn f (F.realize s g) (kBall r a) ∧ F.Tame (F.realize s g) (kBall r a)

variable {F} [Law F]
variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [Reps B S] [RepsCart B S]
variable {f : A → B} {g : Hy (M → S)} {U : Set A} {p r : ℝ} {a : A}

theorem Tame.models_shadowZ (h : F.Tame g U) : ModelsOn (shadowZ A B g) g U :=
  Law.shadow h

theorem Tame.lifts_shadowZ (h : F.Tame g U) : LiftsOn (shadowZ A B g) U :=
  ⟨_, h.models_shadowZ⟩

theorem Tame.models_ball (h : F.Tame g (kBall r a)) (hg : ModelsOn f g (kBall r a))
    (is : List (Fin m)) : ModelsOn (F.kDs is f) (ADS.frDs M F.fr is g) (kBall r a) := by
  induction is with
  | nil => exact hg
  | cons i is ih => exact Law.deriv ih (h.frDs is) i

theorem Tame.reads (h : F.Tame g U) (hg : ModelsOn f g U) (ha : kBall r a ⊆ U)
    {x : Hy M} (hx : Reads a x) (is : List (Fin m)) :
    Reads (F.kDs is f a) (ADS.frDs M F.fr is g x) :=
  (h.mono ha).models_ball (fun _ hb => hg (ha hb)) is mem_kBall hx

theorem Tame.models (h : F.Tame g U) (hg : ModelsOn f g U)
    (hu : ∀ a ∈ U, ∃ r, kBall r a ⊆ U)
    (is : List (Fin m)) : ModelsOn (F.kDs is f) (ADS.frDs M F.fr is g) U :=
  fun a ha _ hx => (hu a ha).elim fun _ ha => h.reads hg ha hx is

theorem Tame.rate (h : F.Tame g (kBall r a)) (hg : ModelsOn f g (kBall r a)) (hr : 0 ≤ r)
    (hf : Hol f (kBall r a)) (hp : ∀ x ∈ kBall r a, Price p (f x)) : F.Rate g (kBall r a) p r :=
  (Law.rateHol hg h hr).mpr ⟨hf, hp⟩

theorem Rate.hol (h : F.Rate g (kBall r a) p r) (hg : ModelsOn f g (kBall r a)) (hr : 0 ≤ r) :
    Hol f (kBall r a) :=
  ((Law.rateHol hg h.tame hr).mp h).1

theorem Rate.hol_shadowZ (h : F.Rate g (kBall r a) p r) (hr : 0 ≤ r) :
    Hol (shadowZ A B g) (kBall r a) :=
  h.hol h.tame.models_shadowZ hr

omit [Arcs A] [KClose A] [Law F] in
theorem Rate.price (h : F.Rate g U p r) (hg : ModelsOn f g U) (ha : a ∈ U) : Price p (f a) := by
  apply (hg ha (.rep a)).price_norm_iff.mpr
  have hx := h.word ha (.rep a) []
  rw [List.length_nil, Nat.cast_zero, zero_mul, sub_zero] at hx
  exact hx

theorem Rate.price_shadowZ (h : F.Rate g U p r) (ha : a ∈ U) :
    Price p (shadowZ A B g a) :=
  h.price h.tame.models_shadowZ ha

variable (F)

theorem cm_realize [FiniteDimensional ℝ S] (s : ℝ) (g : M → S) :
    Cm M ∞ (F.realize s g) :=
  Law.realizeCm (F := F) s g

theorem realizedOn (hg : ModelsOn f g U)
    (hu : ∀ a ∈ U, kBall r a ⊆ U ∧ Hol f (kBall r a))
    {s : Hy ℝ} {t} (ht : max r 0 < t) (hp : Ev (0 < s)) (hs : s ≐[thin] stepR t) :
    ModelsOn f (F.realize s g) U ∧ F.Tame (F.realize s g) U := by
  have h (a : A) (ha : a ∈ U) :=
    Law.realized (F := F) (g := g) (fun _ hz => hg ((hu a ha).1 hz)) (hu a ha).2 ht hp hs
  exact ⟨fun a ha => (h a ha).1 mem_kBall, fun a ha => (h a ha).2 mem_kBall⟩

theorem exists_smooth (h : LiftsOn f U)
    (hu : ∀ a ∈ U, kBall r a ⊆ U ∧ Hol f (kBall r a)) :
    ∃ g : Hy (M → S), ModelsOn f g U ∧ F.Tame g U ∧ ∀ [UIdx], Cm M ∞ g := by
  have : FiniteDimensional ℝ S := RepsCart.finiteDimensional (A := B)
  obtain ⟨g, h⟩ := h
  obtain ⟨hm, ht⟩ := F.realizedOn h hu (lt_add_one _)
    (.of_forall (stepR_pos (max r 0 + 1))) ⟨.rfl, .rfl⟩
  exact ⟨_, hm, ht, fun [_] => F.cm_realize _ _⟩

theorem exists_model (h : RegularZ r f U) :
    ∃ g : Hy (M → S), ModelsOn f g (kThick r U) ∧ F.Tame g (kThick r U) ∧
      ∀ [UIdx], Cm M ∞ g :=
  F.exists_smooth h.lifts fun _ ⟨_, ha, hx⟩ =>
    ⟨fun _ hy => ⟨_, ha, kBall_trans hy hx⟩, (kBall_eq hx).symm ▸ h.hol _ ha⟩

end FrameBridge

/-! ### Sphere and cylinder bridges -/

section

variable [Zoom] {B : Type} [Sub B] [SMul K B] [Prices B]

@[expose] def kBframe (i : Fin 4) (x : KCyl) : K × (Fin 3 → K) :=
  Fin.cases (1, 0) (fun j => (0, kRframe j x.2)) i

@[expose] def kBderiv (i : Fin 4) (f : KCyl → B) (x : KCyl) : B :=
  difZ (fun a : K × (Fin 3 → K) => f (a.1, KSph.toSph a.2)) (x.1, x.2.1) (kBframe i x)

@[expose] def kBderivs (is : List (Fin 4)) (f : KCyl → B) : KCyl → B :=
  is.foldr kBderiv f

@[simp] lemma kBderivs_nil (f : KCyl → B) : kBderivs [] f = f := rfl

lemma kBderivs_cons (i : Fin 4) (is : List (Fin 4)) (f : KCyl → B) :
    kBderivs (i :: is) f = kBderiv i (kBderivs is f) := rfl

end

section

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]

@[expose] def realizeQ (s : ℝ) (g : S3 → S) (x : S3) : S :=
  realizeRaw s (fun y => g (sph.toSph y)) x.1

@[expose] def realizeR (s : ℝ) (g : S2 → S) (x : S2) : S :=
  realizeRaw s (fun y => g (sph.toSph y)) x.1

@[expose] def realizeE (s : ℝ) (g : ESU → S) (x : ESU) : S :=
  realizeRaw s (fun y : ℝ × V 4 => g (y.1, sph.toSph y.2)) (x.1, x.2.1)

@[expose] def realizeB (s : ℝ) (g : BCyl → S) (x : BCyl) : S :=
  realizeRaw s (fun y : ℝ × V 3 => g (y.1, sph.toSph y.2)) (x.1, x.2.1)

variable [Zoom]

@[expose] def qBridge : FrameBridge KS3 S3 3 :=
  ⟨_, _, S3.isDFrame, kQderiv, realizeQ⟩

@[expose] def rBridge : FrameBridge KS2 S2 3 :=
  ⟨_, _, S2.isDFrame, kRderiv, realizeR⟩

@[expose] def eBridge : FrameBridge KESU ESU 4 :=
  ⟨_, _, ESU.isDFrame, kEderiv, realizeE⟩

@[expose] def bBridge : FrameBridge KCyl BCyl 4 :=
  ⟨_, _, BCyl.isDFrame, kBderiv, realizeB⟩

abbrev TameQ (g : Hy (S3 → S)) := qBridge.Tame g
abbrev TameR (g : Hy (S2 → S)) := rBridge.Tame g
abbrev TameE (g : Hy (ESU → S)) := eBridge.Tame g
abbrev TameB (g : Hy (BCyl → S)) := bBridge.Tame g
abbrev RateQ (g : Hy (S3 → S)) := qBridge.Rate g
abbrev RateR (g : Hy (S2 → S)) := rBridge.Rate g
abbrev RateE (g : Hy (ESU → S)) := eBridge.Rate g
abbrev RateB (g : Hy (BCyl → S)) := bBridge.Rate g

end

class KFrameTransfer : Prop where
  q [Zoom] : qBridge.Law
  r [Zoom] : rBridge.Law
  e [Zoom] : eBridge.Law
  b [Zoom] : bBridge.Law

attribute [instance] KFrameTransfer.q KFrameTransfer.r KFrameTransfer.e KFrameTransfer.b

section

variable [Zoom] {B : Type} [AddCommGroup B] [SMul K B] [Prices B] [PriceGroup B]

theorem kBderiv_succ (f : KCyl → B) (x : KCyl) (i : Fin 3) :
    kBderiv i.succ f x = kRderiv i (fun q => f (x.1, q)) x.2 := by
  unfold kBderiv kRderiv
  apply difZ_congr_line
  refine .of_forall fun t => ?_
  simp only [kBframe, Fin.cases_succ, Prod.fst_add,
    Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_zero, add_zero]

theorem kBderiv_zero (f : KCyl → B) (x : KCyl) :
    kBderiv 0 f x = difZ (fun t => f (t, x.2)) x.1 1 := by
  unfold kBderiv
  apply difZ_congr_line
  refine .of_forall fun t => ?_
  simp only [kBframe, Fin.cases_zero, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_zero, add_zero, KSph.toSph_val_self]

end

/-! ## Rendering with time-periodicity -/

section

variable {S : Type} [AddCommGroup S] [Module ℝ S]

/-- Enforce an exact period by a smooth blend of two time shifts. -/
@[expose] def periodizeTime {X : Type} (g : ℝ × X → S) (z : ℝ × X) : S :=
  let L := 2 * Real.pi
  let t := z.1 - L * ⌊z.1 / L⌋
  let w := Real.smoothTransition (t - 1)
  (1 - w) • g (t, z.2) + w • g (t - L, z.2)

@[expose] def periodizeDisk {n : ℕ} (g : V (n+1) → S) (z : V (n+1)) : S :=
  periodizeTime (fun p => g (tx p.1 p.2)) (z 0, sp z)

end

@[expose] def ClosedPeriodTime [Zoom] {A : Type} (U : Set (K × A)) : Prop :=
  ∀ t x, (t, x) ∈ U → ∀ j : K, IntK j → (t + 2 * K.pi * j, x) ∈ U

@[expose] def ClosedPeriodDisk [Zoom] {n : ℕ} (U : Set (KV (n+1))) : Prop :=
  ∀ t x, ktx t x ∈ U → ∀ j : K, IntK j → ktx (t + 2 * K.pi * j) x ∈ U

@[expose] def kPeriodizeTime [Zoom] {A B : Type} [AddCommGroup B] [Module K B]
    (f : K × A → B) (z : K × A) : B :=
  let L := 2 * K.pi
  let t := z.1 - L * (IntK.exists_floor (z.1 / L)).choose
  let w := K.smoothTransition (t - 1)
  (1 - w) • f (t, z.2) + w • f (t - L, z.2)

local macro "∀Mod " B:ident S:ident ", " t:term : term =>
  `(∀Cart $B, ∀ {$S : Type} [Reps $B $S] [AddCommGroup $S] [Module ℝ $S] [RepsCart $B $S], $t)

class KPeriodize : Prop where
  kPeriodizeTime_eq [Zoom] {A B : Type} [AddCommGroup B] [Module K B] (f : K × A → B)
      (z : K × A) {j} : IntK j →
    let t := z.1 - 2 * K.pi * j
    let w := K.smoothTransition (t - 1)
    t ∈ Set.Icc (-1) (2 * K.pi + 1) →
      kPeriodizeTime f z = (1 - w) • f (t, z.2) + w • f (t - 2 * K.pi, z.2)

  periodizeTime_eq {X S : Type} [AddCommGroup S] [Module ℝ S] (g : ℝ × X → S)
      (z : ℝ × X) (j : ℤ) :
    let t := z.1 - 2 * Real.pi * j
    let w := Real.smoothTransition (t - 1)
    t ∈ Set.Icc (-1) (2 * Real.pi + 1) →
      periodizeTime g z = (1 - w) • g (t, z.2) + w • g (t - 2 * Real.pi, z.2)

  models_periodize [Zoom] {A X : Type} [Reps A X] : ∀Mod B S, ∀ {f : K × A → B}
      {g : Hy (ℝ × X → S)} {U}, ModelsOn f g U → ClosedPeriodTime U →
    ModelsOn (kPeriodizeTime f) (periodizeTime g) U

  regular_periodize [Zoom] {A X : Type} [Reps A X] [Arcs A] [KClose A] :
    ∀RepsCart B, ∀ {f : K × A → B} {r U}, RegularZ r f U → ClosedPeriodTime U → 0 ≤ r →
      RegularZ r (kPeriodizeTime f) U

  kPeriodizeTime_period [Zoom] {A B : Type} [AddCommGroup B] [Module K B] (f : K × A → B)
      (t : K) (x : A) {j} : IntK j →
    kPeriodizeTime f (t + 2 * K.pi * j, x) = kPeriodizeTime f (t, x)

  periodizeTime_period {X : Type} {S : Type} [AddCommGroup S] [Module ℝ S] :
    ∀ (g : ℝ × X → S) (t : ℝ) (x : X),
    periodizeTime g (t + 2 * Real.pi, x) = periodizeTime g (t, x)
  periodizeDisk_period {n : ℕ} {S : Type} [AddCommGroup S] [Module ℝ S] :
    ∀ (g : V (n+1) → S) (t : ℝ) (x : V n),
    periodizeDisk g (tx (t + 2 * Real.pi) x) = periodizeDisk g (tx t x)

  cm_time {n : ℕ} {M : Mfd n} : ∀Space S, ∀ {g : ℝ × M → S}, Cm (line ×ᵐ M) ∞ g →
    Reg M ∞ → Cm (line ×ᵐ M) ∞ (periodizeTime g)

  cont_time : ∀Space R, ∀Space S, ∀ {g : ℝ × R → S}, ContDiff ℝ ∞ g →
    ContDiff ℝ ∞ (periodizeTime g)
  cont_disk {n : ℕ} : ∀Space S, ∀ {g : V (n+1) → S}, ContDiff ℝ ∞ g →
    ContDiff ℝ ∞ (periodizeDisk g)

  models_time [Zoom] {A X : Type} [Reps A X] : ∀Mod B S, ∀ {f : K × A → B}
      {g : Hy (ℝ × X → S)} {U}, ModelsOn f g U → ClosedPeriodTime U →
    (∀ t x, (t, x) ∈ U → ∀ j : K, IntK j → f (t + 2 * K.pi * j, x) = f (t, x)) →
    ModelsOn f (periodizeTime g) U

  models_disk [Zoom] {n : ℕ} : ∀Mod B S, ∀ {f : KV (n+1) → B}
      {g : Hy (V (n+1) → S)} {U}, ModelsOn f g U → ClosedPeriodDisk U →
    (∀ t x, ktx t x ∈ U → ∀ j : K, IntK j → f (ktx (t + 2 * K.pi * j) x) = f (ktx t x)) →
    ModelsOn f (periodizeDisk g) U

  tame_time [Zoom] {A : Type} : ∀Space R, ∀Space S, ∀ [Reps A R] {g : Hy (ℝ × R → S)}
      {U : Set (K × A)}, TameZ g U → ClosedPeriodTime U → TameZ (periodizeTime g) U

  tame_disk [Zoom] {n : ℕ} : ∀Space S, ∀ {g : Hy (V (n+1) → S)}
      {U : Set (KV (n+1))}, TameZ g U → ClosedPeriodDisk U → TameZ (periodizeDisk g) U

  tame_e [Zoom] : ∀Space S, ∀ {g : Hy (ESU → S)} {U},
    TameE g U → ClosedPeriodTime U → TameE (periodizeTime g) U
  tame_b [Zoom] : ∀Space S, ∀ {g : Hy (BCyl → S)} {U},
    TameB g U → ClosedPeriodTime U → TameB (periodizeTime g) U

export KPeriodize (kPeriodizeTime_eq periodizeTime_eq kPeriodizeTime_period)
alias ZoomCalc.ModelsOn.periodizeTime' := KPeriodize.models_periodize
alias RegularZ.periodizeTime := KPeriodize.regular_periodize
export KPeriodize (periodizeTime_period periodizeDisk_period)
alias _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cm.periodizeTime := KPeriodize.cm_time
alias Extensions.ContDiff.periodizeTime := KPeriodize.cont_time
alias Extensions.ContDiff.periodizeDisk := KPeriodize.cont_disk
alias ZoomCalc.ModelsOn.periodizeTime := KPeriodize.models_time
alias ZoomCalc.ModelsOn.periodizeDisk := KPeriodize.models_disk
alias ZoomCalc.TameZ.periodizeTime := KPeriodize.tame_time
alias ZoomCalc.TameZ.periodizeDisk := KPeriodize.tame_disk
alias TameE.periodizeTime := KPeriodize.tame_e
alias TameB.periodizeTime := KPeriodize.tame_b

/-- Contract for assembly. -/
class KBridgeTheory : Prop where
  areaRender : KAreaRender
  areaSym : KAreaSym
  areaPolar : KAreaPolar
  areaPrice : KAreaPrice
  areaDetect : KAreaDetect
  annulus : KAnnulus
  ibp : KFrameIBP
  frame : KFrameTransfer
  periodize : KPeriodize

namespace KBridgeTheory

attribute [instance] areaRender areaSym areaPolar areaPrice areaDetect annulus ibp frame periodize

end KBridgeTheory

end ADS

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
