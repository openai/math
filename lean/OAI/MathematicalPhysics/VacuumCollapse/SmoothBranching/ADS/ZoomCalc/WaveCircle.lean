module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift

/-!
# Circle average in K

Convenience conventions in the reflecting construction (e.g. angular
variables for ADS qpack, hmem):

* `PeriodicAngle`: periodicity with period 2π, directly for shifts by
  `IntK` numbers of periods.
* `circleZ`: integral over `[0,2π]`, normalized to mass one.
* `modeZ`: Fourier coefficient (negative exponential in integral).

For analysis lemmas use `[IntegrationTheory] [GenericTheory]`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

set_option autoImplicit false

@[expose] public section

noncomputable section

variable [Zoom] {A B : Type}

/-- Periodic with period 2π. -/
def PeriodicAngle (f : K → A) : Prop :=
  ∀ x, ∀ {k : K}, IntK k → f (x + 2*K.pi*k) = f x

/-- Averaging measure on `[0,2π]`. -/
def circleZ : MeasureZ K where
  set := (boxZ 0 (2*K.pi)).set
  eval := (2*K.pi)⁻¹ • (boxZ 0 (2*K.pi)).eval
  congr e := congrArg ((2*K.pi)⁻¹ • ·) ((boxZ 0 (2*K.pi)).congr e)

/-- Fourier coefficient at `k` (typically `IntK`). -/
def modeZ [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [SMul KC A] (f : K → A) (k : K) : A :=
  ∫ᶻ x, KC.phase (-(k*x)) • f x ∂circleZ

/-! ## Periodic functions -/

namespace PeriodicAngle

variable {f g : K → A}

theorem step (hf : PeriodicAngle f) (x : K) : f (x+2*K.pi) = f x := by
  simpa only [mul_one] using hf x IntK.one

theorem sub_period (hf : PeriodicAngle f) (x : K) {k : K} (hk : IntK k) :
    f (x-2*K.pi*k) = f x := by rw [sub_eq_add_neg, ← mul_neg, hf x hk.neg]

theorem translate (hf : PeriodicAngle f) (t : K) :
    PeriodicAngle (fun x => f (x+t)) := fun x _ hk => by
  dsimp only; rw [add_right_comm, hf _ hk]

theorem translate' (hf : PeriodicAngle f) (t : K) :
    PeriodicAngle (fun x => f (t+x)) := fun x _ hk => by
  dsimp only; rw [← add_assoc, hf _ hk]

theorem comp_neg (hf : PeriodicAngle f) : PeriodicAngle (fun x => f (-x)) :=
  fun x _ hk => by dsimp only; rw [neg_add, ← sub_eq_add_neg, hf.sub_period _ hk]

theorem comp_mul (hf : PeriodicAngle f) {k : K} (hk : IntK k) :
    PeriodicAngle (fun x => f (k*x)) :=
  fun x _ hm => by dsimp only; rw [mul_add, mul_left_comm, hf _ (hk.mul hm)]

theorem const (a : A) : PeriodicAngle (fun _ => a) := fun _ _ _ => rfl

theorem post (hf : PeriodicAngle f) (g : A → B) : PeriodicAngle (fun x => g (f x)) :=
  fun x _ hk => congrArg _ (hf x hk)

theorem pair (hf : PeriodicAngle f) {g : K → B} (hg : PeriodicAngle g) :
    PeriodicAngle (fun x => (f x, g x)) :=
  fun x _ hk => Prod.ext (hf x hk) (hg x hk)

theorem pi {ι : Type} {D : ι → Type} {f : K → ∀ i, D i}
    (h : ∀ i, PeriodicAngle (fun x => f x i)) : PeriodicAngle f :=
  fun x _ hk => funext (fun i => h i x hk)

theorem apply {ι : Type} {D : ι → Type} {f : K → ∀ i, D i}
    (h : PeriodicAngle f) (i : ι) : PeriodicAngle (fun x => f x i) :=
  h.post (· i)

theorem neg [Neg A] (hf : PeriodicAngle f) : PeriodicAngle (fun x => -f x) := hf.post _

theorem add [Add A] (hf : PeriodicAngle f) (hg : PeriodicAngle g) :
    PeriodicAngle (fun x => f x + g x) := fun x _ hk => congrArg₂ _ (hf x hk) (hg x hk)

theorem sub [Sub A] (hf : PeriodicAngle f) (hg : PeriodicAngle g) :
    PeriodicAngle (fun x => f x - g x) := fun x _ hk => congrArg₂ _ (hf x hk) (hg x hk)

theorem mul [Mul A] (hf : PeriodicAngle f) (hg : PeriodicAngle g) :
    PeriodicAngle (fun x => f x * g x) := fun x _ hk => congrArg₂ _ (hf x hk) (hg x hk)

theorem div [Div A] (hf : PeriodicAngle f) (hg : PeriodicAngle g) :
    PeriodicAngle (fun x => f x / g x) := fun x _ hk => congrArg₂ _ (hf x hk) (hg x hk)

theorem smul [SMul A B] {g : K → B} (hf : PeriodicAngle f) (hg : PeriodicAngle g) :
    PeriodicAngle (fun x => f x • g x) := fun x _ hk => congrArg₂ _ (hf x hk) (hg x hk)

theorem sum [AddCommMonoid A] {ι : Type} {F : ι → K → A} {s : Finset ι}
    (h : ∀ i ∈ s, PeriodicAngle (F i)) :
    PeriodicAngle (fun x => ∑ i ∈ s, F i x) :=
  fun x _ hk => Finset.sum_congr rfl fun i hi => h i hi x hk

theorem phase : PeriodicAngle KC.phase := fun x _ hk => by
  rw [KC.phase_add, ← KC.wave, hk.wave_eq_one, mul_one]

theorem phase_mul {k : K} (hk : IntK k) : PeriodicAngle (fun x => KC.phase (k*x)) :=
  phase.comp_mul hk

theorem cos : PeriodicAngle K.cos := by
  simpa only [KC.phase_re] using phase.post KC.re

theorem sin : PeriodicAngle K.sin := by
  simpa only [KC.phase_im] using phase.post KC.im

theorem periodicZ (hf : PeriodicAngle f) : PeriodicZ (fun x => f (2*K.pi*x)) :=
  fun x z hz => by dsimp only; rw [mul_add, hf _ (cartInt_k.mp hz)]

end PeriodicAngle

private theorem turn_pos : 0 < 2*K.pi := mul_pos (by norm_num) K.pi_pos

theorem periodicAngle_iff {f : K → A} :
    PeriodicAngle f ↔ PeriodicZ (fun x => f (2*K.pi*x)) := by
  refine ⟨PeriodicAngle.periodicZ, fun h x k hk => ?_⟩
  have := h (x/(2*K.pi)) k (cartInt_k.mpr hk)
  simpa only [mul_add, mul_div_cancel₀ _ turn_pos.ne'] using this

/-! ## Integral formulas -/

variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

theorem circleZ_set : circleZ.set = Set.Icc (0:K) (2*K.pi) :=
  (boxZ_set_k ..).trans (Set.uIcc_of_le turn_pos.le)

theorem circleZ_eq_boxZ (f : K → A) :
    integralZ circleZ f = (2*K.pi)⁻¹ • integralZ (boxZ 0 (2*K.pi)) f := by
  apply Cart.coord.injective
  funext i
  rw [map_smul, Pi.smul_apply, Cart.coord_integralZ, Cart.coord_integralZ]
  rfl

theorem boxZ_eq_circleZ (f : K → A) :
    integralZ (boxZ 0 (2*K.pi)) f = (2*K.pi) • integralZ circleZ f := by
  rw [circleZ_eq_boxZ, smul_inv_smul₀ turn_pos.ne']

@[simp] theorem circleZ_mass : circleZ.mass = 1 := by
  rw [MeasureZ.mass, circleZ_eq_boxZ, ← MeasureZ.mass, boxZ_mass_k,
    sub_zero, smul_eq_mul, inv_mul_cancel₀ turn_pos.ne']

theorem circleZ_const (c : A) : ∫ᶻ _ : K, c ∂circleZ = c := by
  rw [integralZ_const, circleZ_mass, one_smul]

section

variable [IntegrationTheory]
variable {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

theorem circleZ_eq_unitZ {f : K → A} (hf : LiftsOn f circleZ.set) :
    integralZ circleZ f = ∫ᶻ x, f (2*K.pi*x) ∂unitZ := by
  rw [circleZ_eq_boxZ, boxZ_eq_unitZ hf, Cart.content_k, sub_zero,
    inv_smul_smul₀ turn_pos.ne']
  refine integralZ_congr fun x _ => congrArg f ?_
  have := Cart.coord_boxMap (0:K) (2*K.pi) x ()
  change Cart.boxMap _ _ _ = 0 + (2*K.pi-0)*x at this
  simpa only [zero_add, sub_zero] using this

theorem circleZ_translate (t : K) {f : K → A} (hp : PeriodicAngle f) (hf : Lifts f) :
    ∫ᶻ x, f (x+t) ∂circleZ = integralZ circleZ f := by
  rw [circleZ_eq_unitZ ((LiftsOn.id.add (.const t)).post hf),
    circleZ_eq_unitZ (hf.restrict _),
    ← unitZ_translate (t/(2*K.pi)) hp.periodicZ
      ((LiftsOn.mul (.const _) .id).post hf)]
  exact integralZ_congr fun x _ =>
    congrArg f (by rw [mul_add, mul_div_cancel₀ _ turn_pos.ne'])

theorem circleZ_translate' (t : K) {f : K → A} (hp : PeriodicAngle f) (hf : Lifts f) :
    ∫ᶻ x, f (t+x) ∂circleZ = integralZ circleZ f := by
  simpa only [add_comm t] using circleZ_translate t hp hf

theorem circleZ_neg {f : K → A} (hp : PeriodicAngle f) (hf : Lifts f) :
    ∫ᶻ x, f (-x) ∂circleZ = integralZ circleZ f := by
  rw [circleZ_eq_unitZ (LiftsOn.id.neg.post hf), circleZ_eq_unitZ (hf.restrict _),
    ← unitZ_neg hp.periodicZ ((LiftsOn.mul (.const _) .id).post hf)]
  simp only [mul_neg]

theorem circleZ_dif {f g : K → A} (hp : PeriodicAngle f) (hf : Lifts f) (hg : Lifts g)
    (he : ∀ x, HasDifZ f x 1 (g x)) : integralZ circleZ g = 0 := by
  rw [circleZ_eq_boxZ, integralZ_eq_sub (hf.restrict _) (hg.restrict _) (fun x _ => he x),
    show f (2*K.pi) = f 0 by simpa only [zero_add] using hp.step 0, sub_self, smul_zero]

theorem boxZ_turn (t : K) {f : K → A} (hp : PeriodicAngle f) (hf : Lifts f) :
    integralZ (boxZ t (t+2*K.pi)) f = (2*K.pi) • integralZ circleZ f := by
  rw [← circleZ_translate t hp hf, ← boxZ_eq_circleZ,
    boxZ_translate (hf.restrict _), zero_add, add_comm]

variable [GenericTheory]

@[instance] theorem finite_circleZ : circleZ.Finite := by
  let e : K → K := fun x => 2*K.pi*x
  have he : Set.MapsTo e unitZ.set circleZ.set := by
    rw [unitZ_set_k, circleZ_set]
    exact fun _ hx => ⟨mul_nonneg turn_pos.le hx.1,
      mul_le_of_le_one_right turn_pos.le hx.2⟩
  have hc : CompactZ circleZ.set := MeasureZ.compact_set (boxZ _ _)
  let μ := unitZ.map _ e he
  have : μ.Finite := MeasureZ.finite_map he (.mul (.const _) .id) hc
  obtain ⟨q,hq⟩ := μ.exists_samples
  refine ⟨hc,q,hq.valid,fun {f g} hg => ?_⟩
  rw [circleZ_eq_unitZ ⟨_,hg⟩]
  exact hq.reads_k hg

@[instance] theorem pos_circleZ : circleZ.Pos :=
  pos_of_mass_nonneg (by rw [circleZ_mass]; exact zero_le_one)

theorem price_circleZ {f : K → A} {p : ℝ} (hf : LiftsOn f circleZ.set)
    (h : ∀ x ∈ circleZ.set, Price p (f x)) :
    Price p (integralZ circleZ f) := by
  simpa only [zero_add] using price_integralZ_finite (p := 0)
    (by rw [circleZ_mass]; exact .one) hf h

end

/-! ## Fourier coefficients -/

section
variable [Module KC A]

@[simp] theorem modeZ_at_zero (f : K → A) : modeZ f 0 = integralZ circleZ f := by
  simp only [modeZ, zero_mul, neg_zero, KC.phase_zero, one_smul]

theorem modeZ_add (f g : K → A) (k : K) :
    modeZ (f + g) k = modeZ f k + modeZ g k := by
  simp only [modeZ, Pi.add_apply, smul_add, integralZ_add]

theorem modeZ_neg (f : K → A) (k : K) :
    modeZ (-f) k = -modeZ f k := by
  simp only [modeZ, Pi.neg_apply, smul_neg, integralZ_neg]

theorem modeZ_sub (f g : K → A) (k : K) :
    modeZ (f - g) k = modeZ f k - modeZ g k := by
  simp only [modeZ, Pi.sub_apply, smul_sub, integralZ_sub]

theorem modeZ_shift (f : K → A) (j k : K) :
    modeZ (fun x => KC.phase (j*x) • f x) k = modeZ f (k-j) :=
  integralZ_congr fun x _ => by
    dsimp only
    rw [← mul_smul, ← KC.phase_add, show -(k*x) + j*x = -((k-j)*x) by ring]

variable [IsScalarTower K KC A]

theorem circleZ_smul (c : KC) (f : K → A) :
    ∫ᶻ x, c • f x ∂circleZ = c • integralZ circleZ f :=
  (map_integralZ _ _ ((LinearMap.lsmul KC A c).restrictScalars K)).symm

theorem modeZ_smul (c : KC) (f : K → A) (k : K) :
    modeZ (c • f) k = c • modeZ f k := by
  rw [modeZ, modeZ, ← circleZ_smul]
  exact integralZ_congr fun _ _ => smul_comm _ _ _

def modeZLinear (k : K) : (K → A) →ₗ[KC] A where
  toFun f := modeZ f k
  map_add' f g := modeZ_add f g _
  map_smul' c f := modeZ_smul c f _

theorem modeZ_const (k : K) (a : A) :
    modeZ (fun _ => a) k = modeZ (fun _ => (1:KC)) k • a := by
  let e : KC →ₗ[KC] A := LinearMap.toSpanSingleton KC A a
  change _ = e.restrictScalars K (integralZ _ _)
  rw [map_integralZ]
  apply integralZ_congr
  intro x _
  dsimp only
  rw [smul_eq_mul, mul_one]
  rfl

end

variable [IntegrationTheory]

theorem modeZ_translate {f : K → KC} (hp : PeriodicAngle f) (hf : Lifts f)
    (t : K) {k : K} (hk : IntK k) :
    modeZ (fun x => f (x+t)) k = KC.phase (k*t) * modeZ f k := by
  have hm : PeriodicAngle (fun x => KC.phase (-(k*x)) • f x) :=
    (((PeriodicAngle.phase.comp_neg).comp_mul hk).smul hp)
  rw [modeZ, modeZ, ← circleZ_translate t hm
      ((LiftsOn.mul (.const _) .id).neg.phase.smul hf),
      ← smul_eq_mul, ← circleZ_smul]
  exact integralZ_congr fun x _ => by
    rw [← mul_smul, ← KC.phase_add, show k*t + -(k*(x+t)) = -(k*x) by ring]

theorem modeZ_one_of_ne {k : K} (hk : IntK k) (h : k ≠ 0) :
    modeZ (fun _ => (1:KC)) k = 0 := by
  have e := modeZ_translate (.const 1) (.const _) (K.pi/k) hk
  rw [mul_div_cancel₀ _ h, KC.phase_pi, neg_one_mul] at e
  refine (mul_eq_zero.mp ?_).resolve_left (two_ne_zero (α := KC))
  rw [two_mul]
  exact eq_neg_iff_add_eq_zero.mp e

theorem modeZ_const_of_ne [Module KC A] [IsScalarTower K KC A] {k : K}
    (hk : IntK k) (h : k ≠ 0) (a : A) : modeZ (fun _ => a) k = 0 := by
  rw [modeZ_const, modeZ_one_of_ne hk h, zero_smul]

open Classical in
theorem modeZ_phase {j k : K} (hj : IntK j) (hk : IntK k) :
    modeZ (fun x => KC.phase (j*x)) k = if k = j then 1 else 0 := by
  have e := modeZ_shift (fun _ => (1:KC)) j k
  simp only [smul_eq_mul, mul_one] at e
  rw [e]
  split
  · subst j
    rw [sub_self, modeZ_at_zero, circleZ_const]
  · exact modeZ_one_of_ne (hk.sub hj) (sub_ne_zero.mpr ‹_›)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc
