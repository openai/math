module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.Cauchy.ShortBore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysBeatLaws
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair

/-!
# Fast lattices and field utilities for the beacon

See ADS jbelt "Divided
rows and the beacon". They are structured as follows:

* Flash (this file): supporting material on fast beat decomposition,
  bandwidths and operators (including on non-stationary backgrounds).
* Hearth: installing the beacon (leading perturbation, current,
  linear right inverse, fixed point).
* Score: edge constraint solver.
* Kindle: nonlinear remainder estimates and assembly.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.LampWorks

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped XPay

/-!
## Projection to fast temporal harmonics

Fields in Penrose coordinates. The unit fast beat (`spark`)
has temporal phase given by a vector on Y and the angle (components
`dial`, `wheel`). We use fields periodic only up to this fast phase
(`Fast`); or more generally transforming by some carrier beat when
the fast phase is unchanged (`Alert`). This leaves the beat defined
only up to fast shifts. Project to individual beats by Fourier series
in Y (`flash`).

No need for nonresonance between fast and slow clocks to do this
analysis; it acts within each fixed slow label.
-/

section

open ZoomCalc
open scoped Matrix ComplexConjugate ZoomCalc.Tablet FastAdd

variable [Zoom] [Request] [Design] [Forecast]

abbrev spark : Beat := (1, 0)

variable (s : Stage)

def dial := s.α * (s.ct * s.fast)
def wheel := s.τ * s.fast

abbrev Quick {A : Type} (f : K4 → A) := Fast (dial s) (wheel s) f

def Turn (y k : K) : Prop :=
  IntK (dial s * y / (2*K.pi) + wheel s * k)

def Alert {A : Type} [SMul KC A] (j : Beat) (f : K4 → A) :=
  ∀ X y z k, IntK k → Turn s y k →
    f (X + shift4 y z k) = ph (lab s j) y z k • f X

theorem spark_lab : lab s spark = ((dial s, 0), wheel s) := by
  simp [spark, lab_eq, Stage.sound, Clk.tone, dial, wheel]

def stride := 2*K.pi / dial s
def step (t : K) : K4 := shift4 (stride s * t) 0 0
def osc (i : Beat) (t : K) := KC.phase (-(lab s i).b * (stride s * t))

variable {A : Type}

def glance [SMul KC A] (i : Beat) (f : K4 → A) (X : K4) (t : K) :=
  osc s i t • f (X + step s t)

def flash [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] [SMul KC A]
    (j i : Beat) (f : K4 → A) (X : K4) : A :=
  if i.2 = j.2 then ∫ᶻ t, glance s i f X t ∂unitZ else 0

variable {s} {i j : Beat} {f g : K4 → A}

theorem dial_ne (hs : s.Valid) : dial s ≠ 0 :=
  mul_ne_zero hs.frame.α_pos.ne' (mul_ne_zero hs.frame.drift.ct_ne hs.clk.fast_pos.ne')

theorem stride_dial (hs : s.Valid) : stride s * dial s = 2*K.pi :=
  div_mul_cancel₀ _ (dial_ne hs)

theorem lab_diff (e : i.2 = j.2) :
    lab s i - lab s j =
      (((i.1.val - j.1.val) * dial s, 0), (i.1.val - j.1.val) * wheel s) := by
  rw [← lab_sub, lab_eq]
  simp [Stage.sound, Clk.tone, e, dial, wheel]
  constructor <;> ring

theorem Turn.ph_eq {y k} (t : Turn s y k) (e : i.2 = j.2) (z) :
    ph (lab s i) y z k = ph (lab s j) y z k := by
  suffices ph (lab s i - lab s j) y z k = 1 by
    rw [← one_mul (ph (lab s j) ..), ← this, ← ph_add, sub_add_cancel]
  rw [lab_diff e, ph, ← KC.wave_eq_one_iff.mpr ((i.1.int.sub j.1.int).mul t), KC.wave]
  congr 1
  simp only [Label.b, Label.q, Label.ell]
  field_simp [K.pi_ne_zero]
  ring

theorem Alert.rotate [SMul KC A] (a : Alert s j f) (e : i.2 = j.2) :
    Alert s i f := fun X y z k h t => by rw [t.ph_eq e z]; exact a X y z k h t

theorem alert_flo [SMul KC A] (a : Flo (lab s i) f) : Alert s i f :=
  fun X y z k h _ => a X y z k h

theorem quick_iff [MulAction KC A] : Quick s f ↔ Alert s 0 f := by
  simp only [Alert, lab_zero, ph_zero, one_smul]
  exact .rfl

theorem quick_flo [MulAction KC A] (e : i.2 = 0) (a : Flo (lab s i) f) :
    Quick s f := quick_iff.mpr ((alert_flo a).rotate e.symm)

section
variable [MulAction KC A]

theorem Alert.glance_shift (a : Alert s i f) (X) {y k τ} (hk : IntK k)
    (h : Turn s (y - stride s * τ) k) (z t) :
    glance s i f (X + shift4 y z k) t =
      ph (lab s i) y z k • glance s i f X (t+τ) := by
  have eq : X + shift4 y z k + step s t =
      X + step s (t+τ) + shift4 (y - stride s * τ) z k := by
    ext l; fin_cases l <;> simp [step, shift4]
    ring
  rw [LampWorks.glance, eq, a _ _ _ _ hk h, LampWorks.glance, smul_smul, smul_smul,
    osc, osc, ph, ph, ← KC.phase_add, ← KC.phase_add]
  congr 2
  ring

theorem Alert.period (a : Alert s i f) (hs : s.Valid) (X) :
    PeriodicZ (glance s i f X) := by
  intro t z hz
  have h : Turn s (0 - stride s * z) 0 := by
    unfold Turn stride
    convert (cartInt_k.mp hz).neg using 1
    field_simp [dial_ne hs, K.pi_ne_zero]
    ring
  have e : shift4 0 0 0 = 0 := by ext l; fin_cases l <;> simp [shift4]
  simpa [ph, e] using (a.glance_shift X .zero h 0 t).symm
end

def strideDir (s : Stage) : K4 := ![stride s, 0, 0, 0]
theorem step_eq (s : Stage) (t) : step s t = t • strideDir s := by
  ext l; fin_cases l <;> simp [step, shift4, strideDir, mul_comm]

section
variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Module KC A]

theorem flash_coeff (hs : s.Valid) (e : i.2 = j.2) (f : K4 → A) (X) :
    flash s j i f X = fourierCoeffZ (glance s j f X) (i.1.val-j.1.val) := by
  rw [flash, ite_eq_left e, fourierCoeffZ_apply]
  refine integralZ_congr fun t _ => ?_
  rw [glance, glance, smul_smul, waveZ, KC.wave, pairZ_k, osc, osc, ← KC.phase_add]
  congr 2
  have h : (lab s i).b - (lab s j).b = _ :=
    congrArg Label.b (lab_diff (s := s) e)
  simp only [Label.b] at h
  linear_combination - (stride s * t) * h - ((i.1.val-j.1.val)*t) * stride_dial hs

theorem flash_miss (s : Stage) (e : i.2 ≠ j.2) (f : K4 → A) :
    flash s j i f = 0 := funext fun X => by rw [flash, ite_eq_right e]; rfl

theorem flash_add (s : Stage) (j i) (f g : K4 → A) :
    flash s j i (f+g) = flash s j i f + flash s j i g := by
  funext X
  simp only [Pi.add_apply, flash, glance, smul_add]
  split
  · exact integralZ_add ..
  · exact (add_zero _).symm

theorem flash_zero (s : Stage) (j i) : flash s j i (0 : K4 → A) = 0 :=
  add_left_cancel (a := flash s j i 0) (by rw [← flash_add, add_zero, add_zero])

variable [IsScalarTower K KC A]

theorem flash_smul (s : Stage) (j i) (c : KC) (f : K4 → A) :
    flash s j i (c • f) = c • flash s j i f := by
  funext X
  simp only [Pi.smul_apply, flash, glance, smul_comm _ c]
  split
  · exact integralZ_csmul ..
  · exact (smul_zero _).symm

variable {R D T : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
  [Reps D T] {U : Set D}

theorem lifts_glance {k : D → Beat} {t : D → K} {X : D → K4}
    {v : D → K4 → A} (s : Stage) (hk : LiftsOn k U) (hv : Rows v U)
    (hx : LiftsOn X U) (ht : LiftsOn t U) :
    LiftsOn (fun d => glance s (k d) (v d) (X d) (t d)) U := by
  simp only [glance, osc, step_eq]
  exact (((hk.post (lab_lifts s)).fst.fst.neg.mul ((LiftsOn.const _).mul ht)).phase).csmul
    (hv.evalOn .id (hx.add (ht.smul (.const _))) fun _ => id)

theorem glance_lifts (s : Stage) (i) (hf : Lifts f) (X) : Lifts (glance s i f X) :=
  lifts_glance s (.const i) (.rconst hf) (.const X) .id

section
variable [GenericTheory] [IntegrationTheory]

theorem lifts_flash {i j : D → Beat} {v : D → K4 → A} {X : D → K4} (s : Stage)
    (hj : LiftsOn j U) (hi : LiftsOn i U) (hv : Rows v U) (hx : LiftsOn X U) :
    LiftsOn (fun d => flash s (j d) (i d) (v d) (X d)) U := by
  refine (hi.snd.eq hj.snd).if_then_else (.integralZ_finite ?_) (.const _)
  exact lifts_glance s (hi.comp LiftsOn.id.fst fun _ h => h.1)
    (hv.pull LiftsOn.id.fst fun _ h => h.1)
    (hx.comp LiftsOn.id.fst fun _ h => h.1) LiftsOn.id.snd

theorem flash_lifts (s : Stage) (j i) (hf : Lifts f) : Lifts (flash s j i f) :=
  lifts_flash s (.const _) (.const _) (.rconst hf) .id

omit [GenericTheory] [IntegrationTheory] in
theorem price_flash [FourierTheory] [PriceSMul KC A]
    (hs : s.Valid) (j i) (hf : Lifts f) {p} (hp : Price p f) :
    Price p (flash s j i f) := by
  by_cases h : i.2 = j.2
  · intro X; rw [flash_coeff hs h]
    refine price_fourierCoeffZ ((glance_lifts s _ hf X).mono (Set.subset_univ _))
      (fun t _ => ?_) _
    simpa only [zero_add, glance, osc] using (Price.phase _).smul (hp.apply _)
  · rw [flash_miss s h]; exact .zero

theorem flash_integral (s : Stage) (j i) (μ : MeasureZ D) [μ.Finite]
    {v : D → K4 → A} (h : Rows v μ.set) (X) :
    flash s j i (fun Y => ∫ᶻ d, v d Y ∂μ) X =
      ∫ᶻ d, flash s j i (v d) X ∂μ := by
  simp only [flash, glance, ← integralZ_csmul]
  by_cases e : i.2 = j.2
  · simp only [ite_eq_left e]
    exact integralZ_swap_finite (lifts_glance s (.const i)
      (h.pull LiftsOn.id.snd fun _ h => h.2) (.const X) LiftsOn.id.fst)
  · simp [e]

omit [GenericTheory] in
theorem hol_flash {B : Type} [Arcs B] {V : Set B} {X : B → K4}
    (hf : Lifts f) (h : ∀ t, Hol (fun b => f (X b + step s t)) V) (j i) :
    Hol (fun b => flash s j i f (X b)) V := by
  by_cases e : i.2 = j.2
  · simp only [flash, ite_eq_left e]
    exact hol_integralZ
      (fun t _ => (h t).linear ((LinearMap.lsmul KC A (osc s i t)).restrictScalars K))
      (fun b _ => (glance_lifts s i hf (X b)).integrableZ unitZ)
  · rw [flash_miss s e]; exact .const _

end

variable [FourierTheory]

theorem Alert.flo (a : Alert s j f) (hs : s.Valid) (hf : Lifts f) (i) :
    Flo (lab s i) (flash s j i f) := by
  by_cases e : i.2 = j.2
  swap; · rw [flash_miss s e]; exact .zero
  intro X y z k hk
  let τ := dial s * y / (2*K.pi) + wheel s * k
  have t : Turn s (y - stride s * τ) k := by
    unfold Turn τ stride
    convert IntK.zero using 1
    field_simp [dial_ne hs, K.pi_ne_zero]
    ring
  have c := fourierCoeffZ_translate (glance_lifts s i hf X)
    ((a.rotate e).period hs X) τ .zero
  simp only [fourierCoeffZ_apply, neg_zero, waveZ_zero_left, one_smul] at c
  rw [flash, flash, ite_eq_left e, ite_eq_left e, ← c, ← integralZ_csmul]
  exact integralZ_congr fun _ _ => (a.rotate e).glance_shift X hk t z _

theorem flash_flo (hs : s.Valid) {k} (e : k.2 = j.2)
    (hf : Flo (lab s k) f) (i) :
    flash s j i f = if i = k then f else 0 := by
  by_cases h : i.2 = k.2
  swap
  · rw [ite_eq_right (fun t => h (congrArg Prod.snd t))]
    exact flash_miss s (e ▸ h) f
  have E : flash s j i f = flash s k i f := by funext _; rw [flash, flash, e]
  rw [E]
  funext X
  have c : glance s k f X = fun _ => f X := by
    funext t
    rw [glance, step, hf _ _ _ _ .zero, smul_smul, osc, ph, ← KC.phase_add]
    simp
  rw [flash_coeff hs h, c,
    fourierCoeffZ_const _ (cartInt_k.mpr (i.1.int.sub k.1.int))]
  by_cases g : i = k
  · subst i; simp
  · rw [ite_eq_right fun t => g (Prod.ext (Zed.ext (sub_eq_zero.mp t)) h),
      ite_eq_right g]; rfl

theorem by_flash (hs : s.Valid) (a : Alert s j f) (b : Alert s j g)
    (hf : Lifts f) (hg : Lifts g)
    (h : ∀ i, flash s j i f = flash s j i g) :
    f = g := by
  funext X
  suffices glance s j f X = glance s j g X by
    simpa [glance, osc, step_eq] using congrFun this 0
  refine fourierCoeffZ_inj (glance_lifts s j hf X) (a.period hs X)
    (glance_lifts s j hg X) (b.period hs X) fun k hk => ?_
  let i : Beat := (⟨k + j.1.val, (cartInt_k.mp hk).add j.1.int⟩, j.2)
  have e : i.2 = j.2 := rfl
  have c : i.1.val - j.1.val = k := add_sub_cancel_right _ _
  rw [← c, ← flash_coeff hs e, ← flash_coeff hs e, h]

/-- If demodulated width is `w` in the fast phase, carriers change
only within a `w` fast window. -/
theorem Alert.width (a : Alert s j f) (hs : s.Valid) (hf : Lifts f) {w}
    (h : ∀ X t, Hol (glance s j f X) (disc w t))
    (ne : flash s j i f ≠ 0) : i.2 = j.2 ∧ Price (-w) (i.1.val - j.1.val) := by
  have e := of_not_not fun d => ne (flash_miss s d f)
  refine ⟨e, ?_⟩
  obtain ⟨X,hx⟩ := Function.ne_iff.mp ne
  rw [flash_coeff hs e] at hx
  exact (hol_iff_fourierCoeffZ (glance_lifts s _ hf X) (a.period hs X)).mp
    (h X) _ (cartInt_k.mpr (i.1.int.sub j.1.int)) hx

variable [GenericTheory] [IntegrationTheory]

theorem Alert.recover (a : Alert s j f) (hs : s.Valid) (hf : Lifts f)
    (μ : MeasureZ Beat) [μ.Finite]
    (single : ∀ (v : Beat → A) (i : Beat), (∀ k, k ≠ i → v k = 0) →
      (v i ≠ 0 → i ∈ μ.set) → ∫ᶻ k, v k ∂μ = v i)
    (supp : ∀ i, flash s j i f ≠ 0 → i ∈ μ.set) :
    (fun X => ∫ᶻ i, flash s j i f X ∂μ) = f := by
  have A' (i) : Alert s j (flash s j i f) := by
    by_cases e : i.2 = j.2
    · exact (alert_flo (a.flo hs hf i)).rotate e.symm
    · rw [flash_miss s e]; exact alert_flo .zero
  refine by_flash hs ?_ a ?_ hf ?_
  · intro X y z k h t
    rw [← integralZ_csmul]
    exact integralZ_congr fun i _ => A' i X y z k h t
  · exact .integralZ_finite (lifts_flash s (.const j) LiftsOn.id.snd
      (.rconst hf) LiftsOn.id.fst)
  · intro i; funext X
    rw [flash_integral _ _ _ _ (lifts_flash s (.const j) LiftsOn.id.fst
      (.rconst hf) LiftsOn.id.snd)]
    have E (k) : flash s j i (flash s j k f) = if i = k then flash s j k f else 0 := by
      by_cases t : k.2 = j.2
      · exact flash_flo hs t (a.flo hs hf k) _
      · rw [flash_miss s t, flash_zero, ite_self]
    simp only [E]
    rw [single _ i]
    · rw [ite_eq_left rfl]
    · intro k hk; rw [ite_eq_right (Ne.symm hk)]; rfl
    · rw [ite_eq_left rfl]
      exact fun d => supp i fun e => d (congrFun e X)

end

section
variable (s)

local notation "Mat" => Matrix (Fin 4) (Fin 4) KC

omit [Request] [Design] [Forecast] in
theorem int_entry {D : Type} (μ : MeasureZ D) (f : D → Mat) (j k) :
    integralZ μ f j k = ∫ᶻ x, f x j k ∂μ := by
  let l : Mat →ₗ[K] KC := ⟨⟨fun M => M j k, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  exact map_integralZ μ f l

theorem sym_flash (j i) {f : MF} (hf : SymF f) :
    SymF (flash s j i f) := by
  intro X
  unfold flash
  split
  · refine Matrix.ext fun b c => ?_
    simp only [Matrix.transpose_apply, int_entry, glance, Matrix.smul_apply]
    simp_rw [fun X => (hf X).apply b c]
  · exact Matrix.transpose_zero

theorem bar_flash (j i) (f : MF) :
    bar (flash s j i f) = flash s (-j) (-i) (bar f) := by
  funext X; refine Matrix.ext fun b c => ?_
  simp only [bar, Matrix.map_apply, flash, Prod.snd_neg, neg_inj]
  split
  · rw [int_entry, int_entry, conj_integralZ]
    refine integralZ_congr fun t _ => ?_
    simp only [glance, osc, lab_neg, Label.b, Prod.fst_neg, Matrix.smul_apply,
      bar, Matrix.map_apply, smul_eq_mul, map_mul, KC.conj_phase, neg_mul]
  · exact map_zero _

theorem rev_flash [FourierTheory] {f : MF} (hs : s.Valid) (a : Alert s j f)
    (hf : Lifts f) (i) :
    revF (flash s j i f) = flash s (-j) (-i) (revF f) := by
  funext X; refine Matrix.ext fun b c => ?_
  simp only [revF, Matrix.of_apply, flash, Prod.snd_neg, neg_inj]
  split
  · next e =>
    have h := fourierCoeffZ_reflect (glance_lifts s i hf (rev X))
      ((a.rotate e).period hs _) .zero
    simp only [fourierCoeffZ_apply, neg_zero, waveZ_zero_left, one_smul] at h
    rw [← h, int_entry, int_entry, ← integralZ_smul]
    refine integralZ_congr fun t _ => ?_
    simp only [glance, osc, lab_neg, Label.b, Prod.fst_neg, Matrix.smul_apply,
      revF, Matrix.of_apply, neg_neg, neg_mul, mul_neg,
      step, rev_add, rev_shift4, neg_zero]
    exact smul_comm ..
  · exact smul_zero _

theorem mean_dc (x) (f : K4 → KC) (e : j.2 = 0) :
    meanFast (dial s) x f = mean (fun u => flash s j 0 f (section4 x u)) := by
  refine mean_congr fun u => ?_
  rw [flash, Prod.snd_zero, ite_eq_left e.symm, mean]
  refine integralZ_congr fun t _ => ?_
  rw [glance, osc, lab_zero]
  simp only [Label.b, Prod.fst_zero, neg_zero, zero_mul, KC.phase_zero, one_smul]
  congr 1
  ext l; fin_cases l <;> simp [step, stride, section4, shift4, div_eq_mul_inv]
  ring

end

/-! ### Widths for the installation

We will work with `Young` fields; they allow fast-phase width
`reach`, chosen to accommodate a Penrose Y-width of `az`. FFT
projection preserves `Young` exactly.
-/

variable (s)

abbrev start := s.fy (0.15*s.b')
abbrev az := s.fy (0.16*s.b') - shrink s
abbrev filament := s.fy (0.42*s.b')
abbrev roundness := s.fy (0.48*s.b')
abbrev depth := roundness s - shrink s

def value := Classical.epsilon (fun p => ExactPrice p (dial s))
abbrev reach := az s + value s
abbrev brim := s.fy (0.28*s.b')

theorem filament_nonneg : 0 ≤ filament s := by xpay s.weight_pos []

abbrev clearBox (t) := shadowBox 1 (az s) (filament s) t (depth s)

structure Young {R : Type} [Arcs A] [Reps A R] (f : K4 → A) : Prop where
  lifts : Lifts f
  tube (t) : Tube 1 (az s) (filament s) t (depth s) f

variable {s}

theorem exact_value (hs : s.Valid) : ExactPrice (value s) (dial s) :=
  Classical.epsilon_spec (exists_exact (dial_ne hs))

abbrev coast (s : Stage) := s.fy (0.11*s.b')

theorem price_dial (hs : s.Valid) : Price (shrink s - coast s) (dial s) :=
  ((exactPrice_alpha s).price.mul
    (hs.frame.drift.ct_price.mul hs.clk.fast_price)).mono (by xpay s.weight_pos [])

theorem value_le (hs : s.Valid) : value s ≤ shrink s + coast s := by
  have p : Price (-(shrink s + coast s)) (dial s)⁻¹ := by
    rw [dial, mul_inv, mul_inv]
    exact ((exactPrice_alpha s).low.inv.mul
      (hs.frame.drift.ct_inv_price.mul hs.clk.fast_inv_price)).mono
        (by xpay s.weight_pos [])
  exact neg_le_neg_iff.mp (p.le (exact_value hs).inv.low)

theorem reach_lt (hs : s.Valid) : reach s < brim s :=
  lt_of_le_of_lt (add_le_add le_rfl (value_le hs)) (by xpay s.weight_pos [])

theorem reach_nonneg (hs : s.Valid) : 0 ≤ reach s :=
  le_trans (by xpay s.weight_pos [])
    (add_le_add le_rfl ((price_dial hs).le (exact_value hs).low))

theorem stride_price (hs : s.Valid) : Price (-value s) (stride s) := by
  rw [stride, div_eq_mul_inv, ← zero_add (-value s)]
  exact (((Price.ofNat 2).mul .pi_const).mono (by norm_num : (0:ℝ) ≤ 0+0)).mul (exact_value hs).low.inv

theorem Young.turn_hol {R : Type} [Arcs A] [Reps A R]
    (hf : Young s f) (hs : s.Valid) (X t) :
    Hol (fun u => f (X + step s u)) (disc (reach s) t) := by
  have hh : Hol (fun u => X + step s u) (disc (reach s) t) := by
    simp only [step_eq]
    exact (Hol.const _).add (.smul .id (.const _))
  refine (hf.tube (X 2) (X + step s t)).comp hh fun u hu => ?_
  simp only [shadowBox, Set.mem_ofPred_eq, slope_one, step, shift4, Pi.add_apply]
  have a := (stride_price hs).mul_high (mem_disc.mp hu)
  rw [reach, add_comm (az s), ← add_assoc, neg_add_cancel, zero_add, mul_sub] at a
  simpa [mem_disc] using a

theorem box_shift {t X} (s : Stage) (u) :
    Set.MapsTo (fun Y => Y + step s u) (clearBox s t X)
      (clearBox s t (X + step s u)) := by
  intro Y h
  simpa [clearBox, shadowBox, slope_one, mem_disc, step, shift4] using! h

namespace Young

variable {R : Type} [Arcs A] [Reps A R]

theorem uniform (hf : Young s f) : UniformZ (filament s) f where
  lifts := hf.lifts
  hol X := (hf.tube (X 2)).hol_disc_one (by xpay s.weight_pos []) le_rfl
    (by xpay s.weight_pos []) mem_disc_self

theorem reg (hf : Young s f) : Reg f := ⟨_, hf.uniform⟩

theorem shell (hf : Young s f) : Shell (filament s) (depth s) f :=
  shell_iff.mpr fun t => (hf.tube t).cone (.one (filament_nonneg s))

theorem zero [Zero A] : Young s (0 : K4 → A) :=
  ⟨.const _, fun _ => .zero⟩

variable [AddCommGroup A] [Module K A] [Prices A] [Cart A]
  [AddCommGroup R] [Module ℝ R] [RepsCart A R]

theorem add (hf : Young s f) (hg : Young s g) : Young s (f+g) :=
  ⟨hf.lifts.add hg.lifts, fun t => (hf.tube t).add (hg.tube t)⟩

theorem sub (hf : Young s f) (hg : Young s g) : Young s (f-g) :=
  ⟨hf.lifts.sub hg.lifts, fun t => (hf.tube t).sub (hg.tube t)⟩

theorem linear {B S : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
    (hf : Young s f) (L : A →ₗ[K] B) : Young s (fun X => L (f X)) :=
  ⟨hf.lifts.linear L, fun t => (hf.tube t).linear L⟩

theorem smul (hf : Young s f) (c : K) : Young s (c • f) :=
  hf.linear (LinearMap.lsmul K A c)

variable [Module KC A] [IsScalarTower K KC A]

theorem csmul (hf : Young s f) (c : KC) : Young s (c • f) :=
  hf.linear ((LinearMap.lsmul KC A c).restrictScalars K)

theorem project [IntegrationTheory] [GenericTheory]
    (hf : Young s f) (j i) : Young s (flash s j i f) where
  lifts := flash_lifts s j i hf.lifts
  tube t X := hol_flash hf.lifts
    (fun u => (hf.tube t (X + step s u)).comp (.add .id (.const _)) (box_shift s u)) j i

end Young

structure Glow (s : Stage) (f : MF) : Prop extends Young s f where
  quick : Quick s f
  sym : SymF f
  reality : bar f = f
  reversible : revF f = f

namespace Quick

theorem post {B : Type} (hf : Quick s f) (k : A → B) : Quick s (fun X => k (f X)) :=
  fun X y z i h t => congrArg _ (hf X y z i h t)

theorem add [Add A] (hf : Quick s f) (hg : Quick s g) : Quick s (f+g) :=
  fun X y z i h t => congrArg₂ (·+·) (hf X y z i h t) (hg X y z i h t)

theorem sub [Sub A] (hf : Quick s f) (hg : Quick s g) : Quick s (f-g) :=
  fun X y z i h t => congrArg₂ (·-·) (hf X y z i h t) (hg X y z i h t)

theorem axial (hf : Quick s f) (X) : f (Function.update X 1 0) = f X := by
  have e : Function.update X 1 0 = X + shift4 0 (-X 1) 0 := by
    ext l; fin_cases l <;> simp [shift4]
  rw [e]
  exact hf X _ _ _ .zero (by simp)

end Quick

namespace Glow

variable {f g : MF}

theorem zero : Glow s 0 :=
  ⟨.zero, fun _ _ _ _ _ _ => rfl, .zero, bar_zero, revF_zero⟩

theorem add (hf : Glow s f) (hg : Glow s g) : Glow s (f+g) :=
  ⟨hf.toYoung.add hg.toYoung, hf.quick.add hg.quick, hf.sym.add hg.sym,
    by rw [bar_add, hf.reality, hg.reality],
    by rw [revF_add, hf.reversible, hg.reversible]⟩

theorem sub (hf : Glow s f) (hg : Glow s g) : Glow s (f-g) :=
  ⟨hf.toYoung.sub hg.toYoung, hf.quick.sub hg.quick, hf.sym.sub hg.sym,
    by rw [bar_sub, hf.reality, hg.reality],
    by rw [revF_sub, hf.reversible, hg.reversible]⟩

theorem smul (hf : Glow s f) (c : K) : Glow s (c • f) :=
  ⟨hf.toYoung.smul c, hf.quick.post (c • ·), hf.sym.const_smul _,
    by rw [bar_smul_K, hf.reality],
    by rw [revF_smul, hf.reversible]⟩

end Glow

/-! ### Harmonic support and an outer window -/

def Snug (s : Stage) (i : Beat) :=
  i.2 = 0 ∧ Price (-reach s) i.1.val

def Peek (s : Stage) (i : Beat) :=
  i.2 = 0 ∧ i ∈ Beat.box (Zed.floor (mon (-brim s)))

theorem Snug.spark (hs : s.Valid) : Snug s spark :=
  ⟨rfl, Price.one.mono (neg_nonpos.mpr (reach_nonneg hs))⟩

theorem Snug.neg (e : Snug s i) : Snug s (-i) :=
  ⟨by simp [e.1], e.2.neg⟩

theorem Snug.peek (e : Snug s i) (hs : s.Valid) : Peek s i := by
  refine ⟨e.1, Beat.mem_box_of_price ⟨e.2, ?_⟩ (neg_lt_neg (reach_lt hs))⟩
  simp only [Beat.pair_snd, e.1, Zed.val_zero]
  exact .zero

theorem Peek.zero : Peek s 0 :=
  ⟨rfl, Beat.mem_box_of_price (p := 0) .zero (by xpay s.weight_pos [])⟩

theorem Peek.neg_iff : Peek s (-i) ↔ Peek s i := by
  simp only [Peek, Prod.snd_neg, neg_eq_zero, Beat.neg_mem_box]

theorem peek_lifts (s : Stage) : Lifts (Peek s) :=
  (LiftsOn.id.snd.eq (.const _)).and (Beat.lifts_box .id (.const _))

theorem Peek.allows (e : Peek s i) : s.Allows (brim s) i :=
  ⟨fun _ => e.1, Beat.price_of_mem_box e.2⟩

theorem Peek.tick (e : Peek s i) : Tick s i :=
  e.allows.mono (by xpay s.weight_pos [])

theorem tick_mem (e : Tick s i) : i ∈ s.beats.set :=
  Stage.Allows.mem_beats e (by xpay s.weight_pos [])

theorem Peek.lab (e : Peek s i) (hs : s.Valid) :
    Price (-filament s) (lab s i) ∧ Price (shrink s - filament s) (lab s i).b := by
  have u := hs.price_sound e.allows.2
  have p := (exactPrice_alpha s).price.mul (hs.frame.drift.ct_price.mul u)
  have q := hs.frame.drift.τ_price.mul u
  rw [lab_eq]
  exact ⟨⟨⟨p.mono (by xpay s.weight_pos []), .zero⟩, q.mono (by xpay s.weight_pos [])⟩,
    p.mono (by xpay s.weight_pos [])⟩

theorem Snug.price (e : Snug s i) (hs : s.Valid) : Price (-az s) (lab s i).b := by
  have eq : (lab s i).b = i.1.val * dial s := by
    simpa [lab_b, Stage.sound, Clk.tone, e.1, dial] using
      show s.α * (s.ct * (i.1.val * s.fast)) = i.1.val * (s.α * (s.ct * s.fast)) by ring
  rw [eq]
  simpa [reach] using e.2.mul (exact_value hs).price

theorem Glow.snug [FourierTheory] {f : MF} (hf : Glow s f) (hs : s.Valid)
    (ne : flash s 0 i f ≠ 0) : Snug s i := by
  have h (X t) : Hol (glance s 0 f X) (disc (reach s) t) := by
    unfold glance
    simpa [osc, Label.b, lab_zero] using hf.turn_hol hs X t
  simpa [Snug] using (quick_iff.mp hf.quick).width hs hf.lifts h ne

theorem young_shell [ArcTheory] [ElemTheory] {f : MF} (hs : s.Valid)
    (e : Snug s i) (hf : Lifts f) (ff : Flo (lab s i) f)
    (w : Shell (filament s) (depth s) f) : Young s f :=
  ⟨hf, fun t => (shell_iff.mp w t).tube (.one (filament_nonneg s))
    ff (e.price hs) (by rw [lab_q]; exact .zero)⟩

end

/-!
## Field operator utilities for beacons

Here the backgrounds needn't be stationary. Width, quasi-periods,
and integration against tables.
-/

open ZoomCalc
open scoped Matrix ComplexConjugate ZoomCalc.Tablet FastAdd

open Soft.Cauchy

variable [Zoom]

local notation "Mat" => Matrix (Fin 4) (Fin 4) KC
local notation "RealMat" => Matrix (Fin 4) (Fin 4) K

/-- Cast and real part. -/
def atlas : RealMat →ₗ[K] Mat where
  toFun M := M.map (algebraMap K KC)
  map_add' _ _ := Matrix.ext fun _ _ => map_add (algebraMap K KC) _ _
  map_smul' c M := Matrix.ext fun i j => by
    exact (map_mul (algebraMap K KC) c (M i j)).trans (Algebra.smul_def c _).symm

def flesh : Mat →ₗ[K] RealMat where
  toFun M := M.map KC.re
  map_add' _ _ := Matrix.ext fun _ _ => by simp
  map_smul' _ _ := Matrix.ext fun _ _ => by simp

theorem flesh_atlas (M) : flesh (atlas M) = M :=
  Matrix.ext fun _ _ => KC.ofK_re _

variable {G : Rest} {f g : MF} {p : ℝ}

theorem atlas_flesh (h : bar f = f) (X) : atlas (flesh (f X)) = f X := by
  refine Matrix.ext fun i j => ?_
  change (KC.ofK (f X i j).re) = _
  have e : conj (f X i j) = _ := congrArg (fun m => m X i j) h
  have a : -(f X i j).im = (f X i j).im := by simpa using congrArg KC.im e
  ext
  · simp
  · rw [KC.ofK_im]; linear_combination a / 2

theorem price_flesh {M} (h : Price p M) : Price p (flesh M) :=
  fun i j => (h.entry i j).re

theorem price_atlas {M} (h : Price p M) : Price p (atlas M) :=
  fun i j => (h.entry i j).ofK

theorem price_gc_iff {H : Rest} :
    Price p (G.gc - H.gc) ↔ Price p (G.g - H.g) := by
  change (∀ X, Price p (atlas (G.g X) - atlas (H.g X))) ↔ _
  simp only [← map_sub]
  exact ⟨fun h X => by simpa [flesh_atlas] using price_flesh (h X),
    fun h X => price_atlas (h X)⟩

/-! ### Jet expansion and holomorphic width -/

open Invoice

section
variable {D : Set K4}

theorem hol_mu [ElemTheory]
    (v : G.Live) (h : Hol G.g D) : Hol G.mu D := by
  have eq : G.mu = fun X => KC.ofK (K.sqrt (-(G.g X).det)) := by
    funext X
    change KC.ofK (K.sqrt |(G.g X).det|) = _
    rw [abs_of_neg (v.neg X)]
  rw [eq]
  intro a ha da
  exact ((h.detZ.neg ha da).sqrt (v.det _).neg.low
    (fun t _ => (v.det _).neg.price.sub (v.det _).neg.price)).ofK

theorem hol_gc (h : Hol G.g D) : Hol G.gc D := h.linear atlas

variable [ArcTheory]

theorem hol_jet (d : WideZ D) (h : Hol f D) (t) :
    Hol (fun X => jet4 f X t) D := by
  cases t with
  | v i j => exact h.entryZ i j
  | d k i j => exact (h.entryZ i j).hol_difZ_const d (Pi.single k 1)
  | dd k l i j =>
    exact ((h.entryZ i j).hol_difZ_const d (Pi.single l 1)).hol_difZ_const d (Pi.single k 1)

variable [ProfileTheory] [ElemTheory]

theorem hol_base (d : WideZ D) (v : G.Live) (h : Hol G.g D) :
    Hol G.base D := by
  refine hol_pi_iff.mpr ?_
  rintro (t|_|_|_|_)
  · exact hol_jet d (hol_gc h) _
  · exact (hol_gc h).detZ.inv fun X _ => v.fieldCost.det X
  · exact hol_mu v h
  · exact .const _
  · exact .const _

omit [ProfileTheory] [ElemTheory] [ArcTheory] in
theorem hol_lc (h : Hol G.base D) (t i j) :
    Hol (fun X => Lc t (G.base X) i j) D :=
  (kernel_L t i j).recipe.hol.comp h (fun _ _ => trivial)

theorem hol_L (d : WideZ D) (v : G.Live) (h : Hol G.g D) (r : Hol f D) :
    Hol (G.L f) D := by
  refine hol_pi_iff.mpr fun i => hol_pi_iff.mpr fun j => ?_
  simp only [expand_live v]
  exact .sum fun t _ => (hol_lc (hol_base d v h) t i j).mul (hol_jet d r t)

theorem hol_row (d : WideZ D) (v : G.Live) (h : Hol G.g D) (r : Hol f D) :
    Hol (row G f) D :=
  hol_pi_iff.mpr fun j => (Hol.const _).mul
    (((hol_L d v h r).matMulZ (hol_gc h)).entryZ 2 j)
end

section
variable [Request] [Design] [Forecast] {s : Stage}
open EE.Spot

namespace Quick

theorem D {u : K4 → KC} (q : Quick s u) (i) : Quick s (Cal.D i u) := by
  intro X y z k h t
  refine difZ_congr_line (.of_forall fun _ => ?_)
  rw [add_right_comm, q _ _ _ _ h t]

theorem dm' (q : Quick s f) : Quick s (dm f) := fun X y z k h t =>
  funext fun l => Matrix.ext fun i j =>
    (q.post (fun m => m i j)).D l X y z k h t

theorem ddm' (q : Quick s f) : Quick s (ddm f) := fun X y z k h t =>
  funext fun l => funext fun l' => Matrix.ext fun i j =>
    ((q.post (fun m => m i j)).D l').D l X y z k h t

theorem gc (q : Quick s G.g) : Quick s G.gc := q.post atlas

theorem mu (q : Quick s G.g) : Quick s G.mu := by
  intro X y z k h t
  rw [Rest.mu, vol, q _ _ _ _ h t]; rfl

theorem ground (q : Quick s G.g) : Quick s G.groundDen := by
  intro X y z k h t
  rw [Rest.groundDen, EE.Spot.density, q.mu _ _ _ _ h t, q.gc _ _ _ _ h t,
    q.gc.dm' _ _ _ _ h t, q.gc.ddm' _ _ _ _ h t]; rfl

theorem linear (q : Quick s G.g) (r : Quick s f) : Quick s (G.L f) := by
  intro X y z k h t
  rw [Rest.L, linDensity, q.mu _ _ _ _ h t, q.gc _ _ _ _ h t,
    q.gc.dm' _ _ _ _ h t, q.gc.ddm' _ _ _ _ h t, r _ _ _ _ h t,
    r.dm' _ _ _ _ h t, r.ddm' _ _ _ _ h t]; rfl

theorem base (q : Quick s G.g) : Quick s G.base := by
  intro X y z k h t
  have e : jet4 G.gc (X + shift4 y z k) = jet4 G.gc X := by
    funext u
    cases u <;> simp only [jet4, q.gc _ _ _ _ h t, q.gc.dm' _ _ _ _ h t,
      q.gc.ddm' _ _ _ _ h t]
  rw [Rest.base, e, q.gc _ _ _ _ h t, q.mu _ _ _ _ h t]; rfl

end Quick
end

section
variable [ArcTheory] [TransferTheory] [FilterTheory]

theorem flo_jet (r : Reg f) {l} (q : Flo l f) : Flo l (jet4 f) := by
  refine .pi fun t => ?_
  cases t with
  | v i j => exact q.entry i j
  | d k i j => exact (q.entry i j).D (r.entry i j).holAt k
  | dd k l i j =>
    exact ((q.entry i j).D (r.entry i j).holAt l).D ((r.entry i j).D l).holAt k

/-- Freeze the varying field; evaluate the metric coefficients of
the operator at a translated point. -/
theorem row_shift {l} (r : Reg f) (q : Flo l f) (v : G.Live)
    (X y z) {k} (h : IntK k) (j) :
    row G f (X + shift4 y z k) j =
      ph l y z k *
      (2 * ∑ i, (∑ t, Lc t (G.base (X + shift4 y z k)) 2 i * jet4 f X t) *
        G.gc (X + shift4 y z k) i j) := by
  simp only [row, Matrix.mul_apply, expand_live v, flo_jet r q X y z k h,
    Pi.smul_apply, smul_eq_mul]
  rw [mul_left_comm (ph ..)]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc (ph ..), Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

variable [Request] [Design] [Forecast] {s : Stage}

theorem alert_row (v : G.Live) (a : Quick s G.g)
    (r : Reg f) {i} (q : Flo (lab s i) f) : Alert s i (row G f) := by
  intro X y z k h t
  funext j
  rw [row_shift r q v X y z h, a.base X y z k h t, a.gc X y z k h t]
  simp only [row, Matrix.mul_apply, expand_live v, Pi.smul_apply, smul_eq_mul]

end

section
variable [Request] [Design] [Forecast] {s : Stage}

theorem box_wide (s : Stage) (t X) : WideZ (clearBox s t X) :=
  (Grid.one (filament_nonneg s)).wide _

theorem Young.gc (h : Young s G.g) : Young s G.gc :=
  h.linear atlas

variable [ProfileTheory] [ElemTheory] [ArcTheory]

theorem Young.base (h : Young s G.g) (v : G.Live) : Young s G.base where
  lifts := .pi fun i => (v.fieldLive.reg_base i).lifts
  tube t X := hol_base (box_wide s t X) v (h.tube t X)

theorem Young.L (h : Young s G.g) (v : G.Live) (hf : Young s f) :
    Young s (G.L f) where
  lifts := (v.fieldLive.reg_L hf.reg).lifts
  tube t X := hol_L (box_wide s t X) v (h.tube t X) (hf.tube t X)

variable [TransferTheory] [FilterTheory]

theorem hol_glance_row (hs : s.Valid) (v : G.Live) (h : Young s G.g)
    (r : Reg f) {i} (q : Flo (lab s i) f) (X t) :
    Hol (glance s i (row G f) X) (disc (reach s) t) := by
  refine hol_pi_iff.mpr fun j => ?_
  have e (u) : osc s i u * ph (lab s i) (stride s*u) 0 0 = 1 := by
    rw [osc, ph, ← KC.phase_add]
    simp
  simp only [glance, Pi.smul_apply, smul_eq_mul, step, row_shift r q v _ _ _ IntK.zero]
  simp only [← mul_assoc (osc ..), e, one_mul]
  have b := (h.base v).turn_hol hs X t
  have c := h.gc.turn_hol hs X t
  exact (Hol.const _).mul (.sum fun k _ => Hol.mul
    (.sum fun t _ => ((kernel_L t 2 k).recipe.hol.comp b (fun _ _ => trivial)).mul (.const _))
    (c.entryZ k j))

end

/-! ### Superposition -/

section
variable {D R : Type} [Reps D R] {μ : MeasureZ D} [μ.Finite]
  {v : D → MF} {w : ℝ}

def castLight (μ : MeasureZ D) (v : D → MF) : MF :=
  fun X => ∫ᶻ i, v i X ∂μ

theorem sym_cast (h : ∀ i ∈ μ.set, SymF (v i)) : SymF (castLight μ v) := by
  intro X
  refine Matrix.ext fun j k => ?_
  rw [Matrix.transpose_apply, castLight, int_entry, int_entry]
  exact integralZ_congr fun i e => (h i e X).apply _ _

theorem normal_cast (h : ∀ i ∈ μ.set, NormalF (v i)) : NormalF (castLight μ v) where
  sym := sym_cast fun i hi => (h i hi).sym
  row X j := by
    rw [castLight, int_entry, ← integralZ_zero μ]
    exact integralZ_congr fun i hi => (h i hi).row X j

theorem keep_cast (μ : MeasureZ D) (v : D → MF) :
    keepOff 2 (castLight μ v) = castLight μ (fun i => keepOff 2 (v i)) := by
  funext X; refine Matrix.ext fun j k => ?_
  by_cases e : j = 2 ∨ k = 2 <;> simp [castLight, keepOff, int_entry, e]

variable [IntegrationTheory]

theorem hol_cast {S : Set K4} (h : Rows v μ.set) (r : ∀ i ∈ μ.set, Hol (v i) S) :
    Hol (castLight μ v) S :=
  hol_integralZ r (fun X _ => (h.eval (.const X)).integrableZ)

theorem D_cast (h : Rows v μ.set) (r : ∀ i ∈ μ.set, UniformZ w (v i)) (k) :
    Cal.D k (castLight μ v) = castLight μ (fun i => Cal.D k (v i)) :=
  funext fun X => (hasDifZ_integralZ_finite_hol
    (fun i hi => (r i hi).hol X)
    (fun Y _ => h.eval (.const Y)) (.disc w X) (Pi.single k 1)).difZ

variable [GenericTheory]

omit [IntegrationTheory] in
theorem lifts_cast (h : Rows v μ.set) : Lifts (castLight μ v) :=
  LiftsOn.integralZ_finite (h.evalOn LiftsOn.id.snd LiftsOn.id.fst fun _ h => h.2)

theorem uniform_cast (h : Rows v μ.set) (r : ∀ i ∈ μ.set, UniformZ w (v i)) :
    UniformZ w (castLight μ v) :=
  ⟨lifts_cast h, fun X => hol_cast h fun i hi => (r i hi).hol X⟩

variable [TransferTheory] [FilterTheory] [ArcTheory]

theorem jet_cast (h : Rows v μ.set) (r : ∀ i ∈ μ.set, UniformZ w (v i)) (X t) :
    jet4 (castLight μ v) X t = ∫ᶻ i, jet4 (v i) X t ∂μ := by
  have s : Reg (castLight μ v) := ⟨_, uniform_cast h r⟩
  cases t with
  | v _ _ => exact int_entry ..
  | d k i j =>
    rw [jet4, dm_eq s, D_cast h r, castLight, int_entry]
    exact integralZ_congr fun a ha => by rw [jet4, dm_eq ⟨_, r a ha⟩]
  | dd k l i j =>
    rw [jet4, ddm_eq s, D_cast h r,
      D_cast (rows_D h r l) (fun a ha => (r a ha).difZ_dir _), castLight, int_entry]
    exact integralZ_congr fun a ha => by rw [jet4, ddm_eq ⟨_, r a ha⟩]

theorem L_cast (h : Rows v μ.set) (r : ∀ i ∈ μ.set, UniformZ w (v i)) (b : G.Live) :
    G.L (castLight μ v) = castLight μ (fun i => G.L (v i)) := by
  funext X; refine Matrix.ext fun i j => ?_
  rw [expand_live b]
  simp_rw [jet_cast h r, ← integralZ_const_mul_c]
  rw [castLight, int_entry]
  rw [← integralZ_sum]
  exact integralZ_congr fun _ _ => (expand_live b ..).symm

theorem row_cast (h : Rows v μ.set) (r : ∀ i ∈ μ.set, UniformZ w (v i)) (b : G.Live)
    (X j) :
    row G (castLight μ v) X j = ∫ᶻ i, row G (v i) X j ∂μ := by
  rw [row, L_cast h r b]
  simp only [Matrix.mul_apply, castLight, int_entry, row]
  rw [integralZ_const_mul_c]
  congr 1
  rw [integralZ_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm, ← integralZ_const_mul_c]
  exact integralZ_congr fun _ _ => mul_comm ..

end

/-! ### Medium for a beacon

Global width and lattice (in Penrose coordinates), with the
metric and cosmological constant affordable even at width
`tolerance`. -/

theorem det_difference {M N : RealMat} (hm : Price p M) (hn : Price p N)
    {q} (h : Price q (M-N)) :
    Price (q + 3*p) (M.det - N.det) := by
  rw [Matrix.det_apply', Matrix.det_apply', ← Finset.sum_sub_distrib]
  refine Price.sum fun e _ => ?_
  have a (s : Finset (Fin 4)) :
      Price (q-p + s.card*p) ((∏ i ∈ s, M (e i) i) - ∏ i ∈ s, N (e i) i) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.prod_empty, Finset.prod_empty, sub_self]; exact .zero
    | insert i s e' ih =>
      rw [Finset.card_insert_of_notMem e', Nat.cast_add, Nat.cast_one,
        Finset.prod_insert e', Finset.prod_insert e']
      refine Price.sub_trans (b := N (e i) i * ∏ j ∈ s, M (e j) j) ?_ ?_
      · rw [← sub_mul]
        have d : Price (s.card*p) (∏ j ∈ s, M (e j) j) := by
          simpa using Price.prod (s := s) (fun j _ => hm.entry (e j) j)
        exact ((h.entry _ _).mul d).mono (by linarith only)
      · rw [← mul_sub]
        exact ((hn.entry _ _).mul ih).mono (by linarith only)
  have b := a Finset.univ
  rw [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] at b
  rw [← mul_sub]
  exact ((Price.intCast _).mul b).mono (by linarith only)

variable [Request] [Design] [Forecast]

abbrev tolerance (s : Stage) := s.fy 4

theorem filament_le (s : Stage) : filament s ≤ tolerance s :=
  by xpay s.weight_pos []

theorem tol_nonneg (s : Stage) : 0 ≤ tolerance s :=
  (filament_nonneg s).trans (filament_le s)

structure Medium (s : Stage) (G : Rest) : Prop where
  young : Young s G.g
  quick : Quick s G.g
  reversible : G.Reversible
  gaussian : G.Gaussian
  live : G.Live
  price : Price (-tolerance s) G.g
  lam : Price (-tolerance s) G.lam

def plus (G : Rest) (f : MF) : Rest :=
  replace G (G.g + fun X => flesh (f X))

omit [Request] [Design] [Forecast] in
theorem gc_plus (e : bar f = f) : (plus G f).gc = G.gc + f := by
  funext X
  change atlas (_ + flesh (f X)) = _
  rw [map_add, atlas_flesh e]; rfl

omit [Request] [Design] [Forecast] in
theorem plus_zero (G : Rest) : plus G 0 = G := by
  apply Rest.ext
  · rfl
  · funext X
    change G.g X + flesh 0 = _
    rw [map_zero, add_zero]

omit [Request] [Design] [Forecast] in
theorem close_plus (G : Rest) (hp : Price p f) :
    ClosePilot (plus G f) G p :=
  ⟨by
    change Price p ((G.g + _) - G.g)
    rw [add_sub_cancel_left]
    exact fun X => price_flesh (hp X),
   show Price p (G.lam-G.lam) by rw [sub_self]; exact .zero⟩

namespace Medium

variable {s : Stage} (v : Medium s G)
include v

theorem gc : Young s G.gc := v.young.gc

theorem face : Face G :=
  ⟨v.live.reg, v.live.sym, v.live.neg, v.live.det, v.gaussian⟩

theorem valid (q : Still G.g) : G.Valid :=
  ⟨v.live.reg, q, v.live.sym, v.live.neg, v.live.det⟩

theorem uniform : UniformZ (tolerance s) G.g := v.young.uniform.mono' (filament_le s)

theorem cost (X) : G.CostAt (tolerance s) (tolerance s) X :=
  ⟨v.uniform.hol X, fun Y _ => v.price Y, v.lam⟩

theorem marked (x) : Marked G (tolerance s) x :=
  ⟨fun Y _ => v.price Y, fun Y _ => v.uniform.hol Y⟩

theorem pair {H} (w : Medium s H) (q : ClosePilot G H p) (X) :
    NearPair G H (tolerance s) p X :=
  ⟨tol_nonneg s, v.cost X, w.cost X, fun Y _ => q.1 Y, q.2⟩

theorem nearby {H : Rest} (q : ClosePilot H G p) (hp : 3 * tolerance s < p)
    (young : Young s H.g) (quick : Quick s H.g)
    (r : H.Reversible) (gauss : H.Gaussian) (sym : SymF H.g) :
    Medium s H := by
  have l : -tolerance s ≤ p := by linarith only [hp, tol_nonneg s]
  have pr : Price (-tolerance s) H.g := by
    simpa only [sub_add_cancel] using (q.1.mono l).add v.price
  have lam : Price (-tolerance s) H.lam := by
    simpa only [sub_add_cancel] using (q.2.mono l).add v.lam
  have d (X) : High 0 ((H.g X).det - (G.g X).det) :=
    (det_difference (pr X) (v.price X) (q.1 X)).high (by linarith only [hp])
  refine ⟨young, quick, r, gauss, ⟨young.reg, sym, fun X => ?_, fun X => ?_⟩, pr, lam⟩
  · have e := lt_of_le_of_lt (le_abs_self _) ((d X).abs_lt (v.live.det X).low)
    rw [abs_of_neg (v.live.neg _)] at e
    linarith only [e]
  · simpa using (v.live.det X).add (d X)

theorem add_glow (hf : Glow s f) (n : NormalF f) (pf : Price p f)
    (hp : 3 * tolerance s < p) : Medium s (plus G f) := by
  refine v.nearby (close_plus G pf) hp (v.young.add (hf.linear flesh))
    (v.quick.add (hf.quick.post flesh)) ?_ ?_
    (v.live.sym.add (hf.sym.map _))
  · change revF (G.g + _) = G.g + _
    rw [revF_add, v.reversible]
    congr 1
    funext X
    refine Matrix.ext fun i j => ?_
    change _ * (f (rev X) i j).re = (f X i j).re
    conv => rhs; rw [← hf.reversible, revF_apply]
    exact (KC.smul_re ..).symm
  · intro X j
    change G.g X 2 j + (f X 2 j).re = _
    rw [v.gaussian, n.row]
    simp

variable [ProfileTheory] [ArcTheory]

theorem linear_cost (h : UniformZ (tolerance s) f) (pf : Price p f) :
    Price (p - 110*tolerance s) (G.L f) :=
  fun X => price_L v.live (tol_nonneg s) (v.cost X) (h.hol X) fun Y _ => pf Y

theorem linear_lip {H δ} (w : Medium s H) (stat : Still H.g)
    (cl : ClosePilot G H δ) (h : UniformZ (tolerance s) f) (pf : Price p f) :
    Price (p+δ - 110*tolerance s) (G.L f - H.L f) :=
  fun X => lip_L v.live (w.valid stat) (v.pair w cl X) (h.hol X) fun Y _ => pf Y

theorem row_cost (h : UniformZ (tolerance s) f) (pf : Price p f) :
    Price (p - 111*tolerance s) (row G f) :=
  fun X => (price_mixed (G := G) (v.price X) (v.linear_cost h pf X)).mono (by linarith only)

theorem row_lip {H δ} (w : Medium s H) (stat : Still H.g)
    (cl : ClosePilot G H δ) (h : UniformZ (tolerance s) f) (pf : Price p f) :
    Price (p+δ - 111*tolerance s) (row G f - row H f) := by
  intro X
  change Price _ (mixed G (G.L f) X - mixed H (H.L f) X)
  refine Price.sub_trans (b := mixed G (H.L f) X) ?_ ?_
  · rw [← Pi.sub_apply, ← mixed_sub]
    exact (price_mixed (v.price X) (v.linear_lip w stat cl h pf X)).mono (by linarith only)
  · exact (price_mixed_diff (cl.1 X) (w.linear_cost h pf X)).mono
      (by linarith only [tol_nonneg s])

end Medium

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.LampWorks
