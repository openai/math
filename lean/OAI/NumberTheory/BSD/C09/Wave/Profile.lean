module

public import OAI.NumberTheory.BSD.C09.Wave.Phase
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-!
# Profiles on label space

Pointwise bounded nonnegative compactly supported Borel functions, with
pointwise operations. We retain representatives (not classes mod null) and
use the L¹ pseudometric. No continuity is implicit; lower semicontinuity is
a separate predicate.

* `P : Profile G` coerces to a function on `Z G`. See `mass`, `comass`,
  `amp`, `mixed` for moments. Metric via `dist_eq`, `toL1`.
* `P.tr x` (resp. `P.tl x`) right (left) translate, i.e., precompose by
  right (left) multiplication by `x⁻¹`; `star P` reversal.
* `P - Q` truncates at zero. `a • P` uses `max a 0` (not an action).
* `P.On s` supported on `s`. `P.cut s` zero outside `s`.
  `box s a` indicator of `max a 0` there. `P.Thin z ε` for small tests.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped Quaternion Topology

namespace OAI.NumberTheory.BSD

structure Profile (G : PhaseGroup) where
  toFun : Z G → ℝ
  nonneg (z) : 0 ≤ toFun z
  bounded : ∃ b, ∀ z, toFun z ≤ b
  measurable : Measurable toFun
  compact : HasCompactSupport toFun

namespace Profile
variable {G : PhaseGroup}

instance : CoeFun (Profile G) (fun _ => Z G → ℝ) := ⟨toFun⟩

attribute [fun_prop] measurable
attribute [simp] nonneg

variable (P Q : Profile G) (x y z : Z G) (a b : ℝ)

theorem toFun_injective : Function.Injective (toFun (G := G)) := by
  rintro ⟨_, _⟩ ⟨_, _⟩ rfl; rfl

@[ext] theorem ext {P Q : Profile G} (h : ∀ z, P z = Q z) : P = Q :=
  toFun_injective (funext h)

/-- Lower semicontinuity (distinct from kernel price regularity). -/
abbrev Lsc : Prop := LowerSemicontinuous (P : Z G → ℝ)

def height : ℝ := ⨆ z, P z

theorem le_height : P z ≤ P.height := by
  obtain ⟨_, h⟩ := P.bounded
  exact le_ciSup ⟨_, Set.forall_mem_range.mpr h⟩ z

theorem height_nonneg : 0 ≤ P.height := (P.nonneg 1).trans (P.le_height 1)

theorem height_le {b : ℝ} : P.height ≤ b ↔ ∀ z, P z ≤ b :=
  ⟨fun h z => (P.le_height z).trans h, fun h => ciSup_le h⟩

/-- The pointwise support lies in `s`. -/
def On (s : Set (Z G)) : Prop := Function.support P ⊆ s

/-- Thickness and support control near the specified label. -/
structure Thin (z : Z G) (ε : ℝ) : Prop where
  height : P.height ≤ ε
  dist {x : Z G} : 0 < P x → dist x z ≤ ε

theorem mem_support : z ∈ Function.support P ↔ 0 < P z :=
  (P.nonneg z).lt_iff_ne'.symm

theorem support_isBounded : Bornology.IsBounded (Function.support P) :=
  P.compact.isBounded.subset (subset_tsupport _)

instance : Zero (Profile G) where
  zero := ⟨0, fun _ => le_rfl, ⟨0, fun _ => le_rfl⟩, measurable_const, HasCompactSupport.zero⟩

@[simp] theorem zero_apply : (0 : Profile G) z = 0 := rfl

instance : Add (Profile G) where
  add P Q := ⟨fun z => P z + Q z, fun z => add_nonneg (P.nonneg z) (Q.nonneg z),
    ⟨_, fun z => add_le_add (P.le_height z) (Q.le_height z)⟩,
    P.measurable.add Q.measurable, P.compact.add Q.compact⟩

@[simp] theorem add_apply : (P + Q) z = P z + Q z := rfl

instance : AddCommMonoid (Profile G) where
  nsmul := nsmulRec
  add_assoc _ _ _ := ext fun _ => add_assoc _ _ _
  add_comm _ _ := ext fun _ => add_comm _ _
  add_zero _ := ext fun _ => add_zero _
  zero_add _ := ext fun _ => zero_add _

@[simp] theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → Profile G) :
    (∑ i ∈ s, f i) z = ∑ i ∈ s, f i z :=
  map_sum (show Profile G →+ ℝ from ⟨⟨fun P => P z, rfl⟩, fun _ _ => rfl⟩) _ _

instance : LE (Profile G) := ⟨fun P Q => ∀ z, P z ≤ Q z⟩
instance : LT (Profile G) := ⟨fun P Q => P ≤ Q ∧ ¬Q ≤ P⟩

theorem le_def : P ≤ Q ↔ ∀ z, P z ≤ Q z := Iff.rfl

/-- Helper to build a new profile dominated by an old one. -/
def ofLE (f : Z G → ℝ) (h : Measurable f) (h0 : ∀ z, 0 ≤ f z) (hP : ∀ z, f z ≤ P z) :
    Profile G :=
  ⟨f, h0, ⟨_, fun z => (hP z).trans (P.le_height z)⟩, h,
    P.compact.mono fun z hz => ((h0 z).lt_of_ne' hz |>.trans_le (hP z)).ne'⟩

instance : Max (Profile G) where
  max P Q := (P+Q).ofLE (fun z => max (P z) (Q z)) (P.measurable.max Q.measurable)
    (fun z => le_max_of_le_left (P.nonneg z)) fun z =>
      max_le (le_add_of_nonneg_right (Q.nonneg z)) (le_add_of_nonneg_left (P.nonneg z))

instance : Min (Profile G) where
  min P Q := P.ofLE (fun z => min (P z) (Q z)) (P.measurable.min Q.measurable)
    (fun z => le_min (P.nonneg z) (Q.nonneg z)) (fun _ => min_le_left ..)

instance : DistribLattice (Profile G) :=
  toFun_injective.distribLattice _ Iff.rfl Iff.rfl (fun _ _ => rfl) (fun _ _ => rfl)

@[simp] theorem sup_apply : (P ⊔ Q) z = max (P z) (Q z) := rfl
@[simp] theorem inf_apply : (P ⊓ Q) z = min (P z) (Q z) := rfl

instance : Sub (Profile G) where
  sub P Q := P.ofLE (fun z => max (P z - Q z) 0)
    ((P.measurable.sub Q.measurable).max measurable_const) (fun _ => le_max_right ..)
    (fun z => max_le (sub_le_self _ (Q.nonneg z)) (P.nonneg z))

@[simp] theorem sub_apply : (P - Q) z = max (P z - Q z) 0 := rfl

theorem sub_apply_of_le {P Q : Profile G} (h : Q ≤ P) : (P - Q) z = P z - Q z :=
  max_eq_left (sub_nonneg.mpr (h z))

instance : IsOrderedCancelAddMonoid (Profile G) where
  add_le_add_left _ _ h _ z := add_le_add_left (h z) _
  le_of_add_le_add_left _ _ _ h z := le_of_add_le_add_left (h z)

instance : OrderedSub (Profile G) where
  tsub_le_iff_right P Q S := forall_congr' fun z => by
    simp [sub_apply]

instance : CanonicallyOrderedAdd (Profile G) where
  exists_add_of_le {P Q} h := ⟨Q-P, ext fun z => by rw [add_apply, sub_apply_of_le _ h]; abel⟩
  le_add_self P Q z := le_add_of_nonneg_left (Q.nonneg z)
  le_self_add P Q z := le_add_of_nonneg_right (Q.nonneg z)

instance : OrderBot (Profile G) where
  bot := 0
  bot_le P := P.nonneg

instance : Mul (Profile G) where
  mul P Q := ⟨fun z => P z * Q z, fun z => mul_nonneg (P.nonneg z) (Q.nonneg z),
    ⟨_, fun z => mul_le_mul (P.le_height z) (Q.le_height z) (Q.nonneg z) P.height_nonneg⟩,
    P.measurable.mul Q.measurable, Q.compact.mul_left⟩

@[simp] theorem mul_apply : (P * Q) z = P z * Q z := rfl

instance : SMul ℝ (Profile G) where
  smul c P := ⟨fun z => max c 0 * P z, fun z => mul_nonneg (le_max_right ..) (P.nonneg z),
    ⟨_, fun z => mul_le_mul_of_nonneg_left (P.le_height z) (le_max_right ..)⟩,
    measurable_const.mul P.measurable, P.compact.mul_left⟩

@[simp] theorem smul_apply : (a • P) z = max a 0 * P z := rfl

theorem smul_apply_of_nonneg {a : ℝ} (ha : 0 ≤ a) : (a • P) z = a * P z := by
  rw [smul_apply, max_eq_left ha]

instance : SMulWithZero ℝ (Profile G) where
  smul_zero _ := ext fun _ => mul_zero _
  zero_smul _ := by ext; simp

instance : DistribSMul ℝ (Profile G) where
  smul_add _ _ _ := ext fun _ => mul_add ..

@[simp] protected theorem one_smul : (1 : ℝ) • P = P := by ext; simp

open Classical in
/-- Restriction to a Borel set. Returns zero if nonmeasurable. -/
def cut (P : Profile G) (s : Set (Z G)) : Profile G :=
  if h : MeasurableSet s then
    P.ofLE (s.indicator P) (P.measurable.indicator h)
      (fun z => by by_cases hz : z ∈ s <;> simp [hz])
      (fun z => by by_cases hz : z ∈ s <;> simp [hz])
  else 0

theorem cut_apply {s : Set (Z G)} (hs : MeasurableSet s) :
    P.cut s z = s.indicator P z := by
  rw [cut, dite_eq_left hs]; rfl

open Classical in
/-- Constant nonnegative thickness on a bounded Borel cell. -/
def box (s : Set (Z G)) (c : ℝ) : Profile G :=
  if h : MeasurableSet s ∧ Bornology.IsBounded s then
    { toFun := s.indicator (fun _ => max c 0)
      nonneg z := by by_cases hz : z ∈ s <;> simp [hz]
      bounded := ⟨max c 0, fun z => by by_cases hz : z ∈ s <;> simp [hz]⟩
      measurable := measurable_const.indicator h.1
      compact := by
        have hs : Function.support (s.indicator (fun _ => max c 0)) ⊆ s :=
          fun _ hz => by by_contra h; simp [h] at hz
        exact (h.2.subset hs).isCompact_closure }
  else 0

theorem box_apply {s : Set (Z G)} (hs : MeasurableSet s) (hb : Bornology.IsBounded s) :
    box s a z = s.indicator (fun _ => max a 0) z := by
  rw [box, dite_eq_left ⟨hs, hb⟩]

/-- Compose with a homeomorphism (also changing phase group). -/
def compHomeo {H : PhaseGroup} (e : Z H ≃ₜ Z G) : Profile H where
  toFun z := P (e z)
  nonneg _ := P.nonneg _
  bounded := ⟨_, fun _ => P.le_height _⟩
  measurable := P.measurable.comp e.continuous.measurable
  compact := P.compact.comp_homeomorph e

/-- Right translate by `x`. -/
def tr (P : Profile G) (x : Z G) : Profile G := P.compHomeo (Homeomorph.mulRight x⁻¹)
/-- Left translate by `x`. -/
def tl (P : Profile G) (x : Z G) : Profile G := P.compHomeo (Homeomorph.mulLeft x⁻¹)

@[simp] theorem tr_apply : P.tr x z = P (z * x⁻¹) := rfl
@[simp] theorem tl_apply : P.tl x z = P (x⁻¹ * z) := rfl

/-- Multiply by a nonnegative continuous function. -/
def mulCont (P : Profile G) (f : Z G → ℝ) (hf : Continuous f) (h0 : ∀ z, 0 ≤ f z) :
    Profile G where
  toFun z := f z * P z
  nonneg _ := mul_nonneg (h0 _) (P.nonneg _)
  bounded := by
    obtain ⟨b, hb⟩ := (P.compact.image hf).bddAbove
    refine ⟨max b 0 * P.height, fun z => ?_⟩
    by_cases hz : P z = 0
    · rw [hz, mul_zero]; exact mul_nonneg (le_max_right ..) P.height_nonneg
    exact mul_le_mul (le_max_of_le_left (hb ⟨z, subset_tsupport _ hz, rfl⟩))
      (P.le_height z) (P.nonneg z) (le_max_right ..)
  measurable := hf.measurable.mul P.measurable
  compact := P.compact.mul_left

/-- Reversal with the frequency weight. -/
instance : Star (Profile G) where
  star P := (P.mulCont Z.freq Z.continuous_freq Z.freq_nonneg).compHomeo (Homeomorph.inv _)

theorem star_apply : (star P) z = z⁻¹.freq * P z⁻¹ := rfl
@[simp] theorem star_apply_inv : (star P) z⁻¹ = z.freq * P z := by rw [star_apply, inv_inv]

instance : StarAddMonoid (Profile G) where
  star_involutive P := ext fun z => by
    rw [star_apply, star_apply_inv, Z.freq_inv, inv_mul_cancel_left₀ z.freq_ne]
  star_add _ _ := ext fun _ => mul_add ..

/-- Integral against Lebesgue × Haar probability. -/
def mass : ℝ := ∫ z, P z ∂κ G
/-- Frequency-weighted mass. -/
def comass : ℝ := ∫ z, z.freq * P z ∂κ G
/-- Amplitude: integral weighted by the square root of frequency. -/
def amp : ℝ := ∫ z, z.rho * P z ∂κ G
/-- Quaternionic mixed degree. -/
def mixed : ℍ := ∫ z, P z • z.mark ∂κ G

theorem integrable_of {μ : Measure (Z G)} [IsFiniteMeasureOnCompacts μ] :
    Integrable P μ := by
  have h : Integrable ((tsupport P).indicator (fun _ => P.height)) μ :=
    (integrable_indicator_iff P.compact.measurableSet).mpr
      (integrableOn_const P.compact.measure_lt_top.ne)
  refine h.mono' P.measurable.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
  simp only [Real.norm_eq_abs, abs_of_nonneg (P.nonneg _)]
  by_cases hz : z ∈ tsupport P
  · simpa only [indicator_of_mem hz] using P.le_height z
  · have hz' : P z = 0 := by_contra fun hh => hz (subset_tsupport _ hh)
    simp [hz, hz']

theorem integrable : Integrable P (κ G) := P.integrable_of

theorem integrable_freq : Integrable (fun z => z.freq * P z) (κ G) :=
  (P.mulCont Z.freq Z.continuous_freq Z.freq_nonneg).integrable

theorem integrable_rho : Integrable (fun z => z.rho * P z) (κ G) :=
  (P.mulCont Z.rho Z.continuous_rho Z.rho_nonneg).integrable

theorem integrable_mark : Integrable (fun z => P z • z.mark) (κ G) :=
  P.integrable_rho.mono'
    (P.measurable.smul Z.continuous_mark.measurable).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => by
      simp [norm_smul, abs_of_nonneg (P.nonneg z), mul_comm])

instance : PseudoMetricSpace (Profile G) where
  dist P Q := ∫ z, dist (P z) (Q z) ∂κ G
  dist_self _ := by simp
  dist_comm _ _ := by simp only [dist_comm]
  dist_triangle P Q S := by
    have h (X Y : Profile G) : Integrable (fun z => dist (X z) (Y z)) (κ G) :=
      (X.integrable.sub Y.integrable).norm
    rw [← integral_add (h P Q) (h Q S)]
    exact integral_mono (h P S) ((h P Q).add (h Q S)) (fun z => dist_triangle ..)

theorem dist_eq : dist P Q = ∫ z, |P z - Q z| ∂κ G := rfl

/-- LSC nonnegative real functions are closed under multiplication. -/
theorem lowerSemicontinuous_mul {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : LowerSemicontinuous f) (hg : LowerSemicontinuous g)
    (hf' : ∀ z, 0 ≤ f z) (hg' : ∀ z, 0 ≤ g z) :
    LowerSemicontinuous (fun x => f x * g x) := by
  intro x a ha
  let b (e : ℝ) := max (f x - e) 0 * max (g x - e) 0
  have h : a < b 0 := by simpa [b, hf', hg'] using ha
  have h' : Continuous b := by unfold b; fun_prop
  obtain ⟨e, he, he'⟩ : ∃ e, 0 < e ∧ a < b e :=
    (Filter.Eventually.and (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0) : ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < e)
      (h'.continuousWithinAt.eventually (lt_mem_nhds h))).exists
  filter_upwards [hf x (f x - e) (sub_lt_self _ he), hg x (g x - e) (sub_lt_self _ he)]
    with y hy hy'
  exact he'.trans_le (mul_le_mul (max_le hy.le (hf' _))
    (max_le hy'.le (hg' _)) (le_max_right ..) (hf' _))

section
variable {P Q}

@[simp] theorem lsc_zero : (0 : Profile G).Lsc := lowerSemicontinuous_const

theorem Lsc.add (h : P.Lsc) (h' : Q.Lsc) : (P + Q).Lsc :=
  LowerSemicontinuous.add h h'

theorem Lsc.mul (h : P.Lsc) (h' : Q.Lsc) : (P * Q).Lsc :=
  lowerSemicontinuous_mul h h' P.nonneg Q.nonneg

theorem Lsc.sup (h : P.Lsc) (h' : Q.Lsc) : (P ⊔ Q).Lsc :=
  LowerSemicontinuous.sup h h'

theorem Lsc.inf (h : P.Lsc) (h' : Q.Lsc) : (P ⊓ Q).Lsc :=
  LowerSemicontinuous.inf h h'

theorem Lsc.smul (h : P.Lsc) : (a • P).Lsc :=
  lowerSemicontinuous_mul lowerSemicontinuous_const h (fun _ => le_max_right ..) P.nonneg

theorem Lsc.tr (h : P.Lsc) : (P.tr x).Lsc :=
  h.comp (continuous_id'.mul continuous_const)

theorem Lsc.tl (h : P.Lsc) : (P.tl x).Lsc :=
  h.comp (continuous_const.mul continuous_id')

theorem Lsc.star (h : P.Lsc) : (star P).Lsc :=
  (lowerSemicontinuous_mul Z.continuous_freq.lowerSemicontinuous
    h Z.freq_nonneg P.nonneg).comp continuous_inv

end

theorem cut_le (s : Set (Z G)) : P.cut s ≤ P := by
  by_cases hs : MeasurableSet s
  · intro z
    by_cases hz : z ∈ s <;> simp [cut_apply _ _ hs, hz]
  simp [cut, hs]

theorem cut_on (s : Set (Z G)) : (P.cut s).On s := by
  intro z hz
  by_cases hs : MeasurableSet s
  · by_contra h
    simp [cut_apply _ _ hs, h] at hz
  simp [cut, hs] at hz

theorem box_on (s : Set (Z G)) : (box s a).On s := by
  intro z hz
  by_cases hs : MeasurableSet s ∧ Bornology.IsBounded s
  · by_contra h
    simp [box_apply _ _ hs.1 hs.2, h] at hz
  simp [box, hs] at hz

theorem Lsc.cut {P : Profile G} (h : P.Lsc) {s : Set (Z G)} (hs : IsOpen s) :
    (P.cut s).Lsc := by
  intro x r hr
  by_cases hx : x ∈ s
  · rw [cut_apply _ _ hs.measurableSet, indicator_of_mem hx] at hr
    filter_upwards [hs.mem_nhds hx, h x r hr] with y hy hr
    rwa [cut_apply _ _ hs.measurableSet, indicator_of_mem hy]
  rw [cut_apply _ _ hs.measurableSet, indicator_of_notMem hx] at hr
  exact Filter.Eventually.of_forall fun y => hr.trans_le ((P.cut s).nonneg _)

theorem lsc_box {s : Set (Z G)} (hs : IsOpen s) : (box s a).Lsc := by
  unfold box
  split
  · exact hs.lowerSemicontinuous_indicator (le_max_right ..)
  · exact lsc_zero

@[simp] theorem tr_zero : (0 : Profile G).tr x = 0 := rfl

@[simp] theorem tr_one : P.tr 1 = P := by ext; simp

@[simp] theorem tr_tr : (P.tr x).tr y = P.tr (x * y) := by
  ext; simp [mul_assoc]

@[simp] theorem tr_add : (P + Q).tr x = P.tr x + Q.tr x := rfl
@[simp] theorem tr_sup : (P ⊔ Q).tr x = P.tr x ⊔ Q.tr x := rfl
@[simp] theorem tr_inf : (P ⊓ Q).tr x = P.tr x ⊓ Q.tr x := rfl
@[simp] theorem tr_sub : (P - Q).tr x = P.tr x - Q.tr x := rfl
@[simp] theorem tr_mul : (P * Q).tr x = P.tr x * Q.tr x := rfl

@[simp] theorem tr_smul : (a • P).tr x = a • P.tr x := rfl

theorem tr_mono : Monotone (fun P : Profile G => P.tr x) := fun _ _ h _ => h _

@[simp] theorem tr_le_tr : P.tr x ≤ Q.tr x ↔ P ≤ Q :=
  ⟨fun h => by simpa using tr_mono x⁻¹ h, fun h => tr_mono x h⟩

@[simp] theorem mass_tr : (P.tr x).mass = P.mass :=
  integral_mul_right_eq_self _ _

@[simp] theorem dist_tr : dist (P.tr x) (Q.tr x) = dist P Q :=
  integral_mul_right_eq_self (fun z => dist (P z) (Q z)) _

@[simp] theorem tl_zero : (0 : Profile G).tl x = 0 := rfl

@[simp] theorem tl_one : P.tl 1 = P := by ext; simp

@[simp] theorem tl_tl : (P.tl x).tl y = P.tl (y * x) := by
  ext; simp [mul_assoc]

@[simp] theorem tl_add : (P + Q).tl x = P.tl x + Q.tl x := rfl
@[simp] theorem tl_sup : (P ⊔ Q).tl x = P.tl x ⊔ Q.tl x := rfl
@[simp] theorem tl_inf : (P ⊓ Q).tl x = P.tl x ⊓ Q.tl x := rfl
@[simp] theorem tl_sub : (P - Q).tl x = P.tl x - Q.tl x := rfl
@[simp] theorem tl_mul : (P * Q).tl x = P.tl x * Q.tl x := rfl

@[simp] theorem tl_smul : (a • P).tl x = a • P.tl x := rfl

theorem tl_mono : Monotone (fun P : Profile G => P.tl x) := fun _ _ h _ => h _

@[simp] theorem tl_le_tl : P.tl x ≤ Q.tl x ↔ P ≤ Q :=
  ⟨fun h => by simpa using tl_mono x⁻¹ h, fun h => tl_mono x h⟩

@[simp] theorem mass_tl : (P.tl x).mass = P.mass :=
  integral_mul_left_eq_self _ _

@[simp] theorem dist_tl : dist (P.tl x) (Q.tl x) = dist P Q :=
  integral_mul_left_eq_self (fun z => dist (P z) (Q z)) _

theorem tr_tl : (P.tl x).tr y = (P.tr y).tl x := by ext; simp [mul_assoc]

theorem star_mono : Monotone (star : Profile G → Profile G) := by
  intro P Q h z
  rw [star_apply, star_apply]
  exact mul_le_mul_of_nonneg_left (h _) (Z.freq_nonneg _)

@[simp] theorem star_le_star : star P ≤ star Q ↔ P ≤ Q :=
  ⟨fun h => by simpa using star_mono h, fun h => star_mono h⟩

@[simp] theorem star_sup : star (P ⊔ Q) = star P ⊔ star Q := by
  ext
  rw [star_apply, sup_apply, sup_apply, star_apply, star_apply,
    mul_max_of_nonneg _ _ (Z.freq_nonneg _)]

@[simp] theorem star_inf : star (P ⊓ Q) = star P ⊓ star Q := by
  ext
  rw [star_apply, inf_apply, inf_apply, star_apply, star_apply,
    mul_min_of_nonneg _ _ (Z.freq_nonneg _)]

@[simp] theorem star_sub : star (P - Q) = star P - star Q := by
  ext
  rw [star_apply, sub_apply, sub_apply, star_apply, star_apply,
    mul_max_of_nonneg _ _ (Z.freq_nonneg _), mul_sub, mul_zero]

instance : StarModule ℝ (Profile G) where
  star_smul a P := by
    ext
    rw [star_apply, smul_apply, smul_apply, star_trivial, star_apply, mul_left_comm]

theorem star_tr : star (P.tr x) = x.freq • (star P).tl x⁻¹ := by
  ext
  rw [star_apply, tr_apply, smul_apply_of_nonneg _ _ x.freq_nonneg, tl_apply, star_apply,
    inv_inv, mul_inv_rev, Z.freq_mul, Z.freq_inv x]
  rw [mul_comm _ x.freq⁻¹, mul_assoc x.freq⁻¹, mul_inv_cancel_left₀ x.freq_ne]

theorem star_tl : star (P.tl x) = x.freq • (star P).tr x⁻¹ := by
  ext
  rw [star_apply, tl_apply, smul_apply_of_nonneg _ _ x.freq_nonneg, tr_apply, star_apply,
    inv_inv, mul_inv_rev, Z.freq_mul, Z.freq_inv x]
  rw [mul_assoc x.freq⁻¹, mul_inv_cancel_left₀ x.freq_ne]

@[simp] theorem mass_zero : (0 : Profile G).mass = 0 := by simp [mass]

@[simp] theorem mass_add : (P + Q).mass = P.mass + Q.mass :=
  integral_add P.integrable Q.integrable

@[simp] theorem mass_smul : (a • P).mass = max a 0 * P.mass :=
  integral_const_mul (max a 0) P

theorem mass_mono : Monotone (mass : Profile G → ℝ) :=
  fun P Q h => integral_mono P.integrable Q.integrable h

@[simp] theorem mass_nonneg : 0 ≤ P.mass := integral_nonneg P.nonneg

@[simp] theorem mass_star : (star P).mass = P.comass :=
  integral_inv_eq_self (fun z => z.freq * P z) _

@[simp] theorem comass_star : (star P).comass = P.mass := by rw [← mass_star, star_star]

@[simp] theorem comass_zero : (0 : Profile G).comass = 0 := by rw [← mass_star, star_zero, mass_zero]

@[simp] theorem comass_add : (P + Q).comass = P.comass + Q.comass := by
  rw [← mass_star, star_add]; simp

@[simp] theorem comass_smul : (a • P).comass = max a 0 * P.comass := by
  rw [← mass_star, star_smul]; simp

@[simp] theorem comass_nonneg : 0 ≤ P.comass := by rw [← mass_star]; exact mass_nonneg _

theorem comass_mono : Monotone (comass : Profile G → ℝ) := fun _ _ h => by
  rw [← mass_star, ← mass_star]
  exact mass_mono (star_mono h)

@[simp] theorem comass_tr : (P.tr x).comass = x.freq * P.comass := by
  rw [← mass_star, star_tr]; simp

@[simp] theorem comass_tl : (P.tl x).comass = x.freq * P.comass := by
  rw [← mass_star, star_tl]; simp

@[simp] theorem amp_zero : (0 : Profile G).amp = 0 := by simp [amp]

@[simp] theorem amp_nonneg : 0 ≤ P.amp :=
  integral_nonneg fun _ => mul_nonneg (Z.rho_nonneg _) (P.nonneg _)

@[simp] theorem amp_add : (P + Q).amp = P.amp + Q.amp := by
  simp only [amp, add_apply, mul_add]; exact integral_add P.integrable_rho Q.integrable_rho

@[simp] theorem amp_smul : (a • P).amp = max a 0 * P.amp := by
  unfold amp; rw [← integral_const_mul]
  congr 1; ext; rw [smul_apply, mul_left_comm]

theorem amp_mono : Monotone (amp : Profile G → ℝ) :=
  fun P Q h => integral_mono P.integrable_rho Q.integrable_rho fun z =>
    mul_le_mul_of_nonneg_left (h z) z.rho_nonneg

@[simp] theorem amp_star : (star P).amp = P.amp := by
  unfold amp
  rw [← integral_inv_eq_self (fun z => z.rho * (star P) z)]
  congr 1; ext z
  rw [Z.rho_inv, star_apply_inv, ← z.rho_sq, sq, mul_assoc, inv_mul_cancel_left₀ z.rho_ne]

@[simp] theorem amp_tr : (P.tr x).amp = x.rho * P.amp := by
  unfold amp
  rw [← integral_mul_right_eq_self (fun z => z.rho * P.tr x z) x, ← integral_const_mul]
  congr 1; ext z
  rw [Z.rho_mul, tr_apply, mul_inv_cancel_right, mul_comm _ x.rho, mul_assoc]

@[simp] theorem amp_tl : (P.tl x).amp = x.rho * P.amp := by
  unfold amp
  rw [← integral_mul_left_eq_self (fun z => z.rho * P.tl x z) x, ← integral_const_mul]
  congr 1; ext z
  rw [Z.rho_mul, tl_apply, inv_mul_cancel_left, mul_assoc]

@[simp] theorem mixed_zero : (0 : Profile G).mixed = 0 := by simp [mixed]

@[simp] theorem mixed_add : (P + Q).mixed = P.mixed + Q.mixed := by
  simp only [mixed, add_apply, add_smul]; exact integral_add P.integrable_mark Q.integrable_mark

@[simp] theorem mixed_smul : (a • P).mixed = max a 0 • P.mixed := by
  unfold mixed; rw [← integral_smul]
  congr 1; funext; rw [smul_apply, mul_smul]

@[simp] theorem mixed_star : (star P).mixed = star P.mixed := by
  let L : ℍ →L[ℝ] ℍ :=
    { toFun := star, map_add' := star_add, map_smul' := Quaternion.star_smul }
  change _ = L P.mixed
  unfold mixed
  rw [← L.integral_comp_comm P.integrable_mark, ← integral_inv_eq_self]
  congr 1
  funext z
  change _ = star (P z • z.mark)
  rw [star_apply_inv, mul_comm, mul_smul, z.freq_smul_mark_inv, Quaternion.star_smul]

@[simp] theorem mixed_tr : (P.tr x).mixed = P.mixed * x.mark := by
  let L : ℍ →L[ℝ] ℍ :=
    { toFun := fun v => v * x.mark, map_add' := fun _ _ => add_mul ..,
      map_smul' := fun _ _ => smul_mul_assoc .. }
  change _ = L P.mixed
  unfold mixed
  rw [← L.integral_comp_comm P.integrable_mark,
    ← integral_mul_right_eq_self (fun z => P.tr x z • z.mark) x]
  congr 1
  funext z
  rw [tr_apply, mul_inv_cancel_right, Z.mark_mul, ← smul_mul_assoc]
  rfl

@[simp] theorem mixed_tl : (P.tl x).mixed = x.mark * P.mixed := by
  let L : ℍ →L[ℝ] ℍ :=
    { toFun := (x.mark * ·), map_add' := mul_add _,
      map_smul' := fun _ _ => mul_smul_comm .. }
  change _ = L P.mixed
  unfold mixed
  rw [← L.integral_comp_comm P.integrable_mark,
    ← integral_mul_left_eq_self (fun z => P.tl x z • z.mark) x]
  congr 1
  funext z
  rw [tl_apply, inv_mul_cancel_left, Z.mark_mul, ← mul_smul_comm]
  rfl

theorem norm_mixed_le : ‖P.mixed‖ ≤ P.amp :=
  norm_integral_le_of_norm_le P.integrable_rho
    (Filter.Eventually.of_forall fun z => by
      simp [norm_smul, abs_of_nonneg (P.nonneg z), mul_comm])

theorem mass_sup_add_mass_inf : (P ⊔ Q).mass + (P ⊓ Q).mass = P.mass + Q.mass := by
  rw [← mass_add, ← mass_add]
  congr 1
  ext
  exact max_add_min ..

theorem mass_sub_of_le {P Q : Profile G} (h : Q ≤ P) : (P - Q).mass = P.mass - Q.mass :=
  (eq_sub_iff_add_eq).mpr (by rw [← mass_add, tsub_add_cancel_of_le h])

theorem mass_box {s : Set (Z G)} (hs : MeasurableSet s) (hb : Bornology.IsBounded s) :
    (box s a).mass = (κ G).real s * max a 0 := by
  simp only [mass, box_apply _ _ hs hb]
  rw [integral_indicator hs, setIntegral_const, smul_eq_mul]

theorem dist_eq_mass : dist P Q = (P ⊔ Q).mass - (P ⊓ Q).mass := by
  rw [dist_eq, ← mass_sub_of_le inf_le_sup]
  unfold mass; congr 1; ext
  rw [sub_apply_of_le _ inf_le_sup, sup_apply, inf_apply, max_sub_min_eq_abs, abs_sub_comm]

theorem dist_of_le {P Q : Profile G} (h : P ≤ Q) : dist P Q = Q.mass - P.mass := by
  rw [dist_eq_mass, sup_eq_right.mpr h, inf_eq_left.mpr h]

theorem dist_zero : dist P 0 = P.mass := by
  rw [dist_comm, dist_of_le P.nonneg, mass_zero, sub_zero]

theorem abs_mass_sub_le : |P.mass - Q.mass| ≤ dist P Q := by
  rw [← dist_zero P, ← dist_zero Q]; exact abs_dist_sub_le ..

@[continuity, fun_prop] theorem continuous_mass : Continuous (mass (G := G)) := by
  simp_rw [show mass (G := G) = fun P => dist P 0 from funext fun P => (dist_zero P).symm]
  fun_prop

theorem dist_eq_zero_iff_ae : dist P Q = 0 ↔ P =ᵐ[κ G] Q := by
  rw [dist_eq, integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _)
    (show Integrable (fun z => |P z - Q z|) (κ G) from (P.integrable.sub Q.integrable).abs)]
  simp [Filter.EventuallyEq, sub_eq_zero]

theorem Thin.le {P : Profile G} {z : Z G} {ε : ℝ} (h : P.Thin z ε) (x : Z G) : P x ≤ ε :=
  (P.le_height x).trans h.height

theorem Thin.nonneg {P : Profile G} {z : Z G} {ε : ℝ} (h : P.Thin z ε) : 0 ≤ ε :=
  P.height_nonneg.trans h.height

theorem Thin.mono {P : Profile G} {z : Z G} {ε δ : ℝ} (h : P.Thin z ε) (h' : ε ≤ δ) :
    P.Thin z δ :=
  ⟨h.height.trans h', fun hx => (h.dist hx).trans h'⟩

@[simp] theorem height_tr : (P.tr x).height = P.height := by
  apply le_antisymm
  · rw [height_le]; exact fun _ => P.le_height _
  apply (height_le _).mpr
  intro z
  simpa using (P.tr x).le_height (z*x)

@[simp] theorem height_tl : (P.tl x).height = P.height := by
  apply le_antisymm
  · rw [height_le]; exact fun _ => P.le_height _
  apply (height_le _).mpr
  intro z
  simpa using (P.tl x).le_height (x*z)

theorem Thin.tr {P : Profile G} {z : Z G} {ε : ℝ} (h : P.Thin z ε) : (P.tr x).Thin (z*x) ε := by
  refine ⟨by simpa using h.height, fun {y} hy => ?_⟩
  rw [← dist_mul_right _ _ x⁻¹, mul_inv_cancel_right]
  exact h.dist hy

theorem Thin.tl {P : Profile G} {z : Z G} {ε : ℝ} (h : P.Thin z ε) : (P.tl x).Thin (x*z) ε := by
  refine ⟨by simpa using h.height, fun {y} hy => ?_⟩
  rw [← dist_mul_left x⁻¹, inv_mul_cancel_left]
  exact h.dist hy

theorem Thin.mass_le {P : Profile G} {z : Z G} {ε : ℝ} (h : P.Thin z ε) :
    P.mass ≤ 2 * ε ^ 2 := by
  let s := (Z.t : Z G → ℝ) ⁻¹' Metric.closedBall z.t ε
  have hs : IsCompact s := Z.isCompact_preimage_t (isCompact_closedBall ..)
  have hp : P ≤ box s ε := by
    intro x
    rcases (P.nonneg x).eq_or_lt with he|he
    · rw [← he]; exact Profile.nonneg _ _
    have hx : x ∈ s := Metric.mem_closedBall.mpr ((x.dist_t_le z).trans (h.dist he))
    rw [box_apply _ _ hs.measurableSet hs.isBounded, indicator_of_mem hx, max_eq_left h.nonneg]
    exact h.le x
  refine (mass_mono hp).trans (le_of_eq ?_)
  rw [mass_box _ hs.measurableSet hs.isBounded, max_eq_left h.nonneg]
  dsimp [Measure.real, s]
  rw [Z.measure_preimage_t, Real.volume_closedBall, ENNReal.toReal_ofReal (mul_nonneg (by norm_num) h.nonneg)]
  ring

/-- The L¹ class; an isometry, but not injective. -/
def toL1 : Lp ℝ 1 (κ G) := P.integrable.toL1 P

theorem toL1_ae : P.toL1 =ᵐ[κ G] P := P.integrable.coeFn_toL1

theorem isometry_toL1 : Isometry (toL1 (G := G)) :=
  Isometry.of_dist_eq fun P Q => by
    rw [L1.dist_eq_integral_dist, dist_eq]
    apply integral_congr_ae
    filter_upwards [P.toL1_ae, Q.toL1_ae] with z hp hq
    rw [hp, hq, Real.dist_eq]

@[fun_prop] theorem continuous_toL1 : Continuous (toL1 (G := G)) := isometry_toL1.continuous

theorem continuous_iff_toL1 {X : Type*} [TopologicalSpace X] {f : X → Profile G} :
    Continuous f ↔ Continuous (fun x => (f x).toL1) :=
  isometry_toL1.isUniformInducing.isInducing.continuous_iff

theorem toL1_add : (P + Q).toL1 = P.toL1 + Q.toL1 :=
  Lp.ext <| (P + Q).toL1_ae.trans <|
    ((Lp.coeFn_add _ _).trans (P.toL1_ae.add Q.toL1_ae)).symm

theorem toL1_sup : (P ⊔ Q).toL1 = P.toL1 ⊔ Q.toL1 :=
  Lp.ext <| (P ⊔ Q).toL1_ae.trans <|
    ((Lp.coeFn_sup _ _).trans (P.toL1_ae.sup Q.toL1_ae)).symm

theorem toL1_inf : (P ⊓ Q).toL1 = P.toL1 ⊓ Q.toL1 :=
  Lp.ext <| (P ⊓ Q).toL1_ae.trans <|
    ((Lp.coeFn_inf _ _).trans (P.toL1_ae.inf Q.toL1_ae)).symm

instance : ContinuousAdd (Profile G) :=
  ⟨continuous_iff_toL1.mpr (by simp_rw [toL1_add]; fun_prop)⟩
instance : ContinuousSup (Profile G) :=
  ⟨continuous_iff_toL1.mpr (by simp_rw [toL1_sup]; fun_prop)⟩
instance : ContinuousInf (Profile G) :=
  ⟨continuous_iff_toL1.mpr (by simp_rw [toL1_inf]; fun_prop)⟩

theorem toL1_smul : (a • P).toL1 = max a 0 • P.toL1 := by
  apply Lp.ext
  refine (a • P).toL1_ae.trans ?_
  symm
  refine (Lp.coeFn_smul _ _).trans ?_
  filter_upwards [P.toL1_ae] with z hz
  simp [hz]

theorem sub_add_eq_sup : P - Q + Q = P ⊔ Q := by
  ext; rw [add_apply, sub_apply, sup_apply, ← max_add_add_right, sub_add_cancel, zero_add]

theorem toL1_sub : (P - Q).toL1 = (P.toL1 ⊔ Q.toL1) - Q.toL1 := by
  rw [eq_sub_iff_add_eq, ← toL1_add, sub_add_eq_sup, toL1_sup]

instance : ContinuousSub (Profile G) :=
  ⟨continuous_iff_toL1.mpr (by simp_rw [toL1_sub]; fun_prop)⟩
instance : ContinuousSMul ℝ (Profile G) :=
  ⟨continuous_iff_toL1.mpr (by simp_rw [toL1_smul]; fun_prop)⟩

private theorem continuous_compHomeo {X : Type*} [TopologicalSpace X]
    {f : X → Profile G} {e : X → (Z G ≃ₜ Z G)}
    (hf : Continuous f) (he : Continuous (fun p : X × Z G => e p.1 p.2))
    (hm : ∀ x, MeasurePreserving (e x) (κ G) (κ G)) :
    Continuous (fun x => (f x).compHomeo (e x)) := by
  have he' : Continuous (fun x => (⟨e x, (e x).continuous⟩ : C(Z G, Z G))) :=
    ContinuousMap.continuous_of_continuous_uncurry _ he
  rw [continuous_iff_toL1] at hf ⊢
  refine (hf.compMeasurePreservingLp he' hm (by simp)).congr (fun x => ?_)
  exact Lp.ext (((Lp.coeFn_compMeasurePreserving _ _).trans
    ((f x).toL1_ae.comp_tendsto (hm x).quasiMeasurePreserving.tendsto_ae)).trans
    (toL1_ae ((f x).compHomeo (e x))).symm)

@[fun_prop]
theorem continuous_tr {X : Type*} [TopologicalSpace X] {f : X → Profile G} {g : X → Z G}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => (f x).tr (g x)) :=
  continuous_compHomeo hf (continuous_snd.mul ((hg.comp continuous_fst).inv))
    (fun _ => measurePreserving_mul_right _ _)

@[fun_prop]
theorem continuous_tl {X : Type*} [TopologicalSpace X] {f : X → Profile G} {g : X → Z G}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => (f x).tl (g x)) :=
  continuous_compHomeo hf ((hg.comp continuous_fst).inv.mul continuous_snd)
    (fun _ => measurePreserving_mul_left _ _)

section
variable {ι : Type*} (s : Finset ι) (f : ι → Profile G)

@[simp] theorem mass_sum : (∑ i ∈ s, f i).mass = ∑ i ∈ s, (f i).mass := by
  classical
  induction s using Finset.induction_on <;> simp_all

@[simp] theorem comass_sum : (∑ i ∈ s, f i).comass = ∑ i ∈ s, (f i).comass := by
  classical
  induction s using Finset.induction_on <;> simp_all

@[simp] theorem amp_sum : (∑ i ∈ s, f i).amp = ∑ i ∈ s, (f i).amp := by
  classical
  induction s using Finset.induction_on <;> simp_all

@[simp] theorem mixed_sum : (∑ i ∈ s, f i).mixed = ∑ i ∈ s, (f i).mixed := by
  classical
  induction s using Finset.induction_on <;> simp_all

@[simp] theorem tr_sum : (∑ i ∈ s, f i).tr x = ∑ i ∈ s, (f i).tr x := by
  classical
  induction s using Finset.induction_on <;> simp_all

@[simp] theorem tl_sum : (∑ i ∈ s, f i).tl x = ∑ i ∈ s, (f i).tl x := by
  classical
  induction s using Finset.induction_on <;> simp_all

theorem lsc_sum (h : ∀ i ∈ s, (f i).Lsc) : (∑ i ∈ s, f i).Lsc := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))
end

end Profile
end OAI.NumberTheory.BSD
