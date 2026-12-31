module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTrace.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTrace.Normal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcNorm2 -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereArea -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts -- internal
import Mathlib.MeasureTheory.Function.Jacobian -- internal
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus -- internal
import Mathlib.Topology.PartitionOfUnity

-- internal

/-!
# Local trace inequality with logarithmic price (Drift.2)

Result: `bound`.

* We work on a patch with normal coordinates prepared as in
  `Second.Drift.Normal`.
* We represent point values via kernels supported on slightly fattened
  cones (`Panel.point_bound`), and control pairwise kernel overlap
  (`Patch.overlap_bound`).
* Then by sampling on the clock, a Gram argument and the 1D log estimate,
  we get `Patch.bound_here`. Conclude by finite covering.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTrace

set_option autoImplicit false

noncomputable section

open ER Set Filter Topology Function MeasureTheory

-- begin internal

section

open scoped Accelerate

/-! ### Integrability of kernels

Our kernels use an arbitrarily tiny inner cutoff `a > 0`. This can be fixed
after the input and scale are known. This avoids improper integrals:
the kernels are continuous on compact windows, zero outside.
-/

def Tidy (f : X 4 → ℝ) :=
  ∃ K, IsCompact K ∧ ContinuousOn f K ∧ ∀ x, x ∉ K → f x = 0

namespace Tidy

variable {f g : X 4 → ℝ} {K : Set (X 4)}

lemma integrable (h : Tidy f) (μ : Measure (X 4)) [IsFiniteMeasureOnCompacts μ] :
    Integrable f μ := by
  obtain ⟨K, hk, hc, hz⟩ := h
  have hs : support f ⊆ K := fun x hx => by_contra fun a => hx (hz x a)
  rw [← indicator_eq_self.2 hs]
  exact (integrable_indicator_iff hk.measurableSet).mpr (hc.integrableOn_compact hk)

lemma mk (hk : IsCompact K) (hc : ContinuousOn f K) : Tidy (K.indicator f) :=
  ⟨K, hk, hc.congr fun _ hn => indicator_of_mem hn _, fun _ hn => indicator_of_notMem hn _⟩

lemma mul (hf : Tidy f) (hg : Tidy g) : Tidy (fun x => f x * g x) := by
  obtain ⟨K, hk, hc, hz⟩ := hf
  obtain ⟨L, jk, jc, jz⟩ := hg
  refine ⟨K ∩ L, hk.inter jk,
    (hc.mono inter_subset_left).mul (jc.mono inter_subset_right), fun x hx => ?_⟩
  dsimp only
  by_cases h : x ∈ K
  · rw [jz x (fun e => hx ⟨h, e⟩), mul_zero]
  · rw [hz x h, zero_mul]

lemma pull {E : X 4 → X 4} (hf : Tidy f)
    (hk : IsCompact K) (he : ContinuousOn E K) (hg : ContinuousOn g K) :
    Tidy (K.indicator (fun z => g z * f (E z))) := by
  obtain ⟨L, hl, hc, hz⟩ := hf
  refine ⟨K ∩ E ⁻¹' L, hk.of_isClosed_subset
    (he.preimage_isClosed_of_isClosed hk.isClosed hl.isClosed) inter_subset_left,
    ((hg.mono inter_subset_left).mul (hc.comp (he.mono inter_subset_left)
      (fun _ h => h.2))).congr (fun _ h => indicator_of_mem h.1 _), fun x hx => ?_⟩
  by_cases h : x ∈ K
  · simp [h, hz _ (fun e => hx ⟨h, e⟩)]
  · exact indicator_of_notMem h _

lemma scale (hf : Tidy f) {r : ℝ} (hr : 0 < r) :
    Tidy (fun x => f (scaleTail r x)) := by
  have c (s) : Continuous (scaleTail (d := 3) s) := by unfold scaleTail; fun_prop
  obtain ⟨L, hl, hc, hz⟩ := hf
  refine ⟨_, hl.image (c r⁻¹), hc.comp (c r).continuousOn ?_, fun x hx =>
    hz _ (fun h => hx ⟨_, h, by simp [scaleTail, inv_smul_smul₀ hr.ne']⟩)⟩
  rintro _ ⟨y, hy, rfl⟩
  simpa [scaleTail, smul_inv_smul₀ hr.ne']

end Tidy

/-! ### Kernel definition -/

/-- Radial cutoff `a` and smearing width `h`. -/
structure Cut (a h R : ℝ) : Prop where
  tiny : a ∈ Ioc 0 R
  thin : h ∈ Ioc 0 R

def veil (a h R : ℝ) := {z | rad z ∈ Icc a R ∧ Hazy h z}

def density (E : PairFn) (p z : X 4) := |(fderiv ℝ (E p) z).det|⁻¹

/-- Kernel for normalized cone integration; see `Cut.transfer`. -/
def kernel (E L : PairFn) (a h R : ℝ) (p : X 4) :=
  (E p '' veil a h R).indicator (fun y => density E p (L p y) / (h * rad (L p y)))

variable {g : TenF} {Ω T : Set (X 4)} {E L : PairFn} {A : Frame}
  {a h R r t : ℝ} {p q z : X 4} {n : X 3} {f : X 4 → ℝ}

lemma rad_cont : Continuous rad := by unfold rad; fun_prop

lemma spoke_veil (hr : 0 ≤ r) (hn : n ∈ shell 3) :
    spoke t r n ∈ veil a h R ↔ r ∈ Icc a R ∧ t ∈ Icc r (r+h) := by
  simp only [veil, Hazy, mem_ofPred, rad_spoke hr hn]
  rw [spoke, X.cons_zero]

lemma Clean.density_cont (c : Clean g Ω E L p z) :
    ContinuousAt (uncurry (density E)) (p, z) :=
  ((ContinuousLinearMap.continuous_det.continuousAt.comp
    (c.reg.fderiv_snd (l := 4) le_rfl).continuousAt).abs).inv₀ (abs_ne_zero.mpr c.det)

namespace Cut
variable (cut : Cut a h R)
include cut

lemma norm (hz : z ∈ veil a h R) : ‖z‖ ≤ 2*R := hz.2.norm cut.thin.2 hz.1.2

lemma compact : IsCompact (veil a h R) :=
  (isCompact_closedBall 0 (2*R)).of_isClosed_subset
    ((isClosed_Icc.preimage rad_cont).inter
      ((isClosed_le rad_cont (continuous_apply 0)).inter
        (isClosed_le (continuous_apply 0) (rad_cont.add continuous_const))))
    (fun _ hz => mem_closedBall_zero_iff.mpr (cut.norm hz))

lemma denom (hz : z ∈ veil a h R) : h * rad z ≠ 0 :=
  (mul_pos cut.thin.1 (cut.tiny.1.trans_le hz.1.1)).ne'

variable (P : Panel g Ω E L T R) (hp : p ∈ T)
include P hp

lemma clean (hz : z ∈ veil a h R) : Clean g Ω E L p z :=
  P.clean _ hp _ (cut.norm hz)

lemma cont : ContinuousOn (E p) (veil a h R) :=
  fun _ hz => (cut.clean P hp hz).de.continuousAt.continuousWithinAt

lemma tidy : Tidy (kernel E L a h R p) := by
  apply Tidy.mk (cut.compact.image_of_continuousOn (cut.cont P hp))
  rintro _ ⟨z, hz, rfl⟩
  have c := cut.clean P hp hz
  have den : ContinuousAt (density E p) (L p (E p z)) := by
    rw [c.back]
    exact c.density_cont.comp (f := fun w => (p, w)) (x := z)
      (continuousAt_const.prodMk continuousAt_id)
  exact ((den.comp c.dl.continuousAt).div
    (continuousAt_const.mul (rad_cont.continuousAt.comp c.dl.continuousAt))
    (show h * rad (L p (E p z)) ≠ 0 by rw [c.back]; exact cut.denom hz)).continuousWithinAt

lemma eval (hz : z ∈ veil a h R) :
    kernel E L a h R p (E p z) = density E p z / (h * rad z) := by
  rw [kernel, indicator_of_mem (mem_image_of_mem _ hz), (cut.clean P hp hz).back]

lemma transfer_volume (f : X 4 → ℝ) :
    (∫ y, kernel E L a h R p y * f y) =
      ∫ z in veil a h R, (h * rad z)⁻¹ * f (E p z) := by
  have inj : InjOn (E p) (veil a h R) := LeftInvOn.injOn
    (show LeftInvOn (L p) (E p) (veil a h R) from fun _ hz => (cut.clean P hp hz).back)
  have support (y) (hy : y ∉ E p '' veil a h R) : kernel E L a h R p y * f y = 0 := by
    rw [kernel, indicator_of_notMem hy, zero_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero support,
    integral_image_eq_integral_abs_det_fderiv_smul volume cut.compact.measurableSet
      (fun _ hz => (cut.clean P hp hz).de.hasFDerivAt.hasFDerivWithinAt) inj]
  refine setIntegral_congr_fun cut.compact.measurableSet fun z hz => ?_
  rw [cut.eval P hp hz, density, smul_eq_mul, div_eq_mul_inv, ← mul_assoc, ← mul_assoc,
    mul_inv_cancel₀ (abs_ne_zero.mpr (cut.clean P hp hz).det), one_mul]

end Cut

/-! ### Polar transfer

In cone coordinates the kernel just inserts r/h, with variables radius,
coordinate time and angle. Need two orders, via the same polar reduction.
-/

def ringAt (F : X 4 → ℝ) (r : ℝ) :=
  r^2 * ∫ x, F (scaleTail r x) ∂areaT 3

lemma polar_veil (cut : Cut a h R) (u : X 4 → ℝ)
    (hf : Tidy ((veil a h R).indicator u)) :
    (∫ z in veil a h R, u z) =
      ∫ r in Icc a R, ringAt ((veil a h R).indicator u) r := by
  rw [← integral_indicator cut.compact.measurableSet, integral_polarT (by decide)
    (hf.integrable _)]
  change (∫ r in Ioi (0 : ℝ), ringAt _ r) = _
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (fun r hr => cut.tiny.1.trans_le hr.1) fun r hr => ?_
  have r0 : 0 < r := hr.1
  unfold ringAt
  rw [integral_eq_zero_of_ae, mul_zero]
  filter_upwards [ae_areaT 3] with x hx
  exact indicator_of_notMem
    (fun e => hr.2 (((spoke_veil r0.le hx).mp e).1)) _

lemma ringAt_orders (cut : Cut a h R) (hr : r ∈ Icc a R) (u : X 4 → ℝ)
    (hf : Tidy ((veil a h R).indicator (fun z => (h*rad z)⁻¹ * u z))) :
    let I := ringAt ((veil a h R).indicator (fun z => (h*rad z)⁻¹ * u z)) r
    (I = ∫ t in Icc r (r+h), ∫ n, r/h * u (spoke t r n) ∂area 3) ∧
    (I = ∫ n, ∫ t in Icc r (r+h), r/h * u (spoke t r n) ∂volume ∂area 3) := by
  let F := (veil a h R).indicator (fun z => (h*rad z)⁻¹ * u z)
  have lr := cut.tiny.1.trans_le hr.1
  have hi := ((hf.scale lr).integrable (areaT 3)).const_mul (r^2)
  have eq n (hn : n ∈ shell 3) t :
      r^2 * F (scaleTail r (X.cons t n)) =
        (Icc r (r+h)).indicator (fun t => r/h * u (spoke t r n)) t := by
    have e : scaleTail r (X.cons t n) = spoke t r n := by simp [scaleTail, spoke]
    rw [e]
    unfold F
    by_cases ht : t ∈ Icc r (r+h)
    · rw [indicator_of_mem ((spoke_veil lr.le hn).mpr ⟨hr, ht⟩),
        indicator_of_mem ht, rad_spoke lr.le hn]
      have := cut.thin.1
      field_simp
    · rw [indicator_of_notMem ht, indicator_of_notMem
        (fun hx => ht ((spoke_veil lr.le hn).mp hx).2), mul_zero]
  dsimp only [ringAt]
  rw [← integral_const_mul]
  constructor
  · rw [integral_areaT hi, ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    by_cases ht : t ∈ Icc r (r+h)
    · rw [indicator_of_mem ht]
      refine integral_congr_ae ((ae_area 3).mono fun n hn => ?_)
      exact (eq n hn t).trans (indicator_of_mem ht _)
    · rw [indicator_of_notMem ht]
      exact integral_eq_zero_of_ae ((ae_area 3).mono fun n hn =>
        (eq n hn t).trans (indicator_of_notMem ht _))
  · rw [integral_areaT_symm hi]
    refine integral_congr_ae ((ae_area 3).mono fun n hn => ?_)
    dsimp only
    rw [← integral_indicator measurableSet_Icc]
    exact integral_congr_ae (Eventually.of_forall (eq n hn))

/-- Cone integration, in two orders. -/
lemma Cut.transfer (cut : Cut a h R) (P : Panel g Ω E L T R) (hp : p ∈ T) (hf : Tidy f) :
    let I := ∫ y, kernel E L a h R p y * f y
    (I = ∫ r in Icc a R, ∫ t in Icc r (r+h),
      ∫ n, r/h * f (E p (spoke t r n)) ∂area 3) ∧
    (I = ∫ r in Icc a R, ∫ n, ∫ t in Icc r (r+h),
      r/h * f (E p (spoke t r n)) ∂volume ∂area 3) := by
  have tidy := hf.pull (g := fun z => (h * rad z)⁻¹) cut.compact (cut.cont P hp)
    ((continuousOn_const.mul rad_cont.continuousOn).inv₀ fun _ hz => cut.denom hz)
  dsimp only
  rw [cut.transfer_volume P hp, polar_veil cut _ tidy]
  exact ⟨setIntegral_congr_fun measurableSet_Icc fun r hr =>
    (ringAt_orders cut hr (f ∘ E p) tidy).1,
    setIntegral_congr_fun measurableSet_Icc fun r hr =>
    (ringAt_orders cut hr (f ∘ E p) tidy).2⟩

/-! ### Kernel overlap estimate -/

lemma cost {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {u : X → ℝ} {s : Set X} {c : ℝ}
    (hc : 0 ≤ c) (le : ∀ᵐ x ∂μ, u x ≤ c ∧ (x ∉ s → u x = 0)) :
    (∫ x, u x ∂μ) ≤ μ.real s * c := by
  by_cases hu : Integrable u μ
  swap
  · rw [integral_undef hu]
    positivity
  let B := toMeasurable μ s
  have hm : MeasurableSet B := measurableSet_toMeasurable _ _
  have eq : μ.real B = μ.real s := by simp [Measure.real, B]
  rw [← eq, ← smul_eq_mul, ← setIntegral_const, ← integral_indicator hm]
  apply integral_mono_ae hu ((integrable_const _).indicator hm)
  filter_upwards [le] with x hx
  by_cases h : x ∈ B
  · rw [indicator_of_mem h]; exact hx.1
  · rw [indicator_of_notMem h, hx.2 (fun e => h (subset_toMeasurable μ s e))]

lemma cost_all {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {u : X → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (le : ∀ᵐ x ∂μ, u x ≤ c) :
    (∫ x, u x ∂μ) ≤ μ.real univ * c :=
  cost hc (le.mono fun x h => ⟨h, fun he => (he (mem_univ x)).elim⟩)

lemma cost_interval {u : ℝ → ℝ} {x y c : ℝ}
    (ord : x ≤ y) (hc : 0 ≤ c) (le : ∀ t ∈ Icc x y, u t ≤ c) :
    (∫ t in Icc x y, u t) ≤ (y-x)*c := by
  simpa [Real.volume_real_Icc_of_le ord] using
    cost_all hc ((ae_restrict_mem (μ := volume) measurableSet_Icc).mono le)

variable {C : ℝ}

def gram (E L : PairFn) (a h R : ℝ) (p q : X 4) :=
  ∫ y, kernel E L a h R p y * kernel E L a h R q y

structure Control (E : PairFn) (T : Set (X 4)) (R C : ℝ) : Prop where
  pos : 0 < C
  bounds : ∀ p ∈ T, ∀ z, ‖z‖ ≤ 2*R → density E p z ≤ C ∧ ‖fderiv ℝ (E p) z‖ ≤ C

lemma Panel.control (P : Panel g Ω E L T R) : ∃ C, Control E T R C := by
  obtain ⟨c, hc⟩ := (P.compact.prod (isCompact_closedBall 0 (2*R))).exists_bound_of_continuousOn
    (f := fun x => (density E x.1 x.2, fderiv ℝ (E x.1) x.2))
    (fun ⟨p, z⟩ hx => by
      have cl := P.clean p hx.1 z (mem_closedBall_zero_iff.mp hx.2)
      exact (cl.density_cont.prodMk
        (cl.reg.fderiv_snd (l := 4) le_rfl).continuousAt).continuousWithinAt)
  refine ⟨max c 1, by positivity, fun p hp z hz => ?_⟩
  obtain ⟨den, deriv⟩ := max_le_iff.mp
    ((hc (p, z) ⟨hp, mem_closedBall_zero_iff.mpr hz⟩).trans (le_max_left c 1))
  exact ⟨(le_abs_self _).trans den, deriv⟩

namespace Patch
variable (P : Patch g Ω E L T R A) (cc : Control E T R C)
  (cut : Cut a h R)
include P cut

lemma via_sky (hp : p ∈ T) (hq : q ∈ T) {B : ℝ} (bp : 0 ≤ B)
    (estimate : ∀ r ∈ Icc a R, ∀ t ∈ Icc r (r+h),
      (∫ n, r/h * kernel E L a h R q (E p (spoke t r n)) ∂area 3) ≤ B/h) :
    gram E L a h R p q ≤ B := by
  have hh := cut.thin.1
  rw [gram, (cut.transfer P.toPanel hp (cut.tidy P.toPanel hq)).1]
  refine le_trans (cost_interval cut.tiny.2 bp fun r hr => ?_)
    (mul_le_of_le_one_left bp (by linarith only [cut.tiny.1, P.small.2]))
  apply le_trans (cost_interval (le_add_of_nonneg_right hh.le) (by positivity) (estimate r hr))
  rw [add_sub_cancel_left, mul_div_cancel₀ _ hh.ne']

include cc

lemma self (hp : p ∈ T) :
    gram E L a h R p p ≤ (area 3).real univ * C / h := by
  have hh := cut.thin.1
  have cp := cc.pos
  apply P.via_sky cut hp hp (by positivity)
  intro r hr t ht
  have lr := cut.tiny.1.trans_le hr.1
  rw [mul_div_assoc, mul_div_assoc]
  apply cost_all (by positivity)
  filter_upwards [ae_area 3] with n hn
  have hz := (spoke_veil lr.le hn).mpr ⟨hr, ht⟩
  rw [cut.eval P.toPanel hp hz, rad_spoke lr.le hn]
  field_simp
  exact (cc.bounds p hp _ (cut.norm hz)).1

/-- The case of far separated points (ordered bases).
Apply `Sharp`: on the overlap, the radius in the second coordinate system
is bounded below, and we have an upper bound on angular measure. -/
lemma far (hp : p ∈ T) (hq : q ∈ T)
    (sep : 100*h ≤ gap A p q) (ori : 0 ≤ A (p-q) 0) :
    gram E L a h R p q ≤ 24000 * Real.pi * C / gap A p q := by
  have hh := cut.thin.1
  have cp := cc.pos
  let d := gap A p q
  have gd : 0 < gap A p q := lt_of_lt_of_le (by positivity) sep
  have dp : 0 < d := gd
  apply P.via_sky cut hp hq (by positivity)
  intro r hr t ht
  have lr := cut.tiny.1.trans_le hr.1
  obtain ⟨rad_le, area_le⟩ := P.sharp p hp q hq h cut.thin sep ori r ⟨lr, hr.2⟩ t ht
  let c := r/h * (C / (h * ((r+d)/20)))
  have c0 : 0 ≤ c := by unfold c; positivity
  have bound : (area 3).real (overlap E L p q h t r) * c ≤
      24000 * Real.pi * C / d / h := by
    apply le_trans (mul_le_mul_of_nonneg_right area_le c0)
    unfold c d
    exact le_of_eq (by field_simp; norm_num)
  apply le_trans (cost c0 _) bound
  filter_upwards [ae_area 3] with n hn
  by_cases he : E p (spoke t r n) ∈ E q '' veil a h R
  · obtain ⟨z, hz, eq⟩ := he
    have back : other E L p q t r n = z := by
      rw [other, ← eq, (cut.clean P.toPanel hq hz).back]
    have hit : n ∈ overlap E L p q h t r := ⟨hn, back.symm ▸ hz.2⟩
    have rz : (r+d)/20 ≤ rad z := by
      have := rad_le n hit
      rw [back] at this
      exact (div_le_iff₀' (by norm_num : (0 : ℝ) < 20)).mpr this
    refine ⟨?_, fun hx => (hx hit).elim⟩
    rw [← eq, cut.eval P.toPanel hq hz]
    unfold c
    gcongr
    exact (cc.bounds q hq _ (cut.norm hz)).1
  · rw [kernel, indicator_of_notMem he, mul_zero]
    exact ⟨c0, fun _ => rfl⟩

lemma crude (hp : p ∈ T) (hq : q ∈ T) :
    gram E L a h R p q ≤ (area 3).real univ * C / h := by
  have pi := cut.tidy P.toPanel hp
  have qi := cut.tidy P.toPanel hq
  have a₀ := P.self cc cut hp
  have a₁ := P.self cc cut hq
  have sum : 2 * gram E L a h R p q ≤ gram E L a h R p p + gram E L a h R q q := by
    rw [gram, gram, gram, ← integral_const_mul, ← integral_add
      ((pi.mul pi).integrable _) ((qi.mul qi).integrable _)]
    apply integral_mono (((pi.mul qi).integrable _).const_mul _)
      (((pi.mul pi).integrable _).add ((qi.mul qi).integrable _))
    intro x
    simp only [Pi.add_apply]
    linarith only [sq_nonneg (kernel E L a h R p x - kernel E L a h R q x)]
  linarith only [a₀, a₁, sum]

omit cc cut

/-- Overlap bound. -/
lemma overlap_bound : ∃ M : ℝ, 0 < M ∧
    ∀ a h, Cut a h R → ∀ p ∈ T, ∀ q ∈ T,
      gram E L a h R p q ≤ M / (gap A p q + h) := by
  obtain ⟨D, cd⟩ := P.toPanel.control
  have dp := cd.pos
  let c := (area 3).real univ * D
  let d := 24000 * Real.pi * D
  have cp : 0 ≤ c := by unfold c; positivity
  have dp' : 0 < d := by unfold d; positivity
  refine ⟨c*100 + d + c, by positivity, fun a h cut p hp q hq => ?_⟩
  have hh := cut.thin.1
  have pos : 0 < gap A p q + h := add_pos_of_nonneg_of_pos gap_nonneg hh
  rw [le_div_iff₀ pos, mul_add]
  have crude := P.crude cd cut hp hq
  refine add_le_add ?_ ((le_div_iff₀ hh).mp crude)
  rcases le_total (gap A p q) (100*h) with near | sep
  · calc
      _ ≤ (c/h) * (100*h) := mul_le_mul crude near gap_nonneg (div_nonneg cp hh.le)
      _ = c*100 := by field_simp
      _ ≤ _ := le_add_of_nonneg_right dp'.le
  · have far : gram E L a h R p q ≤ d / gap A p q := by
      rcases le_total 0 (A (p-q) 0) with ori | ori
      · exact P.far cd cut hp hq sep ori
      · have rev : 0 ≤ A (q-p) 0 := by rw [← neg_sub p q, map_neg]; exact neg_nonneg.mpr ori
        rw [gap_comm] at sep ⊢
        apply le_trans _ (P.far cd cut hq hp sep rev)
        exact le_of_eq (integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _))
    have zg : 0 < gap A p q := lt_of_lt_of_le (by positivity) sep
    exact ((le_div_iff₀ zg).mp far).trans (le_add_of_nonneg_left (by positivity))

end Patch

/-! ### Smearing costs one scaled derivative

We smooth evaluation on the cone over a short time interval in
normal coordinates. Its length h is no greater than the inverse
frequency-scale parameter s.
-/

variable {u : X 4 → ℝ} {s : ℝ}

def source (Ω : Set (X 4)) (g : TenF) (s : ℝ) (u : X 4 → ℝ) :=
  Ω.indicator (fun x => ‖data g s u x‖)

lemma Region.tidy (S : Region g Ω) (hu : COn 20 u Ω) (s) :
    Tidy (source Ω g s u) :=
  Tidy.mk S.compact (S.data_cont hu s).norm

lemma trace_step {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] {F : ℝ → Y} {bill : ℝ → ℝ} (hh : 0 ≤ h)
    (reg : ∀ t ∈ Icc r (r+h), CAt 1 F t)
    (bound : ∀ t ∈ Icc r (r+h), ‖F t‖ + h * ‖deriv F t‖ ≤ bill t)
    (cont : ContinuousOn bill (Icc r (r+h))) :
    h * ‖F r‖ ≤ ∫ t in Icc r (r+h), bill t := by
  let f := fun t => (t-(r+h)) • F t
  have ord : r ≤ r+h := le_add_of_nonneg_right hh
  have rg t (ht : t ∈ uIcc r (r+h)) : CAt 1 f t :=
    (contDiffAt_id.sub contDiffAt_const).smul (reg _ (by rwa [uIcc_of_le ord] at ht))
  have ft := intervalIntegral.integral_deriv_eq_sub' f rfl (fun t ht => (rg t ht).diff1)
    (fun t ht => ((rg t ht).pd () (l := 0) le_rfl).continuousAt.continuousWithinAt)
  rw [intervalIntegral.integral_of_le ord, ← integral_Icc_eq_integral_Ioc,
    show f (r+h)-f r = h • F r by simp [f]] at ft
  rw [← show ‖h • F r‖ = h * ‖F r‖ by rw [norm_smul, Real.norm_of_nonneg hh], ← ft]
  apply norm_integral_le_of_norm_le cont.integrableOn_Icc
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have eq : deriv f t = (t-(r+h)) • deriv F t + F t := by
    simpa [f] using! (((hasDerivAt_id' t).sub_const (r+h)).smul
      (reg t ht).diff1.hasDerivAt).deriv
  rw [eq, add_comm]
  apply (norm_add_le _ _).trans
  apply le_trans _ (bound t ht)
  rw [norm_smul]
  gcongr
  exact abs_le.mpr ⟨by linarith only [ht.1], by linarith only [ht.2, hh]⟩

lemma directional (hh : h ≤ s⁻¹) (ph : 0 ≤ h)
    (x : X 4) {v : X 4} (hv : ‖v‖ ≤ C) :
    ‖bundle g u x‖ + h * ‖fderiv ℝ (bundle g u) x v‖ ≤ (1 + 4*C)*‖data g s u x‖ := by
  set f := bundle g u
  have cp : 0 ≤ C := (norm_nonneg _).trans hv
  set b := ‖data g s u x‖
  have db : h * ‖grad4 f x‖ ≤ b := calc
    _ ≤ s⁻¹ * _ := mul_le_mul_of_nonneg_right hh (norm_nonneg _)
    _ = ‖s⁻¹ • grad4 f x‖ := by rw [norm_smul, Real.norm_of_nonneg (ph.trans hh)]
    _ ≤ b := le_max_right _ _
  rw [add_mul, one_mul, fderiv_eq_sum]
  refine add_le_add (le_max_left _ _) ((mul_le_mul_of_nonneg_left
    (norm_sum_le _ _) ph).trans ?_)
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ _i : Fin 4, C*b := Finset.sum_le_sum fun i _ => by
      rw [norm_smul, mul_left_comm]
      exact mul_le_mul ((norm_le_pi_norm v i).trans hv)
        ((mul_le_mul_of_nonneg_left (norm_le_pi_norm (grad4 f x) i) ph).trans db)
        (by positivity) cp
    _ = _ := by simp [mul_assoc]

lemma Region.source_cont (S : Region g Ω) (hu : COn 20 u Ω) (s) :
    ContinuousOn (source Ω g s u) Ω :=
  (S.data_cont hu s).norm.congr fun _ hx => indicator_of_mem hx _

namespace Cut
open Extensions

variable (cut : Cut a h R) (P : Panel g Ω E L T R)
  (S : Region g Ω) (hp : p ∈ T)

include cut P hp

lemma spoke_ok (hr : r ∈ Icc a R) (hn : n ∈ shell 3) (ht : t ∈ Icc r (r+h)) :
    Clean g Ω E L p (spoke t r n) :=
  cut.clean P hp ((spoke_veil (cut.tiny.1.le.trans hr.1) hn).mpr ⟨hr, ht⟩)

include S

/-- FTC trace estimate on a segment of length `h`. -/
lemma trace (hu : COn 20 u Ω) (cc : Control E T R C) (scale : h ≤ s⁻¹)
    (hr : r ∈ Icc a R) (hn : n ∈ shell 3) :
    r * ‖bundle g u (E p (ray r n))‖ ≤
      (1 + 4*C) * ∫ t in Icc r (r+h), r/h * source Ω g s u (E p (spoke t r n)) := by
  let y := fun t => E p (spoke t r n)
  let bill := fun t => (1 + 4*C)*source Ω g s u (y t)
  have lr := cut.tiny.1.trans_le hr.1
  have hh := cut.thin.1
  have cl := fun t ht => cut.spoke_ok P hp hr hn (t := t) ht
  have reg t (ht : t ∈ Icc r (r+h)) : CAt 1 (bundle g u) (y t) :=
    (S.bundle_reg (cl t ht).mem (hu _ (cl t ht).mem)).lower (by decide)
  have yreg t (ht : t ∈ Icc r (r+h)) : CAt 1 y t :=
    ContDiffAt.comp t ((cl t ht).reg.right.lower (by decide))
      (f := fun t => spoke t r n) (by unfold spoke; fun_prop)
  have step : h * ‖(bundle g u ∘ y) r‖ ≤ ∫ t in Icc r (r+h), bill t := by
    refine trace_step hh.le (fun t ht => ContDiffAt.comp t (reg t ht) (yreg t ht)) ?_ ?_
    · intro t ht
      have spoke_deriv : HasDerivAt (fun t => spoke t r n) (X.cons 1 0) t :=
        (hasDerivAt_id' t).xcons (hasDerivAt_const t _)
      have dy := (cl t ht).de.hasFDerivAt.comp_hasDerivAt t spoke_deriv
      rw [((reg t ht).diff1.hasFDerivAt.comp_hasDerivAt t (f := y) dy).deriv]
      have mem : y t ∈ Ω := (cl t ht).mem
      dsimp only [bill]
      rw [source, indicator_of_mem mem]
      apply directional scale hh.le
      apply ((fderiv ℝ (E p) (spoke t r n)).le_opNorm _).trans
      rw [X.norm_cons, norm_zero, norm_one, max_eq_left zero_le_one, mul_one]
      exact (cc.bounds p hp _ (cut.norm ((spoke_veil lr.le hn).mpr ⟨hr, ht⟩))).2
    · exact continuousOn_const.mul ((S.source_cont hu s).comp
        (fun t ht => (yreg t ht).continuousAt.continuousWithinAt) (fun t ht => (cl t ht).mem))
  rw [show ray r n = spoke r r n by simp [ray, spoke, ← X.cons_smul],
    integral_const_mul, mul_left_comm]
  unfold bill at step
  rw [integral_const_mul] at step
  apply le_trans _ (mul_le_mul_of_nonneg_left step (by positivity : 0 ≤ r/h))
  rw [← mul_assoc, div_mul_cancel₀ _ hh.ne']
  exact le_rfl

lemma trace_cont (hu : COn 20 u Ω) (s) :
    ContinuousOn (fun x => ∫ t in Icc x.1 (x.1+h),
      x.1/h * source Ω g s u (E p (spoke t x.1 x.2))) (Icc a R ×ˢ shell 3) := by
  let f (x : ℝ × X 3) t := x.1/h * source Ω g s u (E p (spoke t x.1 x.2))
  have clean (x : (ℝ × X 3) × ℝ) (hx : x ∈ (Icc a R ×ˢ shell 3) ×ˢ Icc (0 : ℝ) h) :=
    cut.spoke_ok P hp hx.1.1 hx.1.2
      (show x.1.1 + x.2 ∈ Icc x.1.1 (x.1.1+h) from
        ⟨le_add_of_nonneg_right hx.2.1, add_le_add_right hx.2.2 _⟩)
  refine (set_cont (μ := volume) (K := Icc 0 h) (isCompact_Icc.prod (isCompact_shell 3)) isCompact_Icc
    (f := fun x t => f x (x.1 + t)) ?_).congr ?_
  · let z (x : (ℝ × X 3) × ℝ) := spoke (x.1.1+x.2) x.1.1 x.1.2
    have cz : Continuous z := by unfold z spoke; fun_prop
    exact (continuousOn_fst.fst.div_const h).mul
      ((S.source_cont hu s).comp (f := E p ∘ z)
        (fun x hx => ((clean x hx).de.continuousAt.comp
          (f := z) cz.continuousAt).continuousWithinAt) (fun x hx => (clean x hx).mem))
  · intro x _
    have eq := intervalIntegral.integral_comp_add_left (a := 0) (b := h) (f x) x.1
    rw [add_zero, intervalIntegral.integral_of_le cut.thin.1.le,
      intervalIntegral.integral_of_le (le_add_of_nonneg_right cut.thin.1.le),
      ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc] at eq
    exact eq.symm

open Panel

/-- Bound for cone integral away from vertex, by smearing on segments. -/
lemma outer (hu : COn 20 u Ω) (cc : Control E T R C) (scale : h ≤ s⁻¹) :
    (∫ r in Icc a R, mass g E u p r) ≤
    (1 + 4*C) * ∫ y, kernel E L a h R p y * source Ω g s u y := by
  have tr := cut.trace_cont P S hp hu s
  rw [(cut.transfer P hp (S.tidy hu s)).2, ← integral_const_mul]
  apply setIntegral_mono_on
    ((P.mass_cont S hu hp).integrableOn_Icc.mono_set (Icc_subset_Icc cut.tiny.1.le le_rfl))
    ((sky_cont isCompact_Icc tr).integrableOn_Icc.const_mul _) measurableSet_Icc
  intro r hr
  dsimp only [mass]
  rw [← integral_const_mul]
  apply integral_mono_ae
    (integrable_area ((P.ray_cont S hu hp).comp (continuousOn_const.prodMk continuousOn_id)
      (fun _ hn => ⟨⟨cut.tiny.1.le.trans hr.1, hr.2⟩, hn⟩)))
    ((integrable_area (tr.comp (continuousOn_const.prodMk continuousOn_id)
      (fun _ hn => ⟨hr, hn⟩))).const_mul _)
  exact (ae_area 3).mono fun n hn => cut.trace P S hp hu cc scale hr hn

end Cut

namespace Panel
variable (P : Panel g Ω E L T R) (S : Region g Ω)
include P S

lemma trim (hu : COn 20 u Ω) {δ : ℝ} (pd : 0 < δ) :
    ∃ a ∈ Ioc 0 R, ∀ p ∈ T,
      (∫ r in Icc 0 R, mass g E u p r) ≤ δ + ∫ r in Icc a R, mass g E u p r := by
  obtain ⟨B, hB⟩ := S.compact.exists_bound_of_continuousOn
    (f := bundle g u) (fun _ hx =>
      (S.bundle_reg hx (hu _ hx)).continuousAt.continuousWithinAt)
  let D := (area 3).real univ * max B 1
  have d0 : 0 ≤ D := by unfold D; positivity
  let a := min R (δ / (D+1))
  have ha : a ∈ Ioc 0 R := ⟨lt_min P.small.1 (by positivity), min_le_left _ _⟩
  refine ⟨a, ha, fun p hp => ?_⟩
  have low : (∫ r in Icc 0 a, mass g E u p r) ≤ δ := by
    apply le_trans (cost_interval ha.1.le d0 _)
    · rw [sub_zero]
      exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) ha.1.le).trans
        ((le_div_iff₀ (by positivity : 0 < D+1)).mp (min_le_right _ _))
    · intro r hr
      apply cost_all (by positivity)
      filter_upwards [ae_area 3] with n hn
      apply le_trans (mul_le_of_le_one_left (norm_nonneg _) (hr.2.trans (ha.2.trans P.small.2)))
      exact (hB _ (P.ray_clean hp ⟨hr.1, hr.2.trans ha.2⟩ hn).mem).trans (le_max_left _ _)
  have int := (P.mass_cont S hu hp).integrableOn_Icc (μ := volume)
  apply le_trans _ (add_le_add low le_rfl)
  simp only [integral_Icc_eq_integral_Ioc]
  have dis : Disjoint (Ioc 0 a) (Ioc a R) :=
    Set.disjoint_left.mpr fun _ h k => not_lt_of_ge h.2 k.1
  rw [← setIntegral_union dis measurableSet_Ioc
    (int.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl ha.2)))
    (int.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc ha.1.le le_rfl))),
    Ioc_union_Ioc_eq_Ioc ha.1.le ha.2]

/-- Main pointwise estimate. `η` is allowed error; we can discard an arbitrarily
small radial interval at this cost and use kernels cut off accordingly. -/
lemma point_bound :
    ∃ M : ℝ, 0 < M ∧ ∀ u, COn 20 u Ω → ∀ s h η, h ∈ Ioc 0 R → h ≤ s⁻¹ → 0 < η →
    ∃ a, Cut a h R ∧ ∀ p ∈ T,
      |u p| ≤ η + M * ∫ y, kernel E L a h R p y * source Ω g s u y := by
  obtain ⟨b, bp, hb⟩ := P.representation S
  obtain ⟨c, cc⟩ := P.control
  have cp := cc.pos
  refine ⟨b * (1 + 4*c), by positivity, fun u hu s h η ph scale ep => ?_⟩
  obtain ⟨a, ha, trim⟩ := P.trim S hu (div_pos ep bp)
  have cut : Cut a h R := ⟨ha, ph⟩
  refine ⟨a, cut, fun p hp => ?_⟩
  apply (hb _ hu _ hp).trans
  apply (mul_le_mul_of_nonneg_left ((trim p hp).trans
    (add_le_add le_rfl (cut.outer P S hp hu cc scale))) bp.le).trans
  rw [mul_add, mul_div_cancel₀ _ bp.ne', mul_assoc]

end Panel

/-! ### Sampling on the clock

To estimate an envelope in clock time we form a short-scale partition.
Each piece has a sample on the compact patch; the envelope on the
patch is assembled from these finitely many point evaluations, and
its integral is the weighted sum of their sizes.
-/

variable {τ : X 4 → ℝ} {ι : Type} [Fintype ι]

structure Samples (T : Set (X 4)) (τ : X 4 → ℝ) (h : ℝ)
    (pt : ι → X 4) (ψ : ι → ℝ → ℝ) : Prop where
  mem : ∀ i, pt i ∈ T
  cont : ∀ i, Continuous (ψ i)
  pos : ∀ i t, 0 ≤ ψ i t
  close : ∀ i t, ψ i t ≠ 0 → |t - τ (pt i)| ≤ 2*h
  cover : ∀ t, ∑ i, ψ i t ≤ 1

/-- Partition into clock bins, with samples on the compact set `T`. -/
lemma samples (kt : IsCompact T) (ct : ContinuousOn τ T) (cu : ContinuousOn u T)
    (hh : 0 < h) :
    ∃ (ι : Type) (_ : Fintype ι) (pt : ι → X 4) (ψ : ι → ℝ → ℝ),
      Samples T τ h pt ψ ∧ ∀ x ∈ T, |u x| ≤ ∑ i, ψ i (τ x) * |u (pt i)| := by
  have img := kt.image_of_continuousOn ct
  obtain ⟨I, mem, cov⟩ := img.elim_nhds_subcover
    (fun t => Metric.ball t h) (fun t _ => Metric.ball_mem_nhds _ hh)
  obtain ⟨ρ, sub⟩ := PartitionOfUnity.exists_isSubordinate img.isClosed
    (fun i : I => Metric.ball i.val h) (fun _ => Metric.isOpen_ball)
    (cov.trans (iUnion₂_subset fun i hi =>
      subset_iUnion (fun i : I => Metric.ball i.val h) ⟨i, hi⟩))
  let box (i : I) := T ∩ τ ⁻¹' Metric.closedBall i.val h
  have mx (i : I) : ∃ p ∈ box i, IsMaxOn (fun x => |u x|) (box i) p := by
    obtain ⟨x, hx, e⟩ := mem i i.property
    exact (kt.of_isClosed_subset
      (ct.preimage_isClosed_of_isClosed kt.isClosed Metric.isClosed_closedBall)
      inter_subset_left).exists_isMaxOn
      ⟨x, hx, show dist (τ x) i.val ≤ h by rw [e, dist_self]; exact hh.le⟩
      (cu.abs.mono inter_subset_left)
  choose pt hp high using mx
  have near i t (e : ρ i t ≠ 0) : dist t i.val ≤ h :=
    (Metric.mem_ball.mp (sub i (subset_tsupport _ e))).le
  refine ⟨I, inferInstance, pt, fun i => ρ i,
    ⟨fun i => (hp i).1, fun i => (ρ i).continuous, ρ.nonneg, ?_, ?_⟩, ?_⟩
  · intro i t e
    rw [← Real.dist_eq, two_mul]
    exact (dist_triangle t i.val _).trans (add_le_add (near i t e)
      ((dist_comm _ _).trans_le (hp i).2))
  · intro t; simpa only [finsum_eq_sum_of_fintype] using ρ.sum_le_one t
  · intro x hx
    have one := ρ.sum_eq_one (mem_image_of_mem τ hx)
    rw [finsum_eq_sum_of_fintype] at one
    conv_lhs => rw [← one_mul |u x|, ← one, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases eq : ρ i (τ x) = 0
    · simp [eq]
    · exact mul_le_mul_of_nonneg_left (high i ⟨hx, near i _ eq⟩) (ρ.nonneg i _)

/-! ### Logarithmic cost -/

lemma continuous_recip (hh : 0 < h) : Continuous (fun t : ℝ => (|t| + h)⁻¹) :=
  (continuous_id'.abs.add continuous_const).inv₀
    (fun _ => (add_pos_of_nonneg_of_pos (abs_nonneg _) hh).ne')

lemma half_log {M : ℝ} (pm : 0 ≤ M) (hh : 0 < h) :
    (∫ t in (0 : ℝ)..M, (|t| + h)⁻¹) = Real.log ((M+h)/h) := by
  have hp t (ht : t ∈ uIcc (0 : ℝ) M) : 0 ≤ t := (uIcc_of_le pm ▸ ht : t ∈ Icc 0 M).1
  have ft := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := M) (f := fun t => Real.log (t+h)) (f' := fun t => (|t|+h)⁻¹)
    (fun t ht => by
      rw [abs_of_nonneg (hp t ht)]
      simpa using ((hasDerivAt_id' t).add_const h).log
        (add_pos_of_nonneg_of_pos (hp t ht) hh).ne')
    ((continuous_recip hh).intervalIntegrable _ _)
  rw [ft, zero_add, Real.log_div (by positivity) hh.ne']

lemma log_cost {M : ℝ} (pm : 0 ≤ M) (hh : 0 < h) (small : h ≤ 1)
    (ps : 1 ≤ s) (pr : 0 < R) (scale : h = R/s) (t₀ : ℝ) :
    (∫ t in Icc (t₀-M) (t₀+M), (|t-t₀| + h)⁻¹) ≤
      2 * ((M+1)/R + 1) * (1 + Real.log s) := by
  have pos : 0 < s := zero_lt_one.trans_le ps
  let f := fun t : ℝ => (|t| + h)⁻¹
  have cf := continuous_recip hh
  have half : (∫ t in -M..0, f t) = Real.log ((M+h)/h) := by
    have eq := intervalIntegral.integral_comp_neg (a := 0) (b := M) f
    simp only [f, abs_neg, neg_zero] at eq
    exact eq.symm.trans (half_log pm hh)
  change (∫ t in _, f (t-t₀)) ≤ _
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith only [pm]),
    intervalIntegral.integral_comp_sub_right, show t₀-M-t₀ = -M by ring,
    show t₀+M-t₀ = M by ring,
    ← intervalIntegral.integral_add_adjacent_intervals (cf.intervalIntegrable _ 0)
      (cf.intervalIntegrable _ _),
    half, show (∫ t in 0..M, f t) = _ from half_log pm hh,
    show (M+h)/h = (M+h)/R*s by rw [scale]; field_simp,
    Real.log_mul (by positivity) pos.ne']
  linarith only [Real.log_le_sub_one_of_pos (by positivity : 0 < (M+h)/R),
    show (M+h)/R ≤ (M+1)/R by gcongr,
    mul_nonneg (by positivity : 0 ≤ (M+1)/R) (Real.log_nonneg ps)]

def weight (ψ : ι → ℝ → ℝ) (i : ι) := ∫ t, ψ i t

variable {pt : ι → X 4} {ψ : ι → ℝ → ℝ} {B : ℝ}

namespace Samples
variable (S : Samples T τ h pt ψ)
include S

lemma compact (i : ι) : HasCompactSupport (ψ i) :=
  .of_support_subset_isCompact (isCompact_closedBall (τ (pt i)) (2*h))
    (fun t ht => S.close i t ht)

lemma integrable (i : ι) : Integrable (ψ i) := (S.cont i).integrable_of_hasCompactSupport
  (S.compact i)

lemma weight_nonneg (i : ι) : 0 ≤ weight ψ i := integral_nonneg (S.pos i)

lemma pay (a : ι → ℝ) {x y : ℝ} {f : ℝ → ℝ} (cf : Continuous f) (fp : ∀ t, 0 ≤ f t)
    (le : ∀ i t, |t - τ (pt i)| ≤ 2*h → t ∈ Icc x y ∧ a i ≤ f t) :
    ∑ i, weight ψ i * a i ≤ ∫ t in Icc x y, f t := by
  let F := (Icc x y).indicator f
  have gi i := (S.integrable i).mul_const (a i)
  have fi : Integrable F := (integrable_indicator_iff measurableSet_Icc).mpr
    cf.continuousOn.integrableOn_Icc
  simp only [weight, ← integral_mul_const]
  rw [← integral_finsetSum _ (fun i _ => gi i), ← integral_indicator measurableSet_Icc]
  apply integral_mono (integrable_finsetSum _ (fun i _ => gi i)) fi
  intro t
  dsimp only
  calc
    _ ≤ ∑ i, ψ i t * F t := Finset.sum_le_sum fun i _ => by
      by_cases z : ψ i t = 0
      · simp [z]
      · obtain ⟨m, b⟩ := le i t (S.close i t z)
        exact mul_le_mul_of_nonneg_left (b.trans_eq (indicator_of_mem m _).symm) (S.pos i t)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_of_le_one_left (indicator_nonneg (fun t _ => fp t) _) (S.cover t)

lemma total (pb : 0 ≤ B) (box : ∀ p ∈ T, |τ p| ≤ B) (small : h ≤ 1) :
    ∑ i, weight ψ i ≤ 2*(B+2) := by
  have le := S.pay (fun _ => 1) (x := -(B+2)) (y := B+2) continuous_const (fun _ => zero_le_one)
    (fun i t ht => ⟨by
      constructor <;> linarith only [small, abs_le.mp ht, abs_le.mp (box _ (S.mem i))], le_rfl⟩)
  rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith only [pb])] at le
  simpa only [smul_eq_mul, mul_one, sub_neg_eq_add, two_mul] using le

/-- Weighted sum of reciprocal distances (regularized) costs a logarithm. -/
lemma row {U : ℝ} (pb : 0 ≤ B) (box : ∀ p ∈ T, |τ p| ≤ B) (pu : 3 ≤ U)
    (lip : ∀ p ∈ T, ∀ q ∈ T, |τ p - τ q| ≤ U * gap A p q)
    (ps : 2 ≤ s) (pr : 0 < R) (scale : h = R/s) (small : h ≤ 1)
    (p : X 4) (hp : p ∈ T) :
    ∑ i, weight ψ i * (gap A p (pt i) + h)⁻¹ ≤
      (U * 2 * ((2*B+2+1)/R + 1)) * (1 + Real.log s) := by
  have ps0 : 0 < s := by linarith only [ps]
  have hh : 0 < h := by rw [scale]; positivity
  have pu0 : 0 < U := by linarith only [pu]
  let M := 2*B+2
  let t₀ := τ p
  let f := fun t : ℝ => U * (|t - t₀| + h)⁻¹
  have cf : Continuous f := continuous_const.mul
    ((continuous_recip hh).comp (continuous_id'.sub continuous_const))
  have cost : (∫ t in Icc (t₀-M) (t₀+M), f t) ≤
      U * 2 * ((2*B+2+1)/R + 1) * (1 + Real.log s) := by
    unfold f
    rw [integral_const_mul, mul_assoc U, mul_assoc U]
    exact mul_le_mul_of_nonneg_left
      (log_cost (by unfold M; positivity) hh small (by linarith only [ps]) pr scale t₀) pu0.le
  refine (S.pay _ cf (fun _ => by unfold f; positivity) ?_).trans cost
  intro i t ht
  have pm : |t₀| ≤ B := box _ hp
  refine ⟨?_, ?_⟩
  · unfold M
    constructor <;>
      linarith only [small, abs_le.mp pm, abs_le.mp (box _ (S.mem i)), abs_le.mp ht]
  · have dt : |t - t₀| ≤ 2*h + U * gap A p (pt i) := by
      apply (abs_sub_le t (τ (pt i)) _).trans
      rw [abs_sub_comm (τ (pt i))]
      exact add_le_add ht (lip p hp _ (S.mem i))
    unfold f
    rw [← div_eq_mul_inv, ← one_div,
      div_le_div_iff₀ (add_pos_of_nonneg_of_pos gap_nonneg hh) (by positivity)]
    linarith only [dt, mul_le_mul_of_nonneg_right pu hh.le]

end Samples

/-! ### Young + Gram

A single square completion controls the weighted pairing. In
particular a bounded row sum of kernel overlaps suffices.
-/

lemma source_sq {η : ℝ} (en : norm2 (volume.restrict Ω) (data g s u) ≤ η)
    (m : MeasurableSet Ω) :
    (∫ y, source Ω g s u y * source Ω g s u y) ≤ η^2 := by
  have e : (fun y => source Ω g s u y * source Ω g s u y) =
      Ω.indicator (fun y => ‖data g s u y‖^2) := by
    funext y
    by_cases hy : y ∈ Ω <;> simp [source, hy, pow_two]
  rw [e, integral_indicator m, ← norm2_sq]
  gcongr

/-- Weighted estimate given kernel-overlap row sums. `H` in proof is weighted
sum of kernels; use the Gram bound for its square integral, then Young. -/
lemma young {F : X 4 → ℝ} (hf : Tidy F) {η : ℝ} (pe : 0 < η)
    (en : (∫ y, F y * F y) ≤ η^2)
    {K : ι → X 4 → ℝ} (hk : ∀ i, Tidy (K i))
    {w : ι → ℝ} (wp : ∀ i, 0 ≤ w i)
    (row : ∀ i, (∑ j, w j * ∫ y, K i y * K j y) ≤ B) :
    (∑ i, w i * ∫ y, K i y * F y) ≤ η + η * ((∑ i, w i) * B) := by
  let H y := ∑ i, w i * K i y
  have pair (g : X 4 → ℝ) (hg : ∀ i, Integrable (fun y => K i y * g y)) :
      Integrable (fun y => H y * g y) ∧
      (∫ y, H y * g y) = ∑ i, w i * ∫ y, K i y * g y := by
    have hi i := (hg i).const_mul (w i)
    simp only [H, Finset.sum_mul, mul_assoc]
    refine ⟨integrable_finsetSum _ (fun i _ => hi i), ?_⟩
    rw [integral_finsetSum _ (fun i _ => hi i)]
    simp only [integral_const_mul]
  have ki i := pair (K i) (fun j => ((hk j).mul (hk i)).integrable _)
  obtain ⟨iH, eqH⟩ := pair H (fun i => by simpa only [mul_comm] using (ki i).1)
  obtain ⟨iF, eqF⟩ := pair F (fun i => ((hk i).mul hf).integrable _)
  have cost : (∫ y, H y * H y) ≤ (∑ i, w i) * B := by
    rw [eqH, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (wp i)
    apply le_trans _ (row i)
    exact le_of_eq (by simpa only [mul_comm] using (ki i).2)
  rw [← eqF]
  have low : η⁻¹ * (∫ y, F y * F y) ≤ η :=
    (mul_le_mul_of_nonneg_left en (by positivity)).trans_eq (by field_simp)
  apply le_trans _ (add_le_add low (mul_le_mul_of_nonneg_left cost pe.le))
  have i₁ := ((hf.mul hf).integrable volume).const_mul η⁻¹
  have i₂ := iH.const_mul η
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add i₁ i₂]
  apply integral_mono iF (i₁.add i₂)
  intro y
  simp only [Pi.add_apply]
  field_simp
  linarith only [sq_nonneg (F y - η*H y), sq_nonneg (η*H y), sq_nonneg (F y)]

/-! ### The estimate locally and then by finite gluing -/

open scoped NNReal

lemma frame_lip {k : ℝ≥0} (lip : LipschitzOnWith k τ T) (A : Frame) :
    ∃ U : ℝ, 3 ≤ U ∧ ∀ p ∈ T, ∀ q ∈ T, |τ p - τ q| ≤ U * gap A p q := by
  let L : X 4 →L[ℝ] X 4 := A.symm
  refine ⟨max (k*‖L‖ : ℝ) 3, le_max_right _ _, fun p hp q hq => ?_⟩
  rw [← Real.dist_eq]
  calc
    _ ≤ k * dist p q := lip.dist_le_mul _ hp _ hq
    _ = k * ‖L (A (p-q))‖ := by simp [L, dist_eq_norm]
    _ ≤ k * (‖L‖ * gap A p q) :=
      mul_le_mul_of_nonneg_left (L.le_opNorm _) k.coe_nonneg
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) gap_nonneg

lemma Samples.envelope (S : Samples T τ h pt ψ) (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) :
    let f := fun t => ∑ i, ψ i t * a i
    Continuous f ∧ HasCompactSupport f ∧ (∀ t, 0 ≤ f t) ∧
      (∫ t, f t) = ∑ i, weight ψ i * a i := by
  refine ⟨continuous_finsetSum _ (fun i _ => (S.cont i).mul continuous_const), ?_,
    fun t => Finset.sum_nonneg fun i _ => mul_nonneg (S.pos i t) (ha i), ?_⟩
  · rw [show (fun t => ∑ i, ψ i t * a i) = ∑ i, ψ i * fun _ => a i by ext; simp]
    exact HasCompactSupport.finset_sum (fun i _ => (S.compact i).mul_right)
  · rw [integral_finsetSum _ (fun i _ => (S.integrable i).mul_const _)]
    simp only [weight, integral_mul_const]

lemma Panel.sub (P : Panel g Ω E L T R) : T ⊆ Ω := by
  intro p hp
  rw [← P.fixed p hp]
  exact (P.clean p hp 0 (by rw [norm_zero]; linarith [P.small.1])).mem

/-- Local estimate by sampling, weighted Gram bound and Young. -/
lemma Patch.bound_here (P : Patch g Ω E L T R A) (S : Region g Ω)
    {k : ℝ≥0} (lip : LipschitzOnWith k τ T) :
    Bound g T Ω τ := by
  obtain ⟨U, up, hu⟩ := frame_lip lip A
  obtain ⟨b, hb⟩ := P.compact.exists_bound_of_continuousOn lip.continuousOn
  let B := max b 0
  have bp : 0 ≤ B := le_max_right _ _
  have box p hp : |τ p| ≤ B := (hb p hp).trans (le_max_left _ _)
  obtain ⟨M, mp, point⟩ := P.toPanel.point_bound S
  obtain ⟨D, dp, overlap⟩ := P.overlap_bound
  have rp := P.small.1
  have up' : 0 < U := by linarith only [up]
  -- Constants for sampling weight and `row`, respectively.
  let W := 2*(B+2)
  let G := U * 2 * ((2*B+2+1)/R + 1)
  have wp : 0 < W := by unfold W; positivity
  have gp : 0 < G := by unfold G; positivity
  refine ⟨W + M * (1 + W * (D*G)),
    add_pos wp (mul_pos mp (add_pos zero_lt_one (mul_pos wp (mul_pos dp gp)))),
    fun u high s η ps pe en => ?_⟩
  -- Choose scales and take samples.
  let h := R/s
  have ps1 : 1 ≤ s := by linarith only [ps]
  have hs : 0 < s := zero_lt_one.trans_le ps1
  have thin : h ∈ Ioc 0 R := ⟨div_pos rp hs, div_le_self rp.le ps1⟩
  have small := thin.2.trans P.small.2
  have scale : h ≤ s⁻¹ := by
    rw [← one_div]
    exact div_le_div_of_nonneg_right P.small.2 hs.le
  let loss := 1 + Real.log s
  have lp : 1 ≤ loss := le_add_of_nonneg_right (Real.log_nonneg ps1)
  have lp0 : 0 < loss := zero_lt_one.trans_le lp
  obtain ⟨a, cut, price⟩ := point u high s h η thin scale pe
  let F := source Ω g s u
  obtain ⟨I, inst, p, v, sp, major⟩ := samples P.compact lip.continuousOn
    (high.continuousOn.mono P.toPanel.sub) thin.1
  obtain ⟨cw, kc, pw, eq⟩ := sp.envelope (fun i => |u (p i)|) (fun _ => abs_nonneg _)
  refine ⟨_, cw, kc, pw, ?_, major⟩
  rw [eq]
  -- Kernel overlaps and 1D row estimate combine to give row sum bound.
  let K i := kernel E L a h R (p i)
  have row i : (∑ j, weight v j * ∫ y, K i y * K j y) ≤ D * (G * loss) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (sp.row bp box up hu ps rp rfl small (p i) (sp.mem i)) dp.le)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [mul_left_comm, ← div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (overlap a h cut _ (sp.mem i) _ (sp.mem j))
      (sp.weight_nonneg j)
  have cost := young (S.tidy high s) pe (source_sq en S.compact.measurableSet)
    (fun i => cut.tidy P.toPanel (sp.mem i)) sp.weight_nonneg row
  have total : ∑ i, weight v i ≤ W := sp.total bp box small
  -- Apply pointwise estimate; Young bounds the kernel term.
  change _ ≤ _ * loss * η
  calc
    _ ≤ (∑ i, weight v i) * η +
        M * ∑ i, weight v i * ∫ y, K i y * F y := by
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_left_comm M, ← mul_add]
      exact mul_le_mul_of_nonneg_left (price _ (sp.mem i)) (sp.weight_nonneg i)
    _ ≤ W * η + M * (η + η * ((∑ i, weight v i) * (D * (G * loss)))) :=
      add_le_add (mul_le_mul_of_nonneg_right total pe.le) (mul_le_mul_of_nonneg_left cost mp.le)
    _ ≤ W * (η*loss) + M * (η*loss + η * (W * (D * (G * loss)))) := by
      have : η ≤ η*loss := le_mul_of_one_le_right pe.le lp
      refine add_le_add (mul_le_mul_of_nonneg_left this wp.le)
        (mul_le_mul_of_nonneg_left (add_le_add this (mul_le_mul_of_nonneg_left ?_ pe.le)) mp.le)
      exact mul_le_mul_of_nonneg_right total (mul_pos dp (mul_pos gp lp0)).le
    _ = _ := by ring

namespace Bound

lemma empty : Bound g ∅ Ω τ := by
  refine ⟨1, by norm_num, fun u hu s η hs he _ =>
    ⟨0, continuous_const, HasCompactSupport.zero, fun _ => le_rfl, ?_, by simp⟩⟩
  have := Real.log_nonneg (by linarith : 1 ≤ s)
  simp only [Pi.zero_apply, integral_zero]
  positivity

lemma mono {T' : Set (X 4)} (sub : T ⊆ T') (H : Bound g T' Ω τ) : Bound g T Ω τ := by
  obtain ⟨M, hp, h⟩ := H
  refine ⟨M, hp, fun u hu s η hs he en => ?_⟩
  obtain ⟨w, cw, wc, pw, eq, maj⟩ := h u hu s η hs he en
  exact ⟨w, cw, wc, pw, eq, fun x hx => maj x (sub hx)⟩

lemma union {T' : Set (X 4)} (H : Bound g T Ω τ) (H' : Bound g T' Ω τ) :
    Bound g (T ∪ T') Ω τ := by
  obtain ⟨M, mp, m⟩ := H
  obtain ⟨N, np, n⟩ := H'
  refine ⟨M + N, by positivity, fun u hu s η hs he en => ?_⟩
  obtain ⟨v, cv, vc, pv, bv, mv⟩ := m u hu s η hs he en
  obtain ⟨w, cw, wc, pw, bw, mw⟩ := n u hu s η hs he en
  refine ⟨v+w, cv.add cw, vc.add wc, fun t => add_nonneg (pv t) (pw t), ?_, ?_⟩
  · rw [integral_add' (cv.integrable_of_hasCompactSupport vc)
      (cw.integrable_of_hasCompactSupport wc), add_mul, add_mul]
    exact add_le_add bv bw
  · rintro x (hx | hx)
    · exact (mv x hx).trans (le_add_of_nonneg_right (pw _))
    · exact (mw x hx).trans (le_add_of_nonneg_left (pv _))

end Bound

end

-- end internal

/-- A local trace inequality for a wave field; see `Bound`. -/
public theorem bound {K Ω : Set (X 4)} {g : TenF} {τ : X 4 → ℝ}
    (hK : IsCompact K) (hΩ : IsCompact Ω) (sub : K ⊆ interior Ω)
    (clock : COn 5 τ K) (hg : COn 200 g Ω)
    (temp : ∀ x ∈ Ω, Temporal (unpack (g x))) :
    Bound g K Ω τ := /-impl-/ by
  let S : Region g Ω := ⟨hΩ, hg, temp⟩
  refine hK.induction_on (p := fun K => Bound g K Ω τ) Bound.empty
    (fun _ _ => Bound.mono) (fun _ _ => Bound.union) (fun o ho => ?_)
  obtain ⟨ρ, rp, E, L, R, A, patch⟩ := S.patch (sub ho)
  obtain ⟨k, U, mem, lip⟩ := ((clock o ho).lower (l := 1) (by decide)).exists_lipschitzOnWith
  obtain ⟨d, dp, ok⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem mem (Metric.closedBall_mem_nhds _ rp))
  exact ⟨_, mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds _ dp),
    (patch _ (isCompact_closedBall ..) (fun _ hx => (ok hx).2)).bound_here S
      (lip.mono fun _ hx => (ok hx).1)⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTrace
