module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Train.Proof.Angular
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcColumns
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFirstZero
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobMassDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI

/-!
# Strict-past smoothing ([V] L3.1)

Averaging over a box stencil of size 1/k, looking strictly into the
past and strictly outside the spatial boundary (when on that boundary).
A Lipschitz commutator estimate shows it preserves control of the wave
operator and furthermore all second derivatives divided by k are
controlled.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Train.Proof

set_option autoImplicit false
open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

open ER Wave Set MeasureTheory Filter
open scoped Topology

variable {K : Scale}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

section averages

variable {Z : Type} [MetricSpace Z] [SecondCountableTopology Z]
  [MeasureSpace Z] [BorelSpace Z] [IsLocallyFiniteMeasure (volume : Measure Z)]
  {T : Set Z}

private theorem avg_cts {P : Type} [MetricSpace P] {S : Set P} (hs : IsCompact S) (ht : IsCompact T)
    {f : P → Z → E} (hc : ContinuousOn (Function.uncurry f) (S ×ˢ T)) :
    ContinuousOn (fun x => ∫ z in T, f x z) S := by
  obtain ⟨C, hC⟩ := (hs.prod ht).exists_bound_of_continuousOn hc
  have he := ae_restrict_mem (μ := volume) ht.measurableSet
  refine continuousOn_of_dominated ?_ (fun x hx => he.mono fun z hz => hC (x, z) ⟨hx, hz⟩)
    (continuousOn_const.integrableOn_compact ht) ?_
  · intro x hx
    have h : ContinuousOn (f x) T :=
      hc.comp (continuousOn_const.prodMk continuousOn_id) (fun z hz => ⟨hx, hz⟩)
    exact h.aestronglyMeasurable ht.measurableSet
  · exact he.mono fun z hz =>
      hc.comp (continuousOn_id.prodMk continuousOn_const) (fun x hx => ⟨hx, hz⟩)

private theorem avg_n {S : Set (X 4)} (hs : IsCompact S) (ht : IsCompact T)
    {f : X 4 → Z → E} (hc : ContinuousOn (Function.uncurry f) (S ×ˢ T)) {w : Weight}
    {C} (h : ∀ z ∈ T, w.N S (fun x => f x z) ≤ C) :
    w.N S (fun x => ∫ z in T, f x z) ≤ volume.real T * C := by
  let g (p : Z × X 4) := w.val p.2 • f p.2 p.1
  have cg : ContinuousOn g (T ×ˢ S) :=
    (w.continuous.comp continuous_snd).continuousOn.smul
      (hc.comp continuous_swap.continuousOn (fun _ hp => ⟨hp.2, hp.1⟩))
  unfold Weight.N Retarded.wn
  simp_rw [← integral_smul]
  rw [← smul_eq_mul, ← setIntegral_const]
  refine norm2_integral_le (p := g) (continuousOn_const.integrableOn_compact ht) ?_ ?_
  · rw [Measure.prod_restrict]
    exact cg.aestronglyMeasurable (ht.prod hs).measurableSet
  · exact (ae_restrict_mem ht.measurableSet).mono fun z hz =>
      ⟨w.lp hs (hf := hc.comp (continuousOn_id.prodMk continuousOn_const) (fun x hx => ⟨hx, hz⟩)),
        h z hz⟩

private theorem avg {S : ℋ (Set (X 4))} (hs : Ev (IsCompact S)) (ht : IsCompact T)
    {f : ℋ (X 4 → Z → E)} (hc : Ev (ContinuousOn (Function.uncurry f) (S ×ˢ T)))
    {w : ℋ Weight} {r : ℋ ℝ}
    (h : ∀ z : ℋ Z, Ev (z ∈ T) → Budget K w S (fun x => f x z) r) :
    Budget K w S (fun x => ∫ z in T, f x z) r := by
  refine ⟨hs, ?_, ?_⟩
  · evt [hs, hc]
    exact avg_cts hs ht hc
  intro ε he
  have hh : Ev (∀ z ∈ T, w.N S (fun x => f x z) ≤ K.val^(ε/2) * |r|) := by
    refine Ev.forall_iff.mpr fun z => Ev.imp_iff.mpr fun hz => ?_
    evt [(h z hz).bound _ (half_pos he)] with h
    exact (le_abs_self _).trans h
  evt [hs, hc, hh, K.large_rpow (half_pos he) (volume.real T)] with hs hc hh hK
  rw [Real.norm_of_nonneg (w.nonneg ..)]
  refine (avg_n hs ht hc hh).trans ?_
  rw [← mul_assoc, show K.val^ε = K.val^(ε/2)*K.val^(ε/2) by
    rw [← Real.rpow_add K.pos, add_halves]]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg K.pos.le _)) (abs_nonneg _)

end averages

theorem room_compact (a t R : ℝ) : IsCompact (room a t R) := by
  exact (X.consEquiv 3).symm.toHomeomorph.isCompact_preimage.mpr
    ((isCompact_Icc (a := a) (b := t)).prod (Cyl.ball_compact R))

theorem room_convex (a t R : ℝ) : Convex ℝ (room a t R) :=
  ((convex_Icc a t).prod (Cyl.ball_convex R)).linear_preimage
    (X.consEquiv 3).symm.toLinearEquiv.toLinearMap

namespace Smooth

private def box : Box := ⟨fun _ => -1, fun _ => 1⟩
private def bump : ContDiffBump (0 : X 4) := ⟨1/2, 1, by norm_num, by norm_num⟩
private def ρ := bump.normed volume

private theorem cr (n : ℕ∞) (z) : CAt n ρ z := bump.contDiff_normed.contDiffAt

private theorem inside {z} (h : ρ z ≠ 0) (j) : -1 < z j ∧ z j < 1 := by
  have hs : z ∈ Function.support (bump.normed volume) := h
  rw [bump.support_normed_eq, Metric.mem_ball, dist_zero_right] at hs
  exact abs_lt.mp ((norm_le_pi_norm z j).trans_lt hs)

private theorem edge {z} (j) (h : z j = box.lo j ∨ z j = box.hi j) : ρ z = 0 :=
  by_contra fun he => h.elim (inside he j).1.ne' (inside he j).2.ne

private theorem mass : ∫ z in box.set, ρ z = 1 := by
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).trans bump.integral_normed
  exact fun z hz => by_contra fun he => hz ⟨fun i => (inside he i).1.le, fun i => (inside he i).2.le⟩

/-- `s` varies from 0 to 1/k. -/
private def d (s : ℝ) (i : Fin 4) := if i = 0 then 1 else 1+4*s
private def off (z : X 4) (i : Fin 4) := z i - if i = 0 then 2 else 0
private def op (x : X 4) (i : Fin 4) := if i = 0 then 0 else 4*x i
private def shift (s : ℝ) (x z : X 4) : X 4 :=
  fun i => d s i * x i + s * off z i
private def back (s : ℝ) (z y : X 4) : X 4 :=
  fun i => (y i - s * off z i) / d s i

private theorem d_one {s : ℝ} (hs : 0 ≤ s) (i) : 1 ≤ d s i := by
  unfold d; split <;> linarith

private theorem back_shift {s} (hs : 0 ≤ s) (x z) : back s z (shift s x z) = x := by
  funext i
  exact (div_eq_iff (zero_lt_one.trans_le (d_one hs i)).ne').mpr (by unfold shift; ring)

private theorem shift_add (s) (x z) : shift s x z = x + s • (off z + op x) := by
  funext i
  simp only [shift, d, Pi.add_apply, Pi.smul_apply, smul_eq_mul, op]
  split <;> ring

private theorem time {s z} (hs : 0 ≤ s) (hz : z ∈ box.set) (x) :
    shift s x z 0 ∈ Icc (x 0 - 3*s) (x 0 - s) := by
  have hl : -1 ≤ z 0 := hz.1 0
  have hr : z 0 ≤ 1 := hz.2 0
  simp only [shift, d, off, ite_true, one_mul]
  constructor <;> nlinarith only [hs, hl, hr]

private theorem radius {s z} (hs : 0 ≤ s) (hz : z ∈ box.set) (x) :
    |Cyl.rad (shift s x z) - (1+4*s)*Cyl.rad x| ≤ 2*s := by
  have e : X.tail (shift s x z) = (1+4*s) • X.tail x + s • X.tail z := by
    funext i
    simp [X.tail, shift, d, off]
  have hz' : ‖z‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => abs_le.mpr ⟨hz.1 i, hz.2 i⟩
  have hl : len (X.tail z) ≤ 2 := by
    refine (X.len_tail_le z).trans ((len_le z).trans ?_)
    refine (mul_le_of_le_one_right (Real.sqrt_nonneg _) hz').trans
      ((Real.sqrt_le_iff ..).mpr ?_)
    norm_num
  unfold Cyl.rad
  rw [e, ← abs_of_nonneg (by positivity : 0 ≤ 1 + 4*s), ← len_smul]
  refine (abs_len_sub_len_le ..).trans ?_
  rw [abs_of_nonneg (by positivity : 0 ≤ 1 + 4*s), add_sub_cancel_left,
    len_smul, abs_of_nonneg hs, mul_comm 2]
  gcongr

private theorem jump {x z} (hx : Cyl.rad x ≤ 2) (hz : z ∈ box.set) :
    ‖off z + op x‖ ≤ 10 := by
  have h : ‖X.tail x‖ ≤ 2 := (norm_le_len _).trans hx
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr ?_
  intro i
  have hl : -1 ≤ z i := hz.1 i
  have hr : z i ≤ 1 := hz.2 i
  rw [Real.norm_eq_abs, abs_le, Pi.add_apply]
  cases i using Fin.cases with
  | zero => simp only [off, op, ite_true]; constructor <;> linarith
  | succ i =>
    have hh : |x i.succ| ≤ 2 := (norm_le_pi_norm (X.tail x) i).trans h
    obtain ⟨a, b⟩ := abs_le.mp hh
    simp only [off, op, Fin.succ_ne_zero, ite_false]
    constructor <;> linarith

private theorem shift_smooth {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun a : ℝ × X 4 × X 4 => shift a.1 a.2.1 a.2.2) := by
  refine contDiff_pi.mpr fun i => ?_
  unfold shift d off
  by_cases h : i = 0 <;> simp only [h, ite_true, ite_false] <;> fun_prop

private theorem back_smooth (s z) : Differentiable ℝ (back s z) := by
  unfold back; fun_prop

private theorem pd_proj (x : X 4) (i j) :
    pd i (fun x => x j) x = if j = i then 1 else 0 := by
  rw [pd_apply (f := fun x => x) _ differentiableAt_id, pd_id]
  exact Pi.single_apply ..

private theorem back_grad (s z y i j) :
    pd i (back s z) y j = (if j = i then 1 else 0) / d s j := by
  rw [← pd_apply _ (back_smooth s z y)]
  simp only [back, div_eq_mul_inv]
  rw [pd_mul, pd_sub, pd_proj, pd_const, pd_const, mul_zero, sub_zero, add_zero] <;> fun_prop

private theorem chain {p : X 4 → X 4} {u : X 4 → E} {x} (hp : DifferentiableAt ℝ p x)
    (hu : DifferentiableAt ℝ u (p x)) {i c}
    (h : ∀ j, pd i (fun x => p x j) x = if j = i then c else 0) :
    pd i (fun x => u (p x)) x = c • pd i u (p x) := by
  rw [pd_comp _ hu hp]
  change ∑ j, pd i p x j • pd j u (p x) = _
  simp [← pd_apply _ hp, h, ite_smul]

private theorem smooth_x (s z) : Differentiable ℝ (fun x => shift s x z) := by
  unfold shift; fun_prop

private theorem pd_shift_x {u : X 4 → E} {s x z} (hu : DifferentiableAt ℝ u (shift s x z)) (i) :
    pd i (fun x => u (shift s x z)) x = d s i • pd i u (shift s x z) := by
  refine chain (smooth_x s z x) hu fun j => ?_
  unfold shift
  rw [pd_add, pd_mul, pd_proj, pd_const, pd_const]
  · by_cases h : j = i <;> simp [h]
  all_goals fun_prop

private theorem smooth_z {n : WithTop ℕ∞} (s x) : ContDiff ℝ n (shift s x) := by
  unfold shift off; fun_prop

private theorem pd_shift_z {u : X 4 → E} {s x z} (hu : DifferentiableAt ℝ u (shift s x z)) (i) :
    pd i (fun z => u (shift s x z)) z = s • pd i u (shift s x z) := by
  refine chain ((smooth_z (n := 1) _ _).differentiable one_ne_zero z) hu fun j => ?_
  unfold shift off
  rw [pd_add, pd_const, pd_mul, pd_sub, pd_proj, pd_const, pd_const]
  · by_cases h : j = i <;> simp [h]
  all_goals fun_prop

private def smear (s : ℝ) (χ : X 4 → ℝ) (u : X 4 → E) (x : X 4) :=
  ∫ z in box.set, χ z • u (shift s x z)

section calculus
variable {s : ℝ} {x : X 4} {u : X 4 → E}

private theorem int {χ : X 4 → ℝ} (hc : ∀ z, ContinuousAt χ z)
    (hu : ∀ z ∈ box.set, ContinuousAt u (shift s x z)) :
    IntegrableOn (fun z => χ z • u (shift s x z)) box.set :=
  have h : ContinuousOn (fun z => χ z • u (shift s x z)) box.set := fun z hz =>
    ((hc z).smul ((hu z hz).comp
      (smooth_z (n := 0) s x).continuous.continuousAt)).continuousWithinAt
  h.integrableOn_compact box.compact

private theorem ibp (hs : s ≠ 0) (hu : ∀ z ∈ box.set, CAt 1 u (shift s x z)) (i) :
    smear s ρ (pd i u) x = -s⁻¹ • smear s (pd i ρ) u x := by
  let f z := ρ z • u (shift s x z)
  have hv (z) (hz : z ∈ box.set) : CAt 1 (fun z => u (shift s x z)) z :=
    (hu z hz).comp z (smooth_z _ _).contDiffAt
  have he : COn 1 f box.set := fun z hz => (cr 1 z).smul (hv z hz)
  have hz : smear s (pd i ρ) u x + s • smear s ρ (pd i u) x = 0 := by
    unfold smear
    rw [← Box.flux_zero he (j := i) (fun z _ h => by simp [f, edge i h]),
      ← integral_smul, ← integral_add]
    · refine setIntegral_congr_fun box.compact.measurableSet fun z hz => ?_
      unfold f
      rw [pd_smul _ (cr 1 z).diff1 (hv z hz).diff1, pd_shift_z (hu z hz).diff1, smul_comm s]
    · exact int (fun z => ((cr 1 z).pd i (l := 0) le_rfl).continuousAt)
        (fun z hz => (hu z hz).continuousAt)
    · exact (int (fun z => (cr 1 z).continuousAt)
        (fun z hz => ((hu z hz).pd i (l := 0) le_rfl).continuousAt)).integrable.smul s
  rw [eq_neg_of_add_eq_zero_left hz, neg_smul, smul_neg, neg_neg, inv_smul_smul₀ hs]

private theorem nearby {n : ℕ∞} (hn : n ≠ ⊤)
    (hu : ∀ z ∈ box.set, CAt n u (shift s x z)) :
    ∀ᶠ y in 𝓝 x, ∀ z ∈ box.set, CAt n u (shift s y z) := by
  refine eventually_all_compact box.compact fun z hz => ?_
  have hc := (shift_smooth (n := 0)).continuous.comp
    ((continuous_const (y := s)).prodMk continuous_id)
  exact (hc.continuousAt (x := (x, z))).eventually ((hu z hz).ev hn)

variable [CompleteSpace E]
private theorem smearJet {χ : X 4 → ℝ} {n : ℕ∞} (hc : ∀ z, CAt n χ z)
    (hu : ∀ z ∈ box.set, CAt n u (shift s x z)) :
    IntJet n (volume.restrict box.set) (fun x z => χ z • u (shift s x z)) x := by
  refine intJet_compact box.compact fun z hz => ?_
  have h : CAt n (fun p : X 4 × X 4 => shift s p.1 p.2) (x, z) :=
    (shift_smooth.comp (contDiff_const.prodMk contDiff_id)).contDiffAt
  exact ((hc z).comp (x, z) (f := Prod.snd) contDiffAt_snd).smul
    (ContDiffAt.comp _ (by exact hu z hz) h)

private theorem pd_smear (hu : ∀ z ∈ box.set, CAt 1 u (shift s x z)) (i) :
    pd i (smear s ρ u) x = d s i • smear s ρ (pd i u) x := by
  refine ((smearJet (cr 1) hu).pds [i] (by simp)).trans ?_
  unfold smear
  rw [← integral_smul]
  refine setIntegral_congr_fun box.compact.measurableSet fun z hz => ?_
  simp only [pds, List.foldr]
  rw [pd_smul _ (differentiableAt_const _), pd_const, pd_shift_x (hu z hz).diff1, smul_comm (d s i),
    zero_smul, zero_add]
  exact (hu z hz).diff1.comp x (smooth_x s z x)

private theorem hes_smear (hs : s ≠ 0)
    (hu : ∀ z ∈ box.set, CAt 2 u (shift s x z)) (i j) :
    hes4 (smear s ρ u) x i j =
      (-s⁻¹ * d s i * d s j) • smear s (pd i ρ) (pd j u) x := by
  have e : pd j (smear s ρ u) =ᶠ[𝓝 x] fun y => d s j • smear s ρ (pd j u) y := by
    filter_upwards [nearby (by decide) hu] with y hy
    exact pd_smear (fun z hz => (hy z hz).lower (by decide)) j
  have h z hz : CAt 1 (pd j u) (shift s x z) := (hu z hz).pd j le_rfl
  have hc : CAt 1 (smear s ρ (pd j u)) x := (smearJet (cr 1) h).reg
  unfold hes4
  rw [pd_congr _ e, pd_smul _ (differentiableAt_const _) hc.diff1, pd_const,
    zero_smul, zero_add, pd_smear h, ibp hs h, smul_smul, smul_smul]
  congr 1
  ring

private theorem smear_reg (hs : s ≠ 0)
    (hu : ∀ z ∈ box.set, CAt 2 u (shift s x z)) :
    CAt 3 (smear s ρ u) x := by
  refine CAt.succ_of_pd (k := 2) ?_ (fun i => ?_)
  · exact (nearby (by decide) hu).mono fun y hy =>
      (smearJet (cr 2) hy).reg.diff (by decide)
  · have hc : CAt 2 (fun y => d s i • -s⁻¹ • smear s (pd i ρ) u y) x :=
      contDiffAt_const.smul (contDiffAt_const.smul
        (smearJet (fun z => (cr 3 z).pd i le_rfl) hu).reg)
    refine hc.congr ?_
    filter_upwards [nearby (by decide) hu] with y hy
    have hy' z hz := (hy z hz).lower (by decide : (1 : ℕ∞) ≤ 2)
    rw [pd_smear hy', ibp hs hy']

/-- Integrand for derivative with respect to the stencil scale. -/
private def speed (u : X 4 → E) (s : ℝ) (x z : X 4) :=
  ρ z • fderiv ℝ u (shift s x z) (off z + op x)

private theorem smear_deriv (hu : ∀ z ∈ box.set, CAt 1 u (shift s x z)) :
    HasDerivAt (fun s => smear s ρ u x) (∫ z in box.set, speed u s x z) s := by
  have h : IntJet 1 (volume.restrict box.set) (fun s z => ρ z • u (shift s x z)) s := by
    refine intJet_compact box.compact fun z hz => ?_
    have hc := shift_smooth.comp (n := ↑(1 : ℕ∞))
      (contDiff_fst.prodMk ((contDiff_const (c := x)).prodMk contDiff_snd))
    exact ((cr 1 z).comp (s, z) (f := Prod.snd) contDiffAt_snd).smul
      (ContDiffAt.comp _ (by exact hu z hz) hc.contDiffAt)
  refine h.reg.diff1.hasDerivAt.congr_deriv
    ((h.pds [()] (by simp)).trans (setIntegral_congr_fun box.compact.measurableSet ?_))
  intro z hz
  have dy : HasDerivAt (fun s => shift s x z) (off z + op x) s := by
    simp only [shift_add]
    simpa using (((hasDerivAt_id' s).smul_const (off z + op x)).const_add x)
  exact (((hu z hz).diff1.hasFDerivAt.comp_hasDerivAt _ dy).const_smul (ρ z)).deriv

end calculus
end Smooth

/-! ## Preparing an ambient wave -/

/-- A trial input wave (`v`) with principal coefficient matrix A on the hall
(spatial safety buffer around the cylinder, called the floor here). -/
structure Scene where
  a : ℝ
  t : ℝ
  R : ℝ
  A : X 4 → Mat 4
  v : TenF

def bill (A : Mat 4) (u : TenF) (x) := ‖u x‖ + ‖grad4 u x‖ + ‖principal A u x‖

namespace Scene

def floor (s : Scene) := room s.a s.t s.R
def hall (s : Scene) (k : ℝ) := room s.a s.t (s.R+100/k)
def support (s : Scene) :=
  ∀ x, x 0 ∈ Icc s.a s.t → s.R < Cyl.rad x → s.v x = 0

def cost (s : Scene) (x) := bill (s.A x) s.v x

structure Input (s : Scene) (k : ℝ) : Prop where
  duration : s.a < s.t
  radius : s.R ∈ Icc 1 2
  reg : COn 1 s.A (s.hall k)
  wave : COn 2 s.v (s.hall k)
  late : late s.a (s.hall k) s.v

structure Good (K : Scale) (w : ℋ Weight) (s : ℋ Scene) : Prop where
  input : Ev (s.Input K.val)
  weight : K.g.Dom w.d 1
  reg (x : ℋ (X 4)) : Ev (x ∈ s.hall K.val) →
    K.g.Dom (s.A x) 1 ∧ K.g.Dom (grad4 s.A x) 1
  bound : Budget K w (s.hall K.val) s.cost 1

def fee (s : Scene) (k : ℝ) (m : TenF) (x) :=
  charge k (s.A x) m x + k * ‖m x - s.v x‖

structure Clear (s : Scene) (k : ℝ) (m : TenF) : Prop where
  reg : COn 3 m s.floor
  early : ∀ x, x 0 < s.a + k⁻¹ → m =ᶠ[𝓝 x] 0
  support : s.support → ∀ x, x 0 ≤ s.t → s.R ≤ Cyl.rad x → m =ᶠ[𝓝 x] 0

theorem inclusion (s : Scene) {k : ℝ} (hk : 0 < k) : s.floor ⊆ s.hall k :=
  fun _ hx => ⟨hx.1, (Cyl.tube_mem.mp hx.2).trans (le_add_of_nonneg_right (by positivity))⟩

end Scene

/-! Extending a budget across a region where the field vanishes. -/
theorem Weight.shrink {S T : Set (X 4)} {f : X 4 → E} (w : Weight)
    (ht : MeasurableSet T) (hst : S ⊆ T) (hz : ∀ x ∈ T, x ∉ S → f x = 0) :
    w.N S f = w.N T f := by
  unfold N Retarded.wn norm2
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero ht hst]
  intro x hx
  simp [hz x hx.1 hx.2]

theorem Budget.extend {S T : ℋ (Set (X 4))} {f : ℋ (X 4 → E)}
    {w : ℋ Weight} {r : ℋ ℝ} (hf : Budget K w S f r)
    (ht : Ev (IsCompact T)) (hst : Ev (S ⊆ T))
    (hz : Ev (∀ x ∈ T, x ∉ S → f x = 0)) (hc : Ev (ContinuousOn f T)) :
    Budget K w T f r := by
  refine ⟨ht, hc, hf.bound.congr ?_⟩
  evt [ht, hst, hz]
  exact w.shrink ht.measurableSet hst hz

namespace Smooth
open scoped Dominance

/-! ### Extension by zero to the past -/

private def pad (s : Scene) (k : ℝ) := room (s.a - 3/k) s.t (s.R + 20/k)

private def u (s : Scene) : TenF :=
  fun x => if s.a ≤ x 0 then s.v x else 0

private def flux (s : Scene) (i j : Fin 4) : TenF :=
  fun x => s.A x i j • pd j (u s) x

private def divg (s : Scene) : TenF :=
  fun x => ∑ i, ∑ j, pd i (flux s i j) x

section extension
variable {s : Scene} {k : ℝ} (h : s.Input k) (hk : 0 < k)
include h hk

/-- On the small pad either the extended wave vanishes locally,
or we're in the original time interval with no change. -/
private theorem cases_u {x} (hx : x ∈ pad s k) :
    (u s =ᶠ[𝓝 x] 0) ∨ (x ∈ s.hall k ∧ u s =ᶠ[𝓝 x] s.v) := by
  have hr : Cyl.rad x < s.R + 100/k := (Cyl.tube_mem.mp hx.2).trans_lt
    (by gcongr; norm_num)
  rcases le_or_gt (x 0) s.a with ht|ht
  · left
    obtain ⟨t, ht', hz⟩ := h.late
    filter_upwards [(continuous_apply 0).continuousAt.eventually
      (gt_mem_nhds (ht.trans_lt (lt_min ht' h.duration))),
      Cyl.continuous_rad.continuousAt.eventually (gt_mem_nhds hr)] with y hy hyr
    unfold u
    split
    next he =>
      obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hy
      exact hz y ⟨⟨he, h₂.le⟩, (show Cyl.rad y < _ from hyr).le⟩ h₁.le
    rfl
  · refine .inr ⟨⟨⟨ht.le, hx.1.2⟩, hr.le⟩, ?_⟩
    filter_upwards [(continuous_apply 0).continuousAt.eventually
      (lt_mem_nhds ht)] with y hy
    exact ite_eq_left (show s.a < y 0 from hy).le

private theorem pad_reg : COn 2 (u s) (pad s k) := by
  intro x hx
  rcases cases_u h hk hx with hz|⟨hx, he⟩
  · exact CAt.congr contDiffAt_const hz
  · exact (h.wave x hx).congr he

omit h hk in
private theorem pd_zero {x} (hz : u s =ᶠ[𝓝 x] 0) (j) :
    pd j (u s) x = 0 :=
  (pd_congr _ hz).trans (pd_const ..)

omit h hk in
private theorem flux_zero {x} (hz : u s =ᶠ[𝓝 x] 0) (i j) :
    flux s i j =ᶠ[𝓝 x] 0 :=
  (eventually_eventually_nhds.mpr hz).mono fun _ he => by simp [flux, pd_zero he]

private theorem flux_reg (i j) {x} (hx : x ∈ pad s k) :
    CAt 1 (flux s i j) x := by
  rcases cases_u h hk hx with hz|⟨hx', _⟩
  · exact CAt.congr contDiffAt_const (flux_zero hz i j)
  · have ha := h.reg x hx'
    exact (contDiffAt_pi.mp (contDiffAt_pi.mp ha i) j).smul ((pad_reg h hk x hx).pd j le_rfl)

private def pay (s : Scene) (x) := ‖u s x‖ + ‖grad4 (u s) x‖ + ‖divg s x‖

omit h hk in
private theorem pay_zero {x} (hz : u s =ᶠ[𝓝 x] 0) : pay s x = 0 := by
  have hu : grad4 (u s) x = 0 := funext (pd_zero hz)
  have hd : divg s x = 0 :=
    Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
      (pd_congr _ (flux_zero hz i j)).trans (pd_const ..)
  simp [pay, hz.self_of_nhds, hu, hd]

private theorem divg_cts : ContinuousOn (divg s) (pad s k) :=
  continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
    (show COn 1 (flux s i j) (pad s k) from fun _ hx => flux_reg h hk i j hx).pd
      i (l := 0) le_rfl |>.continuousOn

omit hk in
private theorem pay_eq {x} (hx : x ∈ s.hall k) (he : u s =ᶠ[𝓝 x] s.v) :
    pay s x = ‖s.v x‖ + ‖grad4 s.v x‖ +
      ‖(∑ i, ∑ j, grad4 s.A x i i j • pd j s.v x) + principal (s.A x) s.v x‖ := by
  have hg : grad4 (u s) x = grad4 s.v x := funext fun i => pd_congr i he
  simp only [pay, hg, he.self_of_nhds]
  congr 2
  unfold principal divg
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hf : flux s i j =ᶠ[𝓝 x] (fun y => s.A y i j • pd j s.v y) :=
    (eventually_eventually_nhds.mpr he).mono fun _ he => by simp [flux, pd_congr _ he]
  have ha := h.reg x hx
  have hi := contDiffAt_pi.mp ha i
  rw [pd_congr _ hf, pd_smul _ (CAt.diff1 (contDiffAt_pi.mp hi j))
    ((h.wave x hx).pd j le_rfl).diff1, pd_apply _ (CAt.diff1 hi), pd_apply _ ha.diff1]
  rfl

omit h hk in
private theorem padded {x} (hx : x ∈ s.floor) {τ} (ht : τ ∈ Icc 0 k⁻¹)
    {z} (hz : z ∈ box.set) (hr : s.R ≤ 2) : shift τ x z ∈ pad s k := by
  obtain ⟨hl, hu⟩ := time ht.1 hz x
  have hx' := Cyl.tube_mem.mp hx.2
  obtain ⟨hx₁, hx₂⟩ := hx.1
  obtain ⟨ht, ht'⟩ := ht
  refine ⟨⟨?_, ?_⟩, Cyl.tube_mem.mpr ?_⟩
  · rw [div_eq_mul_inv]; linarith
  · linarith
  · rw [div_eq_mul_inv]
    have hr' := (le_abs_self _).trans (radius ht hz x)
    nlinarith only [hr', ht, ht', hx', hx'.trans hr]

private def clean (s : Scene) (k : ℝ) := smear k⁻¹ ρ (u s)

private theorem clear : s.Clear k (clean s k) := by
  have hk' := inv_pos.mpr hk
  refine ⟨fun x hx => smear_reg hk'.ne' fun z hz => pad_reg h hk _
    (padded hx ⟨hk'.le, le_rfl⟩ hz h.radius.2), ?_, ?_⟩
  · intro x hx
    filter_upwards [(continuous_apply 0).continuousAt.eventually (gt_mem_nhds hx)] with y hy
    change y 0 < _ at hy
    exact (setIntegral_congr_fun box.compact.measurableSet (fun z hz => by
      have ht : ¬ s.a ≤ shift k⁻¹ y z 0 := by linarith only [hy, (time hk'.le hz y).2]
      simp [u, ht])).trans (integral_zero ..)
  · intro hs x hx hr
    have ht : x 0 < s.t+k⁻¹ := by linarith
    have hv : s.R+2*k⁻¹ < (1+4*k⁻¹)*Cyl.rad x := by
      nlinarith only [hr, hk', h.radius.1.trans hr]
    filter_upwards [(continuous_apply 0).continuousAt.eventually (gt_mem_nhds ht),
      (continuous_const.mul Cyl.continuous_rad).continuousAt.eventually (lt_mem_nhds hv)] with y hy hyr
    change y 0 < _ at hy
    change _ < _ * Cyl.rad y at hyr
    refine (setIntegral_congr_fun box.compact.measurableSet ?_).trans (integral_zero ..)
    intro z hz
    have ht : shift k⁻¹ y z 0 ≤ s.t := by linarith only [hy, (time hk'.le hz y).2]
    have hr : s.R < Cyl.rad (shift k⁻¹ y z) := by
      linarith only [hyr, (abs_le.mp (radius hk'.le hz y)).1]
    have he : u s (shift k⁻¹ y z) = 0 := by
      unfold u; split
      · exact hs _ ⟨by assumption, ht⟩ hr
      rfl
    simp [he]

end extension

variable {s : ℋ Scene} {w : ℋ Weight}

private theorem pay_budget (h : Scene.Good K w s) :
    Budget K w (pad s K.val) (pay s) 1 := by
  have hc : Ev (IsCompact (pad s K.val)) := by
    evt []
    exact room_compact ..
  have hp : Ev (ContinuousOn (pay s) (pad s K.val)) := by
    evt [h.input] with h
    have hr := pad_reg h K.pos
    exact (hr.continuousOn.norm.add (grad_cts (hr.lower (by decide))).norm).add
      (divg_cts h K.pos).norm
  have hi : Ev (IsCompact (pad s K.val ∩ s.hall K.val)) :=
    hc.mono fun h => h.inter (room_compact ..)
  suffices hpay : Budget K w (pad s K.val ∩ s.hall K.val) (pay s) 1 by
    refine hpay.extend hc (Ev.all fun h => h.1) ?_ hp
    evt [h.input] with h
    exact fun x hx hn => pay_zero ((cases_u h K.pos hx).resolve_right
      (fun he => hn ⟨hx, he.1⟩))
  refine (h.bound.mono hi (Ev.all fun h => h.2)).test
    (hp.mono fun h => h.mono inter_subset_left) ?_
  intro x hx
  have hor : Ev (u s =ᶠ[𝓝 x] 0 ∨ u s =ᶠ[𝓝 x] s.v) := by
    evt [h.input, hx] with h hx
    exact (cases_u h K.pos hx.1).imp_right And.right
  rcases Ev.or_iff.mp hor with hz|he
  · exact Gauge.Dom.zero.congr (hz.mono fun h => (pay_zero h).symm)
  have hx' := hx.mono fun h => h.2
  have hsum : K.g.Dom (∑ i, ∑ j, grad4 s.A x i i j • pd j s.v x) ‖grad4 s.v x‖ :=
    .sum _ fun i _ => .sum _ fun j _ =>
      smul_dom ((((h.reg _ hx').2.coord i).coord i).coord j)
        ((Gauge.Dom.self_norm (x := grad4 s.v x)).coord j)
  have heq := (h.input.and (hx'.and he)).mono fun h => pay_eq h.1 h.2.1 h.2.2
  unfold Scene.cost bill
  dominance only [heq, hsum]

private theorem floorCompact : Ev (IsCompact s.floor) := by
  evt []
  exact room_compact ..

local notation "B" => Budget K w s.floor

/-! ### Averaging

The extended input cost `pay` stays within the budget under any fixed small shift
(`shifted`). So too after averaging over shifts, or if the integrand is only pointwise
dominated by the shifted `pay` (`avg_shift`).
-/

private theorem shifted (h : Scene.Good K w s) {τ : ℋ ℝ} {z : ℋ (X 4)}
    (ht : Ev (τ ∈ Icc 0 K.val⁻¹)) (hz : Ev (z ∈ box.set)) :
    B (fun x => pay s (shift τ x z)) 1 := by
  refine (pay_budget h).pull (P := fun x => shift τ x z) (Q := back τ z) floorCompact
    (Ev.all fun x _ => (smooth_x _ _ x).continuousAt.continuousWithinAt) ?_ ?_ ?_ ?_ ?_
  · evt [ht, hz, h.input] with ht hz h
    exact fun _ hx => padded hx ht hz h.radius.2
  · exact ht.mono fun ht x _ => back_shift ht.1 x z
  · exact Ev.all fun x _ => back_smooth _ _ _
  · intro x hx
    refine .tuple fun i => .tuple fun j => .of_le ?_
    evt [ht]
    unfold grad4
    rw [back_grad, Real.norm_eq_abs, abs_div, abs_of_pos (zero_lt_one.trans_le (d_one ht.1 _)),
      div_le_iff₀ (zero_lt_one.trans_le (d_one ht.1 _)), abs_one, one_mul]
    split
    · simpa using d_one ht.1 j
    · simpa using zero_le_one.trans (d_one ht.1 j)
  · intro x hx
    have hl : Ev (|w.d| * (3 * K.val⁻¹) ≤ 1) := by dominance only [h.weight]
    refine .of_const (C := Real.exp 1) ?_
    evt [hl, ht, hz]
    unfold Weight.val
    rw [← Real.exp_sub, abs_one, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    obtain ⟨t₁, t₂⟩ := time ht.1 hz x
    have hh : w.d * (shift τ x z 0 - x 0) ≤ 1 := by
      refine (le_abs_self _).trans (le_trans ?_ hl)
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left (abs_le.mpr ?_) (abs_nonneg _)
      constructor <;> linarith only [t₁, t₂, ht.1, ht.2]
    linarith only [hh]

private theorem compact_dom {χ : X 4 → ℝ} (hc : ∀ z, ContinuousAt χ z)
    {z : ℋ (X 4)} (hz : Ev (z ∈ box.set)) :
    K.g.Dom (χ z) 1 := by
  have hc' : ContinuousOn χ box.set := fun z _ => (hc z).continuousWithinAt
  obtain ⟨c, h⟩ := box.compact.exists_bound_of_continuousOn hc'
  exact .of_const (C := c) (hz.mono fun hz => by rw [abs_one, mul_one]; exact h _ hz)

private theorem avg_shift (h : Scene.Good K w s)
    {τ : ℋ ℝ} (ht : Ev (τ ∈ Icc 0 K.val⁻¹))
    {f : ℋ (X 4 → X 4 → E)}
    (hc : Ev (ContinuousOn (Function.uncurry f) (s.floor ×ˢ box.set)))
    (hb : ∀ x z : ℋ (X 4), Ev (x ∈ s.floor) → Ev (z ∈ box.set) →
      K.g.Dom (f x z) ‖pay s (shift τ x z)‖) :
    B (fun x => ∫ z in box.set, f x z) 1 := by
  refine avg floorCompact box.compact hc fun z hz =>
    (shifted h ht hz).test ?_ fun x hx => hb x z hx hz
  evt [hc, hz]
  exact hc.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hx => ⟨hx, hz⟩)

private theorem at_end : Ev (K.val⁻¹ ∈ Icc 0 K.val⁻¹) :=
  Ev.all (right_mem_Icc.mpr (inv_nonneg.mpr K.pos.le))

private theorem shift_cts (s : ℝ) : Continuous (fun p : X 4 × X 4 => shift s p.1 p.2) :=
  (shift_smooth (n := 0)).continuous.comp (continuous_const.prodMk continuous_id)

private theorem smear_bound (h : Scene.Good K w s)
    {f : ℋ (X 4 → E)} {χ : X 4 → ℝ}
    (hc : ∀ z, ContinuousAt χ z)
    (hf : Ev (ContinuousOn f (pad s K.val)))
    (hb : ∀ y : ℋ (X 4), K.g.Dom (f y) ‖pay s y‖) :
    B (smear K.val⁻¹ χ f) 1 := by
  refine avg_shift h at_end ?_
    (fun x z _ hz => smul_dom (compact_dom hc hz) (hb _))
  evt [hf, h.input, at_end (K := K)] with hf h he
  exact ((continuous_iff_continuousAt.mpr hc).comp continuous_snd).continuousOn.smul
    (hf.comp (shift_cts _).continuousOn (fun _ hx => padded hx.1 he hx.2 h.radius.2))

private theorem du_bound (s : ℋ Scene) j (y : ℋ (X 4)) :
    K.g.Dom (pd j (u s) y) ‖pay s y‖ :=
  have h : K.g.Dom (grad4 (u s) y) ‖pay s y‖ := by unfold pay; dominance only
  h.coord j

/-! ### Principal commutator

`divg` is divergence form wave operator on u (cost controlled by the
charge bound). Subtracting its smearing from the principal operator on the
smearing of u, and integrating by parts in z, leaves integrals of `term`. The
differentiated stencil kernel costs k. But where the integrand is active,
y in the stencil lies in the hall; then the coefficient mismatch
`A(y)ᵢⱼ − dᵢ dⱼ A(x)ᵢⱼ` gains 1/k up to subpowers.
-/

private def term (s : Scene) (k : ℝ) (i j : Fin 4) (x z : X 4) : Ten ℝ :=
  let y := shift k⁻¹ x z
  k • (pd i ρ z • flux s i j y -
    (d k⁻¹ i * d k⁻¹ j * s.A x i j) • pd i ρ z • pd j (u s) y)

section commutator
variable {s : Scene} {k : ℝ} (hk : 0 < k) (h : s.Input k)
include hk h

private theorem reach {x} (hx : x ∈ s.floor) {z} (hz : z ∈ box.set) :
    shift k⁻¹ x z ∈ pad s k :=
  padded hx (right_mem_Icc.mpr (inv_nonneg.mpr hk.le)) hz h.radius.2

private theorem term_cts (i j) :
    ContinuousOn (Function.uncurry (term s k i j)) (s.floor ×ˢ box.set) := by
  rintro ⟨x, z⟩ ⟨hx, hz⟩
  apply ContinuousAt.continuousWithinAt
  have hp := reach hk h hx hz
  have hc := (shift_cts k⁻¹).continuousAt (x := (x, z))
  have hu := ((pad_reg h hk _ hp).pd j (l := 1) le_rfl).continuousAt
  have hr := ((cr 1 z).pd i (l := 0) le_rfl).continuousAt.comp
    (continuous_snd.continuousAt (x := (x, z)))
  have ha := h.reg x (s.inclusion hk hx)
  have hij := contDiffAt_pi.mp (contDiffAt_pi.mp ha i) j
  have hf := (flux_reg h hk i j hp).continuousAt.comp_of_eq hc rfl
  exact (continuousAt_const (y := k)).smul ((hr.smul hf).sub
    ((continuousAt_const.mul (hij.continuousAt.comp continuousAt_fst)).smul
      (hr.smul (hu.comp_of_eq hc rfl))))

private theorem princ_eq {x} (hx : x ∈ s.floor) :
    principal (s.A x) (clean s k) x =
      smear k⁻¹ ρ (divg s) x + ∑ i, ∑ j, ∫ z in box.set, term s k i j x z := by
  have hf i j z hz := flux_reg h hk i j (reach hk h hx (z := z) hz)
  have hi i j := int (fun z => (cr 1 z).continuousAt)
    (fun z hz => ((hf i j z hz).pd i (l := 0) le_rfl).continuousAt)
  have he : smear k⁻¹ ρ (divg s) x =
      ∑ i, ∑ j, smear k⁻¹ ρ (pd i (flux s i j)) x := by
    simp only [smear, divg, Finset.smul_sum]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl (fun i _ => integral_finsetSum _ fun j _ => hi i j)
    · exact fun i _ => integrable_finsetSum _ fun j _ => hi i j
  rw [he]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hu z hz := pad_reg h hk _ (reach hk h hx (z := z) hz)
  unfold clean
  rw [hes_smear (inv_ne_zero hk.ne') hu, ibp (inv_ne_zero hk.ne') (hf i j)]
  simp only [smear, term]
  rw [integral_smul, integral_sub, integral_smul]
  · rw [inv_inv, smul_sub, neg_smul, neg_add_eq_sub, sub_right_comm, sub_self, zero_sub,
      smul_smul, smul_smul, ← neg_smul]
    congr 1
    ring
  · exact int (fun z => ((cr 1 z).pd i (l := 0) le_rfl).continuousAt)
      (fun z hz => (hf i j z hz).continuousAt)
  · exact (int (fun z => ((cr 1 z).pd i (l := 0) le_rfl).continuousAt)
      (fun z hz => ((hu z hz).pd j (l := 1) le_rfl).continuousAt)).integrable.smul
        (d k⁻¹ i * d k⁻¹ j * s.A x i j)

end commutator

private theorem lip (h : Scene.Good K w s) {x y : ℋ (X 4)}
    (hx : Ev (x ∈ s.hall K.val)) (hy : Ev (y ∈ s.hall K.val)) :
    K.g.Dom (s.A y - s.A x) ‖y - x‖ := by
  refine (Gauge.dom_segment (s := 1) (fun z hz => ?_)).congr_right (Ev.all (one_mul _))
  have hm : Ev (z ∈ s.hall K.val) := by
    evt [hx, hy, hz]; exact (room_convex ..).segment_subset hx hy hz
  exact ⟨(h.input.and hm).mono fun h => (h.1.reg z h.2).diff1,
    fun i => (h.reg z hm).2.coord i⟩

private theorem jump_dom (h : Scene.Good K w s) {x z : ℋ (X 4)}
    (hx : Ev (x ∈ s.floor)) (hz : Ev (z ∈ box.set)) :
    K.g.Dom (off z + op x) 1 :=
  .of_const (C := 10) (by
    evt [h.input, hx, hz] with h hx hz
    rw [abs_one, mul_one]
    exact jump ((Cyl.tube_mem.mp hx.2).trans h.radius.2) hz)

private theorem dd (K : Scale) (i) :
    K.g.Dom (d K.val⁻¹ i) 1 ∧ K.g.Dom (d K.val⁻¹ i - 1) K.val⁻¹ := by
  by_cases hi : i = 0 <;>
    simp only [d, hi, ite_true, ite_false, add_sub_cancel_left, sub_self] <;>
    constructor <;> dominance

private theorem mismatch (h : Scene.Good K w s) {x z : ℋ (X 4)}
    (hx : Ev (x ∈ s.floor)) (hz : Ev (z ∈ box.set))
    (hy : Ev (shift K.val⁻¹ x z ∈ s.hall K.val)) (i j : Fin 4) :
    K.g.Dom (K.val * (s.A (shift K.val⁻¹ x z) i j -
      d K.val⁻¹ i * d K.val⁻¹ j * s.A x i j)) 1 := by
  have hx' : Ev (x ∈ s.hall K.val) := hx.mono fun hx => s.inclusion K.pos hx
  have hd : K.g.Dom (s.A (shift K.val⁻¹ x z) - s.A x) K.val⁻¹ := by
    refine (lip h hx' hy).trans (.norm ?_)
    simp only [shift_add, add_sub_cancel_left]
    simpa using (Gauge.Dom.refl (a := K.val⁻¹)).smul (jump_dom h hx hz)
  have hm : K.g.Dom (d K.val⁻¹ i * d K.val⁻¹ j - 1) K.val⁻¹ :=
    ((mul_dom (dd K i).1 (dd K j).2).add (dd K i).2).congr (Ev.all (by intro; ring))
  have hsub := ((hd.coord i).coord j).sub
    (mul_dom (((h.reg x hx').1.coord i).coord j) hm)
  refine ((Gauge.Dom.refl.mul (hsub.congr ?_)).congr_right
    (Ev.all (mul_inv_cancel₀ K.pos.ne')))
  evt []
  simp only [Pi.sub_apply]
  ring

private theorem principal_bound (h : Scene.Good K w s) :
    B (fun x => principal (s.A x) (clean s K.val) x) 1 := by
  have h₁ := smear_bound h (fun z => (cr 1 z).continuousAt)
    (h.input.mono fun h => divg_cts h K.pos)
    (fun _ => by unfold pay; dominance only)
  have h₂ i j : B (fun x => ∫ z in box.set, term s K.val i j x z) 1 := by
    refine avg_shift h at_end (h.input.mono fun h => term_cts K.pos h i j) (fun x z hx hz => ?_)
    let y : ℋ (X 4) := shift K.val⁻¹ x z
    have hor : Ev (u s =ᶠ[𝓝 y] 0 ∨ y ∈ s.hall K.val) := by
      evt [h.input, hx, hz] with h hx hz
      exact (cases_u h K.pos (reach K.pos h hx hz)).imp_right And.left
    rcases Ev.or_iff.mp hor with he|hy
    · refine Gauge.Dom.zero.congr ?_
      evt [he]
      unfold y at he
      simp [term, flux, pd_zero he]
    have hr := compact_dom (K := K) (fun z => ((cr 1 z).pd i (l := 0) le_rfl).continuousAt) hz
    refine (smul_dom (mismatch h hx hz hy i j) (smul_dom hr (du_bound s j y))).congr ?_
    evt []
    simp only [term, flux, y, smul_sub, smul_smul]
    rw [← sub_smul]
    congr 1
    ring
  exact (h₁.add (Budget.sum floorCompact (fun i => Budget.sum floorCompact (h₂ i) _) _)).congr
    (h.input.mono fun h x hx => (princ_eq K.pos h hx).symm)

/-! ### Difference: FTC in the stencil scale -/

private def sweep (s : Scene) (k : ℝ) x t z := speed (u s) (t/k) x z

private theorem span {k t : ℝ} (hk : 0 < k) (ht : t ∈ Icc (0 : ℝ) 1) :
    t/k ∈ Icc 0 k⁻¹ := by
  rw [div_eq_mul_inv]
  exact ⟨mul_nonneg ht.1 (by positivity), mul_le_of_le_one_left (by positivity) ht.2⟩

private theorem sweep_cts {s : Scene} {k} (hk : 0 < k) (h : s.Input k) :
    ContinuousOn (fun p => sweep s k p.1.1 p.1.2 p.2)
      ((s.floor ×ˢ Icc 0 1) ×ˢ box.set) := by
  intro p hp
  have hu := pad_reg h hk _ (padded hp.1.1 (span hk hp.1.2) hp.2 h.radius.2)
  have hc : Continuous (fun p : (X 4 × ℝ) × X 4 => shift (p.1.2/k) p.1.1 p.2) :=
    (shift_smooth (n := 0)).continuous.comp
      ((continuous_fst.snd.div_const _).prodMk (continuous_fst.fst.prodMk continuous_snd))
  apply ContinuousAt.continuousWithinAt
  refine ((cr 1 _).continuousAt.comp continuousAt_snd).smul
    (((hu.fderiv_c (l := 1) le_rfl).continuousAt.comp_of_eq hc.continuousAt rfl).clm_apply ?_)
  refine (continuous_pi (fun i => ?_)).continuousAt
  unfold off op
  by_cases hi : i = 0 <;> simp only [Pi.add_apply, hi, ite_true, ite_false] <;> fun_prop

private theorem traverse {k : ℝ} (hk : 0 < k) [CompleteSpace E] {F G : ℝ → E}
    (hc : ContinuousOn G (Icc 0 1))
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt F (G t) (t/k)) :
    ∫ t in Icc (0 : ℝ) 1, G t = k • (F (1/k) - F (0/k)) := by
  have h (t) (ht : t ∈ uIcc (0 : ℝ) 1) : HasDerivAt (fun t => k • F (t/k)) (G t) t := by
    rw [uIcc_of_le zero_le_one] at ht
    have g := (hasDerivAt_id' t).div_const k
    simpa only [Function.comp_def, smul_smul, one_div, mul_inv_cancel₀ hk.ne', one_smul]
      using! ((hd t ht).scomp t g).const_smul k
  rw [← uIcc_of_le zero_le_one] at hc
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt h hc.intervalIntegrable, smul_sub]

private theorem diff_bound (h : Scene.Good K w s) :
    B (fun x => K.val • (clean s K.val x - s.v x)) 1 := by
  have hc : Ev (ContinuousOn (Function.uncurry (fun x t => ∫ z in box.set, sweep s K.val x t z))
      (s.floor ×ˢ Icc 0 1)) := h.input.mono fun h =>
    avg_cts ((room_compact ..).prod isCompact_Icc) box.compact (sweep_cts K.pos h)
  refine (avg floorCompact isCompact_Icc hc (fun t ht => avg_shift h (ht.mono (span K.pos))
    ?_ ?_)).congr ?_
  · evt [h.input, ht] with h ht
    let f (p : X 4 × X 4) : (X 4 × ℝ) × X 4 := ((p.1, t), p.2)
    have hj := (sweep_cts K.pos h).comp (s := s.floor ×ˢ box.set) (f := f)
      ((continuousOn_fst.prodMk continuousOn_const).prodMk continuousOn_snd)
      (fun _ hx => ⟨⟨hx.1, ht⟩, hx.2⟩)
    unfold Function.uncurry
    simpa only [Function.comp_def, f] using hj
  · intro x z hx hz
    unfold sweep speed
    simp only [fderiv_eq_sum]
    exact smul_dom (compact_dom (fun z => (cr 1 z).continuousAt) hz)
      (.sum _ fun i _ => smul_dom ((jump_dom h hx hz).coord i) (du_bound s i _))
  · evt [hc, h.input] with hc h
    intro x hx
    calc
      _ = K.val • (smear (1/K.val) ρ (u s) x - smear (0/K.val) ρ (u s) x) := by
        refine traverse (F := fun t => smear t ρ (u s) x) K.pos ?_ ?_
        · exact hc.comp (f := fun t => (x, t)) (continuousOn_const.prodMk continuousOn_id)
            (fun t ht => ⟨hx, ht⟩)
        · exact fun t ht => smear_deriv fun z hz =>
            (pad_reg h K.pos _ (padded hx (span K.pos ht) hz h.radius.2)).lower (by decide)
      _ = _ := by
        have e : smear 0 ρ (u s) x = s.v x := by
          simp [smear, shift_add, integral_smul_const, mass, show u s x = s.v x from ite_eq_left hx.1.1]
        rw [zero_div, one_div, e]; rfl

theorem mollify (h : Scene.Good K w s) :
    ∃ m : ℋ TenF, Ev (s.Clear K.val m) ∧ B (s.fee K.val m) 1 := by
  refine ⟨clean s K.val, h.input.mono fun h => clear h K.pos, ?_⟩
  have hu := h.input.mono fun h => pad_reg h K.pos
  have hl : Ev (∀ x ∈ s.floor, ∀ z ∈ box.set, CAt 2 (u s) (shift K.val⁻¹ x z)) :=
    h.input.mono fun h x hx _ hz => pad_reg h K.pos _ (reach K.pos h hx hz)
  have cr' z := (cr 1 z).continuousAt
  have hv : B (clean s K.val) 1 :=
    smear_bound h cr' (hu.mono fun h => h.continuousOn) (fun _ => by unfold pay; dominance only)
  have hd (j) {χ} (hc : ∀ z, ContinuousAt χ z) :
      B (smear K.val⁻¹ χ (pd j (u s))) 1 :=
    smear_bound h hc (hu.mono fun h => (h.pd j (l := 1) le_rfl).continuousOn) (du_bound s j)
  have hg : B (grad4 (clean s K.val)) 1 := by
    refine Budget.pi floorCompact fun i =>
      (((hd i cr').smul (d K.val⁻¹ i)).trans (by simpa using (dd K i).1)).congr ?_
    evt [hl]
    exact fun x hx => (pd_smear (fun z hz => (hl x hx z hz).lower (by decide)) i).symm
  have hh : B (hes4 (clean s K.val)) K.val := by
    refine Budget.pi floorCompact fun i => Budget.pi floorCompact fun j => ?_
    have hs := (hd j (fun z => ((cr 1 z).pd i (l := 0) le_rfl).continuousAt)).smul
      (-K.val⁻¹⁻¹ * d K.val⁻¹ i * d K.val⁻¹ j)
    refine (hs.trans (by dominance only [(dd K i).1, (dd K j).1])).congr ?_
    evt [hl]
    exact fun x hx => (hes_smear (inv_ne_zero K.pos.ne') (hl x hx) i j).symm
  have hp := ((hv.norm.add hg.norm).add (principal_bound h).norm).add
    ((hh.norm.mul K.val⁻¹).trans (by dominance only))
  refine (hp.add (diff_bound h).norm).congr ?_
  evt []
  intro x _
  beta_reduce
  rw [norm_smul, Real.norm_of_nonneg K.pos.le]
  rfl

end Smooth

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Train.Proof
