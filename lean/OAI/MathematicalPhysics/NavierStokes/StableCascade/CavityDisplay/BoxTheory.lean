module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CavityDisplay.AndVelocityEstimates
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Space
public import OAI.Analysis.PotentialTheory.BiotSavart.Newton
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
import OAI.Analysis.PotentialTheory.BiotSavart.Riesz
import OAI.Analysis.IncompressibleFlow.Vorticity.Equations
import OAI.Analysis.Fourier.RectangularTorus.Periodize
import OAI.Analysis.AsymptoticField.ValuationHistory.HistorySpaces
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# The deleted-core proxy as a smoothing operator

First the spatial estimates. We estimate all orders of the velocity jet
from vorticity sup by putting derivatives entirely on the kernel; the
core deletion removes the singularity. Since the deletion occurs on the
potential itself, output is solenoidal.

Then lift to a continuous operator from bounded continuous periodic
inputs to Gevrey velocity space. So can feed càdlàg vorticity signals,
such as clipped solutions; see `signal_Ico` and `signal_right`.

For extension from arbitrary bounded continuous fields
with local agreement see `BoxTheory.extend`.
-/

open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.NormEstimates OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.CavityDisplay

open Set Filter Topology Metric _root_.MeasureTheory
open scoped FastVector FastNormed ContDiff BoundedContinuousFunction

/-- Universal constant for the Gevrey estimate on `box`. -/
public def boxC : ℝ := max (4 * newtonC) (2 * newtonC * shellC 3)

namespace BoxTheory

section

variable [KernelTheory]

public theorem one_le_boxC : 1 ≤ boxC :=
  le_trans (by linarith [newtonKernel_bound.one_le]) (le_max_left _ _)

public theorem boxC_pos : 0 < boxC := zero_lt_one.trans_le one_le_boxC

variable {𝕜 : Type} [RCLike 𝕜] {L r : ℝ} {f g : R3 → V 3 𝕜}

/-! ### Gevrey velocity estimate -/

theorem box_conv (hr : 0 < r) (hL : 0 < L) (hf : Continuous f) :
    box L r f = kconv (kernelTail bsKernel L r) f := by
  rw [box, biotSavart_eq_conv, biotSavart_eq_conv,
    (bsKernel_bound (𝕜 := 𝕜)).split_conv zero_lt_one hf (.inl hL) hr, add_sub_cancel_left]

/-- All-order derivative estimate using only a sup estimate for vorticity. -/
public theorem jet_box (hr : 0 < r) (hrL : r ≤ L)
    (hf : Continuous f) {x A} (hA : ∀ y ∈ closedBall x (3 * L / 8), ‖f y‖ ≤ A) (k) :
    JetBoundAt k 2 (r / boxC) (box L r f) x (boxC * L * A) := by
  have hL := hr.trans_le hrL
  have hA₀ := (norm_nonneg _).trans (hA x (mem_closedBall_self (by positivity)))
  rw [box_conv hr hL hf]
  have hd : 0 < 3 * L / 8 := by positivity
  refine (((bsKernel_bound (𝕜 := 𝕜)).jetNorm_tail_one hf hd (.inl ⟨hL, le_rfl⟩)
    hr (.inr hrL) hA k).shrink (div_le_div_of_nonneg_left hr.le
      (mul_pos (by norm_num) newtonC_pos) (le_max_left ..))).weaken ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (le_max_right ..) (by linarith) hd.le boxC_pos.le) hA₀

public theorem bc_box (hr : 0 < r) (hrL : r ≤ L)
    (hf : Continuous f) {A} (hA : ∀ x, ‖f x‖ ≤ A) (k) :
    JetBoundOn k 1 1 (box L r f) univ
      (SolX.fee k (r / boxC) * (boxC * L * A)) :=
  fun _ _ => SolX.fee_jet (div_pos hr boxC_pos)
    (jet_box hr hrL hf (fun _ _ => hA _) k)

/-! ### Further spatial properties -/

public theorem divg_box (hr : 0 < r) (hrL : r ≤ L) (hf : Continuous f) :
    coordDivergence (box L r f) = 0 := by
  have hL := hr.trans_le hrL
  have d {a} (ha : 0 < a) : Differentiable ℝ (newtonianPotential a f) :=
    (contDiff_newtonianPotential (k := 0) (by simpa) (.inl ha)).differentiable (by simp)
  have e : curl (newtonianPotential L f - newtonianPotential r f) = box L r f := by
    rw [box, ← curl_newtonianPotential hf (.inl hL), ← curl_newtonianPotential hf (.inl hr)]
    exact funext fun x => curl_op.sub_pi (d hL x) (d hr x)
  have h : ContDiff ℝ ∞ (newtonianPotential L f - newtonianPotential r f) := by
    rw [newtonianPotential_eq_conv, newtonianPotential_eq_conv,
      (newtonCLM_bound _).split_conv (by norm_num) hf (.inl hL) hr, add_sub_cancel_left]
    exact ((newtonCLM_bound _).fderiv_tail_conv hf (.inl hL) hr).1
  rw [← e]
  exact funext fun x => coordDivergence_curl (h.of_le (by decide)).contDiffAt

omit [KernelTheory] in
public theorem per_box {P} (hf : IsPer P f) (L r) : IsPer P (box L r f) := by
  intro i x
  have h : (fun y => f (P • unitVec i + y)) = f :=
    funext fun y => by rw [add_comm]; exact hf i y
  rw [box, Pi.sub_apply, Pi.sub_apply, add_comm x,
    ← chamber_biotSavart_shift, ← chamber_biotSavart_shift, h]

omit [KernelTheory] in
public theorem box_zero (L r) : box (𝕜 := 𝕜) L r 0 =
    0 := by rw [box, biotSavart_zero, biotSavart_zero, sub_self]

public theorem box_add (hr : 0 < r) (hL : 0 < L) (hf : Continuous f) (hg : Continuous g) :
    box L r (f + g) = box L r f + box L r g := by
  rw [box, box, box, biotSavart_add hf hg (.inl hL), biotSavart_add hf hg (.inl hr), add_sub_add_comm]

public theorem box_sub (hr : 0 < r) (hL : 0 < L) (hf : Continuous f) (hg : Continuous g) :
    box L r (f - g) = box L r f - box L r g := by
  rw [box, box, box, biotSavart_sub hf hg (.inl hL), biotSavart_sub hf hg (.inl hr), sub_sub_sub_comm]

omit [KernelTheory] in
public theorem box_smul (L r) (c : 𝕜) (f : R3 → V 3 𝕜) : box L r (c • f) = c • box L r f := by
  rw [box, box, biotSavart_smul, biotSavart_smul, smul_sub]

omit [KernelTheory] in
theorem re_kernel (a : ℝ) (x) (v : V 3 𝕜) :
    bsKernel a x (reVec 𝕜 v) = reVec 𝕜 (bsKernel a x v) := by
  ext i
  fin_cases i <;> simp [bsKernel, cross, RCLike.mul_re]

public theorem box_re (hr : 0 < r) (hL : 0 < L) (hf : Continuous f) (x) :
    box L r (fun y => reVec 𝕜 (f y)) x = reVec 𝕜 (box L r f x) := by
  have h {a} (ha : 0 < a) : biotSavart a (fun y => reVec 𝕜 (f y)) x = reVec 𝕜 (biotSavart a f x) := by
    rw [biotSavart_eq_conv, biotSavart_eq_conv, kconv, kconv, ← (reVec 𝕜).integral_comp_comm
      ((bsKernel_bound (𝕜 := 𝕜)).conv_int zero_lt_one hf (.inl ha) x)]
    simp only [re_kernel]
  rw [box, box, Pi.sub_apply, Pi.sub_apply, h hL, h hr, map_sub]

public theorem box_eq_bs (hr : 0 < r) {x}
    (h : Function.support f ⊆ closedBall x (L / 4))
    (h' : ∀ y ∈ Function.support f, r ≤ dist x y) :
    box L r f x = biotSavart 0 f x := by
  have e := biotSavart_vanish hr (x := x) (f := f) fun y hy =>
    by_contra fun hn => (h' y hn).not_gt
      ((dist_comm ..).trans_le (mem_closedBall.mp hy) |>.trans_lt (by linarith))
  rw [box, Pi.sub_apply, biotSavart_near h, e, sub_zero]

end

end BoxTheory

/-! ## Tape input: càdlàg vorticities -/

section

variable {𝕜 : Type} [RCLike 𝕜] {L : ℝ}

def sources (L : ℝ) (𝕜 : Type) [RCLike 𝕜] : Submodule ℝ (R3 →ᵇ V 3 𝕜) where
  carrier := {f | IsPer L ⇑f}
  zero_mem' := IsPer.zero (L := L)
  add_mem' := fun hf hg => IsPer.add hf hg
  smul_mem' := fun c f hf => (show IsPer L ⇑f from hf).comp (c • ·)

/-- A càdlàg signal (limits also at infinity) in bounded continuous
periodic vorticities; enough for resolving `rack` and `shelf`. -/
public def Signal (L : ℝ) (w : ℝ → R3 → V 3 𝕜) : Prop :=
  ∃ f : Cad (sources L 𝕜), ∀ t, ⇑(f t).val = w t

public theorem Signal.continuous {w : ℝ → R3 → V 3 𝕜} (hw : Signal L w) (t) :
    Continuous (w t) :=
  let ⟨f, h⟩ := hw
  h t ▸ (f t).val.continuous

end

namespace BoxTheory

variable {L : ℝ}

section

variable {a b : ℝ}

variable {𝕜 : Type} [RCLike 𝕜] {k : ℕ∞ω} {w : ℝ → R3 → V 3 𝕜}

def continuousField (hL : 0 < L) {f : R3 → V 3 𝕜} (hf : SpatiallyPeriodic k L f) : sources L 𝕜 :=
  ⟨.ofNormedAddCommGroup f hf.continuous _
    ((hf.of_le (by simp)).norm_le (k := 0) hL), hf.per⟩

lemma tendsto_field (hL : 0 < L) (hw : ∀ t, SpatiallyPeriodic k L (w t))
    {g} (hg : SpatiallyPeriodic k L g) {l : Filter ℝ}
    (h : Tendsto (fun s => bcNorm 0 (w s - g)) l (𝓝 0)) :
    Tendsto (fun s => continuousField hL (hw s)) l (𝓝 (continuousField hL hg)) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
    (fun s => BoundedContinuousFunction.norm_le_of_nonempty.mpr
      ((((hw s).sub hg).of_le (by simp)).norm_le (k := 0) hL)) h)

/-- Clip a regulated solution to the segment. -/
public theorem signal_right (hL : 0 < L) (hw : CxRPer k L w (Icc a b))
    (hl : ∀ t ∈ Ioc a b, ∃ g, SpatiallyPeriodic k L g ∧
      Tendsto (fun s => bcNorm 0 (w s - g)) (𝓝[<] t) (𝓝 0)) :
    Signal L ((Ico a b).indicator w) := by
  have hp t : SpatiallyPeriodic k L ((Ico a b).indicator w t) := by
    by_cases h : t ∈ Ico a b
    · rw [indicator_of_mem h]; exact hw.slice t (Ico_subset_Icc_self h)
    · rw [indicator_of_notMem h]; exact SpatiallyPeriodic.zero
  let f t := continuousField hL (hp t)
  have cad : IsCad f := by
    refine IsCad.clip (x := 0) (a := a) (b := b) ?_ ?_ ?_
    · exact fun _ ht => Subtype.ext (DFunLike.coe_injective (indicator_of_notMem ht w))
    · intro t h e
      apply tendsto_field
      refine ((hw.tendsto 0 (by simp) t (Ico_subset_Icc_self h)).mono_left
        (nhdsWithin_le_of_mem (inter_mem (mem_of_superset e Ico_subset_Icc_self)
          self_mem_nhdsWithin))).congr' ?_
      filter_upwards [e] with s hs
      rw [indicator_of_mem hs, indicator_of_mem h]
    · intro t h e
      obtain ⟨g, hg, lim⟩ := hl t h
      refine ⟨_, tendsto_field hL hp hg (lim.congr' ?_)⟩
      filter_upwards [e] with s hs
      rw [indicator_of_mem hs]
  exact ⟨Cad.mk _ cad, fun _ => rfl⟩

/-- Clip a continuous solution to the segment. -/
public theorem signal_Ico (hL : 0 < L) (hw : CxPer k L w (Icc a b)) :
    Signal L ((Ico a b).indicator w) := by
  apply signal_right hL (hw.cxRPer hL isCompact_Icc)
  intro t ht
  have h := Ioc_subset_Icc_self ht
  refine ⟨_, hw.slice t h,
    ((hw.of_le (by simp)).tendsto hL t h).mono_left (nhdsWithin_le_of_mem ?_)⟩
  exact mem_of_superset (Ico_mem_nhdsLT ht.1) (fun _ hs => ⟨hs.1, hs.2.le.trans ht.2⟩)

public theorem signal_re (hw : Signal L w) :
    Signal L (fun t x => reVec 𝕜 (w t x)) := by
  obtain ⟨f, he⟩ := hw
  let P (x : sources L 𝕜) : sources L ℝ :=
    ⟨(reVec 𝕜).compLeftContinuousBounded R3 x.val,
      (show IsPer L ⇑x.val from x.property).comp (reVec 𝕜)⟩
  have hp : Continuous P :=
    (((reVec 𝕜).compLeftContinuousBounded R3).continuous.comp continuous_subtype_val).subtype_mk _
  exact ⟨Cad.map P hp f, fun t => funext fun x =>
    congrArg (reVec 𝕜) (congrFun (he t) x)⟩

end

/-! ## Lifting on periodic sources -/

variable {r d : ℝ}

section Tape
variable [KernelTheory]
variable (hd : 0 < d) (hr : boxC * d ≤ r) (hrL : r ≤ L)
include hd hr hrL

/-- Velocity operator valued in periodic Gevrey fields. -/
lemma operator {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → R3 → R3) (hp : ∀ x, IsPer L (f x)) (hc : ∀ x, Continuous (f x))
    (ha : ∀ x y, ‖f x y‖ ≤ ‖x‖) (hs : ∀ x y, f (x + y) = f x + f y)
    (hm : ∀ (c : ℝ) x, f (c • x) = c • f x) :
    ∃ T : E →L[ℝ] SolG d L, ‖T‖ ≤ boxC * L ∧ ∀ x, ⇑(T x) = box L r (f x) := by
  have hr' := (mul_pos boxC_pos hd).trans_le hr
  have hL := hr'.trans_le hrL
  have jet x k : JetBoundOn k 2 d (box L r (f x)) univ (boxC * L * ‖x‖) :=
    fun _ _ => (jet_box hr' hrL (hc x)
      (fun y _ => ha x y) k).shrink ((le_div_iff₀' boxC_pos).mpr hr)
  let T : E →ₗ[ℝ] SolG d L :=
    { toFun := fun x => SolX.ofGev _ hd (per_box (hp x) L r) (jet x)
        (congrFun (divg_box hr' hrL (hc x)))
      map_add' := fun x y => DFunLike.coe_injective
        ((congrArg _ (hs x y)).trans (box_add hr' hL (hc x) (hc y)))
      map_smul' := fun c x => DFunLike.coe_injective
        ((congrArg _ (hm c x)).trans (box_smul L r c _)) }
  exact ⟨_, T.mkContinuous_norm_le (mul_pos boxC_pos hL).le
    (fun x => SolX.norm_gev_le_iff.mpr (jet x)), fun _ => rfl⟩

public lemma rack_eq {w} (hw : Signal L w) :
    ∀ t, ⇑(rack L r d w t) = box L r (w t) := by
  obtain ⟨f, hf⟩ := hw
  obtain ⟨T, _, ht⟩ := operator hd hr hrL (fun x : sources L ℝ => x.val)
    (fun x => x.property) (fun x => x.val.continuous)
    (fun x => x.val.norm_coe_le_norm) (fun _ _ => rfl) (fun _ _ => rfl)
  unfold rack
  refine Classical.epsilon_spec (p := fun F : Cad (SolG d L) =>
    ∀ t, ⇑(F t) = box L r (w t)) ⟨Cad.map T T.continuous f, fun t => ?_⟩
  rw [Cad.map_apply, ht, hf]

public lemma norm_rack {w} (hw : Signal L w)
    {A} (hA : ∀ t x, ‖w t x‖ ≤ A) :
    ‖rack L r d w‖ ≤ boxC * L * A := by
  refine Cad.norm_le fun t => SolX.norm_gev_le_iff.mpr fun k => ?_
  rw [rack_eq hd hr hrL hw]
  exact fun _ _ => (jet_box ((mul_pos boxC_pos hd).trans_le hr) hrL
    (hw.continuous t) (fun y _ => hA t y) k).shrink ((le_div_iff₀' boxC_pos).mpr hr)

end Tape

section Shelf
variable [KernelTheory] (hr : 0 < r) (hrL : r ≤ L) {w : ℝ → R3 → R3}
include hr hrL

public lemma shelf_eq (hw : Signal L w) (m) :
    ∀ t, ⇑(shelf L r m w t) = box L r (w t) := by
  unfold shelf
  refine Classical.epsilon_spec (p := fun F : SmTime m L =>
    ∀ t, ⇑(F t) = box L r (w t))
    ⟨SmTime.ofGev (div_pos hr boxC_pos) m (rack L r _ w), fun t => ?_⟩
  rw [SmTime.ofGev_apply, SolX.coe_toSol]
  exact rack_eq (div_pos hr boxC_pos) ((le_div_iff₀' boxC_pos).mp le_rfl) hrL hw t

public lemma print_Ico {a b k} (hw : CxPer k L w (Icc a b)) (m) :
    ∃ F : SmTime m L, (∀ t ∈ Ico a b, ⇑(F t) = box L r (w t)) ∧ (∀ t, t ∉ Ico a b → F t = 0) := by
  have e := shelf_eq hr hrL (signal_Ico (hr.trans_le hrL) hw) m
  refine ⟨_, fun t ht => (e t).trans ?_, fun t ht => DFunLike.coe_injective ?_⟩
  · rw [indicator_of_mem ht]
  · rw [e, indicator_of_notMem ht, box_zero]
    rfl

end Shelf

/-! ## Local extension -/

/-- Continuous periodic folding, identical in the central ball.
Precompose vorticity with this fold before taking the deleted kernel. -/
lemma fold (hL : 0 < L) :
    ∃ p : R3 → R3, Continuous p ∧ IsPer L p ∧
      ∀ x, ‖x‖ ≤ 2 * L / 5 → p x = x := by
  let b : ContDiffBump (0 : R3) :=
    ⟨2 * L / 5, 9 * L / 20, by positivity, by linarith⟩
  let g (x : R3) := b x • x
  have hc : ContDiff ℝ ∞ g := b.contDiff.smul contDiff_id
  have hs : Function.support g ⊆ closedBall 0 (9 * L / 20) := by
    refine (Function.support_smul_subset_left b id).trans ?_
    rw [b.support_eq]; exact ball_subset_closedBall
  refine ⟨periodize L g, (contDiff_periodize hL (by linarith) hs hc).continuous,
    isPer_periodize L g, fun x hx => ?_⟩
  rw [periodize_of_norm hL hs (by linarith : ‖x‖ < _)]
  dsimp only [g]
  rw [b.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hx), one_smul]

/-- Extension on all bounded continuous fields (even nonperiodic), agreeing
with the proxy in the central ball (hence with free-space velocity under the
support and clearance hypotheses of `box_eq_bs`). -/
public theorem extend [KernelTheory] (hd : 0 < d) (hr : boxC * d ≤ r) (hrL : r ≤ L) :
    ∃ T : (R3 →ᵇ R3) →L[ℝ] SolG d L, ‖T‖ ≤ boxC * L ∧
      ∀ f x, ‖x‖ ≤ L / 100 → T f x = box L r f x := by
  have hr' := (mul_pos boxC_pos hd).trans_le hr
  have hL := hr'.trans_le hrL
  obtain ⟨p, hp, hper, hid⟩ := fold hL
  obtain ⟨T, hT, he⟩ := operator hd hr hrL (fun f : (R3 →ᵇ R3) => f ∘ p)
    (fun _ => hper.comp _) (fun f => f.continuous.comp hp)
    (fun f _ => f.norm_coe_le_norm _) (fun _ _ => rfl) (fun _ _ => rfl)
  refine ⟨T, hT, fun f x hx => ?_⟩
  have heq : EqOn (f ∘ p) f (closedBall x (3 * L / 8)) := by
    intro y hy
    rw [Function.comp_apply, hid]
    linarith [mem_closedBall.mp hy, norm_sub_norm_le y x, dist_eq_norm y x]
  rw [he, box, box, Pi.sub_apply, Pi.sub_apply, biotSavart_congr hL heq,
    biotSavart_congr hr' (heq.mono (closedBall_subset_closedBall (by linarith)))]

end BoxTheory

end StableCascade.CavityDisplay

end

end OAI.MathematicalPhysics.NavierStokes
