module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Route.Engine
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFirstZero
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobMassDiff

/-!
# Characteristic approximation on the brightness bundle

[V] C1.4 packed transport, in the abstract setting of `Rig`. Here "smooth" is on the punctured space.

`approximation`: make smooth approximate solutions with exact launch.
First solve exactly in a collar of launch. Split the remaining source into
its two wings and use (for each) the Duhamel integral, cut off at finite
time. Residual: homogeneous evolution of those wings, arbitrarily small
by outgoing energy decay (`Engine`).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Route

set_option autoImplicit false

open scoped Accelerate FastCLM

open Filter Topology Function

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {k j : ℕ} {a : Rig E} {y : Y} {t : ℝ}

section algebra

variable {f g : Y → E}

theorem Band.sub (h : Band k f) (h' : Band k g) : Band k (f-g) :=
  ⟨⟨by simp [h.zero, h'.zero], fun _ p => (h.reg _ p).sub (h'.reg _ p),
    fun _ => by rw [Pi.sub_apply, h.per, h'.per]; rfl⟩, fun y p => by simp [h.off y p, h'.off y p]⟩

theorem op_sub (h : Band k f) (h' : Band k g) : a.P (f-g) = a.P f - a.P g := by
  ext y
  by_cases e : y = 0
  · simp [Rig.P, e, h.zero, h'.zero]
  simp only [Rig.P, grad, fderiv_sub (h.diff e) (h'.diff e), smul_sub,
    sub_apply, Pi.sub_apply, map_sub]
  abel

end algebra

/-- Smooth periodic launch data supported on the strip. -/
structure Spot (k : ℕ) (f : Z₀ → E) : Prop extends Fine k f where
  off : ∀ x, X.cons 0 x ∉ strip → f x = 0

open Classical in
/-- Propagator with generator `Rig.P`: positive t means pull back the
field from the future. -/
def Rig.send (a : Rig E) (f : Y → E) (t : ℝ) (y : Y) :=
  if y ∈ Ω then a.M (-t) (a.F t y) (f (a.F t y)) else 0

/-- Duhamel integral. Key identity: `Law.album_op`. -/
def Rig.album (a : Rig E) (f : Y → E) (t : ℝ) (y : Y) :=
  ∫ s in (0:ℝ)..t, a.send f s y

theorem not_origin : 0 ∉ Ω := fun h => neHere h rfl

namespace Law

variable (h : Law k a)
include h

theorem send_twice (f) (hy : y ∈ Ω) (s t) :
    a.M (-s) (a.F s y) (a.send f t (a.F s y)) = a.send f (t+s) y := by
  have e : a.F (-t) (a.F (t+s) y) = a.F s y := by
    rw [← h.addF hy, neg_add_cancel_left]
  rw [Rig.send, ite_eq_left (h.inF hy s), Rig.send, ite_eq_left hy, neg_add_rev, h.addM (h.inF hy _), e,
    h.addF hy, ContinuousLinearMap.comp_apply]

theorem readout {f} (hy : y ∈ Ω) (hf : Band k f) :
    HasDerivAt (fun s => a.send f s y) (a.P f y) 0 := by
  have c : Joint (fun _ => f) 0 y :=
    (hf.reg y (neHere hy)).comp (0, y) contDiffAt_snd
  have d := Storage.pull_d h hy c (-1)
  unfold Storage.pulled at d
  simpa [Rig.send, hy, dt] using d

theorem send_reg {f} (hy : y ∈ Ω) (hf : CAt ⊤ f (a.F t y)) : Joint (a.send f) t y := by
  have d := h.jointF hy t
  refine ((h.jointM (h.inF hy t) (-t) |>.comp (f := fun z => (-z.1, uncurry a.F z)) (t, y)
    (contDiffAt_fst.neg.prodMk d)).clm_apply
      (hf.comp (f := uncurry a.F) _ d)).congr_of_eventuallyEq ?_
  filter_upwards [continuous_snd.continuousAt.eventually (nhds_here hy)] with z p
  change a.send f z.1 z.2 = _
  rw [Rig.send, ite_eq_left p]
  rfl

theorem send_per {f : Y → E} (hf : DSS.Per k f) t : DSS.Per k (a.send f t) := by
  intro y
  dsimp only [Rig.send]
  rw [there]
  split
  next p => rw [h.perF p, hf, h.perM (h.inF p t)]
  rfl

variable {f : Y → E} (hf : Band k f)
include hf

theorem send_play : Play k (a.send f) := by
  refine play_of_shell ?_ ?_ (h.send_per hf.per) (fun t y hy => ?_)
  · simp [Rig.send, not_origin]
  · intro t y p
    unfold Rig.send
    split
    next hy => rw [hf.off _ (mt (h.stripF hy t).mp p), map_zero]
    rfl
  · exact h.send_reg hy (hf.reg _ (neHere (h.inF hy t)))

omit hf in
theorem send_zero (hy : y ∈ Ω) : a.send f 0 y = f y := by
  simp [Rig.send, hy, h.zeroF hy, h.zeroM hy]

theorem send_deriv (y : Y) (t) :
    HasDerivAt (fun s => a.send f s y) (a.P (a.send f t) y) t := by
  by_cases p : y ∈ Ω
  · have d := h.readout p ((h.send_play hf).band t)
    have e : (fun s => a.send (a.send f t) s y) = fun s => a.send f (t+s) y := by
      ext s
      rw [Rig.send, ite_eq_left p, h.send_twice f p]
    rw [e] at d
    simpa [comp_def] using d.scomp_of_eq t ((hasDerivAt_id' t).sub_const t) (sub_self t).symm
  rw [(h.op ((h.send_play hf).band _)).elsewhere p]
  simp only [Rig.send, ite_eq_right p]
  exact hasDerivAt_const _ _

variable [CompleteSpace E]

theorem album_play : Play k (a.album f) := by
  have s := h.send_play hf
  apply play_of_shell
  · intro t; simp [Rig.album, (s.band _).zero]
  · intro t y p; simp [Rig.album, (s.band _).off y p]
  · intro t y; simp [Rig.album, (s.band _).per y]
  · intro t y hy
    have ny := neHere hy
    have e : uncurry (a.album f) = fun z => z.1 • ∫ r in (0:ℝ)..1, a.send f (z.1 * r) z.2 := by
      ext ⟨s, x⟩
      symm
      simpa [Rig.album] using intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
        (fun r => a.send f r x) s
    rw [Joint, e]
    refine contDiffAt_fst.smul (cAt_intervalIntegral fun r _ => ?_)
    exact (s.joint (t*r) y ny).comp (f := fun z => (z.1.1*z.2, z.1.2)) ((t, y), r) (by fun_prop)

omit [CompleteSpace E] in
theorem continuous_send (y : Y) : Continuous fun t => a.send f t y :=
  continuous_iff_continuousAt.2 fun t => (h.send_deriv hf y t).continuousAt

theorem album_deriv (y : Y) t :
    HasDerivAt (fun s => a.album f s y) (a.send f t y) t :=
  ((h.continuous_send hf y).integral_hasStrictDerivAt 0 t).hasDerivAt

theorem album_shift (hy : y ∈ Ω) s t :
    a.M (-s) (a.F s y) (a.album f t (a.F s y)) = a.album f (t+s) y - a.album f s y := by
  have i := h.continuous_send hf y
  unfold Rig.album
  rw [intervalIntegral.integral_interval_sub_left
      (i.intervalIntegrable _ _) (i.intervalIntegrable _ _),
    ← ContinuousLinearMap.intervalIntegral_comp_comm _
      ((h.continuous_send hf _).intervalIntegrable _ _)]
  simp only [h.send_twice f hy]
  simpa using intervalIntegral.integral_comp_add_right (a := 0) (b := t) (fun t => a.send f t y) s

theorem album_op t : a.P (a.album f t) = a.send f t - f := by
  ext y
  by_cases p : y ∈ Ω
  · have d := h.readout p ((h.album_play hf).band t)
    simp only [Rig.send, ite_eq_left p, h.album_shift hf p] at d
    simpa [h.send_zero p] using d.unique (((h.album_deriv hf y (t+0)).comp_const_add t 0).sub
      (h.album_deriv hf y 0))
  simp [(h.op ((h.album_play hf).band _)).elsewhere p,
    ((h.send_play hf).band _).elsewhere p, hf.elsewhere p]

end Law

/-! ## Solving in a collar -/

abbrev Rig.clock (a : Rig E) (y : Y) t := a.F t y 0

open Classical in
/-- Time to hit launch slice, if ever; else 4 (cutoff zero). -/
def Rig.hit (a : Rig E) (y : Y) :=
  if e : ∃ t, a.clock y t = 0 then e.choose else 4

namespace Law

variable (h : Law k a) (hy : y ∈ Ω)
include h hy

theorem clock_reg t : CAt ⊤ (uncurry a.clock) (y, t) := by
  have d := (h.jointF hy t).comp (f := fun z => (z.2, z.1)) (y, t) (by fun_prop)
  exact contDiffAt_pi.mp d 0

theorem clock_pos t : 0 < deriv (a.clock y) t := by
  have d := (h.derivF (h.inF hy t)).scomp_of_eq t ((hasDerivAt_id' t).sub_const t) (by simp)
  simp only [comp_def, ← h.addF hy, sub_add_cancel, one_smul] at d
  unfold Rig.clock; rw [(hasDerivAt_pi.mp d 0).deriv]
  have n := neHere (h.inF hy t)
  exact mul_pos (len_pos.mpr n) (lt_of_lt_of_le (by norm_num) (h.time _ n).1)

theorem clock_mono : StrictMono (a.clock y) := strictMono_of_deriv_pos (h.clock_pos hy)

theorem hit_eq (e : a.clock y t = 0) : a.hit y = t := by
  have p : ∃ t, a.clock y t = 0 := ⟨_, e⟩
  rw [Rig.hit, dite_eq_left p]
  exact (h.clock_mono hy).injective (p.choose_spec.trans e.symm)

theorem hit_reg (e : a.clock y t = 0) : CAt ⊤ a.hit y ∧ ∀ᶠ z in 𝓝 y, a.clock z (a.hit z) = 0 := by
  have f : FirstZero (t-1) (a.clock y) t :=
    ⟨by simp, e, fun r p => by rw [← e]; exact (h.clock_mono hy p.2).ne⟩
  obtain ⟨d, event⟩ := f.stable (a := fun _ => t-1) continuousAt_const
    (fun s _ => (h.clock_reg hy s).continuousAt) (by simp) (h.clock_reg hy t)
    (by
      rw [← fderiv_right ((h.clock_reg hy t).diff le_top), fderiv_apply_one_eq_deriv]
      exact (h.clock_pos hy t).ne')
  refine ⟨d.congr_of_eventuallyEq ?_, ?_⟩ <;>
    filter_upwards [nhds_here hy, event] with z p q
  · exact h.hit_eq p q.zero
  · rw [h.hit_eq p q.zero]; exact q.zero

theorem hit_far (e : ¬∃ t, a.clock y t = 0) : ∀ᶠ z in 𝓝 y, 2 ≤ |a.hit z| := by
  have ev : ∀ᶠ z in 𝓝 y, ∀ t ∈ Set.Icc (-2) 2, a.clock z t ≠ 0 :=
    eventually_all_compact isCompact_Icc fun t _ =>
      (h.clock_reg hy t).continuousAt.eventually_ne (fun p => e ⟨t, p⟩)
  filter_upwards [ev] with z p
  unfold Rig.hit
  split
  next q => exact le_of_not_gt fun r => p _ (abs_le.mp r.le) q.choose_spec
  norm_num

theorem hit_per : a.hit (dil k • y) = a.hit y := by
  have e t : a.clock (dil k • y) t = 0 ↔ a.clock y t = 0 := by
    have : 0 < dil k := by positivity
    simp [Rig.clock, h.perF hy, this.ne']
  by_cases p : ∃ t, a.clock y t = 0
  · obtain ⟨t, t0⟩ := p
    rw [h.hit_eq ((there k y).mpr hy) ((e t).mpr t0), h.hit_eq hy t0]
  rw [Rig.hit, dite_eq_right (by simpa only [e]), Rig.hit, dite_eq_right p]

end Law

def Clear (f : Y → E) : Prop :=
  ∀ y : Y, y ≠ 0 → y 0 = 0 → f =ᶠ[𝓝 y] 0

/-- Exact solution near launch; multiply by a bump in the hit time to
extend to a global field. -/
theorem Law.collar [CompleteSpace E] {f : Y → E} {l : Z₀ → E}
    (h : Law k a) (hf : Band k f) (hl : Spot k l) :
    ∃ u, Band k u ∧ launch u = l ∧ Clear (f-a.P u) := by
  let χ : ContDiffBump (0:ℝ) := ⟨1, 2, zero_lt_one, by norm_num⟩
  have far s (r : 2 ≤ |s|) : χ s = 0 :=
    χ.zero_of_le_dist (by rwa [Real.dist_eq, sub_zero])
  let g (y : Y) := l y.tail
  have per : DSS.Per k g := fun y => hl.per _
  let u y := χ (a.hit y) • (a.send g (a.hit y) y - a.album f (a.hit y) y)
  have b := h.album_play hf
  have out y (p : y ∉ Ω) : u y = 0 := by
    simp [u, Rig.send, p, (b.band _).elsewhere p]
  have land y t (p : a.clock y t = 0) : X.cons 0 (a.F t y).tail = a.F t y := by
    simpa only [show a.F t y 0 = 0 from p] using X.cons_tail (a.F t y)
  have dark y (n : y ∉ strip) : u y = 0 := by
    by_cases p : y ∈ Ω
    swap
    · exact out y p
    by_cases e : ∃ t, a.clock y t = 0
    swap
    · simp [u, far _ ((h.hit_far p e).self_of_nhds)]
    obtain ⟨t, e⟩ := e
    have z : g (a.F t y) = 0 :=
      hl.off _ (by rwa [land y t e, h.stripF p])
    simp [u, h.hit_eq p e, Rig.send, p, z, (b.band t).off _ n]
  -- Near no-hit the cutoff wins by compactness (`hit_far`).
  -- Near a hit, both hit time and data term are smooth.
  have band : Band k u := by
    refine ⟨⟨out _ not_origin, fun y ny => ?_, fun y => ?_⟩, dark⟩
    · by_cases s : y ∈ strip
      swap
      · exact contDiffAt_const.congr_of_eventuallyEq ((away s).mono fun _ => dark _)
      have p := here ny s
      by_cases e : ∃ t, a.clock y t = 0
      swap
      · exact (contDiffAt_const (c := 0)).congr_of_eventuallyEq
          ((h.hit_far p e).mono fun z q => by simp [u, far _ q])
      obtain ⟨t, e⟩ := e
      have g' : CAt ⊤ g (a.F (a.hit y) y) := by
        rw [h.hit_eq p e]
        have n := (endpt _).mp (by rw [land y t e]; exact neHere (h.inF p _))
        exact (hl.reg _ n).comp (f := X.tail) _ X.contDiff_tail.contDiffAt
      have r := (h.hit_reg p e).1
      exact (χ.contDiffAt.comp y r).smul
        (((h.send_reg p g').sub (b.joint _ _ ny)).comp
          (f := fun z => (a.hit z, z)) y (r.prodMk contDiffAt_id))
    · by_cases p : y ∈ Ω
      · unfold u; rw [h.hit_per p, h.send_per per _ y, (b.band _).per y]
      rw [out y p, out _ (mt (there k y).mp p)]
  have start y (p : y ∈ Ω) (y0 : y 0 = 0) : a.clock y 0 = 0 := by simp [Rig.clock, h.zeroF p, y0]
  refine ⟨u, band, ?_, fun y ny y0 => ?_⟩
  · ext x
    by_cases n : x = 0
    · simp [launch, n, band.zero, hl.zero]
    by_cases s : X.cons 0 x ∈ strip
    swap
    · exact (dark _ s).trans (hl.off _ s).symm
    have p := here ((endpt x).mpr n) s
    simp [launch, u, h.hit_eq p (start _ p (by simp)),
      show χ 0 = 1 from χ.eventuallyEq_one.self_of_nhds, h.send_zero p, Rig.album, g]
  -- Verify equation near launch: `χ` is 1 for small shifts
  -- along a characteristic; send back and differentiate.
  by_cases s : y ∈ strip
  swap
  · exact (away s).mono fun z => (hf.sub (h.op band)).off _
  have p := here ny s
  obtain ⟨r, ev⟩ := h.hit_reg p (start _ p y0)
  have c : ContinuousAt (fun z => a.hit z.1 - z.2) (y, 0) :=
    (r.continuousAt.comp (g := a.hit) (continuousAt_fst (p := (y, (0:ℝ))))).sub continuousAt_snd
  have light : ∀ᶠ z in 𝓝 (y, (0:ℝ)), χ (a.hit z.1 - z.2) = 1 :=
    c.eventually (by simpa [h.hit_eq p (start _ p y0)] using! χ.eventuallyEq_one)
  rw [nhds_prod_eq] at light
  filter_upwards [nhds_here p, ev, light.curry] with z q e ht
  let t := a.hit z
  let c := a.send g t z - a.album f t z
  have d := h.readout q band
  have ov : (fun s => a.send u s z) =ᶠ[𝓝 0] fun s => c + a.album f s z := by
    filter_upwards [ht] with s small
    have e' : a.hit (a.F s z) = t-s :=
      h.hit_eq (h.inF q s) (by unfold Rig.clock; rw [← h.addF q, sub_add_cancel]; exact e)
    rw [Rig.send, ite_eq_left q]
    unfold u c
    rw [e', show χ (t-s) = 1 from small, one_smul, map_sub, h.send_twice g q,
      h.album_shift hf q, sub_add_cancel]
    abel
  have sol := d.unique (((h.album_deriv hf z 0).const_add c).congr_of_eventuallyEq ov)
  simp [sol, h.send_zero q]

/-! ## Wings -/

def wing (σ : ℝ) (f : Y → E) y := if 0 < σ * y 0 then f y else 0

/-- Smooth periodic field supported in the strip on one side of launch. -/
structure Wing (k : ℕ) (σ : ℝ) (f : Y → E) : Prop extends Band k f where
  quiet : ∀ y : Y, y ≠ 0 → σ * y 0 ≤ 0 → f =ᶠ[𝓝 y] 0
  sign : |σ| = 1

variable {f : Y → E} {σ : ℝ}

theorem Clear.split (h : Clear f) (hf : Band k f) : f = wing 1 f + wing (-1) f := by
  ext y
  rcases lt_trichotomy (y 0) 0 with n|z|p
  · simp [wing, n, not_lt.mpr n.le]
  · have : f y = 0 := if e : y = 0 then e ▸ hf.zero else (h y e z).self_of_nhds
    simp [wing, z, this]
  · simp [wing, p, not_lt.mpr p.le]

theorem Clear.sides (h : Clear f) (hf : Band k f) (hs : |σ| = 1) : Wing k σ (wing σ f) := by
  have c : Continuous (fun y : Y => σ * y 0) := by fun_prop
  have q y (ny : y ≠ 0) (p : σ * y 0 ≤ 0) : wing σ f =ᶠ[𝓝 y] 0 := by
    rcases p.lt_or_eq with p|p
    · exact (c.continuousAt.eventually (gt_mem_nhds p)).mono fun _ e => ite_eq_right e.not_gt
    have y0 := (mul_eq_zero.mp p).resolve_left (abs_pos.mp (by rw [hs]; exact zero_lt_one))
    exact (h y ny y0).mono fun z e => by simp [wing, e]
  refine ⟨⟨⟨by simp [wing], fun y ny => ?_, fun y => ?_⟩, fun y p => by simp [wing, hf.off y p]⟩,
    q, hs⟩
  · rcases le_or_gt (σ*y 0) 0 with p|p
    · exact contDiffAt_const.congr_of_eventuallyEq (q y ny p)
    exact (hf.reg _ ny).congr_of_eventuallyEq
      ((c.continuousAt.eventually (lt_mem_nhds p)).mono fun _ e => ite_eq_left e)
  · rw [wing, wing, hf.per]
    have e : 0 < dil k := by positivity
    simp [mul_left_comm σ, mul_pos_iff_of_pos_left e]

theorem Wing.silent (p : Wing k σ f) : launch f = 0 := by
  ext x
  by_cases n : X.cons 0 x = 0
  · simp [launch, n, p.zero]
  exact (p.quiet _ n (by simp)).self_of_nhds

theorem Law.wing (h : Law k a) (p : Wing k σ f) (ht : σ*t ≤ 0) : Wing k σ (a.send f t) := by
  have b := (h.send_play p.toBand).band t
  refine ⟨b, fun y ny side => ?_, p.sign⟩
  by_cases s : y ∈ strip
  swap
  · exact (away s).mono fun z => b.off z
  have hy := here ny s
  have side' : σ * a.clock y t ≤ 0 := by
    have m := (h.clock_mono hy).monotone
    rw [← h.zeroF hy] at side
    change σ * a.clock y 0 ≤ 0 at side
    rcases (abs_eq zero_le_one).mp p.sign with rfl|rfl <;>
      simp only [neg_mul, one_mul, neg_nonpos] at side ht ⊢
    · exact (m ht).trans side
    · exact side.trans (m ht)
  filter_upwards [(h.jointF hy t).space.continuousAt.eventually
    (p.quiet _ (neHere (h.inF hy t)) side')] with z e
  simp [Rig.send, e]

theorem op_quiet (e : f =ᶠ[𝓝 y] 0) : a.P f =ᶠ[𝓝 y] 0 := by
  filter_upwards [e.eventuallyEq_nhds] with z d
  simp [Rig.P, grad, d.fderiv_eq (𝕜 := ℝ), d.self_of_nhds]

variable [FiniteDimensional ℝ E]

/-- Pay for one wing of the source with a finite Duhamel integral;
the outgoing residual is arbitrarily small by `tail_decay`. -/
theorem Wing.trim (p : Wing k σ f) (h : Law k a) (he : Engine k j a) {δ : ℝ} (d : 0 < δ) :
    ∃ u, Band k u ∧ launch u = 0 ∧ Gear.Bd k j (a.P u + f) δ := by
  let u t := a.send f (σ*t)
  have play : Play k u :=
    let b := h.send_play p.toBand
    ⟨fun _ => b.band _, fun t y n => (b.joint (σ*t) y n).comp
      (f := fun z => (σ*z.1, z.2)) (t, y) (by fun_prop)⟩
  have sq : σ*σ = 1 := by rw [← sq, ← sq_abs, p.sign, one_pow]
  have tick t (ht : t ≤ 0) : Tick k a u t 0 ∧ launch (u t) = 0 := by
    have b : Wing k σ (u t) := h.wing p (by rwa [← mul_assoc, sq, one_mul])
    refine ⟨⟨by simpa using p.toBand.sub p.toBand, fun r hr y ny side => ?_⟩, b.silent⟩
    have eq z : dt u t z = σ • a.P (u t) z := by
      simpa using! ((h.send_deriv p.toBand z (σ*t)).scomp t
        ((hasDerivAt_id' t).const_mul σ)).deriv
    rcases abs_eq_abs.mp (hr.trans p.sign.symm) with rfl|rfl
    · filter_upwards with z
      rw [eq, smul_smul, sq, one_smul, sub_self]; rfl
    · filter_upwards [op_quiet (a := a) (b.quiet y ny (by simpa using side))] with z e
      simp [eq, e]
  obtain ⟨T, size, t0⟩ := (((tail_decay he play tick).eventually (gt_mem_nhds d)).and
    (eventually_ge_atTop 0)).exists
  refine ⟨a.album f (σ * -T), (h.album_play p.toBand).band _, ?_, ?_⟩
  · ext x
    have van s (hs : s ∈ Set.uIcc 0 (σ * -T)) : a.send f s (X.cons 0 x) = 0 := by
      have m := Set.mem_image_of_mem (σ * ·) hs
      rw [Set.image_const_mul_uIcc, mul_zero, ← mul_assoc, sq, one_mul,
        Set.uIcc_of_ge (by simpa using t0)] at m
      exact congrFun (h.wing p m.2).silent x
    rw [launch, Rig.album, intervalIntegral.integral_congr van]; simp
  rw [h.album_op p.toBand, sub_add_cancel]
  exact ⟨(play.band _).has _, size.le⟩

/-- Smooth approximate solve with exact launch. -/
theorem approximation {l} (h : Law k a) (he : Engine k j a)
    (hf : Band k f) (hl : Spot k l) {δ : ℝ} (d : 0 < δ) :
    ∃ u, Band k u ∧ launch u = l ∧ Gear.Bd k j (f - a.P u) δ := by
  obtain ⟨u, b, i, c⟩ := h.collar hf hl
  have r := hf.sub (h.op b)
  obtain ⟨v, bv, iv, ev⟩ := (c.sides (σ := 1) r (by simp)).trim h he (half_pos d)
  obtain ⟨w, bw, iw, ew⟩ := (c.sides (σ := -1) r (by simp)).trim h he (half_pos d)
  refine ⟨_, (b.sub bv).sub bw, ?_, ?_⟩
  · change launch u - launch v - launch w = l
    simp [i, iv, iw]
  · rw [op_sub (b.sub bv) bw, op_sub b bv]
    convert! ev.add ew using 1
    · linear_combination (norm := abel) c.split r
    · ring

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Route
