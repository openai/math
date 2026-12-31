module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.SE.Transport
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Prep
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.WeightCalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan.GeometryAPI

/-!
# Improving a finite preparation to all orders

An already-correct trace (through equation values) seeds a formal wave
solution to all orders. This is characteristic recursion: in dimensionless
clock coordinates, cancel the leading undetermined layer of the residual
on the cone by solving a transport equation for the corresponding layer
one degree higher in the field. Vertex compatibility is handled by requiring
corrections rapidly decreasing as the clock goes to −∞; thus, extended
off the cone in a collar, they are flat through the vertex. Smooth Borel
summation realizes the resulting formal fields.

Cf. characteristic preparations of CLK; here for Cartan wave.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.SE

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
sb_fix_matrix

@[expose] public section
noncomputable section
open SmoothBranching.Extensions

open _root_.Set _root_.Filter Ultra Cartan Clock News
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

/-!
## Scaled estimates for characteristic preparation

Organization of the scaled estimates into estimates at samples. Covariance
of the reduction transfers to each sample; we have a calculus of bounded
pairs regular at the shadow, stable under perturbations.
-/

section

variable {r : Rig} {q : ℝ}

lemma pole : (0 : V 4) ∈ scri := by simp [scri, topTime]

lemma scri_sub (hr : r.Good) : scri ⊆ r.S := fun _ hx => hr.sub (hr.lower hx)

lemma sm_Ω (hr : r.Good) {x} (hx : x ∈ r.S) : Sm r.Ω0 x :=
  Sm.apply (hr.isOpen.eventually_mem hx |>.mono fun _ hy => hr.cd_I0 _ hy) 0

section
variable [RefAPI]

lemma ref_sound (hr : r.Good) {x} (hx : x ∈ r.S) : Sound r.b r.w0 x :=
  .of_fields r.h0 ((hr.isOpen.eventually_mem hx).mono fun _ hy => (RefAPI.fields hr _ hy).1)

lemma ref_h (hr : r.Good) {x} (hx : x ∈ r.S) : Sm r.h0 x :=
  (hr.isOpen.eventually_mem hx).mono fun _ hy => (RefAPI.fields hr _ hy).1.cdH

lemma ref_eq (hr : r.Good) {x} (hx : x ∈ r.S) : cx r.b r.w0 =ᶠ[𝓝 x] r.A0 :=
  (hr.isOpen.eventually_mem hx).mono fun _ hy => (RefAPI.fields hr _ hy).2.1

end

section
variable {d : ℝ} {F : V 4 → V 4} {x : V 4}

structure LocalPlate (r : Rig) (d : ℝ) (F : V 4 → V 4) (x : V 4) : Prop where
  rig : r.Good
  pos : 0 < d
  chart : ∀ᶠ y in 𝓝 (d • x), ContDiffAt ℝ ∞ F y ∧ (jacmat F y).det ≠ 0
  mem : F (d • x) ∈ r.S

namespace LocalPlate

variable (s : LocalPlate r d F x) {u : WField} {h : HField}
include s

lemma good : (plate d F).Good x := plate_good s.pos (.of_det s.chart)

variable [ReducedAPI]

lemma connection (u : WField) :
    cx (r.bAt d F) ((plate d F).read pW u) x =
      boostA d (pullback (cx r.b u) F (d • x)) := by
  rw [← ReducedAPI.cx_pull]
  exact ReducedAPI.cx_zoom s.pos (pullB r.b F) (u ∘ F) x

lemma sound [RefAPI]
    (hu : Sound (r.bAt d F) ((plate d F).read pW u) x) :
    Sound r.b u (F (d • x)) := by
  have hb := ref_sound s.rig s.mem
  have hr := hu.reg.2
  change (metric (cx _ _ _)).det ≠ 0 at hr
  rw [s.connection, metric_boostA s.pos.ne', metric_pullback, pull_det_ne_iff] at hr
  exact ⟨hb.bSm, s.good.sm_of_read pW hu.uSm, hb.reg.1, hr.1⟩

lemma scaling (hu : Sound r.b u (F (d • x))) (hh : Sm h (F (d • x))) :
    (plate d F).read pH (drive r.b u) =ᶠ[𝓝 x]
      drive (r.bAt d F) ((plate d F).read pW u) ∧
    (plate d F).read pR (residual r.b u h) =ᶠ[𝓝 x]
      residual (r.bAt d F) ((plate d F).read pW u) ((plate d F).read pH h) := by
  have hc : ContinuousAt (fun y => d • y) x := continuousAt_id.const_smul d
  apply eventually_and.mp
  filter_upwards [hc.eventually s.chart,
    s.good.change.sm.cont.eventually (hu.eventually_fields hh)] with y hf hy
  obtain ⟨hv, h₁, h₂⟩ := ReducedAPI.pull (x := d • y) (f := F) hy hf.1 hf.2
  obtain ⟨-, a, b⟩ := ReducedAPI.scaling s.pos hv
  constructor
  · refine Eq.trans ?_ a.symm
    exact congrArg (scaleH d) h₁.symm
  · refine Eq.trans ?_ b.symm
    rw [Lens.read, pR, act_raise]
    exact congrArg (fun v => d ^ 2 • scaleW d v) h₂.symm

end LocalPlate
end

/-- A sample, bundled with its coordinate choice. -/
structure View (r : Rig) (q : ℝ) (d : Hy ℝ) where
  F : V 4 → V 4
  x : Hy (V 4)
  rig : r.Good
  sample : Sample r q d F x

variable {d w : Hy ℝ}

namespace View

variable (s : View r q d) {ι : Type}

def z : Hy (V 4) := s.F (d • s.x)

def l : Hy Lens := plate d s.F

def b : Hy BField := r.bAt d s.F

def depth : Hy (V 4 → ℝ) := s.l.depth r.Ω0

lemma mem : Ev (s.z ∈ r.S) := s.sample.mem s.rig

lemma chart : Ev (LocalPlate r d s.F s.x) := by
  filter_upwards [s.mem, s.sample.pos, s.sample.local_chart s.rig] with _ hm hp hc
  exact ⟨s.rig, hp, hc, hm⟩

lemma good : Ev (s.l.Good s.x) := s.chart.mono LocalPlate.good

lemma depth_cost [SampleAPI] : Cost 1 s.depth s.x :=
  ⟨s.chart.mono (fun h => h.good.depth_sm (sm_Ω s.rig h.mem)),
    (SampleAPI.bounds s.rig s.sample).2.2.1⟩

def Fee [Fintype ι] (p : ι → ℕ) (w : Hy ℝ) (f : Hy (V 4 → ι → ℝ)) : Prop :=
  Cost w (s.l.read p f) s.x

def Gap [Fintype ι] (p : ι → ℕ) (w : Hy ℝ) (f g : Hy (V 4 → ι → ℝ)) : Prop :=
  Close w (s.l.read p f) (s.l.read p g) s.x

def Solid (u : Hy WField) : Prop :=
  Stable s.b (s.l.read pW u) s.x

variable {s}

section
variable [Fintype ι] {p : ι → ℕ} {f g k : Hy (V 4 → ι → ℝ)} {w' : Hy ℝ}

namespace Fee

lemma cost (h : s.Fee p w f) : Cost w (s.l.read p f) s.x := h

lemma mono (h : s.Fee p w f) (hw : w ≲ w') : s.Fee p w' f := h.cost.mono hw

lemma sm (h : s.Fee p w f) : Ev (Sm f s.z) := by
  filter_upwards [s.good, h.cost.sm] with _ hl hf using hl.sm_of_read p hf

lemma congr (h : s.Fee p w f) (he : Ev (g =ᶠ[𝓝 s.z] f)) : s.Fee p w g := by
  refine h.cost.congr ?_
  filter_upwards [s.good, he] with _ hl he using hl.read_congr p he

lemma zero : s.Fee p w (fun _ => 0) := by
  simp only [Fee, Lens.read_zero]
  exact Cost.zero

lemma add (hf : s.Fee p w f) (hg : s.Fee p w g) :
    s.Fee p w (fun y => f y + g y) := by
  simp only [Fee, Lens.read_add]
  exact hf.cost.add hg.cost

lemma sub (hf : s.Fee p w f) (hg : s.Fee p w g) :
    s.Fee p w (fun y => f y - g y) := by
  simp only [Fee, Lens.read_sub]
  exact hf.cost.sub hg.cost

lemma gap (hf : s.Fee p 1 f) : s.Gap p w f f := hf.cost.close

lemma factor [SampleAPI] {m : ℕ} (hf : s.Fee (raise p (2 * m)) w f) :
    s.Fee p w (fun y => r.Ω0 y ^ m • f y) := by
  refine ((s.depth_cost.pow m).smul hf.cost).congr ?_
  filter_upwards [s.good] with _ hl
  exact hl.nz_ev.mono fun _ hn => Lens.Good.read_factor_eq p f hn rfl

lemma times [SampleAPI] (hf : s.Fee (raise p 2) w f) :
    s.Fee p w (fun y => r.Ω0 y • f y) := by
  simpa only [pow_one] using hf.factor (m := 1)

end Fee

namespace Gap

lemma close (h : s.Gap p w f g) :
    Close w (s.l.read p f) (s.l.read p g) s.x := h

lemma left (h : s.Gap p w f g) : s.Fee p 1 f := h.close.left

lemma right (h : s.Gap p w f g) : s.Fee p 1 g := h.close.right

lemma diff (h : s.Gap p w f g) : s.Fee p w (fun y => f y - g y) := by
  simp only [Fee, Lens.read_sub]
  exact h.close.diff

lemma of_diff (hg : s.Fee p 1 g) (hd : s.Fee p w (fun y => f y - g y)) (hw : w ≲ 1) :
    s.Gap p w f g := by
  simp only [Fee, Lens.read_sub] at hd
  exact Close.of_diff hg hd hw

lemma symm (h : s.Gap p w f g) : s.Gap p w g f := h.close.symm

lemma trans (h : s.Gap p w f g) (hk : s.Gap p w g k) : s.Gap p w f k := h.close.trans hk

lemma mono (h : s.Gap p w f g) (hw : w ≲ w') : s.Gap p w' f g := h.close.mono hw

lemma fee (h : s.Gap p w f g) (hg : s.Fee p w g) : s.Fee p w f := h.close.cost hg

lemma shift (h : s.Gap p w f g) (hk : s.Fee p w k) (hw : w ≲ 1) :
    s.Gap p w (fun y => f y + k y) g := by
  simp only [Gap, Lens.read_add]
  exact h.close.shift hk hw

end Gap
end

variable {u v : Hy WField} {h k : Hy HField}

namespace Solid

lemma stable (hs : s.Solid u) : Stable s.b (s.l.read pW u) s.x := hs

lemma fee (hs : s.Solid u) : s.Fee pW 1 u := hs.stable.uCost

lemma perturb (hs : s.Solid v) (hu : s.Gap pW w u v) (hw : w ≺ 1) : s.Solid u :=
  hs.stable.close hs.stable.bCost.close hu hw

lemma change (hs : s.Solid v) (hu : s.Fee pW 1 u) (he : Ev (u s.z = v s.z)) :
    s.Solid u :=
  hs.stable.change hu (he.mono fun he => congrArg _ he)

variable [RefAPI] [ReducedAPI]

lemma sound (hs : s.Solid u) : Ev (Sound r.b u s.z) := by
  filter_upwards [s.chart, hs.stable.sound] with _ hl hu using hl.sound hu

lemma read_drive (hs : s.Solid u) :
    Ev (s.l.read pH (drive r.b u) =ᶠ[𝓝 s.x] drive s.b (s.l.read pW u)) := by
  filter_upwards [s.chart, hs.sound] with _ hl hu using (hl.scaling (h := 0) hu .const).1

lemma read_residual (hs : s.Solid u) (hh : s.Fee pH 1 h) :
    Ev (s.l.read pR (residual r.b u h) =ᶠ[𝓝 s.x]
      residual s.b (s.l.read pW u) (s.l.read pH h)) := by
  filter_upwards [s.chart, hs.sound, hh.sm] with _ hl hu hh using (hl.scaling hu hh).2

lemma drive_gap (hs : s.Solid v) (hu : s.Gap pW w u v) (hw : w ≺ 1) :
    s.Gap pH w (drive r.b u) (drive r.b v) :=
  (hs.stable.drive_close hs.stable.bCost.close hu hw).congr
    (hs.perturb hu hw).read_drive hs.read_drive

lemma drive_fee (hs : s.Solid u) : s.Fee pH 1 (drive r.b u) :=
  hs.stable.drive_cost.congr hs.read_drive

variable [Profile] [ProfileAPI]

lemma residual_gap (hs : s.Solid v) (hu : s.Gap pW w u v) (hh : s.Gap pH w h k)
    (hw : w ≺ 1) :
    s.Gap pR w (residual r.b u h) (residual r.b v k) :=
  (hs.stable.residual_close hs.stable.bCost.close hu hh hw).congr
    ((hs.perturb hu hw).read_residual hh.left) (hs.read_residual hh.right)

lemma residual_fee (hs : s.Solid u) (hh : s.Fee pH 1 h) :
    s.Fee pR 1 (residual r.b u h) :=
  (hs.stable.residual_cost hh).congr (hs.read_residual hh)

end Solid

variable (s)

section
variable [RefAPI]

lemma base : BaseAt s.b (s.l.read pW r.w0) (s.l.read pH r.h0) s.x :=
  RefAPI.sample s.rig s.sample

lemma ref : s.Solid r.w0 := by
  have h := s.base
  obtain ⟨_, _, hr, hb, hu⟩ := h.reg
  exact Stable.of_shadow
    ⟨h.good.mono (fun h => h.mono fun _ h => h.1.cdB), h.boundB⟩
    ⟨h.good.mono (fun h => h.mono fun _ h => h.1.cdW), h.boundW⟩ hb hu hr

lemma refH : s.Fee pH 1 r.h0 :=
  ⟨s.base.good.mono (fun h => h.mono fun _ h => h.1.cdH), s.base.boundH⟩

lemma refR : s.Fee pR w (residual r.b r.w0 r.h0) :=
  Fee.zero.congr (s.mem.mono fun hm =>
    (s.rig.isOpen.eventually_mem hm).mono fun _ hy => (RefAPI.fields s.rig _ hy).2.2)

end

/-! ### Individual estimates at vertex scales -/

lemma early_near (he : earlyScale q d) : Near (𝓝 0) s.z := by
  simp only [z, sample_early s.sample he]
  exact Sample.near_vertex he.1 s.sample.unit.1

section
variable [Fintype ι] (p : ι → ℕ) {f : V 4 → ι → ℝ}

lemma early_fee (he : earlyScale q d) (hf : Sm f 0) : s.Fee p 1 f := by
  simp only [Fee, l, sample_early s.sample he]
  exact hf.plate_cost p he.1 s.sample.unit.1

lemma early_flat (he : earlyScale q d) (hf : FlatAt f 0) (n : ℕ) : s.Fee p (d ^ n) f := by
  simp only [Fee, l, sample_early s.sample he]
  exact hf.plate_cost p he.1 s.sample.unit.1 n

lemma local_fee {a : V 4} (he : s.F = id) (hn : Near (𝓝 a) s.z) (hf : Sm f a) : s.Fee p 1 f := by
  simp only [z, he, id_eq] at hn
  simp only [Fee, l, he]
  exact ((Cost.near hf hn).comp (f := fun y => d • y)
    ((Cost.const' s.sample.bound).smul (.id s.sample.unit.1))).act p (.const' s.sample.bound)

end

lemma local_solid [RefAPI] {u : WField} {a : V 4} (he : s.F = id)
    (hn : Near (𝓝 a) s.z) (hu : Sound r.b u a) :
    s.Solid u := by
  have hb : Near (𝓝 (r.b a)) (s.b s.x) := by
    refine (hn.map_nhds hu.bSm.cont).congr ?_
    filter_upwards with i
    simp only [b, z, Rig.bAt, zoom, pullB, he, jacmat_id, mul_one]
  obtain ⟨b', hb'⟩ := s.sample.bound.shadowOne
  have hw : Near (𝓝 (scaleW b' (u a))) (scaleW d (u s.z)) :=
    (hb'.prodMk (hn.map_nhds hu.uSm.cont)).map_nhds
      (cd_scaleW (k := ∞) contDiffAt_fst contDiffAt_snd).continuousAt
  refine Stable.of_shadow s.ref.stable.bCost (s.local_fee pW he hn hu.uSm) hb hw ⟨hu.reg.1, ?_⟩
  rw [metric_decode_scaleW]
  exact hu.reg.2

lemma early_solid [RefAPI] {u : WField} (he : earlyScale q d) (hu : Sound r.b u 0) :
    s.Solid u :=
  s.local_solid (sample_early s.sample he) (s.early_near he) hu

lemma weight_tiny (s : View r q d) {ε : Hy ℝ} (hε : ε ≺ 1) : ε * d ^ q ≺ 1 := by
  simpa only [one_mul] using hε.mul_bound s.sample.rpow_bound (.of_forall one_ne_zero)

end View

lemma flat_of_fee {ι : Type} [Fintype ι] {f : V 4 → ι → ℝ}
    (hr : r.Good) (p : ι → ℕ) (hz : f 0 = 0)
    (hf : ∀ {d : Hy ℝ}, d ≺ 1 → ∀ (n : ℕ), 0 < n →
      ∀ s : View r 3.8 d, s.Fee p (d ^ n) f) :
    FlatAt f 0 :=
  flat_of_plate p hz fun _ _ hd hp hx n hn => hf hd n hn ⟨_, _, hr, early_sample r hd hp hx⟩

lemma tiny_rpow {q : ℝ} (hq : 0 < q) (hd : d ≺ 1) : d ^ q ≺ 1 := by
  have h := (near_zero_iff.mpr hd).map_nhds (Real.continuousAt_rpow_const 0 q (.inr hq.le))
  simpa only [Real.zero_rpow hq.ne', near_zero_iff] using h

lemma bound_tiny_rpow (hd : d ≺ 1) (hp : Ev (0 < d)) {q t : ℝ} (ht : t ≤ q) :
    d ^ q ≲ d ^ t := by
  refine .of_le (hp.mono fun h => Real.rpow_nonneg h.le _) ?_
  filter_upwards [hp, hd.lt] with _ hp h
  rw [abs_one, abs_of_pos hp] at h
  exact Real.rpow_le_rpow_of_exponent_ge hp h.le ht

/-! ### Flat models at the ends -/

def error (d : ℝ) := d ^ (0.8 : ℝ)

lemma error_tiny (hd : d ≺ 1) : error d ≺ 1 :=
  tiny_rpow (by norm_num) hd

lemma cd_quad (r : Rig) (q) : ContDiff ℝ ∞ (r.quad q) :=
  (contDiff_const.mul (contDiff_const.bil contDiff_id contDiff_id)).div_const _

lemma d_quad (r : Rig) (q) (x v) :
    fderiv ℝ (r.quad q) x v = r.coeff q * bil (eta 4) x v := by
  have he : r.quad q = fun y => (r.coeff q / 2) * bil (eta 4) y y :=
    funext fun _ => by rw [Rig.quad]; ring
  have hi : DifferentiableAt ℝ (fun y => y) x := differentiableAt_id
  rw [he, fderiv_const_mul ((differentiableAt_const _).bil hi hi),
    smul_apply,
    fderiv_bil (differentiableAt_const _) hi hi]
  simp [show bil 0 x x = 0 by simp [bil], bil_comm (isSymm_eta _) v x]
  ring

namespace View

variable (s : View r q d)

include s in
lemma weight_error (hd : d ≺ 1) {ε : Hy ℝ} (hε : ε ≲ 1) : ε * d ^ q ≲ error d := by
  have hq : 0.8 ≤ q := by
    rcases s.sample.cases with h | h | h
    · rw [h.2.2]; norm_num
    · exact h.2.2.2.1.ge
    · exact (hd h.1.2).elim
  simpa only [one_mul] using! hε.mul (bound_tiny_rpow hd s.sample.pos hq)

lemma quad_test [SampleAPI] :
    ∃ (v : V 4) (a : ℝ), a ≠ 0 ∧ Near (𝓝 a) (fderiv ℝ (r.quad q) s.x v) := by
  obtain ⟨x, hx, hn⟩ := s.sample.unit.shadowOne_norm
  refine ⟨eta 4 *ᵥ x, _, ?_,
    (hn.map_nhds (Sm.of_cd (cd_quad r q)).fderiv.cont).clm_apply (.const _)⟩
  rw [d_quad, bil, Matrix.mulVec_mulVec, eta_mul_eta, Matrix.one_mulVec]
  exact mul_ne_zero (SampleAPI.model s.rig q).2.2.2 (dotProduct_self_eq_zero.not.mpr hx)

lemma depth_end [SampleAPI] (hd : d ≺ 1) : Close (error d) s.depth (r.quad q) s.x :=
  let h := (Cost.id s.sample.unit.1).then_cd (cd_quad r q)
  ⟨s.depth_cost, h, (s.depth_cost.sub h).sm, (SampleAPI.ends s.rig s.sample hd).2.2⟩

lemma refs_end [RefAPI] (hd : d ≺ 1) :
    Close (error d) s.b (fun _ => r.modelB q) s.x ∧
    Close (error d) (s.l.read pW r.w0) (fun _ => r.modelW q) s.x ∧
    Close (error d) (s.l.read pH r.h0) 0 s.x := by
  obtain ⟨hb, hw, hh⟩ := RefAPI.ends s.rig s.sample hd
  have b := s.ref.stable.bCost
  have u := s.ref.stable.uCost
  exact ⟨⟨b, .std _, (b.sub (.std _)).sm, hb⟩,
    ⟨u, .std _, (u.sub (.std _)).sm, hw⟩,
    Close.of_cost ⟨s.refH.cost.sm, hh⟩ (error_tiny hd).bound⟩

end View

/-! ### Estimates relative to reference -/

/-- Closeness through all standard jets, on all scales. Typically perturbative.
Also used for an individual preparation with `ε = 1`. -/
structure Controlled (r : Rig) (ε : Hy ℝ) (u : Hy WField) (h : Hy HField) : Prop where
  bound : ε ≲ 1
  solid {q : ℝ} {d : Hy ℝ} (s : View r q d) : s.Solid u
  wg {q : ℝ} {d : Hy ℝ} (s : View r q d) : s.Gap pW (ε * d ^ q) u r.w0
  hg {q : ℝ} {d : Hy ℝ} (s : View r q d) : s.Gap pH (ε * d ^ q) h r.h0

namespace Controlled

variable {ε : Hy ℝ} {u : Hy WField} {h : Hy HField}
variable (p : Controlled r ε u h)
include p

variable [RefAPI] (s : View r q d)

lemma residual_fee [ReducedAPI] [Profile] [ProfileAPI] :
    s.Fee pR (ε * d ^ q) (residual r.b u h) := by
  by_cases hw : ε * d ^ q ≺ 1
  · exact (s.ref.residual_gap (p.wg s) (p.hg s) hw).fee s.refR
  · exact ((p.solid s).residual_fee (p.hg s).left).mono (not_not.mp hw)

lemma model (hd : d ≺ 1) :
    Close (error d) s.b (fun _ => r.modelB q) s.x ∧
    Close (error d) (s.l.read pW u) (fun _ => r.modelW q) s.x ∧
    Close (error d) (s.l.read pH h) 0 s.x := by
  obtain ⟨hb, hw, hh⟩ := s.refs_end hd
  have we := s.weight_error hd p.bound
  exact ⟨hb, ((p.wg s).close.mono we).trans hw, ((p.hg s).close.mono we).trans hh⟩

end Controlled

namespace Collar
variable {κ : ℝ} (h : Collar r κ) {c : Hy (V 4)}
include h

lemma view (hc : RingPoint q d c) : ∃ s : View r q d, Ev (s.z = cz c) :=
  let ⟨_, _, hs, he⟩ := h.sample hc
  ⟨⟨_, _, h.rig, hs⟩, he⟩

variable {ι : Type} [Fintype ι] {g : Hy (V 4 → ι → ℝ)} {p : ι → ℕ}

lemma fee_window (hc : RingPoint q d c)
    (hg : ∀ s : View r q d, Ev (s.z = cz c) → s.Fee p w g) :
    Cost w (window.read p g) c :=
  h.window_cost hc fun _ _ hs => hg ⟨_, _, h.rig, hs⟩

lemma extend_fee (p : ι → ℕ) (s : View r q d)
    (hg : ∀ c : Hy (V 4), RingPoint q d c → Cost w g c) :
    s.Fee p w (extend κ p g) :=
  h.extend_cost p s.sample hg

lemma wrap_fee (s : View r q d)
    (hg : ∀ c : Hy (V 4), RingPoint q d c → Cost w (fun y => act p d (g y)) c) :
    s.Fee p w (wrap κ g) :=
  h.wrap_cost s.sample hg

end Collar

end

/-! ## The formal recursion -/

/-- Basic properties on the cone for characteristic recursion. -/
structure Boundary (r : Rig) (u : WField) (h : HField) : Prop where
  sound : ∀ x ∈ scri, Sound r.b u x
  sm : ∀ x ∈ scri, Sm h x
  metric : ∀ x ∈ scri, inverse (r.b x) (u x) = (r.g0 x)⁻¹
  flat : FlatAt (residual r.b u h) 0

/-- Properties required of seed. -/
structure Ready (r : Rig) (u : WField) (h : HField) : Prop extends Boundary r u h where
  zero : ∀ x ∈ scri, residual r.b u h x = 0

/-- Change preserving the cone 1-jet, and whole tip jet. -/
structure Above (u v : WField) : Prop where
  face : ∀ x ∈ scri, Vanish 2 (v - u) x
  tip : FlatAt (v - u) 0

structure Formalized (r : Rig) (u : WField) (h : HField) (w v : WField) : Prop where
  above : Above u w
  witness : Above u v
  jet : ∀ x ∈ scri, Vanish 3 (w - v) x
  flat : ∀ x ∈ scri, FlatAt (residual r.b w h) x

section
variable {n : ℕ} {u v w : WField} {x : V 4}

lemma Vanish.chain (h : Vanish n (v - u) x) (g : Vanish n (w - v) x) :
    Vanish n (w - u) x :=
  (g.add h).congr (.of_forall fun _ => (sub_add_sub_cancel ..).symm)

lemma Above.eq (h : Above u v) (hx : x ∈ scri) : v x = u x :=
  sub_eq_zero.mp ((h.face x hx).value (by decide))

lemma Above.refl (u : WField) : Above u u := by
  constructor <;> rw [sub_self]
  · exact fun _ _ => FlatAt.zero.vanish 2
  · exact .zero

lemma Above.trans (h : Above u v) (g : Above v w) : Above u w where
  face x hx := (h.face x hx).chain (g.face x hx)
  tip := .of_vanish fun n => (h.tip.vanish n).chain (g.tip.vanish n)

end

variable {r : Rig} {κ : ℝ} {k : ℕ}

lemma Boundary.above [ReducedAPI] [Profile] [ProfileAPI] {u v : WField} {h : HField}
    (b : Boundary r u h) (e : Above u v) : Boundary r v h where
  sound x hx := (b.sound x hx).adjust (e.face x hx).sm (e.eq hx)
  sm := b.sm
  metric x hx := by rw [e.eq hx, b.metric x hx]
  flat := residual_flat (b.sound 0 pole) (b.sm 0 pole) b.flat e.tip
    (by simp only [sub_self]; exact FlatAt.zero)

/-! ### Null face and shell properties -/

section

variable {c : V 4} {u : WField} {h : HField}

lemma cone_mem (hc : c ∈ cyl) : cz c ∈ scri := cz_mem_scri.mpr hc

lemma Collar.face_sm (hr : Collar r κ) (hc : c ∈ cyl) : Sm r.Ω0 (cz c) :=
  sm_Ω hr.rig (scri_sub hr.rig (cone_mem hc))

lemma Collar.face_layer {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hr : Collar r κ) {g : V 4 → E} (hc : c ∈ cyl) (hs : Sm g (cz c))
    (hz : ∀ c ∈ cyl, g (cz c) = 0) : Layer r.Ω0 1 g (cz c) :=
  (good_window c).layer_of_comp
    (hr.face.one hc (hs.comp (.of_cd cd_cz)) (.of_forall hz))

lemma Boundary.gradient (b : Boundary r u h) (hr : Collar r κ) (hc : c ∈ cyl) :
    inverse (r.b (cz c)) (u (cz c)) *ᵥ grad r.Ω0 (cz c) = pace r c • pd 0 cz c := by
  rw [b.metric _ (cone_mem hc), hr.band.gradient _ hc]

lemma Boundary.null (b : Boundary r u h) (hr : Collar r κ) (hc : c ∈ cyl) :
    bil (inverse (r.b (cz c)) (u (cz c))) (grad r.Ω0 (cz c)) (grad r.Ω0 (cz c)) = 0 := by
  have hf := (hr.face_sm hc).diff
  have hg := (Sm.of_cd cd_cz (x := c)).diff
  have he : r.Ω0 ∘ cz =ᶠ[𝓝[cyl] c] fun _ => 0 :=
    mem_of_superset self_mem_nhdsWithin fun _ hx => hr.rig.zero _ (cone_mem hx)
  rw [bil, b.gradient hr hc, dotProduct_comm]
  change ∑ i, (pace r c • pd 0 cz c) i • pd i r.Ω0 (cz c) = 0
  rw [← fderiv_apply_eq_sum_pd, map_smul, ← pd_comp hf hg,
    pd0_congr hc he (hf.comp _ hg) (differentiableAt_const _), pd_const, smul_zero]

lemma Boundary.shell [ReducedAPI] (b : Boundary r u h) (hr : Collar r κ)
    (hc : c ∈ cyl) : Shell r.Ω0 r.b u h (cz c) where
  sm := hr.face_sm hc
  zero := hr.rig.zero _ (cone_mem hc)
  sound := b.sound _ (cone_mem hc)
  sm_h := b.sm _ (cone_mem hc)

  null := by
    apply hr.face_layer hc _ (fun _ => b.null hr)
    have s := b.sound _ (cone_mem hc)
    have hi := Sm.comp (f := fun y => (r.b y, u y)) (sm_inverse s.reg) (s.bSm.prod s.uSm)
    have hg := (hr.face_sm hc).grad
    filter_upwards [hi, hg] with _ hi hg using hi.bil hg hg

end

/-! ### Operators for the correction step

`Order k` says that the residual has order `k + 1` at the cone. Our goal
is to raise this to order `k + 2` by adding to u a correction in layer
`k + 2`. This gives the transport equation on the cylinder.
-/

namespace Formal

section
variable (r : Rig) (κ : ℝ) (k : ℕ)

def Order (u : WField) (h : HField) : Prop :=
  ∀ c ∈ cyl, Layer r.Ω0 (k + 1) (residual r.b u h) (cz c)

def coeff (ψ : WField) :=
  extend κ (pCorrection (k + 2)) ψ

def correct (u ψ : WField) (z : V 4) : WVal :=
  u z + r.Ω0 z ^ (k + 2) • coeff κ k ψ z

def speed (c : V 4) : ℝ :=
  2 * ((k + 2 : ℕ) : ℝ) * pace r c

def step (R : WField) :=
  lead (depth r) cross (k + 1) (window.read pR R)

def delta (u : WField) (h : HField) (ψ : WField) : WField :=
  residual r.b (correct r κ k u ψ) h - residual r.b u h

def source (u : WField) (h : HField) (c : V 4) : WVal :=
  -(speed r k c)⁻¹ • step r k (residual r.b u h) c

def basis (i : Slot) : WField := fun _ => Pi.single i 1

def col (u : WField) (h : HField) (i : Slot) : WField :=
  step r k (delta r κ k u h (basis i))

def mat (u : WField) (h : HField) (c : V 4) : Transport.Op Slot :=
  Transport.columns (fun i => col r κ k u h i c)

def drift (u : WField) (h : HField) (c : V 4) : Transport.Op Slot :=
  -(speed r k c)⁻¹ • mat r κ k u h c

/-- Solve transport equation with these coefficients. -/
def Solves (u : WField) (h : HField) (ψ : WField) : Prop :=
  Transport.Solves (drift r κ k u h) (source r k u h) ψ

lemma drift_single (u : WField) (h : HField) (c : V 4) (i : Slot) :
    drift r κ k u h c (Pi.single i 1) = -(speed r k c)⁻¹ • col r κ k u h i c := by
  rw [drift, smul_apply, mat, Transport.columns_single]

end

lemma sm_columns {ι : Type} [Fintype ι] {c : V 4}
    {f : ι → V 4 → (ι → ℝ)} (hf : ∀ i, Sm (f i) c) :
    Sm (fun x => Transport.columns (fun i => f i x)) c := by
  have hs : Sm (fun x i => f i x) c := Sm.pi hf
  have h := hs.map Transport.columns
  exact h

lemma cost_columns {ι : Type} [Fintype ι] {c : Hy (V 4)}
    {f : Hy (ι → V 4 → (ι → ℝ))} (hf : ∀ i, Cost 1 (f i) c) :
    Cost 1 (fun x => Transport.columns (fun i => f i x)) c := by
  have hs : Cost 1 (fun x i => f i x) c := Cost.pi hf
  have h := hs.map Transport.columns
  exact h

section
variable {u ψ : WField} {h : HField} {z c : V 4}

def SmoothTrace (ψ : WField) : Prop :=
  ∀ c ∈ cyl, Sm ψ c

lemma smooth_basis (i : Slot) : SmoothTrace (basis i) := fun _ _ => .const

lemma correct_factor (hs : Sm (coeff κ k ψ) z) :
    Factor r.Ω0 (k + 2) (correct r κ k u ψ - u) z (coeff κ k ψ) :=
  ⟨hs, .of_forall fun _ => add_sub_cancel_left ..⟩

lemma correct_cone (hr : r.Good) (κ : ℝ) (k : ℕ) (u ψ : WField) (hz : z ∈ scri) :
    correct r κ k u ψ z = u z := by
  rw [correct, hr.zero _ hz, pow_succ, mul_zero, zero_smul, add_zero]

variable (hr : Collar r κ)
include hr

lemma speed_ne (k : ℕ) (hc : c ∈ cyl) : speed r k c ≠ 0 :=
  mul_ne_zero (by positivity) (hr.band.pace_ne _ hc)

lemma coeff_cyl (k : ℕ) (hs : SmoothTrace ψ) (hc : c ∈ cyl) :
    Sm (coeff κ k ψ) (cz c) :=
  hr.extend_sm _ hs (Clock.ne_zero (cz_mem c)) (cone_mem hc).2

lemma coeff_sm (k : ℕ) (hf : Fast ψ) (hz : z 0 < topTime) :
    Sm (coeff κ k ψ) z := by
  by_cases hn : z = 0
  · subst z
    exact (hr.extend_flat _ hf).sm
  exact hr.extend_sm _ hf.sm hn hz

lemma above (k : ℕ) (u : WField) (hf : Fast ψ) :
    Above u (correct r κ k u ψ) where
  face _ hz :=
    ((correct_factor (coeff_sm hr k hf hz.2)).layer.vanish
      (sm_Ω hr.rig (scri_sub hr.rig hz)) (hr.rig.zero _ hz)).mono (Nat.le_add_left ..)
  tip :=
    ((hr.extend_flat (pCorrection (k+2)) hf).smul
      ((sm_Ω hr.rig (scri_sub hr.rig pole)).pow (k + 2))).congr
      (.of_forall fun _ => add_sub_cancel_left ..)

lemma sm_normalizer (k : ℕ) (hc : c ∈ cyl) :
    Sm (fun y => -(speed r k y)⁻¹) c :=
  ((Sm.const.mul (hr.sm_pace hc)).inv (speed_ne hr k hc)).neg

lemma sm_step (k : ℕ) {R : WField} (hc : c ∈ cyl) (hR : Sm R (cz c)) :
    Sm (step r k R) c :=
  (hr.simple hc).sm_lead ((good_window c).read_sm pR hR) _

variable [ReducedAPI]

lemma base_order (b : Ready r u h) : Order r 0 u h := fun _ hc =>
  hr.face_layer hc ((b.sound _ (cone_mem hc)).residual (b.sm _ (cone_mem hc)))
    fun _ hc => b.zero _ (cone_mem hc)

lemma sm_source (b : Boundary r u h) (k : ℕ) (hc : c ∈ cyl) :
    Sm (source r k u h) c :=
  (sm_normalizer hr k hc).smul
    (sm_step hr k hc ((b.sound _ (cone_mem hc)).residual (b.sm _ (cone_mem hc))))

variable [IndicialAPI] [YMAPI]

lemma delta_layer (b : Boundary r u h) (k : ℕ) (hs : SmoothTrace ψ) (hc : c ∈ cyl) :
    Layer r.Ω0 (k + 1) (delta r κ k u h ψ) (cz c) :=
  let ⟨_, hL⟩ := (b.shell hr hc).indicial (Nat.le_add_left 2 k)
  let ⟨_, h, _⟩ := hL (correct_factor (coeff_cyl hr k hs hc))
  h.layer

lemma sm_col (b : Boundary r u h) (k : ℕ) (hc : c ∈ cyl) (i : Slot) :
    Sm (col r κ k u h i) c :=
  sm_step hr k hc ((delta_layer hr b k (smooth_basis i) hc).sm (hr.face_sm hc))

lemma sm_mat (b : Boundary r u h) (k : ℕ) (hc : c ∈ cyl) :
    Sm (mat r κ k u h) c :=
  sm_columns (sm_col hr b k hc)

lemma sm_drift (b : Boundary r u h) (k : ℕ) (hc : c ∈ cyl) :
    Sm (drift r κ k u h) c :=
  (sm_normalizer hr k hc).smul (sm_mat hr b k hc)

/-- The indicial formula in clock coordinates. -/
lemma indicial (b : Boundary r u h) (k : ℕ) (hs : SmoothTrace ψ) (hc : c ∈ cyl) :
    step r k (delta r κ k u h ψ) c =
      speed r k c • pd 0 ψ c + mat r κ k u h c (ψ c) := by
  obtain ⟨M, hM⟩ := (b.shell hr hc).lead_read (Nat.le_add_left 2 k) (good_window c)
    (hr.simple hc) (b.gradient hr hc)
  have formula (v : WField) (hv : SmoothTrace v) :
      step r k (delta r κ k u h v) c = speed r k c • pd 0 v c + M (v c) := by
    refine (hM (correct_factor (coeff_cyl hr k hv hc))).trans ?_
    rw [coeff, extend_pd _ _ hc (hv _ hc), extend_window _ _ hc]
    rfl
  have he : mat r κ k u h c = M.toContinuousLinearMap := by
    have he : (fun i => col r κ k u h i c) =
        fun i => M.toContinuousLinearMap (Pi.single i 1) := by
      funext i
      rw [col, formula _ (smooth_basis i)]
      unfold basis
      rw [pd_const, smul_zero, zero_add]
      rfl
    rw [mat, he, Transport.columns_of]
  rw [he]
  exact formula ψ hs

omit hr [ReducedAPI] [IndicialAPI] [YMAPI] in
lemma Solves.fast (hp : Solves r κ k u h ψ) : Fast ψ := Transport.Solves.rapid hp

lemma cancel (b : Boundary r u h) (hp : Solves r κ k u h ψ) (hc : c ∈ cyl) :
    step r k (delta r κ k u h ψ) c = -step r k (residual r.b u h) c := by
  rw [indicial hr b k hp.fast.sm hc, Transport.Solves.equation hp hc,
    drift, smul_apply, source, ← smul_add, smul_smul,
    mul_neg, mul_inv_cancel₀ (speed_ne hr k hc), neg_one_smul, neg_add_rev,
    add_assoc, neg_add_cancel, add_zero]

lemma improve (b : Boundary r u h) (o : Order r k u h) (hp : Solves r κ k u h ψ) :
    Order r (k+1) (correct r κ k u ψ) h := by
  let R := residual r.b u h
  let R' := residual r.b (correct r κ k u ψ) h
  have old (x) (hx : x ∈ cyl) : Layer (depth r) (k + 1) (window.read pR R) x :=
    (good_window x).read_layer pR (o x hx)
  have upd (x) (hx : x ∈ cyl) : Layer (depth r) (k + 1) (window.read pR R') x :=
    (good_window x).read_layer pR ((b.shell hr hx).update (Nat.le_add_left ..) (o x hx)
      (correct_factor (coeff_cyl hr k hp.fast.sm hx)).layer)
  have hz (x) (hx : x ∈ cyl) : lead (depth r) cross (k + 1) (window.read pR R') x = 0 := by
    have he : lead (depth r) cross (k + 1) (window.read pR (fun y => R' y - R y)) x =
        -lead (depth r) cross (k + 1) (window.read pR R) x :=
      cancel hr b hp hx
    rw [Lens.read_sub, (upd x hx).coeff_sub (old x hx) (hr.simple hx),
      sub_eq_iff_eq_add, neg_add_cancel] at he
    exact he
  exact fun x hx => (good_window x).layer_of_read pR
    (hr.face.improve hx (upd x hx) (.of_forall hz))

end

/-! ### Scaled bounds for transport coefficients -/

section
variable {u : Hy WField} {h : Hy HField} {q : ℝ} {d w : Hy ℝ} {c : Hy (V 4)}
variable (hr : Collar r κ)
include hr

lemma speed_order (k : ℕ) (hc : Ev (c ∈ cyl)) : speed r k c ≐ 1 := by
  have h : 2 * ((k + 2 : ℕ) : ℝ) ≐ 1 := (Near.const _).orderOne (by positivity)
  simpa only [one_mul] using! h.mul (hr.band.pace_jets c hc).2

lemma cost_normalizer (k : ℕ) (hc : Ev (c ∈ cyl)) :
    Cost 1 (fun y => -(speed r k y)⁻¹) c :=
  (((Cost.std _).mul (hr.cost_pace hc)).inv (speed_order hr k hc).2).neg

lemma cost_step (k : ℕ) {R : Hy WField} (hc : RingPoint q d c)
    (hR : ∀ s : View r q d, Ev (s.z = cz c) → s.Fee pR w R) :
    Cost w (step r k R) c :=
  hr.lead_cost hc.mem (hr.fee_window hc hR) _

lemma cost_source (k : ℕ) (hc : RingPoint q d c)
    (hR : ∀ s : View r q d, s.Fee pR w (residual r.b u h)) :
    Cost w (source r k u h) c :=
  (cost_normalizer hr k hc.mem).smul (cost_step hr k hc (fun s _ => hR s))

variable [SampleAPI]

lemma fee_correction (k : ℕ) {ψ : Hy WField} (s : View r q d)
    (hp : ∀ c : Hy (V 4), RingPoint q d c → Cost w ψ c) :
    s.Fee pW w (fun y => r.Ω0 y ^ (k + 2) • coeff κ k ψ y) :=
  (hr.extend_fee _ s hp).factor

lemma solid_column (k : ℕ) (i : Slot) (s : View r q d)
    (hu : s.Solid u) (hz : Ev (s.z ∈ scri)) :
    s.Solid (correct r κ k u (basis i)) :=
  hu.change (hu.fee.add (fee_correction hr k s (fun _ _ => Cost.std _)))
    (hz.mono fun hz => correct_cone hr.rig κ k _ _ hz)

variable [RefAPI] [ReducedAPI] [Profile] [ProfileAPI]

lemma cost_mat (k : ℕ) (hc : RingPoint q d c)
    (hu : ∀ s : View r q d, s.Solid u)
    (hh : ∀ s : View r q d, s.Fee pH 1 h) :
    Cost 1 (mat r κ k u h) c := by
  apply cost_columns
  intro i
  apply cost_step hr k hc
  intro s he
  have hz : Ev (s.z ∈ scri) :=
    (he.and hc.mem).mono fun hm => hm.1.symm ▸ cone_mem hm.2
  exact ((solid_column hr k i s (hu s) hz).residual_fee (hh s)).sub
    ((hu s).residual_fee (hh s))

lemma cost_drift (k : ℕ) (hc : RingPoint q d c)
    (hu : ∀ s : View r q d, s.Solid u)
    (hh : ∀ s : View r q d, s.Fee pH 1 h) :
    Cost 1 (drift r κ k u h) c :=
  (cost_normalizer hr k hc.mem).smul (cost_mat hr k hc hu hh)

end

section
variable {u : WField} {h : HField} [ReducedAPI] (hr : Collar r κ)
include hr

lemma source_fast (b : Boundary r u h) (k : ℕ) : Fast (source r k u h) where
  sm _ := sm_source hr b k
  decay _ hc he n :=
    cost_source hr k (ring_of hc (.early he)) fun s =>
      s.early_flat pR ⟨mesh_early he, rfl⟩ b.flat n

variable [SampleAPI] [RefAPI] [Profile] [ProfileAPI] [IndicialAPI] [YMAPI]

lemma drift_early (b : Boundary r u h) (k : ℕ) : Transport.Early (drift r κ k u h) :=
  ⟨fun _ => sm_drift hr b k,
    fun c hc he =>
      have e : earlyScale 3.8 (size c) := ⟨mesh_early he, rfl⟩
      cost_drift hr k (ring_of hc (.early he))
        (fun s => s.early_solid e (b.sound 0 pole))
        (fun s => s.early_fee pH e (b.sm 0 pole))⟩

lemma solve (b : Boundary r u h) (k : ℕ) :
    ∃ ψ, Solves r κ k u h ψ :=
  Transport.solve (drift_early hr b k) (source_fast hr b k)

/-! ### Iteration to all orders -/

lemma sequence (bu : Ready r u h) :
    ∃ v ψ : ℕ → WField, v 0 = u ∧
      (∀ n, v (n+1) = correct r κ n (v n) (ψ n)) ∧
      (∀ n, Above u (v n)) ∧
      (∀ n, Solves r κ n (v n) h (ψ n)) ∧
      (∀ n, Order r n (v n) h) := by
  choose! p hp using show ∀ n t, Boundary r t h → ∃ ψ, Solves r κ n t h ψ from
    fun n _ b => solve hr b n
  let v : ℕ → WField :=
    Nat.rec u fun n t => correct r κ n t (p n t)
  have ha (n : ℕ) : Above u (v n) := by
    induction n with
    | zero => exact .refl _
    | succ n ih => exact ih.trans (above hr n _ (hp n _ (bu.toBoundary.above ih)).fast)
  have hb (n) := bu.toBoundary.above (ha n)
  have hs (n) := hp n _ (hb n)
  refine ⟨v, fun n => p n (v n), rfl, fun _ => rfl, ha, hs, fun n => ?_⟩
  induction n with
  | zero => exact base_order hr bu
  | succ n ih => exact improve hr (hb n) ih (hs n)

theorem formal (bu : Ready r u h) :
    ∃ w ψ : WField, Formalized r u h w (correct r κ 0 u ψ) ∧ Solves r κ 0 u h ψ := by
  obtain ⟨v, ψ, rfl, he, ha, hs, ho⟩ := sequence hr bu
  obtain ⟨w, hw⟩ := sum_updates topTime r.Ω0 2 v fun n =>
    ⟨_, fun _ hz => coeff_sm hr n (hs n).fast hz, fun _ => by rw [he, add_comm 2 n, correct]⟩
  have sm {z} (hz : z ∈ scri) := sm_Ω hr.rig (scri_sub hr.rig hz)
  have hl {z} (hz : z ∈ scri) (n) : Layer r.Ω0 (n + 2) (w - v n) z := by
    rw [add_comm]
    exact (hw z hz.2 (sm hz)).2 (hr.rig.zero z hz) n
  have hv {z} (hz : z ∈ scri) (n) := (hl hz n).vanish (sm hz) (hr.rig.zero z hz)
  have aw : Above (v 0) w :=
    ⟨fun _ hz => hv hz 0, .of_vanish fun n =>
      ((ha n).tip.vanish n).chain ((hv pole n).mono (Nat.le_add_right ..))⟩
  refine ⟨w, ψ 0, ?_, hs 0⟩
  rw [← he]
  refine ⟨aw, ha 1, fun _ hz => hv hz 1, fun z hz => ?_⟩
  by_cases hn : z = 0
  · subst z
    exact (bu.toBoundary.above aw).flat
  have hm := slab_of_scri hz hn
  have hc := (zc_mem_cyl hm).mpr hz
  rw [← cz_zc hm]
  exact Shell.final (fun n => (bu.toBoundary.above (ha n)).shell hr hc)
    (fun n => ho n _ hc) (hl (cone_mem hc))

end

/-! ### The first correction: column comparison at the flat models

For control of this correction (the one affecting the second jet)
we prove that both limiting transport systems are triangular with
known diagonal rates. At either end we use a scale plate on which the
system tends smoothly to the constant model. We detect the matrix from
the changes caused by test updates using constant clock-fields, i.e.
precisely the updates used in defining the transport coefficients.
-/

section

/-- Test update as seen in sample coordinates. `D` is the ratio
local clock mesh / fixed sample scale. -/
def probe (f D : V 4 → ℝ) (j : Slot) (x : V 4) : WVal :=
  (f x ^ 2 / D x ^ (4 + (grade j).val)) • Pi.single j 1

def ratio (d : ℝ) (F : V 4 → V 4) (x : V 4) :=
  size (toClock d F x) / d

def response (r : Rig) (q : ℝ) (D : V 4 → ℝ) (j : Slot) : WField :=
  residual (fun _ => r.modelB q) (fun x => r.modelW q + probe (r.quad q) D j x) 0 -
    residual (fun _ => r.modelB q) (fun _ => r.modelW q) 0

lemma act_probe (f D : V 4 → ℝ) (j : Slot) (x : V 4) :
    f x ^ 2 • act (pCorrection 2) (D x)⁻¹ (Pi.single j 1) = probe f D j x := by
  funext i
  by_cases hi : i = j
  · subst i
    simp [probe, act, pCorrection, raise, pW, add_comm (grade j).val, inv_pow, div_eq_mul_inv]
  · simp [probe, act, hi]

lemma response_d [IndicialAPI] [RefAPI] {q : ℝ} {D : V 4 → ℝ} {x : V 4}
    (hr : r.Good) (hx : bil (eta 4) x x = 0) (hd : D x = 1) (hs : Sm D x)
    {j i : Slot} (hi : grade j ≤ grade i) (v : V 4) :
    fderiv ℝ (response r q D j) x v i =
      4 * r.coeff q * (3 - ((4 + (grade j).val : ℕ) : ℝ) * fderiv ℝ D x x) *
      (Pi.single j 1 : WVal) i * fderiv ℝ (r.quad q) x v :=
  let ⟨m, g, t⟩ := RefAPI.model hr q
  IndicialAPI.flat m g t hx hd hs (r.coeff q) j i hi v

lemma read_probe {d : ℝ} {F : V 4 → V 4} {x c : V 4}
    (hc : c ∈ cyl) (hl : (plate d F).Good x) (he : F (d • x) = cz c)
    (u : WField) (j : Slot) :
    (plate d F).read pW (correct r κ 0 u (basis j)) =ᶠ[𝓝 x]
      (plate d F).read pW u + probe ((plate d F).depth r.Ω0) (ratio d F) j := by
  unfold correct
  rw [Lens.read_add]
  filter_upwards [extend_const_germ κ (pCorrection 2) (Pi.single j 1) hc hl he] with y hy
  rw [Pi.add_apply, ← act_probe ((plate d F).depth r.Ω0)]
  refine congrArg (_ + ·) ((Lens.Good.read_factor_eq pW (f := r.Ω0) (n := 2)
    (x := y) (coeff κ 0 (basis j)) hl.nz rfl).trans ?_)
  exact congrArg (_ • ·) hy

end

section

/-! Reading off the first-layer coefficient through a plate of
the same size at a point. -/

variable {x c : V 4}

lemma test_read (hr : Collar r κ) {R : WField} (hc : c ∈ cyl)
    (hR : Layer r.Ω0 1 R (cz c)) {l : Lens} (hl : l.Good x)
    (he : l.k x = cz c) (hd : l.d x = size c) (v : V 4) :
    fderiv ℝ (l.read pR R) x v = fderiv ℝ (l.depth r.Ω0) x v • step r 0 R c := by
  obtain ⟨U, hu⟩ := hR
  have hs : Sm (l.depth r.Ω0) x := hl.depth_sm (he.symm ▸ hr.face_sm hc)
  have hz : l.depth r.Ω0 x = 0 := by
    rw [Lens.depth, he, hr.rig.zero _ (cone_mem hc), zero_div]
  let L := l.read (raise pR 2) U
  have hL : Factor (l.depth r.Ω0) 1 (l.read pR R) x L :=
    hl.read_factor pR (he.symm ▸ hu)
  have hU : step r 0 R c = L x := by
    refine (((good_window c).read_factor pR hu).coeff (hr.simple hc)).trans ?_
    unfold L
    rw [Lens.read, Lens.read, he, hd]
    rfl
  have eR : l.read pR R =ᶠ[𝓝 x] fun y => l.depth r.Ω0 y • L y := by
    simpa only [pow_one] using! hL.eqn
  rw [hU, eR.fderiv_eq, fderiv_fun_smul hs.diff hL.sm.diff, hz, zero_smul, zero_add,
    ContinuousLinearMap.smulRight_apply]

end

section
variable {q : ℝ} {d w : Hy ℝ}

lemma close_probe {f g D : Hy (V 4 → ℝ)} {x : Hy (V 4)} (hf : Close w f g x)
    (hs : Cost 1 D x) (hd : D x ≐ 1) (j : Slot) :
    Close w (probe f D j) (probe g D j) x := by
  unfold probe
  simp only [div_eq_mul_inv, ← inv_pow]
  exact ((hf.pow 2).mul ((hs.inv hd.2).pow _).close).smul (Cost.std _).close

variable [SampleAPI] [RefAPI] [ReducedAPI] [Profile] [ProfileAPI]
variable {u : Hy WField} {h : Hy HField}

omit [SampleAPI] in
lemma compare (s : View r q d) (hs : s.Solid u) (ht : s.Fee pH 1 h)
    {B : Hy BField} {U : Hy WField} (hb : Close w s.b B s.x)
    (hu : Close w (s.l.read pW u) U s.x) (hh : Close w (s.l.read pH h) 0 s.x)
    (hw : w ≺ 1) :
    Close w (s.l.read pR (residual r.b u h)) (residual B U 0) s.x :=
  (hs.stable.residual_close hb.symm hu.symm hh.symm hw).symm.congr
    (hs.read_residual ht) (.of_forall .rfl)

lemma compare_probe (hr : Collar r κ) {ε : Hy ℝ} (p : Controlled r ε u h)
    (s : View r q d) {c : Hy (V 4)} (hc : Ev (c ∈ cyl))
    (he : Ev (s.z = cz c)) (hd : d ≺ 1)
    (hD : Cost 1 (ratio d s.F) s.x) (h1 : ratio d s.F s.x ≐ 1) (j : Slot) :
    Close (error d) (s.l.read pR (delta r κ 0 u h (basis j)))
      (response r q (ratio d s.F) j) s.x := by
  obtain ⟨hb, hu, hh⟩ := p.model s hd
  have hs := p.solid s
  have ht := (p.hg s).left
  have hz : Ev (s.z ∈ scri) := (he.and hc).mono fun hm => hm.1.symm ▸ cone_mem hm.2
  have hnew := solid_column hr 0 j s hs hz
  have hprobe := close_probe (s.depth_end hd) hD h1 j
  have hp : Close (error d) (s.l.read pW (correct r κ 0 u (basis j)))
      (fun x => r.modelW q + probe (r.quad q) (ratio d s.F) j x) s.x := by
    refine (hu.add hprobe).congr ?_ (.of_forall .rfl)
    filter_upwards [hc, he, s.good] with _ hc he hl
    exact read_probe hc hl he u j
  refine ((compare s hnew ht hb hp hh (error_tiny hd)).sub
    (compare s hs ht hb hu hh (error_tiny hd))).congr ?_ (.of_forall .rfl)
  exact .of_forall (.of_forall fun _ => act_sub ..)

end

section

def raw (r : Rig) (q : ℝ) (j i : Slot) : ℝ :=
  4 * r.coeff q * (3 - ((4 + (grade j).val : ℕ) : ℝ) * 1) * (Pi.single j 1 : WVal) i

lemma near_response [IndicialAPI] [RefAPI] (hr : r.Good) {q : ℝ} {D : Hy (V 4 → ℝ)}
    {x : Hy (V 4)} (hx : Ev (bil (eta 4) x x = 0)) (hd : Ev (D x = 1))
    (hs : Ev (Sm D x)) (hn : Near (𝓝 1) (fderiv ℝ D x x))
    {j i : Slot} (hi : grade j ≤ grade i)
    {v : V 4} {a : ℝ} (ha : Near (𝓝 a) (fderiv ℝ (r.quad q) x v)) :
    Near (𝓝 (raw r q j i * a)) (fderiv ℝ (response r q D j) x v i) := by
  refine ((((Near.const _).mul ((Near.const 3).sub ((Near.const _).mul hn))).mul
    (Near.const _)).mul ha).congr ?_
  filter_upwards [hx, hd, hs] with _ hx hd hs
  exact (response_d hr hx hd hs hi v).symm

lemma near_cancel {x y v : Hy ℝ} {a b : ℝ}
    (hx : Near (𝓝 a) x) (ha : a ≠ 0) (hy : Near (𝓝 (b * a)) y)
    (he : Ev (y = x * v)) : Near (𝓝 b) v := by
  have h := hy.div hx ha
  rw [mul_div_cancel_right₀ _ ha] at h
  refine h.congr ?_
  filter_upwards [he, hx.ev_ne (.const _) ha] with _ he hn
  rw [he, mul_div_cancel_left₀ _ hn]

lemma near_of_sub {x : Hy ℝ} {a : ℝ} (h : x - a ≺ 1) : Near (𝓝 a) x := by
  simpa only [sub_add_cancel, zero_add] using (near_zero_iff.mpr h).add (.const a)

lemma ratio_eq {F : V 4 → V 4} {x c : V 4} (he : F (size c • x) = cz c) :
    ratio (size c) F x = 1 := by
  rw [ratio, toClock, he, zc_cz, size, div_self (mesh_pos _).ne']

def paceLimit (r : Rig) (q : ℝ) := if q = 3.8 then r.coeff q else -r.coeff q

def slope (q : ℝ) (j : Slot) : ℝ :=
  if q = 3.8 then 1 + (grade j).val else -(1 + ((grade j).val : ℝ))

lemma slope_raw [SampleAPI] (hr : r.Good) (q : ℝ) (j i : Slot) :
    -(4 * paceLimit r q)⁻¹ * raw r q j i = slope q j * (Pi.single j 1 : WVal) i := by
  have hn := (SampleAPI.model hr q).2.2.2
  unfold raw paceLimit slope
  push_cast
  split <;> field_simp <;> ring

lemma slope_early (j : Slot) : slope 3.8 j < 3.8 := by
  have h : (grade j).val ≤ 2 := Nat.le_of_lt_succ (grade j).isLt
  rw [slope, ite_eq_left rfl]
  exact lt_of_le_of_lt (add_le_add le_rfl (show ((grade j).val : ℝ) ≤ 2 by exact_mod_cast h))
    (by norm_num)

lemma slope_late (j : Slot) : slope 0.8 j < -0.8 := by
  rw [slope, ite_eq_right (by norm_num)]
  exact neg_lt_neg (lt_of_lt_of_le (show (0.8:ℝ) < 1 by norm_num)
    (le_add_of_nonneg_right (by positivity)))

end

/-! ### Triangularity and completion of estimates -/

variable [SampleAPI] [RefAPI] [ReducedAPI] [Profile] [ProfileAPI] [IndicialAPI] [YMAPI]
variable {ε : Hy ℝ} {u : Hy WField} {h : Hy HField}

section
variable (hr : Collar r κ) (b : Ev (Boundary r u h)) (p : Controlled r ε u h)
include hr b p

lemma near_col {q : ℝ} {c : Hy (V 4)}
    (hc : Ev (c ∈ cyl)) (hf : Fits q (c 0)) (hd : size c ≺ 1)
    {j i : Slot} (hi : grade j ≤ grade i) :
    Near (𝓝 (paceLimit r q)) (pace r c) ∧
    Near (𝓝 (raw r q j i)) (col r κ 0 u h j c i) := by
  have ring := ring_of hc hf
  obtain ⟨s, he⟩ := hr.view ring
  obtain ⟨hx, ht, hn⟩ := hr.band.ends c hc s.sample he hd
  refine ⟨near_of_sub ht, ?_⟩
  obtain ⟨v, a, ha, hv⟩ := s.quad_test
  have hD : Cost 1 (ratio (size c) s.F) s.x := hr.mesh_ratio ring s.sample he
  have h1 : Ev (ratio (size c) s.F s.x = 1) := he.mono (fun he => ratio_eq he)
  have hresp := near_response hr.rig hx h1 hD.sm (near_of_sub hn) hi hv
  have hdiff := compare_probe hr p s hc he hd hD (.of_ev_eq h1) j
  have hdep := s.depth_end hd
  have hw := error_tiny hd
  have hleft := ((hdiff.fderiv.map (ContinuousLinearMap.apply ℝ WVal v)).apply i).near hw hresp
  have hscale := (hdep.fderiv.map (ContinuousLinearMap.apply ℝ ℝ v)).near hw hv
  refine near_cancel hscale ha hleft ?_
  filter_upwards [hc, b, he, s.good] with _ hc b he hl
  exact congrFun
    (test_read hr hc (delta_layer hr b 0 (smooth_basis j) hc) hl he rfl v) i

lemma damped {q a : ℝ} {c : Hy (V 4)} (hc : Ev (c ∈ cyl)) (hf : Fits q (c 0))
    (hd : size c ≺ 1) (hs : ∀ j, slope q j < a) (L : Transport.Op Slot)
    (hL : Near (𝓝 L) (drift r κ 0 u h c)) :
    Transport.Damped pW a L := by
  apply Transport.damped_of_triangle (slope q) hs
  intro j i hi
  obtain ⟨ht, hm⟩ := near_col hr b p hc hf hd (j := j) (i := i) hi
  have h4 : Near (𝓝 (4 * paceLimit r q)) (speed r 0 c) := by
    norm_num [speed]
    exact (Near.const 4).mul ht
  have hne := h4.orderOne_iff.mp (speed_order hr 0 hc)
  rw [← slope_raw hr.rig]
  refine ((hL.clm_apply (.const _)).apply i).unique ?_
  refine ((h4.inv hne).neg.mul hm).congr (.of_forall ?_)
  intro
  rw [drift_single]
  rfl

lemma safe : Transport.Safe (drift r κ 0 u h) (fun _ => True) pW 3.8 0.8 where
  past _ _ := trivial
  cost c hc :=
    let ⟨_, hf⟩ := exists_fits (c 0)
    cost_drift hr 0 (ring_of hc.1 hf) p.solid fun s => (p.hg s).left
  early _ hc he := damped hr b p hc.1 (.early he) (mesh_early he) slope_early
  late _ hc he := damped hr b p hc.1 (.late he) (mesh_late he) slope_late

/-- All-orders estimate for a second-jet representative. -/
lemma control_first {ψ : Hy WField} (hp : Ev (Solves r κ 0 u h ψ)) :
    PrepBounds r ε (correct r κ 0 u ψ) h := by
  intro q d F x hs
  let s : View r q d := ⟨F, x, hr.rig, hs⟩
  refine ⟨(p.hg s).diff.cost.jet, fun _ => ?_⟩
  have hw : ε * d ^ q ≲ 1 := by simpa using p.bound.mul hs.rpow_bound
  refine ((p.wg s).shift (fee_correction hr 0 s ?_) hw).diff.cost.jet
  intro c hc
  refine ((safe hr b p).cost_solution (ε := ε) (g := source r 0 u h) hp ?_
    ⟨hc.mem, trivial⟩).mono (Bound.mul .rfl hc.weight.2)
  intro y hy
  obtain ⟨_, hf⟩ := exists_fits (y 0)
  have ring := ring_of hy.1 hf
  exact (cost_source hr 0 ring (fun s => p.residual_fee s)).mono (Bound.mul .rfl ring.weight.1)

end

end Formal

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.SE
