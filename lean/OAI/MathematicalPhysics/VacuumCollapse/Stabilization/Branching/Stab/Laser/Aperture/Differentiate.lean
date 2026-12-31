module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Aperture.Velocity
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.FillVelocity
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Wiring
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabCuspPlayer
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.AnalysisCompactIntegral
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Aperture.Differentiate

open scoped Names

open_stabilization_methods

/-!
# Differentiation of a high-quality nonlinear path

Provider for `VelocityAPI`; part of the proof of the approximate solution
arc stage (Hl; cf. Hl3.1).

The path itself and nilpotent requests are given; we solve here the
problem of producing genuine first variations with the required
regularity, accuracy and consistency. We take ordinary pointwise path
derivatives. The hypotheses include two spare orders of *joint*
path/spacetime estimates where the target Banach-type regularity is
specified.

* First check all differentiation identities on ordinary paths. This
  includes differentiation of sensors and feedback (we need good body
  values on the locus), of the slot law with its moving tip readout
  (commute spatial jets using joint regularity), and of playback with
  varying tape (we require the page path to have chord jets at a high
  gauge; see `send_line`). We don't need complicated high-order playback
  estimates: `rem` along the given nonlinear path is assumed to have
  high joint estimates already, so we need only a pointwise derivative
  formula for playback at each fixed spacetime point. `Travel` gathers
  ordinary path hypotheses, and `turn` is our velocity.
* From the external (`Cradle`) hypotheses, construct the ordinary path
  hypotheses, page jets and the other required estimates. We rely on
  `Fill.Velocity` calculus; in particular `Rides` (second order chord
  control) is useful here. We apply the ordinary results, in particular
  identifying the high-regularity linearized remainder with the
  pointwise velocity of the remainder. This gives a `Round`.
-/

set_option autoImplicit false

noncomputable section

section
open scoped Extensions.Matrix SmoothBranching.Ultra.Grow SmoothBranching.Ultra.UPar
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open Set Filter Branching.Ultra SmoothBranching.Ultra Branching.EAlg SmoothBranching.EAlg Fill Branching.Ha SmoothBranching.Ha Branching.WJ SmoothBranching.WJ
open scoped Topology ContDiff
open scoped Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.Weyl.Fast
sb_fix_matrix

section ordinary

variable {P X Y : Type}
variable [NormedAddCommGroup P] [NormedSpace ℝ P]
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {p v : P}

/-! ### Path differentiation under feedback -/

section feedback
open SmoothBranching.Extensions

open MeasureTheory

lemma push_const_add (b : Y) {f : P → Y} {a : Y} (h : Push p v f a) :
    Push p v (fun q => b + f q) a :=
  zero_add a ▸ (Push.const b).add h

lemma push_add_const {f : P → Y} {a : Y} (h : Push p v f a) (b : Y) :
    Push p v (fun q => f q + b) a :=
  add_zero a ▸ h.add (Push.const b)

lemma push_sum {I : Type} (S : Finset I) {f : P → I → Y} {a : I → Y}
    (h : ∀ i, Push p v (fun q => f q i) (a i)) :
    Push p v (fun q => ∑ i ∈ S, f q i) (∑ i ∈ S, a i) := by
  classical
  induction S using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using (Push.const (0 : Y) (p := p) (v := v))
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

lemma push_smul {f : P → ℝ} {a : ℝ} (h : Push p v f a) (y : Y) :
    Push p v (fun q => f q • y) (a • y) :=
  h.map (ContinuousLinearMap.toSpanSingleton ℝ y)

lemma push_integral [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    {K : Set X} (hK : IsCompact K)
    {f : P → X → ℝ} {a : X → ℝ}
    (hc : ∀ x ∈ K, ContDiffAt ℝ 1 (fun z : P × X => f z.1 z.2) (p, x))
    (h : ∀ x ∈ K, Push p v (fun q => f q x) (a x)) :
    Push p v (fun q => ∫ x in K, f q x ∂μ) (∫ x in K, a x ∂μ) := by
  have H := hasFDerivAt_setIntegral_compact (μ := μ) hK (f := f) hc
  have hd : ContinuousOn (fun x => fderiv ℝ (fun q => f q x) p) K := by
    intro x hx
    have hd : ContDiffAt ℝ 0 (fun x => fderiv ℝ (fun q => f q x) p) x :=
      ContDiffAt.fderiv (f := fun x q => f q x)
        ((hc x hx).comp (x, p) (contDiffAt_snd.prodMk contDiffAt_fst))
        contDiffAt_const (by simp)
    exact hd.continuousAt.continuousWithinAt
  refine ⟨H.differentiableAt, ?_⟩
  rw [H.fderiv, ContinuousLinearMap.integral_apply (hd.integrableOn_compact hK)]
  exact setIntegral_congr_fun hK.measurableSet (fun x hx => (h x hx).val)

variable {n : ℤ} {span : ℝ}

def Motion (p v : P) (f : P → Ground X) (a : Ground X) (z : V 4) :=
  ContDiffAt ℝ 1 (spread f) (p, z) ∧
  Push p v (fun q => (f q).uncurry z) (a.uncurry z)

lemma push_sample {f : P → Ground ℝ} {a : Ground ℝ}
    (h : ∀ z ∈ window span n, Motion p v f a z) :
    Push p v (fun q => sample span n (f q)) (sample span n a) := by
  have hc (t) (ht : t ∈ first span n) (x) (hx : x ∈ cube) :
      ContDiffAt ℝ 1 (fun z : (P × ℝ) × V 3 => f z.1.1 z.1.2 z.2) ((p, t), x) := by
    have := (h _ (tx_mem_window.mpr ⟨ht, hx⟩)).1.comp ((p, t), x)
      (contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.tx contDiffAt_snd))
    simpa only [Function.comp_def, spread, Function.uncurry, Ground.uncurry_tx] using this
  unfold sample
  apply push_integral isCompact_Icc
  · intro t ht
    exact contDiffAt_setIntegral_compact (f := fun (z : P × ℝ) x => f z.1 z.2 x)
      isCompact_cube (hc t ht) (by simp)
  · intro t ht
    apply push_integral isCompact_cube
    · exact fun x hx => (hc t ht x hx).comp (p, x)
        ((contDiffAt_fst.prodMk contDiffAt_const).prodMk contDiffAt_snd)
    · intro x hx
      simpa only [Ground.uncurry_tx] using (h _ (tx_mem_window.mpr ⟨ht, hx⟩)).2

lemma push_sensor {I : Type} [Fintype I] {g a : Ground (I → ℝ)} {f : P → Ground (I → ℝ)}
    (hg : ContDiff ℝ 1 g.uncurry) (h : ∀ z ∈ footprint g, Motion p v f a z) :
    Push p v (fun q => sample span n (fun t x => g t x ⬝ᵥ f q t x))
      (sample span n (fun t x => g t x ⬝ᵥ a t x)) := by
  apply push_sample
  intro z hz
  by_cases hs : z ∈ footprint g
  · obtain ⟨hc, hp⟩ := h z hs
    exact ⟨(hg.contDiffAt.comp _ contDiffAt_snd).dotProduct hc,
      hp.map (dotProductBilin ℝ ℝ (g.uncurry z)).toContinuousLinearMap⟩
  · have he := eventually_zero_of_notMem_footprint hz.2 hs
    constructor
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [(continuous_snd.tendsto (p, z)).eventually he] with u hu
      change g.uncurry u.2 ⬝ᵥ _ = _
      rw [hu, Pi.zero_apply, zero_dotProduct]
    · change Push p v (fun q => g.uncurry z ⬝ᵥ (f q).uncurry z)
        (g.uncurry z ⬝ᵥ a.uncurry z)
      simp only [he.self_of_nhds, Pi.zero_apply, zero_dotProduct]
      exact Push.const 0

lemma push_bank (count : ℕ) (wire : ℕ → Ground Y) (u : P → Slots ℝ) {du : Slots ℝ}
    (h : ∀ i n, Push p v (fun q => u q n i) (du n i)) (t : ℝ) (x : V 3) :
    Push p v (fun q => Ha.push span count wire (u q) t x)
      (Ha.push span count wire du t x) := by
  unfold Ha.push
  exact push_sum _ (fun i => push_smul (h i _) _)

lemma push_collect {s : Scene} (hs : s.Smooth 1) {u : P → Ground (Ten ℝ)} {du}
    {c : P → Ground (Vec ℝ)} {dc}
    (hu : ∀ z, Motion p v u du z)
    (hc : ∀ z ∈ s.setup.sensors, Motion p v c dc z)
    (t : ℝ) (x : V 3) :
    Push p v (fun q => s.act (s.collect (u q) (c q)) t x) (s.act (s.collect du dc) t x) := by
  simp only [Scene.act, Pi.add_apply]
  refine Push.add (.add (.add ?_ ?_) ?_) ?_
  · exact push_bank _ _ (fun q => s.setup.readX (u q))
      (fun i _ => push_sensor (hs.setup.recvX i).cd (fun z _ => hu z)) t x
  · exact push_bank _ _ (fun q => s.setup.readC (c q))
      (fun i _ => push_sensor (hs.setup.recvC i).cd
        (fun z hz => hc z (s.setup.recvC_subset i hz))) t x
  · exact push_bank _ _ (fun q => s.setup.readA (u q))
      (fun i _ => push_sensor (hs.setup.recvA i).cd (fun z _ => hu z)) t x
  · exact push_smul (push_sensor hs.paint.recv.cd (fun z _ => hu z)) _

variable {s : Scene} {z : V 4} {u : P → Ground (Ten ℝ)}

lemma spread_cd_j1 {f : P → Ground X} (h : ContDiffAt ℝ 3 (spread f) (p, z)) :
    ContDiffAt ℝ 1 (spread (fun q => (f q).j1)) (p, z) := by
  simp only [spread, Ground.uncurry_j1]
  exact (h.of_le (by decide)).prodMk
    (contDiffAt_pi.mpr fun i => d2_cd _ (h.of_le (by decide)))

lemma motion_C (hs : s.Smooth (1+1)) (hu : ContDiffAt ℝ 3 (spread u) (p, z))
    (good : Reduced.Good ((u p).uncurry z)) :
    Motion p v (fun q => s.localC (u q)) (s.dlocalC (u p) (gdv u p v)) z := by
  have hc : ContDiffAt ℝ 1 orthodox.C (s.envBase.uncurry z, (u p).j1.uncurry z) :=
    Reduced.C_cd contDiffAt_id good
  exact ⟨hc.comp (f := fun q : P × V 4 =>
      (s.envBase.uncurry q.2, (u q.1).j1.uncurry q.2)) _
      ((hs.envBase.cd.contDiffAt.comp _ contDiffAt_snd).prodMk (spread_cd_j1 hu)),
    ((Push.const _).pair (spread_push_j1 hu)).comp (hc.differentiableAt one_ne_zero)⟩

variable (hs : s.Smooth (1+1)) (hu : ∀ z, ContDiffAt ℝ 3 (spread u) (p, z))
  (good : ∀ z ∈ s.setup.sensors, Reduced.Good ((u p).uncurry z))
include hs hu good

lemma push_env (x : V 4) :
    Push p v (fun q => (s.env (u q)).uncurry x)
      ((s.denv (u p) (gdv u p v)).uncurry x) := by
  have hm (z) : Motion p v u (gdv u p v) z :=
    ⟨(hu z).of_le (by decide), spread_push ((hu z).differentiableAt (by decide))⟩
  change Push _ _ _ (s.act (orthodox.dsignals _ _ _) (x 0) (sp x))
  rw [Doctrine.dsignals_eq]
  simp only [Scene.env, Doctrine.env, Doctrine.signals_eq, Scene.act_add,
    Ground.uncurry, Pi.add_apply]
  exact push_const_add _ (push_add_const (push_collect (hs.of_le (by decide)) hm
    (fun z hz => motion_C hs (hu z) (good z hz)) _ _) _)

lemma push_F (hz : Reduced.Good ((u p).uncurry z)) :
    Push p v (fun q => (s.F (u q)).uncurry z)
      ((s.dF (u p) (gdv u p v)).uncurry z) := by
  have hc : ContDiffAt ℝ 1 orthodox.form.resid ((s.state (u p)).uncurry z) :=
    Reduced.form_resid_cd contDiffAt_id hz
  exact ((push_env hs hu good z).pair (spread_push_j2 (hu z))).comp
    (hc.differentiableAt one_ne_zero)

end feedback

/-! ### Variation of tip jets and slot law -/

lemma push_id : Push p v (fun q => q) v :=
  ⟨differentiableAt_id, by rw [fderiv_fun_id]; rfl⟩

/-- Motion of sliced functions under parameter differentiation. -/
structure Move (p v : P) (n : ℕ) (f : P → X → Y) (a : X → Y) : Prop where
  cd (x : X) : ContDiffAt ℝ (n+1 : ℕ) (Function.uncurry f) (p, x)
  push (x : X) : Push p v (fun q => f q x) (a x)

namespace Move

variable {n : ℕ} {f : P → X → Y} {a : X → Y}

theorem of_cd (h : ∀ x, ContDiffAt ℝ (n+1 : ℕ) (Function.uncurry f) (p, x)) :
    Move p v n f (dv f p v) :=
  ⟨h, fun x => ⟨((h x).differentiableAt (by simp)).comp (f := fun q => (q, x)) p
    (differentiableAt_id.prodMk (differentiableAt_const _)), rfl⟩⟩

theorem of_le (h : Move p v n f a) {m : ℕ} (le : m ≤ n) : Move p v m f a :=
  ⟨fun x => (h.cd x).of_le (by exact_mod_cast Nat.succ_le_succ le), h.push⟩

theorem dif (h : Move p v n f a) (x : X) :
    DifferentiableAt ℝ (Function.uncurry f) (p, x) :=
  (h.cd x).differentiableAt (by simp)

theorem eq (h : Move p v n f a) :
    Fill.velocity (Function.uncurry f) p v = a :=
  funext fun x => (dv_eq (h.dif x)).symm.trans (h.push x).val

theorem cd_a (h : Move p v n f a) (x : X) : ContDiffAt ℝ n a x := by
  rw [← h.eq]
  exact (((h.cd x).fderiv_right (m := (n : ℕ∞ω)) (by simp)).clm_apply
    contDiffAt_const).comp x (contDiffAt_const.prodMk contDiffAt_id)

theorem slide (h : Move p v n f a) {g : P → X} {b : X} (hg : Push p v g b) :
    Push p v (fun q => f q (g q)) (a (g p) + fderiv ℝ (f p) (g p) b) := by
  let D := fderiv ℝ (Function.uncurry f) (p, g p)
  have h₁ : D (v, 0) = a (g p) := congrFun h.eq _
  have h₂ : fderiv ℝ (f p) (g p) b = D (0, b) :=
    (((Push.const p).pair push_id).comp (h.dif (g p))).val
  rw [← h₁, h₂, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
  exact (push_id.pair hg).comp (h.dif (g p))

theorem dir (h : Move p v (n+1) f a) (w : X) :
    Move p v n (fun q x => fderiv ℝ (f q) x w) (fun x => fderiv ℝ a x w) where
  cd x := d2_cd w (by simpa only [Nat.cast_add, Nat.cast_one] using h.cd x)
  push x := by
    rw [← h.eq]
    exact (push_d2 ((h.of_le (Nat.succ_pos n)).cd x) v w).restrict_left

variable {f : P → V 4 → Y} {a : V 4 → Y}

theorem many {l : List (Fin 4)} (h : Move p v n f a) {m : ℕ} (hm : m + l.length ≤ n) :
    Move p v m (fun q => pds l (f q)) (pds l a) := by
  induction l generalizing m with
  | nil => exact h.of_le hm
  | cons i l ih =>
    rw [List.length_cons] at hm
    exact (ih (by omega : m + 1 + l.length ≤ n)).dir (Pi.single i 1)

theorem slide_jar (h : Move p v n f a) {g : P → V 4} {b} (hg : Push p v g b) :
    Push p v (fun q => jar n (f q) (g q))
      (jar n a (g p) + (jar (n+1) (f p) (g p)).step b) := by
  have hj : Move p v 0 (fun q => jar n (f q)) (jar n a) :=
    { cd := fun x => Jar.cd_param (by simpa [add_comm] using h.cd x)
      push := fun x => Push.pi fun s =>
        (h.many (l := s.val.toList) (m := 0) (by simpa using Taylor.mem_through.mp s.property)).push x }
  rw [← Jar.fd_jar (f := f p) ((h.cd (g p)).comp _ (contDiffAt_const.prodMk contDiffAt_id))]
  exact hj.slide hg

end Move

open Branching.Cusp SmoothBranching.Cusp Branching.Frame SmoothBranching.Ultra.Frame SmoothBranching.Frame
open scoped SmoothBranching.FastInstances.Normed Cusp.Fast

variable {θ : Turf}

/-- Motion data for the tip, globally smooth fields. -/
structure Sliding (p v : P) (i : P → Input θ) (d : Input θ) : Prop where
  rates : Push p v (fun q => (i q).r) d.r
  slots : Move p v 1 (fun q => (i q).q) d.q
  u : Move p v (depth θ) (fun q => (i q).u.uncurry) d.u.uncurry
  s : Move p v (depth θ) (fun q => (i q).s.uncurry) d.s.uncurry

namespace Sliding

variable {i : P → Input θ} {d : Input θ}
  (h : Sliding p v i d)
include h

theorem tip (t : ℝ) : Push p v (fun q => (i q).tip t) ((d.frame t).pt 0) := by
  have hf : Push p v (fun q => (i q).frame t) (d.frame t) :=
    (h.slots.push t).map (ContinuousLinearMap.fst ..)
  have hx := hf.map ((Slot.lin_X 0).mk' _).toContinuousLinearMap
  exact ((Push.const t).pair hx).map (txCLE 3).toContinuousLinearMap

theorem view (t : ℝ) : Push p v (fun q => (i q).view t) ((i p).dview d t) :=
  h.rates.pair ((h.slots.push t).pair (h.u.slide (h.tip t)))

theorem g : Move p v (depth θ) (fun q => (i q).g) d.g :=
  ⟨fun x => (h.s.cd x).prodMk (h.u.cd x), fun x => (h.s.push x).pair (h.u.push x)⟩

theorem lens (t : ℝ) :
    Push p v (fun q => (i q).lens (depth θ) t) ((i p).dlens d (depth θ) t) :=
  h.rates.pair ((h.slots.push t).pair (h.g.slide_jar (h.tip t)))

variable [Engine] [LocatorAPI]

theorem field (valid : θ.Valid) (fine : (i p).Fine univ) (t : ℝ) :
    Push p v (fun q => (i q).field t) ((i p).dfield d t) := by
  rw [LocatorAPI.dfield (h.g.cd_a _)]
  simp only [LocatorAPI.field]
  exact (h.lens t).comp ((LocatorAPI.smooth valid (fine.lens (mem_univ t))).differentiableAt (by simp))

theorem dlaw (valid : θ.Valid) (fine : (i p).Fine univ)
    (law : ∀ᶠ q in 𝓝 p, (i q).Law univ) :
    (i p).DLaw d univ := by
  intro t ht
  have hp := (h.slots.dir (n := 0) 1).push t
  have hp' : Push p v (fun q => (i q).field t) (fderiv ℝ d.q t 1) :=
    hp.congr (law.mono fun q hq => (hq t ht).deriv.symm)
  rw [← (h.field valid fine t).val, hp'.val]
  exact ((h.slots.cd_a t).differentiableAt (by simp)).hasFDerivAt.hasDerivAt

end Sliding

/-! ### Variation of the playback at fixed spacetime points -/

section playback

/-- Two-input chain rule with linear first slot. The second input is sampled
along the actual line in the varying-first-input term. -/
lemma swing {A Z : Type} [AddCommGroup A] [Module ℝ A]
    (L : A →ₗ[ℝ] Z → Y) (g : P → Z) (a : P → A) (da) {y z}
    (h₁ : HasLineDerivAt ℝ (fun q => L (a p) (g q)) y p v)
    (h₂ : Tendsto (fun t => L (rise a da (p, v, t)) (g (p + t • v))) (𝓝[≠] 0) (𝓝 z)) :
    HasLineDerivAt ℝ (fun q => L (a q) (g q)) (y+z) p v := by
  rw [HasLineDerivAt, hasDerivAt_iff_tendsto_slope] at h₁ ⊢
  apply (h₁.add h₂).congr'
  filter_upwards [self_mem_nhdsWithin] with t (hne : t ≠ 0)
  simp only [rise, ite_eq_right hne, slope_def_module, tip, map_smul, map_sub,
    Pi.smul_apply, Pi.sub_apply, sub_zero, zero_smul, add_zero, ← smul_add]
  rw [add_comm (_ - _) (_ - _), sub_add_sub_cancel]

def cost (θ : Turf) : ℕ := θ.S ^ 4 + θ.μ

lemma pushed_line {f : P → Y} {a} (h : Push p v f a) : HasLineDerivAt ℝ f a p v :=
  h.val ▸ h.dif.hasFDerivAt.hasLineDerivAt v

variable [Engine]

/-- Emit from the primitive with repeated playback. -/
def send (θ : Turf) (cut T : ℝ) : Page →ₗ[ℝ] Sample θ → Ten ℝ :=
  (emit θ cut T).comp (LinearMap.pi (fun _ => (Page.long θ).toLinearMap))

variable [EmitAPI] {cut T R : ℝ} {w : View θ}
  (valid : θ.Valid) (hT : 0 < T)
include valid hT

theorem send_diff (hw : w.Well cut) (a : Page) (x : V 4) :
    DifferentiableAt ℝ (send θ cut T a) (x, w) :=
  (EmitAPI.cd valid hT (plays_three valid _ _) hw x).differentiableAt (by simp)

theorem send_bound (hw : w.Well cut) (hR : 0 < R) (x : V 4) :
    ∃ C, ∀ᶠ w' in 𝓝 w, ∀ a, Page.In R a →
      ‖send θ cut T a (x, w')‖ ≤ C * Weyl.size (cost θ) a := by
  have op : IsOpen {y : View θ | y.Well cut} :=
    isOpen_iff_mem_nhds.mpr fun _ hy => View.Well.eventually hy
  obtain ⟨K, hK, hx, h⟩ := exists_compact_subset op hw
  have h0 : Reach θ 0 0 := by
    have : (100 : ℝ) ≤ θ.S := by upar at valid.tower
    refine ⟨le_rfl, by norm_num, ?_⟩
    push_cast; linarith
  obtain ⟨C, hC⟩ := EmitAPI.bound valid hT hR hK (cut := cut) (fun _ hy => h hy) h0
  refine ⟨C, ?_⟩
  filter_upwards [mem_interior_iff_mem_nhds.mp hx] with y hy a ha
  have ht : Cusp.tape θ T 0 R (fun _ => Page.long θ a) (Weyl.size (cost θ) a) :=
    (tape_valid ..).mono (tape_const (ha.long θ) le_rfl) (Weyl.size_Dv ..)
  simpa only [norm_iteratedFDeriv_zero, zero_mul, Real.exp_zero, mul_one] using!
    hC y hy x _ _ ht 0 le_rfl

theorem send_cont {F : Filter ℝ} {a : ℝ → Page} {b} {g : ℝ → View θ}
    (hw : w.Well cut) (hg : Tendsto g F (𝓝 w)) (hR : 0 < R)
    (hin : ∀ᶠ t in F, Page.In R (a t - b)) (ha : (Page.gauge (cost θ)).Tendsto a F b)
    (x : V 4) :
    Tendsto (fun t => send θ cut T (a t) (x, g t)) F (𝓝 (send θ cut T b (x, w))) := by
  obtain ⟨C, hC⟩ := send_bound valid hT hw hR x
  have hb : Tendsto (fun t => send θ cut T b (x, g t)) F (𝓝 (send θ cut T b (x, w))) :=
    (send_diff valid hT hw b x).continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds hg)
  have hs : Tendsto (fun t => Weyl.size (cost θ) (a t - b)) F (𝓝 0) := by
    apply tendsto_order.2
    exact ⟨fun u hu => .of_forall (fun _ => hu.trans_le (Weyl.size_nonneg ..)),
      fun v hv => (ha (v/2) (half_pos hv)).mono fun t h =>
        lt_of_le_of_lt h (half_lt_self hv)⟩
  have hd : Tendsto (fun t => send θ cut T (a t - b) (x, g t)) F (𝓝 0) :=
    squeeze_zero_norm' (by
      filter_upwards [hg.eventually hC, hin] with _ hc hi
      exact hc _ hi) (by simpa using hs.const_mul C)
  simpa only [map_sub, Pi.sub_apply, sub_add_cancel, zero_add] using hd.add hb

theorem send_line {a : P → Page} {da} {D} (hj : Jets (Page.gauge (cost θ)) D a da)
    (hp : p ∈ D) {g : P → View θ} {dw} (hw : (g p).Well cut) (hg : Push p v g dw)
    (hR : 0 < R) (ha : ∀ᶠ q in 𝓝 p, Page.In R (a q)) (hd : Page.In R (da p v))
    (x : V 4) :
    HasLineDerivAt ℝ (fun q => send θ cut T (a q) (x, g q))
      (fderiv ℝ (send θ cut T (a p)) (x, g p) (0, dw) + send θ cut T (da p v) (x, g p)) p v := by
  have h₁ := pushed_line (((Push.const x).pair hg).comp (send_diff valid hT hw (a p) x))
  have hr : Tendsto (fun t : ℝ => (p, v, t)) (𝓝[≠] 0) (𝓝 (p, v, 0)) :=
    (continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_id)).mono_left
      nhdsWithin_le_nhds
  have ht : Tendsto (fun t : ℝ => p + t • v) (𝓝[≠] 0) (𝓝 p) := (tip_tendsto p v).comp hr
  have h₂ := send_cont valid hT hw (hg.dif.continuousAt.tendsto.comp ht) hR
    (a := fun t => rise a da (p, v, t))
    (by
      filter_upwards [ht.eventually ha, self_mem_nhdsWithin] with t hs (hne : t ≠ 0)
      simp only [rise, ite_eq_right hne]
      exact (((hs.sub ha.self_of_nhds).smul _).sub hd))
    (fun ε hε => hr.eventually (hj.slope p hp v ε hε)) x
  exact swing (send θ cut T) (fun q => (x, g q)) a da h₁ h₂

end playback

/-! ### Ordinary path -/

/-- Velocity of a page (fallback to default if the pointwise velocity
isn't itself a page). -/
def turnPage (f : P → Page) (p v : P) : Page :=
  Classical.epsilon fun g => ⇑g = dv (fun q => ⇑(f q)) p v

/-- Velocity of a varying station. -/
def turn (b : P → Band θ) (p v : P) : Band θ :=
  .mk (gdv (fun q => (b q).source) p v)
    (turnPage (fun q => (b q).page) p v)
    (.mk (gdv (fun q => (b q).u) p v)
      (dv (fun q => (b q).slots) p v))

variable [Engine] {τ : Take θ} {R r : ℝ} {b : P → Band θ} {z : P → Set (V 4)}

/-- Qualitative hypotheses on an ordinary station path in an open ball. -/
structure Travel (τ : Take θ) (R r : ℝ) (b : P → Band θ) (z : P → Set (V 4)) : Prop where
  u (p : P) (hp : ‖p‖ < r) (x : V 4) : ContDiffAt ℝ (θ.S - 80 : ℕ)
    (spread (fun q => (b q).u)) (p, x)
  slots (p : P) (hp : ‖p‖ < r) (t : ℝ) : ContDiffAt ℝ (θ.pitch + 10 : ℕ)
    (Function.uncurry (fun q => (b q).slots)) (p, t)
  page (p : P) (hp : ‖p‖ < r) (x : V 3) : ContDiffAt ℝ ∞
    (Function.uncurry (fun q => ⇑(b q).page)) (p, x)
  rem (p : P) (hp : ‖p‖ < r) (x : V 4) : ContDiffAt ℝ (order θ + 20 : ℕ)
    (spread (fun q => ((b q).take τ).rem)) (p, x)
  box (p : P) (hp : ‖p‖ < r) : Function.support (b p).page ⊆ Page.box R
  reg (p : P) (hp : ‖p‖ < r) : ((b p).take τ).tip.Reg τ.cut univ
  law (p : P) (hp : ‖p‖ < r) : ((b p).take τ).tip.Law univ
  time (p : P) (hp : ‖p‖ < r) : Band.Time τ.P (b p)
  per (p : P) (hp : ‖p‖ < r) : (b p).u.Per univ
  per_source (p : P) (hp : ‖p‖ < r) : (b p).source.Per univ
  eqn (p : P) (hp : ‖p‖ < r) : EqOn ((b p).take τ).F.uncurry (b p).source.uncurry (z p)
  good (p : P) (hp : ‖p‖ < r) : ∀ x ∈ z p, Reduced.Good ((b p).u.uncurry x)
  persists (p : P) (hp : ‖p‖ < r) : ∀ x ∈ z p, ∀ᶠ q in 𝓝 p, x ∈ z q
  locus (p : P) (hp : ‖p‖ < r) : τ.setup.locus ⊆ z p

namespace Travel

section
omit [Engine]

lemma vel_congr {f g : P → X} (h : f =ᶠ[𝓝 p] g) :
    fderiv ℝ f p v = fderiv ℝ g p v := by rw [h.fderiv_eq]

omit [NormedSpace ℝ P] in
lemma nearby (hp : ‖p‖ < r) : ∀ᶠ q in 𝓝 p, ‖q‖ < r :=
  continuous_norm.continuousAt.eventually (gt_mem_nhds hp)

lemma per_gdv {u : P → Ground X} (h : ∀ᶠ q in 𝓝 p, (u q).Per univ) :
    (gdv u p v).Per univ := by
  intro t ht x k
  unfold gdv
  exact vel_congr (h.mono (fun _ hu => hu t ht x k))

lemma periodic_gdv {u : P → Ground X} (h : ∀ᶠ q in 𝓝 p, Function.Periodic (u q) τ.P) :
    Function.Periodic (gdv u p v) τ.P := by
  intro t
  funext x
  unfold gdv
  exact vel_congr (h.mono (fun _ hu => congrFun (hu t) x))

lemma depth_le (h : θ.Valid) : depth θ + 1 ≤ θ.S - 80 := by
  rw [Nat.le_sub_iff_add_le (by upar at h.tower)]
  unfold depth N
  upar at h.tower

end

variable (h : Travel τ R r b z) (hp : ‖p‖ < r)
include h hp

theorem turn_per : (turn b p v).u.Per univ :=
  per_gdv ((nearby hp).mono h.per)

theorem turn_per_source : (turn b p v).source.Per univ :=
  per_gdv ((nearby hp).mono h.per_source)

theorem turn_time : Band.Time τ.P (turn b p v) where
  source := periodic_gdv ((nearby hp).mono fun _ hq => (h.time _ hq).source)
  u := periodic_gdv ((nearby hp).mono fun _ hq => (h.time _ hq).u)
  slots := by
    intro t
    change dv _ p v _ = dv _ p v _
    unfold dv
    exact vel_congr ((nearby hp).mono (fun _ hq => (h.time _ hq).slots t))

theorem box_dv :
    Function.support (dv (fun q => ⇑(b q).page) p v) ⊆ Page.box R := by
  intro x hx
  by_contra hs
  have he : (fun q => (b q).page x) =ᶠ[𝓝 p] (fun _ => 0) :=
    (nearby hp).mono fun q hq => not_not.mp fun ne => hs (h.box q hq ne)
  exact hx ((vel_congr he).trans (Push.const _).val)

theorem turn_page :
    ⇑(turn b p v).page = dv (fun q => ⇑(b q).page) p v := by
  let g := dv (fun q => ⇑(b q).page) p v
  have hc : HasCompactSupport g :=
    HasCompactSupport.of_support_subset_isCompact (Page.isCompact_box _) (h.box_dv hp)
  have hd : ContDiff ℝ ∞ g :=
    contDiff_iff_contDiffAt.mpr fun x => contDiffAt_infty.mpr fun n =>
      (Move.of_cd (n := n) (fun y => contDiffAt_infty.mp (h.page p hp y) _)).cd_a x
  exact Classical.epsilon_spec (p := fun a : Page => ⇑a = g) ⟨hc.toSchwartzMap hd, rfl⟩

theorem turn_box :
    Function.support (turn b p v).page ⊆ Page.box R := by
  rw [h.turn_page hp]
  exact h.box_dv hp

theorem u3 (valid : θ.Valid) (x : V 4) :
    ContDiffAt ℝ 3 (spread (fun q => (b q).u)) (p, x) := by
  have : 83 ≤ θ.S := by upar at valid.tower
  exact (h.u p hp x).of_le (by exact_mod_cast (by omega : 3 ≤ θ.S - 80))

variable (base : τ.Basic)
include base

omit h hp in
lemma scene_smooth : τ.scene.Smooth ⊤ :=
  ⟨base.studio.setup.smooth, base.studio.paint⟩

theorem sliding : Sliding p v (fun q => ((b q).take τ).tip) (turn b p v).beat where
  rates := Push.const _
  slots := Move.of_cd fun t =>
    (h.slots p hp t).of_le (by exact_mod_cast (by omega : 1 + 1 ≤ θ.pitch + 10))
  u := Move.of_cd fun x => (h.u p hp x).of_le (by exact_mod_cast depth_le base.valid)
  s :=
    ⟨fun _ => (contDiffAt_infty.mp
        base.studio.setup.smooth.localS.cd.contDiffAt _).comp _ contDiffAt_snd,
      fun x => Push.const (τ.setup.localS.uncurry x)⟩

theorem turn_law [LocatorAPI] :
    ((b p).take τ).tip.DLaw (turn b p v).beat univ :=
  (h.sliding hp base).dlaw base.valid (h.reg p hp).toFine ((nearby hp).mono h.law)

omit base in
lemma sensors (x) (hx : x ∈ τ.setup.sensors) :
    Reduced.Good ((b p).u.uncurry x) :=
  h.good p hp x (h.locus p hp (.inl hx))

theorem env (x : V 4) :
    (τ.scene.denv (b p).u (turn b p v).u).uncurry x =
      fderiv ℝ (fun q => (τ.scene.env (b q).u).uncurry x) p v :=
  (push_env ((scene_smooth base).of_le le_top) (h.u3 hp base.valid) (h.sensors hp) x).val.symm

theorem turn_eqn (off : τ.k = 0) :
    EqOn (((b p).take τ).dF (turn b p v).u).uncurry (turn b p v).source.uncurry (z p) := by
  have hk (q) : ((b q).take τ).k = 0 := off
  intro x hx
  have he : (fun q => (τ.scene.F (b q).u).uncurry x) =ᶠ[𝓝 p]
      (fun q => (b q).source.uncurry x) := by
    filter_upwards [nearby hp, h.persists p hp x hx] with q hq hx'
    have := h.eqn q hq hx'
    rw [Take.F, hk, He.Damp.op_off, add_zero] at this
    exact this
  rw [Take.dF, hk, He.Damp.op_off, add_zero]
  exact (push_F ((scene_smooth base).of_le le_top) (h.u3 hp base.valid) (h.sensors hp)
    (h.good p hp x hx)).val.symm.trans (vel_congr he)

variable [EmitAPI] (hR : 0 < R)
  (jets : Jets (Page.gauge (cost θ)) (Metric.ball (0 : P) r)
    (fun q => (b q).page) (fun q v => (turn b q v).page))
include hR jets

theorem cusp_line (t : ℝ) (x : V 3) :
    HasLineDerivAt ℝ (fun q => ((b q).take τ).cusp t x)
      ((turn b p v).dcusp ((b p).take τ) (turn b p v).repeats t x) p v := by
  have hw := (h.reg p hp).toWell.view (mem_univ t)
  have pos : 0 < ((b p).take τ).P := zero_lt_one.trans_le base.one
  rw [Band.dcusp, EmitAPI.dplay (cut := ((b p).take τ).cut) base.valid pos _ _ hw]
  simp only [Take.cusp, EmitAPI.play]
  have hb : ∀ᶠ q in 𝓝 p, Page.In R (b q).page :=
    (nearby hp).mono fun q hq _ hx => (h.box q hq hx).1
  exact send_line base.valid pos jets (mem_ball_zero_iff.mpr hp) hw
    ((h.sliding hp base).view t) hR hb (fun _ hx => (h.turn_box hp hx).1) (tx t x)

theorem turn_rem (x : V 4) :
    ((turn b p v).drem ((b p).take τ) (turn b p v).repeats).uncurry x =
      fderiv ℝ (fun q => ((b q).take τ).rem.uncurry x) p v := by
  have hr := pushed_line (v := v) (spread_push ((h.rem p hp x).differentiableAt (by simp)))
  refine HasLineDerivAt.unique ?_ hr
  exact HasDerivAt.sub (pushed_line ((h.sliding hp base).u.push x))
    (h.cusp_line hp base hR jets _ _)

end Travel

end ordinary

/-! ### The differentiated round -/

open Branching.Cusp SmoothBranching.Cusp
open scoped SmoothBranching.FastInstances.Normed Cusp.Fast

lemma gb_page {b : Budget} {w : Hy Page} {f : Hy (V 3 → Fin 2 → ℝ)} {m : ℕ} {R : ℝ} {A : Hy ℝ}
    (h : f ≲g[b, Gauge.ofNorm.cube m univ] A)
    (hw : Ev (w ∈ Page.supported (Page.box R)))
    (he : Ev (⇑w = f)) :
    w ≲g[b, Page.gauge m] A := by
  let C := max 1 R
  have one : 1 ≤ C := le_max_left ..
  have pos := zero_lt_one.trans_le one
  obtain ⟨s, hs, hb⟩ := h.congr (he.mono Eq.symm)
  refine ⟨C ^ m * s, ?_, ?_⟩
  · filter_upwards [hs, hw] with i hs hw
    have hj := (Ground.cube_jnorm_open_iff convex_univ isOpen_univ
      ((SchwartzMap.smooth w m).contDiffOn)).mp hs
    have hr : 0 ≤ C ^ m * s := mul_nonneg (pow_nonneg pos.le _) hj.1
    apply Weyl.size_le hr
    intro k hk l hl x
    by_cases hx : x ∈ Page.box R
    · refine mul_le_mul ?_ ((iteratedFDeriv_le_jnorm hl).trans (hj.2 x trivial))
        (norm_nonneg _) (pow_nonneg pos.le _)
      exact (pow_le_pow_left₀ (norm_nonneg _)
        ((Page.norm_le_of_mem_box hx).trans (le_max_right ..)) k).trans
        (pow_le_pow_right₀ one hk)
    · have : ⇑w =ᶠ[𝓝 x] 0 :=
        ((Page.isClosed_box R).isOpen_compl.eventually_mem hx).mono
          fun y hy => not_not.mp fun ne => hy (hw ne)
      rw [(this.iteratedFDeriv ℝ l).eq_of_nhds, iteratedFDeriv_zero]
      simpa using hr
  · simpa only [one_mul] using (Budget.Bound.const (C ^ m)).mul hb

lemma bound_little {b : Budget} {x y z : Hy ℝ} (h : x ≲[b] y) (g : y ≺₀[b] z) :
    x ≺₀[b] z := by ugrow [h, g]

lemma feed {p q : Hy Prop} (h : Ev (p → q)) (hp : Ev p) : Ev q := hp.mp h

variable [Keys] [Engine] {e : Cal.Env}

variable {τ : Take e.θ} {b : Hy (Cue e → Band e.θ)} {R r : ℝ} {z : Hy (Cue e → Set (V 4))}
  (c : Cradle τ R b r z)
include c

local infixl:60 " ~~ " => feed

theorem travel : Ev (Travel τ R r b z) := by
  have start := Ev.of_forall (fun [_] =>
    Travel.mk (τ := τ) (R := R) (r := r) (b := b) (z := z))
  refine start ~~ ?_ ~~ ?_ ~~ ?_ ~~ ?_ ~~ ?_ ~~ ?_ ~~ ?_ ~~ ?_ ~~ ?_ ~~ ?_ ~~ ?_ ~~ ?_ ~~ ?_ ~~ ?_
  all_goals refine ev_forall.mpr fun p => ev_imp.mpr fun hp => ?_
  · exact ev_forall.mpr fun x => ((c.high p hp).u x).cd
  · exact ev_forall.mpr fun t => ((c.high p hp).slots t).cd
  · exact (c.high p hp).page_smooth
  · exact ev_forall.mpr fun x => ((c.high p hp).rem x).cd
  · exact (c.chair p hp).box
  · exact (c.chair p hp).reg
  · exact (c.chair p hp).law
  · exact c.time p hp
  · exact (c.chair p hp).per
  · exact (c.chair p hp).per_source
  · exact (c.chair p hp).eqn
  · exact c.good p hp
  · exact c.persists p hp
  · exact c.locus p hp

theorem rides_page (m : ℕ) :
    Rides pulse.poly (Page.gauge m) r (fun q => (b q).page) (fun p v => (turn b p v).page) := by
  have j := Rides.of_joint (k := m) (f := fun q => ⇑(b q).page)
    (fun p hp x => (c.high p hp).page x (m+2))
  let K := Page.supported (Page.box R)
  have val (p : Hy (Cue e)) (hp : Ev (‖p‖ < r)) : Ev ((b p).page ∈ K) := (c.chair p hp).box
  have vel (p v : Hy (Cue e)) (hp : Ev (‖p‖ < r)) : Ev ((turn b p v).page ∈ K) :=
    ((travel c).and hp).mono fun h => h.1.turn_box h.2
  have eq (p v : Hy (Cue e)) (hp : Ev (‖p‖ < r)) :
      Ev (⇑(turn b p v).page = dv (fun q => ⇑(b q).page) p v) :=
    ((travel c).and hp).mono fun h => h.1.turn_page h.2
  refine ⟨fun p hp => gb_page (j.val p hp) (val p hp) (.of_forall rfl),
    fun p hp v => gb_page (j.vel p hp v) (vel p v hp) (eq p v hp), ?_⟩
  intro p hp v t ht
  apply gb_page (R := R) (j.err p hp v t ht)
  · filter_upwards [val p hp, val _ ht, vel p v hp] with _ h h' hv
    exact K.sub_mem (K.sub_mem h' h) (K.smul_mem _ hv)
  · filter_upwards [eq p v hp] with _ h
    rw [← h]; rfl

theorem rides_u (valid : e.θ.Valid) :
    Rides pulse.poly (Ground.Iso e.θ.sound univ) r (fun q => (b q).u) (fun p v => (turn b p v).u) := by
  have h : 8200 ≤ e.θ.S := by upar at valid.tower
  have le : e.θ.sound + 2 ≤ e.θ.S - 80 := by unfold Turf.sound; omega
  exact Rides.of_spread fun p hp x => ((c.high p hp).u x).of_le (.of_forall le)

theorem rides_slots :
    Rides pulse.poly (Gauge.ofNorm.cube e.θ.pitch univ) r (fun q => (b q).slots)
      (fun p v => (turn b p v).slots) :=
  Rides.of_joint fun p hp x => ((c.high p hp).slots x).of_le (.of_forall (by omega))

theorem rides_source :
    Rides pulse.poly (Ground.Iso (order e.θ) univ) r (fun q => (b q).source)
      (fun p v => (turn b p v).source) :=
  Rides.of_spread fun p hp x => ((c.high p hp).source x).of_le (.of_forall (by omega))

theorem negligible (p v : Hy (Cue e)) (hp : Ev (‖p‖ < r)) (hv : ‖v‖ ≲[pulse.poly] 1) :
    (turn b p v).source ≺₀g[pulse.poly, Ground.Iso (order e.θ) univ] 1 := by
  apply GBound.iso_of_jet_rel (.of_forall .univ)
  intro x _
  have h := c.high p hp
  have j := jet_dv (k := order e.θ) (f := fun q => (b q).source.uncurry)
    ((JetAt.mk (h.source x).cd (Budget.Bound.refl (b := pulse.poly) _)).of_le (.of_forall (by omega))) hv
  refine ⟨j.cd, ?_⟩
  have jm := j.bound
  simp only [one_mul] at jm
  exact bound_little jm (h.negligible x)

variable [EmitAPI] (base : τ.Basic) (hR : 0 < R)
include base hR

theorem actual : Ev (∀ p, ‖p‖ < r → ∀ v, Actual τ b p v (turn b p v)) := by
  filter_upwards [travel c,
    (rides_page c (cost e.θ)).jets (Page.gauge_valid _).evValid] with _ h jets p hp v
  exact ⟨fun _ => rfl, fun _ => rfl, congrFun (h.turn_page hp), fun _ => rfl,
    h.turn_rem hp base hR jets, h.env hp base⟩

theorem rem (p v : Hy (Cue e)) (hp : Ev (‖p‖ < r)) (hv : ‖v‖ ≲[pulse.poly] 1) :
    (turn b p v).drem ((b p).take τ) (turn b p v).repeats ≲g[pulse.poly, Ground.Iso (order e.θ) univ] 1 := by
  have h := Rides.of_spread (k := order e.θ) (u := fun q => ((b q).take τ).rem)
    (fun q hq x => ((c.high q hq).rem x).of_le (.of_forall (by omega)))
  refine ((h.vel p hp v).trans hv).congr ?_
  filter_upwards [actual c base hR, hp] with i ha hp
  funext t x
  simpa only [Ground.uncurry_tx] using! (ha p hp v).rem (tx t x) |>.symm

variable [LocatorAPI]

theorem follow (off : τ.k = 0) (p : Hy (Cue e)) (hp : Ev (‖p‖ < r)) (v : Hy (Cue e)) (hv : ‖v‖ ≲[pulse.poly] 1) :
    Band.Follow ((b p).take τ) R (order e.θ) (turn b p v) (turn b p v).repeats (z p) where
  per := ((travel c).and hp).mono fun h => h.1.turn_per h.2
  per_source := ((travel c).and hp).mono fun h => h.1.turn_per_source h.2
  box := ((travel c).and hp).mono fun h => h.1.turn_box h.2
  page m := ((rides_page c m).vel p hp v).trans hv
  source := negligible c p v hp hv
  u := ((rides_u c base.valid).vel p hp v).trans hv
  slots := ((rides_slots c).vel p hp v).trans hv
  law := ((travel c).and hp).mono fun h => h.1.turn_law h.2 base
  rem := rem c base hR p v hp hv
  eqn := ((travel c).and hp).mono fun h => h.1.turn_eqn h.2 base off

omit c base hR in
public theorem provide : VelocityAPI where
  velocity {_ _ _ _ a _} base off hR c voices :=
    ⟨turn a.fn, actual c base hR,
    { u_jets := (rides_u c base.valid).jets Ground.Iso_valid.evValid
      slots_jets := (rides_slots c).jets (Gauge.ofNorm_valid.cube ..).evValid
      page_jets m := (rides_page c m).jets (Page.gauge_valid m).evValid
      source_jets := (rides_source c).jets Ground.Iso_valid.evValid
      chair := c.chair
      time := c.time
      vel p hp v hv := follow c base hR off p hp v (Budget.of_bound _ hv)
      vel_time _ hp _ _ := ((travel c).and hp).mono fun h => h.1.turn_time h.2
      nil := voices.nil
      twist := voices.twist }⟩

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.Aperture.Differentiate.provide

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Aperture.Differentiate
