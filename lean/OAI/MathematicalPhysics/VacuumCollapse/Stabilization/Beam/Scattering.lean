module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Beam.Flow
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced.Transport
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Probe.Gaussian.Carrier
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Beam

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Shifting and returning

First verify directional stability and preservation of Lorenz
using the sharp ray estimates. Here polynomial dependence
on the mild-frequency bound is enough; we need not have frequency
ratios bounded uniformly by an ordinary real.

Faced with a shift of the operator, we do not change the phase.
Add an amplitude correction by the directional solver; a rotation
accounts for the shift in leading transport. Though shifts are allowed
to be nonzero (tiny) even early, we want the correction to have
precise temporal support. Trim the source on the r scale.

For the return beam we use the backward solver, available for formal
adjoints since the matrix ray transport transposes and the scalar factor
is controlled in either direction.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix SmoothBranching.Ultra.Grow
  Stabilization.Branching.Rig.Probe.Gaussian.BJ
open Stabilization.Branching

open Set Filter SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.WJ SmoothBranching.EAlg Stabilization.Branching.EAlg Stabilization.Branching.EAlg.Reduced
open SmoothBranching.Cyl SmoothBranching.Ultra SmoothBranching.Rig Stabilization.Branching.Rig SmoothBranching.Rig.Zoom Stabilization.Branching.Rig.Probe Stabilization.Branching.Rig.Probe.Gaussian
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

/-! Forward stability for the metric and gauge-vector operators. -/

section

open scoped SmoothBranching.FastInstances.Normed

open Wave Variation Matrix SmoothBranching.Micro

def BackgroundE.Xop (b : BackgroundE) : Op Ix := fun x => xw (b.jet x)

namespace Base

variable [Zoom] [Depth] [Early] {b : Hy BackgroundE} {l : Hy Lane} (h : Base b l)
include h

lemma rad_freq {t : Hy ℝ} (ht : Ev (t ∈ l.interval)) : rad (sp (l.ξ t)) ≐[subp] 1 := by
  have e : Ev (‖sp (l.ξ t)‖ ≤ rad (sp (l.ξ t)) ∧
      rad (sp (l.ξ t)) ≤ √(3 : ℕ) * ‖sp (l.ξ t)‖) :=
    .of_forall ⟨norm_le_rad _, rad_le _⟩
  ugrow [h.sp_freq ht, e]

lemma mild :
    ∃ B : Hy ℝ, B ≲[subp] 1 ∧ Ev (1 ≤ B) ∧
      Ev (∀ s ∈ l.interval, ∀ t ∈ l.interval, MildFreq B s t (sp ∘ l.ξ)) := by
  obtain ⟨c, hc, _, e⟩ := subp.uniform (fun p : ℝ × ℝ => p.1 ∈ l.interval ∧ p.2 ∈ l.interval)
    (fun p => rad (sp (l.ξ p.1))) (fun p => rad (sp (l.ξ p.2)))
    (fun _ hp => (h.rad_freq (hp.mono And.left)).1.trans (h.rad_freq (hp.mono And.right)).2)
  refine ⟨max c 1, (subp.bound_one.mpr hc).max (.refl 1), .of_forall (le_max_right _ _), ?_⟩
  filter_upwards [e] with i e s hs t ht p hp q hq
  have sub := isPreconnected_Ioo.ordConnected.uIcc_subset hs ht
  specialize e (q,p) ⟨sub hq, sub hp⟩
  rw [abs_of_nonneg (rad_nonneg _), abs_of_nonneg (rad_nonneg _)] at e
  exact e.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans <|
    le_mul_of_one_le_right (le_trans zero_le_one (le_max_right _ _))
      (Real.one_le_exp (abs_nonneg _))) (rad_nonneg _))

variable [RateAPI]

lemma arcs :
    ∃ C : Hy ℝ, C ≲[subp] 1 ∧ Ev (∀ s ∈ l.interval, ∀ t ∈ l.interval,
      ArcBounds C (-1) (b.jet ∘ l.z) l.ξ s t) := by
  obtain ⟨K, std, hk⟩ := h.compact
  obtain ⟨B, sb, one, mf⟩ := h.mild
  choose! D _ hd using (fun K => Transport.arc_bounds_poly (K := K))
  have sd : D K ≲[subp] 1 := (std.map D).level_bound.mono mac_subp
  refine ⟨D K * B ^ 2, by ugrow [sd, sb], ?_⟩
  filter_upwards [hk, one, mf, h.center, h.arc] with i hk one mf cen arc s hs t ht
  refine hd K hk.1 B one (e := j1 b.energies ∘ l.z) ?_ (mf s hs t ht)
  intro u hu
  have hi := isPreconnected_Ioo.ordConnected.uIcc_subset hs ht hu
  exact ⟨arc _ hi, hk.2 _ (cen _ hi)⟩

lemma damped_metric : Damped .forward l (b.rate l b.L) := by
  obtain ⟨C, hc, e⟩ := h.arcs
  intro s t hs ht le
  have g : Ev (‖ampAlong (b.rate l b.L) s t‖ ≤ C * Real.exp (-|t-s|)) := by
    filter_upwards [e, hs, ht, le] with i e hs ht le
    have nn := sub_nonneg.mpr le
    rw [abs_of_nonneg nn, Real.exp_neg, ← div_eq_mul_inv,
      le_div_iff₀' (Real.exp_pos _)]
    simpa [norm_smul, abs_of_pos] using! (e _ hs _ ht).sharp.bound nn
  ugrow [hc, g]

lemma damped_vector : Damped .forward l (b.rate l b.Xop) := by
  obtain ⟨C, hc, e⟩ := h.arcs
  intro s t hs ht le
  have g : Ev (‖ampAlong (b.rate l b.Xop) s t‖ ≤ C * Real.exp (-|t-s|)) := by
    filter_upwards [e, hs, ht, le] with i e hs ht le
    have nn := sub_nonneg.mpr le
    rw [abs_of_nonneg nn, Real.exp_neg, ← div_eq_mul_inv,
      le_div_iff₀' (Real.exp_pos _)]
    have a := e _ hs _ ht
    have cp := (norm_nonneg _).trans (a.sharp.bound nn)
    have x := (a.xw le).trans (mul_le_of_le_one_right cp (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) nn)))
    simpa [norm_smul, abs_of_pos] using! x
  ugrow [hc, g]

end Base

/-! Lorenz preservation also for complex data. -/

lemma prop_lorenz {b : BackgroundE} {l : Lane} {C s t : ℝ} {k : Ten ℂ}
    (h : ArcBounds C (-1) (b.jet ∘ l.z) l.ξ s t) (hk : b.Lorenz l s k)
    (c : ℝ → ℂ) :
    b.Lorenz l t (prop (b.R l) c s t k) := by
  let A := sC (b.u (l.z s)) (l.ξ s)
  let B := sC (b.u (l.z t)) (l.ξ t)
  let P := ampAlong (b.R l) s t
  have real (v) (hv : A *ᵥ v = 0) : B *ᵥ (P *ᵥ v) = 0 := by
    have e := h.sharp.lorenz hv
    rw [smul_mulVec, mulVec_smul, smul_eq_zero] at e
    exact e.resolve_left (Real.exp_pos _).ne'
  change cx A *ᵥ k = 0 at hk
  have hv₁ : A *ᵥ Gaussian.realPart k = 0 := by rw [← realPart_mulVec, hk, map_zero]
  have hv₂ : A *ᵥ Gaussian.imagPart k = 0 := by rw [← imagPart_mulVec, hk, map_zero]
  have e : cx B *ᵥ (cx P *ᵥ k) = 0 := by
    have hr := real _ hv₁
    have hi := real _ hv₂
    rw [← realPart_mulVec, ← realPart_mulVec] at hr
    rw [← imagPart_mulVec, ← imagPart_mulVec] at hi
    exact funext fun i => Complex.ext (congrFun hr i) (congrFun hi i)
  change cx B *ᵥ (factor c s t • (cx P *ᵥ k)) = 0
  rw [mulVec_smul, e, smul_zero]

lemma Variation.Regular.homogeneous {ι : Type} [Fintype ι] [DecidableEq ι]
    {I : Set ℝ} {R : ℝ → Matrix ι ι ℝ} {c : ℝ → ℂ} {v : ℝ → ι → ℂ} {s t : ℝ}
    (h : Variation.Regular I R c) (hv : ∀ u ∈ I, Sol R c 0 v u)
    (hs : s ∈ I) (ht : t ∈ I) :
    prop R c s t (v s) = v t := by
  have e (u) (hu : u ∈ I) :
      HasDerivAt (fun x => prop R c x t (v x)) 0 u :=
    (h.reverse hu ht (hv _ hu)).congr_deriv (by simp [prop])
  simpa [prop, factor, ampAlong_self] using mvt_zero h.pc hs ht e

lemma lane_solution {b : BackgroundE} {l : Lane} {C s : ℝ} {k : Ten ℂ} {c : ℝ → ℂ}
    (hr : Variation.Regular l.interval (b.R l) c)
    (hs : s ∈ l.interval) (hk : b.Lorenz l s k)
    (ha : ∀ t ∈ l.interval, ArcBounds C (-1) (b.jet ∘ l.z) l.ξ s t) :
    ∃ v, v s = k ∧ ∀ t ∈ l.interval, Sol (b.R l) c 0 v t ∧ b.Lorenz l t (v t) := by
  obtain ⟨v, hvs, hv⟩ := hr.solve (f := 0) continuousOn_const hs k
  refine ⟨v, hvs, fun t ht => ⟨hv _ ht, ?_⟩⟩
  rw [← hr.homogeneous hv hs ht, hvs]
  exact prop_lorenz (ha _ ht) hk c

variable [Zoom] [Depth] [Early] {b : Hy BackgroundE} {l : Hy Lane}
  {φ : Hy (V 4 → ℂ)} {w : Hy Labels}
  {L : Hy (Op SymIx)} {Δ : Hy (V 4 → Mat 4 4)}

lemma Shift.model (m : Shift b l L Δ) (h : Base b l) :
    Model b l b.L L Δ :=
  ⟨.of_forall fun _ _ => rfl, h.L, m.close, m.principal, m.leading⟩

omit [Zoom.Early] in
lemma shift_base : Shift b l b.L 0 where
  close := by intro x _; simp only [sub_self]; exact .zero
  principal := by
    intro x _
    change AllJetAt subp (r^2) (fun y => b.a y - b.a y - r • 0) x
    simp only [sub_self, smul_zero]
    exact .zero
  leading := fun _ _ => .zero
  early _ _ := by simp only [sub_self]; exact .zero

lemma Shift.forward [RateAPI] (m : Shift b l L Δ) (h : Base b l) (p : Labeled b l φ w) :
    Stable .forward b l φ w b.L L Δ :=
  ⟨h, p, m.model h, h.damped_metric⟩

lemma Base.vector [RateAPI] (h : Base b l) (p : Labeled b l φ w) :
    Stable .forward b l φ w b.Xop b.Xop 0 := by
  refine ⟨h, p, ⟨.of_forall fun _ _ => rfl,
    h.coeff (fun _ => xw_cd contDiffAt_id), ?_, ?_, (fun _ _ => .zero)⟩,
    h.damped_vector⟩
  · intro x _
    simp only [sub_self]
    exact .zero
  · exact shift_base.principal

def seed (b : BackgroundE) (l : Lane) (k : Ten ℂ) (Δ : V 4 → Mat 4 4) (v : Ix → ℂ) : Ten ℂ :=
  b.rotation l Δ l.event • k + cx (sJ (b.u (l.z l.event)) (l.ξ l.event)) *ᵥ v

variable {k : Hy (Ten ℂ)} {A : Hy CField}

structure Packet (l : Hy Lane) (φ : Hy (V 4 → ℂ))
    (L : Hy (Op SymIx)) (A : Hy CField) : Prop where
  amp : Decays l A
  residual {x : Hy (V 4)} : Ev (x ∈ l.tube r ∧ l.gate₂ ≤ x 0) →
    NullJet (scaled r φ L A) x

/-- To obtain the exact profile required of an incident beam, it suffices
to have targeted the event amplitude class correctly to order r. -/
structure Aimed (b : Hy BackgroundE) (l : Hy Lane) (k : Hy (Ten ℂ)) (φ : Hy (V 4 → ℂ))
    (L : Hy (Op SymIx)) (Δ : Hy (V 4 → Mat 4 4)) (A : Hy CField) : Prop
    extends Packet l φ L A where
  aimed : ∃ v : Hy (Ix → ℂ), ‖A (l.z l.event) - seed b l k Δ v‖ ≲[subp] r

variable [Zoom.Slow]

lemma seed_lorenz (h : Base b l) (hk : Target b l k) (v : Hy (Ix → ℂ)) :
    Ev (b.Lorenz l l.event (seed b l k Δ v)) := by
  filter_upwards [h.ray, h.event_mem, hk.lorenz] with i ray he hk
  have hn := (ray _ he).null
  unfold BackgroundE.Lorenz at *
  rw [seed, mulVec_add, mulVec_smul, hk, mulVec_mulVec,
    ← cx_mul, sC_sJ_zero hn.good hn.null, cx_zero, zero_mulVec, smul_zero, zero_add]

omit [Zoom.Slow] in
lemma NullJet.unscale {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (V 4 → E)} {x : Hy (V 4)}
    (hf : NullJet (fun x => r • f x) x) : NullJet f x := by
  intro n
  refine (((hf (n+1)).const_smul (Budget.Bound.refl (r⁻¹))).mono ?_).congr ?_
  · simp only [pow_succ]
    ugrow [r_pos]
  · exact r_pos.mono fun hp => .of_forall fun _ => (inv_smul_smul₀ hp.ne' _).symm

lemma Timing.post (h : Timing l) :
    Ev (Ico l.event l.hi ⊆ l.interval) :=
  h.event_mem.mono fun he _ ht => ⟨he.1.trans_le ht.1, ht.2⟩

namespace Packet

variable (ha : Packet l φ L A) (h : Stable .forward b l φ w b.L L Δ)
include ha h

lemma small {t : Hy ℝ} (ht : Ev (t ∈ l.interval)) (hg : Ev (l.gate₂ ≤ t)) :
    ‖forcing b l φ b.L Δ A t‖ ≲[subp] r := by
  apply h.small_forcing (ha.amp.slow h.base.toTiming) ht
  have m : Ev (l.gate₂ ≤ l.z t 0) := by
    filter_upwards [h.base.ray, ht, hg] with i ray ht hg
    rwa [(ray _ ht).time]
  simpa using (ha.residual ((h.base.mem ht).and m) 1).val

end Packet

namespace Aimed

variable (ha : Aimed b l k φ L Δ A) (h : Stable .forward b l φ w b.L L Δ)
include ha h

lemma incident [RateAPI] (hk : Target b l k) : Incident b l k φ L Δ A := by
  refine ⟨ha.amp, fun hx => NullJet.unscale (ha.residual
    (hx.mono fun e => ⟨e.1,e.2.le⟩)), ?_⟩
  obtain ⟨v, ev⟩ := ha.aimed
  obtain ⟨_, _, arcs⟩ := h.base.arcs
  have es : Ev (∃ a, a l.event = seed b l k Δ v ∧ ∀ t ∈ l.interval,
      Sol (b.R l) (b.scalar l φ Δ) 0 a t ∧ b.Lorenz l t (a t)) := by
    filter_upwards [arcs, h.base.event_mem, h.regular, seed_lorenz (Δ := Δ) h.base hk v]
      with i arcs he hr lor using lane_solution hr he lor (arcs _ he)
  obtain ⟨a, es⟩ := ev_exists.mp es
  refine ⟨a, ⟨?_, ?_, es.mono fun e => ⟨_,e.1⟩⟩, ?_⟩
  · filter_upwards [es, h.base.post] with i es sub t ht
    exact HasDerivAt.congr_deriv (es.2 _ (sub ht)).1 (add_zero _)
  · filter_upwards [es, h.base.post] with i es sub t ht using (es.2 _ (sub ht)).2
  intro t ht
  have m := (h.base.post.and ht).mono fun e => e.1 e.2
  refine h.compare (ha.amp.slow h.base.toTiming) h.base.event_mem m (ht.mono And.left)
    (f := 0) ?_ ?_ ?_
  · filter_upwards [es, h.base.event_mem, m] with i es he ht u hu
    exact (es.2 _ (isPreconnected_Ioo.ordConnected.uIcc_subset he ht hu)).1
  · have eq : Ev (A (l.z l.event) - a l.event = A (l.z l.event) - seed b l k Δ v) := by
      filter_upwards [es] with i es using by rw [es.1]
    vgrow [eq, ev]
  · intro u hu hi
    simp only [Pi.zero_apply, sub_zero]
    apply ha.small h hi
    filter_upwards [ht, hu, h.base.order] with i ht hu o
    rw [uIcc_of_le ht.1] at hu
    exact (o.2.2.1.trans o.2.2.2).le.trans hu.1

end Aimed

end

open scoped SmoothBranching.FastInstances.Normed

open Wave Variation

/-! ### Jet operations -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable [Zoom] [Depth]

private lemma residual_trans (f g h : Hy (V 4 → E)) {x : Hy (V 4)}
    (a : NullJet (f - g) x) (b : NullJet (g - h) x) : NullJet (f - h) x := by
  simpa only [sub_add_sub_cancel] using a.add b

omit [Depth] in
lemma transition_jet (x : Hy ℝ) : AllJetAt subp 1 Real.smoothTransition x := by
  by_cases hx : Ev (x < 0)
  · exact AllJetAt.zero.congr (hx.mono fun h =>
      eventually_of_mem (gt_mem_nhds h) fun _ hy => Real.smoothTransition.zero_of_nonpos hy.le)
  by_cases hu : Ev (1 < x)
  · exact (AllJetAt.const (.const ‖(1:ℝ)‖)).congr (hu.mono fun h =>
      eventually_of_mem (lt_mem_nhds h) fun _ hy => Real.smoothTransition.one_of_one_le hy.le)
  exact .of_compact isCompact_Icc (fun _ _ => Real.smoothTransition.contDiffAt)
    (((ev_not.mpr hx).and (ev_not.mpr hu)).mono fun e => ⟨not_lt.mp e.1, not_lt.mp e.2⟩)

variable [Zoom.Early] [Zoom.Slow]

lemma NullJet.transition {x : Hy (V 4)} {f : Hy (V 4 → E)} {z : Hy (V 4 → ℝ)}
    (hf : NullJet f x) (hz : AllJetAt subp (r⁻¹) z x) :
    NullJet (fun y => Real.smoothTransition (z y) • f y) x := by
  intro n k
  have t : JetAt subp k (r⁻¹ ^ k) (Real.smoothTransition ∘ z) x := by
    have j := transition_jet (z x) k
    apply JetAt.of_bound (B := k.factorial * jnorm k Real.smoothTransition (z x) *
      max 1 (jnorm k z x) ^ k)
    · have c := ((show 1 ≲[subp] r⁻¹ by tempoR []).max (hz k).bound).pow k
      ugrow [c, j.bound]
    · exact (j.cd.and (hz k).cd).mono fun e =>
        ⟨e.1.comp _ e.2, jnorm_comp e.1 e.2⟩
  refine (t.smul (hf (k+n) k) (.const _)).mono (.of_ev_eq ?_)
  exact r_pos.mono fun hp => by
    rw [pow_add, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero _ hp.ne')]

end

variable [Zoom] [Depth] [Zoom.Early] [Zoom.Slow] {b : Hy BackgroundE} {l : Hy Lane}
  {φ : Hy (V 4 → ℂ)} {w : Hy Labels} {Δ : Hy (V 4 → Mat 4 4)} {x : Hy (V 4)}

/-! ### Trimming the source in time -/

lemma Timing.pass_mem (h : Timing l) : Ev (l.pass ∈ l.interval) :=
  (h.order.and h.event_mem).mono fun ⟨⟨a,b,c,d⟩,e⟩ => ⟨(a.trans b).trans c,d.trans e.2⟩

lemma Timing.early_decay (h : Timing l) {t : Hy ℝ} (ht : Ev (t < l.pass + r)) :
    1 ≲[subp] decay t := by
  have le : Ev (0 ≤ decay (l.event + r) ∧ decay (l.event + r) ≤ decay t) := by
    filter_upwards [h.order, ht] with i o ht
    unfold decay
    exact ⟨by positivity, Real.exp_le_exp.mpr (by linarith only [o.2.2.2,ht])⟩
  have d := exp_mac (t := -(l.event + r)/2) (by ugrow [h.event, r_pos, r_lt])
  unfold decay at *
  ugrow [le, d, mac_subp]

namespace Stable

variable {ι : Type} [Fintype ι] [DecidableEq ι] {N L : Hy (Op ι)} {F : Hy (CF ι)}

lemma pass (h : Stable .forward b l φ w N L Δ)
    (hf : Decays l F)
    (he : ∀ x : Hy (V 4), Ev (x ∈ l.tube r ∧ x 0 < l.pass + r) → NullJet F x) :
    ∃ B : Hy (CF ι), Fades l (Way.forward.mute l.pass) B ∧
      ∀ x : Hy (V 4), Ev (x ∈ l.tube r) →
        NullJet (fun y => scaled r φ L B y - F y) x := by
  let z : Hy (V 4 → ℝ) := fun y => 2 * (y 0 - l.pass) / r
  let f : Hy (CF ι) := fun y => Real.smoothTransition (z y) • F y
  have point (x : Hy (V 4)) (hx : Ev (x ∈ l.tube r)) :
      AllJetAt subp (decay (x 0)) f x ∧ NullJet (fun y => f y - F y) x := by
    by_cases a : Ev (x 0 < l.pass + r)
    · have j : AllJetAt subp r⁻¹ z x := by
        unfold z
        bjet [h.base.tube_bound hx, h.base.time_bound h.base.pass_mem, r_pos]
      have n := he x (hx.and a)
      have m : NullJet f x := n.transition j
      exact ⟨(m 0).mono (by simpa using h.base.early_decay a), m.sub n⟩
    · have e : Ev (f =ᶠ[𝓝 x] F) := by
        filter_upwards [ev_not.mpr a, r_pos] with i a p
        have ht : l.pass + r/2 < x 0 := by linarith only [a,p]
        filter_upwards [(continuous_apply 0).continuousAt.eventually (lt_mem_nhds ht)]
          with y hy
        have g : 1 ≤ z y := (le_div_iff₀ p).mpr (by linarith only [hy])
        simp [f, Real.smoothTransition.one_of_one_le g]
      exact ⟨(hf hx).congr e, .of_zero (e.mono fun u => u.mono fun y hy => sub_eq_zero.mpr hy)⟩
  have fades : Fades l (Way.forward.mute l.pass) f := by
    refine ⟨fun _ hx => (point _ hx).1, ?_⟩
    filter_upwards [r_pos] with i p x _ hx
    change x 0 < l.pass at hx
    have g : z x ≤ 0 := (div_nonpos_of_nonpos_of_nonneg (by linarith only [hx]) p.le)
    simp [f, Real.smoothTransition.zero_of_nonpos g]
  obtain ⟨B, fb, e⟩ := h.invert h.base.pass_mem fades
  exact ⟨B, fb, fun x hx => residual_trans (scaled r φ L B) f F (e x hx) (point x hx).2⟩

lemma tail (h : Stable .backward b l φ w N L Δ) (hf : Decays l F) :
    ∃ B : Hy (CF ι), Decays l B ∧
      ∀ x : Hy (V 4), Ev (x ∈ l.tube r) →
        NullJet (fun y => scaled r φ L B y - F y) x := by
  have mt : Ev (2 * T ∈ l.interval) :=
    (h.base.event_mem.and h.base.times).mono fun ⟨a,_,_,_,_,b,c,d⟩ =>
      ⟨(a.1.trans b).trans c, d⟩
  let z : Hy (V 4 → ℝ) := fun x => 2 * T - x 0
  let f : Hy (CF ι) := fun x => Real.smoothTransition (z x) • F x
  have fades : Fades l (Way.backward.mute (2*T)) f := by
    constructor
    · intro x hx
      have j : AllJetAt subp 1 z x := by
        unfold z
        bjet [h.base.time_bound mt, h.base.tube_bound hx]
      exact ((j.comp_left (transition_jet _)).smul (hf hx)).mono (by ugrow [])
    · refine .of_forall fun x _ hx => ?_
      change 2 * T < x 0 at hx
      have g : z x ≤ 0 := sub_nonpos.mpr hx.le
      simp [f, Real.smoothTransition.zero_of_nonpos g]
  obtain ⟨B, fb, e⟩ := h.invert mt fades
  refine ⟨B, fb.decay, fun x hx => ?_⟩
  by_cases a : Ev (T ≤ x 0)
  · exact residual_trans (scaled r φ L B) f F (e x hx) ((fades.decay.tail hx a).sub (hf.tail hx a))
  · refine (e x hx).congr ?_
    have big : Ev (1 < T) := by ugrow [T_tick]
    filter_upwards [ev_not.mpr a, big] with i a big
    filter_upwards [(continuous_apply 0).continuousAt.eventually
      (gt_mem_nhds (not_le.mp a))] with y hy
    have g : 1 ≤ z y := by unfold z; linarith only [hy,big]
    simp [f, Real.smoothTransition.one_of_one_le g]

end Stable

section
variable {ι : Type} [Fintype ι]
  {A : Hy (CF ι)}

lemma diffJet_bound {a : Hy ℝ} (hp : AllJetAt subp 1 φ x) (ha : AllJetAt subp a A x) :
    AllJetAt subp (a / r ^ 2) (diffJet r φ A) x := by
  have hj : AllJetAt subp a (highJet φ A) x := by
    refine .prodMk .zero (.pi fun i => .pi fun j => ?_)
    bjet [hp.pd i, hp.pd j, ha]
  have d : AllJetAt subp (a / r ^ 2) (fun y => r⁻¹ •
      (Complex.I • transJet φ A y + r • j2 A y - r⁻¹ • highJet φ A y)) x := by
    bjet [hj, trans_jet hp ha, j2_jet ha, r_pos, r_lt]
  refine d.congr ?_
  filter_upwards [r_pos, (hp 2).cd, (ha 2).cd] with i p hp ha
  norm_cast at hp ha
  filter_upwards [hp.eventually (by decide), ha.eventually (by decide)] with y hp ha
  rw [← diffJet_eq p.ne' hp ha, inv_smul_smul₀ p.ne']

lemma scaled_soft {L L' : Hy (Op ι)}
    (hp : AllJetAt subp 1 φ x) (ha : AllJetAt subp 1 A x)
    (hc : NullJet (L - L') x) :
    NullJet (fun y => scaled r φ L' A y - scaled r φ L A y) x := by
  intro n
  refine (((eval_jet (hc (n+1)) (diffJet_bound hp ha)).neg.const_smul
    (Budget.Bound.refl r)).mono ?_).congr ?_
  · simp only [pow_succ]
    ugrow [r_pos]
  · filter_upwards [(hp 2).cd, (ha 2).cd] with i hp ha
    norm_cast at hp ha
    filter_upwards [hp.eventually (by decide), ha.eventually (by decide)] with y hp ha
    simp only [scaled, Pi.smul_apply, conj_eq _ _ hp ha, Pi.sub_apply, eval_sub_left,
      neg_sub, smul_sub]

end

/-! ### Shifting -/

section
omit [Zoom] [Depth] [Zoom.Early] [Zoom.Slow]
variable {b : BackgroundE} {l : Lane} {Δ : V 4 → Mat 4 4}

lemma rotation_deriv (hc : ContinuousOn (b.Y l Δ) l.interval)
    (hg : l.gate₂ ∈ l.interval) {t : ℝ} (ht : t ∈ l.interval) :
    HasDerivAt (b.rotation l Δ) (b.rotation l Δ t * (Complex.I * b.Y l Δ t)) t :=
  ((upper_endpoint l.isOpen isPreconnected_Ioo hc hg ht).ofReal_comp.const_mul _).cexp

lemma rotation_norm (b : BackgroundE) (l : Lane) (Δ : V 4 → Mat 4 4) (t : ℝ) :
    ‖b.rotation l Δ t‖ = 1 := by
  simp [BackgroundE.rotation, Complex.norm_exp]

lemma rotation_zero (b : BackgroundE) (l : Lane) (t : ℝ) :
    b.rotation l 0 t = 1 := by
  simp [BackgroundE.rotation, BackgroundE.Y, bil]

lemma sol_rotate (hc : ContinuousOn (b.Y l Δ) l.interval)
    (hg : l.gate₂ ∈ l.interval) {t : ℝ} (ht : t ∈ l.interval)
    {φ : V 4 → ℂ} {f v : ℝ → Ten ℂ}
    (hv : Sol (b.rate l b.L) (b.scalar l φ 0) f v t) :
    Sol (b.rate l b.L) (b.scalar l φ Δ) (fun s => b.rotation l Δ s • f s)
      (fun s => b.rotation l Δ s • v s) t := by
  have e : b.Y l 0 t = 0 := by simp [BackgroundE.Y, bil]
  refine ((rotation_deriv hc hg ht).smul hv).congr_deriv ?_
  rw [Matrix.mulVec_smul, BackgroundE.scalar, BackgroundE.scalar, e, Complex.ofReal_zero]
  module

lemma seed_rotate (k : Ten ℂ) (v : Ix → ℂ) :
    seed b l k Δ (b.rotation l Δ l.event • v) =
      b.rotation l Δ l.event • seed b l k 0 v := by
  rw [seed, seed, Matrix.mulVec_smul, rotation_zero, one_smul, smul_add]

end

lemma Timing.gate_mem (h : Timing l) : Ev (l.gate₂ ∈ l.interval) :=
  (h.order.and h.pass_mem).mono fun ⟨⟨a,b,c,_⟩,e⟩ => ⟨a.trans b,c.trans e.2⟩

lemma Base.cont_Y (h : Base b l) (hd : OnTube l 1 Δ) :
    Ev (ContinuousOn (b.Y l Δ) l.interval) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun ht =>
    (h.Y_jet hd ht 0).cd.mono fun j => j.continuousAt.continuousWithinAt

variable {L : Hy (Op SymIx)}

namespace Aimed

variable [RateAPI] {k : Hy (Ten ℂ)} {A : Hy CField}
  (ha : Aimed b l k φ b.L 0 A)
  (h : Base b l) (p : Labeled b l φ w) (m : Shift b l L Δ)
include ha h p m

/-- Compare to the base amplitude times the leading phase shift: they agree
at gate₂ (unmultiplied), then satisfy first-order transports related by
this multiplier, up to order r. Use forward stability from gate₂ to event.
This shows the shifted target is automatically met. -/
lemma rotated {A' : Hy CField} (hp : Packet l φ L A')
    (he : Ev (∀ x ∈ l.tube r, x 0 < l.pass → A' x = A x)) :
    Aimed b l k φ L Δ A' := by
  let c : Hy (ℝ → ℂ) := b.rotation l Δ
  have h₀ := shift_base.forward h p
  have hs := m.forward h p
  have a := ha.amp.slow h.toTiming
  have a' := hp.amp.slow h.toTiming
  have g := h.gate_mem
  have e := h.event_mem
  have le := h.order.mono fun o => (o.2.2.1.trans o.2.2.2).le
  have n (u : Hy ℝ) : Ev (‖c u‖ = 1) := .of_forall (rotation_norm ..)
  have est : ‖A' (l.z l.event) - c l.event • A (l.z l.event)‖ ≲[subp] r := by
    refine hs.compare a' g e le (f := fun u => c u • forcing b l φ b.L 0 A u)
      (v := fun u => c u • A (l.z u)) ?_ ?_ ?_
    · filter_upwards [h.cont_Y m.leading, g, e, h₀.ray a] with i hc g e hv u hu
      have ht := isPreconnected_Ioo.ordConnected.uIcc_subset g e hu
      exact sol_rotate hc g ht (hv _ ht)
    · have eq : Ev (A' (l.z l.gate₂) - c l.gate₂ • A (l.z l.gate₂) = 0) := by
        filter_upwards [g, h.ray, h.order, h.center, he] with i g ray o cen he
        simp [he _ (cen _ g) (by rw [(ray _ g).time]; exact o.2.2.1), c, BackgroundE.rotation]
      vgrow [eq]
    · intro u hu hi
      have hg : Ev (l.gate₂ ≤ u) := by
        filter_upwards [hu, le] with i hu le
        rw [uIcc_of_le le] at hu
        exact hu.1
      vgrow [hp.small hs hi hg, ha.small h₀ hi hg, n u]
  obtain ⟨v, hv⟩ := ha.aimed
  refine ⟨hp, c l.event • v, ?_⟩
  have eq : Ev (A' (l.z l.event) - seed b l k Δ (c l.event • v) =
      A' (l.z l.event) - c l.event • A (l.z l.event) +
      c l.event • (A (l.z l.event) - seed b l k 0 v)) :=
    .of_forall (by intro; simp [c, seed_rotate, smul_sub])
  vgrow [eq, est, n l.event, hv]

lemma shift :
    ∃ A' : Hy CField, Aimed b l k φ L Δ A' ∧
      Ev (∀ x ∈ l.tube r, x 0 < l.pass → A' x = A x) := by
  let F : Hy CField := fun x => scaled r φ b.L A x - scaled r φ L A x
  have a := ha.amp.slow h.toTiming
  have d : Decays l F := fun _ hx =>
    ((shift_base.model h).scaled_jet h p hx (ha.amp hx)).sub
      ((m.model h).scaled_jet h p hx (ha.amp hx))
  obtain ⟨B, fb, err⟩ := (m.forward h p).pass d (fun _ hx => scaled_soft
    (p.slow (hx.mono And.left)) (a (hx.mono And.left)) (m.early hx))
  let A' : Hy CField := fun x => A x + B x
  have e : Ev (∀ x ∈ l.tube r, x 0 < l.pass → A' x = A x) := by
    filter_upwards [fb.quiet] with i q x hx ht
    simp [A', q _ hx ht]
  refine ⟨A', ha.rotated h p m ⟨(fun _ hx => (ha.amp hx).add (fb.decay hx)), ?_⟩ e, e⟩
  intro x hx
  have hx' := hx.mono And.left
  refine ((ha.residual hx).add (err _ hx')).congr ?_
  filter_upwards [h.isOpen, hx', p.slow.cd 2, a.cd 2, fb.cd 2] with i op hx hp ha hb
  norm_cast at hp ha hb
  filter_upwards [op.mem_nhds hx] with y hy
  unfold A' F
  rw [scaled_add _ _ (hp _ hy) (ha _ hy) (hb _ hy), Pi.add_apply]
  abel

end Aimed

/-! ### Formal transpose -/

namespace Transpose

variable {ι : Type} [Fintype ι] [DecidableEq ι]

section
open SmoothBranching.Extensions
omit [Zoom] [Depth] [Zoom.Early] [Zoom.Slow]

def rem (N : Op ι) (x : V 4) (i) := (N x).b i - LC.divA N x i • 1

lemma formula (N : Op ι) :
    transposed N = (fun x => ((N x).a, fun i => (LC.divA N x i • 1 - rem N x i)ᵀ,
      ((N x).c - ∑ i, pd i (rem N) x i)ᵀ)) := by
  unfold transposed LC.formal LC.remainder LC.divAg Ground.uncurry rem LC.divA
  simp

lemma principal (N : Op ι) (x : V 4) : (transposed N x).a = (N x).a := by
  rw [formula]

lemma rate (a : Mat 4 4) (N : Op ι) (x k : V 4) :
    LC.rate a (LC.divA N x) (transposed N x).b k =
      -(LC.rate a (LC.divA N x) (N x).b k)ᵀ := by
  rw [formula]
  simp only [LC.rate, LC.b, rem, Matrix.transpose_sub, Matrix.transpose_smul,
    Matrix.transpose_one, Matrix.transpose_sum, smul_sub, Finset.sum_sub_distrib, smul_smul,
    ← Finset.sum_smul, dotProduct_comm (LC.divA N x)]
  unfold dotProduct
  abel

variable {x : V 4} {N Q : Op ι}

omit [DecidableEq ι] in
lemma div_sub (hn : DifferentiableAt ℝ N x) (hq : DifferentiableAt ℝ Q x) :
    LC.divA (N - Q) x = LC.divA N x - LC.divA Q x := by
  funext j
  rw [Pi.sub_apply, LC.divA, LC.divA, LC.divA, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change pd i (fun z => (N z).1 - (Q z).1) x i j = _
  rw [pd_fun_sub hn.fst hq.fst]
  rfl

lemma sub (hn : ContDiffAt ℝ 1 N x) (hq : ContDiffAt ℝ 1 Q x)
    (rn : DifferentiableAt ℝ (rem N) x) (rq : DifferentiableAt ℝ (rem Q) x) :
    transposed (N - Q) x = transposed N x - transposed Q x := by
  have de : LC.divA (N - Q) =ᶠ[𝓝 x] LC.divA N - LC.divA Q := by
    filter_upwards [hn.eventually (by decide), hq.eventually (by decide)] with y hn hq using
      div_sub (hn.differentiableAt (by decide)) (hq.differentiableAt (by decide))
  have re : rem (N - Q) =ᶠ[𝓝 x] rem N - rem Q := by
    filter_upwards [de] with y de
    funext i
    simp [rem, de, LC.b, sub_smul]
    abel
  have pd' (i) : pd i (rem (N - Q)) x = pd i (rem N) x - pd i (rem Q) x := by
    rw [re.pd_eq, pd_sub rn rq]
  rw [formula, formula N, formula Q]
  simp [pd', re.eq_of_nhds, de.eq_of_nhds, sub_smul, Finset.sum_sub_distrib, LC.c]
  exact ⟨funext fun i => sub_sub_sub_comm .., sub_sub_sub_comm ..⟩

end

omit [Depth] [Zoom.Early] [Zoom.Slow]
variable {N Q : Hy (Op ι)} {a : Hy ℝ}

omit [DecidableEq ι] in
lemma div_jet (h : AllJetAt subp a N x) : AllJetAt subp a (LC.divA N) x :=
  .pi fun j => .sum fun i _ => ((h.fst.pd i).apply i).apply j

lemma rem_jet (h : AllJetAt subp a N x) : AllJetAt subp a (rem N) x := by
  unfold rem LC.b
  refine .pi fun i => ?_
  bjet [h, div_jet h]

lemma jet (h : AllJetAt subp a N x) : AllJetAt subp a (transposed N) x := by
  simp only [formula]
  have d : AllJetAt subp a (fun x => ∑ i, pd i (rem N) x i) x :=
    .sum fun i _ => ((rem_jet h).pd i).apply i
  unfold LC.a LC.c
  refine .prodMk h.fst (.prodMk (.pi fun i => ?_) ?_) <;> bjet [h, div_jet h, rem_jet h, d]

lemma jet_sub (hn : AllJetAt subp 1 N x) (hq : AllJetAt subp 1 Q x)
    (hc : AllJetAt subp a (N - Q) x) :
    AllJetAt subp a (transposed N - transposed Q) x := by
  refine (jet hc).congr ?_
  filter_upwards [(hn 1).cd, (hq 1).cd, (rem_jet hn 1).cd, (rem_jet hq 1).cd]
    with i n q rn rq
  norm_cast at n q rn rq
  filter_upwards [n.eventually (by decide), q.eventually (by decide),
    rn.eventually (by decide), rq.eventually (by decide)] with y n q rn rq using
      (sub n q (rn.differentiableAt (by decide)) (rq.differentiableAt (by decide))).symm

end Transpose

lemma Model.transpose {ι : Type} [Fintype ι] [DecidableEq ι] {N L : Hy (Op ι)}
    (m : Model b l N L Δ) : Model b l (transposed N) (transposed L) Δ where
  ref_eq := by simpa [Transpose.principal] using m.ref_eq
  base := fun _ hx => Transpose.jet (m.base hx)
  close := fun _ hx => Transpose.jet_sub (m.slow hx) (m.base hx) (m.close hx)
  principal := by simpa [Transpose.principal] using m.principal
  leading := m.leading

namespace Return

variable (h : Base b l) (p : Labeled b l φ w) (m : Shift b l L Δ)
include h p

lemma rate :
    Ev (∀ t ∈ l.interval, b.rate l (transposed b.L) t = -(b.R l t)ᵀ) := by
  filter_upwards [p.spot h] with i spot t ht
  have eq : LC.divA b.L (l.z t) = rayDiv (b.jet (l.z t)) := by
    change (fun j => ∑ i, pd i b.a (l.z t) i j) = _
    simp only [(spot _ ht).pd_a]
    rfl
  change _ = -(b.rate l b.L t)ᵀ
  rw [BackgroundE.rate, BackgroundE.rate, ← eq, Transpose.rate]

variable [RateAPI]
include m

open SmoothBranching.Micro

lemma stable : Stable .backward b l φ w (transposed b.L) (transposed L) Δ := by
  refine ⟨h, p, (m.model h).transpose, ?_⟩
  intro t s ht hs hd
  have e : Ev (‖ampAlong (b.rate l (transposed b.L)) t s‖ = ‖ampAlong (b.rate l b.L) s t‖) := by
    filter_upwards [hs, ht, rate h p, h.cont_rate h.L, h.cont_rate (m.model h).transpose.base]
      with i hs ht eq hr hd
    rw [ampAlong_congr (c := fun t => -(b.rate l b.L t)ᵀ) isPreconnected_Ioo hd
      (fun u hu => eq _ hu) ht hs,
      transpose_reciprocity l.isOpen isPreconnected_Ioo hr hs ht]
    exact Matrix.norm_transpose _
  have eq : Ev (Real.exp (-|s-t|) = Real.exp (-|t-s|)) := .of_forall (by intro; rw [abs_sub_comm])
  ugrow [eq, e, h.damped_metric hs ht hd]
theorem make {F : Hy CField} (hf : Decays l F) :
    ∃ B : Hy CField, ReturnBeam b l φ L Δ F B := by
  have hs := stable h p m
  obtain ⟨B, hb, err⟩ := hs.tail hf
  refine ⟨B, hb, fun hx => err _ hx, ?_⟩
  intro f sf
  let g : Hy (ℝ → Ten ℂ) := fun t => b.drive l t • f t
  have et : Ev (l.event ≤ 2 * T) :=
    h.times.mono fun ⟨_,_,_,_,a,b,_⟩ => (a.trans b).le
  have sub : Ev (Icc l.event (2 * T) ⊆ l.interval) :=
    (h.event_mem.and h.times).mono fun ⟨em,_,_,_,_,_,_,fin⟩ _ ht =>
      ⟨em.1.trans_le ht.1, ht.2.trans_lt fin⟩
  have sol : Ev (∃ v, v (2*T) = 0 ∧ ∀ u ∈ Icc l.event (2*T),
      Sol (b.rate l (transposed b.L)) (b.scalar l φ Δ) g v u) := by
    filter_upwards [hs.regular, h.cont_drive, sf.cont, sub, et] with i r c f sub et
    exact r.solve_on sub ((c.mono sub).smul f) ⟨et, le_rfl⟩ 0
  obtain ⟨v, sol⟩ := ev_exists.mp sol
  refine ⟨v, ?_, ?_⟩
  · filter_upwards [sol, rate h p, sub] with i sol eq sub
    refine ⟨sol.1, fun u hu => ?_⟩
    have ne (A : Mat 10 10) : cx (-A) = -cx A := by ext; simp [cx]
    exact HasDerivAt.congr_deriv (sol.2 _ hu)
      (by rw [eq _ (sub hu), ne, Matrix.neg_mulVec]; rfl)
  · have ht : Ev (2 * T ∈ l.interval) := (sub.and et).mono fun e => e.1 ⟨e.2,le_rfl⟩
    have slow := hb.slow h.toTiming
    refine hs.compare slow ht h.event_mem et (f := g) ?_ ?_ ?_
    · filter_upwards [sol, et] with i sol et
      rw [uIcc_of_ge et]
      exact sol.2
    · have tailtime : Ev (T ≤ l.z (2*T) 0) := by
        filter_upwards [ht, h.ray, h.times] with i ht hr time
        rw [(hr _ ht).time]
        exact time.2.2.2.2.2.1.le
      vgrow [sol.mono And.left, (hb.tail (h.mem ht) tailtime 1).val]
    · intro u hu hi
      have hu' : Ev (u ∈ Icc l.event (2 * T)) := by
        filter_upwards [hu, et] with i hu et
        rwa [uIcc_of_ge et] at hu
      apply hs.discrepancy slow hi
      let z : Hy (Ten ℂ) := scaled r φ (transposed L) B (l.z u)
      have e : ‖z - F (l.z u)‖ ≲[subp] r := by simpa using (err _ (h.mem hi) 1).val
      change ‖b.drive l u • z - g u‖ ≲[subp] r
      have eq : Ev (b.drive l u • z - g u =
          b.drive l u • ((z - F (l.z u)) + (F (l.z u) - f u))) :=
        .of_forall (by intro; rw [sub_add_sub_cancel, smul_sub])
      vgrow [eq, (h.drive_jet hi).val, e, sf.close hu']

end Return

theorem Aimed.raw [RateAPI] {k : Hy (Ten ℂ)} {A : Hy CField}
    (ha : Aimed b l k φ b.L 0 A) (h : Base b l) (p : Labeled b l φ w)
    (hk : Target b l k)
    (constraint : ∀ x : Hy (V 4), Ev (x ∈ l.tube r ∧ l.gate₂ < x 0) →
      NullJet (osc r (-φ) (b.dC (osc r φ A))) x) :
    Raw b l k φ A where
  phase := p.toPhase
  base := ha.incident (shift_base.forward h p) hk
  constraint := constraint _
  shifted m := by
    obtain ⟨A', ha', e⟩ := ha.shift h p m
    exact ⟨A', ha'.incident (m.forward h p) hk, e⟩
  backward m := Return.make h p m

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Beam
