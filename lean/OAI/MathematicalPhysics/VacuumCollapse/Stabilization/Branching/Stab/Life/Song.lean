module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Life.SeamNear
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.SeamLicense
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Life.Field
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabCuspPlayer
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Take.SeamMajor
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.PanelAPI
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Dual.DualReceipt
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroMoser
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Life

open scoped Names

open_stabilization_methods

/-!
# Slot localization and extinction

Concluding the Life interface. We build up from
field localization and prove both exact arguments (as for Ho6) and
variants for patching of negligible errors.

## Patching at the slots

Two principles for recovering smallness of slots and cusp playback.

* If field jets at the tip are negligible, then negligible slots persist
  along the slab by the linearized slot law. We use this *after* obtaining
  smallness of the field. Also in this situation there is only a negligible
  cusp to remove when reading remainder data.
* If remainder data are negligible on a region of the initial slice,
  we get negligible field data there. The issue is to read off that the cusp
  itself is negligible, which in turn requires knowing smallness of field
  jets at the tip. We get this first by looking only at spatial jets of the
  data at the tip (where the cusp data are flat) and using the local wave
  recursion. This doesn't require the first principle to get started!

We arrange the arguments this way because often we must start with data in
remainder form but we propagate the full field.
-/

set_option autoImplicit false

noncomputable section
open scoped Extensions.Matrix SmoothBranching.Ultra.UPar

section
open SmoothBranching SmoothBranching.Stab

open Set Branching.EAlg SmoothBranching.EAlg Branching.Ultra SmoothBranching.Ultra Branching.Cusp SmoothBranching.Cusp Branching.Ground SmoothBranching.Ground
open scoped Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
open scoped SmoothBranching.Weyl.Fast Cusp.Fast

sb_fix_matrix

variable {θ : Turf}
variable {b : Budget} {A B : Hy ℝ} {k n : ℕ}
variable {a z : ℝ}

section Cost

variable {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]

lemma near_bound {v : Hy E} {w : E} (h : Near (nhds w) v) : ‖v‖ ≲ 1 := by
  obtain ⟨_, _, h⟩ := h.bounded
  exact bound_one_iff.mpr ⟨_, h.mono fun e => by rw [abs_norm]; exact e.le⟩

def Cost (b : Budget) (A : Hy ℝ) (v : Hy E) : Prop :=
  ‖v‖ ≲[b] A

namespace Cost

variable {u v : Hy E}

lemma congr (h : Cost b A u) (eq : Ev (v = u)) : Cost b A v :=
  Budget.Bound.trans (.of_abs_le (eq.mono fun e => by dsimp only; rw [e])) h

lemma add (h : Cost b A u) (g : Cost b A v) : Cost b A (u + v) :=
  Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_add_le ..)))
    (.add h g)

lemma prod {w : Hy F} (h : Cost b A u) (g : Cost b A w) : Cost b A (u, w) :=
  Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (by
    intro; dsimp only
    rw [Prod.norm_def]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _)))))
    (.add h g)

lemma zero : Cost b A (E := E) 0 := by
  simp only [Cost, norm_zero]
  exact .zero

lemma near {e : E} (h : Near (nhds e) u) : Cost b 1 u := b.of_bound (near_bound h)

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

lemma clm {L : Hy (E →L[ℝ] F)} (hl : Cost b 1 L) (h : Cost b A u) : Cost b A (L u) :=
  Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (L.le_opNorm u)))
    (by simpa only [one_mul] using Budget.Bound.mul hl h)

end Cost

end Cost

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma jar_cost {f : Hy (V 4 → E)} {x : Hy (V 4)}
    (h : JetAt b n A f x) :
    Cost b A (jar n f x) := by
  have hj : JetAt b 0 A (jar n f) x :=
    JetAt.pi fun s => JetAt.pds _ (h.of_le (.of_forall (by
      simpa using Taylor.mem_through.mp s.property)))
  exact hj.val

end

/-! ## Slot Jacobian -/

/-- Contribution of slot variation to lens variation (including the
displacement of the tip). -/
def tipShift (a : Lens θ (n+1)) : Slots θ →L[ℝ] Lens θ n :=
  (fderiv ℝ Lens.roll (a, 0)).comp (.inr ..)

lemma continuous_tipShift : Continuous (tipShift (θ := θ) (n := n)) :=
  ((Lens.cd_roll.continuous_fderiv one_ne_zero).comp
    (continuous_id.prodMk continuous_const)).clm_comp continuous_const

section

/-- Lens variation with tip *position* and slots held fixed. -/
def reading (τ : Take θ) (s : Song θ) (n : ℕ) (t : ℝ) : Lens θ n :=
  (s.rates, 0, jar n s.tip.g (τ.tip.tip t))

lemma dlens (τ : Take θ) (s : Song θ) (n : ℕ) (t : ℝ) :
    τ.tip.dlens s.tip n t =
      reading τ s n t + tipShift (τ.tip.lens (n+1) t) (s.slots t) := by
  simp only [tipShift, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
    Lens.fd_roll]
  have e (v) : (0 : Lens θ (n+1)).g.step v = 0 := by simp [Jar.step, Lens.g]
  simp only [e, reading, Prod.mk_add_mk, add_zero, zero_add]
  rfl

end

lemma shallow (h : θ.Valid) :
    2 ≤ focus θ ∧ depth θ + 1 ≤ focus θ ∧ focus θ ≤ buffer θ := by
  have hh := high h
  unfold buffer at hh
  unfold focus depth buffer
  omega

variable [Engine]
variable {σ : Hy (Take θ)} {p : Hy Props} {t : Hy ℝ}

/-- Coefficient reading the whole variation. -/
def cooker (τ : Take θ) (t : ℝ) : Lens θ (depth θ) →L[ℝ] Slots θ :=
  fderiv ℝ cook (τ.tip.lens (depth θ) t)

/-- Homogeneous term acting on slot variations. -/
def clock (τ : Take θ) (t : ℝ) : Slots θ →L[ℝ] Slots θ :=
  (cooker τ t).comp (tipShift (τ.tip.lens (depth θ + 1) t))

namespace Scope
open SmoothBranching.Ultra.Extensions

lemma near_lens (h : Scope b σ p) (t : Hy ℝ) (hn : n ≤ focus θ) :
    ∃ v : Lens θ n, v.Fine ∧ Near (nhds v) (σ.tip.lens n t) := by
  obtain ⟨_, _, _, hK, hw, hall⟩ := h.lens
  obtain ⟨v, hv, nh⟩ := hK.exists_near (hall.mono fun e => e t)
  exact ⟨v.low hn, (hw _ hv).toFine, nh.map (Lens.lowL hn).continuous.continuousAt⟩

lemma near_shift (h : Scope b σ p) (t : Hy ℝ) (hn : n+1 ≤ focus θ) :
    ∃ L, Near (nhds L) (tipShift (σ.tip.lens (n+1) t)) := by
  obtain ⟨_, _, nh⟩ := h.near_lens t hn
  exact ⟨_, nh.map continuous_tipShift.continuousAt⟩

variable [LocatorAPI]

lemma near_cooker (h : Scope b σ p) (t : Hy ℝ) :
    ∃ L, Near (nhds L) (cooker σ t) := by
  obtain ⟨_, hv, nh⟩ := h.near_lens t (Nat.le_of_succ_le (shallow h.valid).2.1)
  exact ⟨_, nh.map ((LocatorAPI.smooth h.valid hv).continuousAt_fderiv (by decide))⟩

lemma bound_clock (h : Scope b σ p) (t : Hy ℝ) : ‖clock σ t‖ ≲ 1 := by
  obtain ⟨_, c⟩ := h.near_cooker t
  obtain ⟨_, s⟩ := h.near_shift t (shallow h.valid).2.1
  exact near_bound ((c.prodMk s).map (continuousAt_fst.clm_comp continuousAt_snd))

lemma near_track (h : Scope b σ p) (t : Hy ℝ) :
    ∃ arg, Near (nhds arg) (σ.tip.lens 1 t, deriv σ.tip.q t) := by
  have hm := shallow h.valid
  obtain ⟨_, _, nh⟩ := h.near_lens t (Nat.le_of_succ_le hm.1)
  obtain ⟨_, hv, nh'⟩ := h.near_lens t (Nat.le_of_succ_le hm.2.1)
  have ck := nh'.map (LocatorAPI.smooth h.valid hv).continuousAt
  exact ⟨_, nh.prodMk (ck.congr (h.clear.mono fun e =>
    ((e.law t (mem_univ _)).deriv.trans (LocatorAPI.field ..)).symm))⟩

lemma speed (h : Scope b σ p) (t : Hy ℝ) :
    Cost b 1 (σ.tip.speed t) := by
  obtain ⟨_, nh⟩ := h.near_track t
  exact Cost.near ((Near.const _).prodMk (nh.map
    (Lens.cd_track (k := 0)).continuous.continuousAt))

end Scope

/-! ## Slot responses -/

structure Part (b : Budget) (σ : Hy (Take θ)) (p : Hy Props) (T : Set ℝ)
    (s : Hy (Song θ)) : Prop extends Scope b σ p where
  ticks : Ticks b σ T s
  smooth : Ev (s.u.Class (buffer θ) T)

variable {s : Hy (Song θ)} {T : Set ℝ}

/-- Cost of driving the slot equation. -/
structure Amp (b : Budget) (σ : Hy (Take θ)) (s : Hy (Song θ)) (t A : Hy ℝ) : Prop where
  err : Cost b A (deriv s.slots t - σ.tip.dfield s.tip t)
  jet : JetAt b (buffer θ) A s.u.uncurry (σ.tip.tip t)

namespace Part

lemma diff (h : Part b σ p T s) (ht : Ev (t ∈ T)) :
    Ev (DifferentiableAt ℝ s.slots t) :=
  (h.ticks.slots.and ht).mono fun ⟨hq, ht⟩ => (hq _ ht).differentiableAt (by decide)

lemma tipCd (h : Part b σ p T s) (ht : Ev (t ∈ T)) :
    Ev (ContDiffAt ℝ (buffer θ) s.u.uncurry (σ.tip.tip t)) :=
  (h.smooth.and ht).mono fun ⟨hu, ht⟩ => hu.at ht

lemma tiny_amp (h : Part b σ p T s) (ht : Ev (t ∈ T))
    (jet : jnorm (buffer θ) s.u.uncurry (σ.tip.tip t) ≺[b] 1)
    (g : A ≺[b] 1) :
    ∃ R : Hy ℝ, R ≺[b] 1 ∧ Amp b σ s t R ∧ A ≲[b] R := by
  obtain ⟨_, c, e, j⟩ := common (h.ticks.law t ht) jet
  obtain ⟨_, d, cb, ab⟩ := common c g
  exact ⟨_, d, ⟨e.trans cb, h.tipCd ht, j.trans cb⟩, ab⟩

end Part

lemma Amp.g (ha : Amp b σ s t A) (low : n ≤ buffer θ) :
    JetAt b n A s.tip.g (σ.tip.tip t) :=
  JetAt.zero.prodMk (ha.jet.of_le (.of_forall low))

namespace Part

lemma input (h : Part b σ p T s) (ha : Amp b σ s t A) (low : n ≤ focus θ) :
    Cost b A (reading σ s n t) :=
  (Cost.zero.congr h.ticks.rates).prod (Cost.zero.prod
    (jar_cost (ha.g (low.trans (shallow h.valid).2.2))))

variable [LocatorAPI]

/-- Inhomogeneous term in slot variation.

Includes variation of field jets read in slot dynamics; the effect from
tip motion has already been included in the Jacobian `clock` multiplying
the slot variations.
-/
lemma forcing (h : Part b σ p T s) (ha : Amp b σ s t A) :
    Cost b A (deriv s.slots t - clock σ t (s.slots t)) := by
  have hm := shallow h.valid
  have low := Nat.le_of_succ_le hm.2.1
  obtain ⟨_, c⟩ := h.near_cooker t
  refine (ha.err.add ((Cost.near c).clm (h.input ha low))).congr ?_
  filter_upwards [(ha.g (low.trans hm.2.2)).cd] with _ cd
  rw [LocatorAPI.dfield cd, dlens, map_add, sub_add_eq_sub_sub_swap, cooker, sub_add_cancel]
  rfl

/-- Persistence when the field supplies negligible readings all along. -/
lemma persist (h : Part b σ p (Icc a z) s) (ht : Ev (t ∈ Icc a z))
    (ic : ‖s.slots a‖ ≺[b] 1)
    (j : ∀ t : Hy ℝ, Ev (t ∈ Icc a z) →
      jnorm (buffer θ) s.u.uncurry (σ.tip.tip t) ≺[b] 1) :
    ‖s.slots t‖ ≺[b] 1 := by
  refine Laser.Dual.odeTiny ((Laser.Dual.time_bound ht).sub (.const _))
    (fun t _ => h.bound_clock t) ?_ ic
  intro r hr
  have hx : Ev (r ∈ Icc a z) :=
    (ht.and hr).mono fun e => Icc_subset_Icc_right e.1.2 ((uIcc_of_le e.1.1) ▸ e.2)
  obtain ⟨_, cost, amp, _⟩ := h.tiny_amp hx (j r hx) ic
  exact ⟨h.diff hx, Negligible.down (h.forcing amp) cost⟩

lemma directions (h : Part b σ p T s) (ha : Amp b σ s t A)
    (slots : Cost b A (s.slots t)) :
    Cost b A (σ.tip.delta s.tip t) ∧ Cost b A (σ.tip.dspeed s.tip t) := by
  have hm := shallow h.valid
  have low := Nat.le_of_succ_le hm.1
  obtain ⟨_, c⟩ := h.near_shift t hm.1
  have l : Cost b A (σ.tip.dlens s.tip 1 t) :=
    ((h.input ha low).add ((Cost.near c).clm slots)).congr (.of_forall (dlens ..))
  constructor
  · refine Cost.zero.prod (((Cost.near (.const Lens.viewL)).clm l).congr ?_)
    filter_upwards [h.clear, (ha.g (low.trans hm.2.2)).cd] with _ e cd
    exact (Input.view_dlens
      ((e.reg.base.tip (mem_univ t)).of_le (Nat.cast_le.mpr (hm.1.trans hm.2.2))) cd).symm
  · have c : Cost b 1 (clock σ t) := b.of_bound (h.bound_clock _)
    have w : Cost b A (deriv s.slots t) :=
      ((h.forcing ha).add (c.clm slots)).congr (.of_forall (sub_add_cancel ..).symm)
    obtain ⟨_, nh⟩ := h.near_track t
    exact Cost.zero.prod ((Cost.near (nh.map
      (Lens.cd_track.continuous_fderiv one_ne_zero).continuousAt)).clm (l.prod w))

end Part

/-! ## Recording cusp data -/

local notation "Pair" => Phase (Ten ℝ)

/-- Both data of cusp subtraction via the linearized playback formula
(with silent tape variation). -/
def playData (τ : Take θ) (s : Song θ) (t : ℝ) : Pair :=
  let f := fderiv ℝ (emit θ τ.cut τ.P (fun _ => τ.tape))
  let p := τ.tip.sample t
  (fun x => f (p x) (τ.tip.delta s.tip t),
   fun x => fderiv ℝ f (p x) (τ.tip.speed t) (τ.tip.delta s.tip t) +
            f (p x) (τ.tip.dspeed s.tip t))

variable [EmitAPI]

lemma Part.data (h : Part b σ p T s) (ht : Ev (t ∈ T)) :
    Ev ((σ.dcusp s).pair t = playData σ s t) := by
  have hi := high h.valid
  filter_upwards [h.clear, h.ticks.tape, h.diff ht, h.tipCd ht] with _ e tape hd cd
  have hw := e.reg.view (mem_univ t)
  have hc := (e.reg.base.tip (mem_univ t)).of_le
    (by exact_mod_cast show 2 ≤ buffer θ by omega : (2 : WithTop ℕ∞) ≤ _)
  have hv : ContDiffAt ℝ 1 s.tip.g (σ.tip.tip t) :=
    contDiffAt_const.prodMk (cd.of_le (Nat.one_le_cast.mpr (by omega)))
  have hq := (e.law t (mem_univ _)).differentiableAt
  rw [Take.dcusp_apply, tape]
  apply Prod.ext <;> funext x <;> dsimp only [pair]
  · rw [EmitAPI.dplay h.valid e.pos _ _ hw x, map_zero, Pi.zero_apply, add_zero]
    rfl
  · rw [Input.dplay_dt h.valid e.pos hw hc hv hq hd _ _ x, map_zero, fderiv_zero]
    simp only [Pi.zero_apply, zero_apply, add_zero]
    rfl

lemma Part.slice [Tracks] [LawAPI] (h : Part b σ p T s) (ht : Ev (t ∈ T)) :
    Ev ((σ.slice t s).pair = s.u.pair t - (σ.dcusp s).pair t) := by
  have hi := high h.valid
  have hr := headroom h.valid
  filter_upwards [ht, h.clear, h.smooth, h.ticks.slots] with _ ht e cd slots
  have c := cd.of_le (by omega : 1 ≤ buffer θ)
  have d : (σ.dcusp s).Class 1 T :=
    (EmitAPI.class_dplay h.valid e.pos ((plays_three h.valid _ _).mono (by decide))
      ((plays_three h.valid _ _).mono (by decide)) (e.reg.toWell.mono (subset_univ T))
      ((e.reg.base.u.of_le (by omega)).mono (subset_univ T))
      ((e.slots.of_le (by omega)).mono (subset_univ T)) c slots).1
  have rem : (σ.drem s).Class 1 T := c.sub d
  rw [LawAPI.slice_pair rem ht]
  refine Prod.ext rfl (funext fun x => ?_)
  exact deriv_sub ((c.time ht x).differentiableAt (by decide))
    ((d.time ht x).differentiableAt (by decide))

/-! ## Flatness of cusp data -/

variable {x : Hy (V 3)}

def rows (θ : Turf) := buffer θ + 4

omit [Engine] [EmitAPI] in
lemma reach (h : θ.Valid) :
    Reach θ (rows θ + 2) 0 ∧ Reach θ (rows θ + 2) 0.001 := by
  have hk : ((rows θ + 2 : ℕ) : ℝ) ≤ θ.S / 2 - 6 := by
    unfold rows buffer N
    upar at h.tower
  exact ⟨⟨le_rfl, by norm_num, by linarith⟩, ⟨by norm_num, le_rfl, by linarith⟩⟩

def emitter (τ : Take θ) :=
  emit θ τ.cut τ.P (fun _ => τ.tape)

def EmitJet (b : Budget) (σ : Hy (Take θ)) (A t : Hy ℝ) (x : Hy (V 3)) : Prop :=
  JetAt b (rows θ + 2) A (emitter σ) (σ.tip.sample t x)

def site (τ : Take θ) (t : ℝ) : V 3 := sp (τ.tip.tip t)

omit [Engine] [EmitAPI] in
lemma site_eq (τ : Take θ) (t : ℝ) : tx t (site τ t) = τ.tip.tip t := tx_sp (τ.tip.tip t)

namespace Scope

lemma emitter_cd (h : Scope b σ p) (t : Hy ℝ) (x : Hy (V 3)) :
    Ev (ContDiffAt ℝ (rows θ + 2 : ℕ) (emitter σ) (σ.tip.sample t x)) :=
  h.clear.mono fun e => EmitAPI.cd h.valid e.pos (.inl (reach h.valid).2)
    (e.reg.view (mem_univ _)) _

lemma emitter_flat (h : Scope b σ p) (t : Hy ℝ) : EmitJet b σ 0 t (site σ t) := by
  refine ⟨h.emitter_cd t _, .of_le (.of_forall (jnorm_nonneg ..)) ?_⟩
  filter_upwards [h.clear] with _ e
  refine jnorm_le_iff.mpr fun i hi => ?_
  rw [Input.sample, emitter, site_eq]
  exact norm_le_zero_iff.mpr (EmitAPI.flat h.valid e.pos (.inl ((reach h.valid).2.mono hi))
    (e.reg.view (mem_univ _)) t)

lemma emitter_bound (h : Scope b σ p) (t : Hy ℝ) (x : Hy (V 3)) : EmitJet b σ 1 t x := by
  obtain ⟨c, hc, _, hK, hw, hall⟩ := h.lens
  obtain ⟨R, hR, D, g, hd⟩ := h.tape
  obtain ⟨P, hp, hP⟩ := h.period
  obtain ⟨C, bound⟩ := EmitAPI.bound h.valid (zero_lt_one.trans_le hp) hR
    (hK.image (Lens.cd_view (k := 0)).continuous)
    (cut := c) (by rintro _ ⟨_, ha, rfl⟩; exact hw _ ha)
    (reach h.valid).1
  have cost : C * D ≲[b] 1 := by simpa only [mul_one] using (Budget.Bound.const C).mul hd
  refine ⟨h.emitter_cd t _, Budget.Bound.trans
    (.of_le (.of_forall (jnorm_nonneg ..)) ?_) cost⟩
  filter_upwards [hc, hall, hP, g] with _ hc hk hP h
  apply jnorm_le_iff.mpr
  rw [Input.sample, emitter, hc, hP]
  intro i hi
  have g := (tape_valid θ P 0 R).mono (tape_const h.1 le_rfl) h.2
  simpa only [zero_mul, Real.exp_zero, mul_one] using
    bound _ ⟨_, hk t, Input.view_lens _⟩ (tx t x) _ D g i hi

end Scope

omit [Engine] [EmitAPI] in
lemma sample {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (Sample θ → E)}
    (h : JetAt b k B f (σ.tip.sample t x)) :
    JetAt b k B (f ∘ σ.tip.sample t) x :=
  space (h.comp_centered (f := fun y => (y, σ.tip.view t)) (by
    simp only [Prod.mk_sub_mk, sub_self]
    exact (center _).prodMk JetAt.zero) (.const _))

variable [LocatorAPI]

namespace Part

lemma play_cost (h : Part b σ p T s) (ht : Ev (t ∈ T))
    (amp : Amp b σ s t A)
    (slots : Cost b A (s.slots t))
    (em : EmitJet b σ B t x) :
    JetAt b (rows θ) (B * A) ((σ.dcusp s).pair t).1 x ∧
    JetAt b (rows θ) (B * A) ((σ.dcusp s).pair t).2 x := by
  obtain ⟨d, ds⟩ := h.directions amp slots
  unfold EmitJet at em
  have j := em.fderiv
  have j₁ := sample (j.of_le (.of_forall (Nat.le_succ _)))
  have j₂ := (sample j.fderiv).clm_apply (.const (h.speed t)) (.const _)
  simp only [mul_one] at j₂
  exact ⟨(j₁.clm_apply (.const d) (.const _)).congr
      ((h.data ht).mono fun e => by rw [e]; exact .rfl),
    ((j₂.clm_apply (.const d) (.const _)).add (j₁.clm_apply (.const ds) (.const _))).congr
      ((h.data ht).mono fun e => by rw [e]; exact .rfl)⟩

lemma faint [Tracks] [LawAPI] (h : Part b σ p T s) (ht : Ev (t ∈ T))
    (slots : ‖s.slots t‖ ≺[b] 1)
    (jet : jnorm (buffer θ) s.u.uncurry (σ.tip.tip t) ≺[b] 1) :
    Faint b σ s t where
  slots := slots
  dcusp x := by
    obtain ⟨_, cost, amp, hs⟩ := h.tiny_amp ht jet slots
    have hh := h.play_cost ht amp hs (h.emitter_bound t x)
    simp only [one_mul] at hh
    exact ⟨Negligible.down hh.1.val cost, Negligible.down hh.2.val cost⟩
  pair := h.slice ht

end Part

/-! ## Reading remainder data -/

variable [Tracks] [LawAPI]
variable {U : Hy (Set (V 4))} {ε : ℝ}

section

omit [Engine] [EmitAPI] [LocatorAPI] [Tracks] [LawAPI]

/-- Small value data or zero local data. -/
def Recedes (b : Budget) (S : Hy (Set (V 3))) (x : Hy (V 3)) (f : Hy (V 3 → Ten ℝ)) : Prop :=
  (∀ y : Hy (V 3), Ev (y ∈ S) → ‖f y‖ ≺[b] 1) ∨
    Ev (∀ᶠ y in nhds x, y ∈ S → f y = 0)

lemma Recedes.congr {S : Hy (Set (V 3))} {f g : Hy (V 3 → Ten ℝ)}
    (h : Recedes b S x f) (e : Ev (f = g)) : Recedes b S x g :=
  h.imp (fun h y hy => Negligible.congr (e.mono fun h => by simp only [h]) (h y hy))
    (fun h => (e.and h).mono fun ⟨e,h⟩ => by simpa only [e] using h)

/-- If a remainder datum is negligible then so is the corresponding
field datum *jet at the tip*. -/
lemma remnant {S : Hy (Set (V 3))} {f g : Hy (V 3 → Ten ℝ)}
    (thick : Ev (Thick ε S)) (hx : Ev (x ∈ S)) (low : n < k)
    (field : Pack b k 1 S f)
    (cusp : Pack b k 1 S g)
    (flat : JetAt b k 0 g x)
    (tiny : Recedes b S x (f - g)) :
    jnorm n f x ≺[b] 1 := by
  have both : Pack b k 1 S (f - g) := fun _ hx => (field _ hx).sub (cusp _ hx)
  obtain ⟨A, cost, pack⟩ : ∃ A : Hy ℝ, A ≺[b] 1 ∧ JetAt b n A (f - g) x := by
    rcases tiny with tiny | tiny
    · obtain ⟨A, cost, pack⟩ := both.tiny thick low tiny
      exact ⟨A, cost, pack _ hx⟩
    · have cd := ((both _ hx).of_le (.of_forall low.le)).cd
      refine ⟨0, Negligible.zero (.of_forall rfl), cd, ?_⟩
      refine Budget.Bound.of_abs_le ?_
      filter_upwards [thick, hx, cd, tiny] with _ h hx c tiny
      have he := h.eq_jnorm hx c (contDiffAt_const (c := 0)) tiny
      rw [he, jnorm_const, norm_zero]
  have j := pack.add ((flat.of_le (.of_forall low.le)).mono .zero)
  simp only [Pi.sub_apply, sub_add_cancel] at j
  exact Negligible.down j.bound cost

lemma tiny_low {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Hy (E → F)} {x : Hy E}
    (h : jnorm k f x ≺[b] 1) (low : n ≤ k) : jnorm n f x ≺[b] 1 :=
  Negligible.of_le (.of_forall (jnorm_nonneg ..)) (.of_forall (jnorm_mono low ..)) h

lemma coarse (h : A ≺[b] 1) : A ≲[b] 1 :=
  (b.total ..).resolve_right h

end

open Branching.Ha SmoothBranching.Ha

namespace Part

variable [CabinetAPI]

/-- Pass from negligible remainder data and residual jets to
negligible field jets at the tip and thus negligible cusp. -/
lemma source (h : Part b σ p T s)
    (ht : Ev (t ∈ T))
    (room : Room ε U)
    (tip : Ev (σ.tip.tip t ∈ closure U))
    (finite : FinitePt (σ.tip.tip t))
    (field : Pack b (rows θ + 1) 1 (plot U T) s.u.uncurry)
    (tiny : ‖(σ.slice t s).slots‖ ≺[b] 1)
    (tiny_val : Recedes b (shore U t) (site σ t) (σ.slice t s).pair.1)
    (tiny_dt : Recedes b (shore U t) (site σ t) (σ.slice t s).pair.2)
    (res : jnorm (buffer θ) (localOp σ p s.u) (σ.tip.tip t) ≺[b] 1) :
    Faint b σ s t := by
  have jet := field _ (tip.and ht)
  have slots : ‖s.slots t‖ ≺[b] 1 := by simpa only [LawAPI.slice_slots] using tiny
  have amp : Amp b σ s t 1 :=
    ⟨coarse (h.ticks.law _ ht), jet.of_le (.of_forall (Nat.le_add_right _ 5))⟩
  have flat := h.play_cost ht amp (coarse slots) (h.emitter_flat t)
  have bounded (x : Hy (V 3)) := h.play_cost ht amp (coarse slots) (h.emitter_bound t x)
  simp only [mul_one] at flat bounded
  obtain ⟨f, g⟩ := field.spatial ht
  have eqn := h.slice ht
  have shore : Ev (site σ t ∈ shore U t) := tip
  have low : buffer θ + 2 < rows θ := by unfold rows; omega
  have val := remnant (room.shore t) shore low (f.of_le (Nat.le_succ _))
    (fun x _ => (bounded x).1) flat.1 (tiny_val.congr (eqn.mono (congrArg Prod.fst)))
  have dt := remnant (room.shore t) shore (lt_trans (Nat.lt_succ_self _) low) g
    (fun x _ => (bounded x).2) flat.2 (tiny_dt.congr (eqn.mono (congrArg Prod.snd)))

  -- Recover full jets at the tip. Hence no significant cusp on this slice.
  have cl := (h.lc finite).of_le (.of_forall (Nat.le_add_right (buffer θ) 100))
  have cd := (jet.of_le (.of_forall (low.le.trans (Nat.le_succ _)))).cd
  apply h.faint ht slots
  refine tiny_low (lc_tiny (t := t) (x := site σ t) cl
    (h.ticket.mono fun e => .of_forall e.normalized) cd ?_ ?_ res) (Nat.le_add_right _ _)
  · simpa only [pair_1]
  · refine Negligible.congr ?_ dt
    have hi := high h.valid
    filter_upwards [h.smooth, ht] with _ c ht
    rw [pair_2 (c.of_le (by omega)) ht]

end Part

/-! ## Patching -/

variable {fb : Bool}

omit [Engine] [EmitAPI] [LocatorAPI] [Tracks] [LawAPI] in
lemma TinyWave.data {u : Hy (Ground (Ten ℝ))}
    (h : TinyWave b U T k u) (hi : 1 ≤ k)
    (smooth : Ev (u.Class 1 T)) (ht : Ev (t ∈ T)) :
    TinyPair b U t (u.pair t) := by
  intro x hx
  have cost := tiny_low (h (tx t x) hx ht) hi
  have j : JetAt b (0+1) (jnorm 1 u.uncurry (tx t x)) u.uncurry (tx t x) :=
    ⟨(smooth.and ht).mono (fun e => e.1.at e.2), .rfl⟩
  constructor
  · exact Negligible.congr (.of_forall (by intro; rw [uncurry_tx]; rfl))
      (Negligible.down j.val cost)
  · refine Negligible.congr ?_ (Negligible.down (j.pd 0).val cost)
    filter_upwards [smooth, ht] with _ c ht
    rw [← pair_2 c ht]; rfl

variable [CabinetAPI] [RegAPI] [RunAPI] [Ha.StateAPI] [Wedge.StencilOuterAPI]
variable [PDE.FinitePropagation] [Lor.LimitAPI] [Lor.PathCalc]

lemma Patch.song (P : Patch b σ p a z ε U) (start : Ev (σ.Start fb a))
    (hears : fb = true → Ev (Hears σ U (Icc a z)))
    (sees : Ev (Sees σ U (Icc a z)))
    (hi : buffer θ + 10 ≤ k)
    (loc : Local b σ fb U (Icc a z) k s.u)
    (ticks : Ticks b σ (Icc a z) s)
    (ic : TinyBlank b U a (σ.slice a s)) :
    TinyWave b U (Icc a z) (k-1) s.u ∧
      ∀ t : Hy ℝ, Ev (t ∈ Icc a z) → Faint b σ s t ∧ TinyBlank b U t (σ.slice t s) := by
  have h : Part b σ p (Icc a z) s :=
    ⟨P.toScope, ticks, loc.smooth.mono fun c => c.of_le (by omega)⟩
  have bot : Ev (a ∈ Icc a z) := .of_forall (left_mem_Icc.mpr P.az.le)
  have tip {t : Hy ℝ} (ht : Ev (t ∈ Icc a z)) : Ev (σ.tip.tip t ∈ closure U) :=
    (sees.and ht).mono fun e => e.1 _ e.2
  have start_slice : Faint b σ s a := by
    apply h.source bot P.room (tip bot) (P.finite ((tip bot).and bot))
      (loc.pack.of_le (by unfold rows; omega)) ic.1
      (Or.inl fun x hx => (ic.2 x hx).1) (Or.inl fun x hx => (ic.2 x hx).2)
    obtain ⟨_, pos, span⟩ := P.span
    have P' := P.restrict ⟨lt_min P.az (mid_later pos 0), min_le_left ..⟩
    obtain ⟨_, cost, res⟩ := P'.residual (P.free_lead start P.yard loc span) (by omega)
      (by unfold orders; omega : buffer θ < orders θ)
    exact Negligible.down (res _ ((tip bot).and
      (.of_forall (left_mem_Icc.mpr P'.az.le)))).bound cost
  have big := high P.valid
  have w := P.wave start hears (by omega) loc (start_slice.blank_iff.mp ic)
  have jets t ht := tiny_low (w _ (tip (t := t) ht) ht) (by omega : buffer θ ≤ k-1)
  refine ⟨w, fun t ht => ?_⟩
  have f := h.faint ht (h.persist ht start_slice.slots jets) (jets t ht)
  exact ⟨f, f.blank_iff.mpr (w.data (by omega) (h.smooth.mono fun c => c.of_le (by omega)) ht)⟩

theorem Scope.license (h : Scope b σ p) : License b σ where
  clear := h.clear
  wave az start yard := Patch.wave ⟨h, az, yard⟩ start
  faint _ ticks smooth := Part.faint ⟨h, ticks, smooth⟩
  song az start yard := Patch.song ⟨h, az, yard⟩ start

public theorem Clear.license {τ : Take θ} (h : Clear τ) (b : Budget) : License b τ := by
  obtain ⟨_, t⟩ := h.exists_ticket
  exact (t.scope b).license

/-- Patching at Stack vertices. -/
public theorem licenseStack : LicenseStackAPI where
  license h hs off := (scope_vertex h hs off).license

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Life.licenseStack

end

/-! ## Exact localization -/

section
open SmoothBranching.Extensions
open SmoothBranching SmoothBranching.Stab

open _root_.Set Branching.EAlg SmoothBranching.EAlg Branching.Ultra SmoothBranching.Ultra Branching.Cusp SmoothBranching.Cusp Branching.Ground SmoothBranching.Ground Branching.Micro SmoothBranching.Micro Branching.Ha SmoothBranching.Ha
open scoped Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
open scoped SmoothBranching.Weyl.Fast Cusp.Fast

sb_fix_matrix

variable {b : Budget} {θ : Turf} {τ : Take θ} {s : Song θ} {ε a z t : ℝ}
variable {U : Set (V 4)} {fb : Bool}

lemma pack_of_per {k : ℕ} {u : Ground (Ten ℝ)}
    (az : a < z) (hu : u.Class k (Icc a z)) (per : u.Per (Icc a z))
    (roomy : Wedge.Roomy ε U) (pos : 0 < ε) :
    Pack b k 1 (plot U (Icc a z)) u.uncurry := by
  let K := (fun p => tx p.1 p.2) '' (Icc a z ×ˢ cube)
  have hK : IsCompact K :=
    (isCompact_Icc.prod isCompact_cube).image (continuous_fst.tx continuous_snd)
  obtain ⟨C, bound⟩ := hK.exists_bound_of_continuousOn
    (f := jnorm k u.uncurry) (by
      rintro _ ⟨⟨_, _⟩, ⟨ht, _⟩, rfl⟩
      exact (hu.at ht).continuousAt_jnorm.continuousWithinAt)
  intro x hx
  refine ⟨hx.mono (fun h => hu.at h.2), Budget.Bound.trans
    (.of_le (.of_forall (jnorm_nonneg ..)) ?_) (.const C)⟩
  filter_upwards [hx] with _ hx
  obtain ⟨n, hn⟩ := cube_shift (sp x)
  let d := tx 0 (grid n)
  have ht (y : V 4) : (y+d) 0 = y 0 := add_zero _
  have ht' : (x+d) 0 ∈ Icc a z := (ht x).symm ▸ hx.2
  have inK : x + d ∈ K :=
    ⟨((x+d) 0, sp (x+d)), ⟨ht', by simpa only [sp_add, d, sp_tx] using hn⟩, tx_sp (x+d)⟩
  have e := (thick_plot roomy pos az).eq_jnorm hx (hu.at hx.2)
    ((hu.at ht').comp _ (f := fun y => y + d) (contDiffAt_id.add contDiffAt_const))
    (.of_forall fun y hy => by
      simp only [Function.comp_apply, uncurry, ht, sp_add]
      simpa only [d, sp_tx] using (per _ hy.2 (sp y) n).symm)
  rw [e, Function.comp_def, jnorm_comp_add_right]
  exact (le_abs_self _).trans (bound _ inK)

lemma const_zero {E : Type} [NormedAddCommGroup E] {x : E}
    (h : ‖x‖ ≺[b] 1) : x = 0 := by
  by_contra ne
  apply h
  simpa [ne] using (Budget.Bound.const (b := b) ‖x‖⁻¹).mul (.refl ‖x‖)

lemma TinyBlank.blank {state : State θ} (h : TinyBlank b U t state) : Blank U t state :=
  ⟨const_zero h.1, fun x hx =>
    (h.2 x (.of_forall hx)).imp const_zero const_zero⟩

variable [Engine] [Tracks]

lemma Faint.bare (h : Faint b τ s t) : Bare τ s t := by
  have e : (τ.dcusp s).pair t = 0 :=
    Prod.ext (funext fun x => const_zero (h.dcusp x).1)
      (funext fun x => const_zero (h.dcusp x).2)
  exact ⟨const_zero h.slots, e, by rw [ev_const.mp h.pair, e, sub_zero]⟩

variable [LawAPI] [CabinetAPI] [RunAPI] [RegAPI]
variable {p : Props}

omit [Tracks] [LawAPI] in
lemma Ticket.part (h : Ticket τ p) (hs : τ.TuneOn fb (Icc a z) s)
    (rates : s.rates = 0) (tape : s.tape = 0) :
    Part .base τ p (Icc a z) s := by
  have hi := headroom h.valid
  unfold orders at hi
  exact ⟨h.scope _, .of_tune _ (.of_forall hs) (.of_forall rates) (.of_forall tape),
    .of_forall (hs.smooth.of_le (by omega))⟩

omit [Tracks] [LawAPI] [RunAPI] [RegAPI] in
lemma Ticket.source_jet (h : Ticket τ p) (az : a < z) (start : τ.Start fb a)
    (hs : τ.TuneOn fb (Icc a z) s)
    (roomy : Wedge.Roomy ε U) (pos : 0 < ε)
    (tip : τ.tip.tip a ∈ closure U)
    (force : ∀ᶠ x in nhds (τ.tip.tip a),
      x ∈ closure U → x 0 ∈ Icc a z → s.force.uncurry x = 0) :
    jnorm (buffer θ) (localOp τ p s.u) (τ.tip.tip a) = 0 := by
  have hi := headroom h.valid
  unfold orders at hi
  have bot := left_mem_Icc.mpr az.le
  refine ((thick_plot roomy pos az).eq_jnorm ⟨tip, bot⟩
    (h.local_cd (by omega) ((hs.smooth.of_le (by omega)).at bot))
    (contDiffAt_const (c := 0)) ?_).trans (by rw [jnorm_const, norm_zero])
  have rad : rad (sp (τ.tip.tip a)) < 0.133 :=
    lt_trans (h.foot a (mem_univ _) _ ⟨0, Metric.mem_closedBall_self h.reg.pos.le, rfl⟩).1
      (by norm_num)
  have half : (τ.tip.tip a) 0 < a + τ.setup.span / 2 :=
    lt_add_of_pos_right _ (half_pos h.schedule.1)
  filter_upwards [force,
    (continuous_rad.comp continuous_sp).continuousAt.eventually (gt_mem_nhds rad),
    (continuous_apply _).continuousAt.eventually (gt_mem_nhds half)]
    with x hh hx ht hu
  have xc : x ∈ chamber := ⟨rad_nonneg _, le_of_lt hx⟩
  rw [← h.local_eq _ xc, ← h.lead _ start xc ⟨hu.2.1, le_of_lt ht⟩]
  exact (hs.eqn _ hu.2 (chamber_iff.mp xc)).trans (hh hu.1 hu.2)

variable [EmitAPI] [LocatorAPI]

public theorem Clear.bare
    (h : Clear τ)
    (_az : a < z)
    (start : τ.Start fb a)
    (flow : τ.FlowOn fb (Icc a z) s)
    (rates : s.rates = 0)
    (tape : s.tape = 0)
    (ht : t ∈ Icc a z)
    (slots : s.slots t = 0)
    (jet : jnorm (Cusp.buffer θ) s.u.uncurry (τ.tip.tip t) = 0) :
    Bare τ s t := by
  obtain ⟨_, ticket⟩ := h.exists_ticket
  have part := ticket.part (flow.tune h.toBasic start.stage) rates tape
  exact (part.faint (.of_forall ht) (Negligible.zero (.of_forall (by intro; rw [slots, norm_zero])))
    (Negligible.zero (.of_forall jet))).bare

public theorem Clear.tail
    (h : Clear τ)
    (az : a < z)
    (start : τ.Start fb a)
    (flow : τ.FlowOn fb (Icc a z) s)
    (rates : s.rates = 0)
    (tape : s.tape = 0)
    (ic : s.slots a = 0)
    (jets : ∀ t ∈ Icc a z, jnorm (Cusp.buffer θ) s.u.uncurry (τ.tip.tip t) = 0) :
    ∀ t ∈ Icc a z, Bare τ s t := by
  obtain ⟨_, ticket⟩ := h.exists_ticket
  have part := ticket.part (flow.tune h.toBasic start.stage) rates tape
  intro t ht
  apply h.bare az start flow rates tape ht _ (jets t ht)
  exact const_zero (part.persist (.of_forall ht)
    (Negligible.zero (.of_forall (by intro; rw [ic, norm_zero])))
    (fun _ hr => Negligible.zero (hr.mono (jets _))))

public theorem Clear.near_source
    (h : Clear τ)
    (az : a < z)
    (start : τ.Start fb a)
    (flow : τ.FlowOn fb (Icc a z) s)
    (rates : s.rates = 0)
    (tape : s.tape = 0)
    (roomy : Wedge.Roomy ε U)
    (pos : 0 < ε)
    (tip : τ.tip.tip a ∈ closure U)
    (ic : (τ.slice a s).slots = 0 ∧
      ∀ᶠ x in nhds (sp (τ.tip.tip a)), tx a x ∈ closure U →
        (τ.slice a s).pair.1 x = 0 ∧ (τ.slice a s).pair.2 x = 0)
    (force : ∀ᶠ x in nhds (τ.tip.tip a),
      x ∈ closure U → x 0 ∈ Icc a z → s.force.uncurry x = 0) :
    Bare τ s a := by
  obtain ⟨_, ticket⟩ := h.exists_ticket
  have hs := flow.tune h.toBasic start.stage
  have part := ticket.part hs rates tape
  have hi := headroom h.valid
  unfold orders at hi
  exact (part.source (.of_forall (left_mem_Icc.mpr az.le))
    ⟨pos, .of_forall roomy⟩ (.of_forall tip)
    ⟨_, isCompact_singleton, .of_forall rfl⟩
    ((pack_of_per az hs.smooth hs.per roomy pos).of_le (by unfold rows; omega))
    (Negligible.zero (.of_forall (by intro; rw [ic.1, norm_zero])))
    (Or.inr (.of_forall (ic.2.mono fun _ h hx => (h hx).1)))
    (Or.inr (.of_forall (ic.2.mono fun _ h hx => (h hx).2)))
    (Negligible.zero (.of_forall (ticket.source_jet az start hs roomy pos tip force)))).bare

public theorem Clear.source
    (h : Clear τ)
    (az : a < z)
    (start : τ.Start fb a)
    (flow : τ.FlowOn fb (Icc a z) s)
    (rates : s.rates = 0)
    (tape : s.tape = 0)
    (roomy : Wedge.Roomy ε U)
    (pos : 0 < ε)
    (tip : τ.tip.tip a ∈ closure U)
    (ic : Blank U a (τ.slice a s))
    (force : ∀ᶠ x in nhds (τ.tip.tip a),
      x ∈ closure U → x 0 ∈ Icc a z → s.force.uncurry x = 0) :
    Bare τ s a := by
  exact h.near_source az start flow rates tape roomy pos tip
    ⟨ic.1, .of_forall ic.2⟩ force

public theorem near : NearAPI := ⟨Clear.near_source⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Life.near

variable [Ha.StateAPI] [Wedge.StencilOuterAPI]
variable [PDE.FinitePropagation] [Lor.LimitAPI] [Lor.PathCalc]

public theorem Clear.silence
    (h : Clear τ)
    (az : a < z)
    (start : τ.Start fb a)
    (yard : Yard τ ε U (Icc a z))
    (hears : fb = true → Hears τ U (Icc a z))
    (sees : Sees τ U (Icc a z))
    (flow : τ.FlowOn fb (Icc a z) s)
    (data : Bypass U (Icc a z) s)
    (ic : Blank U a (τ.slice a s)) :
    Silent τ U (Icc a z) s := by
  have hs := flow.tune h.toBasic start.stage
  have pack := pack_of_per (b := .base) az hs.smooth hs.per yard.roomy yard.pos
  have loc : Local .base τ fb U (Icc a z) (θ.xt / 100) s.u := by
    refine ⟨.of_forall hs.smooth, fun _ hx ht => (pack _ (hx.and ht)).bound, ?_⟩
    intro x hx ht
    apply Negligible.zero
    filter_upwards [hx, ht] with _ hx ht
    exact norm_eq_zero.mpr
      ((hs.eqn _ ht (chamber_iff.mp (yard.inside _ hx ht))).trans (data.force _ hx ht))
  have hi := headroom h.valid
  unfold orders at hi
  obtain ⟨w, all⟩ := (h.license _).song az (.of_forall start) (.of_forall yard)
    (fun e => .of_forall (hears e)) (.of_forall sees) (by omega) loc
    (.of_tune _ (.of_forall hs) (.of_forall data.rates) (.of_forall data.tape))
    (.of_zero _ (.of_forall ic))
  exact ⟨fun t ht => (all t (.of_forall ht)).1.bare,
    fun x hx ht => const_zero (w.first (by omega)
      (.of_forall ((hs.smooth.of_le (by omega)).at ht)) (.of_forall hx) (.of_forall ht)),
    fun t ht => (all t (.of_forall ht)).2.blank⟩

end

/-!
## Extinction and spectral projection (Ho6)

Two arguments going beyond finite patch propagation:

* Uniform chamber lifetime outside the region translates into exact
  disappearance after a finite number of renewals.
* If lifetimes are only controlled outside every open enlargement,
  the spectral projection still kills data vanishing on the region.
  This uses density, via **inward** regularization.

We also prove a trimming result (trim tiny state errors on a region to
exact agreement, keeping bounds in high norms).
-/

open SmoothBranching SmoothBranching.Stab

open Set Branching.EAlg SmoothBranching.EAlg Branching.Ultra SmoothBranching.Ultra Branching.Ground SmoothBranching.Ground Branching.Micro SmoothBranching.Micro Branching.Ha SmoothBranching.Ha Branching.Cusp SmoothBranching.Cusp
open scoped Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
open scoped SmoothBranching.Weyl.Fast Cusp.Fast

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "Pair" => Phase G

variable {θ : Turf} {τ : Take θ} {x : State θ} {j : ℝ}
variable {U : Set (V 4)} {ε : ℝ} {D : Set (V 3)} {N : ℕ}

/-! ## Iterating and extinguishing -/

lemma canon_zero [PanelAPI] {g : V 3 → G} (hp : TPer g)
    (hc : Continuous g) (can : shopI.Canon g) (e : EqOn g 0 ki) : g = 0 :=
  can.symm.trans ((PanelAPI.projectsI.ext hp hc (fun _ _ => rfl) continuous_const e).trans
    (map_zero _))

section

variable [Engine] [Tracks]

omit [Engine] in
lemma power_mem [Stab.StateAPI] (v : τ.Ready) (hx : (stGauge θ θ.bottom).mem x) (n : ℕ) :
    (stGauge θ θ.bottom).mem ((τ.A ^ n) x) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    obtain ⟨_, h⟩ := v.A_bound v.bottom
    obtain ⟨_, hx⟩ := ih
    exact ⟨_, h.2 hx⟩

lemma state_zero [PanelAPI] [LawAPI] (hx : (stGauge θ j).mem x)
    (slots : x.slots = 0) (pair : same ki x.pair 0) : x = 0 := by
  obtain ⟨_, hx⟩ := hx
  obtain ⟨⟨c, d⟩, e, f⟩ := (LawAPI.st_iff.mp hx).1
  exact State.ext (Prod.ext
    (canon_zero (TorBall.per e) (TorBall.continuous e) c.1 pair.1)
    (canon_zero (TorBall.per f) (TorBall.continuous f) d.1 pair.2)) slots

variable [Stab.StateAPI] [Take.LawMajor]

lemma power (h : Clear τ) (v : τ.Ready) {s : Song θ}
    (hs : τ.FlowOn true (Icc 0 (N * τ.P)) s) (hd : s.drive = 0) :
    (τ.A ^ N) (τ.slice 0 s) = τ.slice (N * τ.P) s := by
  induction N with
  | zero => simp
  | succ n ih =>
    have e : τ.P + (n : ℤ) * τ.P = (n.succ : ℝ) * τ.P := by push_cast; ring
    have hs' := v.restrict hs
      (Icc_subset_Icc_right (show (n : ℝ) * τ.P ≤ _ by gcongr; exact v.pos.le; omega))
      .zero .zero
    have stage : τ.Start true (0 + (n : ℤ) * τ.P) := by rw [zero_add]; exact v.start _
    have hs'' := v.restrict hs
      (Icc_subset_Icc (by simpa using mul_nonneg (Nat.cast_nonneg n) v.pos.le) e.le)
      .zero stage.stage
    have shift := v.step (Take.LawMajor.shift h.toBasic v.pos .zero hs'')
    have spool : τ.Spool s.tape := by rw [Song.tape, hd, map_zero]; exact .zero
    have read := fun {t} => Take.LawMajor.slice_shift (t := t) h.toBasic v.pos .zero hs'' spool
    rw [read (right_mem_Icc.mpr v.pos.le), read (left_mem_Icc.mpr v.pos.le),
      Song.drive_shift, hd, map_zero, map_zero, add_zero, e, zero_add, Int.cast_natCast] at shift
    rw [pow_succ', Module.End.mul_apply, ih hs', shift]

variable [LawAPI] [PanelAPI] [CabinetAPI] [RunAPI] [RegAPI] [EmitAPI] [LocatorAPI]
variable [Ha.StateAPI] [Wedge.StencilOuterAPI]
variable [PDE.FinitePropagation] [Lor.LimitAPI] [Lor.PathCalc]

/-- Extinction for data off the region if lifetime catches any
surviving signal either on the region or elsewhere where data
are silent through first order. -/
lemma extinct
    (h : Clear τ)
    (v : τ.Ready)
    (pos : 0 < N)
    (ward : Ward τ ε U (Icc 0 (N * τ.P)))
    (caught : Catch τ D N)
    (hx : (stGauge θ θ.bottom).mem x)
    (blank : Blank U 0 x)
    (start : ∀ y ∈ D, y ∈ ki → y ∈ shore U 0 ∨ phaseJet x.pair y = 0) :
    (τ.A ^ N) x = 0 := by
  have az := mul_pos (Nat.cast_pos.mpr pos) v.pos
  have bot := left_mem_Icc.mpr az.le
  have top := right_mem_Icc.mpr az.le
  obtain ⟨s, hs, hd, rfl⟩ := v.ivp (fb := true) az .zero v.bottom
    zero_lt_one ⟨_, Take.vol_valid.zero⟩ hx
  have quiet := h.silence az .zero ward.toYard (fun _ => ward.hears) ward.sees hs
    (.of_zero hd) blank
  have free := h.toggle .zero hs (fun y hy ht => quiet.jet y (ward.hears y hy ht) ht) false
  have tune := free.tune h.toBasic .zero
  apply state_zero (power_mem v hx N)
  · rw [power h v hs hd]
    exact (quiet.blank _ top).1
  rw [power h v hs hd, (quiet.bare _ top).pair]
  have hi := headroom v.valid
  have c := tune.smooth.of_le (by omega : 1 ≤ _)
  apply same_of_phaseJet
  intro y hy
  rw [phaseJet_zero]
  suffices s.u.j1.uncurry (tx (N * τ.P) y) = 0 by
    rw [j1_eq c, sp_tx] at this
    · exact this
    · exact top
  by_contra ne
  obtain ⟨p, hp, ht, path, pred⟩ := h.predecessor chamber_closed (fun _ a _ => a)
    (fun z hz _ => h.chamber_step z hz)
    (tune.smooth.of_le (by omega))
    (chamber_iff.mpr (by simpa using hy)) top ne
  have ki := chamber_iff.mp hp
  rcases pred with nz | ⟨e, nz⟩
  · apply nz
    rw [uncurry_apply, tune.eqn _ ht ki, Song.force, hd, map_zero]
    rfl
  · apply nz
    rcases start _ (caught _ (tx (N * τ.P) y) e rfl (path.mono (fun _ h => h.1))) ki with z|z
    · exact quiet.jet p (by simpa [shore, ← e] using z) ht
    · rw [j1_eq c ht, e, ← (quiet.bare _ bot).pair]
      exact z

end

/-! ## Passing to spectral data -/

lemma thick_ki : Thick 0.01 ki := by
  have e : shore bowl 0 = ki := by simp [shore, closure_bowl, chamber_iff]
  rw [← e]
  exact thick_shore bowl_room (by norm_num) _

variable {p : Pair}

lemma phaseJet_eq_zero {y : V 3}
    (h : y ∉ tsupport p.1) (h' : y ∉ tsupport p.2) :
    phaseJet p y = 0 := by
  have e : p.1 =ᶠ[nhds y] 0 := notMem_tsupport_iff_eventuallyEq.mp h
  have e' := notMem_tsupport_iff_eventuallyEq.mp h'
  rw [← phaseJet_zero y]
  simp only [phaseJet, pd, e.eq_of_nhds, e'.eq_of_nhds, e.fderiv_eq]
  rfl

lemma shore_sub [Wedge.MoldStencilAPI] (h : Wedge.Roomy ε U) (pos : 0 < ε) (t : ℝ) :
    shore U t ⊆ closure (Wedge.replicate U t) := by
  rw [h.closure_replicate pos]
  exact fun y hy => ⟨0, by simpa [shore] using hy⟩

section

variable [Wedge.MoldStencilAPI] [ParaPhysAPI]

lemma dense_func (room : Wedge.Roomy ε U) (pos : 0 < ε) (high : 10 ≤ j)
    {f : V 3 → G} (hf : (torGauge (sob j)).mem f) (hz : EqOn f 0 (shore U 0))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ g, torGauge (sob j) (g - f) δ ∧ shore U 0 ⊆ (tsupport g)ᶜ := by
  obtain ⟨st, -, -, ok⟩ := Wedge.exists_roomy_stencil pos zero_lt_one
  obtain ⟨k, hk⟩ := (st.tendsto_smoothPhys (by push_cast; linarith) hf δ hδ).exists
  refine ⟨_, hk, (shore_sub room pos 0).trans ?_⟩
  obtain ⟨_, hf⟩ := hf
  have per := TorBall.per hf
  apply subset_compl_comm.mpr
  apply (ok _ room 0).support_smoothPhys k per (TorBall.continuous hf)
  rintro y ⟨n, hn⟩
  exact (per y n).symm.trans (hz (subset_closure hn))

lemma dense_pair (room : Wedge.Roomy ε U) (pos : 0 < ε) (high : 20 ≤ j)
    (hp : (Phase.gauge j).mem p) (hz : PairZero U 0 p)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (q : Pair) (D : Set (V 3)), Phase.gauge j (q - p) δ ∧ (Phase.gauge j).mem q ∧
      IsOpen D ∧ shore U 0 ⊆ D ∧ ∀ y ∈ D, phaseJet q y = 0 := by
  obtain ⟨_, hp⟩ := hp
  obtain ⟨f, hf, s⟩ := dense_func room pos (by linarith) ⟨_, hp.1⟩ (fun _ hy => (hz _ hy).1) hδ
  obtain ⟨g, hg, t⟩ := dense_func room pos (by linarith) ⟨_, hp.2⟩ (fun _ hy => (hz _ hy).2) hδ
  have e : Phase.gauge j ((f, g) - p) δ := ⟨hf, hg⟩
  have mem := Phase.gauge_valid.add e hp
  rw [sub_add_cancel] at mem
  exact ⟨_, _, e, ⟨_, mem⟩, (isClosed_tsupport f).isOpen_compl.inter
    (isClosed_tsupport g).isOpen_compl, subset_inter s t,
    fun _ hy => phaseJet_eq_zero hy.1 hy.2⟩

variable [Ha.StateAPI] [PanelAPI] [RegAPI]

/-- After smoothing, cut back to canonical data. This doesn't
lose first-order vanishing in the chamber. -/
lemma dense_shop (room : Wedge.Roomy ε U) (pos : 0 < ε) (high : 20 ≤ j)
    (hp : (shopI.state j 0).mem p) (hz : PairZero U 0 p)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (q : Pair) (D : Set (V 3)), shopI.state j 0 (p - q) δ ∧
      IsOpen D ∧ shore U 0 ⊆ D ∧ ∀ y ∈ D, y ∈ ki → phaseJet q y = 0 := by
  obtain ⟨C, hC, bd⟩ := Ha.StateAPI.cut_bound SymIx shopI.st j
  obtain ⟨q, D, close, mem, op, sub, z⟩ :=
    dense_pair room pos high (Shop.state_mem.mp hp).2 hz (div_pos hδ hC)
  have good := PanelAPI.goodI
  refine ⟨shopI.cutPair q, D, ?_, op, sub, ?_⟩
  · have e := bd good rfl ⟨_, Phase.gauge_of_le close high⟩ close
    have shop : (shopI.state j 0).mem (shopI.cutPair (q-p)) :=
      good.cutPair_mem high ⟨_, close⟩ 0
    rw [mul_div_cancel₀ _ hC.ne'] at e
    rw [← neg_sub, ← Shop.cutPair_of_state hp, ← map_sub]
    exact Shop.state_valid.neg ⟨(Shop.state_mem.mp shop).1, e⟩
  · intro y hy hk
    have mem' := (Shop.state_mem.mp (good.cutPair_mem high mem 0)).2
    exact ((cut_same good (Phase.gauge_mem_of_le mem high)).phaseJet thick_ki
      (phase_smooth mem' (by linarith)) (phase_smooth mem (by linarith)) hk).trans (z y hy)

variable [Engine] [Tracks] [LawAPI] [Stab.StateAPI]

lemma dense_state (room : Wedge.Roomy ε U) (pos : 0 < ε) (inside : shore U 0 ⊆ ki)
    (high : 20 ≤ j) (hx : (stGauge θ j).mem x) (hz : Blank U 0 x)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (y : State θ) (D : Set (V 3)), stGauge θ j (x-y) δ ∧ (stGauge θ j).mem y ∧ Blank U 0 y ∧
      IsOpen D ∧ shore U 0 ⊆ D ∧ ∀ w ∈ D, w ∈ ki → phaseJet y.pair w = 0 := by
  obtain ⟨_, hx⟩ := hx
  obtain ⟨q, D, hq, op, sub, z⟩ :=
    dense_shop room pos high ⟨_, (LawAPI.st_iff.mp hx).1⟩ hz.2 hδ
  have close : stGauge θ j (x - State.mk q 0) δ := by
    refine LawAPI.st_iff.mpr ⟨hq, ?_⟩
    change ‖x.slots - 0‖ ≤ δ
    rw [hz.1, sub_zero, norm_zero]
    exact hδ.le
  have mem := st_valid.sub hx close
  rw [sub_sub_cancel] at mem
  refine ⟨_, _, close, ⟨_, mem⟩, ⟨rfl, fun w hw => ?_⟩, op, sub, z⟩
  have e := z w (sub hw) (inside hw)
  exact ⟨congrArg Prod.fst e, congrArg (fun v => v.2 0) e⟩

variable [Take.LawMajor] [CabinetAPI] [RunAPI] [EmitAPI] [LocatorAPI] [Wedge.StencilOuterAPI]
variable [PDE.FinitePropagation] [Lor.LimitAPI] [Lor.PathCalc] [Green.Cold] [Green.Dichotomy]

theorem annihilate {r : ℝ} (h : Clear τ) (v : τ.Ready) (above : θ.frost < r)
    (gap : τ.Separated r)
    (ward : Ward τ ε U univ)
    (life : Lifetime τ U)
    (hx : (stGauge θ θ.mid).mem x)
    (blank : Blank U 0 x) :
    τ.proj r x = 0 := by
  obtain ⟨M, split⟩ := v.split above gap
  obtain ⟨m, bd⟩ := split.proj_bound
  apply st_sep (j := θ.floor)
  apply st_valid.closed
  intro δ hδ
  have inside : shore U 0 ⊆ ki := by
    intro w hw
    simpa using chamber_iff.mp (ward.inside _ hw (mem_univ _))
  obtain ⟨high, floor, read⟩ :
      20 ≤ θ.mid ∧ θ.floor ≤ θ.readLevel ∧ θ.readLevel ≤ θ.mid := by
    unfold Turf.mid Turf.floor
    upar at v.valid.tower
  obtain ⟨y, D, close, mem, zero, op, sub, z⟩ :=
    dense_state ward.roomy ward.pos inside high hx blank
      (div_pos hδ (add_pos_of_nonneg_of_pos m one_pos))
  obtain ⟨N, pos, caught⟩ := life D op sub
  have kill := extinct h v pos (ward.mono (subset_univ _)) caught (mem_st_down mem v.mid.1)
    zero (fun w hw hk => .inr (z w hw hk))
  have py := v.proj_nil above gap (mem_st_down mem (floor.trans read)) kill
  have px : τ.proj r x = τ.proj r (x-y) := by rw [map_sub, py, sub_zero]
  rw [px]
  refine st_valid.mono (bd (st_down close read)) ?_
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith

end

/-! ## Trimming

Extending spatial data from a region at high order without derivative
loss. Apply the spatial inward stencil at **both** high and low
regularity. For the latter bound we are free to choose some global
extension first, and need only make it small through low order. Finally
interpolate to get smallness at any fixed intermediate level.
-/

section

variable {b : Budget} {U : Hy (Set (V 4))} {t : Hy ℝ} {k : ℝ}
variable {f : Hy (V 3 → G)}

lemma cheap [RegAPI] [Wedge.StencilOuterAPI] (room : Room ε U) (hi : 90 ≤ k)
    (bd : f ≲g[b, torGauge (sob k)] 1)
    (small : ∀ x : Hy (V 3), Ev (x ∈ shore U t) → ‖f x‖ ≺[b] 1) :
    ∃ g : Hy (V 3 → G), g ≺₀g[b, torGauge (sob 20)] 1 ∧ Ev (EqOn g f (shore U t)) := by
  have pack : Pack b 30 1 (shore U t) f := fun _ _ => tor_jet bd (by norm_num; linarith) _
  obtain ⟨_, cost, pack⟩ := pack.tiny (room.shore t) (by decide : 20+9 < 30) small
  obtain ⟨g, ⟨r, ev, bd⟩, eq⟩ := pack.extendSlice room
  norm_num at ev
  exact ⟨g, ⟨r, ev, (Negligible.down bd cost).little⟩, eq⟩

lemma middle
    (lo : f ≺₀g[b, torGauge (sob 20)] 1)
    (hi : f ≲g[b, torGauge (sob k)] 1) (high : 90 ≤ j) (jk : j < k) :
    f ≺₀g[b, torGauge (sob j)] 1 := by
  let a := (j-20)/(k-20)
  have p : 0 < k - 20 := by linarith
  have ha : a ∈ Ioo 0 1 :=
    ⟨div_pos (by linarith) p, (div_lt_one p).mpr (by linarith)⟩
  have e : (1-a)*20 + a*k = j := by dsimp [a]; field_simp; ring
  simpa [e] using lo.tor_interp hi ha

variable [Wedge.MoldStencilAPI] [ParaPhysAPI] [RegAPI] [Wedge.StencilOuterAPI]

lemma trim_func (room : Room ε U) (high : 90 ≤ j) (jk : j < k)
    (bd : f ≲g[b, torGauge (sob k)] 1)
    (small : ∀ x : Hy (V 3), Ev (x ∈ shore U t) → ‖f x‖ ≺[b] 1) :
    ∃ g : Hy (V 3 → G), g ≲g[b, torGauge (sob k)] 1 ∧
      g ≺₀g[b, torGauge (sob j)] 1 ∧ Ev (EqOn g f (shore U t)) := by
  obtain ⟨st, -, -, ok⟩ := Wedge.exists_roomy_stencil room.pos zero_lt_one
  have inward := room.ev.mono fun e => ok _ e t
  have op := inward.mono fun e => e.torOpen.isOpen
  have big : ((3 : ℕ) : ℝ) + 2 ≤ k := by push_cast; linarith
  have hi := bd.extendPhys st big op
  refine ⟨_, hi, middle ?_ hi high jk, ?_⟩
  · obtain ⟨g, lo, eq⟩ := cheap room (high.trans jk.le) bd small
    apply (lo.extendPhys st (by norm_num) op).congr
    filter_upwards [inward, eq, lo.mem, bd.mem] with _ e eq hg hf
    obtain ⟨_, hg⟩ := hg
    obtain ⟨_, hf⟩ := hf
    have per := (TorBall.per hg).sub (TorBall.per hf)
    rw [← sub_eq_zero, ← map_sub]
    apply e.extendPhys_zero per ((TorBall.continuous hg).sub (TorBall.continuous hf))
    rintro y ⟨n, hn⟩
    exact (per y n).symm.trans (sub_eq_zero.mpr (eq (subset_closure hn)))
  · filter_upwards [room.ev, inward, bd.mem, hi.mem] with _ r e hf hg
    have eq := e.eqOn_extendPhys big hf
    obtain ⟨_, hg⟩ := hg
    obtain ⟨_, hf⟩ := hf
    exact (eq.closure (TorBall.continuous hg) (TorBall.continuous hf)).mono
      (shore_sub r room.pos t)

variable [Ha.StateAPI] [PanelAPI]

lemma trim_pair {p : Hy Pair}
    (room : Room ε U) (inside : Ev (shore U t ⊆ ki)) (high : 100 ≤ j) (jk : j < k)
    (hp : p ≲g[b, Phase.gauge k] 1)
    (small : TinyPair b U t p) :
    ∃ q : Hy Pair, Ev (same (shore U t) q p) ∧ q ≲g[b, shopI.state k 0] 1 ∧
      q ≺₀g[b, shopI.state j 0] 1 := by
  obtain ⟨f, hf, cf, ef⟩ := trim_func room (by linarith) jk
    (hp.map (.of_forall fun _ g => g.1)) (fun _ hx => (small _ hx).1)
  obtain ⟨g, hg, cg, eg⟩ := trim_func room (by linarith) (sub_lt_sub_right jk 1)
    (hp.map (.of_forall fun _ g => g.2)) (fun _ hx => (small _ hx).2)
  have hi : (f, g) ≲g[b, Phase.gauge k] 1 :=
    hf.map_pair hg (.of_forall (torGauge_valid _)) (.of_forall (torGauge_valid _))
      (.of_forall fun _ a b => ⟨a, b⟩)
  have lo : (f, g) ≺₀g[b, Phase.gauge j] 1 :=
    cf.map_pair cg (.of_forall (torGauge_valid _)) (.of_forall (torGauge_valid _))
      (.of_forall fun _ a b => ⟨a, b⟩)
  have good := PanelAPI.goodI
  refine ⟨_, ?_, cut_cost good (by linarith) hi, cut_cost good (by linarith) lo⟩
  filter_upwards [hi.mem, inside, ef, eg] with _ mem i ef eg
  obtain ⟨e, e'⟩ := cut_same good (Phase.gauge_mem_of_le mem (by linarith))
  exact ⟨(e.mono i).trans ef, (e'.mono i).trans eg⟩

end

variable [Engine] [Tracks] [LawAPI]

lemma state_bound {b : Budget} {R : Hy ℝ → Hy ℝ → Prop} [GRel R b]
    {q : Hy Pair} {y : Hy (Cusp.Slots θ)}
    (h : GBound R (shopI.state j 0) q 1) (hy : R ‖y‖ 1) :
    GBound R (stGauge θ j) (State.mk q y) 1 :=
  h.map_pair (gbound_ofNorm_iff.mpr hy) (.of_forall Shop.state_valid)
    (.of_forall Gauge.ofNorm_valid) (.of_forall fun _ a b => LawAPI.st_iff.mpr ⟨a, b⟩)

variable [Ha.StateAPI] [PanelAPI] [RegAPI] [Wedge.MoldStencilAPI] [ParaPhysAPI]
variable [Wedge.StencilOuterAPI]

lemma trim {b : Budget} {U : Hy (Set (V 4))} {t : Hy ℝ} {k : ℝ} {x : Hy (State θ)}
    (roomy : Ev (Wedge.Roomy ε U))
    (pos : 0 < ε)
    (inside : Ev (shore U t ⊆ Ha.ki))
    (high : 100 ≤ j)
    (jk : j < k)
    (hx : x ≲g[b, stGauge θ k] 1)
    (small : TinyBlank b U t x) :
    ∃ y : Hy (State θ), Ev (Blank U t (x - y)) ∧ y ≲g[b, stGauge θ k] 1 ∧
      y ≺₀g[b, stGauge θ j] 1 := by
  obtain ⟨q, eq, hi, lo⟩ := trim_pair ⟨pos, roomy⟩ inside high jk
    (hx.map (.of_forall fun _ g => (LawAPI.st_iff.mp g).1.2)) small.2
  refine ⟨State.mk q x.slots, ?_, state_bound hi ((b.total ..).resolve_right small.1),
    state_bound lo small.1.little⟩
  exact eq.mono fun e => ⟨sub_self _, fun _ hw =>
    ⟨sub_eq_zero.mpr (e.1 hw).symm, sub_eq_zero.mpr (e.2 hw).symm⟩⟩

/-! ## Life API -/

variable [Stab.StateAPI] [Take.LawMajor] [Green.Cold] [Green.Dichotomy]
variable [CabinetAPI] [RunAPI] [EmitAPI] [LocatorAPI]
variable [PDE.FinitePropagation] [Lor.LimitAPI] [Lor.PathCalc]

/-- Proof of the Life interface. -/
public theorem life : LifeAPI where
  license := Clear.license
  chamber_step := Clear.chamber_step
  predecessor := Clear.predecessor
  window := Clear.window
  bare := Clear.bare
  tail := Clear.tail
  source := Clear.source
  silence := Clear.silence
  toggle h _ := h.toggle
  wipe h v pos ward caught hx blank :=
    extinct h v pos ward caught hx blank (fun _ a _ => .inl a)
  annihilate := annihilate
  trim := trim

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Life.life

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Life
