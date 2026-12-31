module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Ray.Aurora.Rig.Path
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ultra.JetAt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Ray.Aurora.Rig

open scoped Stabilization.Names

open_stabilization_methods

open Stabilization

/-!
# Cruising

Higher jets of optical paths at very small exponential cost.

Use chunks of fixed large length, so the phase space derivative over one
chunk, including the cost of momentum renormalization, fits strictly
inside a target growth rate. Higher derivatives over one chunk are controlled
uniformly by compactness. Perturb at exponentially small scale; the jet of
the perturbation remains small through the terminal time by domination
by the linear term.

The chunk maps are ordinary geodesic flows with frozen momentum rescalings
and a time offset (to read off joint endpoint jets directly).
-/

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

-- Keep a common API context across a stage.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

open Stabilization.Branching Stabilization.Branching.Stab Stabilization.Branching.Stab.Laser
  Stabilization.Branching.Stab.Laser.Ray

open Set Filter Stabilization.Branching.Cal SmoothBranching.Stab.Port Stabilization.Branching.Stab.Port SmoothBranching.Cyl Stabilization.Branching.Cyl Bichar SmoothBranching.Ultra Stabilization.Branching.Ultra Geometry
open PRS PRS.Flight
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

open Ultra.Extensions
open scoped Ultra.Grow

/-! ## Small jets continue past one chunk -/

section
open ContinuousLinearMap

variable {X E F : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {x : Hy X} {f : Hy (X → E)} {k : ℕ} {A : Hy ℝ}

/-- Exact bound on one swing. -/
def Swing (k : ℕ) (f : X → E) (x : X) (A : ℝ) : Prop :=
  ContDiffAt ℝ k (fun y => f y - f x) x ∧
    jnorm k (fun y => f y - f x) x ≤ A

lemma Swing.jet (h : Ev (Swing k f x A)) : JetAt .base k A (fun y => f y - f x) x :=
  .of_bound .rfl h

lemma Swing.congr {x : X} {f g : X → E} {A : ℝ}
    (h : Swing k f x A) (e : g =ᶠ[𝓝 x] f) : Swing k g x A :=
  have r := e.sub (Filter.EventuallyEq.of_eq (congrArg (fun v => (fun _ : X => v)) e.self_of_nhds))
  ⟨h.1.congr_of_eventuallyEq r, (jnorm_congr r).trans_le h.2⟩

lemma to_swing {B : Hy ℝ} (hf : JetAt .base k A (fun y => f y - f x) x)
    (hab : A ≺ B) (hp : Ev (0 < B)) : Ev (Swing k f x B) := by
  filter_upwards [hf.cd, hp, ((Budget.bound_base.mp hf.bound).trans_strict hab).lt] with _ h p lt
  exact ⟨h, (le_abs_self _).trans (lt.le.trans_eq (abs_of_pos p))⟩

lemma ev_fd {f : X → E} {x : X} (h : ContDiffAt ℝ (k+1 : ℕ) f x) :
    ∀ᶠ y in 𝓝 x, HasFDerivAt f (fderiv ℝ f y) y :=
  (h.eventually (by simp)).mono fun _ hi => (hi.differentiableAt (by simp)).hasFDerivAt

lemma remainder {g : Hy (E → F)}
    (hf : JetAt .base (k+1) A (fun y => f y - f x) x)
    (hg : JetAt .base (k+1) 1 g (f x)) (ha : A ≲ 1) :
    JetAt .base (k+1) (A^2)
      (fun y => g (f y) - g (f x) - fderiv ℝ g (f x) (f y - f x)) x := by
  have e := (hf.of_le (ev_const.mpr k.le_succ)).comp_swing hg.fderiv.minus_base
    (Budget.bound_base.mpr ha)
  simp only [one_mul] at e
  simp only [sq]
  refine JetAt.of_hasFDerivAt (e.bilinear (.compL ℝ X E F) hf.fderiv_of_sub_const (.const _)) ?_ ?_
  · simp only [sub_self, map_zero, norm_zero]
    exact .zero
  filter_upwards [hf.cd_of_sub_const, hg.cd] with i hf hg
  filter_upwards [ev_fd hf, hf.continuousAt.eventually (ev_fd hg)] with y hy hz
  change HasFDerivAt _ ((_ - _) ∘L _) _
  rw [sub_comp]
  exact ((hz.comp y hy).sub_const _).sub ((_ : E →L[ℝ] F).hasFDerivAt.comp y (hy.sub_const _))

/-- Frozen-jet step. The auxiliary input (time offset) varies on a still
smaller scale `A²`; only need a tight cost on the derivative in the principal
input (phase space). -/
lemma accelerate {g : Hy (E × ℝ → F)} {u : Hy (X → ℝ)} {b c : ℝ}
    (hf : Ev (Swing k f x A))
    (hu : JetAt .base k (A^2) (fun y => u y - u x) x)
    (hg : JetAt .base k 1 g (f x, u x))
    (hd : Ev (‖fderiv ℝ g (f x, u x) ∘L .inl ℝ E ℝ‖ ≤ b))
    (hk : 1 ≤ k) (ha : A ≺ 1) (hp : Ev (0 < A)) (lt : b < c) :
    Ev (Swing k (fun y => g (f y, u y)) x (c * A)) := by
  obtain _|k := k
  · contradiction
  let D : Hy (E →L[ℝ] F) := fderiv ℝ g (f x, u x) ∘L .inl ℝ E ℝ
  let f' : Hy (X → E × ℝ) := fun y => (f y, u y)
  have sq : A^2 ≺ A := by ugrow [ha, hp]
  have r := remainder (f := f') ((Swing.jet hf).prodMk
    (hu.mono (Budget.bound_base.mpr sq.bound))) hg ha.bound
  let v : Hy (X → F) := fun y => g (f' y) - g (f' x)
  let d : Hy (X → F) := fun y => D (f y - f x)
  have t := (hu.map (.inr ℝ E ℝ)).clm_comp hg.fderiv.val
  simp only [one_mul] at t
  have j : JetAt .base (k+1) (A^2) (v - d) x := (r.add t).congr
    (.of_forall (Eventually.of_forall fun y => by
      dsimp only
      rw [sub_add, ← map_sub,
        show f' y - f' x - inr ℝ E ℝ (u y - u x) = inl ℝ E ℝ (f y - f x) by ext <;> simp [f']]
      rfl))
  have low := ((Budget.bound_base.mp j.bound).trans_strict sq).lt_mul (sub_pos.mpr lt)
  filter_upwards [hf, hd, hp, j.cd, low] with _ hf hd hp j low
  have cd : ContDiffAt ℝ (k+1 : ℕ) d x := D.contDiff.comp_contDiffAt x hf.1
  unfold Swing
  change ContDiffAt _ _ v x ∧ jnorm (k+1) v x ≤ _
  rw [← sub_add_cancel v d]
  refine ⟨j.add cd, (jnorm_add j cd).trans ?_⟩
  rw [abs_of_pos hp] at low
  have hi : jnorm (k+1) d x ≤ b * A :=
    (jnorm_clm_comp D hf.1).trans ((mul_le_mul_of_nonneg_left hf.2 (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hd hp.le))
  exact (add_le_add ((le_abs_self _).trans low.le) hi).trans_eq (by ring)

end

/-! ## Cruise data -/

/-- Label and terminal time. -/
abbrev Portmanteau := Label × ℝ

variable (a : Rig)

abbrev tax : ℝ := 3 * Flight.cap a.level

def rate : ℝ := 3 * a.tax

def fare (t : ℝ) : ℝ := Real.exp (a.rate * t)

def mass (i : Fin a.n) (p : Portmanteau) : ℝ := rad (a.state i p).2

def weigh (i : Fin a.n) (p y : Portmanteau) : Phase :=
  rescale (a.mass i p)⁻¹ (a.state i y)

def zoom (i : Fin a.n) (p : Portmanteau) (δ : ℝ) (v : Portmanteau) : Phase :=
  a.weigh i p (p + δ • v)

abbrev z (i : Fin a.n) (p : Portmanteau) := a.weigh i p p

lemma zoom_zero (i p δ) : a.zoom i p δ 0 = a.z i p := by simp [zoom, z]

def sprint (L s r : ℝ) (w : Phase × ℝ) : Phase :=
  rescale r (Bichar.ray a.air (s+w.2) w.1 ((s+w.2)+L))

def unit : Set Phase := {e | rad e.1 ≤ Flight.radius ∧ rad e.2 = 1}

structure Chunk (L : ℝ) : Prop where
  pos : 0 < L
  cost (s) {e} : e ∈ unit → Cost a.tax a.fake true s e (s+L)

lemma tax_pos : 0 < a.tax := mul_pos (by norm_num) (cap_pos _)

lemma rate_pos : 0 < a.rate := mul_pos (by norm_num) a.tax_pos

lemma fare_pos (t) : 0 < a.fare t := Real.exp_pos _

lemma fare_mono : Monotone a.fare := fun _ _ st =>
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left st a.rate_pos.le)

lemma fare_add (s t) : a.fare (s+t) = a.fare s * a.fare t := by
  simp [fare, mul_add, Real.exp_add]

lemma fare_top : Tendsto a.fare atTop atTop :=
  Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop a.rate_pos)

lemma fare_one {s} (hs : 0 ≤ s) : 1 ≤ a.fare s := by
  simpa [fare] using a.fare_mono hs

lemma unit_compact : IsCompact unit :=
  (isCompact_rad_le _).prod ((isCompact_rad_le _).of_isClosed_subset
    (isClosed_eq continuous_rad continuous_const) (fun _ h => le_of_eq h))

lemma limited {a} {x : Hy ℝ} (hx : Near (𝓝 a) x) : x ≲ 1 := by
  obtain ⟨b, _, h⟩ := hx.bounded
  exact bound_one_iff.mpr ⟨b, h.mono fun h => h.le⟩

lemma costly {x : Hy ℝ} (hx : Near atTop x) : 1 ≺ x := by
  intro h
  obtain ⟨b, hb⟩ := bound_one_iff.mp h
  exact ev_const.mp ((hb.and (hx.ev (eventually_gt_atTop b))).mono fun ⟨l, r⟩ =>
    r.not_ge ((le_abs_self _).trans l))

namespace Ready

variable [SiteCore] [HeaderWorld] [HeaderFace] [LensAPI]
  [Course.API] [Flight.API] [Sheet.BasinAPI] [Sheet.ArenaAPI] [ChangeAPI]

variable {a} (h : a.Ready) {i : Fin a.n} {p : Portmanteau} {L : ℝ}
include h

lemma steady : Steady a.level a.shell.p 5 a.fake a.fake := by
  apply Flight.API.steady _ le_rfl h.course h.course.cd
  refine ⟨ev_const.mpr h.course.echo, fun ε hp => Eventually.of_forall fun _ => ?_⟩
  rw [sub_self]
  exact (cdGauge_valid _).zero_of_nonneg hp.le

lemma chunk : ∃ L, a.Chunk L := by
  refine Eventually.exists (eventually_iff_near (l := atTop) |>.mpr fun L top => ?_)
  have m : Ev (∀ s e, e ∈ unit → Cost a.tax a.fake true s e (s+L)) := by
    refine ev_forall.mpr fun s => ev_forall.mpr fun e => ev_imp.mpr fun he =>
      h.steady.cost true ?_ he
    simpa only [add_sub_cancel_left] using top
  exact ((top.ev (eventually_gt_atTop 0)).and m).mono fun ⟨hp, hc⟩ =>
    ⟨hp, fun s => hc s _⟩

lemma positive (g : a.Travels i p) : 0 < a.mass i p := rad_pos_iff.mpr (h.point g).ne

lemma state_clear (g : a.Travels i p) : rad (a.state i p).1 ∈ Icc 0.09 Flight.radius := by
  have hc : a.hit i p ∈ clear := h.in_clear g
  rwa [clear, mem_ofPred, state_pos, sp_tx] at hc

lemma unit_z (g : a.Travels i p) : a.z i p ∈ unit := by
  refine ⟨(h.state_clear g).2, ?_⟩
  rw [z, weigh, rescale_snd, rad_smul, abs_of_pos (inv_pos.mpr (h.positive g))]
  exact inv_mul_cancel₀ (h.positive g).ne'

section
variable {s t : ℝ} {l : Label}

lemma mass_ratio (g : a.Goes i l s) (g' : a.Goes i l t) :
    rad (Bichar.ray a.air s (a.z i (l, s)) t).2 = a.mass i (l, t) / a.mass i (l, s) := by
  have hp : 0 < (a.mass i (l, s))⁻¹ := inv_pos.mpr (h.positive g)
  rw [z, weigh, ray_rescale hp, h.move g g', rescale_snd, rad_smul, abs_of_pos hp,
    div_eq_inv_mul]; rfl

lemma accel_map (g : a.OpenAt i (l, s)) (g' : a.OpenAt i (l, s+L)) (δ) :
    a.zoom i (l, s+L) δ =ᶠ[𝓝 0] fun y =>
      a.sprint L s (a.mass i (l, s) / a.mass i (l, s+L))
        (a.zoom i (l, s) δ y, (δ • y).2) := by
  have c (p : Portmanteau) : Tendsto (fun y => p + δ • y) (𝓝 0) (𝓝 p) := by
    have h : Continuous fun y => p + δ • y := by fun_prop
    simpa using h.tendsto 0
  have hp := h.positive g.go
  filter_upwards [(c _).eventually (h.near_open g), (c _).eventually (h.near_open g')]
    with y g g'
  unfold sprint zoom weigh
  dsimp only
  rw [add_right_comm s _ L, ray_rescale (inv_pos.mpr hp), ← rescale_mul, div_eq_inv_mul,
    mul_assoc, mul_inv_cancel₀ hp.ne', mul_one]
  exact congrArg _ (h.move g.go g'.go).symm

lemma accel_ratio (c : a.Chunk L) (g : a.Goes i l s) :
    a.mass i (l, s) / a.mass i (l, s+L) ∈ Icc 0 (Real.exp (a.tax * L)) := by
  have g' : a.Goes i l (s+L) := ⟨g.label, g.after.trans (le_add_of_nonneg_right c.pos.le)⟩
  have e := (c.cost s (h.unit_z (p := (l, s)) g)).lo
  rw [h.mass_ratio g g', add_sub_cancel_left, neg_mul, Real.exp_neg] at e
  constructor
  · exact (div_pos (h.positive g) (h.positive g')).le
  · simpa using one_div_le_one_div_of_le (by positivity) e

end

omit h in
lemma sprintD {s r : ℝ} {e : Phase} (c : a.Chunk L) (he : e ∈ unit)
    (hr : r ∈ Icc 0 (Real.exp (a.tax * L)))
    (d : DifferentiableAt ℝ (a.sprint L s r) (e, 0)) :
    ‖fderiv ℝ (a.sprint L s r) (e, 0) ∘L .inl ℝ Phase ℝ‖ ≤ Real.exp (a.tax * L) ^ 2 := by
  let b := Real.exp (a.tax * L)
  have one : 1 ≤ b := Real.one_le_exp (mul_nonneg a.tax_pos.le c.pos.le)
  have k : ‖rescaleL r‖ ≤ b := by
    refine (rescaleL r).opNorm_le_bound (zero_le_one.trans one) fun x => ?_
    rw [rescaleL_apply, Prod.norm_def, rescale_fst, rescale_snd, norm_smul,
      Real.norm_of_nonneg hr.1]
    exact max_le ((norm_fst_le x).trans (le_mul_of_one_le_left (norm_nonneg _) one))
      (mul_le_mul hr.2 (norm_snd_le x) (norm_nonneg _) (zero_le_one.trans one))
  have g := c.cost s he
  rw [← fderiv_slice1 d,
    show (fun x => a.sprint L s r (x, 0)) =
      (rescaleL r) ∘ fun x => Bichar.ray a.air s x (s+L) from
        funext fun x => by simp only [sprint, add_zero]; rfl,
    ((rescaleL r).hasFDerivAt.comp e (phaseD_deriv g.through.lives.cd1)).fderiv, sq]
  have j := g.jac
  rw [add_sub_cancel_left] at j
  exact (ContinuousLinearMap.opNorm_comp_le ..).trans
    (mul_le_mul k j (norm_nonneg _) (zero_le_one.trans one))

/-! ## Normalize times by echoes -/

lemma recenter (s : Hy ℝ) : ∃ r, ∃ u : Hy ℝ, Near (𝓝 r) u ∧
    Ev (Bichar.shift (s-u) a.air = a.air) := by
  have hp := h.route.period
  obtain ⟨k, hk⟩ := ev_exists.mp (Ev.of_forall (existsUnique_sub_zsmul_mem_Ico hp s 0).exists)
  obtain ⟨r, _, n⟩ := isCompact_Icc.exists_near (hk.mono fun e => Ico_subset_Icc_self e)
  refine ⟨r, _, n, .of_forall (by
    intro
    rw [sub_sub_cancel]
    funext x
    rw [Bichar.shift, ← Int.cast_smul_eq_zsmul ℝ, ← show (k:ℝ) • (0:V 3) = 0 from smul_zero _,
      smul_eq_mul, tx_smul, Int.cast_smul_eq_zsmul, h.echo_air.zsmul k])⟩

omit h in
lemma shifted {s u} (e : Bichar.shift (s-u) a.air = a.air) (b c z) :
    Bichar.ray a.air (u+b) z (u+c) = Bichar.ray a.air (s+b) z (s+c) := by
  conv_lhs =>
    rw [← e, ray_shift, add_right_comm u b, add_right_comm u c, add_sub_cancel]

lemma sprint_jet (c : a.Chunk L)
    {s r : Hy ℝ} {l : Hy Label}
    (g : Ev (a.Goes i l s)) (hr : Ev (r ∈ Icc 0 (Real.exp (a.tax * L)))) :
    JetAt .base a.fine 1 (a.sprint L s r) (a.z i (l, s), 0) := by
  let e : Hy Phase := a.z i (l, s)
  obtain ⟨u', u, n, echo⟩ := h.recenter s
  obtain ⟨r', _, nr⟩ := isCompact_Icc.exists_near hr
  obtain ⟨e', he, ne⟩ := unit_compact.exists_near (x := e) (g.mono fun g => h.unit_z g)
  have tape : Through a.air clear u' e' (u'+L) := by
    have run := (c.cost u' he).through.lives
    refine ⟨run, fun v hv => ?_⟩
    obtain ⟨b, rfl⟩ : ∃ b, v = u' + b := ⟨_, (add_sub_cancel u' v).symm⟩
    have bp : 0 ≤ b := by
      rw [uIcc_of_le (le_add_of_nonneg_right c.pos.le)] at hv
      simpa using hv.1
    rw [clear, mem_ofPred, sp_tx]
    have lim := (((n.prodMk (ne.prodMk (n.add (Near.const b)))).map_nhds
      (run.sub hv).cd1.continuousAt).fst.map_nhds continuous_rad.continuousAt)
    apply lim.closed isClosed_Icc
    filter_upwards [echo, g] with _ d g
    have g' : a.Goes i l (s+b) := ⟨g.label, g.after.trans (le_add_of_nonneg_right bp)⟩
    have eq := shifted d 0 b e
    simp only [add_zero] at eq
    change rad (Bichar.ray a.air u e (u+b)).1 ∈ _
    rw [eq]
    dsimp only [e, z, weigh]
    rw [ray_rescale (inv_pos.mpr (h.positive g)), h.move g g', rescale_fst]
    exact h.state_clear g'
  let m := (a.fine : ℕ∞ω)
  let x := (u', r', e', (0:ℝ))
  have cd : ContDiffAt ℝ m (fun y => a.sprint L y.1 y.2.1 y.2.2) x := by
    have d : ContDiffAt ℝ m (fun y => y.1+y.2.2.2) x :=
      contDiffAt_fst.add contDiffAt_snd.snd.snd
    have f := ContDiffAt.comp (g := inputs (Bichar.ray a.air)) x
      (by simpa only [x, add_zero] using h.flow_cd tape)
      (d.prodMk (contDiffAt_snd.snd.fst.prodMk (d.add (contDiffAt_const (c := L)))))
    exact f.fst.prodMk (contDiffAt_snd.fst.smul f.snd)
  have ext : JetAt .base a.fine 1 (fun w => (u, r, w)) (e, (0:ℝ)) :=
    (.prodMk (.const (Budget.bound_base.mpr (limited n.norm)))
      (.prodMk (.const (Budget.bound_base.mpr (limited nr.norm)))
        (.id (Budget.bound_base.mpr (limited (ne.prodMk (Near.const _)).norm)))))
  refine (ext.comp_left (.of_near cd (n.prodMk (nr.prodMk (ne.prodMk (Near.const 0)))))
    (.const _)).congr (echo.mono fun d => Eventually.of_forall fun v => ?_)
  simp only [sprint, add_assoc, shifted d]

/-! ## Cruising -/

lemma fine_one : 1 ≤ a.fine :=
  (by decide : 1 ≤ 2).trans (by exact_mod_cast h.fine_two)

lemma compact_swing {x : Hy Portmanteau} {δ : Hy ℝ} (n : Near (𝓝 p) x) (g : a.OpenAt i p)
    (d : δ ≲ 1) :
    JetAt .base a.fine δ (fun y => a.zoom i x δ y - a.zoom i x δ 0) 0 := by
  have m := ((n.map_nhds (h.cd_state g).continuousAt).snd.map_nhds continuous_rad.continuousAt).inv
    (h.positive g.go).ne'
  have j := JetAt.of_near (b := .base) (h.cd_state g) n
  have w : JetAt .base a.fine 1 (a.weigh i x) x := j.fst.prodMk (by
    simpa only [one_mul] using! j.snd.const_smul (Budget.bound_base.mpr (limited m)))
  have s : JetAt .base a.fine δ (fun y => x + δ • y - (x + δ • (0:Portmanteau))) 0 := by
    simp only [smul_zero, add_zero, add_sub_cancel_left]
    simpa only [mul_one] using
      (JetAt.id (E := Portmanteau) (x := 0) (k := a.fine) (b := .base) (.const _)).const_smul (.refl δ)
  simpa only [one_mul] using! s.comp_swing (g := a.weigh i x) (B := 1)
    (by simpa only [smul_zero, add_zero] using w.minus_base) (Budget.bound_base.mpr d)

lemma step_swing (c : a.Chunk L)
    {s A δ : Hy ℝ} {l : Hy Label} (g : Ev (a.OpenAt i (l, s)))
    (f : Ev (Swing a.fine (a.zoom i (l, s) δ) 0 A))
    (d : δ ≲ A^2) (low : A ≺ 1) (pos : Ev (0 < A)) :
    Ev (Swing a.fine (a.zoom i (l, s+L) δ) 0 (a.fare L * A)) := by
  let u : Hy (Portmanteau → ℝ) := fun y => (δ • y).2
  have j : JetAt .base a.fine (A^2) u 0 := by
    simpa only [mul_one] using
      ((JetAt.id (E := Portmanteau) (x := 0) (k := a.fine) (b := .base) (.const _)).const_smul
        (Budget.bound_base.mpr d)).snd
  have hr := g.mono fun g => h.accel_ratio c g.go
  have sj := h.sprint_jet c (g.mono fun g => g.go) hr
  have D := ((g.and hr).and sj.cd).mono fun ⟨⟨g, r⟩, cd⟩ =>
    sprintD c (h.unit_z g.go) r (cd.differentiableAt (by exact_mod_cast Nat.ne_zero_of_lt h.fine_one))
  have lt : Real.exp (a.tax * L) ^ 2 < a.fare L := by
    rw [fare, rate, sq, ← Real.exp_add, Real.exp_lt_exp, mul_assoc]
    linarith only [mul_pos a.tax_pos c.pos]
  have t := accelerate f j.minus_base
    (sj.congr_point (.of_forall (by simp [u, zoom_zero])))
    (by simpa [u, zoom_zero] using D) h.fine_one low pos lt
  exact (g.and t).mono fun ⟨g, t⟩ => t.congr
    (h.accel_map g ⟨g.label, g.after.trans (lt_add_of_pos_right _ c.pos)⟩ _)

omit h in
lemma trek {b : ℝ} (pos : 0 < L) (P : Hy (ℝ → Prop))
    {t : Hy ℝ} (ht : Ev (b ≤ t))
    (start : ∀ s : Hy ℝ, Ev (s ∈ Icc b (b+L)) → Ev (P s))
    (march : ∀ s : Hy ℝ, Ev (s ∈ Icc b t) → Ev (P s) → Ev (P (s+L))) :
    Ev (P t) := by
  have h : Ev (∀ s ∈ Icc b (b+L), P s) := ev_forall.mpr fun s => ev_imp.mpr (start s)
  have j : Ev (∀ s ∈ Icc b t, P s → P (s+L)) :=
    ev_forall.mpr fun s => ev_imp.mpr fun hs => ev_imp.mpr (march s hs)
  filter_upwards [ht, h, j] with _ ht h j
  obtain ⟨n, hn⟩ := Archimedean.arch (t-b) pos
  suffices ∀ k : ℕ, ∀ s ∈ Icc b t, s - b ≤ k • L → P s from this n t ⟨ht, le_rfl⟩ hn
  intro k
  induction k with
  | zero =>
    intro s hs u
    rw [zero_smul] at u
    exact h s ⟨hs.1, by linarith⟩
  | succ k ih =>
    intro s hs u
    rcases le_total s (b+L) with w|w
    · exact h s ⟨hs.1, w⟩
    have v : s - L ∈ Icc b t := ⟨by linarith, by linarith [hs.2]⟩
    rw [succ_nsmul] at u
    simpa using j _ v (ih _ v (by linarith))

variable {m : Label} {l : Hy Label} {t : Hy ℝ}

lemma late (i) (hm : m ∈ a.fleet.labels) (n : Near (𝓝 m) l)
    (ht : Near atTop t) : Ev (a.OpenAt i (l, t)) := by
  obtain ⟨b, big⟩ := exists_gt (a.entry i m)
  have start : a.OpenAt i (m, b) := ⟨hm, big⟩
  exact (((n.prodMk (Near.const b)).ev (h.near_open start)).and
    (ht.ev (eventually_ge_atTop b))).mono fun ⟨g, le⟩ => ⟨g.label, g.after.trans_le le⟩

/-- Carry a tiny zoom to terminal time, starting on a fixed compact-time
piece after entry. We propagate the threshold
`A(s) = exp(rate * (s - 2*t))` at times `0 ≤ s ≤ t`; the zoom factor
`exp(-4*rate*t)` fits below its square. -/
lemma reach (i) (hm : m ∈ a.fleet.labels) (n : Near (𝓝 m) l)
    (ht : Near atTop t) :
    JetAt .base a.fine 1 (a.zoom i (l, t) ((a.fare t)^4)⁻¹) 0 := by
  obtain ⟨L, c⟩ := h.chunk
  obtain ⟨b, bp, big⟩ := exists_gt (max 0 (a.entry i m)) |>.imp fun _ => max_lt_iff.mp
  let A : Hy (ℝ → ℝ) := fun s => ((a.fare t)^2)⁻¹ * a.fare s
  let δ : Hy ℝ := ((a.fare t)^4)⁻¹
  have pos (s : Hy ℝ) : Ev (0 < A s) :=
    .of_forall (mul_pos (inv_pos.mpr (pow_pos (a.fare_pos _) _)) (a.fare_pos _))
  have late := ht.ev (eventually_ge_atTop b)
  have fee := costly (a.fare_top.comp ht.tendsto)
  change 1 ≺ a.fare t at fee
  have one (s : Hy ℝ) (hs : Ev (b ≤ s)) : 1 ≲ a.fare s :=
    .of_le (.of_forall zero_le_one) (hs.mono fun le => a.fare_one (bp.le.trans le))
  have small (s : Hy ℝ) (hs : Ev (s ≤ t)) : A s ≺ 1 := by
    have hi : a.fare s ≲ a.fare t :=
      .of_le (.of_forall (a.fare_pos _).le) (hs.mono fun le => a.fare_mono le)
    unfold A; ugrow [hi, fee]

  have swung : Ev (Swing a.fine (a.zoom i (l, t) δ) 0 (A t)) := by
    refine trek c.pos (fun s => Swing a.fine (a.zoom i (l, s) δ) 0 (A s)) late ?_ ?_
    · intro s hs
      obtain ⟨r, hr, near⟩ := isCompact_Icc.exists_near hs
      exact to_swing (h.compact_swing (n.prodMk near) ⟨hm, big.trans_le hr.1⟩
          (by unfold δ; ugrow [fee]))
        (by unfold δ A; ugrow [fee, one s hs.left]) (pos s)
    · intro s hs step
      have start := (n.prodMk (Near.const b)).ev
        (h.near_open (i := i) (p := (m, b)) ⟨hm, big⟩)
      have g : Ev (a.OpenAt i (l, s)) :=
        (start.and hs.left).mono fun ⟨g, le⟩ => ⟨g.label, g.after.trans_le le⟩
      have march := h.step_swing c g step
        (by unfold δ A; ugrow [fee, one s hs.left]) (small s hs.right) (pos s)
      exact march.mono fun swing => by
        rwa [show A (s+L) = a.fare L * A s by unfold A; rw [fare_add]; ring]
  have j := Swing.jet swung
  refine (j.mono (Budget.bound_base.mpr (small t (.of_forall le_rfl)).bound)).of_minus_base ?_
  obtain ⟨_, _, ne⟩ := unit_compact.exists_near ((h.late i hm n ht).mono fun g => h.unit_z g.go)
  simp only [zoom_zero]
  exact Budget.bound_base.mpr (limited ne.norm)

lemma late_mass (i) (hm : m ∈ a.fleet.labels) (n : Near (𝓝 m) l)
    (ht : Near atTop t) : a.mass i (l, t) ≲ a.fare t := by
  obtain ⟨b, bp, big⟩ := exists_gt (max 0 (a.entry i m)) |>.imp fun _ => max_lt_iff.mp
  have g : a.OpenAt i (m, b) := ⟨hm, big⟩
  have start := (n.prodMk (Near.const b)).ev (h.near_open g)
  have fee : a.mass i (l, b) ≲ 1 :=
    limited (((n.prodMk (Near.const b)).map_nhds (h.cd_state g).continuousAt).snd.map_nhds
      continuous_rad.continuousAt)
  have cost := h.steady.cost true (s := b) (t := t)
    (by simpa only [← sub_eq_add_neg] using! tendsto_atTop_add_const_right _ (-b) ht.tendsto)
    (start.mono fun g => h.unit_z g.go)
  have bill : a.mass i (l, t) ≲ a.fare t * a.mass i (l, b) := by
    refine .of_le (.of_forall (rad_nonneg _)) ?_
    filter_upwards [cost, start, h.late i hm n ht, ht.ev (eventually_ge_atTop b)] with _ c g g' tb
    have k := c.hi
    rw [h.mass_ratio g.go g'.go] at k
    apply (div_le_iff₀ (h.positive g.go)).mp
    refine k.trans (Real.exp_le_exp.mpr ?_)
    change a.tax * _ ≤ 3 * a.tax * t
    exact mul_le_mul (by linarith only [a.tax_pos]) (sub_le_self _ bp.le)
      (sub_nonneg.mpr tb) (by positivity [a.tax_pos])
  ugrow [bill, fee]

end Ready

/-! ## The fare for a sequence along the path -/

structure Seat [SiteCore] (q : ℕ) (i : Fin a.n) (p : Hy Portmanteau) : Prop where
  ready : a.Ready
  count : 1 ≤ q
  regular : q ≤ a.fine
  travel : Ev (a.Travels i p)
  size : Ev (a.size p ≤ 10)
  radius : Ev (0.114 ≤ radF (sp (a.hit i p)))

def bill (q : ℕ) (p : Portmanteau) : ℝ := a.fare p.2 ^ (4*q)

lemma powers {x : Hy ℝ} (h : 1 ≲ x) {m n : ℕ} (le : m ≤ n) : x ^ m ≲ x ^ n := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le le
  simpa only [pow_add, one_pow, mul_one] using (Bound.refl (x^m)).mul (h.pow i)

variable [SiteCore] [HeaderWorld] [HeaderFace] [LensAPI]
  [Course.API] [Flight.API] [Sheet.BasinAPI] [Sheet.ArenaAPI] [ChangeAPI]
variable {a : Rig} {q : ℕ} {i : Fin a.n} {p : Hy Portmanteau}

namespace Seat
open SmoothBranching.Extensions

variable (b : a.Seat q i p)
include b

lemma opened : Ev (a.OpenAt i p) := (b.travel.and b.radius).mono fun ⟨g, r⟩ =>
  b.ready.strict (k := 0) g (by
    rw [path, step, Fleet.step_zero, add_zero]
    exact lt_of_lt_of_le (by norm_num) r)

lemma label : ∃ m, m ∈ a.fleet.labels ∧ Near (𝓝 m) p.1 :=
  b.ready.narrow (by norm_num : (10:ℝ) < 16) b.size

lemma lower : ∃ t, Ev (t ≤ p.2) := by
  obtain ⟨m, h, n⟩ := b.label
  obtain ⟨t, lt⟩ := exists_lt (a.entry i m)
  exact ⟨t, (((n.map_nhds (b.ready.entry_cont i h)).ev (eventually_ge_nhds lt)).and b.travel).mono
    fun ⟨e, g⟩ => e.trans g.after⟩

lemma split : (∃ x, a.OpenAt i x ∧ Near (𝓝 x) p) ∨ Near atTop p.2 := by
  by_cases h : ∃ t, Ev (p.2 ≤ t)
  · left
    obtain ⟨m, hm, n⟩ := b.label
    obtain ⟨_, hi⟩ := h
    obtain ⟨_, lo⟩ := b.lower
    obtain ⟨t, _, nt⟩ := isCompact_Icc.exists_near (lo.and hi)
    have e : Near (𝓝 (m, t)) p := n.prodMk nt
    have g := b.ready.limit e b.travel hm
    have e' := (e.map_nhds (b.ready.cd_hit g).continuousAt).map_nhds
      (continuous_radF.comp continuous_sp).continuousAt
    exact ⟨_, b.ready.strict (k := 0) g (by
      rw [path, step, Fleet.step_zero, add_zero]
      exact lt_of_lt_of_le (by norm_num) (ge_of_tendsto e'.tendsto b.radius)), e⟩
  exact .inr (tendsto_atTop.2 fun t => (ev_not.mpr (fun u => h ⟨t, u⟩)).mono
    fun hi => le_of_not_ge hi)

lemma min_fare : 1 ≲ a.fare p.2 := by
  obtain ⟨s, hs⟩ := b.lower
  have v : a.fare s ≲ a.fare p.2 :=
    .of_le (.of_forall (a.fare_pos _).le) (hs.mono fun l => a.fare_mono l)
  ugrow [v, a.fare_pos s]

lemma up : a.fare p.2 ≲ a.bill q p := by
  simpa only [pow_one, bill] using powers b.min_fare (show 1 ≤ 4*q by have := b.count; omega)

lemma one : 1 ≲ a.bill q p := b.min_fare.trans b.up

lemma duration : p.2 ≲ a.bill q p := by
  rcases b.split with ⟨_, _, n⟩ | late
  · exact (limited n.snd).trans b.one
  have u : a.rate * p.2 ≲ a.fare p.2 :=
    .of_le ((late.ev (eventually_ge_atTop 0)).mono fun h => mul_nonneg a.rate_pos.le h)
      (.of_forall ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))
  ugrow [u, a.rate_pos, b.up]

lemma mass_bound : a.mass i p ≲ a.bill q p := by
  rcases b.split with ⟨_, g, n⟩ | late
  · exact (limited (((n.map_nhds (b.ready.cd_state g).continuousAt).snd.map_nhds
      continuous_rad.continuousAt))).trans b.one
  obtain ⟨_, hm, n⟩ := b.label
  exact (b.ready.late_mass i hm n late).trans b.up

lemma horizontal : JetAt .base q (a.bill q p) (fun y => (a.state i y).1) p := by
  rcases b.split with ⟨_, g, n⟩ | late
  · exact (JetAt.of_near (((b.ready.cd_state g).of_le
        (by exact_mod_cast b.regular : (q : ℕ∞ω) ≤ _)).fst) n).mono
      (Budget.bound_base.mpr b.one)
  obtain ⟨_, hm, n⟩ := b.label
  have z := ((b.ready.reach i hm n late).of_le (ev_const.mpr b.regular)).fst
  have w : JetAt .base q ((a.fare p.2)^4) (fun y => a.fare p.2 ^ 4 • (y-p)) p := by
    simpa only [mul_one] using
      (JetAt.id_minus_base (x := p) (n := q) (b := .base)).const_smul (.refl (a.fare p.2 ^ 4))
  have v := w.comp_large (z.congr_point (.of_forall (by simp))) (by ugrow [b.min_fare])
  simp only [one_mul, ← pow_mul] at v
  refine v.congr (.of_forall (Eventually.of_forall fun y => ?_))
  simp only [Prod.eta, zoom, weigh, rescale_fst, inv_smul_smul₀ (pow_ne_zero 4 (a.fare_pos _).ne'),
    add_sub_cancel]

lemma direct : JetAt .base q (a.bill q p) (a.hit i) p := by
  have t : JetAt .base q (a.bill q p) Prod.snd p :=
    .of_minus_base ((JetAt.id_minus_base (x := p)).snd.mono (Budget.bound_base.mpr b.one))
      (by ugrow [b.duration])
  exact ((t.prodMk b.horizontal).map (txCLE 3).toContinuousLinearMap).congr
    (.of_forall (Eventually.of_forall fun _ => state_pos))

lemma weather : ∃ G, Sliced G ∧ Near (𝓝 G) (a.air (a.hit i p)) := by
  obtain ⟨u', u, n, echo⟩ := b.ready.recenter p.2
  obtain ⟨e, he, ne⟩ := unit_compact.exists_near (b.travel.mono fun g => b.ready.unit_z g)
  have ne' : Near (𝓝 e.1) (a.state i p).1 := ne.fst
  have hx : tx u' e.1 ∈ clear := by
    rw [clear, mem_ofPred, sp_tx]
    exact (ne'.map_nhds continuous_rad.continuousAt).closed isClosed_Icc
      (b.travel.mono fun g => b.ready.state_clear g)
  refine ⟨_, b.ready.sliced hx.2, ?_⟩
  refine (((n.prodMk ne').map_nhds (continuousAt_fst.tx continuousAt_snd)).map_nhds
    (b.ready.clear_cd hx).continuousAt).congr ?_
  refine echo.mono fun h => ?_
  dsimp only
  conv_lhs => rw [← h, Bichar.shift, ← tx_add, add_sub_cancel, add_zero]
  exact congrArg a.air (state_pos (a := a) (i := i) (p := p)).symm

lemma pressure :
    ‖a.air (a.hit i p)‖ ≲ 1 ∧ ‖(a.air (a.hit i p))⁻¹‖ ≲ 1 := by
  obtain ⟨_, h, n⟩ := b.weather
  exact ⟨limited n.norm, limited (n.map_nhds (continuousAt_id.matrix_inv h.det_ne)).norm⟩

lemma contact_bound : ‖a.contact i p‖ ≲ a.bill q p := by
  obtain ⟨e, he, ne⟩ := unit_compact.exists_near (b.travel.mono fun g => b.ready.unit_z g)
  obtain ⟨_, h, n⟩ := b.weather
  have nz : e.2 ≠ 0 := rad_pos_iff.mp (he.2.trans_gt zero_lt_one)
  have j := limited ((n.prodMk ne.snd).map_nhds (cd_wav (n := 1) h nz).continuousAt).norm
  have w := b.mass_bound.mul j
  simp only [mul_one] at w
  refine .trans (.of_ev_eq (b.travel.mono fun g => ?_)) w
  rw [z, weigh, rescale_snd, wav_smul _ _ (inv_pos.mpr (b.ready.positive g)).le,
    norm_smul, Real.norm_of_nonneg (inv_pos.mpr (b.ready.positive g)).le,
    mul_inv_cancel_left₀ (b.ready.positive g).ne']
  rfl

end Seat

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Ray.Aurora.Rig
