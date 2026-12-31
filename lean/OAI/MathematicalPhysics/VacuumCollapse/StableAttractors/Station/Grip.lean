module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondKernelGrip
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kernel.Ear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Crossing.Scene.MicroClassicalCrossing
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.MicroClassicalPull
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.MicroClassicalCones
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.MicroCoords
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Test
import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Group.Integral
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorSecondChain

/-!
# Crossing equation in grip coordinates

Internal to Kernel.Contact, for [V] I4.

In the contact chart from Grip, verify the hypotheses of the crossing
lemma on the pullback of the receiver field. This uses change of
variables in the weak pairing, with *exact* integrals; we don't estimate
or discard an error in converting between readings. The wavefront condition
uses both parts of the relay propagation information. At the central
crossing a wavefront point annihilating the emitter tangent must annihilate
the receiver tangent too; so the t-horizontal wavefront stays off the
characteristic cone nearby, by compactness. Then all such wavefront is
confined to the receiver ray conormal as required.

Main result: `Hub.Join.Patch.good`. The eventual signed kernel link is
obtained in Contact; that's where we choose the weight and relate
the scene detector to our stereo double detector on the kernel.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Grip

set_option autoImplicit false

open Filter Topology

open Station.Extensions

open Set Kernel Veil ER Ray Weak MeasureTheory
open Weak.Crossing (Scene place ray)
open scoped Accelerate FastAdditive

/-! ## Transforming a wave operator on tests -/

abbrev EndTen := Ten ℝ →L[ℝ] Ten ℝ

variable {c : Source.Config} {s : Station c} {R : ℝ}

section ChainRule

abbrev Pack (s : Station c) := Package s.clear s.glass s.strings

variable (p : Pack s) (ρ : ℝ) (f : Pt → Pt) (x : Pt)

/-- Coefficients at original x, testing in new coordinates `f x`;
multiplied through by density ρ for the transposed equation. -/
def principal : Mat 4 :=
  ρ • Mat.pull (fun i j => p.a i j x) (jac f x).tp

def first (v : Fin 4) : EndTen :=
  ρ • ((∑ i, ∑ j, p.a i j x * pd i (pd j f) x v) • (ContinuousLinearMap.id ℝ _) +
    ∑ i, pd i f x v • p.b i x)

/-- Chain rule on the test; the coefficient formulas include density. -/
lemma transmute (hf : CAt 2 f x) {φ ψ : TenF} (hd : CAt 2 φ (f x))
    (he : ψ =ᶠ[𝓝 x] φ ∘ f) :
    (∑ u, ∑ v, principal p ρ f x u v • pd u (pd v φ) (f x)) +
      (∑ v, first p ρ f x v (pd v φ (f x))) + ρ • p.c x (φ (f x)) =
    ρ • wave s.strings ψ x := by
  let a : Mat 4 := fun i j => p.a i j x
  rw [p.op _ _ ((hd.chain hf).congr he), he.self_of_nhds, Function.comp_apply, smul_add, add_left_inj]
  simp only [principal, Pi.smul_apply, first, smul_apply, smul_eq_mul, mul_smul,
    ← Finset.smul_sum, ← smul_add]
  apply congrArg (ρ • ·)
  simp only [pd_congr _ (pd_congr_ev _ he)]
  rw [Mat.tr_pd_pd_comp hd hf a, add_assoc, add_left_comm, add_right_inj]
  -- Remaining terms (of order 1): exchange summations.
  simp only [pd_congr _ he, Function.comp_def, pd_comp _ (hd.diff (by decide)) (hf.diff (by decide)),
    Axes.coord_pi, add_apply, smul_apply, sum_apply, ContinuousLinearMap.id_apply, map_sum,
    map_smul, Finset.sum_add_distrib, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact congrArg₂ _ Finset.sum_comm_cycle.symm Finset.sum_comm

lemma symbol (hx : x ∈ s.clear) (ξ : Pt) :
    Mat.bil (principal p ρ f x) ξ ξ =
      ρ / (s.glass x).inv 0 0 * (s.glass x).inv.bil
        (Axes.tr (fderiv ℝ f x) ξ) (Axes.tr (fderiv ℝ f x) ξ) := by
  have e : (fun i j => p.a i j x) =
      ((s.glass x).inv 0 0)⁻¹ • (s.glass x).inv := by
    funext i j
    rw [p.a_eq x hx, div_eq_inv_mul]
    rfl
  have t : (jac f x).tp.mv ξ = Axes.tr (fderiv ℝ f x) ξ := by
    funext i
    exact (dotProduct_comm (pd i f x) ξ).trans (Axes.coord_tr (fderiv ℝ f x) ξ i).symm
  rw [principal, Mat.smul_bil, Mat.pull_bil, t, e, Mat.smul_bil]
  exact (mul_assoc ..).symm

end ChainRule

lemma tr_proj (A : Pt →L[ℝ] Pt) (ξ : Pt) (i : Fin 4) :
    Axes.tr A ξ i = ξ ⬝ᵥ A (axis Pt i) := Axes.coord_tr A ξ i

variable [c.Ready]

/-! ## Wavefront in the crossing patch -/

namespace Hub.Join

variable {h : Hub s R} (j : h.Join)

def field : 𝒲 (Plane × Pt → Ten ℝ) :=
  fun z => s.direct.field (h.Q z.1) (j.chart z.1 z.2)

abbrev location (z : Plane × Pt) := j.chart z.1 z.2
abbrev sharp (z : Plane × Pt) := (s.glass (j.location z)).inv
abbrev d (z : Plane × Pt) := fderiv ℝ (j.chart z.1) z.2

abbrev front (z : Plane × Pt) (ξ : Pt) :=
  PWF s.direct.family (h.Q z.1) (j.location z) ξ

lemma pw {v : Plane} {x : Pt} (k : j.Scope v x) :
    PWAt s.direct.family (h.Q v) (j.chart v x) :=
  h.rel.pw _ (fun _ => k.in_) _ k.clear

/-- Near crossing, a nonzero null covector annihilating column 1 can neither
annihilate column 0 nor belong to the voice wavefront. -/
def Dry (z : Plane × Pt) (ξ : Pt) : Prop :=
  (j.sharp z).bil ξ ξ = 0 → ξ ⬝ᵥ j.d z (axis Pt 1) = 0 →
    ξ ⬝ᵥ j.d z (axis Pt 0) ≠ 0 ∧ ¬ j.front z ξ

lemma dry_here {ξ : Pt} (hne : ξ ≠ 0) : j.Dry (0, 0) ξ := by
  intro hc hp
  unfold sharp location at hc
  rw [j.center] at hc
  have hp : ξ ⬝ᵥ h.lp = 0 := by
    unfold d at hp
    rw [j.col1, dotProduct_smul, smul_eq_mul] at hp
    exact (mul_eq_zero.mp hp).resolve_left (inv_pos.mpr h.send.l_pos).ne'
  have hq : ξ ⬝ᵥ h.lq ≠ 0 := fun e => h.nonchar hne hp e hc
  constructor
  · change ξ ⬝ᵥ fderiv ℝ (j.chart 0) 0 (axis Pt 0) ≠ 0
    rw [j.col0, dotProduct_smul]
    exact mul_ne_zero (inv_pos.mpr h.hear.l_pos).ne' hq
  · intro hf
    unfold front location at hf
    rw [j.center] at hf
    obtain ⟨_, _, _, _, he⟩ := h.rel.obstruction (m := s.direct)
      (fun _ => h.in_) h.out (fun _ => Or.inl h.ch) h.exit
      h.τ ⟨h.time.1, h.stop.le⟩ ξ hf hp
    exact hq he

/-- The condition is open at each such covector. -/
lemma dry_germ {ξ : Pt} (hn : ξ ≠ 0) :
    ∀ᶠ z in 𝓝 (((0, 0), ξ) : (Plane × Pt) × Pt), j.Dry z.1 z.2 := by
  let t : (Plane × Pt) × Pt := ((0, 0), ξ)
  have hl := j.center_wire.front.gcomp (x := t) contDiffAt_fst
  have hd (i) : ContinuousAt (fun z => z.2 ⬝ᵥ j.d z.1 (axis Pt i)) t := by
    have r := (j.center_wire.front.pd_snd i (l := 0) le_top).gcomp (x := t) contDiffAt_fst
    have := (continuous_fst.dotProduct continuous_snd).continuousAt.comp
      (continuousAt_snd.prodMk r.continuousAt)
    exact this
  by_cases hpair : ((j.sharp t.1).bil ξ ξ, ξ ⬝ᵥ j.d t.1 (axis Pt 1)) = (0, 0)
  · obtain ⟨hc, hp⟩ := Prod.mk.inj hpair
    obtain ⟨hq, hf⟩ := j.dry_here hn hc hp
    have hr := (h.q.port_reg (n := 0)).contDiffAt.gcomp (x := t) contDiffAt_fst.fst
    have e : ∀ᶠ z in 𝓝 t, ¬ j.front z.1 z.2 :=
      (hr.continuousAt.prodMk (hl.continuousAt.prodMk continuousAt_snd)).eventually
        (not_front_near hf hn)
    exact (((hd 0).eventually_ne hq).and e).mono fun _ a _ _ => a
  · have ht := temporal_clear j.scope.self_of_nhds.clear
    have hi := CAt.matInv (ht.smooth.gcomp hl) ht.temporal.isMetric.det
    have hb := hi.bil contDiffAt_snd contDiffAt_snd
    filter_upwards [(hb.continuousAt.prodMk (hd 1)).eventually_ne hpair] with z a b c
    exact (a (Prod.ext b c)).elim

lemma dry : ∀ᶠ z in 𝓝 (0, 0), ∀ ξ ≠ 0, j.Dry z ξ := by
  have h₀ := (isCompact_shell 4).eventually_forall_of_forall_eventually (P := j.Dry)
    (fun _ hξ => j.dry_germ (ne_zero_of_mem_shell hξ))
  filter_upwards [h₀, j.scope] with z hz k ξ hn hc hp
  have d := hz _ (ang_mem hn)
  unfold ang Dry at d
  simp only [Mat.bil_smul_left, Mat.bil_smul_right, smul_dotProduct, hc, hp, smul_zero] at d
  obtain ⟨hq, hf⟩ := d trivial trivial
  refine ⟨fun e => hq (by rw [e, smul_zero]), fun e => hf ?_⟩
  exact (front_smul_iff (j.pw k) (inv_ne_zero (len_ne_zero.mpr hn))).mpr e

lemma tr_ne {A : Pt →L[ℝ] Pt} (ha : Function.Surjective A)
    {ξ : Pt} (hn : ξ ≠ 0) : Axes.tr A ξ ≠ 0 := by
  intro he
  apply hn
  apply Axes.dot_ext
  intro w
  obtain ⟨v, rfl⟩ := ha w
  rw [← Axes.tr_dot, he]
  simp

/-- Crossing field properties, ellipticity, in the scope neighborhood. -/
structure Apt (v : Plane) (x : Pt) : Prop extends j.Scope v x where
  pw : PWAt (fun _ : Unit => j.field) v x
  wf (η : Pt) : η 1 = 0 → PWF (fun _ : Unit => j.field) v x η →
    x = ray (x 0) ∧ η 0 = 0
  elliptic (η : Pt) : η ≠ 0 → η 0 = 0 → η 1 = 0 →
    let ξ := Axes.tr (fderiv ℝ (j.unchart v) (j.chart v x)) η
    (j.sharp (v, x)).bil ξ ξ ≠ 0

lemma apt : ∀ᶠ z in 𝓝 (0, 0), j.Apt z.1 z.2 := by
  filter_upwards [j.scope.eventually_nhds, j.dry]
  rintro ⟨v, x⟩ hk hd
  have k := hk.self_of_nhds
  have hg : ∀ᶠ z in 𝓝 v, CAt ⊤ h.Q z := Eventually.of_forall fun _ => h.q.port_reg.contDiffAt
  have hf := hk.mono fun _ k' => k'.toWired.front
  have ht : ∀ ξ, j.front (v, x) ξ →
      Axes.tr (fderiv ℝ (j.chart v) x) ξ ≠ 0 :=
    fun _ hξ => tr_ne k.toWired.bij.2 (Front.ne_zero hξ)

  have hpw := PWAt.pull (q := v) (y := x) (f := Function.uncurry j.chart)
    (g := h.Q) (j.pw k) hg hf ht
  refine ⟨k, hpw, ?_, ?_⟩
  · intro η hy hyf
    obtain ⟨ξ, hξ, he⟩ := Front.of_pull (q := v) (y := x) (f := Function.uncurry j.chart)
      (g := h.Q) (u := s.direct.family) hyf (j.pw k) hg hf ht
    change η = Axes.tr (fderiv ℝ (j.chart v) x) ξ at he
    rw [he, tr_proj] at hy ⊢
    -- Vertex (impossible), ray (what we want), cone (ruled out by Dry).
    rcases h.rel.front k.in_ k.clear hξ with e | ⟨_, hit, hh⟩ | ⟨_, _, _, _, _, _, hz⟩
    · exact (k.early.ne (congrFun e 0)).elim
    · obtain ⟨ep, ec⟩ := k.col hit
      exact ⟨ep, by rw [ec, dotProduct_smul, hh, smul_zero]⟩
    · have hall : (j.sharp (v, x)).bil ξ ξ = 0 := by
        have hg' := (temporal_clear k.clear).temporal
        unfold sharp location
        rw [hz, Mat.bil_smul_left, Mat.bil_smul_right, inv_bil_cov hg', neg_zero]
        · simp
        · exact radicand_nonneg hg' le_rfl _
      exact ((hd ξ hξ.ne_zero hall hy).2 hξ).elim

  · intro η hn h0 h1 ξ hb
    -- Common conormal can't be null (again Dry).
    have he : Axes.tr (j.d (v, x)) ξ = η := by
      apply Axes.dot_ext
      intro
      unfold ξ d
      rw [Axes.tr_dot, Axes.tr_dot, k.toWired.left_d]
    have hne : ξ ≠ 0 := tr_ne (fun v => ⟨_, k.toWired.left_d v⟩) hn
    rw [← he, tr_proj] at h0 h1
    exact (hd _ hne hb h1).1 h0

end Hub.Join

/-! ## The incoming line density -/

/-- Packed transpose of the rate functional on the incoming line. -/
def horn (v : Pt) := Axes.tr (ear v) 1

lemma horn_reg (v : Pt) (hv : v 0 ≠ 0) : CAt ⊤ horn v := by
  have := (Axes.contDiff_tr _).contDiffAt.gcomp
    ((ear_reg hv).prodMk (contDiffAt_const (c := 1)))
  exact this

lemma horn_dot (v : Pt) (w : Ten ℝ) :
    horn v ⬝ᵥ w = -(Mat.bil (unpack w) v v) / (2 * v 0) :=
  (Axes.tr_dot (ear v) 1 w).trans ((Axes.dot_real _ _).trans (one_mul _))

lemma rate_horn (G : Pt → Mat 4) (φ : TenF) (p : Port) (t : ℝ) :
    Kernel.rate G φ p t = horn (p.l G t) ⬝ᵥ φ (p.hit G t) :=
  (horn_dot _ _).symm

/-- The contraction giving the signal. Trace reversal has no effect here
(as we test with a null `v`); left with the square of the pairing. -/
lemma accel_dot_ne (g : Ten ℝ) (hg : Temporal (unpack g))
    (q v : Pt) (hn : Mat.bil (unpack g) v v = 0) (hv : v 0 ≠ 0)
    (hq : q ⬝ᵥ v ≠ 0) {a : ℝ} (ha : a ≠ 0) :
    horn v ⬝ᵥ toAccel g (a • pack (fun i j => q i * q j)) ≠ 0 := by
  have e : Mat.bil (fun i j => q i * q j) v v = (q ⬝ᵥ v)^2 := by
    rw [dotProduct, sq, Finset.sum_mul, Mat.bil]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => ?_
    ring
  rw [toAccel, Raw.rev, dotProduct_smul, dotProduct_sub, dotProduct_smul, dotProduct_smul,
    horn_dot, horn_dot, hn, neg_zero, zero_div, smul_zero, sub_zero,
    unpack_pack_eq (fun _ _ => mul_comm ..), e,
    normalizer, invTen, unpack_pack_eq hg.lorentz.inv.symm]
  exact mul_ne_zero
    (mul_ne_zero (by norm_num) (inv_ne_zero hg.inv_zero_neg.ne))
    (mul_ne_zero ha (div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hq))
      (mul_ne_zero (by norm_num) hv)))

lemma Hub.horn_beam (h : Hub s R) :
    horn h.lq ⬝ᵥ s.beam (h.P 0) h.τ ≠ 0 := by
  apply accel_dot_ne _ h.temporal _ _ _ h.hear.l_pos.ne' h.pq_dot
  · have g := temporal_clear (h.hl.clear h.hs h.p_tube)
    exact div_ne_zero (mul_ne_zero (pow_ne_zero _ g.temporal.lapse_pos.ne') (Real.exp_pos _).ne')
      (mul_ne_zero h.send.l_pos.ne'
        (Real.sqrt_pos.mpr (abs_pos.mpr h.temporal.isMetric.det)).ne')
  · rw [Hub.x, Hub.F, h.meet, Door.Route.vel]
    exact h.hear.ok.bil_velocity.trans neg_zero

/-! ## Change of variables on tests -/

namespace Hub.Join

variable {h : Hub s R} (j : h.Join)

/-- Line source extended to all points by using actual time. -/
def line (z : Plane × Pt) := horn ((h.Q z.1).l s.glass (j.location z 0))

omit [c.Ready] in
lemma line_zero : j.line (0, 0) = horn h.lq := by
  unfold line location
  rw [j.center, show h.x 0 = h.τ from h.p.fly_time _]

def density (z : Plane × Pt) := |(j.d z).det|

variable {j} {v : Plane}

lemma line_reg {x : Pt} (k : j.Scope v x) : CAt ⊤ j.line (v, x) := by
  have ht : CAt ⊤ (fun z => j.location z 0) (v, x) :=
    CAt.pi_iff.mp k.toWired.front 0
  have hq := (h.q.port_reg (n := (⊤ : ℕ∞))).contDiffAt.comp (v, x) contDiffAt_fst
  have hl := k.pass.l_reg.gcomp (hq.prodMk ht)
  have := (horn_reg _ k.pass.l_pos.ne').gcomp hl
  exact this

private lemma mat_det (A : Pt →L[ℝ] Pt) : A.det = (Mat.ofCLM A).det := by
  change LinearMap.det A.toLinearMap = Matrix.det _
  rw [← LinearMap.det_toMatrix']
  congr 1

omit [c.Ready]

lemma density_ne {x : Pt} (k : j.Scope v x) : j.density (v, x) ≠ 0 :=
  abs_ne_zero.mpr (LinearEquiv.isUnit_det'
    (LinearEquiv.ofBijective (j.d (v, x)).toLinearMap k.toWired.bij)).ne_zero

lemma density_reg {x : Pt} (k : j.Scope v x) : CAt ⊤ j.density (v, x) := by
  have r : CAt ⊤ (fun z => (j.d z).det) (v, x) := by
    simp only [mat_det]
    have := (Mat.clmEquiv.symm.contDiff.contDiffAt.comp (v, x) (k.front.fderiv_snd (l := ⊤) le_top))
    exact CAt.det this
  exact r.norm ℝ (abs_ne_zero.mp (density_ne k))

end Hub.Join

namespace Hub

variable (h : Hub s R)

def pack : Pack s :=
  (package (fun _ => temporal_clear) h.rel.coeff (@h.rel.prin)).some

def force : Port → TenF :=
  (h.rel.transpose s.direct).choose

namespace Join

variable {h}

/-- An arbitrary test weight yielding a nonzero pairing on the crossing. -/
structure Patch (j : h.Join) where
  V : Set Plane
  D : Set Pt
  V0 : 0 ∈ V
  D0 : 0 ∈ D
  vo : IsOpen V
  do_ : IsOpen D
  apt (z) : z ∈ V ×ˢ D → j.Apt z.1 z.2
  wt : Plane × Pt → Ten ℝ
  test : TestFamily V D wt
  ne : j.line (0, 0) ⬝ᵥ wt (0, 0) ≠ 0

namespace Patch

variable {j : h.Join} (b : j.Patch)

/-- Scene in this patch: pulled field, transformed test operator,
incoming line source. Density is absorbed on the operator
(and smooth-force) side, so we use the pulled field raw. -/
def scene : Scene IdS where
  V := b.V
  D := b.D
  a i k z := principal h.pack (j.density z) (j.unchart z.1) (j.location z) i k
  b i z := first h.pack (j.density z) (j.unchart z.1) (j.location z) i
  c z := j.density z • h.pack.c (j.location z)
  w := j.field
  g := j.line
  f z := j.density z • h.force (h.Q z.1) (j.location z)
  h := b.wt
  μ := j.μ

section Tests
variable {v : Plane} {x : Pt} {φ ψ : TenF}

section
omit [c.Ready]

lemma aptAt (hv : v ∈ b.V) (hx : x ∈ b.D) : j.Apt v x :=
  b.apt (v, x) ⟨hv, hx⟩

/-- Lifting a patch test to spacetime. -/
structure Lift (v : Plane) (φ ψ : TenF) : Prop where
  hv : v ∈ b.V
  localTest : Test b.D φ
  globalTest : Test (j.chart v '' b.D) ψ
  germ {x : Pt} : x ∈ b.D → ψ =ᶠ[𝓝 (j.chart v x)] φ ∘ j.unchart v

lemma lift (hv : v ∈ b.V) (hf : Test b.D φ) : ∃ ψ, b.Lift v φ ψ := by
  let F := j.chart v
  have w {x} (hx : x ∈ b.D) := (b.aptAt hv hx).toWired
  have hc : IsCompact (F '' tsupport φ) :=
    hf.compact.image_of_continuousOn fun _ hx =>
      (w (hf.supp hx)).fr.continuousAt.continuousWithinAt
  have op : IsOpen (F '' b.D) := isOpen_iff_mem_nhds.mpr <| by
    rintro _ ⟨x, hx, rfl⟩
    exact (w hx).image_mem (b.do_.mem_nhds hx)
  obtain ⟨χ, ht, hone⟩ := exists_test_one hc (op.interior_eq.symm ▸ image_mono hf.supp)
  refine ⟨fun y => χ y • φ (j.unchart v y), hv, hf, ht.smul_right ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩; exact hf.smooth.contDiffAt.comp _ (w hx).bk
  · intro x hx
    filter_upwards [(w hx).image_mem (b.do_.mem_nhds hx)]
    rintro _ ⟨y, hy, rfl⟩
    rw [Function.comp_apply, (w hy).eqn]
    by_cases hz : φ y = 0
    · rw [hz, smul_zero]
    · rw [(hone _ (mem_image_of_mem F (subset_closure hz))).self_of_nhds, one_smul]

lemma change_vars (hv : v ∈ b.V) {f g : Pt → ℝ} (hf : ∀ x ∉ b.D, f x = 0)
    (hg : ∀ y ∉ j.chart v '' b.D, g y = 0)
    (he : ∀ x ∈ b.D, f x = j.density (v, x) • g (j.chart v x)) :
    ∫ x, f x = ∫ y, g y := by
  have w {x} (hx : x ∈ b.D) := (b.aptAt hv hx).toWired
  have hi : InjOn (j.chart v) b.D := LeftInvOn.injOn (f₁' := j.unchart v)
    (fun _ hx => (w hx).eqn)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hf,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hg,
    integral_image_eq_integral_abs_det_fderiv_smul _ b.do_.measurableSet
      (fun _ hx => ((w hx).fr.diff le_top).hasFDerivAt.hasFDerivWithinAt) hi]
  exact setIntegral_congr_fun b.do_.measurableSet he

private lemma outside {D : Set Pt} (hf : Test D φ) (hx : x ∉ D) : φ x = 0 :=
  not_ne_iff.mp fun a => hx (hf.mem a)

variable {b} (l : b.Lift v φ ψ)
include l

lemma Lift.apt (hx : x ∈ b.D) : j.Apt v x := b.aptAt l.hv hx

lemma Lift.value (hx : x ∈ b.D) : ψ (j.chart v x) = φ x := by
  rw [(l.germ hx).self_of_nhds, Function.comp_apply, (l.apt hx).toWired.eqn]

lemma Lift.sound :
    s.direct.sound (h.Q v) ψ =
      ∫ r, j.line (v, ray r) ⬝ᵥ φ (ray r) := by
  change reading s.glass ψ (h.Q v) = _
  rw [reading, ← integral_indicator measurableSet_Iic,
    ← integral_add_left_eq_self _ (j.time v)]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro r
  let y := j.time v + r
  change (Iic _).indicator _ y = j.line (v, ray r) ⬝ᵥ φ (ray r)
  by_cases hr : ray r ∈ b.D
  · have k := l.apt hr
    have e : j.chart v (ray r) = (h.Q v).hit s.glass y := k.line r
    have t : j.chart v (ray r) 0 = y := by rw [e]; simp [Port.hit, Sky.hit, event]
    have ht : y ∈ Iic (h.Q v).time := t ▸ k.early.le
    rw [indicator_of_mem ht, rate_horn, ← e, l.value hr, line, location, t]
  -- Outside the patch the lifted test cannot catch the ray either.
  · rw [outside l.localTest hr, dotProduct_zero]
    have hb : ψ ((h.Q v).hit s.glass y) = 0 := by
      by_contra hn
      obtain ⟨x, hx, e⟩ := l.globalTest.mem hn
      exact hr ((l.apt hx).catches r e.symm ▸ hx)
    exact indicator_apply_eq_zero.mpr fun _ => by rw [rate_horn, hb, dotProduct_zero]

lemma Lift.pull (u : TenF) :
    ∫ x, (j.density (v, x) • u (j.chart v x)) ⬝ᵥ φ x =
    ∫ x, u x ⬝ᵥ ψ x := by
  apply b.change_vars l.hv
  · intro x hx; rw [outside l.localTest hx, dotProduct_zero]
  · intro y hy; rw [outside l.globalTest hy, dotProduct_zero]
  · intro x hx; rw [l.value hx, smul_dotProduct]

end

variable {b} (l : b.Lift v φ ψ)
include l

lemma Lift.op (hx : x ∈ b.D) :
    b.scene.op v φ x = j.density (v, x) • wave s.strings ψ (j.chart v x) := by
  have w := (l.apt hx).toWired
  have t := transmute h.pack (j.density (v, x)) _ _
    (w.bk.lower le_top) (CAt.lower l.localTest.smooth.contDiffAt le_top) (l.germ hx)
  rw [w.eqn] at t
  exact t

lemma Lift.pair [Tick] :
    ∫ x, b.scene.w (v, x) ⬝ᵥ b.scene.op v φ x =
    ∫ y, s.direct.field (h.Q v) y ⬝ᵥ wave s.strings ψ y := by
  apply b.change_vars l.hv
  · intro x hx
    have d (i) := l.localTest.pd i
    simp [Scene.op, outside l.localTest hx, outside (d _) hx, outside ((d _).pd _) hx]
  · intro y hy
    rw [h.pack.op _ _ (CAt.lower l.globalTest.smooth.contDiffAt le_top)]
    have d (i) := l.globalTest.pd i
    simp [outside l.globalTest hy, outside (d _) hy, outside ((d _).pd _) hy]
  · intro x hx
    rw [l.op hx, dotProduct_smul]
    rfl

end Tests

/-- The exact crossing equation: transport the transposed wave
equation from the lifted test, using `Lift.pair` (left hand side),
`Lift.pull` (bulk forcing), `Lift.sound` (line forcing). -/
lemma eqn (v : Plane) (hv : v ∈ b.V) (φ : TenF) (hf : Test b.D φ) :
    wlim (∫ x, b.scene.w (v, x) ⬝ᵥ b.scene.op v φ x) =
      (∫ x, b.scene.f (v, x) ⬝ᵥ φ x) +
      ∫ r, b.scene.g (v, ray r) ⬝ᵥ φ (ray r) := by
  obtain ⟨ψ, l⟩ := b.lift hv hf
  have ht : Test s.clear ψ :=
    l.globalTest.mono (by rintro _ ⟨x, hx, rfl⟩; exact (l.apt hx).clear)
  have hw : s.direct.Allowed R (h.Q v) := fun _ => (l.apt b.D0).in_
  simp only [fun [Tick] => l.pair, wlim_eq (h.rel.tends hw (h.rel.wave_test ht))]
  rw [((h.rel.transpose s.direct).choose_spec.2 _ hw).2 ψ ht, l.sound, ← l.pull, add_comm]
  rfl

lemma regs (z) (hz : z ∈ b.V ×ˢ b.D) :
    (∀ i k, CAt ⊤ (b.scene.a i k) z) ∧ (∀ i, CAt ⊤ (b.scene.b i) z) ∧
    CAt ⊤ b.scene.c z ∧ CAt ⊤ b.scene.f z := by
  have k := b.apt z hz
  have r := k.front
  have d := density_reg k.toScope
  have ha i l := (h.pack.a_reg i l _ k.clear).gcomp r
  have hb i := (h.pack.b_reg i _ k.clear).gcomp r
  have grad i := k.back.pd_snd i (l := ⊤) le_top
  have hu i l := CAt.pi_iff.mp ((grad i).gcomp (contDiffAt_fst.prodMk r)) l
  have hv i m l := CAt.pi_iff.mp (((grad m).pd_snd i (l := ⊤) le_top).gcomp
    (contDiffAt_fst.prodMk r)) l
  refine ⟨fun i l => ?_, fun l => ?_, d.smul ((h.pack.c_reg _ k.clear).gcomp r), ?_⟩
  · have am : CAt ⊤ (fun z i l => h.pack.a i l (j.location z)) z :=
      CAt.mat_iff.mpr ha
    have jm : CAt ⊤ (fun z => (jac (j.unchart z.1) (j.location z)).tp) z :=
      CAt.mat_iff.mpr hu
    have := d.smul (am.pull jm)
    exact CAt.mat_iff.mp this i l
  · have low := ContDiffAt.sum (s := Finset.univ) fun m _ =>
      ContDiffAt.sum (s := Finset.univ) fun n _ => (ha m n).mul (hv m n l)
    have i := low.smul (contDiffAt_const (c := ContinuousLinearMap.id ℝ (Ten ℝ)))
    have := d.smul (i.add (ContDiffAt.sum (s := Finset.univ)
      fun m _ => (hu m l).smul (hb m)))
    exact this
  · have reg := (h.rel.transpose s.direct).choose_spec.1
      (h.Q z.1, j.location z) ⟨fun _ => k.in_, k.clear⟩
    have := d.smul (reg.gcomp
      (((h.q.port_reg (n := (⊤ : ℕ∞))).contDiffAt.comp z contDiffAt_fst).prodMk r))
    exact this

/-- The crossing theorem applies in this patch. -/
lemma good : b.scene.Good where
  V0 := b.V0
  D0 := b.D0
  Vopen := b.vo
  Dopen := b.do_
  a i k z hz := (b.regs z hz).1 i k
  b i z hz := (b.regs z hz).2.1 i
  c z hz := (b.regs z hz).2.2.1
  f z hz := (b.regs z hz).2.2.2
  g z hz := line_reg (b.apt z hz).toScope
  h := b.test
  μ v hv := (b.apt (v, 0) ⟨hv, b.D0⟩).mu
  μ0 := j.μz
  rank := j.rank
  field v hv x hx := (b.apt (v, x) ⟨hv, hx⟩).pw
  eqn := b.eqn
  front v hv x hx := (b.apt (v, x) ⟨hv, hx⟩).wf
  elliptic z hz η hn h0 h1 := by
    have k := b.apt z hz
    have g := temporal_clear k.clear
    have e := symbol h.pack (j.density z) (j.unchart z.1) (j.location z) k.clear η
    exact ne_of_eq_of_ne e (mul_ne_zero
      (div_ne_zero (density_ne k.toScope) g.temporal.inv_zero_neg.ne)
      (k.elliptic η hn h0 h1))
  signal := b.ne

end Patch
end Join
end Hub

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Grip
