module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.EdgeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.HorizonNorthSouth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Reach
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Pin.Core
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.HorizonBasin
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# The intrinsic edge and trapping

A valid sheet has generators that are two-way trapped. We deduce
uniqueness and periodicity of any edge (via finite past). The general
argument: a trapped ray can't come strictly pre the edge, and when
it touches the edge it must be conormal to it.

Finite past itself reduces to a property of two-way trapped rays,
provided there is clamping (we don't here study how to prove clamping).
We also show that changing to a wider shell with spacelike shoulders
doesn't make any difference.

We deduce full bunching conditions in the north–south regime,
including when the source has neutral contact multiplier.

Includes implementation of `EdgeFacts`.

Then we prove the global finite past ingredient for persistence:
under weak comparison and local continuation with wedge and clamping,
we rule out bad trapped rays, thus finite past transfers. For pinned
wedges this uses pin ordering; we express the argument with
attracting wedges defined on phase space, so it is not necessary to
have a half-line ordering. See also `EdgePass.pinned`.

Cf. Ac1–2.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry

set_option autoImplicit false

@[expose] public section
noncomputable section
open Ultra.Extensions
open Set Filter Topology

section

open Bichar Ultra
open scoped ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

variable {g : Met} {a b c d P s t : ℝ} {h h' : Sheet} {e : Phase}

/-! ## Pre is impossible along two-way generators -/

/-- A half-infinite ray. -/
def Ancient (g : Met) (a b s : ℝ) (e : Phase) : Prop :=
  ∀ t ≤ s, Through g (shell a b) s e t

lemma Ancient.earlier (he : Ancient g a b s e) (ht : t ≤ s) :
    Ancient g a b t (pRay g s e t) :=
  fun _ hu => (he _ ht).p_iff.mpr (he _ (hu.trans ht))

lemma Ancient.causal [Lor.PathTheory] (he : Ancient g a b s e) (ht : t ≤ s) :
    (Lor.ofSlice g).Causal (shell a b) (tx t (ray g s e t).1) (tx s e.1) := by
  suffices (Lor.ofSlice g).Causal (shell a b) (tx t (ray g s e t).1) (tx s (ray g s e s).1) by
    simpa only [ray_self] using this
  refine Lor.Causal.of_deriv (q := fun t => tx t (ray g s e t).1) ht
    (fun u hu => (he _ hu.2).lives.base_deriv.differentiableAt)
    (fun u hu => (he _ hu.2).finish) (fun u hu => ?_)
  have h := (he _ hu.2).lives
  rw [h.base_deriv.deriv]
  exact tang_causal h.finish.1.sliced h.finish.2

lemma Sheet.FinitePast.nonneg [Lor.PathTheory] (hf : h.FinitePast g a b)
    (he : Ancient g a b s e) :
    0 ≤ h.gap (tx s e.1) := by
  by_contra! hn
  obtain ⟨T, hT⟩ := hf _ hn
  obtain ⟨t, ht⟩ := exists_lt (min T s)
  exact (lt_min_iff.mp ht).1.not_ge (hT _ (he.causal (lt_min_iff.mp ht).2.le))

lemma Sheet.finitePast_of_ancient [ReachAPI] (hs : Setup g a b)
    (hf : ∀ s e, Ancient g a b s e → 0 ≤ h.gap (tx s e.1)) :
    h.FinitePast g a b := by
  intro y hy
  by_contra! hn
  obtain ⟨p, _, hp⟩ := hs.past (x := y) fun D => by
    obtain ⟨x, hx, hlt⟩ := hn (y 0 - D)
    exact ⟨x, hx, lt_sub_comm.mp hlt |>.le⟩
  exact hy.not_ge (by simpa using hf _ (_, p) hp)

lemma Sheet.Valid.on_sheet (hv : h.Valid g) (hs : h.InShell a b)
    (s : ℝ) (x : V 3) (t : ℝ) :
    Through g (shell a b) s (h.phase s x) t := by
  refine ⟨hv.lives _ _ _, fun u _ => ?_⟩
  change rad (sp (tx _ _)) ∈ Icc _ _
  rw [sp_tx, ← pRay_fst, hv.invariant, hv.rad_phase]
  exact Ioo_subset_Icc_self (hs.bounds ..)

private lemma tang_nonzero (G : Mat 4 4) (p : V 3) : tang G p ≠ 0 :=
  fun h => one_ne_zero (α := ℝ) (congrFun h 0)

/-- A tangency test. -/
lemma wav_unique {G : Mat 4 4} {p q : V 3} (hs : Sliced G) (hp : rad p = 1) (hq : rad q = 1)
    (h : wav G p ⬝ᵥ tang G q = 0) : p = q := by
  have hp' := rad_pos_iff.mp (hp.symm ▸ zero_lt_one)
  have hq' := rad_pos_iff.mp (hq.symm ▸ zero_lt_one)
  rw [wav_dot hs hp'] at h
  have he := hs.good.sameRay (tang_causal hs hp') (tang_causal hs hq')
    ((mul_eq_zero.mp h).resolve_left (aff_neg hs hp').ne)
  obtain ⟨r, -, hr⟩ := he.exists_pos_left (tang_nonzero _ _) (tang_nonzero _ _)
  have : r = 1 := by simpa using congrFun hr 0
  rw [this, one_smul] at hr
  rw [← dir_eq hp, ← dir_eq hq, ← dir_mom_tang hs hp', ← dir_mom_tang hs hq', hr]

namespace Sheet

lemma gap_tx (h : Sheet) (s : ℝ) (x : V 3) :
    h.gap (tx s x) = rad x - h.r s (angle x) :=
  RadGraph.gap_tx ..

variable [Lor.PathTheory]

/-- If a trapped ray touches the edge or lies pre, it is a generator there. -/
lemma Edge.touch (hf : h.Edge g a b) (he : ∀ t, Through g (shell a b) s e t)
    (hu : rad e.2 = 1) (hn : h.gap (tx s e.1) ≤ 0) :
    e = h.phase s (angle e.1) := by
  have hz := le_antisymm hn (hf.finite.nonneg (s := s) (e := e) (fun _ _ => he _))
  let y (t : ℝ) := tx t (ray g s e t).1
  have hy : y s = tx s e.1 := by simp [y]
  have hm : IsLocalMin (h.gap ∘ y) s := .of_forall fun t => by
    rw [Function.comp_apply, hy, hz]
    exact hf.finite.nonneg (s := t) (e := pRay g s e t)
      (fun _ _ => (he t).p_iff.mpr (he _))
  have hd := hf.radGraph_reg.cd_gap_zero (mem_univ _) (show h.gap (y s) = 0 by rw [hy, hz])
  have hd0 := hm.hasDerivAt_eq_zero <|
    (hd.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt s (he s).lives.base_deriv
  rw [ray_self, hy] at hd0
  let x := angle e.1
  have hx : (h.phase s x).1 = e.1 := by
    rw [gap_tx] at hz
    rw [phase_fst, show h.r s x = rad e.1 from (sub_eq_zero.mp hz).symm,
      angle_eq (rad_angle _), rad_smul_angle]
  refine Prod.ext hx.symm (Eq.symm ?_)
  apply wav_unique (he s).lives.start.1.sliced (hf.unit s x) hu
  have H := hf.conormal s x (tang (g (tx s e.1)) e.2)
  simp only [pt, cov, Bichar.cov, hx] at H
  exact H.trans (by rw [hd0, mul_zero])

lemma Edge.le (hf : h.Edge g a b) (hv : h'.Valid g) (hs : h'.InShell a b)
    (s : ℝ) (x : V 3) : h.r s x ≤ h'.r s x := by
  have hz := hf.finite.nonneg (s := s) (e := h'.phase s x)
    (fun t _ => hv.on_sheet hs _ _ t)
  rw [gap_tx, hv.rad_phase, hv.angle_phase, sub_nonneg] at hz
  simpa only [r, hf.canonical s x] using hz

lemma Edge.eq_of_le (hf : h.Edge g a b) (hv : h'.Valid g) (hs : h'.InShell a b)
    (hl : ∀ s x, h'.r s x ≤ h.r s x) :
    h' = h := by
  refine hv.canonical.ext hf.canonical fun s x hx => ?_
  have he := hf.touch (hv.on_sheet hs s x) (hv.unit _ _) (by
    rw [gap_tx, hv.rad_phase, hv.angle_phase, angle_eq hx, sub_nonpos]
    exact hl s x)
  rw [hv.angle_phase, angle_eq hx] at he
  rw [← hf.state_phase, ← he, hv.state_phase]

lemma Edge.unique (hf : h.Edge g a b) (hf' : h'.Edge g a b) :
    h = h' :=
  hf'.eq_of_le hf.toValid hf.toInShell (hf.le hf'.toValid hf'.toInShell)

lemma Edge.eq_edge_impl (hf : h.Edge g a b) :
    h = edge g a b :=
  hf.unique (Classical.epsilon_spec (p := fun s : Sheet => s.Edge g a b) ⟨_, hf⟩)

lemma Edge.shift_eq [RayAPI] (hf : h.Edge g a b) (hp : Bichar.shift P g = g) :
    h.shift P = h := by
  have hn : Bichar.shift (-P) g = g := by
    simpa using regionShift_zsmul hp (-1)
  have hv := hf.toValid.shift P
  have hv' := hf.toValid.shift (-P)
  rw [hp] at hv
  rw [hn] at hv'
  have hs (T : ℝ) : (h.shift T).InShell a b :=
    ⟨fun s x => hf.bounds (s+T) x, fun s x => hf.face (s+T) x⟩
  refine hf.eq_of_le hv (hs _) fun s x => ?_
  change h.r (s+P) x ≤ _
  have hh : h.r (s+P) x ≤ h.r (s+P + -P) x := hf.le hv' (hs _) _ _
  simpa using hh

end Sheet

/-! ## Rates at the source -/

namespace Sheet

section

variable [RayAPI] {src sink : ℝ → V 3} {J : ℕ}

lemma North.strict_of_lt (hn : h.North g J src sink)
    (hv : h.Valid g) (hp : h.Periodic g P)
    (hlt : mult g 0 (h.phase 0 (src 0)) P < 1) :
    h.Strict g 1 (J+5) := by
  refine hn.strict hv hp abs_one ?_ (hn.decay _ le_rfl)
  rw [hv.raw.decayAt_m_iff hp hn.sourcePole.orbit (hn.periodic hv hp abs_one).1 abs_one, one_mul]
  exact hlt

lemma North.pin_of_le (hn : h.North g J src sink)
    (hv : h.Valid g) (hp : h.Periodic g P)
    (hle : mult g 0 (h.phase 0 (src 0)) P ≤ 1) :
    h.PinRates g 1 (J+5) src := by
  refine hn.pinRates hv hp abs_one (by omega) ?_ (hn.decay _ le_rfl)
  refine boundedAt_of_period abs_one hp.pos hv.raw.factor_m (hv.raw.steady_m hp)
    hn.sourcePole.orbit (hn.periodic hv hp abs_one).1 ?_
  rw [one_mul]
  exact hle

omit [RayAPI] in
lemma Orbit.pRay_phase (ho : h.Orbit g src) (hv : h.Valid g) (s t : ℝ) :
    pRay g s (h.phase s (src s)) t = h.phase t (src t) := by
  rw [hv.invariant, ho.step]

end
end Sheet

/-! ## Enlarging the shell -/

def ring3 (a b : ℝ) := {x : V 3 | rad x ∈ Icc a b}

lemma shell_pos (ha : 0 < a) {z : V 4} (hz : z ∈ shell a b) :
    0 < rad (sp z) :=
  ha.trans_le hz.1

lemma ring3_compact (a b : ℝ) : IsCompact (ring3 a b) :=
  (isCompact_rad_le b).of_isClosed_subset (isClosed_Icc.preimage continuous_rad) fun _ hx => hx.2

lemma shell_mem_tx (s : ℝ) (x : V 3) :
    tx s x ∈ shell a b ↔ rad x ∈ Icc a b := Pin.cage_tx (K := ring3 a b) s x

namespace Widen

private def radius (z : V 4) := rad (sp z)

private lemma radius_cd {z : V 4} (hz : 0 < radius z) : ContDiffAt ℝ 1 radius z :=
  (contDiffAt_rad (rad_pos_iff.mp hz)).comp z contDiff_sp.contDiffAt

private def speed (g : Met) (z : V 4) (p : V 3) : ℝ :=
  fderiv ℝ radius z (tang (g z) p)

-- Composition helper to keep expression forms aligned for `tang`.

private lemma ca₂ {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : X → Y} {x : X} {p : Z} {W : Type*} [TopologicalSpace W] (g : Y → Z → W)
    (hf : ContinuousAt f x) (hg : ContinuousAt (fun v => g v.1 v.2) (f x, p)) :
    ContinuousAt (fun v => g (f v.1) v.2) (x, p) :=
  hg.tendsto.comp ((hf.tendsto.comp (continuous_fst.continuousAt
    (x := (x, p)))).prodMk_nhds continuousAt_snd)

private lemma speed_cont {z : V 4} {p : V 3} (hz : 0 < radius z)
    (hg : Regular g z) (hp : p ≠ 0) :
    ContinuousAt (fun v : V 4 × V 3 => speed g v.1 v.2) (z, p) := by
  have hx := continuous_fst.continuousAt (x := (z, p))
  have hf : ContinuousAt (fun v => fderiv ℝ radius v.1) (z, p) :=
    ((radius_cd hz).continuousAt_fderiv (by decide)).tendsto.comp hx
  have ht : ContinuousAt (fun v => tang (g v.1) v.2) (z, p) :=
    ca₂ tang hg.cd.continuousAt (cd_tang (n := 1) hg.sliced hp).continuousAt
  unfold speed
  exact hf.clm_apply ht

private lemma speed_period (hp : shift P g = g) (z : V 4) (p : V 3) :
    speed g (z + tx P 0) p = speed g z p := by
  have he : (fun z => radius (z + tx P 0)) = radius := by
    funext y
    simp [radius, sp_add]
  rw [speed, ← fderiv_comp_add_right, he,
    show g (_ + _) = g z from congrFun hp z]
  rfl

private lemma speed_min (ha : 0 < a)
    (hr : ∀ z ∈ shell a b, Regular g z)
    (hd : ∀ r ∈ Icc a b, Radial g r)
    (hP : 0 < P) (hp : shift P g = g) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ shell a b, ∀ p ≠ 0, δ ≤ speed g z p := by
  let K := (txCLE 3) '' (Icc 0 (0 + P) ×ˢ ring3 a b)
  have hk : IsCompact K := (isCompact_Icc.prod (ring3_compact ..)).image (txCLE 3).continuous
  have hs : K ⊆ shell a b := by
    rintro _ ⟨⟨t, x⟩, ⟨-, hx⟩, rfl⟩
    exact (shell_mem_tx ..).mpr hx
  have nz (p : V 3) (hu : rad p = 1) : p ≠ 0 := rad_pos_iff.mp (hu.symm ▸ zero_lt_one)
  have hc : ContinuousOn (fun v => speed g v.1 v.2) (K ×ˢ {p | rad p = 1}) :=
    fun ⟨_, _⟩ hv => (speed_cont (shell_pos ha (hs hv.1)) (hr _ (hs hv.1))
      (nz _ hv.2)).continuousWithinAt
  have hb : ∀ v ∈ K ×ˢ {p : V 3 | rad p = 1}, 0 < speed g v.1 v.2 := by
    rintro ⟨z, p⟩ ⟨hz, hp⟩
    rw [speed, ← grad_dot]
    exact hd _ (hs hz) z rfl _ (tang_causal (hr _ (hs hz)).sliced (nz _ hp)) (tang_nonzero _ _)
  obtain ⟨δ, hδ, h⟩ := (hk.prod (isCompact_rad_eq 1)).exists_forall_le' hc hb
  refine ⟨δ, hδ, fun z hz p hn => ?_⟩
  obtain ⟨n, ht, -⟩ := existsUnique_add_zsmul_mem_Ico hP (z 0) 0
  have hm : z + tx (n • P) 0 ∈ K := by
    refine ⟨(z 0 + n • P, sp z), ⟨Ico_subset_Icc_self ht, hz⟩, ?_⟩
    change tx (z 0 + n • P) (sp z) = _
    rw [← Sheet.tx_translate]
    simp
  have hh : δ ≤ speed g (z + tx (n • P) 0) (dir p) :=
    h (_ + _, dir p) ⟨hm, rad_dir hn⟩
  rw [speed_period (Sheet.regionShift_zsmul hp _), speed, dir,
    tang_smul _ _ (inv_pos.mpr (rad_pos_iff.mpr hn))] at hh
  exact hh

private lemma rising {x y : ℝ} {f : ℝ → ℝ} {δ : ℝ}
    (hxy : x ≤ y) (hd : ∀ t ∈ Icc x y, DifferentiableAt ℝ f t)
    (hb : ∀ t ∈ Icc x y, f x + δ * (t-x) = f t → δ < deriv f t) :
    f x + δ * (y-x) ≤ f y := by
  have h (t : ℝ) : HasDerivAt (fun t => f x + δ * (t-x)) δ t := by
    simpa using (((hasDerivAt_id' t).sub_const x).const_mul δ).const_add (f x)
  refine image_le_of_deriv_right_lt_deriv_boundary'
    (f := fun t => f x + δ * (t-x)) (B := f) (a := x) (b := y)
    (fun t _ => (h t).continuousAt.continuousWithinAt)
    (fun t _ => (h t).hasDerivWithinAt) (by simp)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (Ico_subset_Icc_self ht)).hasDerivAt.hasDerivWithinAt)
    (fun t ht => hb _ (Ico_subset_Icc_self ht)) (right_mem_Icc.mpr hxy)

private lemma leaves {f : ℝ → ℝ} {δ x : ℝ} (hδ : 0 < δ)
    (hd : ∀ t ≥ x, DifferentiableAt ℝ f t)
    (hb : ∀ t ≥ x, f t ≤ d)
    (hr : ∀ t ≥ x, b ≤ f t → δ ≤ deriv f t) :
    f x < b := by
  by_contra! hx
  let y := x + (d + 1 - f x) / (δ/2)
  have h2 := half_pos hδ
  have hy : x ≤ y := le_add_of_nonneg_right (div_nonneg (by linarith [hb _ le_rfl]) h2.le)
  have h : f x + δ/2 * (y-x) ≤ f y :=
    rising hy (fun t ht => hd _ ht.1) fun t ht he =>
      lt_of_lt_of_le (half_lt_self hδ) <| hr t ht.1 <| by
        rw [← he]
        exact hx.trans (le_add_of_nonneg_right (mul_nonneg h2.le (sub_nonneg.mpr ht.1)))
  have hh := h.trans (hb y hy)
  dsimp [y] at hh
  rw [add_sub_cancel_left, mul_div_cancel₀ _ h2.ne'] at hh
  linarith

private lemma leaves_neg {f : ℝ → ℝ} {δ x : ℝ} (hδ : 0 < δ)
    (hd : ∀ t ≤ x, DifferentiableAt ℝ f t)
    (hb : ∀ t ≤ x, c ≤ f t)
    (hr : ∀ t ≤ x, f t ≤ a → δ ≤ deriv f t) :
    a < f x := by
  have h : -f (- -x) < -a := by
    have hd' (t : ℝ) (ht : -x ≤ t) : HasDerivAt (fun t => -f (-t)) (deriv f (-t)) t := by
      simpa only [mul_neg, mul_one, neg_neg] using!
        ((hd _ (neg_le.mp ht)).hasDerivAt.comp t (hasDerivAt_id' t).neg).neg
    refine leaves (d := -c) (f := fun t => -f (-t)) hδ
      (fun t ht => (hd' t ht).differentiableAt)
      (fun t ht => neg_le_neg (hb _ (neg_le.mp ht))) ?_
    intro t ht ht'
    rw [(hd' t ht).deriv]
    exact hr _ (neg_le.mp ht) (neg_le_neg_iff.mp ht')
  simpa using h

end Widen

/-- Spacelike extensions. -/
structure Shoulders (g : Met) (P c a b d : ℝ) : Prop where
  setup : Setup g c d
  pos : 0 < P
  period : shift P g = g
  low : 0 < c
  ca : c ≤ a
  ab : a ≤ b
  bd : b ≤ d
  radial : ∀ r ∈ Icc c a ∪ Icc b d, Radial g r

namespace Shoulders

open Widen

private def ρ (g : Met) (s : ℝ) (e : Phase) (t : ℝ) : ℝ :=
  radius (tx t (ray g s e t).1)

private lemma ρ_eq : ρ g s e t = rad (ray g s e t).1 := by
  simp only [ρ, radius, sp_tx]

variable (w : Shoulders g P c a b d)
include w

private lemma speed_deriv (h : Through g (shell c d) s e t) :
    HasDerivAt (ρ g s e) (speed g (tx t (ray g s e t).1) (ray g s e t).2) t :=
  ((radius_cd (shell_pos w.low h.finish)).differentiableAt
    (by decide)).hasFDerivAt.comp_hasDerivAt t h.lives.base_deriv

private lemma low_bound (h : Ancient g c d s e) {x : ℝ} (hx : x ≤ s) :
    a < ρ g s e x := by
  obtain ⟨δ, hδ, hb⟩ := speed_min (b := a) w.low
    (fun z hz => w.setup.regular z ⟨hz.1, (hz.2.trans w.ab).trans w.bd⟩)
    (fun r hr => w.radial _ (.inl hr)) w.pos w.period
  refine leaves_neg (c := c) hδ (fun t ht =>
    (w.speed_deriv (h _ (ht.trans hx))).differentiableAt)
    (fun t ht => (h _ (ht.trans hx)).finish.1) ?_
  intro t ht hb'
  have he := h _ (ht.trans hx)
  rw [(w.speed_deriv he).deriv]
  exact hb _ ⟨he.finish.1, hb'⟩ _ he.lives.finish.2

private lemma speed_upper :
    ∃ δ, 0 < δ ∧ ∀ t, Through g (shell c d) s e t → b ≤ ρ g s e t →
      δ ≤ deriv (ρ g s e) t := by
  obtain ⟨δ, hδ, hb⟩ := speed_min (b := d) (w.low.trans_le (w.ca.trans w.ab))
    (fun z hz => w.setup.regular z ⟨(w.ca.trans w.ab).trans hz.1, hz.2⟩)
    (fun r hr => w.radial _ (.inr hr)) w.pos w.period
  refine ⟨δ, hδ, fun t he ht => ?_⟩
  rw [(w.speed_deriv he).deriv]
  exact hb _ ⟨ht, he.finish.2⟩ _ he.lives.finish.2

lemma bounds_start (h : ∀ t, Through g (shell c d) s e t) :
    rad e.1 ∈ Ioo a b := by
  suffices ρ g s e s ∈ Ioo a b by rwa [ρ_eq, ray_self] at this
  refine ⟨w.low_bound (fun _ _ => h _) le_rfl, ?_⟩
  obtain ⟨δ, hδ, hb⟩ := w.speed_upper (s := s) (e := e)
  exact leaves (d := d) hδ (fun t _ => (w.speed_deriv (h t)).differentiableAt)
    (fun t _ => (h t).finish.2) (fun t _ => hb t (h t))

lemma bounds (h : ∀ t, Through g (shell c d) s e t) (t : ℝ) :
    rad (ray g s e t).1 ∈ Ioo a b :=
  w.bounds_start (fun u => (h t).changeStart (h u))

lemma ancient (h : Ancient g c d s e) (hu : rad e.1 < b) : Ancient g a b s e := by
  have hu' : ρ g s e s < b := by rwa [ρ_eq, ray_self]
  refine fun t ht => ⟨(h t ht).lives, fun u hut => ?_⟩
  rw [uIcc_of_ge ht] at hut
  have hus := hut.2
  refine ⟨(w.low_bound h hus).le, ?_⟩
  change ρ g s e u ≤ b
  by_contra! hb
  obtain ⟨δ, hδ, hd⟩ := w.speed_upper (s := s) (e := e)
  have hk := rising (δ := 0) hus
    (fun v hv => (w.speed_deriv (h v hv.2)).differentiableAt)
    (fun v hv he => hδ.trans_le (hd v (h v hv.2) (by simpa [← he] using hb.le)))
  rw [zero_mul, add_zero] at hk
  exact (hu'.trans hb).not_ge hk

lemma enlarge [Lor.PathTheory] [ReachAPI] (he : h.Edge g a b) : h.Edge g c d := by
  refine ⟨he.toValid, ⟨fun s x => ⟨w.ca.trans_lt (he.bounds s x).1,
    (he.bounds s x).2.trans_le w.bd⟩, he.face⟩,
    Sheet.finitePast_of_ancient w.setup (fun s e ha => ?_)⟩
  by_contra! hn
  have hb : rad e.1 < b := by
    rw [Sheet.gap_tx, sub_neg] at hn
    exact hn.trans (he.bounds ..).2
  exact hn.not_ge (he.finite.nonneg (w.ancient ha hb))

end Shoulders

lemma Sheet.Valid.inShell_shrink (hv : h.Valid g) (he : h.InShell c d)
    (hs : Setup g c d) (hc : 0 < c)
    (hP : 0 < P) (hp : Bichar.shift P g = g)
    (hca : c ≤ a) (hab : a ≤ b) (hbd : b ≤ d)
    (hd : ∀ r ∈ Icc c a ∪ Icc b d, Radial g r) :
    h.InShell a b := by
  have w : Shoulders g P c a b d := ⟨hs, hP, hp, hc, hca, hab, hbd, hd⟩
  refine ⟨fun s x => ?_, he.face⟩
  rw [← hv.rad_phase]
  exact w.bounds_start (hv.on_sheet he s x)

/-- A change in pin zone that doesn't change trapping. -/
structure PinExtension (g : Met) (K L : Set (V 3)) : Prop where
  sub : K ⊆ L
  same : ∀ e, Pin.Trapped g L e → Pin.Trapped g K e

lemma Shoulders.extension (w : Shoulders g P c a b d) :
    PinExtension g (ring3 a b) (ring3 c d) where
  sub := fun _ hx => ⟨w.ca.trans hx.1, hx.2.trans w.bd⟩
  same _ he :=
    ⟨he.unit, fun _ => ⟨he.goes _, fun t _ => (shell_mem_tx ..).mpr
      (Ioo_subset_Icc_self (w.bounds he.stays t))⟩⟩

namespace PinExtension

variable {K L : Set (V 3)} (hext : PinExtension g K L)
include hext

lemma up (he : Pin.Up g P L e) : Pin.Up g P K e :=
  ⟨⟨hext.same _ he.toTrapped, he.fixed⟩, he.le⟩

lemma tangency (he : Pin.Tangency g P K e) : Pin.Tangency g P L e where
  toUp := he.toUp.within hext.sub
  enclosed := he.enclosed.within (interior_mono hext.sub)
  neutral := he.neutral
  side := he.side
  center := he.center
  uniq _ ht := he.uniq _ (hext.same _ ht)

end PinExtension

theorem edge_facts [Sheet.RayAPI] [ReachAPI] [Lor.PathTheory] : EdgeFacts where
  eq_edge := Sheet.Edge.eq_edge_impl
  periodic he hP hp := ⟨hP, hp, he.shift_eq hp⟩
  strictEdge he hP hp hlt := by
    obtain ⟨_, _, hn, rfl⟩ := he.north
    exact ⟨he.toHasEdge, hn.strict_of_lt he.toValid ⟨hP, hp, he.shift_eq hp⟩ hlt⟩
  enlarge he hs hc hP hp hca hbd hd := by
    have hb := he.bounds 0 0
    exact Shoulders.enlarge ⟨hs, hP, hp, hc, hca, (hb.1.trans hb.2).le, hbd, hd⟩ he

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Geometry.edge_facts

section

open Bichar Ultra
open scoped ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

variable {g : Met} {a b P s t : ℝ} {h : Sheet} {e : Phase}

/-! ## Finite past via clamping and trapped rays -/

/-- A bad ray stays a definite gap pre throughout. -/
structure BadRay (g : Met) (h : Sheet) (a b δ : ℝ) (e : Phase) : Prop where
  trapped : Pin.Trapped g (ring3 a b) e
  pos : 0 < δ
  pre (t : ℝ) : h.gap (tx t (ray g 0 e t).1) ≤ -δ

lemma badRay_of_ancient [Sheet.RayAPI] [Lor.PathTheory] (hs : Setup g a b) (ha : 0 < a)
    (hv : h.Valid g) (hp : h.Periodic g P)
    (hc : h.Clamped g a b)
    (he : Ancient g a b s e) (hn : h.gap (tx s e.1) < 0) :
    ∃ δ e', BadRay g h a b δ e' := by
  obtain ⟨δ, hδ, hpre⟩ := hc _ (neg_pos.mpr hn)
  have hgap (t) (ht : t ≤ s) : h.gap (tx t (ray g s e t).1) ≤ -δ :=
    hpre _ _ (he.causal ht) (by rw [neg_neg])
  -- Translate to zero from deep in the past.
  obtain ⟨n, hn'⟩ := Ultra.exists_near (atBot (α := ℤ))
  let f : Hy Phase := pRay g s e (n • P)
  have far (t : ℝ) : Ev (t + n • P ≤ s) := by
    refine hn'.mem (s := {i | t + i • P ≤ s}) ?_
    obtain ⟨m, hm⟩ := exists_int_lt ((s-t)/P)
    filter_upwards [eventually_le_atBot m] with i hi
    rw [zsmul_eq_mul, ← le_sub_iff_add_le', ← le_div_iff₀ hp.pos]
    exact (Int.cast_le.mpr hi).trans hm.le
  have far0 : Ev (n • P ≤ s) := by simpa using (far 0)
  have km := ring3_compact a b
  obtain ⟨e', ⟨hstart, hu⟩, hf⟩ := (km.prod (isCompact_rad_eq 1)).exists_near (x := f)
    (far0.mono fun hi => ⟨(shell_mem_tx ..).mp (he _ hi).finish, (he _ hi).lives.rad_pRay⟩)
  have st (t : ℝ) (ht : Lives g 0 e' t) :
      (pRay g 0 e' t).1 ∈ ring3 a b ∧ h.gap (tx t (pRay g 0 e' t).1) ≤ -δ := by
    have hb : Ev ((pRay g 0 f t).1 ∈ ring3 a b ∧ h.gap (tx t (pRay g 0 f t).1) ≤ -δ) := by
      filter_upwards [far0, far t] with i hi hi'
      have hh := pRay_shift (n • P) g 0 f t
      rw [Sheet.regionShift_zsmul hp.metric, zero_add,
        (he _ hi).lives.p_comp (he _ hi').lives] at hh
      rw [hh]
      refine ⟨(shell_mem_tx ..).mp (he _ hi').finish, ?_⟩
      rw [← Sheet.shift_zsmul hp.sheet n]
      simp only [Sheet.shift_gap, Sheet.tx_translate]
      exact hgap _ hi'
    have ht' : Near (𝓝 (pRay g 0 e' t)) (pRay g 0 f t) :=
      ((Near.const 0).prodMk (hf.prodMk (.const t))).map_nhds (f := inputs (pRay g))
        (Sheet.RayAPI.cd ht).1.continuousAt
    have hm := ht'.fst.closed km.isClosed (hb.mono fun h => h.1)
    have hy : tx t (pRay g 0 e' t).1 ∈ shell a b := (shell_mem_tx ..).mpr hm
    have ht'' : Near (𝓝 (tx t (pRay g 0 e' t).1)) (tx t (pRay g 0 f t).1) :=
      ((Near.const t).prodMk ht'.fst).map_nhds (txCLE 3).continuous.continuousAt
    exact ⟨hm, (ht''.map_nhds (hv.radGraph_reg.cd_gap (mem_univ _)
      (rad_pos_iff.mp (shell_pos ha hy))).continuousAt).le (.const _) (hb.mono fun h => h.2)⟩
  have ho : IsOpen {z | Regular g z} :=
    isOpen_iff_mem_nhds.mpr fun _ hz => Regular.eventually hz
  have ht := Pin.Limits.trapped_of_stay km (fun z => hs.regular z) ho (fun _ => id)
    (e := e') hu hstart (fun t h => (st t h.lives).1)
  exact ⟨δ, e', ht, hδ, fun t => (st t (ht.goes t)).2⟩

lemma Sheet.Clamped.finitePast [RayAPI] [Lor.PathTheory] [ReachAPI]
    (hc : h.Clamped g a b) (hs : Setup g a b) (ha : 0 < a)
    (hv : h.Valid g) (hp : h.Periodic g P)
    (hn : ∀ δ e, ¬BadRay g h a b δ e) :
    h.FinitePast g a b := by
  refine Sheet.finitePast_of_ancient hs (fun s e he => ?_)
  by_contra! hh
  obtain ⟨δ, e', hb⟩ := badRay_of_ancient hs ha hv hp hc he hh
  exact hn δ e' hb

/-! ## Passing finite past through weak comparison -/

lemma BadRay.no_wedge {δ : ℝ} (he : BadRay g h a b δ e)
    {c : Corr} {T ε : ℝ} {w : Sheet.Weight} (hw : Sheet.Wedge g c h 1 w T ε) (s : ℝ) :
    ε * w s (angle (pRay g 0 e s).1) < h.drift c s (pRay g 0 e s) := by
  by_contra! hn
  obtain ⟨L, hL⟩ := hw.attracts hn _ (half_pos he.pos)
  let t := L + s
  have hh := hL t (by simp [t])
  rw [(he.trapped.goes s).p_comp (he.trapped.goes _)] at hh
  have hb : |h.gap (tx t (ray g 0 e t).1)| ≤ δ / 2 := by
    rw [Sheet.gap_tx, ← Real.norm_eq_abs]
    exact (norm_fst_le _).trans hh
  exact (half_lt_self he.pos).not_ge (neg_le_neg_iff.mp ((abs_le.mp hb).1.trans (he.pre t)))

end

section
namespace EdgePass

open Bichar Ultra
open scoped ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

variable {g : Hy Met} {g₀ : Met} {c : Hy Corr} {h : Hy Sheet} {h₀ : Sheet}
  {a b : ℝ} {τ : Hy ℝ} {U : Set (V 4)} {e : Hy Phase} {e₀ : Phase}

/-- Observation seam in the transfer of an edge. -/
structure Pane (a b : ℝ) (g : Hy Met) (c : Hy Corr) (h : Hy Sheet) (τ : Hy ℝ)
    (g₀ : Met) (h₀ : Sheet) (U : Set (V 4)) : Prop extends
    Sheet.TracksWindow g c h τ g₀ h₀ U where
  edge : h₀.Edge g₀ a b
  covers : shell a b ⊆ U
  pos : 0 < a

lemma follows_trapped {K : Set (V 3)}
    (hl : Lite uf (fun _ => shift τ g) g₀ U)
    (hk : IsCompact K) (hU : Pin.cage K ⊆ U)
    (he : Ev (Pin.Trapped g K e)) :
    ∃ e₀, Pin.Trapped g₀ K e₀ ∧
      Sheet.Follows (pRay g 0 e) τ (pRay g₀ 0 e₀) := by
  obtain ⟨e₀, h₀, hn⟩ := Pin.Limits.trapped_limit_impl (ei := pRay g 0 e τ)
    (gi := shift τ g) hk hU hl (he.mono fun h => h.shifted_impl _)
  refine ⟨e₀, h₀, fun t u hu =>
    (Pin.Limits.near_pRay hl ((h₀.stays t).mono hU) (.const _) hn hu).congr ?_⟩
  exact he.mono fun h => by rw [pRay_shift, zero_add, (h.goes _).p_comp (h.goes _)]

lemma follows_mark {p : Hy (ℝ → Phase)} {p₀ : ℝ → Phase}
    (hp : Sheet.Follows p τ p₀) (hn : ∀ t, (p₀ t).1 ≠ 0) :
    Sheet.Follows (Sheet.markDir p) τ (Sheet.markDir p₀) :=
  fun t _ hs => (hp _ _ hs).fst.map_nhds (contDiffAt_angle (k := 0) (hn t)).continuousAt

namespace Pane
open SmoothBranching.Extensions

variable (hw : Pane a b g c h τ g₀ h₀ U)
include hw

lemma gap {z : V 4} (hz : sp z ≠ 0) :
    TendsCAt 1 uf (fun _ => (h.shift τ).gap) h₀.gap z := by
  have hr : ContDiffAt ℝ 1 (fun z => rad (sp z)) z :=
    (contDiffAt_rad hz).comp z contDiff_sp.contDiffAt
  have hb : ContDiffAt ℝ 1 (fun z => (z 0, angle (sp z))) z :=
    ((contDiff_apply ℝ ℝ 0).contDiffAt).prodMk
      ((contDiffAt_angle hz).comp z contDiff_sp.contDiffAt)
  exact hr.tendsCAt.sub (hb.tendsCAt.andThen (hw.tracks.at_sphere _ (rad_angle _))).fst

/-- If the limiting phase lies on the seed edge, the corrected drift is tiny. -/
lemma drift {x : V 3} (he : Near (𝓝 (h₀.phase 0 x)) e)
    (hu : Ev (rad e.2 = 1)) :
    Near (𝓝 0) (h.drift c τ e) := by
  have hr := he.fst.map_nhds continuous_rad.continuousAt
  have hx := he.fst.map_nhds
    (contDiffAt_angle (k := 0) (hw.valid.phase_ne 0 x)).continuousAt
  have hd := hw.ordinary.near (rad_angle _) (.const 0) hx
  have hd' : Near (𝓝 (h₀.defect 0 (h₀.phase 0 x))) (h.defect (0 + τ) e) :=
    (hr.prodMk he.snd).sub hd
  simp only [hw.valid.defect_phase, zero_add] at hd'
  exact (hw.drift_iff _).mpr (hd'.congr (hu.mono fun h => by rw [normed_eq h]))

variable {δ : Hy ℝ} {T ε : ℝ}

lemma contact [Lor.PathTheory] (hb : Ev (BadRay g h a b δ e)) :
    ∃ x, Near (𝓝 (h₀.phase 0 x)) (pRay g 0 e τ) ∧
      Sheet.Follows (pRay g 0 e) τ (pRay g₀ 0 (h₀.phase 0 x)) ∧
      Near (𝓝 0) (h.drift c τ (pRay g 0 e τ)) := by
  obtain ⟨e₀, he, hf⟩ := follows_trapped hw.weak.toLite (ring3_compact a b) hw.covers
    (hb.mono fun h => h.trapped)
  have hn := hf.center
  rw [he.at_zero] at hn
  let x := angle e₀.1
  have hz : tx 0 e₀.1 ∈ shell a b := (shell_mem_tx ..).mpr he.here
  have hy := rad_pos_iff.mp (shell_pos hw.pos hz)
  have hx : e₀ = h₀.phase 0 x := by
    refine hw.edge.touch he.stays he.unit ?_
    refine ((hw.gap hy).near (u := tx 0 (pRay g 0 e τ).1) ?_).le (.const _) ?_
    · exact ((Near.const 0).prodMk hn.fst).map_nhds (txCLE 3).continuous.continuousAt
    · exact hb.mono fun h => by
        simp only [Sheet.shift_gap, Sheet.tx_translate, zero_add]
        exact (h.pre _).trans (neg_nonpos.mpr h.pos.le)
  rw [hx] at hn hf
  exact ⟨x, hn, hf, hw.drift hn (hb.mono fun h => (h.trapped.goes _).rad_pRay)⟩

lemma strict [Lor.PathTheory] (hε : 0 < ε) (hh : Ev (Sheet.Wedge g c h 1 1 T ε)) :
    Ev (∀ δ e, ¬BadRay g h a b δ e) := by
  refine ev_forall.mpr fun δ => ev_forall.mpr fun e => ev_not.mpr fun hb => ?_
  obtain ⟨_, -, -, hd⟩ := hw.contact hb
  refine hε.not_ge ((Near.const _).le hd ?_)
  filter_upwards [hb, hh] with i hb hh
  simpa using (hb.no_wedge hh τ).le

lemma pin [Lor.PathTheory] {p : Hy (ℝ → Phase)} {x : V 3}
    (hb : Ev (BadRay g h a b δ e)) (hε : 0 < ε)
    (hp : Near (𝓝 (h₀.phase 0 x)) (p τ))
    (hh : Ev (Sheet.Wedge g c h 1 (Sheet.pinWeight (Sheet.markDir p)) T ε)) :
    Near (𝓝 (h₀.phase 0 x)) (pRay g 0 e τ) ∧
      Sheet.Follows (pRay g 0 e) τ (pRay g₀ 0 (h₀.phase 0 x)) := by
  obtain ⟨y, hn, hf, hd⟩ := hw.contact hb
  have hw' := (Near.const ε).mul
    ((hn.fst.map_nhds (contDiffAt_angle (k := 0) (hw.valid.phase_ne 0 y)).continuousAt).dist
    (hp.fst.map_nhds (contDiffAt_angle (k := 0) (hw.valid.phase_ne 0 x)).continuousAt))
  have hz := hw'.le hd (by
    filter_upwards [hb, hh] with i hb hh
    exact (hb.no_wedge hh τ).le)
  have hz' : angle y = angle x := by
    rw [hw.valid.angle_phase, hw.valid.angle_phase] at hz
    by_contra ne
    exact (mul_pos hε (dist_pos.mpr ne)).not_ge hz
  rw [← hw.valid.canonical.phase 0 x, ← hz', hw.valid.canonical.phase]
  exact ⟨hn, hf⟩

/-- The contact pairing with a near-mark controls the gap sign. -/
lemma gap_nonneg {p : Hy Phase} {x : V 3}
    (hp : Near (𝓝 (h₀.phase 0 x)) p)
    (he : Near (𝓝 (h₀.phase 0 x)) e)
    (hz : Ev (h.gap (tx τ p.1) = 0))
    {C : ℝ} (hC : 0 < C) (hord : Ev (dist p.1 e.1 ≤ C * taut p (e-p))) :
    Ev (0 ≤ h.gap (tx τ e.1)) := by
  by_contra hn
  have hn' := ev_not.mpr hn
  have hd : Ev (0 < dist p.1 e.1) := by
    filter_upwards [hz, hn'] with i hz hn
    exact dist_pos.mpr (fun h => hn (by rw [← h, hz]))
  let r : Hy ℝ := (dist p.1 e.1)⁻¹
  obtain ⟨v, hv⟩ := exists_near_of_norm_le (x := r • (e.1-p.1)) (C := 1) (by
    filter_upwards [hd] with i hd
    change ‖(dist p.1 e.1)⁻¹ • _‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le),
      ← dist_eq_norm, dist_comm e.1, inv_mul_cancel₀ hd.ne'])
  have hy : Near (𝓝 (tx 0 v)) (r • (tx 0 e.1 - tx 0 p.1)) := by
    refine (((Near.const 0).prodMk hv).map_nhds
      (txCLE 3).continuous.continuousAt).congr (hd.mono fun _ => ?_)
    change tx 0 _ = _
    rw [← tx_sub, ← tx_smul, sub_self, mul_zero]
  have hp' : Near (𝓝 (h₀.pt 0 x)) (tx 0 p.1) :=
    ((Near.const 0).prodMk hp.fst).map_nhds (txCLE 3).continuous.continuousAt
  have he' : Near (𝓝 (h₀.pt 0 x)) (tx 0 e.1) :=
    ((Near.const 0).prodMk he.fst).map_nhds (txCLE 3).continuous.continuousAt
  have hc := hw.gap (z := h₀.pt 0 x) (by rw [Sheet.sp_pt]; exact hw.valid.phase_ne _ _)
  have hneg : fderiv ℝ h₀.gap (h₀.pt 0 x) (tx 0 v) ≤ 0 := by
    have ht : Near (𝓝 _) (r • ((h.shift τ).gap (tx 0 e.1) - (h.shift τ).gap (tx 0 p.1))) :=
      hc.tendsto_smul_sub hp'.tendsto he'.tendsto hy.tendsto
    refine ht.le (.const _) ?_
    filter_upwards [hz, hd, hn'] with i hz hd hn
    simp only [Sheet.shift_gap, Sheet.tx_translate, zero_add, hz, sub_zero, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hd.le) (le_of_not_ge hn)
  have hn0 : h₀.cov g₀ 0 x ⬝ᵥ tx 0 v ≤ 0 := by
    rw [hw.valid.conormal]
    exact mul_nonpos_of_nonneg_of_nonpos (hw.edge.face _ _).le hneg
  rw [dot_tx, mul_zero, zero_add, Sheet.cov, cov, sp_wav] at hn0
  have ht : Near (𝓝 ((h₀.phase 0 x).2 ⬝ᵥ v)) (p.2 ⬝ᵥ (r • (e.1-p.1))) :=
    hp.snd.tendsto.dotProduct hv.tendsto
  have hpos : 1 ≤ C * ((h₀.phase 0 x).2 ⬝ᵥ v) := by
    refine (Near.const 1).le ((Near.const C).mul ht) ?_
    filter_upwards [hd, hord] with i hd hord
    rw [dotProduct_smul, smul_eq_mul, mul_left_comm]
    exact (le_inv_mul_iff₀ hd).mpr (by rw [mul_one]; exact hord)
  exact zero_lt_one.not_ge (hpos.trans (mul_nonpos_of_nonneg_of_nonpos hC.le hn0))

end Pane

/-- Covering by seam windows. -/
lemma seam {L : ℝ} (hL : 0 < L) (t : Hy ℝ) :
    ∃ (i : Hy ℤ) (s : ℝ), Near (𝓝 s) (t - i * L) := by
  let i : Hy ℤ := ⌊t/L⌋
  have h : Ev (t - i * L ∈ Icc 0 L) := by
    filter_upwards with _
    refine ⟨sub_nonneg.mpr ((le_div_iff₀ hL).mp (Int.floor_le _)),
      sub_le_iff_le_add'.mpr ?_⟩
    simpa only [add_one_mul] using ((div_lt_iff₀ hL).mp (Int.lt_floor_add_one (t/L))).le
  obtain ⟨s, -, hs⟩ := isCompact_Icc.exists_near h
  exact ⟨i, s, hs⟩

structure Marking (a b : ℝ) (g : Hy Met) (c : Hy Corr) (h : Hy Sheet)
    (p : Hy (ℝ → Phase)) (K : Set (V 3)) (τ : Hy ℝ) : Prop where
  obs : ∃ g₀ h₀ U x, Pane a b g c h τ g₀ h₀ U ∧
    Near (𝓝 (h₀.phase 0 x)) (p τ) ∧ Pin.Trapped g₀ (interior K) (h₀.phase 0 x)

variable {K : Set (V 3)} {p : Hy (ℝ → Phase)} {L T ε : ℝ}

/-- Elimination of bad rays in the pinned (marked) wedge case.
First a bad ray would have to follow the mark, hence be trapped in
the specific pin zone. Then we compare it with the mark at zero,
using both the order property of pin dynamics and the gap test.
-/
lemma pinned [Lor.PathTheory] (hL : 0 < L)
    (hm : ∀ i : Hy ℤ, Marking a b g c h p K (i * L))
    (hz : Ev (h.gap (tx 0 (p 0).1) = 0))
    (ho : ∃ C : ℝ, 0 < C ∧ Ev (∀ e, Pin.Trapped g K e →
      dist (p 0).1 e.1 ≤ C * taut (p 0) (e - p 0)))
    (hε : 0 < ε)
    (hw : Ev (Sheet.Wedge g c h 1 (Sheet.pinWeight (Sheet.markDir p)) T ε)) :
    Ev (∀ δ e, ¬BadRay g h a b δ e) := by
  refine ev_forall.mpr fun δ => ev_forall.mpr fun e => ev_not.mpr fun hb => ?_
  have hk : Ev (∀ t, (pRay g 0 e t).1 ∈ K) := by
    refine ev_forall.mpr fun t => ?_
    obtain ⟨i, s, hs⟩ := seam hL t
    obtain ⟨g₀, h₀, U, x, hx, hp, ht⟩ := (hm i).obs
    have hn := (hx.pin hb hε hp hw).2 _ _ hs
    simp only [sub_add_cancel] at hn
    exact hn.fst.mem (mem_interior_iff_mem_nhds.mp (ht.pos_mem s))
  have ht : Ev (Pin.Trapped g K e) := by
    filter_upwards [hk, hb] with i hk hb
    exact ⟨hb.trapped.unit, fun _ => ⟨hb.trapped.goes _, fun u _ =>
      (Pin.cage_tx ..).mpr (hk u)⟩⟩
  have hm0 : Marking a b g c h p K 0 := by simpa using hm 0
  obtain ⟨g₀, h₀, U, x, hx, hp, -⟩ := hm0.obs
  have he := (hx.pin hb hε hp hw).1.congr (ht.mono fun ht => ht.at_zero)
  obtain ⟨C, hC, hord⟩ := ho
  have hgap := hx.gap_nonneg hp he hz hC (by
    filter_upwards [ht, hord] with i ht ho
    exact ho _ ht)
  have hn : Ev (¬0 ≤ h.gap (tx 0 e.1)) := hb.mono fun hb => by
    have hp := hb.pre 0
    rw [ray_self] at hp
    exact (hp.trans_lt (neg_neg_iff_pos.mpr hb.pos)).not_ge
  exact ev_not.mp hn hgap

end EdgePass
end

namespace Sheet

open Bichar Ultra
open scoped ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

/-! ## Aligning the source -/

variable {g : Met} {P : ℝ} {h : Sheet} {K : Set (V 3)} {e : Phase}

/-- The direction of a periodic ray on the sheet is a pole. -/
lemma NS.source_phase [RayAPI] {src sink : ℝ → V 3} (hn : h.NS g 1 src sink)
    (hv : h.Valid g) (hp : h.Periodic g P)
    (he : Pin.Root g P K e)
    (heq : e = h.phase 0 (angle e.1))
    (hne : angle e.1 ≠ sink 0) :
    h.phase 0 (src 0) = e := by
  let q := h.step g 0 (angle e.1)
  have hq (t : ℝ) : q t = angle (pRay g 0 e t).1 := by
    change angle (pRay g 0 (h.phase 0 _) t).1 = _
    rw [← heq]
  have h0 : q 0 = angle e.1 := (hq 0).trans (by rw [he.at_zero])
  have hqp : Function.Periodic q P := fun t => by
    rw [hq, hq, he.periodic_impl hp.metric]
  rcases hn.eq_or (q := q) hv hp abs_one (hv.raw.orbit_step ..) hqp with hq|hq
  · rw [← hq, h0]
    exact heq.symm
  · exact absurd (by rw [← h0, hq]) hne

/-- To be on the sheet it suffices to fall in its wedge once. -/
lemma Wedge.on_sheet {c : Corr} {w : Weight} {T ε : ℝ}
    (hw : Wedge g c h 1 w T ε) (hv : h.Valid g) (hp : h.Periodic g P)
    (he : Pin.Root g P K e)
    (hd : h.drift c 0 e ≤ ε * w 0 (angle e.1)) :
    e = h.phase 0 (angle e.1) := by
  apply (hv.defect_eq_zero _ _).mp
  refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun δ hδ => ?_)
  obtain ⟨L, hL⟩ := hw.attracts hd δ hδ
  obtain ⟨n, hn⟩ := exists_int_gt (L/P)
  have hb := hL (0 + n • P) (by
    rw [one_mul, add_sub_cancel_left, zsmul_eq_mul]
    exact ((div_lt_iff₀ hp.pos).mp hn).le)
  rw [(he.periodic_impl hp.metric).zsmul n 0, he.at_zero] at hb
  rw [zero_add, ← shift_zsmul hp.sheet n]
  exact hb

end Sheet

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry
