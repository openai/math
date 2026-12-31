module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Gauge.Step
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Gauge.Omega
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan.CapAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsQuot

/-!
# Through the closed diamond

For PRS VI.A.1–2. After obtaining standard coordinates
through each wing, transform and glue the conformal fields. The key
division step is the extension of the change of conformal scale through
the face. We use:

* positivity in the interior;
* smooth division by a defining function across the regular face, with
  positivity of the quotient seen on a radial derivative;
* at the tip, factorization of both scales through the standard cone
  quadratic (one by the Morse construction, the other by the cosine
  power series).

Canonical continuation, since the zero set of the standard scale has
empty interior. This germ argument respects convergence through the
boundary. Vacuum in the new gauge follows by conformal cap pullback;
the physical identification also ensures seam agreement.

Cf. PRS V.E.5 (restoring the prescribed diamond and scale); also
I.J.2. Our coordinates have been arranged to send scale zeros to
standard scale zeros (allowing the scales there to match through up
to a smooth positive multiplier, rather than requiring exact scale
matching in a neighborhood as in V.E.5). We now finish with the
exact rescaling of the conformal fields.

More precisely, in `Scene` let `I` denote the wing chart (from standard
to cap **unsigned** coordinates), and `gamma` the cap scale read via
that chart. The key lemma `Scene.good` says that `gamma` can be multiplied
by a positive scale factor, smooth through in the family sense, to
obtain `weight`, through the whole unsigned half diamond. The signed
construction uses this result via a possible time reversal. Spacelike
slicing is retained (`Roll.sliced`).

Each transformed wing gives a patch of conformal solution in the new
gauge (`patch`); at every regular point of the seam the two patches
agree as germs since the physical metrics have a common pullback germ
(`Scene.patch_thread`, `Scene.seam`). So glued fields are vacuum
at regular points. No need
for uniform seam agreement widths for joint convergence away from
the origin: near a seam point each field equals the corresponding
field of the patch (taking the wing on the point's side of the seam)
as a germ. Thus convergence of the two families, through the seam
for each, suffices (`stitch` in `Gauge.Omega`; `Scene.smooth` below).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Gauge.Binder

set_option autoImplicit false

noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open Cabinet CapWing Cartan _root_.Set _root_.Filter
open scoped Real _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

variable {X : Type} [TopologicalSpace X] {x : X}
  {b : Bool} {q : V 4}

/-! ## The canonical quotient -/

namespace Ratio

/-- Inverse of the quotient `γ / weight` continued through zeros. -/
def scale (γ : V 4 → ℝ) (q : V 4) : ℝ :=
  (limUnder (𝓝[{p | weight p ≠ 0}] q) (fun p => γ p / weight p))⁻¹

structure Good (γ : X → V 4 → ℝ) (x : X) (q : V 4) : Prop where
  through : Through (fun y => scale (γ y)) x q
  pos : 0 < scale (γ x) q
  eqn : ∀ᶠ z in 𝓝 (x,q), weight z.2 = scale (γ z.1) z.2 * γ z.1 z.2

lemma scale_eq {γ r : V 4 → ℝ} (hr : ContinuousAt r q)
    (he : ∀ᶠ p in 𝓝 q, γ p = r p * weight p) :
    scale γ q = (r q)⁻¹ := by
  have : (𝓝[{p | weight p ≠ 0}] q).NeBot :=
    frequently_iff_neBot.mp (weight_frequently q)
  unfold scale
  refine congrArg Inv.inv (Tendsto.limUnder_eq ?_)
  refine (hr.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [eventually_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds he] with p hp he
  exact ((div_eq_iff hp).mpr he).symm

variable {γ : X → V 4 → ℝ}

lemma fix {P : X × V 4 → Prop} (h : ∀ᶠ z in 𝓝 (x,q), P z) :
    ∀ᶠ p in 𝓝 q, P (x,p) :=
  (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually h

lemma good {r : X → V 4 → ℝ} (hr : Through r x q)
    (hp : 0 < r x q)
    (he : ∀ᶠ z in 𝓝 (x,q), γ z.1 z.2 = r z.1 z.2 * weight z.2) : Good γ x q := by
  have hne := hr.ten.eventually_ne hp.ne'
  have ht : Through (fun y p => (r y p)⁻¹) x q := by
    filter_upwards [hr, hne] with _ hr hn using hr.inv hn
  have eq : ∀ᶠ z in 𝓝 (x,q), scale (γ z.1) z.2 = (r z.1 z.2)⁻¹ := by
    filter_upwards [hr.eventually, eventually_eventually_nhds.mpr he]
      with z hz ez using scale_eq hz.cd.continuousAt (fix ez)
  refine ⟨ht.congr eq, eq.self_of_nhds.symm ▸ inv_pos.mpr hp, ?_⟩
  filter_upwards [eq, he, hne] with z e h hn
  rw [e, h, inv_mul_cancel_left₀ hn]

open Division

/-- Off the tip. -/
lemma regular (hg : Through γ x q)
    (he : ∀ᶠ z in 𝓝 (x,q), weight z.2 = 0 → γ z.1 z.2 = 0)
    (h : (0 < weight q ∧ 0 < γ x q) ∨
      (weight q = 0 ∧ ∃ v, fderiv ℝ weight q v < 0 ∧ fderiv ℝ (γ x) q v < 0)) :
    Good γ x q := by
  have hn : ∀ᶠ p in 𝓝 q, weight p = 0 → fderiv ℝ weight p ≠ 0 := by
    rcases h with ⟨hp, _⟩ | ⟨_, v, hv, _⟩
    · filter_upwards [weight_cd.continuous.continuousAt.eventually_ne hp.ne']
        with p h e using (h e).elim
    · have : fderiv ℝ weight q ≠ 0 := fun e => hv.ne (by rw [e]; rfl)
      filter_upwards [(weight_cd.contDiffAt.continuousAt_fderiv (by simp)).eventually_ne this]
        with _ h _ using h
  refine good (r := fun y => quot weight (γ y)) ?_ ?_
    (he.mono fun _ h => (quot_mul h).symm)
  · filter_upwards [hg, eventually_eventually_nhds.mpr he,
        continuous_snd.continuousAt.eventually hn] with z hz ez nz
    exact TendsCAt.quot
      ((weight_cd.of_le (by simp)).contDiffAt.tendsCAt)
      (hz.of_le (by simp)) le_rfl nz (by rw [← nhds_prod_eq]; exact ez) (fix ez)
  · rcases h with ⟨hp, hp'⟩ | ⟨heq, v, hv, hv'⟩
    · rw [← quot_mul (he.self_of_nhds)] at hp'
      exact pos_of_mul_pos_left hp' hp.le
    · rw [Division.fderiv_eq_smul_quot
        (weight_cd.of_le (by simp)).contDiffAt heq (hn.self_of_nhds heq)
        (hg.cd.differentiableAt (by simp)) (fix he)] at hv'
      by_contra! hn
      exact not_lt.mpr (mul_nonneg_of_nonpos_of_nonpos hv.le hn) hv'

end Ratio

/-! ## Transporting smooth fields -/

lemma pull4_cd : ContDiff ℝ ∞ (fun z : T4 4 × Mat 4 4 => pull4 z.1 z.2) := by
  have hf : ContDiff ℝ ∞ (fun z : T4 4 × Mat 4 4 => z.1) := contDiff_fst
  have hm : ContDiff ℝ ∞ (fun z : T4 4 × Mat 4 4 => z.2) := contDiff_snd
  simp only [pull4, eval4, contDiff_pi] at hf ⊢
  intro i j k l
  iterate 4 apply ContDiff.sum; intro _ _
  exact ((((hf _ _ _ _).mul (hm.matrix_elem _ _)).mul (hm.matrix_elem _ _)).mul
    (hm.matrix_elem _ _)).mul (hm.matrix_elem _ _)

lemma pull_through {c : X → Cap} {J : X → V 4 → V 4} {s : X → V 4 → ℝ}
    (j : Through J x q) (hs : Through s x q)
    (hg : Through (fun y => (c y).g) x (J x q))
    (hd : Through (fun y => (c y).d) x (J x q)) :
    Through (fun y => ((c y).pull (J y) (s y)).g) x q ∧
    Through (fun y => ((c y).pull (J y) (s y)).d) x q := by
  constructor
  · filter_upwards [hs, j.pull hg] with _ hs hg using (hs.pow _).smul hg
  · have hj : Through (fun y => jacmat (J y)) x q := by
      filter_upwards [j] with _ hj
      exact (hj.fderiv_right (by simp)).clm (matCL ..).symm.toContinuousLinearMap
    filter_upwards [hs, j.andThen hd, hj] with _ hs hd hj
    exact hs.smul ((hd.prodMk hj).post pull4_cd.contDiffAt)

/-! ## Construction -/

structure Scene (a : Car X) (r : Raw X) (L I : Charts X) (F : V 4 → V 4)
    (t : Thread X) : Prop where
  prepared : Prepared a r
  roll : Roll a L I F
  ready : t.Ready a r
  psi (b : Bool) (x : X) : t.psi b x = I b x ∘ F

section

variable (a : Car X) (I : Charts X)

/-- Unsigned scale from cap. -/
def gamma (b : Bool) (x : X) := (a.cap b x).c.Ω ∘ I b x

/-- Scale factor on a signed patch. -/
def scale (b : Bool) (x : X) := Ratio.scale (gamma a I b x) ∘ orient b

def patch (b : Bool) (x : X) : Cap :=
  (a.cap b x).c.pull (I b x ∘ orient b) (scale a I b x)

def solution (x : X) : Cap where
  Ω := weight
  g q := (patch a I (side q) x).g q
  d q := (patch a I (side q) x).d q

end

namespace Scene

variable {a : Car X} {r : Raw X} {L I : Charts X} {F : V 4 → V 4} {t : Thread X}
  (s : Scene a r L I F t)

include s

lemma tip_good (b : Bool) (x : X) : Ratio.Good (gamma a I b) x tip := by
  obtain ⟨h, hc, hp, he⟩ := s.roll.pointed.ratio b x
  rw [← s.roll.tip_to b x] at hc hp he
  obtain ⟨f, fc, fp, fe⟩ := weight_split
  have hi := s.roll.smooth b x _ tip_half
  let k y p := f p * h y (I b y p)
  have kp : 0 < k x tip := mul_pos fp hp
  have kc : Through k x tip := by
    filter_upwards [hi.andThen hc] with z hz
    exact fc.contDiffAt.tendsCAt.mul hz
  have kn := kc.ten.eventually_ne kp.ne'
  refine Ratio.good (r := fun y p => (k y p)⁻¹) ?_ (inv_pos.mpr kp) ?_
  · filter_upwards [kc, kn] with _ hk hn using hk.inv hn
  · filter_upwards [kn, hi.graph.eventually he, s.roll.right b x _ tip_half]
      with ⟨y,p⟩ hn e d
    change square (L b y (I b y p)) = _ at e
    change L b y _ = p at d
    rw [d] at e
    rw [eq_inv_mul_iff_mul_eq₀ hn, fe, e]
    exact mul_assoc ..

lemma good (b : Bool) (x : X) (hq : q ∈ half) : Ratio.Good (gamma a I b) x q := by
  by_cases ht : q = tip
  · exact ht.symm ▸ s.tip_good b x
  have hm := s.roll.area b x hq
  have hi := s.roll.smooth b x _ hq
  have hc := (s.prepared.ready.sweep b).scale x _ hm
  have hg : Through (gamma a I b) x q := hi.andThen hc
  rcases hq.2.1.lt_or_eq with h | h
  · have hp := weight_pos (q := q) (by
      change |q 0| + _ < π
      rwa [abs_of_nonneg hq.1])
    have hn := (s.prepared.sound b x).Ω_nonneg hm
    refine Ratio.regular hg ?_ (.inl ⟨hp, lt_of_le_of_ne' hn
      ((s.roll.fits b x hq).2.not.mp h.ne)⟩)
    filter_upwards [continuous_snd.continuousAt.eventually
      (weight_cd.continuous.continuousAt.eventually_ne hp.ne')] with _ hn e using (hn e).elim
  have hr : 0 < rad (sp q) := by
    refine (rad_nonneg _).lt_of_ne' fun e => ht ?_
    rw [e, add_zero] at h
    exact (tx_sp q).symm.trans (by rw [h, rad_eq_zero.mp e]; rfl)
  have hq0 : q 0 ∈ Ioo 0 π :=
    ⟨by linarith only [h, hq.2.2], by linarith only [h, hr]⟩
  refine Ratio.regular hg ?_ (.inr ⟨weight_zero h, _,
    weight_radial_neg ⟨hr, hq.2.2⟩, ?_⟩)
  · -- Near this point, every weight zero lies on the modeled face.
    have hr' := (continuous_rad.comp continuous_sp).continuousAt.eventually (gt_mem_nhds hq.2.2)
    have ht' := t_cd.continuous.continuousAt.eventually (isOpen_Ioo.mem_nhds hq0)
    filter_upwards [continuous_snd.continuousAt.eventually (hr'.and ht')]
      with ⟨y,p⟩ ⟨hp, hp0⟩ he
    have e := (weight_zero_iff (Ioo_subset_Icc_self hp0) hp.le).mp he
    exact (s.roll.fits b y (show p ∈ half from ⟨hp0.1.le, e.le, hp⟩)).2.mp e
  · -- Test with the radial direction.
    have hv : I b x q ≠ (a.cap b x).v := by
      rw [← s.roll.tip_to]
      exact fun e => ht ((s.roll.bijI b x).injOn hq tip_half e)
    rw [gamma, fderiv_comp q (hc.cd.differentiableAt (by simp))
      (hi.cd.differentiableAt (by simp)), ContinuousLinearMap.comp_apply]
    apply s.roll.sketch.radial b x _ ⟨hm, (s.roll.fits b x hq).2.mp h⟩ hv
    rw [s.roll.right_d b x hq, s.roll.right_eq b x hq]

lemma positive (x : X) (h : orient b q ∈ half) : 0 < scale a I b x q :=
  (s.good b x h).pos

omit s in
lemma orient_through (b : Bool) (x : X) (q : V 4) : Through (fun _ => orient b) x q :=
  .const (.of_forall fun _ => (orient_cd b).contDiffAt)

lemma smooth_scale (x : X) (h : orient b q ∈ half) : Through (scale a I b) x q :=
  (orient_through b x q).andThen (s.good b x h).through

lemma smooth_J (x : X) (h : orient b q ∈ half) :
    Through (fun y => I b y ∘ orient b) x q :=
  (orient_through b x q).andThen (s.roll.smooth b x _ h)

/-! ## Conformal fields on each wing -/

lemma weight_patch (x : X) (h : orient b q ∈ half) :
    (patch a I b x).Ω =ᶠ[𝓝 q] weight := by
  filter_upwards [(orient_cd b).continuous.continuousAt.eventually
      (Ratio.fix (s.good b x h).eqn)] with z hz
  exact hz.symm.trans (weight_orient ..)

lemma ne_O (x : X) (h : orient b q ∈ half) (hn : q ≠ 0) :
    I b x (orient b q) ≠ 0 :=
  s.roll.not_zero b x h ((orient_eq_iff b).not.mpr hn)

lemma patch_through (x : X) (h : orient b q ∈ half) (hn : q ≠ 0) :
    Through (fun y => (patch a I b y).g) x q ∧
    Through (fun y => (patch a I b y).d) x q :=
  pull_through (s.smooth_J x h) (s.smooth_scale x h)
    ((s.prepared.ready.sweep b).metric _ _ (s.roll.area b x h) (s.ne_O x h hn))
    ((s.prepared.ready.sweep b).divided _ _ (s.roll.area b x h) (s.ne_O x h hn))

lemma patch_physical (x : X) (h : orient b q ∈ half) :
    (patch a I b x).physical =ᶠ[𝓝 q]
      Coord.pullback (I b x ∘ orient b) (a.cap b x).c.physical :=
  Cap.pull_physical_eventually _ _
    ((s.smooth_scale x h).cd.continuousAt.eventually_ne (s.positive x h).ne')

omit s in
lemma vacuum_pull_germ [CurvatureAPI] {c : Cap} {J : V 4 → V 4} {f : V 4 → ℝ}
    (hc : ∀ᶠ p in 𝓝 (J q), c.Vacuum ∞ p)
    (hj : ∀ᶠ z in 𝓝 q, ContDiffAt ℝ ∞ J z)
    (hd : (jacmat J q).det ≠ 0)
    (hf : ∀ᶠ z in 𝓝 q, ContDiffAt ℝ ∞ f z)
    (hn : f q ≠ 0) (hs : Sliced ((c.pull J f).g q)) :
    ∀ᶠ z in 𝓝 q, (c.pull J f).Vacuum ∞ z := by
  have j := hj.self_of_nhds
  have h : ∀ᶠ z in 𝓝 q, Sliced ((c.pull J f).g z) → (c.pull J f).Vacuum ∞ z := by
    filter_upwards [j.continuousAt.eventually hc, hj, hf,
      (j.jacmat (r := ∞) (by simp)).continuousAt.matrix_det.eventually_ne hd,
      hf.self_of_nhds.continuousAt.eventually_ne hn] with z hc hj hf hd hn
    exact hc.pull (by decide) (hj.of_le (by simp)) hd hf hn
  exact ((h.self_of_nhds hs).sliced.and h).mono fun _ ⟨hs,hz⟩ => hz hs

lemma patch_vacuum [CurvatureAPI] (h : orient b q ∈ half)
    (hn : q ≠ 0 ∨ x ∈ r.regular) :
    ∀ᶠ z in 𝓝 q, (patch a I b x).Vacuum ∞ z := by
  have hv := s.prepared.vacuum (s.roll.area b x h) (hn.imp_left (s.ne_O x h))
  have d := (s.roll.smooth b x _ h).cd.differentiableAt (by simp)
  have hp := s.positive x h
  refine vacuum_pull_germ hv (s.smooth_J x h).slice ?_ (s.smooth_scale x h).slice hp.ne' ?_
  · rw [jacmat_comp d (orient_da b q), Matrix.det_mul]
    exact mul_ne_zero (s.roll.det b x _ h) (orient_det b q)
  · change Sliced (scale a I b x q ^ 2 • Coord.pullback _ _ q)
    rw [Coord.pullback_comp d (orient_da b q)]
    have hs := (s.roll.sliced b x h hv.self_of_nhds.sliced.self_of_nhds).1
    exact (orient_sliced b hs).smul (pow_pos hp 2)

/-! ## Physical identification -/

lemma patch_thread {p : V 4} (hp : orient b (F p) ∈ half)
    (hn : p ≠ 0 ∨ x ∈ r.regular) :
    Coord.pullback F (patch a I b x).physical =ᶠ[𝓝 p] t.g x := by
  have ch := s.roll.chart
  have ho : 0 ≤ orient b p 0 := ch.half.mp (by rwa [ch.orient])
  have hw : Coord.pullback (t.psi b x) (a.cap b x).c.physical =ᶠ[𝓝 (orient b p)]
      Coord.pullback (orient b) (t.g x) := by
    by_cases h : p = 0
    · rw [h, orient_origin]
      exact (s.ready.arrives b x (hn.resolve_left (not_not.mpr h))).pull.symm
    · exact ((s.ready.shows b x).pull _ ho ((orient_eq_iff b).not.mpr h)).symm
  have e : (I b x ∘ orient b) ∘ F = t.psi b x ∘ orient b := by
    rw [s.psi]; funext; simp only [Function.comp_apply, ch.orient]
  have h1 := pull_germ ch.smooth.continuous.continuousAt (s.patch_physical x hp)
  have h2 := pull_germ (orient_da b p).continuousAt hw
  rw [orient_pull_twice] at h2
  refine h1.trans (EventuallyEq.trans ?_ h2)
  filter_upwards [ch.smooth.continuous.continuousAt.eventually (s.smooth_J x hp).slice,
      (orient_da b p).continuousAt.eventually (s.ready.psiThrough b x _ ho).slice]
    with z hj hψ
  rw [← Coord.pullback_comp (hj.differentiableAt (by simp))
        (ch.smooth.differentiable (by simp) z),
    e, Coord.pullback_comp (hψ.differentiableAt (by simp)) (orient_da b z)]

end Scene

/-! ## Germ agreement -/

namespace Germ

variable {c c' : Cap}

lemma metric (e : CapEq q c c') : c.g =ᶠ[𝓝 q] c'.g :=
  e.mono fun _ h => h.1

lemma divided (e : CapEq q c c') : c.d =ᶠ[𝓝 q] c'.d :=
  e.mono fun _ h => h.2.2

lemma weight (e : CapEq q c c') : c.Ω =ᶠ[𝓝 q] c'.Ω :=
  e.mono fun _ h => h.2.1

lemma physical (e : CapEq q c c') : c.physical =ᶠ[𝓝 q] c'.physical :=
  Cap.physical_congr (metric e) (weight e)

lemma vacuum (e : CapEq q c c') (h : ∀ᶠ p in 𝓝 q, c'.Vacuum ∞ p) :
    ∀ᶠ p in 𝓝 q, c.Vacuum ∞ p := by
  filter_upwards [eventually_eventually_nhds.mpr e, h] with p e h
  exact h.congr (metric e) (weight e) (divided e)

/-- Recover all fields from the conformal factor and physical metric in a
vacuum cap. Both signs are used here; thus agreement will extend through
the boundary. -/
lemma agree (hc : ∀ᶠ p in 𝓝 q, c.Vacuum ∞ p) (hc' : ∀ᶠ p in 𝓝 q, c'.Vacuum ∞ p)
    (e : c.Ω =ᶠ[𝓝 q] c'.Ω) (ep : c.physical =ᶠ[𝓝 q] c'.physical) :
    CapEq q c c' := by
  have he : ∀ᶠ p in 𝓝 q, c.Ω p ≠ 0 → c.g p = c'.g p ∧ c.d p = c'.d p := by
    filter_upwards [e, ep.eventuallyEq_nhds, hc.self_of_nhds.divided, hc'.self_of_nhds.divided]
      with p e ep h h' hn
    refine ⟨?_, ?_⟩
    · apply smul_right_injective _ (pow_ne_zero 2 (inv_ne_zero hn))
      simpa only [Cap.physical, ← e] using ep.self_of_nhds
    · rw [h hn, h' (e ▸ hn), defect_congr ep, e]
  filter_upwards [hc, hc', e, eventually_eventually_nhds.mpr he] with p h h' e he
  have hf := (mem_closure_iff_frequently.mp h.dense.self_of_nhds).and_eventually he
  refine ⟨tendsto_nhds_unique_of_frequently_eq
      h.cd_g.continuousAt h'.cd_g.continuousAt (hf.mono fun _ hp => (hp.2 hp.1).1),
    e, tendsto_nhds_unique_of_frequently_eq
      h.cd_d.continuousAt h'.cd_d.continuousAt (hf.mono fun _ hp => (hp.2 hp.1).2)⟩

end Germ

lemma to_half (hq : q ∈ closedD) (hb : 0 ≤ orient b q 0) : orient b q ∈ half :=
  half_closed.mpr ⟨(orient_closed ..).mpr hq, hb⟩

lemma seam_open (hq : q ∈ closedD) (hz : q 0 = 0) : q ∈ openD := by
  change |q 0| + _ < π
  simpa [hz] using hq.2

namespace Scene

variable {a : Car X} {r : Raw X} {L I : Charts X} {F : V 4 → V 4} {t : Thread X}
  (s : Scene a r L I F t)
  [CurvatureAPI]

include s

lemma seam (hq : q ∈ closedD) (hn : q ≠ 0 ∨ x ∈ r.regular) (hz : q 0 = 0) :
    CapEq q (patch a I true x) (patch a I false x) := by
  have hu b : orient b q ∈ half :=
    to_half hq (by simp [orient, hz])
  refine Germ.agree (s.patch_vacuum (hu _) hn) (s.patch_vacuum (hu _) hn)
    ((s.weight_patch x (hu _)).trans (s.weight_patch x (hu _)).symm) ?_
  obtain ⟨p, _, rfl⟩ := s.roll.chart.bij.surjOn (seam_open hq hz)
  simp only [ne_eq, s.roll.chart.eq_zero_iff] at hn
  have e := (s.patch_thread (hu true) hn).trans (s.patch_thread (hu false) hn).symm
  rw [← s.roll.chart.map]
  exact eventually_map.mpr (e.mono fun z he => (SmoothBranching.pull_eq_iff (s.roll.chart.det z)).mp he)

lemma fields (hc : q 0 = 0 → q ∈ closedD) (hn : q ≠ 0 ∨ x ∈ r.regular)
    (hb : 0 ≤ orient b q 0) :
    (solution a I x).g =ᶠ[𝓝 q] (patch a I b x).g ∧
    (solution a I x).d =ᶠ[𝓝 q] (patch a I b x).d :=
  ⟨side_germ (g := fun b => (patch a I b x).g)
      (fun h => Germ.metric (s.seam (hc h) hn h)) hb,
   side_germ (g := fun b => (patch a I b x).d)
      (fun h => Germ.divided (s.seam (hc h) hn h)) hb⟩

lemma solution_eq (hb : orient b q ∈ half) (hn : q ≠ 0 ∨ x ∈ r.regular) :
    CapEq q (solution a I x) (patch a I b x) := by
  have hc := (orient_closed ..).mp (half_closed.mp hb).1
  have h := s.fields (fun _ => hc) hn hb.1
  exact h.1.and ((s.weight_patch x hb).symm.and h.2)

lemma vacuum (hc : q ∈ closedD) (hn : q ≠ 0 ∨ x ∈ r.regular) :
    ∀ᶠ z in 𝓝 q, (solution a I x).Vacuum ∞ z :=
  have hb := to_half hc (side_ok _)
  Germ.vacuum (s.solution_eq hb hn) (s.patch_vacuum hb hn)

lemma smooth (x : X) (hc : q ∈ closedD) (hn : q ≠ 0) :
    Through (fun y => (solution a I y).g) x q ∧
    Through (fun y => (solution a I y).d) x q := by
  have h : ∀ᶠ p in 𝓝 q, p 0 = 0 → p ∈ closedD := by
    by_cases h : q 0 = 0
    · filter_upwards [open_isOpen.mem_nhds (seam_open hc h)] with p hp _ using open_subset hp
    · filter_upwards [t_cd.continuous.continuousAt.eventually_ne h]
      with p hp h using (hp h).elim
  have h' : ∀ᶠ z in 𝓝 (x,q), (z.2 0 = 0 → z.2 ∈ closedD) ∧ z.2 ≠ 0 :=
    (show Tendsto Prod.snd (𝓝 (x,q)) (𝓝 q) from continuous_snd.continuousAt).eventually
      (h.and (eventually_ne_nhds hn))
  constructor
  · exact stitch (fun b hb => (s.patch_through x (to_half hc hb) hn).1)
      (h'.mono fun _ h _ hb => (s.fields h.1 (.inl h.2) hb).1)
  · exact stitch (fun b hb => (s.patch_through x (to_half hc hb) hn).2)
      (h'.mono fun _ h _ hb => (s.fields h.1 (.inl h.2) hb).2)

lemma physical (hp : orient b q ∈ half) (hn : q ≠ 0 ∨ x ∈ r.regular) :
    (solution a I x).physical =ᶠ[𝓝 q]
      Coord.pullback (I b x ∘ orient b) (a.cap b x).c.physical :=
  (Germ.physical (s.solution_eq hp hn)).trans (s.patch_physical x hp)

/-- Common static germs pass through the closed end. -/
lemma end_agree {y : X} (hp : orient b q ∈ half) (hn : q ≠ 0)
    (hx : I b x (orient b q) ∈ wedge a.R)
    (hi : I b x =ᶠ[𝓝 (orient b q)] I b y) :
    CapEq q (solution a I x) (solution a I y) := by
  have hc := (orient_closed ..).mp (half_closed.mp hp).1
  refine Germ.agree (s.vacuum hc (.inl hn)) (s.vacuum hc (.inl hn)) (.refl _ _) ?_
  have he (i : X) : (a.cap b i).c.physical =ᶠ[𝓝 (I b x (orient b q))]
      (Quiet.edge 1 a.R).physical :=
    ((s.prepared.sound b i).edge hx).mono fun _ h => phys_eq h.1 h.2
  refine (s.physical hp (.inl hn)).trans
    (EventuallyEq.trans ?_ (s.physical hp (.inl hn)).symm)
  refine (pull_germ (s.smooth_J x hp).cd.continuousAt ((he x).trans (he y).symm)).trans ?_
  filter_upwards [(hi.comp_tendsto (orient_da b q).continuousAt).eventuallyEq_nhds] with z e
  rw [Coord.pullback, Coord.pullback, e.jacmat_eq, e.self_of_nhds]

/-! ## Enclosure -/

lemma enclosure :
    Enclosure a.R r.regular t.g a.cap t.psi (solution a I) F I where
  scale _ := rfl
  vacuum _ _ := s.vacuum
  metric x _ hc hn := (s.smooth x hc hn).1
  divided x _ hc hn := (s.smooth x hc hn).2
  inverse x _ hc hn := by
    have hg := (s.smooth x hc hn).1
    have hd := (s.vacuum (x := x) hc (.inl hn)).self_of_nhds.sliced.self_of_nhds.det_ne
    filter_upwards [hg, hg.ten.matrix_det.eventually_ne hd] with z hg' hd'
    exact hg'.post (contDiffAt_matrix_inv hd')
  chart := s.roll.chart
  physical x p hn := by
    have hb := to_half (open_subset (s.roll.chart.mem p)) (side_ok _)
    have he := Germ.physical (s.solution_eq hb (hn.imp_left s.roll.chart.eq_zero_iff.not.mpr))
    exact ((pull_eq he.self_of_nhds).trans (s.patch_thread hb hn).self_of_nhds).symm
  bij := s.roll.bijI
  tip := s.roll.tip_to
  smooth := s.roll.smooth
  det := s.roll.det
  compatible b x p _ := congrFun (s.psi b x) p
  reverse b := ⟨_, s.roll.sketch.smooth b, fun x _ => s.roll.right_eq b x⟩
  conformal b x := by
    refine ⟨scale a I b x, fun q h hn => ?_⟩
    have hp : orient b (orient b q) ∈ half := by rwa [orient_twice]
    exact ⟨s.positive x hp, (s.smooth_scale x hp).cd,
      s.solution_eq hp (hn.imp_left (orient_eq_iff b).not.mpr)⟩
  tail := by
    obtain ⟨ε, hε, hu⟩ := s.roll.tail
    refine ⟨min ε π, lt_min hε Real.pi_pos, fun q hq hr b x => ?_⟩
    obtain ⟨hw, he, hi⟩ := hu q hq ((sub_le_sub_left (min_le_left ..) _).trans_lt hr) b x
    have hn : q ≠ 0 := by
      rintro rfl
      rw [sp_zero, rad_zero] at hr
      exact hr.not_ge (sub_nonneg.mpr (min_le_right ..))
    have hp : orient b (orient b q) ∈ half := by rwa [orient_twice]
    refine ⟨hw, he, fun y => ⟨hi y, s.end_agree hp ((orient_eq_iff b).not.mpr hn) ?_ ?_⟩⟩
    · rwa [orient_twice]
    · rw [orient_twice]; exact hi y

end Scene

public theorem makeAPI [CurvatureAPI] : BinderAPI where
  build _ ha hu ht he := ⟨_, _, _, Scene.enclosure ⟨ha, hu, ht, he⟩⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.G.Gauge.Binder.makeAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Gauge.Binder
