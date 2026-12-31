module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.HbSeam
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Spin.Transport
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIFT
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Observation along a ray

Fixed cell geometry and reader continuation. This doesn't require periodicity
or a pin. In particular the eikonal calculation is purely local, and allows
*forced* detuning.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology ContDiff FastInstances FastInstances.Normed

open scoped Matrix.Norms.Elementwise FastInstances.Elementwise
open scoped Snappy

open SmoothBranching.Extensions

open Bichar hiding Phase

variable {a : Address} {c : Cell} {p : ℝ} {g : Met} {s : End}

/-! ## Fixed cell -/

namespace Echo

variable (h : Function.Periodic g (tx p 0))
include h

lemma periods (j : ℤ) : shift (j * p) g = g := by
  have he : tx (j * p) (0 : V 3) = j • tx p 0 := by
    simpa only [smul_zero, Int.cast_smul_eq_zsmul] using tx_smul p (0 : V 3) j
  exact funext (show Function.Periodic g (tx (j * p) 0) from he.symm ▸ h.zsmul j)

variable (j : ℤ) (t : ℝ) (y : Bichar.Phase) (t' : ℝ)

lemma metric (x) : g (tx (t + j*p) x) = g (tx t x) := by
  rw [← shift_tx _ g, periods h]

lemma lives : Lives g (t + j*p) y (t' + j*p) ↔ Lives g t y t' := by
  rw [← lives_shift, periods h]

lemma ray : ray g (t + j*p) y (t' + j*p) = ray g t y t' := by
  rw [← ray_shift, periods h]

lemma pRay : pRay g (t + j*p) y (t' + j*p) = pRay g t y t' := by
  rw [← pRay_shift, periods h]

lemma moved : Spin.moved g (t + j*p) y (t' + j*p) = Spin.moved g t y t' := by
  rw [← Spin.moved_shift, periods h]

lemma seamFrame (c : Cell) (u) :
    c.seamFrame g (t + j*p) u = c.seamFrame g t u := by
  rw [Cell.seamFrame, metric h]; rfl

end Echo

lemma Cell.frame_pos (c : Cell) {u t} (h : Regular g (tx t (c.dir u).1)) :
    Spin.Pos (g (tx t (c.dir u).1)) (c.dir u).2 (c.seamFrame g t u) :=
  (Spin.std_pos h.sliced (c.axis_ne _)).rotate (Spin.norm_cis _)

lemma Cell.Valid.cd_pitch (hc : c.Valid p g) {u} (hu : ‖u‖ ≤ c.win.r) :
    ContDiffAt ℝ 4 c.pitch u :=
  let hd := hc.cd_dir (hc.outer hu)
  (tautB.contDiff.contDiffAt.comp u (hd.of_le (by decide))).clm_apply
    ((hd.fderiv_right (by decide)).clm_apply contDiffAt_const)

namespace Address

abbrev Params := ℝ × Wing

lemma scalar_u (a : Address) (s) : (a.u s).1.1 = a.x.2.1 := fst_wing ..

namespace Good

variable (ha : a.Good c p g s)
include ha

lemma bound_u : ‖a.u s‖ < c.win.r := (s.norm_embed a.x.2).trans_lt ha.bound

lemma seam :
    pRay g a.x.1 (a.direction c p g s) (a.i * p) = a.start c s :=
  ha.lives.p_back.trans (normed_eq (c.unit _))

lemma screen_pos [CurvatureAPI] :
    Spin.Pos (g (a.event c p g s)) (a.direction c p g s).2 (a.screen c p g s) :=
  (Spin.moved_pos ha.lives (c.frame_pos ha.lives.start.1)).rescale
    (inv_pos.mpr ha.lives.rad_pos)

variable (hc : c.Valid p g)
include hc

lemma inside : c.inside (a.start c s) :=
  hc.inside_dir ha.bound_u

lemma decode : c.decode p g s a.i a.x.1 (a.direction c p g s) = a := by
  unfold Cell.decode
  rw [ha.seam, show a.start c s = c.dir (a.u s) from rfl, hc.coords_dir (hc.outer ha.bound_u.le)]
  exact Address.ext rfl (Prod.ext rfl (s.project_embed _))

lemma cd_decode : ContDiffAt ℝ 1 (fun ty => (c.decode p g s a.i ty.1 ty.2).x)
    (a.x.1, a.direction c p g s) := by
  have hc' := (hc.cd_coords (ha.inside hc)).of_le (show (1 : ℕ∞ω) ≤ 5 by decide)
  rw [← ha.seam] at hc'
  have ht : ContDiffAt ℝ 1 (fun ty => (ty.1, ty.2, a.i * p))
      (a.x.1, a.direction c p g s) :=
    contDiffAt_fst.prodMk (contDiffAt_snd.prodMk contDiffAt_const)
  exact contDiffAt_fst.prodMk (s.project.contDiff.contDiffAt.comp _
    (cdComp (cdComp ht ha.lives.p_rev.p_cd1) hc' : _))

lemma cd_start : ContDiffAt ℝ 1 (fun x => (Address.mk a.i x).start c s) a.x :=
  ((hc.cd_dir (hc.outer ha.bound_u.le)).of_le (by decide)).comp a.x
    (s.embed.contDiff.contDiffAt.comp a.x contDiffAt_snd)

lemma cd_inputs : ContDiffAt ℝ 1
    (fun x => (a.i * p, (Address.mk a.i x).start c s, x.1)) a.x :=
  contDiffAt_const.prodMk ((ha.cd_start hc).prodMk contDiffAt_fst)

lemma cd_direction : ContDiffAt ℝ 1 (fun x => (Address.mk a.i x).direction c p g s) a.x :=
  (cdComp (ha.cd_inputs hc) ha.lives.p_cd1 : _)

lemma cd_event : ContDiffAt ℝ 1 (fun x => (Address.mk a.i x).event c p g s) a.x :=
  (cdComp (ha.cd_inputs hc) ha.lives.cd1_event : _)

lemma nearby : ∀ᶠ b in 𝓝 a, b.Good c p g s := by
  rw [eventually_iff]
  filter_upwards [(continuous_snd.norm.tendsto a.x).eventually (gt_mem_nhds ha.bound),
    (ha.cd_inputs hc).continuousAt.eventually ha.lives.eventually] with x hb hl
  exact ⟨hb, hl⟩

lemma within_near {U} (ho : IsOpen U) (hu : a.within c p g s U) :
    ∀ᶠ b in 𝓝 a, b.within c p g s U :=
  eventually_iff.mpr ((ha.cd_inputs hc).continuousAt.eventually (hu.eventually ho))

variable {D : ℝ} (hd : c.win.onClock s D a.x.2.1)
include hd

lemma load_pos : 0 < c.load p s D (a.u s) :=
  hc.load_pos ha.bound_u.le (by rwa [scalar_u])

lemma momentum_ne : a.momentum c p g s D ≠ 0 :=
  smul_ne_zero (ha.load_pos hc hd).ne' ha.lives.finish.2

lemma normed_loaded : normed (a.loaded c p g s D) = a.direction c p g s :=
  normed_rescale (ha.load_pos hc hd) _

lemma cd_loaded : ContDiffAt ℝ 1 (fun x => (Address.mk a.i x).loaded c p g s D) a.x := by
  have hr := cdComp (ha.cd_inputs hc) ha.lives.cd1
  have hu : ContDiffAt ℝ 1 (fun x => (Address.mk a.i x).u s) a.x :=
    s.embed.contDiff.contDiffAt.comp a.x contDiffAt_snd
  have hd' : ContDiffAt ℝ 1 (deriv (c.chart.clock s D)) (a.u s).1.1 := by
    rw [scalar_u]
    exact ((hc.chart.reg.cd_clock hd).fderiv_right (by decide)).clm_apply contDiffAt_const
  exact hr.fst.prodMk (((contDiffAt_const.mul (cdComp hu.fst.fst hd')).div
    (cdComp hu ((hc.cd_pitch ha.bound_u.le).of_le (by decide))) (hc.pitch_pos ha.bound_u.le).ne'
    ).smul hr.snd)

lemma pull (v) :
    cov g a.x.1 (a.loaded c p g s D) ⬝ᵥ fderiv ℝ (fun x =>
      (Address.mk a.i x).event c p g s) a.x v =
    fderiv ℝ (fun x => (Address.mk a.i x).value c p s D) a.x v := by
  let L := s.embed.comp (ContinuousLinearMap.snd ℝ ℝ Wing)
  have hd₀ : DifferentiableAt ℝ c.dir (L a.x) :=
    (hc.cd_dir (hc.outer ha.bound_u.le)).differentiableAt (by decide)
  have h := Lives.contact_comp (s := fun _ => a.i * p) (t := Prod.fst)
    (e := c.dir ∘ L) ha.lives (differentiableAt_const _)
    (ha.cd_start hc).differentiableAt_one differentiableAt_fst v
  rw [fderiv_const_apply, zero_apply, dot_tx_zero,
    fderiv_comp _ hd₀ L.differentiableAt, L.fderiv] at h
  change cov g a.x.1 (ray g (a.i*p) (a.start c s) a.x.1) ⬝ᵥ
      fderiv ℝ (fun x => (Address.mk a.i x).event c p g s) a.x v =
    taut (c.dir (s.embed a.x.2)) (fderiv ℝ c.dir (s.embed a.x.2) (s.embed v.2)) at h
  have hs : cov g a.x.1 (a.loaded c p g s D) =
      c.load p s D (a.u s) • cov g a.x.1 (ray g (a.i*p) (a.start c s) a.x.1) :=
    wav_smul _ _ (ha.load_pos hc hd).le
  rw [hs, smul_dotProduct, h, hc.pull_wing ha.bound.le, smul_eq_mul, ← mul_assoc]
  rw [show s.embed a.x.2 = a.u s from rfl, Cell.load, scalar_u,
    div_mul_cancel₀ _ (hc.pitch_pos ha.bound_u.le).ne']
  let R : Params →L[ℝ] ℝ := (ContinuousLinearMap.fst ..).comp (ContinuousLinearMap.snd ..)
  have hclk : DifferentiableAt ℝ (c.chart.clock s D) (R a.x) :=
    (hc.chart.reg.cd_clock hd).differentiableAt (by decide)
  have hval := ((hclk.hasDerivAt.hasFDerivAt.comp a.x R.hasFDerivAt).add_const (a.i:ℝ)).const_mul p
  change HasFDerivAt (fun x => (Address.mk a.i x).value c p s D) _ a.x at hval
  rw [hval.fderiv, mul_assoc, mul_comm _ v.2.1]
  rfl

end Good

lemma Valid.nearby (ha : a.Valid c p g s) (hc : c.Valid p g) :
    ∀ᶠ b in 𝓝 a, b.Valid c p g s := by
  filter_upwards [ha.good.nearby hc,
    (((continuous_signed s).comp continuous_x.snd.fst).tendsto a).eventually
      (lt_mem_nhds ha.sign)] with b hb h
  exact ⟨hb, h⟩

end Address

section

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

lemma inv_of_bij [CompleteSpace X] [CompleteSpace Y] {L : X →L[ℝ] Y}
    (h : Function.Bijective L) : L.IsInvertible :=
  ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr h.1)
    (LinearMap.range_eq_top.mpr h.2), rfl⟩

end

namespace Address

lemma Valid.visible_iff (ha : a.Valid c p g s) (hc : c.Valid p g) :
    a.Visible c p g s ↔ Function.Bijective (fderiv ℝ (fun x =>
      ((Address.mk a.i (a.x.1,x)).direction c p g s).1) a.x.2) := by
  let f := fun x => ((Address.mk a.i x).direction c p g s).1
  let L := fderiv ℝ f a.x
  have hf : DifferentiableAt ℝ f a.x := (ha.good.cd_direction hc).fst.differentiableAt_one
  have he : fderiv ℝ (fun x => (Address.mk a.i x).event c p g s) a.x =
      (txCLE 3).toContinuousLinearMap.comp ((ContinuousLinearMap.fst ..).prod L) :=
    ((txCLE 3).hasFDerivAt.comp a.x (hasFDerivAt_fst.prodMk hf.hasFDerivAt)).fderiv
  change _ ↔ Function.Bijective (fderiv ℝ (fun y => f (a.x.1, y)) a.x.2)
  rw [fderiv_slice2 hf]
  constructor
  · intro hv
    have hj := hv.jac
    rw [he] at hj
    refine ⟨fun x y h => congrArg Prod.snd (hj.1 (a₁ := (0,x)) (a₂ := (0,y))
      (congrArg (txCLE 3) (Prod.ext rfl h))), ?_⟩
    intro y
    obtain ⟨⟨t, x⟩, h⟩ := hj.2 (txCLE 3 (0,y))
    have h' : (t, L (t,x)) = (0,y) := (txCLE 3).injective h
    obtain ⟨rfl,hx⟩ := Prod.mk.inj h'
    exact ⟨x,hx⟩
  · intro h
    refine ⟨ha, ?_⟩
    rw [he]
    exact (txCLE 3).bijective.comp (invertible_triangular (inv_of_bij h)).bijective

lemma echo_direction (a : Address) (hp : Function.Periodic g (tx p 0)) (j) :
    (a.echo p j).direction c p g s = a.direction c p g s := by
  simp only [direction, echo, Int.cast_add, add_mul, Echo.pRay hp]
  rfl

lemma germ_direction {g' : Met} (hu : a.within c p g s {z | g =ᶠ[𝓝 z] g'}) :
    a.direction c p g' s = a.direction c p g s :=
  congrArg normed (through_germs hu).2

lemma germ_event {g' : Met} (hu : a.within c p g s {z | g =ᶠ[𝓝 z] g'}) :
    a.event c p g' s = a.event c p g s := by
  rw [event, germ_direction hu]; rfl

lemma properties [CurvatureAPI] (hc : c.Valid p g) (ha : a.Good c p g s) :
    a.Properties c p g s where
  start := ha.inside hc
  unit := ha.lives.rad_pRay
  regular := ha.lives.finish.1
  screen := ha.screen_pos
  eventually := ha.nearby hc
  cd_direction := ha.cd_direction hc
  cd_event := ha.cd_event hc
  seam_lives := ha.lives.p_rev
  seam := ha.seam
  decode := ha.decode hc
  cd_decode := ha.cd_decode hc
  momentum_ne := ha.momentum_ne hc
  normed_loaded := ha.normed_loaded hc
  pull := ha.pull hc
  cd_loaded := ha.cd_loaded hc
  time h := ⟨⟨ha.bound, ha.lives.p_iff.mp h⟩, (ha.lives.p_comp (ha.lives.p_iff.mp h)).symm⟩
  time_loaded hd h := by
    have ht := ha.lives.p_iff.mp h
    have hl := ha.load_pos hc hd
    refine ⟨(lives_rescale hl).mpr (ha.lives.changeStart ht), ?_⟩
    rw [loaded, loaded, ray_rescale hl, ha.lives.comp ht]
    rfl
  time_screen h := by
    rw [direction, pRay, Spin.moved_normed, screen, screen,
      Spin.moved_comp ha.lives (ha.lives.p_iff.mp h)]
    rfl
  echo hp j := by
    have he : (a.echo p j).Good c p g s := by
      refine ⟨ha.bound, ?_⟩
      simp only [echo, Int.cast_add, add_mul, Echo.lives hp]
      exact ha.lives
    refine ⟨he, a.echo_direction hp _, fun _ => ?_, ?_, fun hv => ?_⟩
    · simp only [loaded, echo, Int.cast_add, add_mul, Echo.ray hp]
      rfl
    · simp only [screen, echo, Int.cast_add, add_mul, Echo.moved hp, Echo.seamFrame hp]
      rfl
    · have hva : (a.echo p j).Valid c p g s := ⟨he, hv.valid.sign⟩
      rw [hva.visible_iff hc]
      change Function.Bijective (fderiv ℝ (fun x =>
        (((mk a.i (a.x.1,x)).echo p j).direction c p g s).1) a.x.2)
      simp only [echo_direction _ hp]
      exact (hv.valid.visible_iff hc).mp hv
  local_eq {g'} hu := by
    have hb : a.Good c p g' s := ⟨ha.bound, (through_germs hu).1.lives⟩
    refine ⟨hb, germ_direction hu, fun _ => congrArg (rescale _) (through_germs hu).2, ?_, ?_⟩
    · have hs : g (tx (a.i*p) (c.dir (a.u s)).1) = g' (tx (a.i*p) (c.dir (a.u s)).1) :=
        hu.start.self_of_nhds
      rw [screen, screen, Spin.moved_congr hu (fun _ hz => hz.symm),
        Cell.seamFrame, Cell.seamFrame, hs]
    · have he : (fun x => (mk a.i x).event c p g' s) =ᶠ[𝓝 a.x]
          (fun x => (mk a.i x).event c p g s) :=
        (eventually_iff.mp (ha.within_near hc isOpen_seam_germs hu)).mono fun _ => germ_event
      exact fun hv => ⟨⟨hb,hv.valid.sign⟩, by rw [he.fderiv_eq]; exact hv.jac⟩

end Address

/-! ## At a visible address -/

lemma Reader.pass_of_unique {b : Reader}
    (hv : ∀ x, dist x b.center ≤ b.r → (Address.mk b.i x).Valid c p g s)
    {x} (hn : dist x b.center < b.r) {z}
    (he : (Address.mk b.i x).event c p g s = z)
    (hj : (Address.mk b.i x).Visible c p g s)
    (hu : ∀ y, dist y b.center ≤ b.r → (Address.mk b.i y).event c p g s = z → y = x) :
    b.Pass c p g s z := by
  have h : dist (b.address c p g s z).x b.center ≤ b.r ∧
      (Address.mk b.i (b.address c p g s z).x).event c p g s = z := by
    apply Classical.epsilon_spec (p := fun y =>
      dist y b.center ≤ b.r ∧ (Address.mk b.i y).event c p g s = z)
    exact ⟨_, hn.le, he⟩
  obtain rfl := hu _ h.1 h.2
  exact ⟨hv, hn, he, hj, hu⟩

namespace Address

def observe (c : Cell) (p : ℝ) (g : Met) (s : End) (i : ℤ) (x : Params) :=
  (mk i x).event c p g s

namespace Visible

variable (ha : a.Visible c p g s) (hc : c.Valid p g)
include ha hc

lemma nearby : ∀ᶠ b in 𝓝 a, b.Visible c p g s := by
  rw [eventually_iff]
  filter_upwards [eventually_iff.mp (ha.valid.nearby hc),
    (ha.valid.good.cd_event hc).continuousAt_fderiv one_ne_zero
      (ContinuousLinearEquiv.isOpen.mem_nhds (inv_of_bij ha.jac))] with x hx hi
  exact ⟨hx, ContinuousLinearMap.IsInvertible.bijective hi⟩

lemma strict : ∃ L : Params ≃L[ℝ] V 4,
    HasStrictFDerivAt (observe c p g s a.i) (L : Params →L[ℝ] V 4) a.x := by
  obtain ⟨L,hL⟩ := inv_of_bij ha.jac
  exact ⟨L, by rw [hL]; exact (ha.valid.good.cd_event hc).hasStrictFDerivAt one_ne_zero⟩

lemma map : Filter.map (observe c p g s a.i) (𝓝 a.x) = 𝓝 (a.event c p g s) :=
  let ⟨_, hd⟩ := ha.strict hc
  hd.map_nhds_eq_of_equiv

lemma descend {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {f : V 4 → Z}
    (h : ContDiffAt ℝ 1 (f ∘ observe c p g s a.i) a.x) :
    ContDiffAt ℝ 1 f (a.event c p g s) := by
  obtain ⟨_, hd⟩ := ha.strict hc
  rw [← hd.localInverse_apply_image] at h
  have hh := h.comp (observe c p g s a.i a.x)
    ((ha.valid.good.cd_event hc).to_localInverse hd.hasFDerivAt one_ne_zero)
  exact hh.congr_of_eventuallyEq (hd.eventually_right_inverse.mono fun _ he => congrArg f he.symm)

lemma reader {U} (hu : a.within c p g s (interior U)) :
    ∃ b : Reader, b.Pass c p g s (a.event c p g s) ∧ b.within c p g s U ∧
      b.address c p g s (a.event c p g s) = a := by
  obtain ⟨L, hd⟩ := ha.strict hc
  obtain ⟨r, hr, h⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp
    ((eventually_iff.mp ((ha.valid.nearby hc).and
      (ha.valid.good.within_near hc isOpen_interior hu))).and hd.eventually_left_inverse)
  let b : Reader := ⟨a.i, a.x, r⟩
  have hn : dist a.x b.center < b.r := (dist_self _).trans_lt hr
  have hp : b.Pass c p g s (a.event c p g s) := by
    refine Reader.pass_of_unique (fun _ hx => (h hx).1.1) hn rfl ha (fun y hy he => ?_)
    exact (h hy).2.symm.trans ((congrArg _ he).trans hd.localInverse_apply_image)
  exact ⟨b, hp, fun _ hx => (h hx).1.2.mono interior_subset, (hp.invert rfl hn.le rfl).symm⟩

end Visible

namespace Reads

variable {D : ℝ} {v : V 4 → ℝ} (ha : a.Reads c p g s D v) (hc : c.Valid p g)
include ha hc

lemma nearby : ∀ᶠ b in 𝓝 a, b.Reads c p g s D v := by
  rw [eventually_iff]
  filter_upwards [eventually_iff.mp (ha.visible.nearby hc), ha.agree.eventually_nhds]
    with _ hv he using ⟨hv, he⟩

variable (hD : D ∈ Icc 0 c.win.bound)
include hD

lemma cd1 : ContDiffAt ℝ 1 v (a.event c p g s) := by
  have hd := hc.chart.reg.cd_clock (ha.visible.valid.onClock hD)
  have hd' := hd.of_le (show (1 : ℕ∞ω) ≤ 5 by decide)
  have hx : ContDiffAt ℝ 1 (fun x => p * (c.chart.clock s D x.2.1 + a.i)) a.x :=
    contDiffAt_const.mul ((hd'.comp a.x contDiffAt_snd.fst).add contDiffAt_const)
  exact ha.visible.descend hc (hx.congr_of_eventuallyEq ha.agree)

lemma D_eq : fderiv ℝ v (a.event c p g s) =
    dotProductB (cov g a.x.1 (a.loaded c p g s D)) := by
  have hb := ha.visible.valid.good
  have he : v ∘ (fun x => (Address.mk a.i x).event c p g s) =ᶠ[𝓝 a.x]
      (fun x => (Address.mk a.i x).value c p s D) := ha.agree
  apply ContinuousLinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ := ha.visible.jac.2 y
  conv_rhs =>
    rw [dotProductB_apply, hb.pull hc (ha.visible.valid.onClock hD), ← he.fderiv_eq,
      fderiv_comp a.x (ha.cd1 hc hD).differentiableAt_one (hb.cd_event hc).differentiableAt_one]
  rfl

lemma grad_eq : grad v (a.event c p g s) = cov g a.x.1 (a.loaded c p g s D) := by
  ext i
  rw [grad, pd, ha.D_eq hc hD, dotProductB_apply]
  simp

lemma optical : Optical g v (a.event c p g s) := by
  have hb := ha.visible.valid.good
  have hw := wav_spec hb.lives.finish.1.sliced
    (hb.momentum_ne hc (ha.visible.valid.onClock hD))
  rw [Optical, ha.grad_eq hc hD]
  exact ⟨hw.null, hw.neg⟩

lemma cd : ContDiffAt ℝ 2 v (a.event c p g s) := by
  have hb := ha.visible.valid.good
  have hd := ha.visible.valid.onClock hD
  have h : ContDiffAt ℝ 1 (fun x => cov g x.1 ((Address.mk a.i x).loaded c p g s D)) a.x :=
    (cdComp ((cdComp (hb.cd_event hc) (hb.lives.finish.1.cd.of_le (by decide))).prodMk
      (hb.cd_loaded hc hd).snd)
      (cd_wav hb.lives.finish.1.sliced (hb.momentum_ne hc hd)) : _)
  apply (contDiffAt_succ_iff_hasFDerivAt (n := 1)).mpr
  have h' := cdComp h (dotProductB (n := Fin 4)).contDiff.contDiffAt
  refine ⟨fderiv ℝ v, ?_, ha.visible.descend hc
    (h'.congr_of_eventuallyEq
      ((eventually_iff.mp (ha.nearby hc)).mono fun _ hx => hx.D_eq hc hD))⟩
  exact ⟨_, (ha.cd1 hc hD).eventually (by simp), fun _ hx => hx.differentiableAt_one.hasFDerivAt⟩

end Reads

lemma vision (hc : c.Valid p g) (ha : a.Visible c p g s) : a.Vision c p g s where
  eventually := ha.nearby hc
  map_event := by
    rw [← ha.map hc]
    exact Filter.ext fun _ => eventually_iff
  exists_reader := ha.reader hc
  equal h h' := by
    rw [← ha.map hc]
    exact eventually_map.mpr ((h.agree.and h'.agree).mono fun _ hy => hy.1.trans hy.2.symm)
  reads_near h := h.nearby hc
  grad hD h := h.grad_eq hc hD
  optical hD h := h.optical hc hD
  cd hD h := h.cd hc hD

end Address

/-! ## Reader continuation

Lift `event` by adjoining the parameter. This gives filter surjectivity at a
visible address. For reader persistence we also need uniqueness of preimage;
this uses compactness of the search ball as well as local invertibility.
-/

variable {b : Reader} {z : V 4}
variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ι} {e : E}
    {C : ι → E → Cell} {C₀ : E → Cell}
    {G : ι → E → Met} {G₀ : E → Met}

namespace Reader

open Address

def disk (b : Reader) := Metric.closedBall b.center b.r

lemma compact (b : Reader) : IsCompact b.disk := isCompact_closedBall ..

def watch (b : Reader) (c : E → Cell) (p : ℝ) (g : E → Met) (s : End)
    (y : E × Params) :=
  observe (c y.1) p (g y.1) s b.i y.2

def lift (b : Reader) (c : E → Cell) (p : ℝ) (g : E → Met) (s : End)
    (y : E × Params) :=
  (y.1, b.watch c p g s y)

structure Slides (b : Reader) (s : End) (n : ℕ∞ω) (l : Filter ι)
    (C : ι → E → Cell) (C₀ : E → Cell)
    (p : ℝ) (G : ι → E → Met) (G₀ : E → Met) (e : E) (z : V 4) :
    Prop where
  one : 1 ≤ n
  pass : b.Pass (C₀ e) p (G₀ e) s z
  event : ∀ x ∈ b.disk,
    TendsCAt n l (fun i => b.watch (C i) p (G i) s) (b.watch C₀ p G₀ s) (e,x)
  valid : ∀ᶠ y in l ×ˢ 𝓝 e, ∀ x ∈ b.disk,
    (Address.mk b.i x).Valid (C y.1 y.2) p (G y.1 y.2) s
  valid₀ : ∀ᶠ y in 𝓝 e, ∀ x ∈ b.disk, (Address.mk b.i x).Valid (C₀ y) p (G₀ y) s

lemma eventually_jac {n : ℕ∞ω} {F : ι → E × Params → V 4} {F₀ : E × Params → V 4}
    {x : Params} (h : TendsCAt n l F F₀ (e,x)) (hn : 1 ≤ n)
    (hj : Function.Bijective (fderiv ℝ (fun u => F₀ (e,u)) x)) :
    ∀ᶠ y in l ×ˢ 𝓝 (e,x), Function.Bijective (fderiv ℝ (fun u => F y.1 (y.2.1,u)) y.2.2) :=
  (((h.fderiv2 (show 0 + 1 ≤ n by rwa [zero_add])).tendsto).eventually
    (ContinuousLinearEquiv.isOpen.eventually_mem (inv_of_bij hj))).mono
      fun _ => ContinuousLinearMap.IsInvertible.bijective

namespace Slides

variable {n : ℕ∞ω} (h : b.Slides s n l C C₀ p G G₀ e z)
include h
local notation "x₀" => Address.x (address b (C₀ e) p (G₀ e) s z)

lemma base : b.Slides s n (pure ()) (fun _ => C₀) C₀ p (fun _ => G₀) G₀ e z :=
  ⟨h.one, h.pass, fun x hx => (h.event x hx).contDiffAt.tendsCAt,
    tendsto_snd.eventually h.valid₀, h.valid₀⟩

lemma lifted : TendsCAt n l (fun i => b.lift (C i) p (G i) s) (b.lift C₀ p G₀ s) (e,x₀) :=
  tendsCAt_fst.prodMk (h.event _ h.pass.near.le)

lemma center : b.lift C₀ p G₀ s (e,x₀) = (e,z) :=
  Prod.ext rfl h.pass.event

lemma jac : (fderiv ℝ (b.lift C₀ p G₀ s) (e,x₀)).IsInvertible := by
  have hd := ((h.event _ h.pass.near.le).contDiffAt.of_le h.one).differentiableAt_one
  unfold lift
  rw [differentiableAt_fst.fderiv_prodMk hd, fderiv_fst]
  apply invertible_triangular
  rw [← fderiv_slice2 hd]
  exact inv_of_bij h.pass.visible.jac

lemma unique : ∀ᶠ y in l ×ˢ 𝓝 (e,x₀), ∀ x ∈ b.disk,
    b.watch (C y.1) p (G y.1) s (y.2.1,x) = b.watch (C y.1) p (G y.1) s y.2 → x = y.2.2 := by
  let L := l ×ˢ 𝓝 (e,x₀)
  refine b.compact.eventually_all fun x hx => ?_
  have hy : Tendsto Prod.fst (L ×ˢ 𝓝 x) L := tendsto_fst
  have hi := tendsto_fst.comp hy
  have hu := tendsto_snd.comp hy
  have hv := hu.fst_nhds.prodMk_nhds tendsto_snd
  by_cases he : b.watch C₀ p G₀ s (e,x) = b.watch C₀ p G₀ s (e,x₀)
  · obtain rfl := h.pass.unique _ hx (he.trans h.pass.event)
    obtain ⟨S,hS,hinj⟩ := h.lifted.eventually_injOn h.one h.jac
    filter_upwards [hi.eventually hinj, hu hS, hv hS] with _ hj hu hv eq
    exact congrArg Prod.snd (hj hv hu (Prod.ext rfl eq))
  · have t := ((h.event _ hx).tendsto.comp (hi.prodMk hv)).prodMk_nhds
      ((h.event _ h.pass.near.le).tendsto.comp hy)
    exact (t.eventually ((isOpen_ne_fun continuous_fst continuous_snd).eventually_mem he)).mono
      fun _ hn eq => (hn eq).elim

lemma pass_left : ∀ᶠ y in l ×ˢ 𝓝 (e,x₀),
    let c := C y.1 y.2.1
    let g := G y.1 y.2.1
    let z := b.watch (C y.1) p (G y.1) s y.2
    b.Pass c p g s z ∧ y.2.2 = (b.address c p g s z).x := by
  have t : Tendsto Prod.snd (l ×ˢ 𝓝 (e,x₀)) (𝓝 (e,x₀)) := tendsto_snd
  filter_upwards [h.unique, (tendsto_fst.prodMk t.fst_nhds).eventually h.valid,
    (t.snd_nhds.dist tendsto_const_nhds).eventually (gt_mem_nhds h.pass.near),
    eventually_jac (h.event _ h.pass.near.le) h.one h.pass.visible.jac]
    with y hu hv hn hj
  have hp := Reader.pass_of_unique hv hn rfl ⟨hv _ hn.le,hj⟩ hu
  exact ⟨hp, hp.unique _ hn.le rfl⟩

variable [CompleteSpace E]

lemma eventually :
    ∀ᶠ y in l ×ˢ 𝓝 (e,z), b.Pass (C y.1 y.2.1) p (G y.1 y.2.1) s y.2.2 := by
  rw [← h.center, ← h.lifted.map_eq h.one h.jac, eventually_map]
  exact h.pass_left.mono fun _ hy => hy.1

lemma eventually₀ :
    ∀ᶠ y in 𝓝 (e,z), b.Pass (C₀ y.1) p (G₀ y.1) s y.2 :=
  (tendsto_const_pure.prodMk tendsto_id).eventually h.base.eventually

lemma tends : TendsCAt n l
    (fun i y => (b.address (C i y.1) p (G i y.1) s y.2).x)
    (fun y => (b.address (C₀ y.1) p (G₀ y.1) s y.2).x) (e,z) := by
  let inv (c : E → Cell) (g : E → Met) (y : E × V 4) :=
    (y.1, (b.address (c y.1) p (g y.1) s y.2).x)
  suffices TendsCAt n l (fun i => inv (C i) (G i)) (inv C₀ G₀) (e,z) from this.snd
  rw [← h.center]
  exact h.lifted.inverse h.one h.jac (h.pass_left.mono fun _ hy => Prod.ext rfl hy.2.symm)
    (((tendsto_const_pure.prodMk tendsto_id).eventually h.base.pass_left).mono
      fun _ hy => Prod.ext rfl hy.2.symm)

end Slides

lemma germ [CurvatureAPI] (hc : c.Valid p g) (hb : b.Pass c p g s z)
    {g' : Met} (hu : b.within c p g s {z | g =ᶠ[𝓝 z] g'}) :
    b.Pass c p g' s z ∧ b.address c p g' s z = b.address c p g s z := by
  have h := hu _ hb.near.le
  have he := (germ_event h).trans hb.event
  have hb' : b.Pass c p g' s z := by
    refine pass_of_unique (fun x hx => ?_) hb.near he
      (((properties hc hb.visible.valid.good).local_eq h).2.2.2.2 hb.visible)
      (fun x hx eq => hb.unique x hx ((germ_event (hu x hx)).symm.trans eq))
    have hv := hb.valid x hx
    exact ⟨((properties hc hv.good).local_eq (hu x hx)).1,hv.sign⟩
  exact ⟨hb', (hb'.invert rfl hb.near.le he).symm⟩

lemma properties [CurvatureAPI] (hc : c.Valid p g) (hb : b.Pass c p g s z) :
    b.Properties c p g s z := by
  have h : b.Slides s 1 (pure ()) (fun _ _ => c) (fun _ => c)
      p (fun _ _ => g) (fun _ => g) (0 : ℝ) z :=
    ⟨le_rfl, hb, fun x hx => ((hb.valid x hx).good.cd_event hc).tendsCAt.snd',
      .of_forall fun _ => hb.valid, .of_forall fun _ => hb.valid⟩
  have t : ContDiffAt ℝ 1 (fun y => ((0 : ℝ), y)) z :=
    contDiffAt_const.prodMk contDiffAt_id
  have hp : ∀ᶠ y in 𝓝 z, b.Pass c p g s y := t.continuousAt.eventually h.eventually₀
  refine ⟨hp, (cdComp t h.tends.contDiffAt : _), fun D => ⟨hb.visible, ?_⟩,
    fun hu => ⟨(germ hc hb hu).1, fun x hx => (through_germs (hu x hx)).1,
      hp.mono fun _ hy => (germ hc hy hu).2⟩⟩
  have he := hb.event
  rw [← he] at hp
  filter_upwards [Metric.isOpen_ball.eventually_mem hb.near,
    (hb.visible.valid.good.cd_event hc).continuousAt.eventually hp] with x hx hj
  rw [phase, ← hj.invert (a := Address.mk b.i x) rfl (le_of_lt hx) rfl]
  rfl

end Reader

lemma Cell.info [CurvatureAPI] (hc : c.Valid p g) : c.Info p g :=
  ⟨c.unit, fun _ => (c.valid_dir _).pos, c.axis_ne,
    hc.coords_dir, hc.inside_dir, hc.dir_coords, hc.isOpen_inside, inside_normed,
    fun _ => c.coords_normed _, hc.cd_dir, hc.cd_coords, hc.lives_dir, c.frame_pos,
    hc.pitch_pos, hc.load_pos, hc.pull_wing, hc.seam, hc.coords_seam, hc.freq,
    hc.chart.preimage, Address.properties hc, fun hv => hv.nearby hc,
    Address.vision hc, fun hv => hv.visible_iff hc, Reader.properties hc⟩

/-! ## Plot regularity -/

lemma Cell.as_pilot (c : Cell) (u) : c.dir u = Seam.pilot c.face (c.chart.ray u) := rfl

lemma Cell.as_cut (c : Cell) (y) :
    c.coords y = c.chart.coords ((Seam.cut c.face).chart y) := rfl

variable {m : ℕ}

lemma boxConvergence {C : ι → Cell} (h : TendsBox m l C c) (hc : c.Valid p g) :
    BoxConvergence m l C c := by
  have t {y} (hy : c.inside y) :
      TendsCAt m l (fun i => (C i).coords) c.coords y := by
    have hs := (Seam.sheet (n := m) (Cell.inside_iff.mp hy).1).chart
    refine (hs.tendsCAt.andThen (h.coords _ hy.2.1)).congr ?_ (.of_forall fun _ => rfl)
    filter_upwards [tendsto_fst.eventually h.fixed] with z hz
    rw [Cell.as_cut, hz.2]
  refine ⟨fun {u} hu => ?_, t, fun {y} hy => ?_⟩
  · refine ((h.ray _ hu).post (Seam.cd_pilot c.face _)).congr ?_ (.of_forall fun _ => rfl)
    filter_upwards [tendsto_fst.eventually h.fixed] with z hz
    rw [Cell.as_pilot, hz.2]
  · filter_upwards [tendsto_fst.eventually h.fixed,
      tendsto_snd.eventually (hc.isOpen_inside.eventually_mem hy),
      (t hy).tendsto.norm.eventually (gt_mem_nhds hy.2.2)] with z hz hy hn
    rw [Cell.inside, Cell.cut, hz.1, hz.2]
    exact ⟨hy.1,hy.2.1,hn⟩

lemma cellVar (h : TendsCellAt m l C C₀ e) : CellPlot m l C C₀ e := by
  constructor
  · intro u hu
    refine ((h.chart.ray _ hu).post (Seam.cd_pilot (C₀ e).face _)).congr ?_ ?_
    · filter_upwards [(tendsto_fst.prodMk tendsto_snd.fst_nhds).eventually h.eventually_fixed]
        with z hz
      rw [Cell.as_pilot, hz.2]
    · filter_upwards [(continuous_fst.tendsto _).eventually h.fixed] with z hz
      rw [Cell.as_pilot, hz.2]
  · intro y hy
    have hs := (Seam.sheet (n := m) (Cell.inside_iff.mp hy).1).chart
    have ht := h.chart.coords _ hy.2.1
    refine ((tendsCAt_fst.prodMk (tendsCAt_snd.post hs)).andThen ht).congr ?_ ?_
    · filter_upwards [(tendsto_fst.prodMk tendsto_snd.fst_nhds).eventually h.eventually_fixed]
        with z hz
      rw [Cell.as_cut, hz.2]
    · filter_upwards [(continuous_fst.tendsto _).eventually h.fixed] with z hz
      rw [Cell.as_cut, hz.2]

lemma frameVar (h : TendsCellAt m l C C₀ e)
    {t u} (hu : ‖u‖ ≤ (C₀ e).win.outer)
    (hg : PlotAt m l G G₀ (e,tx t ((C₀ e).dir u).1)) :
    TendsCAt m l (fun i y => (C i y.1).seamFrame (G i y.1) t y.2)
      (fun y => (C₀ y.1).seamFrame (G₀ y.1) t y.2) (e,u) := by
  have hd := (cellVar h).dir hu
  have ht := ((tendsCAt_fixed (c := t)).prodMk hd.fst).post (txCLE 3).contDiff.contDiffAt
  have hs := (((tendsCAt_fst.prodMk ht).andThen hg.tends).prodMk hd.snd).post
    (Spin.contDiffAt_std hg.regular.self_of_nhds.sliced ((C₀ e).axis_ne u))
  have hz := (h.chart.gauge _ hu).post Spin.contDiff_cis.contDiffAt
  refine ((hs.prodMk hz).post Spin.contDiff_rot.contDiffAt).congr ?_ ?_
  · filter_upwards [(tendsto_fst.prodMk tendsto_snd.fst_nhds).eventually h.eventually_fixed]
      with y hy
    rw [Cell.seamFrame, hy.2]
    rfl
  · filter_upwards [(continuous_fst.tendsto _).eventually h.fixed] with y hy
    rw [Cell.seamFrame, hy.2]
    rfl

variable [CompleteSpace E] {U : Set (V 4)}

namespace Address

/-- One side of a plot: persistence of open conditions. -/
private lemma persist (ha : a.Good (C₀ e) p (G₀ e) s)
    (hu : a.within (C₀ e) p (G₀ e) s (interior U))
    (reg : ∀ z ∈ U, PlotAt 2 l G G₀ (e,z))
    (fixed : ∀ᶠ y in l ×ˢ 𝓝 e, (C y.1 y.2).win = (C₀ e).win)
    (start : Tendsto (fun y => (mk a.i y.2.2).start (C y.1 y.2.1) s)
      (l ×ˢ 𝓝 (e,a.x)) (𝓝 (a.start (C₀ e) s)))
    (event : TendsCAt 1 l
      (fun i z => (mk a.i z.2).event (C i z.1) p (G i z.1) s)
      (fun z => (mk a.i z.2).event (C₀ z.1) p (G₀ z.1) s) (e,a.x)) :
    (∀ᶠ y in l ×ˢ 𝓝 (e, a),
       y.2.2.Good (C y.1 y.2.1) p (G y.1 y.2.1) s ∧
       y.2.2.within (C y.1 y.2.1) p (G y.1 y.2.1) s U) ∧
    (a.Valid (C₀ e) p (G₀ e) s →
      ∀ᶠ y in l ×ˢ 𝓝 (e, a), y.2.2.Valid (C y.1 y.2.1) p (G y.1 y.2.1) s) ∧
    (a.Visible (C₀ e) p (G₀ e) s →
      ∀ᶠ y in l ×ˢ 𝓝 (e, a), y.2.2.Visible (C y.1 y.2.1) p (G y.1 y.2.1) s) := by
  have t : Tendsto Prod.snd (l ×ˢ 𝓝 (e,a)) (𝓝 (e,a)) := tendsto_snd
  have te := t.fst_nhds
  obtain ⟨ti,tx⟩ := tendsto_iff.mp t.snd_nhds
  have t' := tendsto_fst.prodMk (te.prodMk_nhds tx)
  dsimp only at ti
  have hg : ∀ᶠ y in l ×ˢ 𝓝 (e, a),
      y.2.2.Good (C y.1 y.2.1) p (G y.1 y.2.1) s ∧
      y.2.2.within (C y.1 y.2.1) p (G y.1 y.2.1) s U := by
    have hu' := hu.eventually_param isOpen_interior
      (fun r hr => reg _ (interior_subset (hu.mem r hr)))
    filter_upwards [(tendsto_fst.prodMk (te.prodMk_nhds
      (tendsto_const_nhds.prodMk_nhds ((start.comp t').prodMk_nhds tx.fst_nhds)))).eventually hu',
      (tendsto_fst.prodMk te).eventually fixed, ti,
      tx.snd_nhds.norm.eventually (gt_mem_nhds ha.bound)] with y hu hf hi hb
    rw [← hi] at hu
    exact ⟨⟨by rw [hf]; exact hb, hu.lives⟩,hu.mono interior_subset⟩
  have hv (ha : a.Valid (C₀ e) p (G₀ e) s) :
      ∀ᶠ y in l ×ˢ 𝓝 (e, a), y.2.2.Valid (C y.1 y.2.1) p (G y.1 y.2.1) s := by
    filter_upwards [hg, (((continuous_signed s).tendsto _).comp
      tx.snd_nhds.fst_nhds).eventually (lt_mem_nhds ha.sign)]
      with y hg hs using ⟨hg.1, hs⟩
  refine ⟨hg,hv,fun ha => ?_⟩
  filter_upwards [hv ha.valid, ti, t'.eventually (Reader.eventually_jac event le_rfl ha.jac)]
    with y hv hi hj using ⟨hv, by rw [hi]; exact hj⟩

lemma variation (h : TendsCellAt m l C C₀ e) (hm : 1 ≤ m)
    (hc : (C₀ e).Valid p (G₀ e))
    (reg : ∀ z ∈ U, PlotAt (m+2) l G G₀ (e,z))
    (ha : a.Good (C₀ e) p (G₀ e) s) (hu : a.within (C₀ e) p (G₀ e) s (interior U)) :
    a.Plot s m l C C₀ p G G₀ e U := by
  have hn : 1 ≤ (m : ℕ∞ω) := by exact_mod_cast hm
  have hf : (m : ℕ∞ω) ≠ ω := by simp
  have hx : TendsCAt m l (fun _ y => s.embed y.2.2) (fun y => s.embed y.2.2) (e,a.x) :=
    tendsCAt_snd.snd.post s.embed.contDiff.contDiffAt
  have hb := hc.outer ha.bound_u.le
  have hs := (tendsCAt_fst.prodMk hx).andThen ((cellVar h).dir hb)
  have hg : Along (G₀ e) (a.i * p) (a.start (C₀ e) s) a.x.1
      (fun z => PlotAt (m+1) l G G₀ (e,z)) :=
    fun t ht => (reg _ (interior_subset (hu.mem t ht))).of_le
      (add_le_add le_rfl (by decide))
  have hin := tendsCAt_fst.prodMk
    ((tendsCAt_fixed (c := a.i * p)).prodMk (hs.prodMk tendsCAt_snd.fst))
  have hd := (hin.andThen (ha.lives.tends_param hn hf hg).1).post (cd_normed ha.lives.finish.2)
  have he := (tendsCAt_snd.fst.prodMk hd.fst).post (txCLE 3).contDiff.contDiffAt
  have reg2 : ∀ z ∈ U, PlotAt 2 l G G₀ (e,z) :=
    fun _ hz => (reg _ hz).of_le le_add_self
  obtain ⟨good,valid,visible⟩ := persist ha hu reg2
    (h.eventually_fixed.mono fun _ hy => hy.1) hs.tendsto (he.of_le hn)
  obtain ⟨good₀,valid₀,visible₀⟩ := persist (l := pure ()) (C := fun _ => C₀) ha hu
    (fun _ hz => (reg2 _ hz).family.plot le_rfl)
    (tendsto_snd.eventually (h.fixed.mono fun _ hy => hy.1))
    (hs.contDiffAt.continuousAt.tendsto.comp tendsto_snd)
    (he.of_le hn).contDiffAt.tendsCAt
  have t : Tendsto (fun y => ((),y)) (𝓝 (e,a)) (pure () ×ˢ 𝓝 (e,a)) :=
    tendsto_const_pure.prodMk tendsto_id
  refine ⟨good, t.eventually good₀, valid, fun hv => t.eventually (valid₀ hv), visible,
    fun hv => t.eventually (visible₀ hv), he, hd, ?_, ?_⟩
  · have hs := (tendsCAt_fst.prodMk hx).andThen (frameVar h hb (hg.start.of_le le_self_add))
    exact ((hin.prodMk hs).andThen (Spin.tends_moved_param ha.lives hn hf hg _) : _)
  · intro σ σ₀ t hσ hσ' ht hclk
    have hin : TendsCAt m l (fun _ y => (y.1,y.2.1,y.2.2.2.1))
        (fun y => (y.1,y.2.1,y.2.2.2.1)) (e,t,a.x) :=
      tendsCAt_fst.prodMk (tendsCAt_snd.fst.prodMk tendsCAt_snd.snd.snd.fst)
    exact ((tendsCAt_fixed (c := p)).mul ((hin.andThen (h.chart.clock hσ hσ' ht hclk)).add
      (tendsCAt_fixed (c := (a.i : ℝ)))) : _)

end Address

namespace Reader

open Address

lemma variation (h : TendsCellAt m l C C₀ e) (hm : 1 ≤ m)
    (hc : (C₀ e).Valid p (G₀ e))
    (reg : ∀ z ∈ U, PlotAt (m+2) l G G₀ (e,z))
    (hb : b.Pass (C₀ e) p (G₀ e) s z)
    (hu : b.within (C₀ e) p (G₀ e) s (interior U)) :
    b.Plot s m l C C₀ p G G₀ e U z := by
  have hp (x) (hx : x ∈ b.disk) :=
    Address.variation h hm hc reg (hb.valid x hx).good (hu x hx)
  let valid (c : Cell) (g : Met) (x : Params) :=
    (Address.mk b.i x).Valid c p g s ∧ (Address.mk b.i x).within c p g s U
  have hv : ∀ᶠ y in l ×ˢ 𝓝 e, ∀ x ∈ b.disk, valid (C y.1 y.2) (G y.1 y.2) x := by
    apply b.compact.eventually_all
    intro x hx
    have t : Tendsto Prod.fst ((l ×ˢ 𝓝 e) ×ˢ 𝓝 x) (l ×ˢ 𝓝 e) := tendsto_fst
    have t' := (tendsto_fst.comp t).prodMk ((tendsto_snd.comp t).prodMk_nhds
      (((continuous_mk b.i).tendsto x).comp tendsto_snd))
    exact t'.eventually (((hp x hx).valid (hb.valid _ hx)).and
      ((hp x hx).good.mono fun _ hy => hy.2))
  have hv₀ : ∀ᶠ y in 𝓝 e, ∀ x ∈ b.disk, valid (C₀ y) (G₀ y) x :=
    b.compact.eventually_all fun x hx =>
      (tendsto_fst.prodMk_nhds (((continuous_mk b.i).tendsto x).comp tendsto_snd)).eventually
        (((hp x hx).valid₀ (hb.valid _ hx)).and ((hp x hx).good₀.mono fun _ hy => hy.2))
  have hs : b.Slides s m l C C₀ p G G₀ e z :=
    ⟨by exact_mod_cast hm, hb, fun x hx => (hp x hx).event,
      hv.mono fun _ hy x hx => (hy x hx).1, hv₀.mono fun _ hy x hx => (hy x hx).1⟩
  have hx := hs.tends
  have ha := hp _ hb.near.le
  refine ⟨hs.eventually, hs.eventually₀, hv.mono fun _ hy x h => (hy x h).2,
    hv₀.mono fun _ hy x h => (hy x h).2, hx,
    tendsto_iff.mpr ⟨.of_forall (fun _ => rfl),hx.tendsto⟩,
    ((tendsCAt_fst.prodMk hx).andThen ha.direction : _),
    ((tendsCAt_fst.prodMk hx).andThen ha.screen : _), ?_⟩
  intro σ σ₀ t hσ hσ' ht hD
  have hy : TendsCAt m l (fun _ y => (y.1,y.2.2)) (fun y => (y.1,y.2.2)) (e,t,z) :=
    tendsCAt_fst.prodMk tendsCAt_snd.snd
  exact ((tendsCAt_fst.prodMk (tendsCAt_snd.fst.prodMk (hy.andThen hx))).andThen
    (ha.value hσ hσ' ht (hb.visible.valid.onClock hD)) : _)

end Reader

theorem cellProvider [CurvatureAPI] : CellAPI where
  facts := Cell.info
  convergence := boxConvergence
  cellPlot := cellVar
  addressPlot := Address.variation
  readerPlot := Reader.variation

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Hb.cellProvider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb
