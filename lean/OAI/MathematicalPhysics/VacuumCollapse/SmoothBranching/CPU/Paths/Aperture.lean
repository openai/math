module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Paths.Stitch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.RibbonHinge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPURibbonJac
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.LocalTools
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar

/-!
# Apertures on face patches

Through-passage masks. Clips for the spatial data after one passage
are given in chart coordinates at the start of the next passage.
Here we take care of patch radii, smoothness and cutoff expenses.

* `Port`: conditions to include when choosing a patch radius in
  `Imprints`. Gives an extension of the centered spatial chart.
* `JointPatch`: compatibility of chart coordinates between
  passages, on a patch.
* `Stencil`: bounds for an aperture function.
* `glass`: construct a `Screen`, with a clip by the stencil
  in extended chart coordinates.
* Starting and ending: exterior passage data; loading cut.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Paths

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped FilterAll Ultra.Grow Ultra.LocalTactic Ultra.LocalTools Ultra.UPar

open Ultra Param FacePatch Pass Ch
open _root_.Filter _root_.Set
open scoped Topology _root_.ContDiff FastInstances FastInstances.Normed

local notation "ly" => Budget.level YY

/-! ## Window calculus -/

variable [Scale] [Fact Scale.Ok]

theorem typed_window (x : Hy ℝ) : Typed 0 0 window x := by
  by_cases h : Ev (|x| ≤ 2)
  · have hp : Ev (x ∈ Icc (-2) 2) := h.mono abs_le.mp
    exact (Warm.of_compact (.const _) (.of_forall (by intro; exact isCompact_Icc)) hp).typed
      (.const window) (.of_forall (fun _ _ => window_smooth.contDiffAt))
  refine Typed.zero.congr ?_
  filter_upwards [ev_not.mpr h] with _ h
  exact ((isOpen_lt continuous_const continuous_abs).eventually_mem (not_le.mp h)).mono
    fun y hy => by_contra fun ne => (window_lt ne).not_ge (le_of_lt hy)

/-- Lower bound on aperture widths at a standard fee. -/
structure Width (U : Hy ℝ) : Prop where
  pos : Ev (0 < U)
  low : hh ^ b0 ≲[sub] U

def shutter (w : ℝ) (t : ℝ) := window (t / w)

omit [Scale] [Fact Scale.Ok] in
theorem shutter_smooth (w : ℝ) : ContDiff ℝ ∞ (shutter w) :=
  window_smooth.comp (contDiff_id.div_const _)

theorem typed_shutter {w q : Hy ℝ} (h : hh ^ q ≲[sub] w) (x : Hy ℝ) :
    Typed q 0 (shutter w) x := by
  refine (typed_window _).comp_centered (f := fun x => x / w) ?_
  have low : w⁻¹ ≲[sub] hh ^ (-q) := by ugrow [h,scaleOk.pos]
  have b := ((Typed.id_sub (p := q) (x := x)).const_smul_cost low).congr_cost
    (.of_forall (neg_add_cancel q))
  simpa only [smul_eq_mul, mul_sub, div_eq_inv_mul] using! b

variable {U Y : Hy ℝ}

def dy (U Y : ℝ) (i : Fin 3) := if i = 0 then U else Y

/-- Aperture estimates including first partials at different scales. -/
structure Stencil (U Y : Hy ℝ) (χ : Hy Clip) : Prop where
  smooth : Ev (ContDiff ℝ ∞ χ)
  val : Ev (∀ z, χ z ∈ Icc 0 1)
  deriv (z : Hy (V 3)) (i : Hy (Fin 3)) : dy U Y i * pd i χ z ≲[sub] 1
  typed (z : Hy (V 3)) : Typed b0 0 χ z

namespace Stencil

variable {χ χ' : Hy Clip} (h : Stencil U Y χ)
include h

omit [Fact Scale.Ok] in
theorem diff : Ev (Differentiable ℝ χ) := h.smooth.mono fun c => c.differentiable (by simp)

omit [Fact Scale.Ok] in
theorem bound (z : Hy (V 3)) : χ z ≲[sub] 1 :=
  .of_le (h.val.mono fun h => (h z).1) (h.val.mono fun h => (h z).2)

theorem mul (g : Stencil U Y χ') : Stencil U Y (χ * χ') where
  smooth := filter_all _ => (¡h.smooth).mul ¡g.smooth
  val := filter_all _ => fun z => ⟨mul_nonneg ((¡h.val) z).1 ((¡g.val) z).1,
    (mul_le_of_le_one_left ((¡g.val) z).1 ((¡h.val) z).2).trans ((¡g.val) z).2⟩
  deriv z i := by
    have e : Ev (pd i (χ*χ') z = pd i χ z * χ' z + χ z * pd i χ' z) :=
      filter_all _ => pd_mul ((¡h.diff) z) ((¡g.diff) z)
    ugrow [e,h.deriv z i,g.deriv z i,h.bound z,g.bound z]
  typed z := ((h.typed z).mul (g.typed z)).congr_cost (.of_forall (zero_add _))

theorem complement : Stencil U Y (1 - χ) where
  smooth := h.smooth.mono fun c => contDiff_const.sub c
  val := h.val.mono fun c z => ⟨sub_nonneg.mpr (c z).2, sub_le_self _ (c z).1⟩
  deriv z i := by
    have e : Ev (pd i (1 - χ) z = -(pd i χ z)) := .of_forall (by
      intro
      simp only [pd, Pi.one_def, Pi.sub_def, fderiv_const_sub, neg_apply])
    ugrow [e,h.deriv z i]
  typed z := by
    have a : ‖(1:ℝ)‖ ≲[sub] hh ^ (0:ℝ) := by
      simp only [norm_one,Real.rpow_zero]; exact .rfl
    exact (Typed.const a).sub (h.typed z)

omit [Fact Scale.Ok] in
theorem mono {U' Y' : Hy ℝ} (u : U' ≲[sub] U) (y : Y' ≲[sub] Y) : Stencil U' Y' χ where
  smooth := h.smooth
  val := h.val
  deriv z i := by
    refine .trans (.mul ?_ .rfl) (h.deriv z i)
    by_cases eq : Ev (i = 0)
    · have : Ev (dy U' Y' i = U' ∧ dy U Y i = U) :=
        eq.mono fun e => ⟨ite_eq_left e,ite_eq_left e⟩
      ugrow [this,u]
    · have : Ev (dy U' Y' i = Y' ∧ dy U Y i = Y) :=
        (ev_not.mpr eq).mono fun e => ⟨ite_eq_right e,ite_eq_right e⟩
      ugrow [this,y]
  typed := h.typed

end Stencil

omit [Scale] [Fact Scale.Ok] in
private theorem shutter_deriv (U Y w : ℝ) (i j : Fin 3) (eqn : dy U Y j = w)
    (wp : 0 < w) (z : V 3) :
    dy U Y i * pd i (fun z => shutter w (z j)) z =
      fderiv ℝ window (z j / w) (if j = i then (1:ℝ) else 0) := by
  simp only [shutter,div_eq_inv_mul]
  let f : V 3 → ℝ := w⁻¹ • (fun z => z j)
  change _ * pd i (window ∘ f) z = _
  have df : DifferentiableAt ℝ f z := (differentiableAt_apply ..).const_smul _
  rw [pd_comp ((window_smooth.differentiable (by simp)) _) df]
  rw [← smul_eq_mul, ← map_smul]
  simp only [f, pd_const_smul, pd_proj, smul_eq_mul]
  obtain rfl|h := eq_or_ne j i
  · rw [eqn, mul_inv_cancel_left₀ wp.ne']
    rfl
  simp only [ite_eq_right h,mul_zero,map_zero]

private theorem stencil_shutter {w : Hy ℝ} (hw : Width w)
    (j : Fin 3) (eqn : Ev (dy U Y j = w)) :
    Stencil U Y (fun z => shutter w (z j)) where
  smooth := .of_forall ((shutter_smooth w).comp (contDiff_apply ..))
  val := .of_forall fun z => ⟨window_nonneg _, window_le _⟩
  deriv z i := by
    have b := (typed_window (z j / w)).fderiv.val
    simp only [sub_self, Real.rpow_zero] at b
    refine .trans (.of_ev_eq (filter_all _ => shutter_deriv _ _ _ i _ ¡eqn ¡hw.pos z))
      (.trans (.of_abs_le (.of_forall ?_)) b)
    intro
    rw [← Real.norm_eq_abs]
    refine (ContinuousLinearMap.le_opNorm ..).trans ((mul_le_of_le_one_right (norm_nonneg _)
      ?_).trans (le_abs_self _))
    split <;> simp
  typed z := by
    have a : Typed b0 b0 (fun z' => z' j - z j) z :=
      (Typed.id_sub (p := b0) (x := z)).apply j
    exact (typed_shutter hw.low (z j)).comp_centered (x := z) (f := fun z => z j) a

def sticker (U : ℝ) : Clip := fun z => shutter U (z 0)

theorem stencil_sticker (hU : Width U) (Y : Hy ℝ) : Stencil U Y (sticker U) :=
  stencil_shutter hU 0 (.of_forall (ite_eq_left rfl))

omit [Scale] [Fact Scale.Ok] in
theorem aperture_sticker (U Y : ℝ) :
    aperture U Y = sticker U * ((fun z => shutter Y (z 1)) * fun z => shutter Y (z 2)) := by
  funext z
  simp only [aperture, sticker, windowY, shutter, Pi.mul_apply, div_eq_inv_mul]
  rfl

theorem stencil_aperture (hU : Width U) (hY : Width Y) :
    Stencil U Y (aperture U Y) := by
  simp only [aperture_sticker]
  exact (stencil_sticker hU Y).mul ((stencil_shutter hY 1 (.of_forall (ite_eq_right (by decide)))).mul
    (stencil_shutter hY 2 (.of_forall (ite_eq_right (by decide)))))

section
omit [Scale] [Fact Scale.Ok]

theorem aperture_supp {U Y : ℝ} (hU : 0 < U) (hY : 0 < Y) :
    tsupport (aperture U Y) ⊆ {z | |z 0| ≤ 2*U ∧ ‖sp z‖ ≤ 2*Y} :=
  closure_minimal (fun _ h => ⟨(aperture_lt hU hY h).1.le,(aperture_lt hU hY h).2.le⟩)
    ((isClosed_le (continuous_apply _).abs continuous_const).inter
      (isClosed_le continuous_id.sp.norm continuous_const))

/-- Input load cut. -/
def iris (r : ℝ) (z : V 4) := shutter r (z 0) * aperture r r (sp z)

theorem shutter_one {r t : ℝ} (hr : 0 < r) (ht : |t| ≤ r) : shutter r t = 1 :=
  window_one (by rwa [abs_div, abs_of_pos hr, div_le_iff₀ hr, one_mul])

theorem shutter_lt {r t : ℝ} (hr : 0 < r) (ht : shutter r t ≠ 0) : |t| < 2*r := by
  have h := window_lt ht
  rwa [abs_div, abs_of_pos hr, div_lt_iff₀ hr] at h

theorem split_norm {n : ℕ} (z : V (n+1)) : ‖z‖ = max |z 0| ‖sp z‖ := by
  rw [← Real.norm_eq_abs, ← norm_tx,tx_sp]

theorem iris_smooth (r : ℝ) : ContDiff ℝ ∞ (iris r) :=
  ((shutter_smooth r).comp (contDiff_apply ..)).mul ((aperture_smooth ..).comp contDiff_id.sp)

theorem iris_abs (r : ℝ) (z : V 4) : |iris r z| ≤ 1 :=
  (abs_of_nonneg (mul_nonneg (window_nonneg _) (aperture_nonneg ..))).trans_le
    ((mul_le_of_le_one_left (aperture_nonneg ..) (window_le _)).trans (aperture_le ..))

theorem iris_one {r : ℝ} (hr : 0 < r) {z : V 4} (hz : ‖z‖ ≤ r) : iris r z = 1 := by
  rw [split_norm, split_norm (sp z), max_le_iff, max_le_iff] at hz
  rw [iris, shutter_one hr hz.1, aperture_one hr hr hz.2.1 hz.2.2, one_mul]

theorem iris_lt {r : ℝ} (hr : 0 < r) {z : V 4} (hz : iris r z ≠ 0) : ‖z‖ < 2*r := by
  rw [iris,mul_ne_zero_iff] at hz
  rw [split_norm, split_norm (sp z), max_lt_iff, max_lt_iff]
  exact ⟨shutter_lt hr hz.1, aperture_lt hr hr hz.2⟩

theorem iris_supp {r : ℝ} (hr : 0 < r) : tsupport (iris r) ⊆ {z | ‖z‖ ≤ 2*r} :=
  closure_minimal (fun _ h => (iris_lt hr h).le) (isClosed_le continuous_norm continuous_const)

end

theorem typed_iris {r : Hy ℝ} (hr : Width r) (z : Hy (V 4)) : Typed b0 0 (iris r) z := by
  have a := typed_shutter hr.low (z 0)
  have af : Typed b0 0 (fun z => shutter r (z 0)) z := by
    refine a.comp_centered (x := z) (f := fun z => z 0) ?_
    exact (Typed.id_sub (p := b0) (x := z)).apply 0
  have g := ((stencil_aperture hr hr).typed (sp z)).compose_sp
  exact (af.mul g).congr_cost (.of_forall (zero_add _))

/-! ## Standard radii -/

structure Radius (r : Hy ℝ) : Prop where
  std : Std YY r
  pos : Ev (0 < r)

namespace Radius
variable {r : Hy ℝ} (h : Radius r)
include h

section
omit [Scale] [Fact Scale.Ok]

theorem same : r ≐[ly] 1 := by
  ugrow [h.std.level_bound,(h.std.map (·⁻¹)).level_bound,h.pos]

theorem fits {x : Hy ℝ} (hx : x ≺[ly] 1) : Ev (x ≤ r) := by ugrow [hx,h.same,h.pos]

theorem min {r' : Hy ℝ} (h' : Radius r') : Radius (min r r') :=
  ⟨h.std.map₂ h'.std _, filter_all _ => lt_min ¡h.pos ¡h'.pos⟩

theorem div {n : ℝ} (hn : 0 < n) : Radius (r/n) :=
  ⟨h.std.map (· / n), h.pos.mono (fun h => div_pos h hn)⟩

omit h in
theorem one : Radius 1 := ⟨.const 1, .of_forall one_pos⟩

end

omit [Fact Scale.Ok] in
theorem same_sub : r ≐[sub] 1 :=
  ⟨h.same.1.mono level_le_sub, h.same.2.mono level_le_sub⟩

theorem width : Width r :=
  ⟨h.pos, .trans (scaleOk.strict_rpow (.const b0) (by upar)).bound h.same_sub.2⟩

end Radius

/-! ## Passage entry -/

/-- Patch access on the left of a passage of radius η.
`e` extends the spatial chart on the center-time slice. -/
structure Port (f : Hy Face) (η : Hy ℝ) (e : Hy (V 3 → V 3)) : Prop extends Radius η where
  size : Ev (η ≤ 1)
  loc : Ev (∀ z, ‖z‖ ≤ η → ContinuousAt f.loc z ∧ f.chart (f.loc z) = z)
  extension : Ev (∀ z, ‖z‖ ≤ η → e (f.pos 0 z) = z)
  typed (x : Hy (V 3)) : Typed b0 0 e x

variable {f g : Hy Face} {η r : Hy ℝ} {ext : Hy (V 3 → V 3)}

/-- When choosing a patch radius for `Imprints` we may require `Port`. -/
theorem exists_port (hf : SoftFace f) (hr : Radius r) :
    ∃ η : Hy ℝ, ∃ e : Hy (V 3 → V 3), Port f η e ∧ Ev (η ≤ r) := by
  obtain ⟨s,ss,ps,h⟩ := hf.uv
  have cut := (Radius.mk ss ps).div (show (0:ℝ) < 4 by norm_num)
  let w : Hy (V 4 → V 3) := fun x => iris (s/4) (x - f.center) • f.uv x
  have typed (x : Hy (V 4)) : Typed b0 0 w x := by
    by_cases hx : Ev (‖x - f.center‖ ≤ s)
    · have a : Typed b0 0 (fun x => iris (s/4) (x - f.center)) x := by
        simp only [sub_eq_neg_add]
        exact (typed_iris cut.width _).shift
      exact (a.smul ((h x hx).2.mono_p (by upar))).congr_cost (.of_forall (zero_add _))
    · refine Typed.zero.congr ?_
      filter_upwards [ev_not.mpr hx,ps] with _ hx ps
      filter_upwards [(isOpen_lt continuous_const
        (continuous_id.sub continuous_const).norm).eventually_mem (not_le.mp hx)] with y hy
      have eq : iris (s/4) (y - f.center) = 0 :=
        by_contra fun ne => (iris_lt (by positivity) ne).not_ge
          ((show 2*(s/4) ≤ s by linarith).trans (le_of_lt hy))
      rw [show w y = _ • _ from rfl,eq,zero_smul]
  obtain ⟨t,st,pt,p⟩ := micro_disk (fun z => (ContinuousAt f.loc z ∧ f.chart (f.loc z) = z) ∧
    w (f.loc z) = sp z) (by
      intro z hz
      have small : ‖z‖ ≺[ly] 1 := by simpa only [sub_zero] using hz.1
      filter_upwards [hf.sharp.right.halo_zero small,hf.sharp.loc_cd.halo_zero small,
        cut.pos,cut.fits (hf.sharp.loc_small small)] with _ eq cd pc b
      refine ⟨⟨cd.continuousAt,eq⟩,?_⟩
      dsimp only [w]
      rw [iris_one pc b, one_smul, ← Face.sp_chart,eq])
  refine ⟨min (min r 1) t,fun x => w (tx (f.center 0) x),⟨(hr.min .one).min ⟨st,pt⟩,
    .of_forall (min_le_of_left_le (min_le_right ..)),
    p.mono (fun p z hz => (p z (le_min_iff.mp hz).2).1),?_,?_⟩,
    .of_forall (min_le_of_left_le (min_le_left ..))⟩
  · filter_upwards [p,pt] with _ p pt
    intro z hz
    have htx : ‖tx 0 z‖ ≤ t := by
      rw [norm_tx,norm_zero]
      exact max_le pt.le (le_min_iff.mp hz).2
    simpa only [Face.loc,tx_zero,sp_tx,add_zero] using (p _ htx).2
  · intro x
    refine (typed _).comp_centered (f := tx (f.center 0)) ?_
    simp only [← tx_sub,sub_self]
    exact Typed.zero.make_tx Typed.id_sub

omit [Fact Scale.Ok] in
theorem Port.identify (h : Port f η ext) (hf : SharpFace f)
    {x : Hy (V 4)} (hx : ‖x - f.center‖ ≺[ly] 1) (ht : Ev (x 0 = f.center 0)) :
    Ev (ext (sp x) = f.uv x) := by
  have small : ‖f.uv x‖ ≺[ly] 1 := by
    simpa only [Face.sp_chart] using small_sp (hf.chart_small hx)
  filter_upwards [ht,h.extension,h.fits small,hf.left_sp.halo hx] with _ t e b hv
  rw [← hv,t,sub_self,e _ b]

/-! ## Clips -/

/-- Conditions for using as a spatial mask. -/
structure ClipOK (l : Hy Clip) : Prop where
  bounded : Ev (∀ x, |l x| ≤ 1)
  mask (C : Hy Studio) : Band.Mask C (fun _ _ x _ => l x)

omit [Fact Scale.Ok] in
theorem ClipOK.one : ClipOK 1 where
  bounded := .of_forall fun _ => abs_one.le
  mask _ := Band.MaskAt.one

/-- Centering to improve a type by d (cost paid also by differentiation fee). -/
theorem typed_center {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Hy (E → F)} {x : Hy E} {p d : Hy ℝ}
    (h : Typed p 0 f x) (hd : Ev (0 ≤ d)) :
    Typed (p + d) d (fun z => f z - f x) x := by
  intro k sk
  obtain ⟨cd,b⟩ := h.center k sk
  refine ⟨cd, fun j hj => ?_⟩
  by_cases eq : Ev (j = 0)
  · exact .of_abs_le (eq.mono fun eq => by
      rw [eq,norm_iteratedFDeriv_zero]
      simp only [sub_self,norm_zero,abs_zero]
      exact abs_nonneg _)
  refine (b j hj).trans (scaleOk.rpow_le ?_)
  filter_upwards [hd, ev_not.mpr eq] with _ hd ne
  have o : (1 : ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr ne
  linarith [le_mul_of_one_le_left hd o]

theorem Port.clip {χ : Hy Clip} (h : Port f η ext) (s : Stencil U Y χ) :
    ClipOK (χ ∘ ext) := by
  have b : Ev (∀ x, |χ (ext x)| ≤ 1) :=
    s.val.mono fun h x => (abs_of_nonneg (h _).1).trans_le (h _).2
  refine ⟨b, fun _ => ⟨fun _ _ _ _ _ _ _ => b.mono fun b => b _, ?_⟩⟩
  intro K e r t x u test
  have a : Typed (0.41*e) 0 (χ ∘ ext) x :=
    ((s.typed _).comp_centered (typed_center (h.typed x) (by upar))).mono_p
      (by upar [test.rng.lo])
  refine Typed.comp_centered (f := fun z : ℝ × ℝ × V 3 × V 3 => z.2.2.1) (g := χ ∘ ext) a ?_
  exact (Typed.id_sub (p := 0.41*e) (x := (r,t,x,u))).snd.snd.fst

/-! ## Junctions -/

/-- `f` is the exit face of the preceding passage. `g` is the entry
face of the next one. The label switch is `g.diff f`. -/
structure Against (f g : Hy Face) : Prop where
  left : SharpFace f
  right : SharpFace g
  common : Ev (f.center = g.center ∧ f.side = g.side)

omit [Scale] [Fact Scale.Ok] in
theorem Against.jet (h : Against f g) :
    OnPatch YY 0 (fun z => JetAt ly J 1 (g.diff f) z) := by
  have q := (h.right.pull_loc (patch_congr h.left.phase h.common.left)).and h.right.loc_centered
  have small (z : Hy (V 3)) (hz : ‖z - 0‖ ≺[ly] 1) : ‖tx 0 z - 0‖ ≺[ly] 1 := by
    simp only [sub_zero] at *
    exact small_tx (by ugrow []) hz
  refine ((q.pull (f := tx 0) small).and .lim).mono ?_
  rintro z ⟨⟨hl,hr⟩,hz⟩
  have a := hl.comp_centered hr J_closed
  have j := JetAt.id (k := J) (x := z) (b := ly) (by simpa only [sub_zero] using hz)
  have t := jet_tx JetAt.zero j
  exact (t.comp_left a J_closed).sub (j.apply 0)

def switch (f g : Face) (z : V 3) := tx (z 0 + g.diff f z) (sp z)

def Correct (f g : Face) (η : ℝ) (z : V 3) : Prop :=
  ‖switch f g z‖ ≤ η ∧ g.pos 0 z = f.pos 0 (switch f g z)

omit [Scale] [Fact Scale.Ok] in
private theorem Against.correct (h : Against f g) (hr : Radius η)
    (z : Hy (V 3)) (hz : ‖z‖ ≺[ly] 1) : Ev (Correct f g η z) := by
  let x : Hy (V 4) := g.loc (tx 0 z)
  have hs : ‖tx 0 z‖ ≺[ly] 1 := small_tx (by ugrow []) hz
  have hx : ‖x - f.center‖ ≺[ly] 1 := small_congr (h.right.loc_small hs)
    (h.common.left.mono fun e => by rw [e])
  have hu : ‖f.uv x‖ ≺[ly] 1 := by
    simpa only [Face.sp_chart] using small_sp (h.left.chart_small hx)
  filter_upwards [hr.fits hu,h.common,h.right.right.halo_zero hs,h.left.left_sp.halo hx]
    with _ b c r l
  have u : switch f g z = f.uv x := by
    have a : g.uv x = z := by
      rw [← Face.sp_chart]
      dsimp only [x]; rw [r,sp_tx]
    have v : sp z = g.side (sp x) := by rw [← a,Face.uv,sp_tx]
    rw [switch,Face.diff,add_sub_cancel,v,Face.uv,c.2]
  refine ⟨by rwa [u], ?_⟩
  rw [u]
  simpa only [x,Face.time_loc,tx_zero,c.1,add_zero,sub_self,Face.sp_loc,sp_tx] using l.symm

/-- Patch radius r for a junction, with old exit image radius η. -/
structure JointPatch (f g : Hy Face) (η r : Hy ℝ) : Prop extends Radius r where
  size : Ev (r ≤ 1)
  correct : Ev (∀ z, ‖z‖ ≤ r → Correct f g η z)
  jet (z : Hy (V 3)) : Ev (‖z‖ ≤ r) → JetAt ly J 1 (g.diff f) z

omit [Fact Scale.Ok] in
theorem Against.patch (h : Against f g) (hr : Radius η) :
    ∃ r : Hy ℝ, JointPatch f g η r := by
  obtain ⟨r,sr,pr,c⟩ := micro_disk (Correct f g η) (fun z hz => h.correct hr z (by
    simpa only [sub_zero] using hz.1))
  obtain ⟨t,st,pt,j⟩ := h.jet.radius_zero.out
  refine ⟨_, (Radius.one.min ⟨sr,pr⟩).min ⟨st,pt⟩,
    .of_forall (min_le_of_left_le (min_le_left ..)), ?_, fun z hz => j z
      (hz.mono fun h => h.trans (min_le_right ..))⟩
  exact c.mono fun c z h => c z (h.trans (min_le_of_left_le (min_le_right ..)))

def glass (f g : Face) (ext : V 3 → V 3) (χ : Clip) : Screen :=
  ⟨χ ∘ ext, χ, g.diff f⟩

/-- Stencil on this patch radius. -/
structure Stop (r U Y : Hy ℝ) (χ : Hy Clip) : Prop extends Stencil U Y χ where
  small : Ev (∀ z ∈ tsupport χ, ‖z‖ ≤ r)
  widthU : Width U
  widthY : Width Y
  high : Y ≲[sub] 1
  side {z : Hy (V 3)} : Ev (z ∈ tsupport χ) → ‖sp z‖ ≲[sub] Y

variable {χ : Hy Clip}

namespace Stop

theorem of_aperture (hr : Radius r) (hU : Width U) (hY : Width Y)
    (h : Ev (2*U ≤ r ∧ 2*Y ≤ r)) :
    Stop r U Y (aperture U Y) where
  toStencil := stencil_aperture hU hY
  small := by
    filter_upwards [hU.pos,hY.pos,h] with _ u y h
    intro z hz
    obtain ⟨l,s⟩ := aperture_supp u y hz
    rw [split_norm]
    exact max_le (l.trans h.1) (s.trans h.2)
  widthU := hU
  widthY := hY
  high := by ugrow [h.right,hY.pos,hr.same_sub]
  side {z} hz := by
    have : Ev (‖sp z‖ ≤ 2*Y) := filter_all _ => (aperture_supp ¡hU.pos ¡hY.pos ¡hz).2
    ugrow [this]

/-- Generic standard aperture, normalizing costs at scale 1. -/
theorem standard (hr : Radius r) (hU : Radius U) (h : Ev (2*U ≤ r)) :
    Stop r 1 1 (aperture U U) :=
  let s := of_aperture hr hU.width hU.width (h.and h)
  ⟨s.toStencil.mono hU.same_sub.2 hU.same_sub.2, s.small, Radius.one.width, Radius.one.width,
    .rfl, fun hz => (s.side hz).trans hU.same_sub.1⟩

variable (s : Stop r U Y χ)
include s

theorem trim {U' : Hy ℝ} (w : Width U') (l : U' ≲[sub] U) {χ' : Hy Clip}
    (st : Stencil U' Y χ') : Stop r U' Y (χ * χ') where
  toStencil := (s.toStencil.mono l .rfl).mul st
  small := s.small.mono fun s z hz => s z (tsupport_mul_subset_left hz)
  widthU := w
  widthY := s.widthY
  high := s.high
  side hz := s.side (hz.mono fun h => tsupport_mul_subset_left h)

omit [Fact Scale.Ok] in
theorem taper {R : Hy ℝ} (b : R ≲[sub] U) (z : Hy (V 3)) :
    R * pd 0 χ z ≲[sub] 1 :=
  .trans (.mul b .rfl) (s.deriv z 0)

end Stop

variable {η' k K : Hy ℝ}

theorem Width.low_K (w : Width U) (pk : Pitch k K) : K⁻¹ ≲[sub] U := by
  ugrow [pk.rate,pk.pos,scaleOk.rpow_le (show Ev (b0 ≤ k) from by upar [pk.floor]),scaleOk.pos,
    w.low]

namespace JointPatch

variable (p : JointPatch f g η r) (s : Stop r U Y χ)
include p s

omit [Fact Scale.Ok] in
theorem joins (hg : Port g η' ext) : Ev ((glass f g ext χ).Joins f g η η') := by
  filter_upwards [p.correct,s.small,hg.pos,hg.extension] with _ c sm pos e
  intro z hz
  refine ⟨congrArg χ (e z (by linarith)), fun nz => ?_⟩
  exact c z (sm z (subset_tsupport _ nz))

theorem surface (pk : Pitch k K) : Surface K Y χ (g.diff f) where
  low := s.widthY.low_K pk
  high := s.high
  smooth := s.smooth.mono fun c => c.of_le (by simp)
  small := filter_all _ => fun z hz => ((¡s.small) z hz).trans ¡p.size
  phase {z} hz := by
    have j := p.jet z (filter_all _ => (¡s.small) z ¡hz)
    exact (j.mono_budget level_le_sub).of_le (by upar)
  val _ := s.bound _
  label {z} _ := by ugrow [s.taper (s.widthU.low_K pk) z,pk.pos]
  side {z} _ i := by simpa only [dy,ite_eq_right (Fin.succ_ne_zero _)] using s.deriv z i.succ

end JointPatch

/-! ## Passage inputs -/

section
omit [Fact Scale.Ok]

omit [Scale] in
theorem readAt_load (f : Face) (cut : V 4 → ℝ) (F : CFld) :
    readAt (load f cut F) = fun z => cut z • F (f.loc z) :=
  funext fun _ => by rw [readAt,load_apply,join_label_transverse]

variable {q : Hy ℝ}

theorem Port.load (h : Port f η ext) (hr : Ev (0 < r ∧ 2*r ≤ η))
    {F : Hy CFld} (hc : Ev (Continuous F))
    (b : ∀ x : Hy (V 4), ‖F x‖ ≲[sub] q) :
    Loaded (readAt (load f (iris r) F)) q := by
  simp only [readAt_load]
  constructor
  · filter_upwards [hc,h.loc,hr] with _ hc loc hr
    refine continuous_of_tsupport fun z hz =>
      (iris_smooth r).continuous.continuousAt.smul (hc.continuousAt.comp (loc z ?_).1)
    have hz : ‖z‖ ≤ 2*r := iris_supp hr.1 (tsupport_smul_subset_left _ _ hz)
    exact hz.trans hr.2
  · filter_upwards [h.size,hr] with _ e hr
    intro z hz
    exact (iris_lt hr.1 (fun n => hz (by rw [n,zero_smul]))).le.trans (hr.2.trans e)
  · intro z
    simp only [norm_smul,Real.norm_eq_abs]
    exact .mul_left (.of_le (.of_forall (abs_nonneg _)) (.of_forall (iris_abs ..))) (b _)

theorem Loaded.slice {F : Hy CFld} (h : Loaded F q) (s : Hy ℝ) :
    Loaded (sliceAt F s) q where
  cont := h.cont.mono fun hc => hc.comp (continuous_const.tx continuous_id)
  supp := h.supp.mono fun b z hz => (norm_sp_le (tx s z)).trans (b _ hz)
  cost _ := h.cost _

theorem Loaded.records {f g : Hy VecFld} (h : Loaded g q) (m : q ≲[powb] 1)
    {c : Hy Crossing} {s : Hy ℝ}
    (e : ∀ z : Hy (V 3), Ev (‖z‖ ≤ c.η / 10) → Ev (f (c.src.pos s z) = g z)) :
    Records c s f g where
  cont := h.cont
  supp := h.supp
  loud z := ((h.cost z).mono sub_le_powb).trans m
  data z hz := by
    have : Ev (‖f (c.src.pos s z) - g z‖ = 0) :=
      (e z hz).mono fun e => by rw [e,sub_self,norm_zero]
    ugrow [this]

open scoped FastInstances.Elementwise Matrix.Norms.Elementwise

/-- Using exterior-segment data for the first passage of a trek. -/
theorem Stitch.firstPass [Clock] [Drum] [Gait] [TestAPI] [EngineTheory]
    {D : Hy Shot} {M : Hy Masks} (h : Stitch D M)
    {c : Hy Crossing} {i j : Hy ℕ} {l : Hy Clip}
    (hr : Port c.src c.η ext) (sc : Scheduled D M c i j l) (hi : Cut D i) :
    ∃ g : Hy Msg, Carries D M c j l g ∧ Clear g (c.D * (c.K * D.rent D.G.lo i)) := by
  let F : Hy CFld := fun z => D.sample M i (sp z)
  have load := hr.load (r := c.η/2)
    (hr.pos.mono fun p => ⟨half_pos p,(mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)).le⟩)
    (F := F) ((h.audible hi).continuous.mono fun hc => hc.comp continuous_id.sp)
    (fun z => h.out_cost hi (x := tx _ (sp z)) .rfl)
  refine ⟨_,sc.transmit h hi ((load.slice 0).records (h.rent_moderate hi).1 ?_),
    (load.slice 0).transmit c sc.spool⟩
  intro z hz
  filter_upwards [hz,hr.pos] with _ hz p
  rw [sliceAt,readAt_load]
  dsimp only
  rw [iris_one (half_pos p),one_smul]
  · simp only [F,Face.sp_loc,tx_zero,sp_tx]
  rw [norm_tx,norm_zero]
  exact max_le (half_pos p).le (by linarith)

end

/-! ### Launching at a wire -/

structure Centered (f : Hy Face) : Prop where
  sharp : SharpFace f
  zero : Ev (f.phase f.center = 0)

namespace Centered
omit [Fact Scale.Ok]

variable (h : Centered f)
include h

omit [Scale] in
theorem chart_zero : Ev (f.chart f.center = 0) := by
  filter_upwards [h.zero,h.sharp.side_center] with _ z s
  rw [Face.chart,Face.uv,z,s,sub_self,tx_zero_zero,tx_zero_zero]

theorem spot {x : Hy (V 4)} {p : Hy ℝ} (hx : Mic p f.center x) :
    Mic p 0 (f.chart x) :=
  (Mic.of_eq (h.chart_zero.mono Eq.symm)).trans
    (hx.smaller (h.sharp.chart_lip hx.1 (small_self _)))

end Centered

abbrev gateRadius : Hy ℝ := hh ^ (0.55 * σ0)

def gateCut : Hy (V 4 → ℝ) := iris gateRadius

namespace gateCut

theorem tiny : gateRadius ≺[sub] 1 := scaleOk.strict_rpow (by upar) (by upar)
theorem pos : Ev (0 < gateRadius) := scaleOk.rpow_pos _
theorem width : Width gateRadius := ⟨pos,scaleOk.rpow_le (by upar)⟩
theorem fits (h : Radius r) : Ev (0 < gateRadius ∧ 2*gateRadius ≤ r) := by
  ugrow [tiny,pos,h.same_sub,h.pos]

theorem tiny_ly : gateRadius ≺[ly] 1 := by ugrow [tiny,level_le_sub]

omit [Fact Scale.Ok] in
theorem cut : Ev (Continuous gateCut ∧ ∀ z, |gateCut z| ≤ 1) :=
  .of_forall ⟨(iris_smooth _).continuous, iris_abs _⟩

variable {z : Hy (V 4)}

theorem support (hz : Ev (gateCut z ≠ 0)) : Mic (0.5 * σ0) 0 z := by
  have b : Ev (‖z‖ < 2*gateRadius) := filter_all _ => iris_lt ¡pos ¡hz
  have e : gateRadius ≲[sub] hh ^ (0.5*σ0) := scaleOk.rpow_le (by upar)
  unfold Mic
  simp only [sub_zero]
  constructor
  · ugrow [b,tiny_ly]
  · ugrow [b,e]

theorem one (hz : Mic (0.6 * σ0) 0 z) : Ev (gateCut z = 1) := by
  have b := hz.2
  simp only [sub_zero] at b
  have e : hh ^ (0.6 * σ0) ≺[sub] gateRadius :=
    (scaleOk.rpow_lt_rpow (by upar) (by upar)).mpr (by upar)
  have le : Ev (‖z‖ ≤ gateRadius) := by ugrow [b,e,pos]
  exact filter_all _ => iris_one ¡pos ¡le

end gateCut

def Crossing.burst [UIdx] (c : Crossing) (F : CFld) : Msg :=
  c.launch (load c.src gateCut F)

/-- Conditions for transmitting from the gate. -/
structure Lit (D : Hy Shot) (c : Hy Crossing) : Prop extends Centered c.src where
  spot : Mic (0.6*σ0) c.src.center D.b.x
  packetWidth : Ev (0.6*σ0 ≤ D.σ)

namespace Lit

variable [TestAPI] {D : Hy Shot} {c : Hy Crossing} (h : Lit D c)
  (y : BoxTest D.σ D.b D.Y) (p : Port c.src c.η ext)
include y p

theorem loaded : Loaded (readAt (load c.src gateCut D.Y)) 1 :=
  p.load (gateCut.fits p.toRadius) (y.smooth.mono fun h => h.continuous) y.value

include h

private theorem read (x : Hy (V 4)) (hx : Ev (‖x‖ ≤ c.η)) :
    Ev (D.Y (c.src.loc x) = readAt (load c.src gateCut D.Y) x) := by
  simp only [readAt_load]
  by_cases z : Ev (D.Y (c.src.loc x) = 0)
  · exact z.mono fun e => by rw [e,smul_zero]
  have m := h.spot.trans ((y.supp (ev_not.mpr z)).mono h.packetWidth)
  filter_upwards [p.loc,hx, gateCut.one (h.toCentered.spot m)] with _ loc hx e
  rw [(loc x hx).2] at e
  rw [e,one_smul]

omit h y p [TestAPI] in
private theorem active {f : Hy Face} {F : Hy CFld} {s : Hy ℝ}
    (hs : Ev (sliceAt (readAt (load f gateCut F)) s ≠ 0)) : Snug s 0 := by
  simp only [readAt_load] at hs
  obtain ⟨z,hz⟩ := ev_exists.mp (hs.mono Function.ne_iff.mp)
  have e : Ev (gateCut (tx s z) ≠ 0) :=
    hz.mono fun h hi => h (by simp only [sliceAt,hi,zero_smul,Pi.zero_apply])
  exact snug_time (gateCut.support e)

theorem payload : Payload D c (load c.src gateCut D.Y) where
  cpt := (loaded y p).cpt
  active := active
  records {s} hs := by
    refine ((loaded y p).slice s).records .rfl ?_
    simp only [Snug,sub_zero] at hs
    intro z hz
    have ht : Ev (‖s‖ ≤ c.η) := p.fits (by
      simp only [Real.norm_eq_abs]
      ugrow [hs])
    have hx : Ev (‖tx s z‖ ≤ c.η) := by
      filter_upwards [hz,ht,p.pos] with _ hz ht hp
      rw [norm_tx]; exact max_le ht (by linarith)
    simpa only [Crossing.loadSlice,sliceAt,Face.loc,tx_zero,sp_tx] using h.read y p _ hx

omit y in
theorem burst [Clock] [Drum] [Gait] [EngineTheory]
    {M : Hy Masks} {j : Hy ℕ} {l : Hy Clip}
    (a : Stitch D M) (sc : Scheduled D M c D.G.lo j l) :
    Carries D M c j l (c.burst D.Y) ∧ Clear (c.burst D.Y) (c.D * c.K) := by
  refine ⟨sc.launch a (h.payload a.src.test p), ?_⟩
  simpa only [Crossing.burst,mul_one] using (loaded a.src.test p).launch c sc.spool

end Lit

/-! ## Delivery -/

/-- Model representation of a shot result. -/
structure Receives (D : Hy Shot) (M : Hy Masks) (f : Hy Face) (g : Hy Msg) : Prop where
  cont (x : Hy (V 4)) : Mic D.σ' D.b'.x x → Ev (ContinuousAt (deliver f g) x)
  model : ‖D.read M - pair D.X (deliver f g)‖ ≺[powb] 1

section
omit [Fact Scale.Ok]
variable {D : Hy Shot} {M : Hy Masks} {m : Hy Msg}

theorem Receives.congr {m' : Hy Msg} (h : Receives D M f m) (e : Ev (f = g))
    (eqn : Ev (m = m')) : Receives D M g m' where
  cont x hx := by
    filter_upwards [e,eqn,h.cont x hx] with _ e eqn h
    rwa [← e,← eqn]
  model := fun nn => h.model (nn.trans (.of_ev_eq (by
    filter_upwards [e,eqn] with _ e eqn
    rw [e,eqn])))

omit [Scale] in
theorem delivery_cont (hf : SharpFace f) (hm : Ev (Continuous (Function.uncurry m)))
    {x : Hy (V 4)} (hx : ‖x - f.center‖ ≺[ly] 1) :
    Ev (ContinuousAt (deliver f m) x) :=
  filter_all _ => ((¡hm).comp (label_cont.prodMk transverse_cont)).continuousAt.comp
    (¡((hf.chart.halo hx).cd)).continuousAt

variable {c : Hy Crossing} {l : Hy Clip} {j : Hy ℕ}
  (car : Carries D M c j l m) (e : Ev (l = 1 ∧ j = D.G.hi))
  (rad : Radius c.η) (s : SharpFace c.dst)
include car e rad s

theorem Carries.delivery {x : Hy (V 4)} (hx : ‖x - c.dst.center‖ ≺[ly] 1) :
    ‖D.out M D.G.hi x - deliver c.dst m x‖ ≺[powb] 1 := by
  have u : ‖sp (c.dst.chart x)‖ ≺[ly] 1 := small_sp (s.chart_small hx)
  have t : Snug (x 0 - c.dst.center 0) 0 := by
    simp only [Snug,sub_zero]
    exact snug_time (Mic.of_zero hx)
  intro nn
  refine car.model t _ (rad.fits u) (nn.trans (.of_ev_eq ?_))
  filter_upwards [e,s.left_sp.halo hx] with _ e b
  rw [Face.sp_chart,b,e.1,Pi.one_apply,one_smul,e.2,Crossing.clock,add_sub_cancel,tx_sp]
  rw [deliver_apply,label,transverse,Face.sp_chart,Face.time_chart]

theorem Carries.receives [TestAPI] [Clock] [Drum] [Gait] [EngineTheory]
    (a : Stitch D M) (hx : ‖D.b'.x - c.dst.center‖ ≺[ly] 1)
    {q : Hy ℝ} (h : Clear m q) : Receives D M c.dst m := by
  have t (x : Hy (V 4)) (u : Mic D.σ' D.b'.x x) :=
    delivery_cont s (h.smooth.mono fun h => h.continuous) (small_trans u.1 hx)
  let : Fact Scale.Ok := ⟨a.ok⟩
  refine ⟨t, ?_⟩
  simp only [Shot.read_def, ← map_sub]
  refine a.ok.negl_iff.mpr fun k sk => a.tgt.test.pair_bound ?_ ?_
  · intro x u
    exact filter_all _ => (¡(a.continuous a.full ((snug_time u).trans a.dstTime))).sub ¡(t x u)
  · intro x u
    exact a.ok.negl_iff.mp (car.delivery e rad s (small_trans u.1 hx)) k sk

end

theorem Receives.cost [TestAPI]
    {D : Hy Shot} {M : Hy Masks} {m : Hy Msg} (h : Receives D M f m)
    (test : BoxTest D.σ' D.b' D.X)
    {q : Hy ℝ} (mq : 1 ≲[powb] q)
    (b : ∀ x : Hy (V 4), Mic D.σ' D.b'.x x →
      ∀ y : Hy (V 3), ‖m (f.phase x) y‖ ≲[sub] q) :
    ‖D.read M‖ ≲[sub] q := by
  have j := test.pair_bound h.cont (s := q) (fun x hx => by
    simp only [deliver_apply,label_chart]
    exact b x hx _)
  have t : Ev (‖D.read M‖ ≤ ‖D.read M - pair D.X (deliver f m)‖ + ‖pair D.X (deliver f m)‖) :=
    .of_forall (by intro; rw [add_comm]; exact norm_le_insert' ..)
  ugrow [t,j,mq,h.model,sub_le_powb]

/-! ## Gain patches -/

def MarkRadius (foc : Hy Focus) (Ψ : Hy Clip) (r : Hy ℝ) : Prop :=
  ∃ t : Hy ℝ, LensPatch foc Ψ t ∧ Ev (r < t)

variable {foc : Hy Focus}

omit [Fact Scale.Ok] in
theorem MarkRadius.shape {Ψ : Hy Clip} (mark : MarkRadius foc Ψ r) :
    ShapeOK foc :=
  let ⟨_,j,_⟩ := mark
  j.shape

omit [Scale] [Fact Scale.Ok] in
private theorem JointPatch.smaller (p : JointPatch f g η r)
    {t : Hy ℝ} (ht : Radius t) (le : Ev (t ≤ r)) : JointPatch f g η t where
  toRadius := ht
  size := filter_all _ => (¡le).trans ¡p.size
  correct := filter_all _ => fun z hz => (¡p.correct) z (hz.trans ¡le)
  jet z hz := p.jet z (filter_all _ => (¡hz).trans ¡le)

omit [Fact Scale.Ok] in
theorem Against.ranked (h : Against f g)
    (rank : 1 ≲[ly] pd 2 (pd 2 (g.diff f)) 0) (hy : Radius η) :
    ∃ r : Hy ℝ, JointPatch f g η r ∧ RankRadius (g.diff f) r := by
  obtain ⟨r,p⟩ := h.patch hy
  obtain ⟨t,st,pt,rt⟩ := exists_rankRadius
    (fun z hz => (h.jet.halo hz.1).of_le (by upar)) rank
  exact ⟨_, p.smaller (p.min ⟨st,pt⟩) (.of_forall (min_le_left ..)),
    fun z y hz hy => rt z y
      (hz.mono fun e => (le_min_iff.mp e).2) (hy.mono fun e => (le_min_iff.mp e).2)⟩

theorem Against.marked (h : Against f g) (like : LensLike foc (g.diff f))
    (sh : ShapeOK foc) (hy : Radius η) :
    ∃ r : Hy ℝ, JointPatch f g η r ∧ MarkRadius foc (g.diff f) r := by
  obtain ⟨r,p⟩ := h.patch hy
  obtain ⟨t,st,pt,lt⟩ := like.patch sh scaleOk
  exact ⟨_, p.smaller (p.min ((Radius.mk st pt).div zero_lt_two)) (.of_forall (min_le_left ..)),
    t, lt, pt.mono fun a => (min_le_right ..).trans_lt (half_lt_self a)⟩

namespace JointPatch

variable (p : JointPatch f g η r) (pk : Pitch k K)
include p pk

theorem ranked (rank : RankRadius (g.diff f) r)
    (s : Stop r 1 1 χ) (v : Hy ℝ) :
    LensGain k K 1 1 χ (g.diff f) v (√K)⁻¹ :=
  rank.gain pk (p.surface s pk) s.small (fun z _ => by
    simpa only [one_mul] using s.taper .rfl z) v

variable (mark : MarkRadius foc (g.diff f) r) (s : Stop r U Y χ)
include mark s

theorem marked {R v : Hy ℝ} (hed : Hedge K R) (low : dust k ≲[sub] R)
    (b : ∀ z : Hy (V 3), Ev (z ∈ tsupport χ) → CloseLabel k v (z 0) →
      R ≲[sub] foc.hard z + dust k ∧ R ≲[sub] U) :
    LensGain k K R Y χ (g.diff f) v (K*R)⁻¹ := by
  obtain ⟨t,j,lt⟩ := mark
  refine Marked.gain ⟨⟨t,j,?_⟩,hed,low,s.side,?_⟩ pk (p.surface s pk)
  · exact filter_all _ => fun z hz => ((¡s.small) z hz).trans_lt ¡lt
  · exact fun hz cl => ⟨(b _ hz cl).1,s.taper (b _ hz cl).2 _⟩

theorem base (v : Hy ℝ) :
    LensGain k K (dust k) Y χ (g.diff f) v (K*dust k)⁻¹ :=
  p.marked pk mark s pk.dust_hedge .rfl fun z _ _ =>
    ⟨by ugrow [mark.shape.hard_nonneg z,pk.dust_hedge.pos],
      .trans (scaleOk.rpow_le (by upar [pk.floor])) s.widthU.low⟩

theorem bonus {v Z : Hy ℝ} (zp : Ev (0 < Z)) (high : Z ≲[sub] 1)
    (b : ∀ z : Hy (V 3), Ev (z ∈ tsupport χ) → CloseLabel k v (z 0) →
      Z ≲[sub] foc.hard z ∧ Z ≲[sub] U) :
    ∃ R m : Hy ℝ, LensGain k K R Y χ (g.diff f) v m ∧ m ≲[sub] (K*Z)⁻¹ := by
  rcases sub.total Z (dust k) with le|le
  · exact ⟨_,_,p.base pk mark s v,by ugrow [zp,le]⟩
  refine ⟨_, _, p.marked pk mark s ⟨zp,pk.dust_hedge.low.trans le,high⟩ le ?_, .rfl⟩
  intro z hz cl
  exact ⟨(b z hz cl).1.trans (by ugrow [mark.shape.hard_nonneg z,pk.dust_hedge.pos]),
    (b z hz cl).2⟩

end JointPatch

/-! ## Locality -/

omit [Scale] [Fact Scale.Ok]

@[local_rule] theorem local_radius : Local YY Radius := by
  local_fields
  show_local

@[local_rule] theorem local_port :
    Local YY (fun x : Hy (ℝ × Face × ℝ × (V 3 → V 3)) =>
      @Port ⟨x.1⟩ x.2.1 x.2.2.1 x.2.2.2) := by
  local_fields
  show_local

@[local_rule] theorem local_jetAt_yy {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Local YY (fun x : Hy (ℕ × ℝ × (E → F) × E) => JetAt ly x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  local_fields
  show_local

@[local_rule] theorem local_jointPatch :
    Local YY (fun x : Hy (Face × Face × ℝ × ℝ) =>
      JointPatch x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  local_fields
  show_local

@[local_rule] theorem local_rankRadius :
    Local YY (fun x : Hy (ℝ × Clip × ℝ) => @RankRadius ⟨x.1⟩ x.2.1 x.2.2) := by
  show_local

@[local_rule] theorem local_shape :
    Local YY (fun x : Hy (ℝ × Focus) => @ShapeOK ⟨x.1⟩ x.2) := by
  local_fields
  show_local

@[local_rule] theorem local_lensPatch :
    Local YY (fun x : Hy (ℝ × Focus × Clip × ℝ) =>
      @LensPatch ⟨x.1⟩ x.2.1 x.2.2.1 x.2.2.2) := by
  local_fields
  show_local

@[local_rule] theorem local_markRadius :
    Local YY (fun x : Hy (ℝ × Focus × Clip × ℝ) =>
      @MarkRadius ⟨x.1⟩ x.2.1 x.2.2.1 x.2.2.2) := by
  show_local

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Paths
