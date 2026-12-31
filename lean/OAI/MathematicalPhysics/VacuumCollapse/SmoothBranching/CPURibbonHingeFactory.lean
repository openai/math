module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPURibbonFactory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EqJet
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll

/-!
# Factories for hinge laws

Kinematic lemmas on logic and write gates. For logic the phase-coordinate
map is a chart; for write the replacement maps (input coordinate exchanged
for red one) are charts. There is a quadratic lower bound on all inputs
even in the latter case, by the signed relation to second order.

* `Logic.make`, `Writes.make`: build all hinge properties given primary
  properties.
* `Face.Touch`: exact phase jet agreement with identical center and side.
  `Logic.touch`, `Writes.touch`: transfer hinge properties along touchings.
  For Logic the inverse charts also have exact jet agreement.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

public section

noncomputable section

open scoped FilterAll Ultra.Grow
open Ultra Filter Topology
open scoped FastInstances FastInstances.Normed ContDiff

/-! ### A few patch helpers -/

namespace Ultra.OnPatch
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {k : ℕ} {x y : Hy E}
open Ultra.Budget (level)

lemma of_scale_bound {a b : Hy (E → ℝ)}
    (h : ∀ y : Hy E, ‖y - x‖ ≺[level k] 1 → a y ≲[level k] b y) :
    OnPatch k x (fun y => a y ≲[level k] b y) := by
  obtain ⟨r, C, hr, hC, hp, ht⟩ := uniform (d := fun y => ‖y - x‖)
    (a := fun y => a y / b y) (p := fun y => a y / b y * b y = a y)
    (fun y hy => by
      refine ⟨?_, by ugrow [h y hy]⟩
      by_cases hn : Ev (a y = 0)
      · exact hn.mono fun hi => by rw [hi, zero_div, zero_mul]
      · exact ((h y hy).nz (ev_not.mpr hn)).mono (div_mul_cancel₀ _))
  simp only [abs_norm] at ht
  refine ⟨_, hr, hp, fun y hy => ?_⟩
  have he : Ev (a y / b y * b y = a y) := filter_all _ => ((¡ht) y ¡hy).1
  have hb : a y / b y ≲[level k] 1 :=
    (Budget.bound_one _).mpr ⟨C, hC, filter_all _ => ((¡ht) y ¡hy).2⟩
  ugrow [he, hb]

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

private lemma flat_est {n : ℕ} {x y : E} {f : E → F} {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ z ∈ segment ℝ x y, ContDiffAt ℝ n f z ∧ jnorm n f z ≤ C)
    (h0 : jnorm (n-1) f x = 0) : ‖f y‖ ≤ C * ‖y - x‖ ^ n := by
  have hs (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : x + t • (y - x) ∈ segment ℝ x y := by
    rw [segment_eq_image']
    exact ⟨t, ht, rfl⟩
  conv_lhs => rw [← add_sub_cancel x y]
  refine (Taylor.norm_le_flat (f := fun z => f (x+z)) (x := y-x) (n := n) (C := C) ?_ ?_ ?_).trans
    (div_le_self (by positivity) (Nat.one_le_cast.mpr n.factorial_pos))
  · exact fun t ht => (h _ (hs t ht)).1.comp (f := fun z => x+z) _ (by fun_prop)
  · intro t ht
    rw [iteratedFDeriv_comp_add_left]
    exact (iteratedFDeriv_le_jnorm le_rfl).trans (h _ (hs t ht)).2
  · intro j hj
    rw [iteratedFDeriv_comp_add_left, add_zero]
    exact norm_le_zero_iff.mp (jnorm_le_iff.mp h0.le _ (by omega))

lemma flat {n : Hy ℕ} {f : Hy (E → F)}
    (h : OnPatch k x (JetAt (level k) n 1 f)) (h0 : Ev (jnorm (n-1) f x = 0))
    (hy : ‖y - x‖ ≺[level k] 1) :
    ‖f y‖ ≲[level k] ‖y - x‖ ^ n := by
  obtain ⟨C, hC, hp, ht⟩ := jetAt_uniform (level k) (· ∈ segment ℝ x y)
    (fun _ => n) (fun _ => 1) (fun _ => f) (fun z => z)
    fun z hz => h.halo (halo_segment (CPU.FacePatch.small_self _) hy hz)
  simp only [abs_one, mul_one] at ht
  exact Move.Est.major (filter_all _ => flat_est (¡hp).le ¡ht ¡h0) (hC.mul_left .rfl)

end Ultra.OnPatch

/-! ### Jet identities -/

namespace CPU.HingeJet
open SmoothBranching.Extensions
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ} {f g : E → F} {x : E}

lemma jzero (h : EqJet n f g x) : jnorm n (f - g) x = 0 := by
  refine le_antisymm (jnorm_le_iff.mpr (fun j hj => ?_)) (jnorm_nonneg ..)
  rw [iteratedFDeriv_sub_apply (h.of_le hj).left (h.of_le hj).right, h.eq _ hj,
    sub_self, norm_zero]

lemma of_jzero (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x)
    (h : jnorm n (f - g) x = 0) : EqJet n f g x := by
  refine ⟨hf, hg, fun j hj => ?_⟩
  have he := norm_le_zero_iff.mp (jnorm_le_iff.mp h.le _ hj)
  have hle : (j : ℕ∞ω) ≤ n := by exact_mod_cast hj
  rwa [iteratedFDeriv_sub_apply (hf.of_le hle) (hg.of_le hle), sub_eq_zero] at he

lemma jacmat_eq {a b : ℕ} {x : V a} {f g : V a → V b} (h : EqJet n f g x) (hn : 1 ≤ n) :
    jacmat f x = jacmat g x := by simp only [jacmat, pd, h.fderiv_eq hn]

lemma inv {f₀ : E → F} {g g₀ : F → E} {y : F}
    (h : EqJet n f f₀ x) (cg : ContDiffAt ℝ n g y) (cg₀ : ContDiffAt ℝ n g₀ y)
    (hy : g y = x) (rr : ∀ᶠ z in 𝓝 y, f (g z) = z)
    (ll : ∀ᶠ z in 𝓝 x, g₀ (f₀ z) = z) :
    EqJet n g g₀ y := by
  subst x
  refine ((EqJet.refl cg₀).comp_of_eq (h.comp (EqJet.refl cg)) rr.self_of_nhds).symm.congr ?_ ?_
  · exact cg.continuousAt.eventually (ll.mono fun _ hz => hz.symm)
  · exact rr.mono fun z hz => congrArg g₀ hz.symm

open scoped Matrix.Norms.Elementwise in
lemma det_abs {f g : V 4 → V 4} {x : V 4} (h : EqJet n f g x) (hn : 1 ≤ n)
    (he : (fderiv ℝ f x).det ≠ 0) :
    EqJet (n-1) (fun z => |(fderiv ℝ f z).det|) (fun z => |(fderiv ℝ g z).det|) x := by
  have h' := (h.of_le (Nat.sub_add_cancel hn).le).fderiv
  simp only [FaceJac.fderiv_det_eq] at he ⊢
  have hj : EqJet (n-1) (jacmat f) (jacmat g) x :=
    h'.clm (matCL 4 4).symm.toContinuousLinearMap
  have ht := (hj.post contDiffAt_id.matrix_det)
  refine ht.post (g := fun z => |z|) ?_
  rcases lt_or_gt_of_ne he with e|e
  · exact contDiffAt_id.neg.congr_of_eventuallyEq
      ((gt_mem_nhds e).mono fun _ => abs_of_neg)
  · exact contDiffAt_id.congr_of_eventuallyEq
      ((lt_mem_nhds e).mono fun _ => abs_of_pos)

lemma tx_eq {f f' : E → ℝ} {g g' : E → V n} {k : ℕ}
    (hf : EqJet k f f' x) (hg : EqJet k g g' x) :
    EqJet k (fun z => tx (f z) (g z)) (fun z => tx (f' z) (g' z)) x :=
  (hf.prodMk hg).post (g := fun p => tx p.1 p.2)
    (contDiffAt_id.fst.tx contDiffAt_id.snd)

lemma chart {f g : Face} {x : V 4} (hc : f.center = g.center)
    (hp : EqJet n f.phase g.phase x) (hs : EqJet n f.side g.side (sp x)) :
    EqJet n f.chart g.chart x := by
  unfold Face.chart
  rw [hc]
  exact tx_eq (.refl (((contDiff_apply ℝ ℝ 0).contDiffAt).sub contDiffAt_const))
    (tx_eq hp (hs.comp (.refl contDiffAt_id.sp)))

end CPU.HingeJet

/-! ### Touching faces -/

namespace CPU
open Param Ultra FacePatch

local notation "yc" => Budget.level YY

namespace Face

structure Touch (f g : Hy Face) : Prop where
  left : SharpFace f
  right : SharpFace g
  center : Ev (f.center = g.center)
  side : Ev (f.side = g.side)
  jzero : Ev (jnorm J (f.phase - g.phase) f.center = 0)

namespace Touch
variable {f g : Hy Face} (h : Touch f g)
include h

lemma phase : Ev (EqJet J f.phase g.phase f.center) :=
  filter_all _ => HingeJet.of_jzero ¡(h.left.phase.center.cd)
    (by rw [¡(h.center)]; exact ¡(h.right.phase.center.cd)) ¡(h.jzero)

lemma chart : Ev (EqJet J f.chart g.chart f.center) :=
  filter_all _ => HingeJet.chart ¡(h.center) ¡(h.phase)
    (by rw [← ¡(h.side)]; exact EqJet.refl ¡(h.left.side.center.cd))

lemma loc : Ev (EqJet J f.loc g.loc (f.chart f.center)) := by
  have hs := h.left.chart_center
  exact filter_all _ => HingeJet.inv ¡(h.chart)
    ¡(h.left.loc_cd.halo_zero hs) ¡(h.right.loc_cd.halo_zero hs)
    ¡(h.left.left.center) ¡(h.left.right_germ.halo_zero hs)
    (by rw [¡(h.center)]; exact ¡(h.right.left_germ.center))

lemma loc_zero (hz : Ev (f.phase f.center = 0)) : Ev (EqJet J f.loc g.loc 0) :=
  filter_all _ => by
    simpa only [Face.chart, Face.uv, sub_self, ¡hz, ¡(h.left.side_center), tx_zero_zero]
      using ¡(h.loc)

lemma symm : Touch g f :=
  ⟨h.right, h.left, h.center.mono Eq.symm, h.side.mono Eq.symm,
    filter_all _ => by rw [← ¡(h.center)]; exact HingeJet.jzero (¡(h.phase)).symm⟩

end Touch

end Face

/-! ### A chart factory -/

namespace Hinge

structure Inputs (h : Hy Hinge) : Prop where
  arm_in (i : Hy (Fin 4)) : SharpFace (h.arm (some i))
  center_in : Ev (∀ i, (h.arm (some i)).center = h.mark)
  U_zero : Ev (h.U h.mark = 0)

variable {h : Hy Hinge}

lemma Ingress.inputs (hi : Ingress h) : Inputs h :=
  ⟨hi.arm_in, hi.center_in, hi.U_zero⟩

lemma Inputs.U (hi : Inputs h) : OnPatch YY h.mark (JetAt yc J 1 h.U) :=
  .of_jet fun _ hx => .pi fun i =>
    (patch_congr (hi.arm_in i).phase (hi.center_in.mono fun hc => hc i)).halo hx

namespace Shop

lemma same_congr {b : Budget} {x y z : Hy ℝ} (h : x ≐[b] z) (he : Ev (x = y)) :
    y ≐[b] z := by ugrow [h, he]

structure Chart (x : Hy (V 4)) (f : Hy (V 4 → V 4)) : Prop where
  jet : OnPatch YY x (JetAt yc J 1 f)
  zero : Ev (f x = 0)
  det : (jacmat f x).det ≐[yc] 1

namespace Chart
open RootPatch (sub0)
variable {x y : Hy (V 4)} {f : Hy (V 4 → V 4)} (c : Chart x f)
include c

lemma inverse : InversePatch J (fun v => f (x + v)) (nearRoot (fun v => f (x + v))) := by
  refine inverse_patch J_std ((Std.const (k := 0) 1).lt_giant (by decide)) (fun v hv =>
    JetAt.comp_add_left _ (c.jet.halo (by simpa only [add_sub_cancel_left] using hv))) ?_ ?_
  · exact small_congr RootPatch.zero (c.zero.mono fun e => by rw [add_zero, e])
  · simpa only [jacmat, pd, fderiv_comp_add_left, add_zero] using c.det

lemma gap (hy : ‖y - x‖ ≺[yc] 1) : ‖f y‖ ≐[yc] ‖y - x‖ := by
  have h := c.inverse.gap hy RootPatch.zero
  simp only [add_sub_cancel, add_zero, sub_zero] at h
  exact same_congr h (c.zero.mono fun e => by rw [e, sub_zero])

lemma pinch : OnPatch YY x (fun y => ‖y - x‖ ^ 2 ≲[yc] ‖f y‖) :=
  .of_scale_bound (a := fun y => ‖y-x‖ ^ 2) (b := fun y => ‖f y‖)
    fun y hy => by ugrow [c.gap hy, hy]

end Chart

/-! ### Logic -/

structure ForLogic (h : Hy Hinge) : Prop extends Inputs h where
  arm_out : SharpFace (h.arm none)
  center_out : Ev ((h.arm none).center = h.mark)
  phase_out : Ev ((h.arm none).phase h.mark = 0)
  det : (jacmat h.U h.mark).det ≐[yc] 1

namespace ForLogic
variable (hhg : ForLogic h)
include hhg

lemma chart : Chart h.mark h.U := ⟨hhg.U, hhg.U_zero, hhg.det⟩

lemma inverse : InversePatch J (fun x => h.U (h.mark + x)) h.offset := hhg.chart.inverse

lemma offset_zero : Ev (h.offset 0 = 0) :=
  filter_all _ => by simpa only [add_zero, ¡(hhg.U_zero)] using ¡(hhg.inverse.left.center)

lemma point_zero : Ev (h.point 0 = h.mark) :=
  hhg.offset_zero.mono fun hi => by rw [point, hi, add_zero]

lemma patch_zero : Ev (h.patch 0 = 0) :=
  filter_all _ => by
    rw [patch, ¡(hhg.point_zero), Face.chart, Face.uv, ¡(hhg.phase_out),
      ← ¡(hhg.center_out), ¡(hhg.arm_out.side_center), sub_self, tx_zero_zero, tx_zero_zero]

lemma left : OnPatch YY h.mark (fun x => Ev (h.point (h.U x) = x)) :=
  (hhg.inverse.left.pull (f := fun x => x - h.mark) fun _ hx =>
    RootPatch.sub0.mpr hx).mono fun x hx => hx.mono fun hi => by
      rw [add_sub_cancel] at hi
      rw [point, hi, add_sub_cancel]

lemma right : OnPatch YY 0 (fun u : Hy (V 4) => Ev (h.U (h.point u) = u)) :=
  hhg.inverse.right

lemma pull {p : Hy (V 4) → Prop} (hp : OnPatch YY (h.arm none).center p) :
    OnPatch YY 0 (fun u : Hy (V 4) => p (h.point u)) :=
  (patch_congr hp hhg.center_out).pull (f := h.point) fun _ hu => by
    simp only [point, add_sub_cancel_left]
    exact hhg.inverse.small (RootPatch.sub0.mp hu)

lemma unpack : OnPatch YY 0 (fun u : Hy (V 4) => Ev ((h.arm none).loc (h.patch u) = h.point u)) :=
  hhg.pull hhg.arm_out.left

lemma patch_right : OnPatch YY 0 (fun z : Hy (V 4) =>
    Ev (h.patch (h.U ((h.arm none).loc z)) = z)) :=
  (hhg.arm_out.right.and (hhg.arm_out.pull_loc
    (patch_congr hhg.left (hhg.center_out.mono Eq.symm)))).mono
    fun _ hx => filter_all _ => by rw [patch, ¡(hx.2), ¡(hx.1)]

lemma patch_jet : OnPatch YY 0 (JetAt yc J 1 h.patch) :=
  (hhg.inverse.jet.and (hhg.pull hhg.arm_out.chart)).mono
    fun _ hu => hu.1.comp_left (JetAt.comp_add_left h.mark hu.2) J_closed

lemma patch_det : OnPatch YY 0 (fun u : Hy (V 4) =>
    (jacmat h.patch u).det ≐[yc] 1) := by
  refine ((hhg.inverse.diff.and hhg.inverse.det).and
    (hhg.pull (hhg.arm_out.chart_diff.and hhg.arm_out.chart_det))).mono ?_
  rintro u ⟨⟨di, deti⟩, do', deto⟩
  have ht : (jacmat (h.arm none).chart (h.point u)).det *
      (jacmat h.offset u).det ≐[yc] 1 := by ugrow [deti, deto]
  apply same_congr ht
  filter_upwards [di, do'] with i di do'
  have de : DifferentiableAt ℝ h.point u := di.const_add _
  have e : jacmat h.point u = jacmat h.offset u := by
    unfold point jacmat pd
    rw [fderiv_const_add]
  change _ = (jacmat ((h.arm none).chart ∘ h.point) u).det
  rw [jacmat_comp do' de, Matrix.det_mul, e]

open scoped Matrix.Norms.Elementwise in
lemma jac_jet : OnPatch YY 0 (JetAt yc (J - 1) 1 h.jac) := by
  refine (hhg.patch_jet.and hhg.patch_det).mono fun u hu => ?_
  unfold jac
  simp only [FaceJac.fderiv_det_eq]
  exact (((hu.1.of_le (one_le_J.mono fun hj => (Nat.sub_add_cancel hj).le)).jacmat).det
    (J_closed.of_le (.of_forall (Nat.sub_le ..)))).abs (by ugrow [hu.2])

lemma jac_unit : OnPatch YY 0 (fun u : Hy (V 4) => h.jac u ≐[yc] 1) :=
  hhg.patch_det.mono fun _ hu => by
    simp only [jac, FaceJac.fderiv_det_eq]
    ugrow [hu]

lemma logic : Logic h where
  arm_in := hhg.arm_in
  center_in := hhg.center_in
  U_zero := hhg.U_zero
  U := hhg.U
  pinch := hhg.chart.pinch
  arm_out := hhg.arm_out
  center_out := hhg.center_out
  phase_out := hhg.phase_out
  det := hhg.det
  offset_zero := hhg.offset_zero
  point_zero := hhg.point_zero
  patch_zero := hhg.patch_zero
  left := hhg.left
  right := hhg.right
  unpack := hhg.unpack
  patch_left := (hhg.unpack.and hhg.right).mono fun _ hx =>
    filter_all _ => by rw [¡(hx.1), ¡(hx.2)]
  patch_right := hhg.patch_right
  offset := hhg.inverse.jet
  patch := hhg.patch_jet
  jac := hhg.jac_jet
  jac_unit := hhg.jac_unit

end ForLogic

end Shop

theorem Logic.make (hi : Inputs h)
    (arm_out : SharpFace (h.arm none))
    (center_out : Ev ((h.arm none).center = h.mark))
    (phase_out : Ev ((h.arm none).phase h.mark = 0))
    (det : (jacmat h.U h.mark).det ≐[yc] 1) :
    Logic h :=
  Shop.ForLogic.logic ⟨hi, arm_out, center_out, phase_out, det⟩

/-! ### Write pinch -/

namespace Shop

def signedCL : V 4 →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  { toFun := fun v => ∑ i, Hb.sign i * v i
    map_add' := by intros; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    map_smul' := by
      intros; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm .. }

def replaceCL (i : Fin 4) : (V 4 × ℝ) →L[ℝ] V 4 := LinearMap.toContinuousLinearMap
  { toFun := fun p => Function.update p.1 i p.2
    map_add' := by
      intro p q
      ext j
      rcases eq_or_ne j i with rfl | h <;> simp [*]
    map_smul' := by
      intro c p
      ext j
      rcases eq_or_ne j i with rfl | h <;> simp [*] }

structure ForWrites (h : Hy Hinge) (r : Hy RedFuse) : Prop extends Inputs h where
  signed : Ev (jnorm J (fun x => h.signed x - r.a * r.V x * r.T x) h.mark = 0)
  match_T : Ev (jnorm J (fun x => r.T x - (h.U x 0 + r.V x * r.B x)) h.mark = 0)
  V_zero : Ev (r.V h.mark = 0)
  Y_zero : Ev (r.Y h.mark = 0)
  T_zero : Ev (r.T h.mark = 0)
  B_unit : r.B h.mark ≐[yc] 1
  a_pos : Ev (0 < r.a)
  a_unit : r.a ≐[yc] 1
  replace (i : Hy (Fin 4)) :
    (jacmat (fun x => Function.update (h.U x) i (r.V x)) h.mark).det ≐[yc] 1
  det : (jacmat r.chart h.mark).det ≐[yc] 1
  V : OnPatch YY h.mark (JetAt yc J 1 r.V)
  Y : OnPatch YY h.mark (JetAt yc J 1 r.Y)
  T : OnPatch YY h.mark (JetAt yc J 1 r.T)
  B : OnPatch YY h.mark (JetAt yc J 1 r.B)

variable {r : Hy RedFuse} {x : Hy (SmoothBranching.V 4)}

lemma flat3 {f : Hy (V 4 → ℝ)} (hx : ‖x - h.mark‖ ≺[yc] 1)
    (h0 : Ev (jnorm J f h.mark = 0)) (hj : OnPatch YY h.mark (JetAt yc J 1 f)) :
    f x ≲[yc] ‖x - h.mark‖ ^ 3 := by
  have hj3 : Ev (3 ≤ J) := (Std.const (k := 0) 2).lt_giant (by decide)
  have h0' : Ev (jnorm (3-1) f h.mark = 0) := by
    filter_upwards [h0, hj3] with i h0 hj3
    exact le_antisymm ((jnorm_mono (by omega)).trans h0.le) (jnorm_nonneg ..)
  have he := (hj.mono fun _ hz => hz.of_le hj3).flat h0' hx
  simp only [Real.norm_eq_abs] at he
  ugrow [he]

lemma jet_prod {f g : Hy (V 4 → ℝ)} (hf : JetAt yc J 1 f x) (hg : JetAt yc J 1 g x) :
    JetAt yc J 1 (fun z => f z * g z) x := by
  simpa only [mul_one] using hf.mul hg J_closed

namespace ForWrites
variable (hw : ForWrites h r)
include hw

lemma chart (i : Fin 4) :
    Chart h.mark (fun x => replaceCL i (h.U x, r.V x)) where
  jet := (hw.U.and hw.V).mono fun _ hx => (hx.1.prodMk hx.2).map (replaceCL i)
  zero := filter_all _ => by rw [¡(hw.U_zero), ¡(hw.V_zero)]; exact map_zero _
  det := hw.replace i

lemma approx_signed (hx : ‖x - h.mark‖ ≺[yc] 1) :
    h.signed x - r.a * r.V x * r.T x ≲[yc] ‖x - h.mark‖ ^ 3 := by
  refine flat3 hx hw.signed ((hw.U.and (hw.V.and hw.T)).mono fun y hy => ?_)
  have ha : ‖r.a‖ ≲[yc] 1 := by
    simp only [Real.norm_eq_abs]
    ugrow [hw.a_unit]
  exact (hy.1.map signedCL).sub (jet_prod (jet_prod (.const ha) hy.2.1) hy.2.2)

lemma approx_T (hx : ‖x - h.mark‖ ≺[yc] 1) :
    r.T x - (h.U x 0 + r.V x * r.B x) ≲[yc] ‖x - h.mark‖ ^ 3 :=
  flat3 hx hw.match_T ((hw.T.and (hw.U.and (hw.V.and hw.B))).mono fun _ hy =>
    hy.1.sub ((hy.2.1.apply 0).add (jet_prod hy.2.2.1 hy.2.2.2)))

lemma B_near (hx : ‖x - h.mark‖ ≺[yc] 1) : r.B x ≐[yc] 1 := by
  have hs : ‖r.B x - r.B h.mark‖ ≺[yc] 1 :=
    halo_map_jet (fun _ hz => (hw.B.halo hz).of_le one_le_J) (small_self _) hx
  simp only [Real.norm_eq_abs] at hs
  ugrow [hw.B_unit, hs]

lemma V_forced (hx : ‖x - h.mark‖ ≺[yc] 1) (hu : ‖h.U x‖ ≺[yc] ‖x - h.mark‖) :
    ‖x - h.mark‖ ≲[yc] r.V x := by
  have hg := ((hw.chart 0).gap hx).2.trans (FaceJac.clm_bound _)
  change _ ≲[yc] max ‖h.U x‖ |r.V x| at hg
  by_cases he : Ev (‖h.U x‖ ≤ |r.V x|)
  · have hm := he.mono fun hi => max_eq_right hi
    ugrow [hg, hm]
  · have hm := (ev_not.mpr he).mono fun hi => max_eq_left (le_of_not_ge hi)
    ugrow [hg, hm, hu]

lemma pinch_halo (hx : ‖x - h.mark‖ ≺[yc] 1) : ‖x - h.mark‖ ^ 2 ≲[yc] ‖h.U x‖ := by
  by_contra hn
  change ‖h.U x‖ ≺[yc] ‖x - h.mark‖ ^ 2 at hn
  have hu : ‖h.U x‖ ≺[yc] ‖x - h.mark‖ := by ugrow [hn, hx]
  have hv := hw.V_forced hx hu
  have hs : h.signed x ≲[yc] ‖h.U x‖ := by
    have : |h.signed x| ≲[yc] ‖h.U x‖ := FaceJac.clm_bound signedCL
    ugrow [this]
  have ht : r.T x ≺[yc] ‖x - h.mark‖ := by ugrow [hw.approx_signed hx, hw.a_unit, hs, hx, hv, hn]
  have hi : h.U x 0 ≲[yc] ‖h.U x‖ := by
    have : |h.U x 0| ≲[yc] ‖h.U x‖ :=
      FaceJac.clm_bound (u := h.U x) ((.proj 0) : SmoothBranching.V 4 →L[ℝ] ℝ)
    ugrow [this]
  have he : r.V x ≺[yc] ‖x - h.mark‖ := by
    ugrow [hw.approx_T hx, hw.B_near hx, hx, hu, ht, hi]
  exact he hv

lemma pinch : OnPatch YY h.mark (fun x => ‖x - h.mark‖ ^ 2 ≲[yc] ‖h.U x‖) :=
  .of_scale_bound (a := fun x => ‖x - h.mark‖ ^ 2) (b := fun x => ‖h.U x‖)
    fun _ => hw.pinch_halo

lemma writes : Writes h r where
  arm_in := hw.arm_in
  center_in := hw.center_in
  U_zero := hw.U_zero
  U := hw.U
  pinch := hw.pinch
  signed := hw.signed
  match_T := hw.match_T
  V_zero := hw.V_zero
  Y_zero := hw.Y_zero
  T_zero := hw.T_zero
  B_unit := hw.B_unit
  a_pos := hw.a_pos
  a_unit := hw.a_unit
  replace := hw.replace
  det := hw.det
  V := hw.V
  Y := hw.Y
  T := hw.T
  B := hw.B

end ForWrites

end Shop

theorem Writes.make {r : Hy RedFuse} (hi : Inputs h)
    (signed : Ev (jnorm J (fun x => h.signed x - r.a * r.V x * r.T x) h.mark = 0))
    (match_T : Ev (jnorm J (fun x => r.T x - (h.U x 0 + r.V x * r.B x)) h.mark = 0))
    (V_zero : Ev (r.V h.mark = 0))
    (Y_zero : Ev (r.Y h.mark = 0))
    (T_zero : Ev (r.T h.mark = 0))
    (B_unit : r.B h.mark ≐[yc] 1)
    (a_pos : Ev (0 < r.a))
    (a_unit : r.a ≐[yc] 1)
    (replace : ∀ i : Hy (Fin 4),
       (jacmat (fun x => Function.update (h.U x) i (r.V x)) h.mark).det ≐[yc] 1)
    (det : (jacmat r.chart h.mark).det ≐[yc] 1)
    (V : OnPatch YY h.mark (JetAt yc J 1 r.V))
    (Y : OnPatch YY h.mark (JetAt yc J 1 r.Y))
    (T : OnPatch YY h.mark (JetAt yc J 1 r.T))
    (B : OnPatch YY h.mark (JetAt yc J 1 r.B)) :
    Writes h r :=
  Shop.ForWrites.writes ⟨hi, signed, match_T, V_zero, Y_zero, T_zero, B_unit,
    a_pos, a_unit, replace, det, V, Y, T, B⟩

/-! ### Hinge transfers -/

structure TouchIn (h h₀ : Hy Hinge) : Prop where
  base : Inputs h₀
  mark : Ev (h.mark = h₀.mark)
  arm (i : Hy (Fin 4)) : Face.Touch (h.arm (some i)) (h₀.arm (some i))

namespace TouchIn
variable {h₀ : Hy Hinge} (ht : TouchIn h h₀)
include ht

lemma center_in : Ev (∀ i, (h.arm (some i)).center = h.mark) :=
  ev_forall.mpr fun i => filter_all _ =>
    by rw [¡((ht.arm i).center), ¡(ht.mark), ¡(ht.base.center_in)]

lemma U : Ev (EqJet J h.U h₀.U h.mark) := by
  have he : Ev (∀ i, EqJet J (h.arm (some i)).phase (h₀.arm (some i)).phase h.mark) :=
    ev_forall.mpr fun i => filter_all _ =>
      by simpa only [¡(ht.center_in)] using ¡((ht.arm i).phase)
  exact he.mono fun he => EqJet.pi he

lemma signed : Ev (EqJet J h.signed h₀.signed h.mark) :=
  ht.U.mono fun e => e.clm Shop.signedCL

lemma inputs : Inputs h :=
  ⟨fun i => (ht.arm i).left, ht.center_in,
    filter_all _ => by rw [(¡(ht.U)).value, ¡(ht.mark), ¡(ht.base.U_zero)]⟩

end TouchIn
variable {h₀ : Hy Hinge}

theorem Writes.touch {r : Hy RedFuse} (hw : Writes h₀ r) (mark : Ev (h.mark = h₀.mark))
    (arm_in : ∀ i : Hy (Fin 4), Face.Touch (h.arm (some i)) (h₀.arm (some i))) :
    Writes h r := by
  have ht : TouchIn h h₀ := ⟨hw.inputs, mark, arm_in⟩
  have he := mark.mono Eq.symm
  have cv := hw.V.center.cd
  have ct := hw.T.center.cd
  have cb := hw.B.center.cd
  refine Writes.make ht.inputs ?_ ?_
    (filter_all _ => by rw [¡mark, ¡(hw.V_zero)])
    (filter_all _ => by rw [¡mark, ¡(hw.Y_zero)])
    (filter_all _ => by rw [¡mark, ¡(hw.T_zero)])
    (Shop.same_congr hw.B_unit (mark.mono fun e => by rw [e]))
    hw.a_pos hw.a_unit ?_
    (Shop.same_congr hw.det (mark.mono fun e => by rw [e]))
    (patch_congr hw.V he) (patch_congr hw.Y he) (patch_congr hw.T he) (patch_congr hw.B he)
  · filter_upwards [ht.signed, mark, hw.signed, cv, ct] with i e m s cv ct
    rw [m] at e ⊢
    exact HingeJet.jzero (e.trans
      (HingeJet.of_jzero e.right ((contDiffAt_const.mul cv).mul ct) s))
  · filter_upwards [ht.U, mark, hw.match_T, cv, ct, cb] with i e m s cv ct cb
    rw [m] at e ⊢
    have e' := (e.apply 0).add (EqJet.refl (cv.mul cb))
    exact HingeJet.jzero ((HingeJet.of_jzero ct e'.right s).trans e'.symm)
  · intro i
    apply Shop.same_congr (hw.replace i)
    filter_upwards [ht.U, mark, cv, one_le_J] with j e m cv ge
    rw [m] at e ⊢
    exact congrArg _ (HingeJet.jacmat_eq ((e.prodMk (.refl cv)).clm (Shop.replaceCL i)).symm ge)

lemma Logic.inverse (hl : Logic h) :
    InversePatch J (fun x => h.U (h.mark + x)) h.offset :=
  Shop.ForLogic.inverse ⟨hl.inputs, hl.arm_out, hl.center_out, hl.phase_out, hl.det⟩

lemma Logic.offset_eq (hl : Logic h) (hl₀ : Logic h₀) (mark : Ev (h.mark = h₀.mark))
    (hu : Ev (EqJet J h.U h₀.U h.mark)) : Ev (EqJet J h.offset h₀.offset 0) := by
  have hu' : Ev (EqJet J (fun x => h.U (h.mark + x)) (fun x => h₀.U (h₀.mark + x)) 0) :=
    filter_all _ => by rw [← ¡mark]; exact (¡hu).center
  exact filter_all _ => HingeJet.inv ¡hu' ¡(hl.offset.center.cd) ¡(hl₀.offset.center.cd)
    ¡(hl.offset_zero) ¡(hl.inverse.right_germ.center) ¡(hl₀.inverse.left_germ.center)

theorem Logic.touch (hl₀ : Logic h₀) (mark : Ev (h.mark = h₀.mark))
    (arm_in : ∀ i : Hy (Fin 4), Face.Touch (h.arm (some i)) (h₀.arm (some i)))
    (arm_out : Face.Touch (h.arm none) (h₀.arm none)) :
    Logic h ∧
      Ev (jnorm J (h.offset - h₀.offset) 0 = 0) ∧
      Ev (jnorm J (h.patch - h₀.patch) 0 = 0) ∧
      Ev (jnorm (J-1) (h.jac - h₀.jac) 0 = 0) := by
  have ht : TouchIn h h₀ := ⟨hl₀.inputs, mark, arm_in⟩
  have c : Ev ((h.arm none).center = h.mark) :=
    filter_all _ => by rw [¡(arm_out.center), ¡mark, ¡(hl₀.center_out)]
  have hl : Logic h := Logic.make ht.inputs arm_out.left c
    (filter_all _ => by
      rw [← ¡c, (¡(arm_out.phase)).value, ¡c, ¡mark, ¡(hl₀.phase_out)])
    (Shop.same_congr hl₀.det (filter_all _ => by
      rw [← ¡mark, HingeJet.jacmat_eq ¡(ht.U) ¡one_le_J]))
  have off := hl.offset_eq hl₀ mark ht.U
  have ep : Ev (EqJet J h.point h₀.point 0) :=
    filter_all _ => by unfold point; rw [¡mark]; exact (EqJet.const _).add ¡off
  have e : Ev (EqJet J h.patch h₀.patch 0) :=
    filter_all _ => (¡(arm_out.chart)).comp_of_eq ¡ep (by rw [¡c, ¡(hl.point_zero)])
  refine ⟨hl, off.mono HingeJet.jzero, e.mono HingeJet.jzero, ?_⟩
  have hn : Ev (h.jac 0 ≠ 0) := by ugrow [hl.jac_unit.center]
  exact filter_all _ => HingeJet.jzero (HingeJet.det_abs ¡e ¡one_le_J (abs_ne_zero.mp ¡hn))

end Hinge

end CPU

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
