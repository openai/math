module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge.Shell.Wavelength
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced.ReducedAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cusp.Build.Probe
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching

open scoped Names

open_stabilization_methods

/-!
# Linearization in moving coordinates

* Variational calculus to transport an LC equation (the pull-back is by
  a varying family of frames). See `Regular.commute`: we pay for a first
  derivative of the equation.
* Control of smooth nonlinearities at jets, even when some entries are
  large: for instance at a safe state we use compactness on the value,
  and the quadratic structure of the nonlinearity in derivatives.
* Pointwise ledger, including Taylor arithmetic and chart calculus.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
namespace Wedge
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Wedge
open Branching.WJ SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg SmoothBranching.Ultra Filter Set SmoothBranching.Weyl Branching.Cusp SmoothBranching.Cusp Branching.Frame SmoothBranching.Ultra.Frame SmoothBranching.Frame
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.Weyl.Fast
sb_fix_matrix

namespace Capsule.Packet

variable {θ : Turf}

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma at_moving {f : ℝ → E → F} {c : ℝ → E} {x v : E} {y : F}
    (h : DifferentiableAt ℝ (Function.uncurry f) (0, x))
    (hd : HasDerivAt (fun t => f t x) y 0)
    (hc : HasDerivAt c v 0) (he : c 0 = x) :
    HasDerivAt (fun t => f t (c t)) (y + fderiv ℝ (f 0) x v) 0 := by
  subst x
  let L := fderiv ℝ (Function.uncurry f) (0, c 0)
  have h1 : y = L (1, 0) := hd.unique
    (h.hasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (t, c 0)) _
      ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _)))
  have h2 : fderiv ℝ (f 0) (c 0) v = L (0, v) :=
    DFunLike.congr_fun (h.hasFDerivAt.comp (f := fun z : E => ((0 : ℝ), z)) _ ((hasFDerivAt_const _ _).prodMk
      (hasFDerivAt_id _))).fderiv v
  rw [h1, h2, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
  exact h.hasFDerivAt.comp_hasDerivAt (f := fun t => (t, c t)) _ ((hasDerivAt_id _).prodMk hc)

private lemma swap {f : ℝ → V 4 → E} {df} {y}
    (hf : ContDiffAt ℝ 3 (Function.uncurry f) (0, y))
    (hd : ∀ᶠ z in 𝓝 y, HasDerivAt (fun t => f t z) (df z) 0) :
    HasDerivAt (fun t => j2 (f t) y) (j2 df y) 0 := by
  rw [←j2_congr (hd.mono fun z h => h.deriv)]
  exact Build.swap_j2 hf

private lemma cd_j2 {f : ℝ → V 4 → E} {z}
    (hf : ContDiffAt ℝ 3 (Function.uncurry f) z) :
    ContDiffAt ℝ 1 (fun y => j2 (f y.1) y.2) z :=
  .prodMk (.prodMk (hf.of_le (by decide)) (contDiffAt_pi.mpr fun i =>
    Jar.cd_pds (l := [i]) (hf.of_le (by simp; decide))))
    (contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => Jar.cd_pds (l := [i, j]) hf)

private lemma tangent {f : E → F} {x : E} {c : ℝ → E} {v : E}
    (hf : DifferentiableAt ℝ f x) (hd : HasDerivAt c v 0) (he : c 0 = x) :
    HasDerivAt (fun t => f (c t)) (fderiv ℝ f x v) 0 := by
  subst x
  exact hf.hasFDerivAt.comp_hasDerivAt _ hd

end

section
variable (g v : Packet θ)

def vary (t : ℝ) : Packet θ := ⟨g.i + t • v.i, g.tape⟩

lemma vary_zero : g.vary v 0 = g := by simp [vary]

private lemma dframe (y) :
    HasDerivAt (fun t => (g.vary v t).i.frame y) (v.i.frame y) 0 := by
  simpa only [one_smul] using! (((hasDerivAt_id' (0 : ℝ)).smul_const (v.i.frame y)).const_add (g.i.frame y))

lemma dchart (x) : HasDerivAt (fun t => (g.vary v t).chart x) (v.move x) 0 :=
  (txCLE 3).hasFDerivAt.comp_hasDerivAt _
    ((hasDerivAt_const _ (x 0)).prodMk (lin_hasDerivAt (Slot.lin_X (sp x)) (g.dframe v (x 0))))

abbrev backFn (a : ℕ) : Slot a × V 3 → V 3 := fun z => z.1.inv z.2

def dinv (y : V 4) : V 4 :=
  tx 0 (fderiv ℝ (backFn θ.a) (g.i.frame (y 0), sp y) (v.i.frame (y 0), 0))

lemma dinv_deriv {y : V 4} (ho : (g.i.frame (y 0)).OK) :
    HasDerivAt (fun t => (g.vary v t).inv y) (g.dinv v y) 0 := by
  have h : ContDiffAt ℝ 1 (backFn θ.a) (g.i.frame (y 0), sp y) :=
    Slot.cd_inv contDiffAt_fst contDiffAt_snd ho
  exact (txCLE 3).hasFDerivAt.comp_hasDerivAt _
    ((hasDerivAt_const _ (y 0)).prodMk (tangent (h.differentiableAt (by decide))
      ((g.dframe v (y 0)).prodMk (hasDerivAt_const _ (sp y))) (by rw [vary_zero])))

/-- Keep just positive-order jet components. -/
def skip : Jet2 (V 4) →L[ℝ] Jet2 (V 4) :=
  open ContinuousLinearMap in
  (ContinuousLinearMap.prod 0 ((snd ..).comp (fst ..))).prod (snd ..)

abbrev back (y) := skip (j2 g.inv y)
abbrev dback (y) := skip (j2 (g.dinv v) y)

abbrev State := Reduced.Param × Jet2 (Ten ℝ)

abbrev state (y : V 4) : State := (g.i.env y, j2 g.stem y)
abbrev dstate (y : V 4) : State := (0, j2 g.stem y)

lemma dlc_eq (hv : v.i.s = 0) (y) :
    g.i.dlc v.i y = fderiv ℝ Reduced.form.lin (g.state y) (v.dstate y) := by
  rw [Input.dlc, hv, show j1 (Ground.uncurry (0 : Ground PDE.Ein.Settings)) y = 0 by
    change j1 (fun _ => 0) _ = _;
    exact Prod.ext rfl (funext fun i => by change pd i (fun _ => 0) y = 0; simp [pd])]
  rfl

abbrev load (y) := (g.i.lc y, g.back y)
abbrev dload (y) := (g.i.dlc v.i y, g.dback v y)

def press (z : LC SymIx ℝ × Jet2 (V 4)) := z.1.push z.2

lemma alc_eq (x) : g.i.alc x = press (g.load (g.chart x)) := rfl

lemma cd_press : ContDiff ℝ ∞ press := LC.push_cd
end

structure Regular (g v : Packet θ) (x : V 4) : Prop where
  frame : ContDiffAt ℝ 3 g.i.frame (x 0)
  dframe : ContDiffAt ℝ 3 v.i.frame (x 0)
  ok : ∀ t, (g.i.frame t).OK
  env : ContDiffAt ℝ 1 g.i.env (g.chart x)
  fixed : v.i.s = 0
  stem : ContDiffAt ℝ 3 g.stem (g.chart x)
  dstem : ContDiffAt ℝ 3 v.stem (g.chart x)
  good : Reduced.Good (g.stem (g.chart x))

namespace Regular

variable {g v : Packet θ} {x : V 4} (h : Regular g v x)
include h

lemma chart_cd : ContDiffAt ℝ 3 g.chart x := cd_chart h.frame

private lemma path_frame (z : V 4) (hz : z 0 = x 0) :
    ContDiffAt ℝ 3 (fun p : ℝ × V 4 => (g.vary v p.1).i.frame (p.2 0)) (0, z) := by
  have hf := hz.symm ▸ h.frame
  have hd := hz.symm ▸ h.dframe
  have ht := contDiffAt_pi.mp (contDiffAt_snd (p := ((0 : ℝ), z)) (𝕜 := ℝ) (n := 3)) 0
  exact (hf.comp (f := fun p : ℝ × V 4 => p.2 0) ((0 : ℝ), z) ht).add
    (contDiffAt_fst.smul (hd.comp (f := fun p : ℝ × V 4 => p.2 0) ((0 : ℝ), z) ht))

private lemma path_chart :
    ContDiffAt ℝ 3 (fun p : ℝ × V 4 => (g.vary v p.1).chart p.2) (0, x) :=
  (txCLE 3).contDiff.contDiffAt.comp _
    ((contDiffAt_pi.mp contDiffAt_snd 0).prodMk <|
      Slot.cd_X (h.path_frame x rfl) (contDiff_sp.contDiffAt.comp _ contDiffAt_snd))

private lemma path_inv :
    ContDiffAt ℝ 3 (fun p : ℝ × V 4 => (g.vary v p.1).inv p.2) (0, g.chart x) :=
  (txCLE 3).contDiff.contDiffAt.comp _
    ((contDiffAt_pi.mp contDiffAt_snd 0).prodMk <|
      Slot.cd_inv (h.path_frame (g.chart x) rfl) (contDiff_sp.contDiffAt.comp _ contDiffAt_snd)
        (by rw [vary_zero]; exact h.ok _))

private lemma path_stem :
    ContDiffAt ℝ 3 (fun p : ℝ × V 4 => (g.vary v p.1).stem p.2) (0, g.chart x) :=
  (h.stem.comp (f := Prod.snd) ((0 : ℝ), g.chart x) contDiffAt_snd).add
    (contDiffAt_fst.smul (h.dstem.comp (f := Prod.snd) ((0 : ℝ), g.chart x) contDiffAt_snd))

private lemma path_env (t) : (g.vary v t).i.env = g.i.env := by
  have hs : (g.vary v t).i.s = g.i.s :=
    show g.i.s + t • v.i.s = g.i.s by rw [h.fixed, smul_zero, add_zero]
  unfold Input.env
  rw [hs]

private lemma path_lc :
    ContDiffAt ℝ 1 (fun p : ℝ × V 4 => (g.vary v p.1).i.lc p.2) (0, g.chart x) := by
  unfold Input.lc
  simp only [h.path_env]
  refine ContDiffAt.fun_comp (g := Reduced.form.lin) _ ((Reduced.lin_cd ?_).of_le (by decide))
    ((h.env.comp (f := Prod.snd) ((0 : ℝ), g.chart x) contDiffAt_snd).prodMk
      (cd_j2 (f := fun t => (g.vary v t).stem) h.path_stem))
  rw [vary_zero]
  exact h.good

private lemma dpath_lc :
    HasDerivAt (fun t => (g.vary v t).i.lc (g.chart x)) (g.i.dlc v.i (g.chart x)) 0 := by
  rw [g.dlc_eq v h.fixed]
  refine tangent ((Reduced.lin_cd h.good).differentiableAt (by decide))
    (c := fun t => (g.vary v t).state _) ?_ (by rw [vary_zero])
  refine HasDerivAt.prodMk ?_ (swap h.path_stem ?_)
  · simp only [h.path_env]
    exact hasDerivAt_const ..
  · exact .of_forall fun z => by simpa only [one_smul] using!
      (((hasDerivAt_id' (0 : ℝ)).smul_const (v.stem z)).const_add (g.stem z))

private lemma moving {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Packet θ → V 4 → E} {e : E}
    (hf : ContDiffAt ℝ 1 (fun p : ℝ × V 4 => F (g.vary v p.1) p.2) (0, g.chart x))
    (hd : HasDerivAt (fun t => F (g.vary v t) (g.chart x)) e 0) :
    HasDerivAt (fun t => F (g.vary v t) ((g.vary v t).chart x)) (e + g.walk v (F g ∘ g.chart) x) 0 := by
  have he : DifferentiableAt ℝ (F g) (g.chart x) := by
    rw [show F g = F (g.vary v 0) from by rw [vary_zero]]
    exact (hf.differentiableAt (by decide)).comp (f := fun z => (0, z)) _
      ((differentiableAt_const _).prodMk differentiableAt_id)
  rw [Packet.walk_comp_chart v (h.frame.differentiableAt (by decide)) h.ok he]
  simpa only [vary_zero] using at_moving (f := fun t => F (g.vary v t))
    (hf.differentiableAt (by decide)) hd (g.dchart v x) (by rw [vary_zero])

lemma d_alc :
    HasDerivAt (fun t => (g.vary v t).i.alc x)
      (fderiv ℝ press (g.load (g.chart x)) (g.dload v (g.chart x)) + g.walk v g.i.alc x) 0 := by
  refine h.moving (F := fun r => press ∘ r.load) ?_ ?_
  · exact (cd_press.contDiffAt.of_le (by decide)).comp _
      (h.path_lc.prodMk (skip.contDiff.contDiffAt.comp _ (cd_j2 (f := fun t => (g.vary v t).inv) h.path_inv)))

  · exact tangent (cd_press.contDiffAt.differentiableAt (by decide))
      (c := fun t => (g.vary v t).load (g.chart x)) (v := g.dload v _)
      (h.dpath_lc.prodMk (skip.hasFDerivAt.comp_hasDerivAt _ <|
        swap (f := fun t => (g.vary v t).inv) h.path_inv (.of_forall fun _ => g.dinv_deriv v (h.ok _))))
      (by rw [vary_zero])

lemma dalc_eq :
    g.i.dalc v.i x =
      fderiv ℝ press (g.load (g.chart x)) (g.dload v (g.chart x)) + g.walk v g.i.alc x :=
  h.d_alc.deriv

lemma dalc_deriv :
    HasDerivAt (fun t => (g.vary v t).i.alc x) (g.i.dalc v.i x) 0 := by rw [h.dalc_eq]; exact h.d_alc

end Regular

lemma align {g : Packet θ} {x : V 4} {f : V 4 → Ten ℝ}
    (ha : ContDiffAt ℝ 2 g.i.frame (x 0)) (ho : (g.i.frame (x 0)).OK)
    (hf : ContDiffAt ℝ 2 f (g.chart x)) :
    applyLC g.i.alc (f ∘ g.chart) x = applyLC g.i.lc f (g.chart x) := by
  have hc := hf.comp x (cd_chart ha)
  have hi : ContDiffAt ℝ 2 g.inv (g.chart x) := cd_unchart ha ho
  have he : g.inv (g.chart x) = x := unchart_chart ho
  have hid : (f ∘ g.chart) ∘ g.inv =ᶠ[𝓝 (g.chart x)] f := by
    have hs : ContinuousAt (fun y : V 4 => g.i.frame (y 0)) (g.chart x) :=
      ha.continuousAt.comp (x := g.chart x) (f := fun y : V 4 => y 0) (continuousAt_pi.mp continuousAt_id 0)
    exact (hs.eventually ho.eventually).mono fun _ h => congrArg _ (chart_unchart h)

  rw [applyLC, Input.alc, Input.al, LC.resid_push, applyLC, ← j2_congr hid, j2_comp (by rwa [he]) hi, he]

lemma align_back {g : Packet θ} {x : V 4} {f : V 4 → Ten ℝ}
    (ha : ContDiffAt ℝ 2 g.i.frame (x 0)) (ho : ∀ t, (g.i.frame t).OK)
    (hf : ContDiffAt ℝ 2 f x) :
    applyLC g.i.lc (f ∘ g.inv) (g.chart x) = applyLC g.i.alc f x := by
  have he : g.inv (g.chart x) = x := unchart_chart (ho _)
  rw [← align ha (ho _) (ContDiffAt.comp (f := g.inv) _ (by rwa [he]) (cd_unchart ha (ho _)))]
  rw [show (f ∘ g.inv) ∘ g.chart = f from funext fun _ => congrArg f (unchart_chart (ho _))]

namespace Regular

variable {g v : Packet θ} {x : V 4} (h : Regular g v x)
include h

private lemma op_germ {f : V 4 → Ten ℝ}
    (hf : ContDiffAt ℝ 3 f (g.chart x)) :
    applyLC g.i.alc (f ∘ g.chart) =ᶠ[𝓝 x] applyLC g.i.lc f ∘ g.chart := by
  filter_upwards [(show ContinuousAt (fun z : V 4 => z 0) x from continuousAt_pi.mp continuousAt_id 0).eventually
    (h.frame.eventually (by decide)), h.chart_cd.continuousAt.eventually (hf.eventually (by decide))]
    with y ha hf using align (ha.of_le (by decide)) (h.ok _) (hf.of_le (by decide))

lemma commute {f : V 4 → Ten ℝ} (hf : ContDiffAt ℝ 3 f (g.chart x)) :
    let u := f ∘ g.chart
    applyLC (g.i.dalc v.i) u x + applyLC g.i.alc (g.walk v u) x =
      applyLC (g.i.dlc v.i) f (g.chart x) + g.walk v (applyLC g.i.alc u) x := by
  intro u
  let r := g.vary v
  have hju : HasDerivAt (fun t => j2 (f ∘ (r t).chart) x) (j2 (g.walk v u) x) 0 := by
    refine swap (f := fun t => f ∘ (g.vary v t).chart) (ContDiffAt.comp _ ?_ h.path_chart) ?_
    · rwa [vary_zero]
    filter_upwards [(show ContinuousAt (fun z : V 4 => z 0) x from continuousAt_pi.mp continuousAt_id 0).eventually
      (h.frame.eventually (by decide)), h.chart_cd.continuousAt.eventually (hf.eventually (by decide))]
      with y ha hf
    rw [Packet.walk_comp_chart v (ha.differentiableAt (by decide)) h.ok (hf.differentiableAt (by decide))]
    exact tangent (hf.differentiableAt (by decide)) (g.dchart v y) (by rw [vary_zero])
  have lhs := ((LC.residL SymIx ℝ).hasFDerivAt.comp_hasDerivAt _ h.dalc_deriv).clm_apply hju
  dsimp [r] at lhs
  rw [vary_zero] at lhs
  refine lhs.unique ?_

  rw [walk, (h.op_germ hf).fderiv_eq]
  refine (h.moving (e := applyLC (g.i.dlc v.i) f (g.chart x))
    (F := fun r => applyLC r.i.lc f) ?_ ?_).congr_of_eventuallyEq ?_
  · exact (LC.resid_cd (I := SymIx) (K := ℝ) (n := 1)).contDiffAt.comp
      (f := fun z : ℝ × V 4 => ((g.vary v z.1).i.lc z.2, j2 f z.2)) ((0 : ℝ), g.chart x)
      (h.path_lc.prodMk ((j2_cd hf (by decide)).comp (f := Prod.snd) ((0 : ℝ), g.chart x) contDiffAt_snd))
  · exact ((LC.residL SymIx ℝ).flip (j2 f (g.chart x))).hasFDerivAt.comp_hasDerivAt _ h.dpath_lc
  · filter_upwards [(g.dframe v (x 0)).continuousAt.eventually
      (by simp only [vary_zero]; exact (h.ok (x 0)).eventually : ∀ᶠ s in 𝓝 _, Slot.OK s),
      (g.dchart v x).continuousAt.eventually (by simp only [vary_zero]; exact hf.eventually (by decide) :
        ∀ᶠ y in 𝓝 _, ContDiffAt ℝ 3 f y)] with t ho hf
    refine align (g := g.vary v t) ?_ ho (hf.of_le (by decide))
    exact (h.frame.add ((contDiffAt_const (c := t)).smul h.dframe)).of_le (by decide)

lemma commute_back {u : V 4 → Ten ℝ} (hu : ContDiffAt ℝ 3 u x) :
    applyLC (g.i.dalc v.i) u x + applyLC g.i.alc (g.walk v u) x =
      applyLC (g.i.dlc v.i) (u ∘ g.inv) (g.chart x) + g.walk v (applyLC g.i.alc u) x := by
  have hi : ContDiffAt ℝ 3 g.inv (g.chart x) := cd_unchart h.frame (h.ok _)
  have he : g.inv (g.chart x) = x := unchart_chart (h.ok _)
  have hid : (u ∘ g.inv) ∘ g.chart =u := funext fun _ => congrArg u (unchart_chart (h.ok _))
  simpa only [hid] using h.commute (f := u ∘ g.inv) (ContDiffAt.comp _ (by rwa [he]) hi)

end Regular
end Capsule.Packet

namespace Stagecraft

open Capsule Capsule.Packet
variable {B : Budget}

section
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {x : Hy E} {f : Hy (E → F →L[ℝ] G)} {g : Hy (E → F)} {a : Hy ℝ}

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ultra.AllJetAt.scaled_apply
    (hf : AllJetAt B 1 f x) (hg : AllJetAt B a g x) :
    AllJetAt B a (fun y => f y (g y)) x := by
  simpa only [one_mul] using! hf.clm_apply hg

end

/-! ### Everything has budgeted jets -/

structure SafeState (B : Budget) (s : Hy State) : Prop where
  param : ‖s.1‖ ≲ 1
  near : ∃ z, Near (𝓝 z) s.2.1.1 ∧ Reduced.Good z
  bound : ‖s‖ ≲[B] 1

namespace SafeState

variable {s : Hy State} (h : SafeState B s)
include h

lemma good : Ev (Reduced.Good s.2.1.1) := by
  obtain ⟨_, hn, hg⟩ := h.near
  exact hn.mem (Reduced.isOpen_good.mem_nhds hg)

variable [Reduced.ReducedAPI]

lemma resid : AllJetAt B 1 Reduced.form.resid s := by
  obtain ⟨p, hp⟩ := Shell.limit h.param
  obtain ⟨u, hu, hg⟩ := h.near
  have hn := hp.prodMk hu
  have i := AllJetAt.id h.bound
  have base := i.fst.prodMk i.snd.fst.fst

  obtain ⟨a, c, b, q⟩ := Reduced.qform_smooth (z := (p, u)) hg
  have d := i.snd.fst.snd
  have ha := ((base.comp_left (.of_near a hn)).map (boxJetL _)).scaled_apply i.snd.snd
  have hc := base.comp_left (.of_near c hn)
  have hb := (base.comp_left (.of_near b hn)).scaled_apply d
  have hq := ((base.comp_left (.of_near q hn)).scaled_apply d).scaled_apply d
  refine (ha.sub ((hc.add hb).add hq)).neg.congr (.of_forall (.of_forall fun z => ?_))
  rw [←Reduced.qform_one, Form.resid, QForm.form_rhs, one_pow, one_smul, one_smul, QForm.form_a]
  rfl

lemma lin : AllJetAt B 1 Reduced.form.lin s := by
  obtain ⟨u, hu, hg⟩ := h.near
  let L : LC SymIx ℝ →L[ℝ] _ := (ContinuousLinearMap.fst ..).prod (LC.residL ..)
  have hi : Function.Injective L := by
    intro x y e
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    exact Reduced.lc_ext e1 fun j => DFunLike.congr_fun e2 j
  obtain ⟨K, hK⟩ := LinearMap.exists_leftInverse_of_injective L.toLinearMap (LinearMap.ker_eq_bot.mpr hi)
  have ha := (AllJetAt.id h.bound).snd.fst.fst.comp_left
    (.of_near (Reduced.psym_cd contDiffAt_id hg) hu)
  have hr := h.resid.fderiv.map
    ((ContinuousLinearMap.compL ℝ (Jet2 (Ten ℝ)) State (Ten ℝ)).flip (ContinuousLinearMap.inr ..))
  refine ((ha.prodMk hr).map K.toContinuousLinearMap).congr ?_
  filter_upwards [h.good] with _ hg

  filter_upwards [continuousAt_id.snd.fst.fst.eventually (Reduced.isOpen_good.eventually_mem hg)] with z hz
  symm
  refine Eq.trans ?_ (DFunLike.congr_fun hK (Reduced.form.lin z))
  refine congrArg K (Prod.ext rfl ?_)
  exact ContinuousLinearMap.ext fun j => (Reduced.lin_resid hz j).symm

end SafeState

lemma jet_linear_first {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [ProperSpace F]
    {m : E × F → G} (hc : ContDiff ℝ ∞ m)
    (hl : ∀ (t : ℝ) (x : E) (y : F), m (t • x, y) = t • m (x, y))
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x : Hy (X → E)} {y : Hy (X → F)} {p : Hy X} {a : Hy ℝ}
    (hx : AllJetAt B a x p) (hy : AllJetAt B 1 y p) (hn : ‖y p‖≲1) :
    AllJetAt B a (fun z => m (x z, y z)) p := by
  obtain ⟨_, hn⟩ := Shell.limit hn
  refine (((AllJetAt.zero.prodMk hy).comp_left ((AllJetAt.of_near hc.contDiffAt
    (Near.prodMk (.const _) hn)).fderiv)).scaled_apply (hx.prodMk AllJetAt.zero)).congr
    (.of_forall (.of_forall fun w => ?_))
  let z := (x w, y w)
  have h := ((hc.differentiable (by decide)).differentiableAt (x := ((0 : ℝ) • z.1, z.2))).hasFDerivAt
  have g := (hasDerivAt_id' (0 : ℝ)).smul_const z.1
  rw [one_smul] at g
  have hd := h.comp_hasDerivAt 0 (g.prodMk (hasDerivAt_const _ z.2))
  simp only [Function.comp_def, hl, zero_smul] at hd
  simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (m z)).unique hd

lemma jet_press {l : Hy (LC SymIx ℝ)} {j : Hy (Jet2 (V 4))}
    (hl : ‖l‖≲[B]1) (hj : ‖j‖≲1) : AllJetAt B 1 press (l, j) :=
by
  have h : ‖(l, j)‖ ≲[B] 1 := by simp only [Prod.norm_def]; exact hl.max (B.of_bound hj)
  exact jet_linear_first cd_press (fun _ _ _ => LC.smul_push ..) (AllJetAt.id h).fst (AllJetAt.id h).snd hj

/-! ## Pointwise ledger of joint jet costs

A single ledger supports ordinary and zoomed estimates. Consequently
the same chain and product rules are available both for smooth coefficients
and for work on a microscopic band.
-/
end Stagecraft

namespace Stagecraft

open Capsule Capsule.Packet
variable {X : Type}

/-- Choice of ordinary or band reading. -/
inductive Reading (x : Hy (V 4)) : Hy ℝ → Hy (V 4) → Hy (V 4 → V 4) → Prop where
 | full : Reading x 1 x id
 | band {S : Hy Sector} (hs : WValid S) (hx : Ev (x ∈ S.band)) :
     Reading x (S.ρ (sp x)) 0 (S.zoom x)

/-- A point and a scope of observation. -/
structure Ledger (X : Type) where
  B : Budget
  p : Hy X
  x : Hy (V 4)
  d : Hy ℝ
  center : Hy (V 4)
  zoom : Hy (V 4 → V 4)
  ok : Reading @x @d @center @zoom

namespace Ledger

variable (r : Ledger X)

def full (B : Budget) (p : Hy X) (x : Hy (V 4)) : Ledger X := ⟨B, p, x, _, _, _, .full⟩
def band (B : Budget) (p : Hy X) {x : Hy (V 4)} {S : Hy Sector}
    (hs : WValid S) (hx : Ev (x ∈ S.band)) : Ledger X :=
  ⟨B, p, x, _, _, _, .band hs hx⟩

lemma pos : Ev (0 < r.d) := by
  obtain ⟨_, _, _, _, _, _, (_|⟨hs, hx⟩)⟩ := r
  · exact .of_forall zero_lt_one
  · exact hs.rho_pos hx

lemma le : Ev (r.d ≤ 1) := by
  obtain ⟨_, _, _, _, _, _, (_|⟨hs, hx⟩)⟩ := r
  · exact .of_forall le_rfl
  · exact (hs.valid.and hx).mono fun h => (h.1.ρ_lt_one_band h.2).le

lemma eq : Ev (r.zoom r.center =r.x) := by
  obtain ⟨_, _, _, _, _, _, (_|⟨_, _⟩)⟩ := r
  · exact .of_forall rfl
  · exact .of_forall (Sector.zoom_zero ..)

lemma tendsto : Ev (Tendsto r.zoom (𝓝 r.center) (𝓝 r.x)) := by
  obtain ⟨_, _, _, _, _, _, (_|⟨_, _⟩)⟩ := r
  · apply Ev.of_forall; intro; exact tendsto_id
  · apply Ev.of_forall; intro; simpa only [Sector.zoom_zero] using
      (Sector.contDiff_zoom (n := 0) _ _).continuous.tendsto 0

variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Local filter, as eventually. -/
def Here (P : Hy (X → V 4 → Prop)) : Prop :=
  Ev (∀ᶠ z in 𝓝 (r.p, r.x), P z.1 z.2)

/-- Cost `a * d ^ b`. -/
def Cost (a b : Hy ℝ) (f : Hy (X → V 4 → E)) : Prop :=
  AllJetAt r.B (a * r.d ^ b) (fun z => f z.1 (r.zoom z.2)) (r.p, r.center)

namespace Here

omit [NormedSpace ℝ X]

lemma of_ev {P : Hy Prop} (h : Ev P) : r.Here (fun _ _ => P) :=
  h.mono fun h => .of_forall fun _ => h

variable {r}

lemma center {P} (h : r.Here P) : Ev (P r.p r.x) :=
  h.mono fun h => h.self_of_nhds

lemma germ {P} (h : r.Here P) : r.Here (fun p x => ∀ᶠ y in 𝓝 x, P p y) := by
  filter_upwards [h] with _ h
  filter_upwards [h.eventually_nhds] with z hz
  exact (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hz

end Here

/-- Two-level `filter_upwards` for local hypotheses and goals. -/
scoped macro "work_here " "[" hs:term,* "]" " with " z:ident ids:(ppSpace colGt ident)* : tactic => do
  `(tactic|
      (filter_upwards [$hs,*] with _ $ids:ident*
       filter_upwards [$ids:ident,*] with $z $ids:ident*))

variable {r} {a a' b b' : Hy ℝ}
namespace Cost

variable {f g : Hy (X → V 4 → E)}

lemma zero : r.Cost a b (fun _ _ => (0 : E)) := AllJetAt.zero

lemma add (hf : r.Cost a b f) (hg : r.Cost a b g) : r.Cost a b (f + g) :=
  AllJetAt.add hf hg

lemma sub (hf : r.Cost a b f) (hg : r.Cost a b g) : r.Cost a b (f - g) :=
  AllJetAt.sub hf hg

lemma map (L : E →L[ℝ] F) (hf : r.Cost a b f) : r.Cost a b (fun p x => L (f p x)) :=
  AllJetAt.map L hf

lemma prod (hf : r.Cost a b f) {g : Hy (X → V 4 → F)} (hg : r.Cost a b g) :
    r.Cost a b (fun p x => (f p x, g p x)) :=
  AllJetAt.prodMk hf hg

lemma congr (hf : r.Cost a b f) (he : r.Here (fun p x => g p x = f p x)) : r.Cost a b g := by
  refine AllJetAt.congr hf ?_
  filter_upwards [he, r.tendsto] with _ h ht
  exact (continuousAt_fst.prodMk_nhds (ht.comp (continuous_snd.tendsto (r.p, r.center)))).eventually h

lemma val (hf : r.Cost a b f) : ‖f r.p r.x‖≲[r.B] a * r.d ^ b :=
  (r.B.of_bound (Bound.of_ev_eq (r.eq.mono fun e => congrArg (fun z => ‖f r.p z‖) e.symm))).trans
    (by have h := AllJetAt.val hf; exact h)

lemma relax (hf : r.Cost a b f) (hle : Ev (b'≤b)) : r.Cost a b' f := by
  refine AllJetAt.mono hf (.mul .rfl (.of_le ?_ ?_))
  · exact r.pos.mono fun h => (Real.rpow_pos_of_pos h _).le
  filter_upwards [r.pos, r.le, hle] with _ hp hu hb using Real.rpow_le_rpow_of_exponent_ge hp hu hb

lemma level (hf : r.Cost a b f) (hb : Ev (0 ≤ b)) : r.Cost a 0 f := hf.relax hb

lemma of_jet (h : AllJetAt r.B a (fun z => f z.1 z.2) (r.p, r.x)) : r.Cost a 0 f := by
  simp only [Cost, Real.rpow_zero, mul_one]

  obtain ⟨_, _, _, _, _, _, (_|⟨hs, hx⟩)⟩ := r
  · exact h
  · exact hs.jet_zoom_pair hx h

lemma cd (hf : r.Cost a b f) (n : ℕ) :
    Ev (ContDiffAt ℝ n (fun z => f z.1 z.2) (r.p, r.x)) := by
  obtain ⟨_, _, _, _, _, _, (_|⟨hs, hx⟩)⟩ := r
  · exact (hf n).cd
  · exact (JointBand.jet_unzoom hs hx (hf n)).cd

lemma local_cd (hf : r.Cost a b f) (n : ℕ) : r.Here (fun p x => ContDiffAt ℝ n (f p) x) := by
  filter_upwards [hf.cd n] with _ h
  filter_upwards [h.eventually (by simp)] with z hz
  exact hz.comp (f := fun x => (z.1, x)) z.2 (contDiffAt_const.prodMk contDiffAt_id)

lemma jet_full {B : Budget} {p : Hy X} {x : Hy (V 4)} (hf : (full B p x).Cost a b f) :
    AllJetAt B a (fun z => f z.1 z.2) (p, x) := by
  simpa only [Cost, full, id_eq, Real.one_rpow, mul_one] using hf

lemma clm_apply {f : Hy (X → V 4 → E →L[ℝ] F)} (hf : r.Cost a b f) (hg : r.Cost a' b' g) :
    r.Cost (a * a') (b + b') (fun p x => f p x (g p x)) := by
  refine (AllJetAt.clm_apply hf hg).mono (.of_ev_eq (r.pos.mono fun hp => ?_))
  rw [Real.rpow_add hp, mul_mul_mul_comm]

lemma jet (hf : r.Cost a 0 f) :
    AllJetAt r.B a (fun z => f z.1 (r.zoom z.2)) (r.p, r.center) := by
  simpa only [Cost, Real.rpow_zero, mul_one] using hf

lemma post {m : Hy (E → F)} (hf : r.Cost 1 0 f)
    (hm : AllJetAt r.B 1 m (f r.p r.x)) :
    r.Cost 1 0 (fun p x => m (f p x)) := by
  simp only [Cost, Real.rpow_zero, mul_one]
  exact hf.jet.comp_left (hm.congr_point (r.eq.mono fun h => by dsimp; rw [h]))

lemma pd (hf : r.Cost a b f) (i : Fin 4) :
    r.Cost a (b - 1) (fun p => SmoothBranching.pd i (f p)) := by
  obtain ⟨B, p, x, _, _, _, (_|⟨hs, hx⟩)⟩ := r
  · simp only [Cost, id_eq, Real.one_rpow, mul_one] at *
    have h := hf.fderiv.clm_apply_const (c := (0, Pi.single i 1)) (.const _)
    simp only [one_mul] at h
    refine h.congr ?_
    filter_upwards [(hf 1).cd] with _ hd
    filter_upwards [hd.eventually (by simp)] with z hz
    exact DFunLike.congr_fun
      (((hz.differentiableAt (by simp)).hasFDerivAt.comp (f := fun x => (z.1, x)) z.2
        ((hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2))).fderiv) _
  · rename_i S
    refine Cost.relax (b := b - S.r.weight4 i) ?_ ?_
    · refine (pd_band_pair hs hx i hf).mono (.of_ev_eq ?_)

      exact (hs.rho_pos hx).mono fun h => by dsimp; rw [Real.rpow_sub h, ← mul_div_assoc]
    exact hs.valid.mono fun h => sub_le_sub_left (h.weights.weight4 i).2 _

lemma pi {ι : Type} [Fintype ι] {f : Hy (X → V 4 → ι → E)}
    (hf : ∀ i, r.Cost a b (fun p x => f p x i)) :
    r.Cost a b f := AllJetAt.pi hf

lemma j2 (hf : r.Cost a b f) : r.Cost a (b - 2) (fun p => WJ.j2 (f p)) := by
  refine Cost.prod (.prod (hf.relax (.of_forall (by intro; linarith))) (.pi fun i =>
    (hf.pd i).relax (.of_forall (by intro; linarith)))) (.pi fun i => .pi fun j => ?_)
  exact ((hf.pd j).pd i).relax (.of_forall (by intro; linarith))

lemma fderiv (hf : r.Cost a b f) :
    r.Cost a (b - 1) (fun p => fderiv ℝ (f p)) := by
  let L (i : Fin 4) := ContinuousLinearMap.smulRightL ℝ (V 4) E (ContinuousLinearMap.proj i)
  have h : r.Cost a (b - 1) (fun p x => ∑ i, L i (SmoothBranching.pd i (f p) x)) :=
    AllJetAt.sum (fun i _ => (hf.pd i).map (L i))
  refine h.congr (.of_forall (.of_forall fun z => ContinuousLinearMap.ext fun v => ?_))
  rw [sum_apply]
  change _ = ∑ i, v i • _root_.fderiv ℝ (f z.1) z.2 (Pi.single i 1)
  simp_rw [←map_smul, ←map_sum]
  have hv : ∑ i, v i • (Pi.single i 1 : V 4) = v := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  rw [hv]

lemma walk {θ : Turf} {g v : Hy (X → Packet θ)}
    (hf : r.Cost 1 b f) (hv : r.Cost a 0 (fun p => (g p).vel (v p))) :
    r.Cost a (b - 1) (fun p => (g p).walk (v p) (f p)) := by
  simpa only [one_mul, add_zero] using! hf.fderiv.clm_apply hv

lemma walk_level {θ : Turf} {g v : Hy (X → Packet θ)}
    (hf : r.Cost 1 0 (fun p => _root_.fderiv ℝ (f p))) (hv : r.Cost a 0 (fun p => (g p).vel (v p))) :
    r.Cost a 0 (fun p => (g p).walk (v p) (f p)) := by
  simpa only [one_mul, add_zero] using! hf.clm_apply hv

lemma post_linear [ProperSpace F] {m : E × F → G}
    (hf : r.Cost a b f)
    {g : Hy (X → V 4 → F)} (hg : r.Cost 1 0 g) (hn : ‖g r.p r.x‖≲1)
    (hc : ContDiff ℝ ∞ m)
    (hl : ∀ (t : ℝ) (x : E) (y : F), m (t • x, y) = t • m (x, y)) :
    r.Cost a b (fun p x => m (f p x, g p x)) :=
  jet_linear_first hc hl hf hg.jet
    ((Bound.of_ev_eq (r.eq.mono fun h => congrArg (fun y => ‖g r.p y‖) h)).trans hn)

end Cost

/-- Joint cost one, near a standard point. Convenient for
Taylor expansion on a tiny band. -/
structure By (r : Ledger X) (y : E) (f : Hy (X → V 4 → E)) : Prop where
  cost : r.Cost 1 0 f
  near : Near (𝓝 y) (f r.p r.x)

namespace By

variable {y : E} {f g : Hy (X → V 4 → E)}

lemma prod (hf : r.By y f) {z : F} {g : Hy (X → V 4 → F)} (hg : r.By z g) :
    r.By (y, z) (fun p x => (f p x, g p x)) :=
  ⟨hf.cost.prod hg.cost, hf.near.prodMk hg.near⟩

lemma post {m : E → F} (hf : r.By y f) (hm : ContDiffAt ℝ ∞ m y) :
    r.By (m y) (fun p x => m (f p x)) :=
  ⟨hf.cost.post (.of_near hm hf.near), hf.near.map hm.continuousAt⟩

lemma here {P : E → Prop} (hf : r.By y f) (hp : ∀ᶠ z in 𝓝 y, P z) :
    r.Here (fun p x => P (f p x)) := by
  filter_upwards [hf.near.mem hp.eventually_nhds, hf.cost.cd 0] with _ hp hf
  exact hf.continuousAt.eventually hp

lemma more (hf : r.By y f) (ht : r.d≺[r.B]1)
    (hg : r.Cost 1 b (g - f)) (hb : Ev (1 ≤ b)) : r.By y g := by
  have h := hg.relax hb
  have hn : Near (𝓝 0) (g r.p r.x - f r.p r.x) := by
    rw [near_nhds_iff]
    have hv := h.val
    simp only [Pi.sub_apply, one_mul, Real.rpow_one] at hv
    simpa only [dist_zero_right] using (hv.trans_strict ht).strict
  constructor
  · simpa only [sub_add_cancel] using (h.level (.of_forall zero_le_one)).add hf.cost
  · simpa only [zero_add, sub_add_cancel] using hn.add hf.near

lemma near_zoom (hf : r.By y f) : Near (𝓝 y) (f r.p (r.zoom r.center)) :=
  hf.near.congr (r.eq.mono fun e => by rw [e])

variable {m : E → F} [CompleteSpace F]

lemma diff (hf : r.By y f) (hg : r.By y g) (hm : ContDiffAt ℝ ∞ m y)
    (h : r.Cost a b (f - g)) :
    r.Cost a b (fun p x => m (f p x) - m (g p x)) :=
  AllJetAt.comp_sub_of_near h hf.cost.jet hg.cost.jet hm hf.near_zoom hg.near_zoom

lemma taylor {s : Hy (X → V 4 → E)}
    (hs : r.By y s) (hf : r.By y f) (hg : r.By y g) (hm : ContDiffAt ℝ ∞ m y)
    (hsf : r.Cost 1 b (f - s)) (hsg : r.Cost 1 b (g - s)) (h : r.Cost a b' (f - g)) :
    r.Cost a (b + b') (fun p x => m (f p x) - m (g p x)- fderiv ℝ m (s p x) (f p x - g p x)) := by
  have hd : ContDiffAt ℝ ∞ (chord m) (y, y) := contDiffAt_chord (by simpa using hm) (by simp)
  have e : ∀ᶠ q in 𝓝 (y, y), chord m q (q.1 - q.2) = m q.1 - m q.2 :=
    eventually_chord_apply_sub (by simpa using hm.of_le (show 1 ≤ _ from by decide))
  have j := ((hf.prod hg).diff (hs.prod hs) hd (hsf.prod hsg)).clm_apply h
  simp only [one_mul] at j
  refine j.congr ?_
  work_here [(hf.prod hg).here e] with z he

  rw [chord_diag, ← he]
  rfl

lemma second (hf : r.By y f) (hg : r.By y g) (hm : ContDiffAt ℝ ∞ m y)
    (h : r.Cost 1 b (f - g)) :
    r.Cost 1 (b + b) (fun p x => m (f p x) - m (g p x)- fderiv ℝ m (g p x) (f p x - g p x)) :=
  hg.taylor hf hg hm h (by simp only [sub_self]; exact .zero) h

lemma secondD (hf : r.By y f) (hg : r.By y g) (hm : ContDiffAt ℝ ∞ m y)
    {f' g' : Hy (X → V 4 → E)}
    (h : r.Cost 1 b (f - g)) (hg' : r.Cost a 0 g') (h' : r.Cost a b (f'-g')) :
    r.Cost a (b + b) (fun p x =>
      fderiv ℝ m (f p x) (f' p x) - fderiv ℝ m (g p x) (g' p x)-
        (fderiv ℝ m (g p x) (f' p x - g' p x)
          + fderiv ℝ (fderiv ℝ m) (g p x) (g' p x) (f p x - g p x))) := by
  have hd := hm.fderiv_right (m := ∞) (by simp)
  have h2 := (hf.second hg hd h).clm_apply hg'
  simp only [add_zero] at h2
  have hj := h2.add ((hf.diff hg hd h).clm_apply h')
  simp only [one_mul] at hj
  refine hj.congr ?_
  work_here [hg.here ((hm.of_le (show 2 ≤ _ from by decide)).eventually (by decide))] with z h
  rw [h.isSymmSndFDerivAt (by simp)]
  simp only [Pi.add_apply, Pi.sub_apply, sub_apply, map_sub]
  abel
end By

open Shell

abbrev Full (B : Budget) (p : Hy X) (x : Hy (V 4)) (a : Hy ℝ) (f : Hy (X → V 4 → E)) :=
  AllJetAt B a (fun z => f z.1 z.2) (p, x)

section
variable {B : Budget} {p : Hy X} {x : Hy (V 4)} {f : Hy (X → V 4 → E)}

lemma Full.cost (hf : Full B p x a f) : (full B p x).Cost a 0 f :=
  .of_jet hf

lemma Full.j2 (hf : Full B p x a f) : Full B p x a (fun p => WJ.j2 (f p)) :=
  hf.cost.j2.jet_full

lemma Full.FD (hf : Full B p x a f) : Full B p x a (fun p => fderiv ℝ (f p)) :=
  hf.cost.fderiv.jet_full

lemma full_space (hx : ‖sp x‖≲1) : Full B p x 1 (fun _ => sp) :=
  ((Step.id.snd.map (txCLE 3).symm.toContinuousLinearMap).snd).jet (B.of_bound hx)

end

variable {θ : Turf} {g v : Hy (X → Packet θ)}

structure Perch (r : Ledger X) (g : Hy (X → Packet θ)) : Prop where
  space : ‖sp r.x‖≲1
  frame : AllJetAt .base 1 (fun z => (g z.1).i.frame z.2) (r.p, r.x 0)
  near : ∃ s, Near (𝓝 s) ((g r.p).i.frame (r.x 0)) ∧ s.OK
  ok : r.Here (fun p _ => ∀ t, ((g p).i.frame t).OK)

abbrev Tilts (r : Ledger X) (v : Hy (X → Packet θ)) (a : Hy ℝ) :=
  AllJetAt r.B a (fun z => (v z.1).i.frame z.2) (r.p, r.x 0)

abbrev seat (r : Ledger X) (g : Hy (X → Packet θ)) : Hy (V 4) := (g r.p).chart r.x

lemma Tilts.cd (h : r.Tilts v a) (n : ℕ) :
    r.Here (fun p x => ContDiffAt ℝ n (v p).i.frame (x 0)) := by
  filter_upwards [(h n).cd] with _ h
  have hc : ContinuousAt (fun z : X × V 4 => (z.1, z.2 0)) (r.p, r.x) :=
    continuousAt_fst.prodMk (continuousAt_pi.mp continuousAt_snd 0)
  filter_upwards [hc.eventually (h.eventually (by simp))] with z hz
  exact hz.comp (f := fun t => (z.1, t)) _ (contDiffAt_const.prodMk contDiffAt_id)

namespace Perch

private lemma drop {B : Budget} {p : Hy X} {y : Hy (V 4)} {f : Hy (X×ℝ → E)}
    (h : AllJetAt B a f (p, y 0)) :
    Full B p y a (fun p x => f (p, x 0)) :=
  (Step.id.fst.prod (Step.id.snd.apply 0)).run (g := f) (z := (p, y)) h

variable (h : r.Perch g)
include h

lemma cd (n : ℕ) : r.Here (fun p x => ContDiffAt ℝ n (g p).i.frame (x 0)) :=
  Tilts.cd (h.frame.mono_budget r.B.base_le) n

private lemma sp_jet :
    Full .base r.p r.x 1 (fun p x => sp ((g p).chart x)) := by
  obtain ⟨_, hs, _⟩ := h.near
  obtain ⟨_, hx⟩ := Shell.limit h.space
  simpa only [Packet.chart, Frame.chart, sp_tx] using!
    ((drop h.frame).prodMk (full_space h.space)).comp_left
      (.of_near (Slot.cd_X contDiffAt_fst contDiffAt_snd) (hs.prodMk hx))

lemma chart (B : Budget) : Step B (fun z => (g z.1).chart z.2) (r.p, r.x) := by
  have j := ((Step.id.snd.apply 0).prod (Step.of_jet (h.sp_jet.mono_budget B.base_le))).map
    (txCLE 3).toContinuousLinearMap
  simpa only [Packet.chart, Frame.chart, sp_tx] using! j

lemma pull {B : Budget} {f : Hy (X → V 4 → E)} (hf : Full B r.p (r.seat g) a f) :
    Full B r.p r.x a (fun p => f p ∘ (g p).chart) :=
  (Step.id.fst.prod (h.chart B)).run (g := fun z => f z.1 z.2) hf

lemma seat_sp : ‖sp (r.seat g)‖≲1 := Budget.bound_base.mp h.sp_jet.val

private lemma invJet :
    AllJetAt .base 1 (backFn θ.a) ((g r.p).i.frame (r.x 0), sp (r.seat g)) := by
  obtain ⟨_, hs, ho⟩ := h.near
  obtain ⟨_, hx⟩ := Shell.limit h.seat_sp
  exact .of_near (Slot.cd_inv contDiffAt_fst contDiffAt_snd ho) (hs.prodMk hx)

lemma inv (B : Budget) : Step B (fun z => (g z.1).inv z.2) (r.p, r.seat g) :=
  ((Step.id.snd.apply 0).prod (.of_jet <|
    (((drop (y := r.seat g) h.frame).prodMk (full_space h.seat_sp)).comp_left h.invJet).mono_budget
      B.base_le)).map (txCLE 3).toContinuousLinearMap

lemma move (hv : r.Tilts v a) :
    Full r.B r.p r.x a (fun p => (v p).move) :=
  (AllJetAt.zero.prodMk (jet_linear_first (m := fun z : Slot θ.a × V 3 => z.1.X z.2)
    (contDiff_iff_contDiffAt.mpr fun _ => Slot.cd_X contDiffAt_fst contDiffAt_snd)
    (fun t x y => (Slot.lin_X y).map_smul t x) (drop (y := r.x) hv) (full_space h.space) h.space)).map
    (txCLE 3).toContinuousLinearMap

lemma dinv (hv : r.Tilts v a) : Full r.B r.p (r.seat g) a (fun p => (g p).dinv (v p)) :=
  (AllJetAt.zero.prodMk ((((drop (y := r.seat g) h.frame).prodMk (full_space h.seat_sp)).comp_left
    h.invJet.fderiv |>.mono_budget r.B.base_le).scaled_apply ((drop (y := r.seat g) hv).prodMk AllJetAt.zero))).map
      (txCLE 3).toContinuousLinearMap

omit h in
private lemma skip_shift (f : V 4 → V 4) (c x) :
    skip (WJ.j2 (fun y => f y - c) x) = skip (WJ.j2 f x) := by
  have e (i) : pd i (fun y => f y - c) = pd i f := by ext1; unfold pd; rw [fderiv_sub_const]
  exact Prod.ext (Prod.ext rfl (funext fun i => congrFun (e i) x))
    (show hess (fun y => f y - c) x = hess f x by
      funext i j; change pd i (pd j _) _ = _; rw [e]; rfl)

private lemma centered : Full .base r.p (r.seat g) 1
    (fun p x => (g p).inv x- (g r.p).inv (r.seat g)) := h.inv .base

lemma back : Full .base r.p r.x 1 (fun p => (g p).back ∘ (g p).chart) := by
  apply h.pull
  exact (h.centered.j2.map skip).congr (.of_forall (.of_forall fun _ => (skip_shift ..).symm))

lemma dback (hv : r.Tilts v a) :
    Full r.B r.p r.x a (fun p => (g p).dback (v p) ∘ (g p).chart) :=
  h.pull ((h.dinv hv).j2.map skip)

lemma vel (hv : r.Tilts v a) : Full r.B r.p r.x a (fun p => (g p).vel (v p)) := by
  have hu := ((h.pull h.centered.FD).mono_budget r.B.base_le).scaled_apply (h.move hv)
  simpa only [Function.comp_apply, fderiv_sub_const] using! hu

lemma velocity (hv : r.Tilts v a) : r.Cost a 0 (fun p => (g p).vel (v p)) :=
  .of_jet (h.vel hv)

lemma euler_cd {f : Hy (X → V 4 → E)} (hf : r.Cost a b (fun p => f p ∘ (g p).chart)) (n : ℕ) :
    r.Here (fun p x => ContDiffAt ℝ n (f p) ((g p).chart x)) := by
  work_here [h.cd n, h.ok, hf.local_cd n] with z hs ho hf
  have he : (g z.1).inv ((g z.1).chart z.2) = z.2 := unchart_chart (ho _)
  rw [show f z.1 = (f z.1 ∘ (g z.1).chart) ∘ (g z.1).inv from
    funext fun _ => congrArg _ (chart_unchart (ho _)).symm]
  exact .comp _ (by rwa [he]) (cd_unchart hs (ho _))

lemma euler_j2 {f : Hy (X → V 4 → E)} (hf : r.Cost a b (fun p => f p ∘ (g p).chart)) :
    r.Cost a (b - 2) (fun p => j2 (f p) ∘ (g p).chart) := by
  refine (hf.j2.post_linear (g := fun p => (g p).back ∘ (g p).chart) (.of_jet (h.back.mono_budget r.B.base_le))
    (Budget.bound_base.mp h.back.val)
    Jet2.comp_cd (fun _ _ _ => Jet2.smul_comp ..)).congr ?_
  work_here [h.cd 2, h.ok, hf.local_cd 2] with z hs ho hf
  have he : (g z.1).inv ((g z.1).chart z.2) = z.2 := unchart_chart (ho _)
  have hu : (f z.1 ∘ (g z.1).chart) ∘ (g z.1).inv = f z.1 :=
    funext fun _ => congrArg _ (chart_unchart (ho _))
  rw [Function.comp_apply]
  nth_rw 1 [←hu]
  rw [j2_comp, he] <;> [skip; rwa [he]; exact cd_unchart hs (ho _)]
  rfl

end Perch

end Ledger
end Stagecraft

end Wedge

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching
