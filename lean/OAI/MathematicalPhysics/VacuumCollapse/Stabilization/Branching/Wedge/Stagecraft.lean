module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabPlayWedgeWalking
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Wedge.Iteration
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge.Stagecraft

open scoped Names

open_stabilization_methods

/-!
# Local Taylor calculus and the playback triangle

In the scope of one ledger. Control of Taylor remainders for the nonlinear
equation, including variations and the coefficients of its linearization
(see `Live.force_inc`, `Live.dalc_inc`). We expand in Eulerian coordinates.

In particular, when there is a designated playback term on which the linear
equation at the stem cancels, the residual increment (decoded vs stem)
modulo some very high weight is just given by applying that operator to
the *additional* field increment. And this holds also for variations,
transforming naturally to aligned coordinates. See `TrialD.triangle`.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Wedge
open Branching.WJ SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg SmoothBranching.Ultra Filter Set SmoothBranching.Weyl Branching.Cusp SmoothBranching.Cusp Branching.Frame SmoothBranching.Ultra.Frame SmoothBranching.Frame
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.Weyl.Fast
sb_fix_matrix

open Capsule Capsule.Packet Shell

local notation "FF" => V 4 → Ten ℝ
variable {θ : Turf} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

section
variable (g v : X → Packet θ) {E : Type}

abbrev stem (p) := (g p).stem
abbrev along (f : X → V 4 → E) (p) := f p ∘ (g p).chart
abbrev undo (f : X → V 4 → E) (p) := f p ∘ (g p).inv
abbrev walk [NormedAddCommGroup E] [NormedSpace ℝ E] (f : X → V 4 → E) (p) := (g p).walk (v p) (f p)
abbrev vel (p) := (g p).vel (v p)

abbrev posit (u : X → FF) (p : X) (x : V 4) : State := ((g p).i.env ((g p).chart x), j2 (u p) ((g p).chart x))
abbrev leap (u : X → FF) (p : X) (x : V 4) : State := (0, j2 (u p) ((g p).chart x))
abbrev state := posit g (stem g)
abbrev ds := leap g (stem v)
abbrev load (p) := (g p).load ∘ (g p).chart
abbrev dload (p) := (g p).dload (v p) ∘ (g p).chart
abbrev lc (p) := (g p).i.lc ∘ (g p).chart
abbrev dlc (p) := (g p).i.dlc (v p).i ∘ (g p).chart
abbrev alc (p) := (g p).i.alc
abbrev dalc (p) := (g p).i.dalc (v p).i

abbrev residual (u : X → FF) (p) := (g p).resid (u p)
abbrev dresidual (u du : X → FF) (p) := (g p).dresid (v p) (u p) (du p)
abbrev force (u du : X → FF) (p) := (g p).draw (u p) (du p) ∘ (g p).chart

abbrev op (u : X → FF) (p) := applyLC (alc g p) (u p)
abbrev dop (u : X → FF) (p) := applyLC (dalc g v p) (u p)
abbrev eop (u : X → FF) (p) := applyLC (g p).i.lc (u p) ∘ (g p).chart
abbrev deop (u : X → FF) (p) := applyLC ((g p).i.dlc (v p).i) (u p) ∘ (g p).chart

abbrev patch (u : X → FF) (p : X) : Packet θ := ⟨(g p).inputWith (u p), (g p).tape⟩
omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
lemma patch_eq (u : X → FF) : stem (patch g u) = u := funext fun _ => Packet.inputWith_u _ _

end

abbrev addTo (g : X → Packet θ) (u : X → FF) := patch g (stem g + u)
namespace Ledger

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {r : Ledger X} {a b : Hy ℝ}

lemma Cost.fst {f : Hy (X → V 4 → E × F)} (h : r.Cost a b f) :
    r.Cost a b (fun p x => (f p x).1) := h.map (ContinuousLinearMap.fst ..)

lemma Cost.snd {f : Hy (X → V 4 → E × F)} (h : r.Cost a b f) :
    r.Cost a b (fun p x => (f p x).2) := h.map (ContinuousLinearMap.snd ..)

lemma Cost.apply₀ {f : Hy (X → V 4 → E →L[ℝ] F)} {g : Hy (X → V 4 → E)} (hf : r.Cost 1 0 f)
    (hg : r.Cost a b g) : r.Cost a b (fun p x => f p x (g p x)) := by
  simpa only [one_mul, zero_add] using hf.clm_apply hg

lemma Cost.val0 {f : Hy (X → V 4 → E)} (h : r.Cost a 0 f) : ‖f r.p r.x‖ ≲[r.B] a := by
  simpa only [Real.rpow_zero, mul_one] using h.val

lemma Cost.evt {f : Hy (X → V 4 → E)} (h : r.Cost a b f)
    {P : Hy (E → Prop)} (hp : Ev (∀ᶠ z in 𝓝 (f r.p r.x), P z)) :
    r.Here (fun p x => P (f p x)) := by
  filter_upwards [h.cd 0, hp] with _ h hp using h.continuousAt.eventually hp

lemma By.diffD [CompleteSpace F] {m : E → F} {f g f' g' : Hy (X → V 4 → E)}
    {y : E} (hf : r.By y f) (hg : r.By y g)
    (hm : ContDiffAt ℝ ∞ m y) (hg' : r.Cost a 0 g')
    (h : r.Cost 1 b (f - g)) (h' : r.Cost a b (f'-g')) :
    r.Cost a b (fun p x => fderiv ℝ m (f p x) (f' p x) - fderiv ℝ m (g p x) (g' p x)) := by
  have hd := hm.fderiv_right (m := ∞) (by simp)
  have i := (hf.diff hg hd h).clm_apply hg'
  simp only [one_mul, add_zero] at i
  refine (i.add ((hf.post hd).cost.apply₀ h')).congr (.of_forall (.of_forall fun z => ?_))
  simp only [Pi.add_apply, sub_apply, Pi.sub_apply, map_sub]
  abel

private lemma congr_deriv {G H : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {f : E → F} {g : E → G} {z : E}
    (L : F →L[ℝ] H) (R : G →L[ℝ] H) (he : L ∘ f =ᶠ[𝓝 z] R ∘ g)
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (v : E) :
    L (fderiv ℝ f z v)= R (fderiv ℝ g z v) := by
  have e := he.fderiv_eq (𝕜 := ℝ)
  rw [(L.hasFDerivAt.comp z hf.hasFDerivAt).fderiv,
    (R.hasFDerivAt.comp z hg.hasFDerivAt).fderiv] at e
  exact DFunLike.congr_fun e v
private lemma dlin_resid {z : State} (h : Reduced.Good z.2.1.1) (v : State) (j : Jet2 (Ten ℝ)) :
    (fderiv ℝ Reduced.form.lin z v).resid j =
      fderiv ℝ (fderiv ℝ Reduced.form.resid) z v (0, j) := by
  let L := (LC.residL SymIx ℝ).flip j
  let R : State → (State →L[ℝ] Ten ℝ) →L[ℝ] Ten ℝ := fun x => ContinuousLinearMap.apply ℝ (Ten ℝ) x
  have he : L ∘ Reduced.form.lin =ᶠ[𝓝 z] R (0, j) ∘ fderiv ℝ Reduced.form.resid := by
    filter_upwards [continuousAt_id.snd.fst.fst.eventually (Reduced.isOpen_good.eventually_mem h)]
      with x hx using Reduced.lin_resid hx j

  exact congr_deriv L (R (0, j)) he ((Reduced.lin_cd h).differentiableAt (by decide))
    (((Reduced.form_smoothAt h).resid.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)) v

structure Gauge (r : Ledger X) (g : Hy (X → Packet θ)) : Prop extends r.Perch g where
  cost : r.Cost 1 0 (state g)
  safe : SafeState r.B (state g r.p r.x)

structure GaugeD (r : Ledger X) (a : Hy ℝ) (g v : Hy (X → Packet θ)) : Prop where
  cost : r.Cost a 0 (ds g v)
  tilts : r.Tilts v a
  fixed : r.Here (fun p _ => (v p).i.s = 0)

variable {g v : Hy (X → Packet θ)} {u du : Hy (X → FF)}

namespace Gauge

variable (hg : r.Gauge g)
include hg
lemma env : r.Cost 1 0 (along g (fun p => (g p).i.env)) := hg.cost.fst
lemma stem_cost : r.Cost 1 0 (along g (stem g)) := hg.cost.snd.fst.fst

lemma good : r.Here (fun p x => Reduced.Good ((g p).stem ((g p).chart x))) :=
  hg.stem_cost.evt (hg.safe.good.mono fun h => Reduced.isOpen_good.eventually_mem h)

lemma regular (hv : r.GaugeD a g v) : r.Here (fun p x => (g p).Regular (v p) x) := by
  have hd : r.Cost a 0 (along g (stem v)) := hv.cost.snd.fst.fst
  work_here [hg.cd 3, hv.tilts.cd 3, hg.ok, hg.euler_cd hg.env 1, hv.fixed,
    hg.euler_cd hg.stem_cost 3, hg.euler_cd hd 3, hg.good] with z hf hf' ho he hs hu hu' hg
  exact ⟨hf, hf', ho, he, hs, hu, hu', hg⟩

variable [Reduced.ReducedAPI]

lemma lc_cost : r.Cost 1 0 (lc g) :=hg.cost.post hg.safe.lin

lemma res_cost : r.Cost 1 0 (residual g (stem g)) :=hg.cost.post hg.safe.resid

lemma load_cost : r.Cost 1 0 (load g) :=
  hg.lc_cost.prod (.of_jet (hg.back.mono_budget r.B.base_le))

lemma press_jet :AllJetAt r.B 1 press (load g r.p r.x) :=
  jet_press hg.lc_cost.val0 (Budget.bound_base.mp hg.back.val)

lemma alc_cost : r.Cost 1 0 (alc g) :=hg.load_cost.post hg.press_jet

variable (hv : r.GaugeD a g v)
include hv

lemma dlc_cost : r.Cost a 0 (dlc g v) := by
  refine ((hg.cost.post hg.safe.lin.fderiv).apply₀ hv.cost).congr ?_
  work_here [hv.fixed] with z h
  exact (g _).dlc_eq _ h _

lemma force_cost : r.Cost a 0 (force g (stem g) (stem v)) :=
  (hg.cost.post hg.safe.resid.fderiv).apply₀ hv.cost

lemma dload_cost : r.Cost a 0 (dload g v) :=
  (hg.dlc_cost hv).prod (.of_jet (hg.dback hv.tilts))

lemma dalc_cost : r.Cost a (0 - 1) (dalc g v) := by
  have h := (hg.load_cost.post hg.press_jet.fderiv).apply₀ (hg.dload_cost hv)
  refine ((h.relax (.of_forall (sub_nonpos.mpr zero_le_one))).add
    (hg.alc_cost.walk (hg.velocity hv.tilts))).congr ?_
  work_here [hg.regular hv] with z h
  exact h.dalc_eq

omit hv in
lemma dres_here (v : Hy (X → Packet θ)) (u : Hy (X → FF)) :
    r.Here (fun p x => dresidual g v (stem g) u p x = force g (stem g) u p x +
      walk g v (residual g (stem g)) p x) := by
  work_here [hg.euler_cd hg.res_cost 1, hg.cd 1, hg.ok] with z hf hc ho
  exact Packet.dresid_eq _ (hc.differentiableAt (by simp)) ho _ (hf.differentiableAt (by simp))

lemma dres_cost : r.Cost a (0 - 1) (dresidual g v (stem g) (stem v)) :=
  (((hg.force_cost hv).relax (.of_forall (sub_nonpos.mpr zero_le_one))).add
    (hg.res_cost.walk (hg.velocity hv.tilts))).congr (hg.dres_here v _)

end Gauge

/-- Changing field without changing gauge geometry. -/
lemma Perch.patchGauge (hg : r.Perch g)
    (hu : r.Cost 1 0 (posit g u)) (hs : SafeState r.B (posit g u r.p r.x)) :
    r.Gauge (patch g u) := by
  refine ⟨⟨hg.space, hg.frame, hg.near, hg.ok⟩, ?_, ?_⟩ <;> simp only [state, patch_eq] <;> assumption

lemma GaugeD.patchGauge (hv : r.GaugeD a g v) (u : Hy (X → FF)) (hd : r.Cost a 0 (leap g du)) :
    r.GaugeD a (patch g u) (patch v du) :=
  ⟨by simp only [ds, patch_eq]; exact hd, hv.tilts, hv.fixed⟩

lemma Perch.undo (hg : r.Perch g) {f : Hy (X → V 4 → E)} (hf : r.Cost a b f) :
    r.Cost a b (along g (undo g f)) := by
  refine hf.congr ?_
  work_here [hg.ok] with z ho
  exact congrArg (f z.1) (unchart_chart (ho _))

lemma Perch.pull_add {f g' : Hy (X → V 4 → E)} (hf : r.Cost a b (along g f)) (hg : r.Cost a b (along g g')) :
    r.Cost a b (along g (f + g')) := hf.add hg

lemma Perch.leap (hg : r.Perch g) (hu : r.Cost a b (along g u)) : r.Cost a (b - 2) (leap g u) :=
  Cost.prod .zero (hg.euler_j2 hu)

lemma Perch.eop_cost (hg : r.Perch g) (hl : r.Cost 1 0 (lc g)) (hu : r.Cost a b (along g u)) :
    r.Cost a (b - 2) (eop g u) :=
  (hl.map (LC.residL ..)).apply₀ (hg.euler_j2 hu)

lemma Perch.deop (hg : r.Perch g) (hl : r.Cost a 0 (dlc g v)) (hu : r.Cost 1 b (along g u)) :
    r.Cost a (b - 2) (deop g v u) := by
  simpa only [mul_one, zero_add] using! (hl.map (LC.residL ..)).clm_apply (hg.euler_j2 hu)

open SmoothBranching.Stab.Laser (j2_add)

/-- A pure price on an Eulerian increment. -/
abbrev Fare (r : Ledger X) (g : Hy (X → Packet θ)) (a b : Hy ℝ) (u : Hy (X → FF)) :=
  r.Cost a b (along g u)

lemma Perch.leap_add (hg : r.Perch g) {b' : Hy ℝ} {u' : Hy (X → FF)}
    (hu : r.Fare g a b u) (hu' : r.Fare g a b' u') :
    r.Here (fun p x => Stagecraft.leap g (u + u') p x = Stagecraft.leap g u p x + Stagecraft.leap g u' p x) := by
  work_here [hg.euler_cd hu 2, hg.euler_cd hu' 2] with z h h'
  exact Prod.ext (zero_add _).symm (j2_add h h')

lemma Gauge.advance (hg : r.Gauge g) (hu : r.Fare g 1 b u) :
    r.Here (fun p x => state (patch g (stem g + u)) p x = state g p x + leap g u p x) := by
  simp only [state, patch_eq]
  work_here [hg.euler_cd hg.stem_cost 2, hg.euler_cd hu 2] with z h h'
  exact Prod.ext (add_zero _).symm (j2_add h h')

lemma Gauge.inc (hg : r.Gauge g) (hu : r.Fare g 1 b u) :
    r.Cost 1 (b - 2) (state (patch g (stem g + u)) - state g) := by
  refine (hg.leap hu).congr ?_
  work_here [hg.advance hu] with z e
  simp only [Pi.sub_apply, e, add_sub_cancel_left]

lemma GaugeD.advance (hv : r.GaugeD a g v) (hg : r.Perch g) (hu : r.Fare g a b du) (u : Hy (X → FF)) :
    r.Here (fun p x => ds (patch g u) (patch v (stem v + du)) p x = ds g v p x + leap g du p x) := by

  simp only [ds, patch_eq]
  exact hg.leap_add (u := stem v) hv.cost.snd.fst.fst hu

lemma GaugeD.inc (hv : r.GaugeD a g v) (hg : r.Perch g) (hu : r.Fare g a b du) (u : Hy (X → FF)) :
    r.Cost a (b - 2) (ds (patch g u) (addTo v du) - ds g v) := by
  refine (hg.leap hu).congr ?_
  work_here [hv.advance hg hu u] with z e
  unfold addTo
  simp only [Pi.sub_apply, e, add_sub_cancel_left]

lemma Cost.absorb {f g : Hy (X → V 4 → E)} (hf : r.Cost a b f) (hg : r.Cost a b (g - f)) :
    r.Cost a b g := by simpa only [sub_add_cancel] using hg.add hf

lemma GaugeD.addTo_gauge (hv : r.GaugeD a g v) (hg : r.Perch g)
    (hu : r.Fare g a b du) (hb : Ev (2 ≤ b)) (u : Hy (X → FF)) :
    r.GaugeD a (addTo g u) (addTo v du) :=
  ⟨hv.cost.absorb ((hv.inc hg hu _).level (hb.mono fun h => sub_nonneg.mpr h)), hv.tilts, hv.fixed⟩

structure Live (r : Ledger X) (z : State) (g : Hy (X → Packet θ)) : Prop extends r.Perch g where
  byState : r.By z (state g)
  good : Reduced.Good z.2.1.1
  tiny : r.d≺[r.B]1

namespace Live

variable {z : State} (hg : r.Live z g)
include hg
lemma gauge : r.Gauge g :=
  ⟨hg.toPerch, hg.byState.cost, ⟨limited hg.byState.near.fst,
    ⟨_, hg.byState.near.snd.fst.fst, hg.good⟩, hg.byState.cost.val0⟩⟩

lemma addTo_live (hu : r.Fare g 1 b u) (hb : Ev (1 ≤ b - 2)) :
    r.Live z (addTo g u) :=
  ⟨⟨hg.space, hg.frame, hg.near, hg.ok⟩, hg.byState.more hg.tiny (hg.gauge.inc hu) hb, hg.good, hg.tiny⟩

lemma lin :ContDiffAt ℝ ∞ Reduced.form.lin z :=Reduced.lin_cd hg.good
lemma f :ContDiffAt ℝ ∞ Reduced.form.resid z :=
  (Reduced.form_smoothAt hg.good).resid

variable (hb : Ev (1 ≤ b - 2)) (hu : r.Fare g 1 b u)
include hb hu

lemma lc_inc : r.Cost 1 (b - 2) (lc (addTo g u) - lc g) :=
  (hg.addTo_live hu hb).byState.diff hg.byState hg.lin (hg.gauge.inc hu)

/-- Eulerian residual, quadratic remainder. -/
lemma F_inc : r.Cost 1 ((b - 2) + (b - 2))
    (residual g (stem g + u) - residual g (stem g) - eop g u) := by
  refine ((hg.addTo_live hu hb).byState.second hg.byState hg.f (hg.gauge.inc hu)).congr ?_
  work_here [hg.gauge.advance hu, hg.gauge.good] with x e hs
  rw [Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply]
  congr 1
  · simp only [state, addTo, patch_eq]
    rfl
  · rw [addTo, e, add_sub_cancel_left]
    exact Reduced.lin_resid hs _

lemma load_inc : r.Cost 1 (b - 2) (load (addTo g u) - load g) :=
  ((hg.lc_inc hb hu).prod (F := Jet2 (V 4)) .zero).congr (.of_forall (.of_forall fun _ =>
    Prod.ext rfl (sub_self _)))

private lemma loads :
    ∃ w, r.By w (load (addTo g u)) ∧ r.By w (load g) := by
  obtain ⟨j, hj⟩ := Shell.limit (Budget.bound_base.mp hg.back.val)
  have h : r.By (Reduced.form.lin z, j) (load g) :=
    (hg.byState.post hg.lin).prod ⟨.of_jet (hg.back.mono_budget r.B.base_le), hj⟩
  exact ⟨_, h.more hg.tiny (hg.load_inc hb hu) hb, h⟩

lemma alc_inc : r.Cost 1 (b - 2) (alc (addTo g u) - alc g) := by
  obtain ⟨_, hu', hg'⟩ := hg.loads hb hu
  exact hu'.diff hg' cd_press.contDiffAt (hg.load_inc hb hu)

variable (hv : r.GaugeD a g v) (hd : r.Fare g a b du)
include hv hd

/-- Eulerian residual variation, quadratic remainder. -/
lemma force_inc : r.Cost a ((b - 2) + (b - 2))
    (force g (stem g + u) (stem v + du) - force g (stem g) (stem v)-
      (eop g du + deop g v u)) := by
  refine ((hg.addTo_live hu hb).byState.secondD hg.byState hg.f (hg.gauge.inc hu)
    hv.cost (hv.inc hg.toPerch hd (stem g + u))).congr ?_
  work_here [hg.gauge.advance hu, hv.advance hg.toPerch hd (stem g + u), hg.gauge.good, hv.fixed]
    with x e ed hs hf
  simp only [Pi.sub_apply, Pi.add_apply]
  congr 1
  · simp only [state, ds, addTo, patch_eq]
    rfl
  · rw [addTo, e, ed, add_sub_cancel_left, add_sub_cancel_left]
    apply congrArg₂
    · exact Reduced.lin_resid hs _
    · unfold deop Function.comp applyLC
      rw [Packet.dlc_eq _ _ hf]
      exact dlin_resid (z := state g _ _) hs _ _

lemma dlc_inc : r.Cost a (b - 2) (dlc (addTo g u) (addTo v du) - dlc g v) := by
  refine ((hg.addTo_live hu hb).byState.diffD hg.byState hg.lin hv.cost
    (hg.gauge.inc hu) (hv.inc hg.toPerch hd (stem g + u))).congr ?_
  work_here [hv.fixed] with x h
  simp only [Pi.sub_apply]
  exact congrArg₂ _ ((addTo g u x.1).dlc_eq (addTo v du x.1) h _) ((g _).dlc_eq _ h _)

lemma dload_inc : r.Cost a (b - 2) (dload (addTo g u) (addTo v du) - dload g v) :=
  ((hg.dlc_inc hb hu hv hd).prod (F := Jet2 (V 4)) .zero).congr (.of_forall (.of_forall fun _ =>
    Prod.ext rfl (sub_self _)))

end Live

lemma Cost.walk_diff {f f' : Hy (X → V 4 → E)} (hf : r.Cost 1 b (f - f')) (hf' : r.Cost 1 0 f')
    (hv : r.Cost a 0 (vel g v)) :
    r.Cost a (b - 1) (Stagecraft.walk g v f - Stagecraft.walk g v f') := by
  refine (hf.walk hv).congr ?_
  work_here [hf.local_cd 1, hf'.local_cd 1] with x h h'
  rw [Pi.sub_apply] at h
  have d' := h'.differentiableAt (by simp)
  have d : DifferentiableAt ℝ (f x.1) x.2 := by
    simpa only [sub_add_cancel] using (h.differentiableAt (by simp)).add d'
  simp only [Pi.sub_apply, Stagecraft.walk, Packet.walk, fderiv_sub d d', sub_apply]

variable [Reduced.ReducedAPI]

lemma Live.dalc_inc {z : State} (hg : r.Live z g) (hb : Ev (1 ≤ b - 2))
    (hu : r.Fare g 1 b u) (hv : r.GaugeD a g v) (hd : r.Fare g a b du) :
    r.Cost a (b - 2 - 1) (dalc (addTo g u) (addTo v du) - dalc g v) := by
  obtain ⟨_, hu', hg'⟩ := hg.loads hb hu
  have h := hu'.diffD hg' cd_press.contDiffAt (hg.gauge.dload_cost hv)
    (hg.load_inc hb hu) (hg.dload_inc hb hu hv hd)

  refine ((h.relax (.of_forall (sub_le_self _ zero_le_one))).add
    ((hg.alc_inc hb hu).walk_diff hg.gauge.alc_cost (hg.velocity hv.tilts))).congr ?_
  have hv' := hv.addTo_gauge hg.toPerch hd (hb.mono fun h => by linarith) u
  work_here [(hg.addTo_live hu hb).gauge.regular hv', hg.gauge.regular hv] with x h h'
  refine (congrArg₂ (· - ·) h.dalc_eq h'.dalc_eq).trans ?_
  rw [add_sub_add_comm]
  rfl

end Ledger

/-! ## The playback triangle

Between aligned field increment, aligned residual increment, and the
indicially invertible linear equation. -/

section
variable (g v : X → Packet θ) (s t h k : X → FF)

abbrev form :=stem g + s + undo g h
abbrev dform := stem v + t + undo g k
abbrev knot := k - walk g v h
abbrev delta := residual g (form g s h) - residual g (stem g)
abbrev flow := force g (form g s h) (dform g v t k) - force g (stem g) (stem v)
abbrev tangent :=
  dresidual g v (form g s h) (dform g v t (knot g v h k))-
    dresidual g v (stem g) (stem v)
end

namespace Ledger

variable {r : Ledger X} {a b e : Hy ℝ} {g v : Hy (X → Packet θ)} {s t h k : Hy (X → FF)}

structure Trial (r : Ledger X) (b e : Hy ℝ) (g : Hy (X → Packet θ)) (s : Hy (X → FF)) : Prop where
  live : ∃ z, r.Live z g
  ge : Ev (1 ≤ b - 2)
  room : Ev (e≤(b - 2) + (b - 2))
  cusp : r.Fare g 1 b s
  cancel : r.Cost 1 e (eop g s)

structure TrialD (r : Ledger X) (a b e : Hy ℝ) (g v : Hy (X → Packet θ)) (s t : Hy (X → FF)) : Prop
    extends r.Trial b e g s where
  variation : r.GaugeD a g v
  dcusp : r.Fare g a b t
  dcancel : r.Cost a e (eop g t + deop g v s)

lemma Perch.eop_formula (hg : r.Perch g) (hs : r.Fare g a b s) (hh : r.Cost a b h) :
    r.Here (fun p x => eop g (s + Stagecraft.undo g h) p x = eop g s p x + op g h p x) := by
  work_here [hg.euler_cd hs 2, hg.euler_cd (hg.undo hh) 2, hg.cd 2, hg.ok, hh.local_cd 2] with x hs hu ha ho hh
  exact (applyLC_add _ hs hu).trans (congrArg (_+·) (Packet.align_back ha ho hh))

namespace Trial

variable (τ : r.Trial b e g s)
include τ

lemma gauge : r.Gauge g := by obtain ⟨_, h⟩ := τ.live; exact h.gauge

lemma cuspAdd (hh : r.Cost 1 b h) :r.Fare g 1 b (s + undo g h) := τ.cusp.add (τ.gauge.undo hh)

lemma newGauge (hh : r.Cost 1 b h) : r.Gauge (patch g (form g s h)) := by
  obtain ⟨_, hg⟩ := τ.live
  simp only [form, add_assoc]
  exact (hg.addTo_live (τ.cuspAdd hh) τ.ge).gauge

lemma defect (hh : r.Cost 1 b h) :
    r.Cost 1 e (delta g s h - op g h) := by
  obtain ⟨_, hg⟩ := τ.live
  simp only [delta, form, add_assoc]
  refine (((hg.F_inc τ.ge (τ.cuspAdd hh)).relax τ.room).add τ.cancel).congr ?_
  work_here [hg.eop_formula τ.cusp hh] with x he
  simp only [Pi.add_apply, Pi.sub_apply, he]; abel

end Trial

namespace TrialD

variable (τ : r.TrialD a b e g v s t)
include τ

lemma flow_inc (hh : r.Cost 1 b h) (hk : r.Cost a b k) :
    r.Cost a e (flow g v s t h k - (op g k + deop g v (undo g h))) := by
  obtain ⟨_, hg⟩ := τ.live
  have hd : r.Fare g a b (t + undo g k) := τ.dcusp.add (hg.undo hk)
  have he := hg.force_inc τ.ge (τ.cuspAdd hh) τ.variation hd
  simp only [flow, dform, form, add_assoc]
  refine ((he.relax τ.room).add τ.dcancel).congr ?_
  work_here [hg.eop_formula τ.dcusp hk, hg.euler_cd τ.cusp 2, hg.euler_cd (hg.undo hh) 2] with x ek hs hu
  have e' : deop g v (s + undo g h) x.1 x.2 = deop g v s x.1 x.2 + deop g v (undo g h) x.1 x.2 :=
    applyLC_add _ hs hu
  simp only [Pi.add_apply, Pi.sub_apply, ek, e']; abel

variable [Reduced.ReducedAPI]

private lemma drift (hh : r.Cost 1 b h) (u : Hy (X → FF)) :
    let f : Hy (X → FF) := form g s h
    r.Here (fun p x =>
      dresidual g v f u p x - dresidual g v (stem g) (stem v) p x =
      (force g f u p x - force g (stem g) (stem v) p x) + walk g v (delta g s h) p x) := by
  intro f
  have hf := τ.newGauge hh
  have e₁ := hf.dres_here v u
  have j₁ := hf.res_cost.local_cd 1
  simp only [patch_eq] at e₁ j₁
  work_here [τ.gauge.dres_here v (stem v), e₁, j₁, τ.gauge.res_cost.local_cd 1] with x e e' h h'
  change dresidual g v f u x.1 x.2 = force g f u x.1 x.2 + walk g v (residual g f) x.1 x.2 at e'
  change ContDiffAt _ _ (residual g f x.1) _ at h
  rw [e, e', add_sub_add_comm]
  unfold delta walk Packet.walk
  rw [Pi.sub_apply, fderiv_sub (h.differentiableAt (by simp)) (h'.differentiableAt (by simp))]
  rfl

lemma triangle (hh : r.Cost 1 (b + 1) h) (hk : r.Cost a b k) :
    r.Cost a (e - 1) (tangent g v s t h k - (op g k + dop g v h)) := by
  have hv := τ.gauge.velocity τ.variation.tilts
  have hw : r.Cost a b (walk g v h) := by simpa only [add_sub_cancel_right] using! hh.walk hv
  have hl : r.Cost 1 b h := hh.relax (.of_forall (le_add_of_nonneg_right zero_le_one))
  have hu : r.Cost 1 0 (op g h) :=
    ((τ.gauge.alc_cost.map (LC.residL ..)).apply₀ hl.j2).level
      (τ.ge.mono fun h => zero_le_one.trans h)
  have hd : r.Cost a (e - 1) (walk g v (delta g s h) - walk g v (op g h)) :=
    (τ.defect hl).walk_diff hu hv
  refine (((τ.flow_inc hl (k := knot g v h k) (hk.sub hw)).relax
    (.of_forall (sub_le_self _ zero_le_one))).add hd).congr ?_
  work_here [τ.drift hl (dform g v t (knot g v h k)), τ.gauge.regular τ.variation,
    hh.local_cd 3, hk.local_cd 2, hw.local_cd 2] with x e hr hh hk hw
  have ec : dop g v h x.1 x.2 =
    deop g v (undo g h) x.1 x.2 + walk g v (op g h) x.1 x.2 - op g (walk g v h) x.1 x.2 :=
    eq_sub_of_add_eq (hr.commute_back hh)
  have ek : op g (knot g v h k) x.1 x.2 = op g k x.1 x.2 - op g (walk g v h) x.1 x.2 :=
    applyLC_sub _ hk hw
  simp only [tangent, flow, Pi.add_apply, Pi.sub_apply, e, ek, ec]
  abel

omit [Reduced.ReducedAPI] in
lemma player :r.Cost a (e - 1)
    (op g (along g t + walk g v (along g s)) + dop g v (along g s)) := by
  have hv := τ.gauge.velocity τ.variation.tilts
  have eqn : r.Here (fun p x => op g (along g s) p x = eop g s p x) := by
    work_here [τ.gauge.cd 2, τ.gauge.ok, τ.gauge.euler_cd τ.cusp 2] with z h ho hs
    exact Packet.align h (ho _) hs
  have hw : r.Cost a (e - 1) (walk g v (op g (along g s))) := (τ.cancel.congr eqn).walk hv
  refine ((τ.dcancel.relax (.of_forall (sub_le_self _ zero_le_one))).add hw).congr ?_
  work_here [τ.gauge.regular τ.variation, τ.gauge.euler_cd τ.cusp 3, τ.gauge.euler_cd τ.dcusp 2,
    τ.dcusp.local_cd 2, (τ.cusp.walk hv).local_cd 2] with x hr hs ht hu hv
  have ht' : op g (along g t) x.1 x.2 = eop g t x.1 x.2 :=
    Packet.align (hr.frame.of_le (by decide)) (hr.ok _) ht
  have he : op g (along g t + walk g v (along g s)) x.1 x.2 = op g (along g t) x.1 x.2+
      op g (walk g v (along g s)) x.1 x.2 :=
    applyLC_add _ hu hv
  simp only [Pi.add_apply, he, ht']
  rw [add_assoc, add_assoc]
  exact congrArg _ ((add_comm _ _).trans (hr.commute hs))

end TrialD

/-- Increment estimates for further corrections in indicial iteration. -/
lemma Trial.step (τ : r.Trial b e g s) {b' : Hy ℝ} (hb : Ev (b ≤ b'))
    (hh : r.Cost 1 b h) (hk : r.Cost 1 b' k) :
    r.Cost 1 ((b - 2) + (b'-2)) (delta g s (h + k) - delta g s h - op g k) := by
  obtain ⟨_, hg⟩ := τ.live
  have hh' := τ.cuspAdd hh
  have hsum := τ.cuspAdd (hh.add (hk.relax hb))
  have hd : r.Here (fun p x =>
      state (addTo g (s + undo g (h + k))) p x - state (addTo g (s + undo g h)) p x = leap g (undo g k) p x) := by
    work_here [hg.gauge.advance hsum, hg.gauge.advance hh', hg.leap_add hh' (hg.undo hk)] with x es eh e
    unfold addTo
    have ek : s + undo g (h + k) = s + undo g h + undo g k := (add_assoc ..).symm
    rw [es, eh, ek, e]
    abel
  have j := hg.byState.taylor (hg.addTo_live hsum τ.ge).byState (hg.addTo_live hh' τ.ge).byState hg.f
    (hg.gauge.inc hsum) (hg.gauge.inc hh') ((hg.leap (hg.undo hk)).congr hd)
  simp only [delta, sub_sub_sub_cancel_right, form, add_assoc]
  refine j.congr ?_
  work_here [hd, hg.gauge.good, hg.cd 2, hg.ok, hk.local_cd 2] with x hd hs ha ho hk

  rw [hd]
  simp only [state, addTo, patch_eq, Pi.sub_apply]
  refine congrArg₂ _ rfl ?_
  exact (Packet.align_back ha ho hk).symm.trans (Reduced.lin_resid hs _)

lemma TrialD.step (τ : r.TrialD a b e g v s t) {b' : Hy ℝ} {j : Hy (X → FF)}
    (hh : r.Cost 1 b h) (hk : r.Cost a b k) (hj : r.Cost a b' j) :
    r.Cost a ((b - 2) + (b'-2)) (flow g v s t h (k + j) - flow g v s t h k - op g j) := by
  obtain ⟨_, hg⟩ := τ.live
  have hh' := τ.cuspAdd hh
  have hz := ((hg.addTo_live hh' τ.ge).byState.diff hg.byState
    (hg.f.fderiv_right (m := ∞) (by simp)) (hg.gauge.inc hh')).clm_apply (hg.leap (hg.undo hj))
  simp only [one_mul] at hz
  have hv : r.Fare g a 0 (dform g v t k) := by
    have hc := τ.variation.addTo_gauge (du := t + undo g k) hg.toPerch (τ.dcusp.add (hg.undo hk))
      (τ.ge.mono fun h => by linarith) (s + undo g h)
    have hl := hc.cost.snd.fst.fst
    simpa only [dform, add_assoc] using! hl
  simp only [flow, sub_sub_sub_cancel_right]
  refine hz.congr ?_
  work_here [hg.gauge.good, hg.cd 2, hg.ok, hj.local_cd 2, hg.leap_add hv (hg.undo hj)] with x hs ha ho hj e
  have eq : dform g v t (k + j) = dform g v t k + undo g j := (add_assoc ..).symm

  rw [sub_apply]
  simp only [Pi.sub_apply]
  refine congrArg₂ _ ?_ ((Packet.align_back ha ho hj).symm.trans (Reduced.lin_resid hs _))
  rw [eq]
  simp only [form, state, addTo, patch_eq, add_assoc (stem g) s]
  exact (congrArg₂ (· - ·) (congrArg (fun z => fderiv ℝ Reduced.form.resid
    (posit g (stem g + (s + undo g h)) x.1 x.2) z)
    e) rfl).trans (by rw [map_add]; exact add_sub_cancel_left ..)

end Ledger

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge.Stagecraft
