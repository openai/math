module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Game
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Arrivals
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Mix
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.TangencyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Fit
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fredholm
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Slab resolution by a compact path update

The IVP is solved by an implicit function theorem, for an unknown
which encodes a field on a whole period-length slab. We already have:

* a regularity theory at nearby periodic solutions;
* well-behaved **decoding**: read trial field and run exact slot
  dynamics;
* a compactifying **update** for the trial field, by a wave solve;
* criteria for fixed points (full equation and initial data);
* **prediction** by another wave solve in the high-regularity class,
  correct at fixed points;
* uniqueness for the genuine linearized PDE on the slab.

All this holds at polynomial cost. Now we use approximate linear
uniqueness to get the polynomial cost inverse needed for the implicit
function theorem. Thus our update composition has an implicit fixed
point map on the full parameter space (including input data).
See `SetUp.resolve`.

We finish by repackaging the implicit solution, prediction, propagator
part and nonlinear part into the internal model interface specified in
`Game`, in particular identifying model derivatives with genuine linear
solutions, and capturing actual nearby periodic solutions. Main result:
`Game.Valid.model`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug

set_option autoImplicit false
set_option synthInstance.maxSize 512
open scoped Accelerate FastAdditive BoardMemo
noncomputable section

open StableAttractors.Extensions

open _root_.Filter Topology Set Scale
open Source (Config)

variable {c : Config} {g : Game c} {Q : Film} {K : Scale} {s : Stage}

/-! ## Calculus helpers -/

section
variable {U V W : Type}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem pair_reg
    {x y : ℋ U} {z : ℋ V} {f : ℋ (U × V → W)} {n : ℕ}
    (hf : K.PolyAt n f (x, z)) (hy : K.Negl (y-x)) :
    Ev (CAt n f (y, z)) :=
  (hf.transfer (y := (y, z)) (hy.prodMk .refl)).reg _ le_rfl

theorem derive_via {f : ℝ → U} {v : U} {g : ℝ → V} {w : V}
    (hf : HasDerivAt f v 0) (hg : HasDerivAt g w 0) (L : U →L[ℝ] V)
    (he : ∀ᶠ r in 𝓝 0, g r = L (f r)) :
    w = L v :=
  hg.unique ((L.hasFDerivAt.comp_hasDerivAt 0 hf).congr_of_eventuallyEq he)

variable {x v : ℋ U} {γ : ℋ (ℝ → U)}

/-- Restrict the first variable to a curve and differentiate. -/
theorem mod_dot {n : ℕ∞} {ι : Type} [Axes V ι] {y : ℋ V} {f : ℋ (U × V → W)}
    (hf : K.PolyAt n f (x, y)) (hγ : Ev (γ 0 = x ∧ HasDerivAt γ v 0)) (hv : K.Modt v)
    (w : List ι) (hw : (w.length : ℕ∞)+1 ≤ n) :
    K.Modt (pds w (fun z => deriv (fun r => f (γ r, z)) 0) y) := by
  have hn := le_trans (le_add_self : 1 ≤ (w.length : ℕ∞)+1) hw
  have he : K.PolyAt w.length (fun z => deriv (fun r => f (γ r, z)) 0) y := by
    refine ((hf.fderiv hw).fix_left.clm_apply (PolyAt.const (hv.prodMk Modt.zero))).congr
      fun z hz => ?_
    have h : K.Negl ((x, z)-(x, y)) := Negl.refl.prodMk hz
    evt [((hf.transfer h).has hn).1, hγ] with hf hγ
    exact (hf.differentiableAt.along_path (hγ.2.prodMk (hasDerivAt_const 0 z))
      (Prod.ext hγ.1 rfl)).deriv.symm
  exact ((he.via_snd (x := (x, y))).pds_right w (m := 0) (by simp)).val

end

/-! ## Feeding in the parameters

`Both`: parameter increments and pad. The search for fixed points
is for the second component to be fixed by the pad update `R`.
At any hit we prescribe the pad and already have a fixed point!
-/

def Play.desk (q : Play c) (t : ℝ) := Leaf.pack (level c) (base c) (q.state t)

theorem Play.Rolls.val [c.Ready] {q : Play c} (h : Rolls s q) (t : ℝ) :
    (q.desk t).val = q.state t :=
  Leaf.pack_val (h.has t (by costs c [])) (h.real t)

abbrev Game.Both (g : Game c) := g.In × g.Pad

namespace Engine

variable (e : Engine g Q)

/-- The input seam. -/
def seam (d : g.In) : Board c (base c) := d.2 + e.p.desk e.a

def key (y : g.Both) : g.Kit :=
  (y.1.1, Desk.re (e.seam y.1).val.slots, y.2)

/-- The resulting trial. -/
def tryAt (y : g.Both) := e.F (e.key y)

/-- Pad update via the wave evolution. -/
def R (y : g.Both) := e.rewrite (e.key y) (e.seam y.1).val

abbrev origin : g.Both := (0, g.pad e.a e.p)

/-- Ready to probe the equation with smooth variations through a hit. -/
structure Probe (q : Play c) (y : g.Both) : Prop where
  echo : e.Echo (e.key y) q
  fixed : y.2 = e.R y
  compat : g.free → q = e.p
  window : q.Window g.free e.a (e.a+g.s.L)
  host : q.Host
  budget : 6*c.W ≤ g.h
  near : ∀ᶠ v in 𝓝 y, e.Printed (e.key v) (e.seam v.1).val
  z (t) : t ∈ e.I → CAt (6*c.W : ℕ) (fun v => (e.tryAt v.1).slots v.2) (y, t)
  field (x) : x ∈ q.lab e.I → CAt (6*c.W : ℕ) (fun v => (e.tryAt v.1).g v.2) (y, x)

namespace SetUp
variable [c.Ready] {e : ℋ (Engine g Q)} (h : SetUp K e)
    {y : ℋ g.Both} {d : ℋ g.In} {q : ℋ (Play c)}
include h

theorem origin_mod : K.Modt e.origin := Modt.zero.prodMk h.modt_pad

theorem seam_poly {n : ℕ∞} :
    K.PolyAt n (fun y : g.Both => e.seam y.1) e.origin := by
  have hd : K.Modt (e.p.desk e.a) :=
    ((h.prepare.state _).lower (by costs c [])).pack
      (h.prepare.rolls.mono fun h => h.real _)
  exact (PolyAt.id h.origin_mod).fst.snd.add (.const hd)

theorem key_poly {n : ℕ∞} : K.PolyAt n e.key e.origin :=
  let a := PolyAt.id (n := n) h.origin_mod
  a.fst.fst.prodMk ((Ply.of_leaf h.seam_poly).slots.prodMk a.snd)

theorem key_origin : Ev (e.key e.origin = e.center) := by
  evt [h.prepare.rolls] with hp
  change ((0 : g.Mic), Desk.re (0 + e.p.desk e.a).val.slots, g.pad e.a e.p) =
    (0, e.p.slots e.a, g.pad e.a e.p)
  rw [zero_add, hp.val, hp.slots]

theorem bothMix : Mix K e (layers c) (bandwidth c) e.key
    (fun y => (e.seam y.1).val) e.origin :=
  ⟨h, by costs c [], le_rfl, h.key_poly, Negl.zero.congr
    (h.key_origin.mono fun h => (sub_eq_zero.mpr h).symm),
   (Ply.of_leaf h.seam_poly).lower (by costs c []) le_rfl⟩

theorem pressed : Mix.Pressed K e.a e.R e.origin := h.bothMix.pressed

theorem key_near (hy : K.Negl (y-e.origin)) : K.Negl (e.key y - e.center) :=
  h.bothMix.hit hy

theorem printed (hy : K.Negl (y-e.origin)) :
    Ev (e.Printed (e.key y) (e.seam y.1).val) :=
  (h.bothMix.printed hy).mono fun f => f (Leaf.real _) rfl

theorem printed_near (hy : K.Negl (y-e.origin)) :
    Ev (∀ᶠ z in 𝓝 y, e.Printed (e.key z) (e.seam z.1).val) :=
  monad_nhds (K := K) fun _ hz => h.printed (hz.trans hy)

theorem via_key {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {x : ℋ U} {f : ℋ (g.Kit × U → V)} {n : ℕ∞}
    (hf : K.PolyAt n f (e.center, x)) (hx : K.Modt x) (hn : 1 ≤ n) :
    K.PolyAt n (fun v => f (e.key v.1, v.2)) (e.origin, x) := by
  have b : K.PolyAt n (fun v => (e.key v.1, v.2)) (e.origin, x) :=
    (h.key_poly.via_fst (x := (e.origin, x))).prodMk (.via_snd (.id hx))
  exact PolyAt.comp (k := f)
    (hf.at_eq (h.key_origin.mono fun h => Prod.ext h rfl)) b hn

theorem trial_z {t : ℋ ℝ} (ht : Ev (t ∈ e.I)) :
    K.PolyAt (6*c.W : ℕ) (fun v => (e.tryAt v.1).slots v.2) (e.origin, t) :=
  h.via_key ((h.poly_slots t ht).lower (by costs c [])) (h.time_modt ht) (by costs c [])

theorem trial_g (hq : Ev (Play.Rolls g.s q)) {x : ℋ (X 4)} (hx : Ev (x ∈ q.lab e.I)) :
    K.PolyAt (6*c.W : ℕ) (fun v => (e.tryAt v.1).g v.2) (e.origin, x) := by
  have hs := hx.mono fun h => (Play.Charts.lab _).mp h
  have ht := hs.mono And.right
  have hb := hs.mp (hq.mono fun h hs => h.solves.charts.domain_subset h.stage hs.1)
  obtain ⟨_, _, hy⟩ := exists_cv_mem (compact_slab (Cyl.tube_closed _) Subset.rfl
    isCompact_Icc) (hb.and (h.moment_range ht))
  exact h.via_key ((h.poly_g ht hy).lower (by costs c [])) (Modt.of_cv hy) (by costs c [])

/-- At any hit we have a fixed point, ready for linearization. -/
theorem probe (hit : g.Hit K e.p e.a q d) :
    Ev (e.Probe q (d, g.pad e.a q)) := by
  let y : ℋ g.Both := (d, g.pad e.a q)
  have hy : K.Negl (y-e.origin) :=
    (negl_sub_origin.mpr hit.small).prodMk (h.negl_pad hit.toGuest)
  have rolls := (h.transfer hit.toGuest).1.prepare.rolls
  have hz : Ev (∀ t ∈ e.I,
      CAt (6*c.W : ℕ) (fun v => (e.tryAt v.1).slots v.2) (y, t)) :=
    Ev.forall_dep.mpr fun t => Ev.imp_iff.mpr fun ht =>
      pair_reg (h.trial_z ht) hy
  have hg : Ev (∀ x ∈ q.lab e.I,
      CAt (6*c.W : ℕ) (fun v => (e.tryAt v.1).g v.2) (y, x)) :=
    Ev.forall_dep.mpr fun x => Ev.imp_iff.mpr fun hx =>
      pair_reg (h.trial_g rolls hx) hy
  have bu : 6*c.W ≤ g.h := by costs c [h.budget]
  have compat : Ev (g.free → q = e.p) :=
    Ev.imp_iff.mpr fun f => hit.compat (Ev.const_iff.mp f)
  have a : Ev (g.free = false → e.a = 0) :=
    Ev.imp_iff.mpr fun f => h.origin (Ev.const_iff.mp f)
  -- Identify input seam and actual kit; echo, hence fixed.
  evt [rolls, hz, hg, h.printed_near hy, compat, a, h.prepare.rolls, hit.state, hit.feed_eq]
    with hq hz hg hn hf ha hp hs he
  have hs' : (e.seam d).val = q.state e.a := by
    rw [seam, Leaf.add, hp.val, hs, sub_add_cancel]
  have hm : g.Match e.p e.a (e.key (d, g.pad e.a q)) q := by
    refine ⟨hq.scene, hq.solves, he, ?_, rfl⟩
    change q.slots e.a = Desk.re (e.seam d).val.slots
    rw [hs', hq.slots]
  have hpr := hn.self_of_nhds
  have echo := hpr.echo hm hf hq.feed
  have fix := hpr.fixed_of_match hm hf (hs'.symm ▸ echo.starts)
  exact ⟨echo, fix, hf, ⟨by rw [hq.scene], ha⟩, hq.toHost, bu, hn, hz, hg⟩

end SetUp

/-! ## Linearizing through a hit -/

namespace Probe
variable {e} {q : Play c} {y : g.Both} (h : e.Probe q y)
include h

theorem scene : q.toStage = g.s := h.echo.looped.stage

theorem domain : q.slab e.I = e.D := congrArg (fun s : Stage => s.slab e.I) h.scene

theorem vary [c.Ready] {f : ℝ → g.Both} (h0 : f 0 = y)
    (hf : CAt (6*c.W : ℕ) f 0) (v : g.Mic)
    (hv : ∀ r, (f r).1.1 = y.1.1 + r • v) :
    q.Tangency g.free e.I (v.send g.move) (fun r => e.tryAt (f r)) := by
  have hn := hf.continuousAt.eventually (h0.symm ▸ h.near)
  have ht : q.Test e.I (v.send g.move) (fun r => e.tryAt (f r)) := {
    stage := .of_forall fun _ => h.scene.symm
    feed := .of_forall fun r => by
      rw [h.echo.same.feed]
      change _ + (f r).1.1.send _ = (_ + y.1.1.send _) + _
      rw [hv, Drive.add, Drive.smul, add_assoc]
    base := by rw [h0]; exact h.echo.same.same
    slots := fun t ht => ((h0.symm ▸ h.z _ ht)).comp (0, t)
      ((hf.comp (0, t) contDiffAt_fst).prodMk contDiffAt_snd)
    field := fun x hx => ((h0.symm ▸ h.field _ hx)).comp (0, x)
      ((hf.comp (0, x) contDiffAt_fst).prodMk contDiffAt_snd)
    exact := hn.mono fun _ hr => hr.exact
  }

  have hw := h.window
  have eq : e.a + g.s.L = e.a + q.L := by rw [h.scene]
  have ei : e.I = Icc e.a (e.a + q.L) := congrArg (Icc _) eq
  rw [eq] at hw
  rw [ei] at ht ⊢
  exact ht.tangency h.host hw ((Drive.reg ..).lower h.budget)

end Probe

/-! ## Testing the kernel of one minus the pad update

An approximate fixed vector of the pad differential determines a field
and slot variation. Differentiate two ways:

* Tangency identifies derivatives of intrinsic residual and initial
  values.
* On-domain, the residual is also the difference of two wave operator
  expressions (pulses), computed with pad and updated pad, respectively.
  There is an analogous initial-value formula.
* Hence we get negligible linearized residual and initial values. The
  linearized uniqueness theorem now gives decay of the variation on
  domain.
* This suffices: the provider of the compact differentiated pad update
  also supplies a detection theorem. In its outputs, negligible values
  on-domain imply negligibility **in pad norm**.

We need this quantitatively because in later applications the cost of
the implicit function theorem must stay polynomial. Exact kernel
testing alone would give just qualitative existence of local solution
branches.
-/

variable (v : g.Pad)

/-- Differential in the Pad slot. -/
def DR : g.Pad →L[ℝ] g.Pad :=
  (fderiv ℝ e.R e.origin).comp (.inr ..)

def lane (r : ℝ) : g.Both := (0, e.origin.2 + r • v)

def strip (r : ℝ) := e.tryAt (e.lane v r)

theorem motion : e.lane v 0 = e.origin ∧ HasDerivAt (e.lane v) (0, v) 0 :=
  ⟨by simp [lane, origin], (hasDerivAt_const ..).prodMk (hasDerivAt_affine ..)⟩

namespace Probe

variable [c.Ready] {e} (h : e.Probe e.p e.origin)
include h

theorem strip_var : e.p.Tangency g.free e.I 0 (e.strip v) := by
  rw [← Drive.zero (c := c) (B := g.B) (h := g.h) g.move]
  exact h.vary (e.motion v).1
    (contDiffAt_const.prodMk (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)))
    0 (fun _ => by rw [smul_zero, add_zero]; rfl)

omit [c.Ready] in
theorem lane_printed :
    ∀ᶠ r in 𝓝 0, e.Printed (e.key (e.lane v r)) (e.seam 0).val :=
  (e.motion v).2.continuousAt.eventually ((e.motion v).1.symm ▸ h.near)

theorem strip_slots : (Play.dot (e.strip v)).slots e.a = 0 := by
  refine ((h.strip_var v).zd _ h.echo.first).unique ((hasDerivAt_const _
    (Desk.re (e.seam 0).val.slots)).congr_of_eventuallyEq ?_)
  exact (h.lane_printed v).mono fun _ hr => hr.slots

theorem strip_defect {x} (hx : x ∈ e.D) :
    HasDerivAt (fun r =>
      let y := e.lane v r
      let A := e.eqn (e.key y)
      y.2.take.pulse A e.mode x - (e.R y).take.pulse A e.mode x)
      (e.p.linDefect g.free 0 (Play.dot (e.strip v)) (e.p.phi x)) 0 :=
  ((h.strip_var v).defect x (by rwa [h.domain])).congr_of_eventuallyEq
    ((h.lane_printed v).mono fun _ hr => (hr.defect_diff hx).symm)

theorem strip_snap {x} (hx : x ∈ g.s.slice e.a) :
    HasDerivAt (fun r =>
      let y := e.lane v r
      picture (y.2.take.y e.a) x - picture ((e.R y).take.y e.a) x)
      ((e.p.linSnap 0 (Play.dot (e.strip v)) e.a).pair x) 0 :=
  (((h.strip_var v).snap _ h.echo.first x (by rwa [h.scene])).sub_const
    (picture (e.seam 0).val.wave x)).congr_of_eventuallyEq
      ((h.lane_printed v).mono fun _ hr => (hr.snap_diff hx).symm)

theorem strip_view {x} (hx : x ∈ e.D) :
    e.p.linG (Play.dot (e.strip v)) x = v.render x :=
  derive_via (e.motion v).2.snd_val ((h.strip_var v).field x (by rwa [h.domain]))
    (Torus.Fld.eval (by costs c []) (X.tail x) ∘L Slate.atTime _ _ _ (x 0))
    ((h.lane_printed v).mono fun _ hr => Game.trial_G (hr.clear.ok.pose _ hx.2))

end Probe

namespace SetUp
variable [c.Ready] {e : ℋ (Engine g Q)} (h : SetUp K e) {v : ℋ g.Pad}
include h

theorem anchor_probe : Ev (e.Probe e.p e.origin) :=
  h.probe h.toValid.refl

theorem anchor_R : Ev (e.R e.origin = e.origin.2) :=
  h.anchor_probe.mono fun h => h.fixed.symm

section
variable (hk : K.Negl (v-e.DR v))
include hk

/-- In an approximate kernel direction, the pads (input and updated)
have negligibly different tangents. Test both via a common functional;
we use this with the wave operator and with time slice evaluation. -/
theorem test {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℋ (g.Both × g.Pad → V)} (hf : K.PolyAt 1 f (e.origin, e.origin.2))
    {d : ℋ V} (hd : Ev (HasDerivAt (fun r =>
      let y := e.lane v r
      f (y, y.2) - f (y, e.R y)) d 0)) :
    K.Negl d := by
  obtain ⟨hf, hm⟩ := hf.has le_rfl
  have hng : K.Negl ((((0 : g.In), v), v) - ((0, v), e.DR v)) := Negl.refl.prodMk hk
  refine (hm.at_negl hng).congr ?_
  evt [h.anchor_R, (h.pressed.poly.has (by costs c [])).1, hf, hd] with h0 hR hf hd
  obtain ⟨x, y⟩ := e.motion v
  have z := hR.differentiableAt.along_path y x
  have i := hf.differentiableAt.along_path (y.prodMk y.snd_val) (congrArg (fun a => (a, a.2)) x)
  have j := hf.differentiableAt.along_path (y.prodMk z) (Prod.ext x ((congrArg e.R x).trans h0))
  rw [map_sub]
  exact (i.sub j).unique hd

theorem negl_snap {x : ℋ (X 3)} (hx : Ev (x ∈ g.s.slice e.a)) :
    K.Negl ((e.p.linSnap 0 (Play.dot (e.strip v)) e.a).pair x) :=
  h.test hk
    ((Slate.poly_picture (by costs c []) (by costs c []) h.modt_pad e.a x).via_snd
      (x := (e.origin, e.origin.2)))
    ((h.anchor_probe.and hx).mono fun h => h.1.strip_snap v h.2)

theorem negl_defect {x : ℋ (X 4)} (hx : Ev (x ∈ e.D)) :
    K.Negl (e.p.linDefect g.free 0 (Play.dot (e.strip v)) (e.p.phi x)) :=
  h.test hk (h.via_key (h.poly_pulse hx) h.modt_pad le_rfl)
    ((h.anchor_probe.and hx).mono fun h => h.1.strip_defect v h.2)

variable (hv : K.Modt v)
include hv

theorem negl_render {x : ℋ (X 4)} (hx : Ev (x ∈ e.D)) : K.Negl (v.render x) := by
  have a := h.anchor_probe
  have t := a.mono fun h => h.strip_var v
  have m : K.Modt ((0 : g.In), v) := Modt.zero.prodMk hv
  have d := Ev.all (e.motion v)
  suffices K.Negl (e.p.linG (Play.dot (e.strip v)) x) by
    exact this.congr ((a.and hx).mono fun h => h.1.strip_view v h.2)
  refine h.linear_unique h.host_ev h.start (a.mono fun h => h.window)
    (t.mono fun h => h.reg) (t.mono fun h => h.slots)
    ?_ (fun _ hy w hw => mod_dot (h.trial_g h.prepare.rolls hy) d m w (by costs c [hw]))
    (fun _ ht w hw => mod_dot (h.trial_z ht) d m w (by costs c [hw]))
    (Negl.zero.congr (a.mono fun h => (h.strip_slots v).symm)) (fun _ => h.negl_snap hk) hx
  intro y hy
  obtain ⟨z, hz⟩ := Ev.exists_iff.mp hy
  refine (h.negl_defect hk (x := z) ?_).congr (hz.mono fun h => congrArg _ h.2)
  evt [hz, a] with hz p
  rw [← p.domain]; exact hz.1

theorem negl_v : K.Negl v := by
  have n : K.Negl (e.DR v) := by
    refine h.pressed.kernel (v := (0, v)) (Modt.zero.prodMk hv) fun x hx => ?_
    have p := g.poly_render hv x
    exact negl_sub_origin.mp ((p.fix_right.negl (by costs c []) hk.symm).trans
      (negl_sub_origin.mpr (h.negl_render hk hv hx)))
  exact negl_sub_origin.mp (hk.trans (negl_sub_origin.mpr n))

end

theorem strong : Strong K (1-e.DR) := by
  refine Strong.test ?_ fun _ hv hk => h.negl_v hk hv
  evt [h.pressed.compact] with hc
  have hc' : IsCompactOperator e.DR := hc.comp_clm (ContinuousLinearMap.inr ..)
  rw [sub_eq_add_neg]
  exact Fredholm.id.add_compact (K := -e.DR) hc'.neg

end SetUp

/-! ## Implicit resolution -/

structure Resolved (K : Scale) (e : ℋ (Engine g Q)) (H : ℋ (g.In → g.Pad)) : Prop
    extends SetUp K e where
  poly : K.PolyAt (6*c.W : ℕ) H 0
  origin_eq : Ev (H 0 = e.origin.2)
  localize (d : ℋ g.In) (hd : K.Negl d)
    (w : ℋ g.Pad) (hw : K.Negl (w - e.origin.2)) :
    Ev (w = e.R (d, w) ↔ w = H d)

theorem SetUp.resolve [c.Ready] {e : ℋ (Engine g Q)} (h : SetUp K e) :
    ∃ H, Resolved K e H :=
  let ⟨H, a, b, d⟩ := implicit_self (n := (6*c.W : ℕ)) (by costs c [])
    (h.pressed.poly.lower (by costs c [])) h.anchor_R h.strong
  ⟨H, h, a, b, d⟩

/-! ## Model definitions and dynamics at an output -/

variable (H : g.In → g.Pad)

def route (d : g.In) : g.Kit := e.key (d, H d)

def shift (t : ℝ) (d : g.In) : State c :=
  e.predict (e.route H d) t (e.p.state e.a) - e.p.state t

def model : g.IVP e.a where
  record r d := (e.F (e.route H d)).trace g.s e.I r
  prop t d := e.prop (e.route H d) t
  bias t d := Leaf.pack (level c) (roof c g.h) (e.shift H t d)

/-- A regular output of the slab solver. -/
structure Output (d : g.In) : Prop extends e.StageSet (e.route H d) where
  rolls : Play.Rolls g.s e.p
  rich : base c ≤ roof c g.h
  fit : roof c g.h ≤ g.cap
  happy : e.Happy (e.route H d)
  seam_ok : e.Starts (e.route H d) (e.seam d).val

namespace Output

variable [c.Ready] {e H} {d : g.In} (h : e.Output H d) {t : ℝ}
include h

theorem seam_val : (e.seam d).val = d.2.val + e.p.state e.a := by
  rw [seam, Leaf.add, h.rolls.val]

theorem bias_val (ht : t ∈ e.I) :
    ((e.model H).bias t d).val = e.shift H t d := by
  have le : roof c g.h ≤ high c := by costs c []
  have ha := h.rolls.has e.a le
  refine Leaf.pack_val ((h.predict_has ha h.fit ht).sub (h.rolls.has t le)) ?_
  rw [shift, HScale.bar_sub]
  exact congrArg₂ (· - ·) (h.predict_real (h.rolls.real _) ha h.fit ht) (h.rolls.real _)

theorem predict_val (ht : t ∈ e.I) :
    (e.model H).predict t d + e.p.state t =
      e.predict (e.route H d) t (e.seam d).val := by
  have ha := h.rolls.has e.a (show base c ≤ high c by costs c [])
  rw [Game.IVP.predict, h.bias_val ht, shift,
    add_assoc, sub_add_cancel, h.seam_val,
    h.predict_add ha d.2.has (h.rich.trans h.fit) ht]
  rfl

theorem holds (ht : t ∈ e.I) :
    g.s.Holds (base c) t ((e.F (e.route H d)).snap t).ofReal
      ((e.model H).predict t d + e.p.state t) := by
  rw [h.predict_val ht]
  exact h.predict_holds h.happy h.seam_ok (Leaf.real _) (Leaf.has _)
    (by costs c []) (h.rich.trans h.fit) ht

variable {r : ℕ} (hr : r ≤ 4*c.W)
include hr

theorem reports : Reports ((e.model H).record r d)
    (e.F (e.route H d)).G (e.F (e.route H d)).slots :=
  (h.clear.lower (by costs c [hr])).trace

theorem capture {q : Play c} (hq : e.Echo (e.route H d) q) :
    (e.model H).record r d = q.trace g.s e.I r ∧
    ∀ t ∈ e.I, (e.model H).predict t d = q.state t - e.p.state t := by
  refine ⟨hq.same.symm.trace (h.clear.lower (by costs c [hr]))
    ((hq.looped.clear _).lower hr), ?_⟩
  intro t ht
  rw [(hq.exact_data ht (by costs c []) (h.holds ht)).2, add_sub_cancel_right]

end Output

/-! ## Model estimates and closure -/

namespace Resolved
variable [c.Ready] {e : ℋ (Engine g Q)} {H : ℋ (g.In → g.Pad)}
    (h : Resolved K e H) {d : ℋ g.In} {t : ℋ ℝ}
include h

theorem pad_near (hd : K.Negl d) : K.Negl (H d-e.origin.2) :=
  (h.poly.negl (by costs c []) (negl_sub_origin.mpr hd)).congr
    (h.origin_eq.mono fun e => congrArg (_ - ·) e)

theorem both_near (hd : K.Negl d) : K.Negl ((d, H d)-e.origin) :=
  (negl_sub_origin.mpr hd).prodMk (h.pad_near hd)

theorem route_near (hd : K.Negl d) : K.Negl (e.route H d - e.center) :=
  h.key_near (h.both_near hd)

theorem route_poly {n : ℕ∞} (hn : n ≤ (6*c.W : ℕ)) :
    K.PolyAt n (e.route H) 0 := by
  refine PolyAt.lower ?_ hn
  exact (h.key_poly.transfer (h.both_near .zero)).comp (f := fun y => (y, H y)) (x := 0)
    ((PolyAt.id .zero).prodMk h.poly)
    (by costs c [])

theorem roof_cap : roof c g.h + 20 ≤ g.cap := by
  unfold Game.cap; costs c [h.budget]

theorem bias (ht : Ev (t ∈ e.I)) : K.PolyAt 14 ((e.model H).bias t) 0 := by
  have m : Mix K e 32 g.cap (e.route H) (fun _ => e.p.state e.a) 0 :=
    ⟨h.toSetUp, by decide, by costs c [], h.route_poly (by costs c []),
      h.route_near .zero, Ply.const ((h.prepare.state _).lower (min_le_left ..))⟩
  have cst := (h.prepare.state t).lower (show roof c g.h ≤ high c by costs c [])
  exact ((m.predict_ply ht le_rfl le_rfl (j := roof c g.h) (by costs c [h.budget])
    (n := 14) (by costs c [h.roof_cap]) (by decide)).sub (.const cst)).leaf

theorem regular : g.Regular K e.p e.a (e.model H) where
  toValid := h.toValid
  record {r} hr := by
    have a := (h.trace (m := 14) (k := r) (by costs c [hr])).transfer (h.route_near .zero)
    exact a.comp (h.route_poly (by costs c [])) (by decide)
  bias ht := h.bias ht
  prop {_} ht {_} hd {_} hk := ⟨h.mild_prop (h.route_near hd) ht (by omega),
    ((h.stageSet (h.route_near hd)).and ht).mono fun h => h.1.prop_real h.2⟩
  contract ha {_} hd {_} hk := h.contract ha (h.route_near hd) hk
  packed {_} ht {j k} hj le x hx := by
    have m : Mix K e 32 k (e.route H) (fun _ => x.val) 0 :=
      ⟨h.toSetUp, by decide, by costs c [], h.route_poly (by costs c []),
        h.route_near .zero, Ply.of_leaf (.const hx)⟩
    exact (m.prop_ply ht (j := j) (n := 15) (by omega) (by omega) (by decide)).leaf

theorem output (hd : K.Negl d) : Ev (e.Output H d) := by
  have hr : base c ≤ roof c g.h := by costs c [h.budget]
  have hl : roof c g.h ≤ g.cap := by have := h.roof_cap; omega
  evt [h.printed (h.both_near hd), h.localize d hd _ (h.pad_near hd), h.prepare.rolls]
    with hp he hq
  obtain ⟨a, b⟩ := hp.fixed (he.mpr rfl)
  exact ⟨hp.toStageSet, hq, hr, hl, a, b⟩

theorem probe_hit {q : ℋ (Play c)} (hit : g.Hit K e.p e.a q d) :
    Ev (e.Probe q (d, H d)) := by
  evt [h.localize d hit.small _ (h.negl_pad hit.toGuest), h.probe hit] with he hp
  rw [← he.mp hp.fixed]
  exact hp

theorem close (glue : Game.Glue c) (hc : g.free = false) (hf : g.h = forceReg c)
    (hd : K.Negl d) (hw : Ev (d.2.val.Has (c.r+1)))
    (he : Ev (Cyl.Periodic (d.1.send g.move).force g.s.L))
    (hfix : Ev ((e.model H).predict g.s.L d = d.2.val)) :
    ∃ q, g.Hit K e.p e.a q d := by
  have f : Full K e := ⟨h.toSetUp, hc, hf⟩
  have o := h.output hd
  have hh : Ev (g.s.Holds (c.r+1) g.s.L ((e.F (e.route H d)).snap g.s.L).ofReal
      (e.seam d).val) := by
    evt [o, f.zero, f.end_mem, hw, hfix]
      with o hz ht hw he
    have hl := o.holds ht
    rw [he, o.rolls.looped.state.eq] at hl
    rw [o.seam_val, hz]
    exact ⟨hw.add (o.rolls.has _ (by costs c [])), hl.fixed, hl.agree⟩
  obtain ⟨q, gq, eq, sq⟩ := f.close glue (h.route_near hd) he
    (o.mono fun h => ⟨h.happy, h.seam_ok⟩) hh
  refine ⟨q, gq, by simp [hc], eq, ?_, hd⟩
  evt [o, sq] with o sq
  rw [sq, o.seam_val, add_sub_cancel_right]

end Resolved
end Engine

/-! ## Interpreting the model differential -/

namespace Play.Tangency
open scoped Price
variable {q : Play c} {F : Bool} {I : Set ℝ} {u : Feed ℝ} {p : ℝ → Play c}
    (h : q.Tangency F I u p)
include h

theorem solves [c.Ready] (he : ∀ᶠ r in 𝓝 0, EqOn (q.defect F (p r)) 0 (q.slab I)) :
    q.LinWith F I u (Play.dot p) where
  reg := h.reg.lower (by omega)
  wave := by
    rintro _ ⟨x, hx, rfl⟩
    exact sub_eq_zero.mp ((h.defect x hx).unique ((hasDerivAt_const _ 0).congr_of_eventuallyEq
      (he.mono fun _ h => h hx)))
  slots := h.slots

variable {k : ℕ} (hs : q.toStage = s)
include hs

theorem trace {U : ℝ → Record c ℝ s I k} {V}
    (hd : HasDerivAt U V 0) (hr : ∀ᶠ r in 𝓝 0, Reports (U r) (p r).G (p r).slots) :
    q.linTrace s I k (Play.dot p) = V := by
  let P (v : Record c ℝ s I k) :=
    EqOn v.1.val (q.linG (Play.dot p)) (s.slab I) ∧ EqOn v.2.val (Play.dot p).slots I
  have hv : P V := by
    constructor
    · intro x hx
      exact (derive_via hd.fst_val (h.field x (by rwa [hs])) (CKSpace.eval [] x)
        (hr.mono fun _ h => (h.field.val hx).symm)).symm
    · intro t ht
      exact (derive_via hd.snd_val (h.zd t ht) (CKSpace.eval [] t)
        (hr.mono fun _ h => (h.slots.val ht).symm)).symm
  have hq : P (q.linTrace s I k (Play.dot p)) := Classical.epsilon_spec ⟨V, hv⟩
  exact Prod.ext (CKSpace.ext ((hq.1.trans hv.1.symm).mono interior_subset))
    (CKSpace.ext ((hq.2.trans hv.2.symm).mono interior_subset))

variable (hk : 5 ≤ k) {t : ℝ} (ht : t ∈ I)
    {U : ℝ → Board c k} {V : Board c k} (hd : HasDerivAt U V 0)
include hk ht hd

theorem agree
    (he : ∀ᶠ r in 𝓝 0, Snap.Agree (s.slice t) ((p r).snap t).ofReal (U r).val.decode) :
    Snap.Agree (s.slice t) (q.linSnap u (Play.dot p) t).ofReal V.val.decode := by
  apply (Snap.agree_decode V.has V.real hk).mpr
  have e := he.mono fun _ h => (Snap.agree_decode (Leaf.has _) (Leaf.real _) hk).mp h
  constructor
  · exact derive_via hd (h.zd t ht) (slotMap c k ∘L Leaf.inc)
      (e.mono fun _ h => h.1)
  · intro x hx
    exact derive_via hd (h.snap t ht x (by rwa [hs]))
      (pictureMap (by price only [hk]) x ∘L ContinuousLinearMap.snd .. ∘L
        (State.splitSpace c k).toContinuousLinearMap ∘L Leaf.inc)
      (e.mono fun _ h => h.2 hx)

theorem holds (hv : s.Valid)
    (he : ∀ᶠ r in 𝓝 0, s.Holds k t ((p r).snap t).ofReal (U r).val) :
    s.Holds k t (q.linSnap u (Play.dot p) t).ofReal V.val := by
  refine ⟨V.has, ?_, h.agree hs hk ht hd (he.mono fun _ h => h.agree)⟩
  obtain ⟨_, a⟩ := hv.project_op c k
  exact congrArg HScale.Space.val (derive_via hd (Leaf.inc.hasFDerivAt.comp_hasDerivAt 0 hd)
    ((a t).clm.restrictScalars ℝ ∘L Leaf.inc) (he.mono fun _ h => HScale.Space.ext h.fixed.symm)).symm

end Play.Tangency

namespace Engine

variable (e : Engine g Q) (H : g.In → g.Pad)
variable {k j r : ℕ} (v : g.View k j r)

/-- Regularity packet at higher entry level, for differentiating
the model along lines. -/
structure Showing (d : g.Entry k) : Prop extends e.Output H (g.lower v.enter d) where
  display (t) : t ∈ e.I →
    DifferentiableAt ℝ ((e.model H).display v t) d ∧
    ((e.model H).display v t d).1.val = (e.model H).predict t (g.lower v.enter d)
  pad : CAt (6*c.W : ℕ) H (g.lower v.enter d)

theorem Resolved.showing [c.Ready] {e : ℋ (Engine g Q)} {H : ℋ (g.In → g.Pad)}
    (h : Resolved K e H) {d : ℋ (g.Entry k)} (hd : K.Negl d) :
    Ev (e.Showing H v d) := by
  have hp := hd.fixL (g.lower v.enter)
  have pad := (h.poly.on_negl hp).reg (6*c.W) le_rfl
  refine Ev.mp ?_ (((h.output hp).and pad).mono fun ho hd => ⟨ho.1, hd, ho.2⟩)
  refine Ev.forall_dep.mpr fun _ => Ev.imp_iff.mpr fun ht => Ev.and ?_ (h.regular.display_val ht v hd)
  exact (((h.regular.display ht v).on_negl hd).has (by decide)).1.mono fun h => h.differentiableAt

section
variable [c.Ready] {e H v} {d : g.Entry k}

theorem Showing.full (h : e.Showing H v d) {t} (ht : t ∈ e.I) :
    g.s.Holds j t ((e.F (e.route H (g.lower v.enter d))).snap t).ofReal
      (((e.model H).display v t d).1 + Leaf.pack _ _ (e.p.state t)).val := by
  have le : j ≤ high c := by costs c [v.room]
  refine ⟨Leaf.has _, ?_, ?_⟩ <;>
    rw [Leaf.add, (h.display _ ht).2, Leaf.pack_val (h.rolls.has _ le) (h.rolls.real _)]
  · exact (h.holds ht).fixed
  · exact (h.holds ht).agree

theorem Probe.tangent {q : Play c} (hn : ∀ᶠ y in 𝓝 d, e.Showing H v y)
    (h : e.Probe q (g.lower v.enter d, H (g.lower v.enter d))) :
    (e.model H).Tangent v d q := by
  intro w
  have ho := hn.self_of_nhds
  have der := hasDerivAt_affine d w 0
  have tend : Tendsto (fun r : ℝ => d+r • w) (𝓝 0) (𝓝 d) := by
    simpa only [ContinuousAt, zero_smul, add_zero] using der.continuousAt
  have hw := tend.eventually hn

  -- Smooth variation through the hit.
  let y := fun r : ℝ => g.lower v.enter (d+r • w)
  have a : CAt (6*c.W : ℕ) y 0 :=
    (g.lower v.enter).contDiff.comp_contDiffAt 0 (contDiffAt_const.add
      (contDiffAt_id.smul contDiffAt_const))
  have hz : y 0 = g.lower v.enter d := by simp only [y, zero_smul, add_zero]
  have var := h.vary (f := fun r => (y r, H (y r))) (by rw [hz])
    (a.prodMk ((hz.symm ▸ ho.pad).comp 0 a)) w.1 (fun _ => rfl)

  -- Linearization: solves; starts correctly; output realized.
  refine ⟨_, ?_, var.reg, ?_, ?_⟩
  · apply var.solves
    filter_upwards [hw] with r hr
    rw [h.domain]
    by_cases hf : g.free
    · rw [h.compat hf]; exact hr.happy
    · have he : q.defect g.free = e.p.defect g.free := by funext z; simp [Play.defect, hf]
      rw [he]; exact hr.happy
  · rw [← g.lower_val v.enter]
    have df := (g.lower v.enter).hasFDerivAt.comp_hasDerivAt _ der
    exact var.agree h.scene (by costs c []) h.echo.first (df.snd_val.add_const (e.p.desk e.a))
      (hw.mono fun _ h => h.seam_ok)
  · intro t ht
    have df := (ho.display t ht).1.along_line w
    exact ⟨var.holds h.scene ((by decide : 5 ≤ 10).trans v.output) ht
        (df.fst_val.add_const _) ho.valid (hw.mono fun _ h => h.full ht),
      var.trace h.scene df.snd_val (hw.mono fun _ h => h.reports v.limit)⟩

end

theorem SetUp.model [c.Ready] {e : ℋ (Engine g Q)} (h : SetUp K e) :
    ∃ F, g.Model K e.p e.a F := by
  obtain ⟨H, m⟩ := h.resolve
  refine ⟨e.model H, m.regular, ?_, ?_, fun glue hc hf => m.close glue hc hf⟩
  · intro q d hit r hr
    evt [m.output hit.small, m.probe_hit hit] with ho hp
    exact ho.capture hr hp.echo
  intro q k j r v d hit
  have hn : Ev (∀ᶠ y in 𝓝 d, e.Showing H v y) :=
    monad_nhds (K := K) fun _ hy =>
      m.showing v (negl_sub_origin.mp (hy.trans (negl_sub_origin.mpr hit.small)))
  evt [hn, m.probe_hit (hit.lower v.enter)] with hn hp
  exact hp.tangent hn

end Engine

/-- Polynomially controlled model on one slab. -/
public theorem Game.Valid.model [c.Ready] {p : ℋ (Play c)} {a : ℋ ℝ}
    (h : g.Valid K p a) : ∃ F, g.Model K p a F :=
  let ⟨_, _, _, e⟩ := Engine.setup h
  e.model

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug
