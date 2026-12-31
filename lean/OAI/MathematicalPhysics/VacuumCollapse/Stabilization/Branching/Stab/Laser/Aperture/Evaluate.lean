module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Aperture.Outer.Match
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.GlobalK.Run
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Aperture.Locality
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Aperture.After
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Spot
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Wrap.API
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Control.Pool
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Wiring
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.GeometryAPI
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Aperture

/-!
# Interior evaluation

We fill `Color` from raw solutions, using the physical realization and
its variation. On an overlap edge, matching raw solutions imply
agreement of physical fields: outside the phase aperture (where
matching didn't test phase), the oscillatory data vanish.
-/

@[expose] public section

set_option autoImplicit false

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open Filter
open scoped Topology ContDiff

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Set Branching.Ultra SmoothBranching.Ultra Branching.EAlg SmoothBranching.EAlg
open scoped SmoothBranching.FastInstances SmoothBranching.Weyl.Fast

open Branching.Stab.Laser.GlobalK SmoothBranching.Stab.Laser.GlobalK Branching.Stab.Port.Control SmoothBranching.Stab.Port.Control Branching.Stab.Laser.Ray SmoothBranching.Stab.Laser.Ray Branching.WJ SmoothBranching.WJ

open scoped Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

namespace Evaluation

open Outer (patch)
open Paint (Coat)

private def patchOf (k : Key) (i : Fin k.count) :=
  k.fleet.diamond i (7*k.fleet.L)

section

variable {k : Key} {i : Fin k.count}

private lemma edge (c : k.Core) :
    patchOf k i ∩ k.fleet.clear ⊆ k.overlap i k.low :=
  let h := c.geometry
  have le : 7*k.fleet.L ≤ k.low :=
    mul_le_mul_of_nonneg_right (by norm_num) h.L_pos.le
  fun _ hx => ⟨k.fleet.diamond_mono _ le hx.1,h.clear_subset hx.2⟩

private lemma good {x : Hy (V 4)} {v : Hy (Ten ℝ)}
    (c : k.Core) (hx : Ev (x ∈ patchOf k i))
    (hv : ‖v - k.base x‖ ≺ 1) :
    Ev (Reduced.Good v) := by
  let h := c.geometry
  have sub : closure (patchOf k i) ⊆ k.zone :=
    (h.diamond_closure i h.seven_lt_maxT le_rfl).trans (h.diamond i)
  have im : IsCompact (k.base '' closure (patchOf k i)) :=
    (h.diamond_compact _ h.seven_lt_maxT).image_of_continuousOn
      fun _ hx => (c.base_cd (sub hx)).continuousAt.continuousWithinAt
  obtain ⟨δ,hδ,hd⟩ := im.exists_cthickening_subset_open Reduced.isOpen_good
    (image_subset_iff.mpr fun _ h => c.base_good (sub h))
  filter_upwards [hx,hv.lt_mul hδ] with _ hx hv
  exact hd (Metric.mem_cthickening_of_dist_le _ _ _ _
    (mem_image_of_mem _ (subset_closure hx)) (by simpa [dist_eq_norm] using hv.le))

end

/-! ### Combining responses -/

/-- Assemble two real responses as one complexified solution. -/
def blend {E : Type} [AddCommGroup E] [Module ℝ E] (v : Bool → E) : Cx E :=
  Cx.pair (v false) (v true)

section

variable {E : Type} [AddCommGroup E] [Module ℝ E]

private lemma split (u : Cx E) (w : ℂ) :
    u w = w.re • u (probe false) - w.im • u (probe true) :=
  congrArg (fun v : Cx E => v w) (Cx.pair_self u).symm

end

private lemma blend_coat {R b} [GRel R b]
    {v : Hy (Bool → MeanFn)} {x : Hy (V 4)} {k : ℕ} {w : Hy ℂ}
    (h : ∀ j, Coat R k (v j) x) (hw : ‖w‖ ≲ 1) :
    Coat R k (blend v w) x :=
  ((h false).smul (.trans (.of_abs_le (.of_forall (Complex.abs_re_le_norm w
    |>.trans (le_abs_self _)))) hw)).sub
  ((h true).smul (.trans (.of_abs_le (.of_forall (Complex.abs_im_le_norm w
    |>.trans (le_abs_self _)))) hw))

private lemma blend_match {v : Bool → MeanFn} {θ : Turf} (d : Cx (Band θ))
    {x : V 4} (h : ∀ j, v j x = (d (probe j)).u.uncurry x) (w : ℂ) :
    blend v w x = (d w).u.uncurry x := by
  rw [split d w]
  change w.re • v false x - w.im • v true x = _
  rw [h,h]; rfl

def miss (p : V 4 → Reduced.Param) (u : MeanFn) (t : ℝ)
    (q : Cx (Ground (Ten ℝ))) (v : Bool → MeanFn) (j : Bool) : MeanFn :=
  (fun x => (Reduced.form.lin (p x, j2 u x)).resid (j2 (v j) x))
    - t • (q (probe j)).uncurry

private lemma blend_equation {x} {p : V 4 → Reduced.Param} {u : MeanFn}
    {v : Bool → MeanFn} (t : ℝ) (q : Cx (Ground (Ten ℝ)))
    (hu : Reduced.Good (u x)) (hv : ∀ j, ContDiffAt ℝ 2 (v j) x) (w : ℂ) :
    dop p u (blend v w) x = blend (miss p u t q v) w x + t • (q w).uncurry x := by
  rw [split q w]
  let m j := (Reduced.form.lin (p x, j2 u x)).resid (j2 (v j) x)
  let f j := (q (probe j)).uncurry x
  unfold dop
  rw [← Reduced.lin_resid (z := (p x, j2 u x)) hu]
  have add : blend v w = w.re • v false + (-w.im) • v true := by
    rw [neg_smul, ← sub_eq_add_neg]
    rfl
  have c (r : ℝ) (j) : ContDiffAt ℝ 2 (r • v j) x := (hv j).const_smul r
  rewrite [add,j2_add (c _ _) (c _ _),j2_smul,j2_smul,
    LC.resid_add,LC.resid_smul,LC.resid_smul]
  change w.re • m false + (-w.im) • m true =
    w.re • (m false - t • f false) - w.im • (m true - t • f true) +
      t • (w.re • f false - w.im • f true)
  rw [smul_sub, smul_sub, smul_sub, smul_comm t, smul_comm t w.im, neg_smul]
  abel

/-! ### Actual interior evaluations -/

open Inlay (Disk limited)
open Polar.Shop Branching.Stab.Laser.Exterior SmoothBranching.Stab.Laser.Exterior

variable [Base] [Layout] [Plan] [Keys] [RawI]
variable {e : Cal.Env}

def wet (e : Cal.Env) : Hy (Cue e → Jar e) :=
  fun p i => (focus e i).phys pulse.a (RawI.path e i p)

def drops (r : Request e) (i : Fin (Base.count e)) : Hy (Bool → MeanFn) :=
  fun j => (focus e i).vary pulse.a (RawI.path e i r.point) (RawI.response r i j)

def faults (r : Request e) (i : Fin (Base.count e)) : Hy (Bool → MeanFn) :=
  miss (key e).param (wet e r.point i) (pulse.a ^ 4) r.force (drops r i)

@[instance_reducible]
def makeColor : Color where
  u := wet
  s e := fun p i => op (key e).param (wet e p i)
  du r := blend fun j i => drops r i j
  ds r := blend fun j i => faults r i j

attribute [local instance] makeColor

variable [Requested] [Album.Base] [TableAPI]
  [Kit] [RawE] [RawI.API] [Outer] [Outer.Match]

private lemma ready (he : Requested.valid e) {p : Hy (Cue e)} (hp : Disk p) :
    Color.Wet p := by
  let res i := (RawI.API.good he i).result _ (limited hp)
  exact {
    field i x hx := .big ((res i).joint x hx _)
    source i x hx := .little ((res i).resid x hx)
    close i := (res i).near
    good := eventually_all.mpr fun i => ev_forall.mpr fun x =>
      ev_imp.mpr fun hx => good (core he) hx ((res i).near x hx)
    eqn := .of_forall fun _ _ _ => rfl
    align := eventually_all.mpr fun i => by
      filter_upwards [(res i).match_edge,(res i).support,(RawI.API.good he i).meet _ (limited hp),
        Outer.Match.realize he p hp i] with _ a s f b x hx
      have y := edge (core he) hx
      exact (a y).trans ((f.realize _ y (s _ y)).trans (b hx).symm) }

private lemma tint (he : Requested.valid e) {r : Request e} (hr : Outer.Due r) :
    Color.Tint r := by
  let base i := (RawI.API.good he i).result _ hr.good.limited
  let h i := (RawI.API.good he i).reply r hr.good hr.linear
  constructor
  · exact fun w hw i x hx => blend_coat (v := drops r i)
      (fun j => .big ((h i j).1.jet x hx _)) hw
  · exact fun w hw i x hx => blend_coat (v := faults r i)
      (fun j => .little ((h i j).1.resid x hx)) hw
  · have cd : Ev (∀ i j, ∀ x ∈ patch e i, ContDiffAt ℝ 2 (drops r i j) x) :=
      eventually_all.mpr fun i => eventually_all.mpr fun j => ev_forall.mpr fun x =>
        ev_imp.mpr fun hx => ((h i j).1.jet x hx 2).cd
    filter_upwards [cd,(ready he hr.disk).good] with _ cd g w i x hx
    exact blend_equation _ _ (g i x hx) (fun j => cd i j x hx) w
  · have align : Ev (∀ i j, EqOn (drops r i j) (Outer.response r (probe j)).u.uncurry
        (patch e i ∩ (Layout.fleet e).clear)) :=
      eventually_all.mpr fun i => eventually_all.mpr fun j => by
        filter_upwards [(base i).support,(RawI.API.good he i).meet _ hr.good.limited,
          (h i j).1.match_edge,(h i j).1.support,(h i j).2,Outer.Match.variation he r hr i j]
          with _ s f a t df b x hx
        have y := edge (core he) hx
        exact (a y).trans ((f.variation df _ y (s _ y) (t _ y)).trans (b hx).symm)
    exact align.mono fun h w i x hx => blend_match _ (fun j => h i j hx) w

theorem makeAPI : Color.API where
  sample {e} he := {
    wet _ := ready he
    origin := eventually_all.mpr fun i => by
      filter_upwards [(RawI.API.good he i).origin] with _ h
      change EqOn ((focus e i).phys pulse.a (RawI.path e i 0)) _ _
      rw [h,Spot.phys_zero]; exact fun _ _ => rfl
    tint _ := tint he }

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  Stabilization.Branching.Stab.Laser.Aperture.Evaluation.makeColor Stabilization.Branching.Stab.Laser.Aperture.Evaluation.makeAPI

end Evaluation

/-! ## Transfer of focus data -/

section
open SmoothBranching.Extensions

open SmoothBranching.Stab.Laser.Focus

variable {P I : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype I]
variable {C : Context P I} {U : Set (V 4)} {W : Scale}
variable {g g' : Hy (V 4 → P)} {v v' : Hy (V 4 → I → ℝ)}

private lemma packet_germ (c : C.OK) (hu : IsOpen U) (hn : C.node ∈ U)
    (eqg : Ev (EqOn g g' U)) (eqv : Ev (EqOn v v' U))
    (h : Packet W C g' v') :
    Packet W C g v := by
  obtain ⟨d,h⟩ := h
  refine ⟨d,?_⟩
  intro x hx
  have nh : C.χ ⁻¹' U ∈ 𝓝 0 :=
    c.local_chart.self_of_nhds.1.continuousAt (hu.mem_nhds hn)
  have mem : Ev (C.χ x ∈ U) := hx.ev nh
  have near : Ev (∀ t, ∀ᶠ z in 𝓝 (0 : V 4), C.χ (zoom 1 t x z) ∈ U) := by
    filter_upwards [hx.ev (eventually_eventually_nhds.mpr nh)] with _ nx t
    have ct : Continuous (zoom 1 t x) := continuous_const.add
      ((continuous_const.mul (continuous_apply _)).tx (continuous_sp.const_smul t))
    have e : zoom 1 t x 0 = x := by simp [zoom]
    have ct' := ct.tendsto 0
    rw [e] at ct'
    exact ct'.eventually nx
  let a := h x hx
  exact { a with
    state := by
      filter_upwards [mem,eqv,a.state] with _ m e h
      exact (e m).trans h
    param := a.param.congr (by
      filter_upwards [near,eqg] with _ n e
      exact (n _).mono fun _ hm => congrArg (· - _) (e hm))
    outer he :=
      let o := a.outer he
      { o with
        eik i := (o.eik i).congr (by
          filter_upwards [near,eqg] with _ n e
          exact (n (W.K⁻¹ + radius x)).mono fun _ hm => by beta_reduce; rw [e hm]) } }

private lemma test_germ (hu : IsOpen U) (hn : C.node ∈ U)
    (eqg : Ev (EqOn g g' U)) (eqv : Ev (EqOn v v' U))
    (h : Test W C.node (C.lin g' v')) :
    Test W C.node (C.lin g v) := by
  intro t ht f hf hj hz hb
  obtain ⟨w,h⟩ := h t ht f hf hj hz hb
  refine ⟨w,fun z hz => ?_⟩
  obtain ⟨a,b,c⟩ := h z hz
  refine ⟨a,b,.trans (.of_ev_eq ?_) c⟩
  filter_upwards [eqg,eqv,hz.ev (hu.mem_nhds hn)] with _ eg ev m
  unfold Focus.Context.lin
  rw [eg m,j2_congr (ev.eventuallyEq_of_mem (hu.mem_nhds m))]

end

namespace Evaluation

attribute [local instance] makeColor

open Inlay (Disk seat limited)
open Outer (patch)
open Branching.Stab.Laser.Exterior SmoothBranching.Stab.Laser.Exterior

variable [Base] [Layout] [Plan] [Keys] [Album.Base]
  [Kit] [RawE] [RawI] [Data]
variable [Requested] [TableAPI] [RawI.API] [Color.Line]
  [Cusp.Engine] [Spot] [API]
variable {e : Cal.Env} {p : Hy (Cue e)}

private structure Node (p : Hy (Cue e)) (i : Fin (Base.count e)) : Prop where
  packet : Focus.Packet pulse ((key e).context i) (settings e p) (wave e p)
  test : Focus.Test pulse ((key e).context i).node
    (((key e).context i).lin (settings e p) (wave e p))
  far (n : ℤ) :
    ∃ r, ∀ y : V 4, y - (key e).fleet.step n ∈ patch e i →
      y ∉ (key e).fleet.vertices →
      Far.Regular (key e) Reduced.qform (settings e p) (wave e p) r y

variable [PoolAPI]

private lemma node (he : Requested.valid e) (hp : Disk p) (i) :
    Node p i := by
  let h := (core he).geometry
  let res := (RawI.API.good he i).result p (limited hp)
  have ho : IsOpen (patch e i) := h.diamond_open i h.seven_lt_maxT.le
  have hn : ((key e).context i).node ∈ patch e i := by
    erw [Key.context_node]
    exact (key e).fleet.event_mem _ (mul_pos (by norm_num) h.L_pos)
  have hg : Ev (EqOn (settings e p) (key e).param (patch e i)) :=
    (Color.Line.patchwise he p hp).mono fun h => (h i).2
  have hv : Ev (EqOn (wave e p) (wet e p i) (patch e i)) :=
    (Color.Line.patchwise he p hp).mono fun h => (h i).1
  constructor
  · exact packet_germ ((core he).context_ok i) ho hn hg hv res.packet
  · have gain : Ev (|Base.level e i p.1| ≤ 8) := hp.mono fun h =>
      ((Base.level e i).le_opNorm _).trans
        ((mul_le_mul ((PoolAPI.good he).level_bound i) ((norm_fst_le p).trans h.le)
          (norm_nonneg _) (by norm_num)).trans (by norm_num))
    exact test_germ ho hn hg hv (res.test gain)
  · intro n
    let spot := Spot.on he
    have time := (API.good he).cradle.time p hp
    refine ⟨_,fun y hy ne =>
      Far.Regular.slide n (res.regular _ hy (fun h => ne ⟨i,n,h⟩)) ?_ ho hy ?_ ?_⟩
    · exact fun _ => Locality.periodic_step (τ := seat e) spot.periodic.u _ _
    · filter_upwards [hg,time] with _ g t z hz
      exact (Locality.periodic_step (τ := seat e)
        (spot.studio.periodic.env Ha.orthodox t.u) _ _).trans (g hz)
    · filter_upwards [hv,time] with _ g t z hz
      exact (Locality.periodic_step (τ := seat e) t.u _ _).trans (g hz)

variable [Mount] [Layout.Suit] [Wrap.Data] [Wrap.API]

theorem makeAfter : After where
  packet {_} he {_} hp i := (node he hp i).packet
  test {_} he {_} hp i := (node he hp i).test
  far {e} he {p} hp {y} hy hn := by
    let h := (core he).geometry
    rcases h.clear_cover y with hc | ⟨i,n,hy⟩
    · refine ⟨Wrap.rep e p,?_⟩
      filter_upwards [h.openD.mem_nhds hy,h.clear_open.mem_nhds hc] with z hz hc
      exact ((Wrap.API.metadata he).pose p hp).regular z hz hc
    · obtain ⟨r,hr⟩ := (node he hp i).far n
      refine ⟨r,?_⟩
      have ho := (h.diamond_open i h.seven_lt_maxT.le).preimage
        (continuous_id'.sub (continuous_const (y := (key e).fleet.step n)))
      filter_upwards [ho.mem_nhds hy,h.vertices_closed.isOpen_compl.mem_nhds hn]
        with z hz ne using hr z hz ne

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.Aperture.Evaluation.makeAfter

end Evaluation

end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Aperture
