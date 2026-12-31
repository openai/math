module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Phase.Bridge
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Phase.Glazier
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Wrap.API
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Ray.Halo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabPlayWedgeSector
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Phase.Red

open scoped Names

open_stabilization_methods

/-!
# Through the red halo

We assemble the phase-parametrix hypotheses from the exterior expansion,
in a halo of the entire red ray. Here: lane geometry, in particular a
clock measuring depth, with locally fixed echo number in its definition.
We mask off very deep echoes; the mask will have low derivatives wherever
we need to run the parametrix.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions SmoothBranching.Ultra.Extensions
open scoped Extensions.Matrix SmoothBranching.FilterAll SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open _root_.Filter Topology SmoothBranching.Ultra Branching.EAlg SmoothBranching.EAlg Branching.Stab.Laser.Ray SmoothBranching.Stab.Laser.Ray Branching.Stab.Laser.Exterior SmoothBranching.Stab.Laser.Exterior Exterior.Wrap
open Port.Control Port.Control.Base Branching.Wedge SmoothBranching.Wedge
open scoped Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable [Keys] [Album.Base] [Base] [Layout] [Plan] [Mount] [Layout.Suit]
  [Aperture.Data] [Next.West] [Wrap.Data] [Fill.Rim]
variable {e : Cal.Env} {p : Hy (Cue e)}

local notation "B" => board e
local notation "R" => Show.ref (show0 e)
local notation "F" => Board.fleet B
local notation "S" => Board.S B
local notation "j" => Layout.Suit.beam e
local notation "M" => Fill.rim e
local notation "c" => Aperture.view e p

set_option genSizeOf false
set_option genInjectivity false

structure Rig (p : Hy (Cue e)) : Prop where
  high : 10 ^ 12 ≤ e.θ.S
  west {y : Hy (V 4)} : redHalo e y → RedCheck p y
  mold : (M).Built R
  refine : (M).Refines (B).M
  hi : Layout.cost e < (B).M.hi
  eps : 0 < Layout.ε e
  porch : (B).Porch
  tail : (F).Tail (B).τ (Layout.cost e)
  halo : (F).Halo (B).τ (Layout.ε e) (Layout.cost e)
  wears : Wears F j
  silver : (B).Silver j
  small : Ev (‖p‖ < 6)
  album : Metadata e B R (j).φ

namespace Rig

variable (g : Rig p)
include g

lemma pose : Pose e B R (j).φ p := g.album.pose p g.small

lemma core : (F).Core (B).D := g.porch.core.geometry

lemma geo : (F).Geometry := g.core.toGeometry

lemma sector : (S).Valid := g.porch.sector_valid

lemma per : 0 < (B).P := g.mold.ok.aligned.pos

end Rig

/-! ## Charts -/

variable {x y z : Hy (V 4)}

local notation "wx" => Z e p
local notation "uz" => (Board.unX B ∘ Z e p)
local notation "tag" => Board.tag B
local notation "D" => fun y => View.ρ tag (wx y)
local notation "WD" => Mold.D M c (-1) 0

def source (e : Cal.Env) (t : ℝ) : V 4 :=
  ((show0 e).ref.s t).pt t

namespace Rig

variable (g : Rig p)
include g

lemma ref_chart_inverse (x) : (B).X ((B).unX x) = x :=
  Frame.chart_unchart (g.porch.frame_ok _)

open scoped _root_.ContDiff

lemma cdX : ContDiff ℝ ∞ (B).X :=
  contDiff_iff_contDiffAt.mpr fun _ => Frame.cd_chart g.porch.frame_cd.contDiffAt

lemma cdUn : ContDiff ℝ ∞ (B).unX :=
  contDiff_iff_contDiffAt.mpr fun _ =>
    Frame.cd_unchart g.porch.frame_cd.contDiffAt (g.porch.frame_ok _)

lemma cdSource : ContDiff ℝ ∞ (source e) := by
  convert g.cdX.comp (contDiff_id.tx (contDiff_const («c» := (0 : V 3)))) using 1
  ext
  unfold Board.X; rw [Function.comp_apply,Frame.chart_tx]; rfl

lemma coord_per : Function.Periodic (B).tag.coord (tx (B).P 0) := by
  intro x
  show ((B).frame (x 0 + (B).P)).inv _ = _
  rw [g.porch.frame_per, sp_add,sp_tx,add_zero]; rfl

lemma source_per : Function.Periodic (fun t => sp (source e t)) (B).P :=
  fun t => by
    unfold source Frame.Slot.pt
    simp only [sp_tx]
    exact congrArg (fun s => s.X 0) (g.porch.frame_per t)

end Rig

def gate (e : Cal.Env) (x : V 4) := sp x - sp (source e (x 0))

omit [Keys] [Album.Base] [Layout] [Plan] [Mount] [Layout.Suit]
  [Aperture.Data] [Next.West] [Wrap.Data] [Fill.Rim] in
lemma gate_iff : redHalo e x ↔ Near (𝓝 0) (gate e x) := by
  simp only [near_nhds_iff, sub_zero, gate, source, Frame.Slot.pt, sp_tx, redHalo,
    dist_eq_norm]
  rfl

namespace Rig

variable (g : Rig p)
include g
open scoped _root_.ContDiff

lemma cdGate : ContDiff ℝ ∞ (gate e) :=
  contDiff_id.sp.sub ((g.cdSource.comp (contDiff_apply _ _ _)).sp)

lemma gate_per : Function.Periodic (gate e) (tx (B).P 0) :=
  fun x => by
    simp only [gate,sp_add,sp_tx,add_zero]
    exact congrArg _ (g.source_per (x 0))

lemma season (u : Hy ℝ) : ∃ (k : Hy ℤ) (t : ℝ), Near (𝓝 t) (u + k • (B).P) := by
  obtain ⟨k,h⟩ := ev_exists.mp (filter_all _ => (existsUnique_add_zsmul_mem_Ico g.per u 0).exists)
  obtain ⟨t,-,n⟩ := isCompact_Icc.exists_near (h.mono fun m => Set.Ico_subset_Icc_self m)
  exact ⟨k,t,n⟩

lemma center (h : redHalo e x) :
    ∃ (k : Hy ℤ) (t : ℝ), Near (𝓝 (source e t)) (x + k • tx (B).P 0) := by
  obtain ⟨k,t,n⟩ := g.season (x 0)
  let r : Hy (V 4) := x + k • tx (B).P 0
  have nt : Near (𝓝 t) (r 0) := n
  have d : Near (𝓝 0) (gate e r) :=
    (gate_iff.mp h).congr (filter_all _ => (g.gate_per.zsmul k x).symm)
  have w := nt.map g.cdSource.continuous.continuousAt
  have v : Near (𝓝 (source e t + tx 0 0)) (source e (r 0) + tx 0 (gate e r)) :=
    (w.prodMk d).map ((continuous_fst.add (continuous_const.tx continuous_snd)).continuousAt)
  rw [tx_zero_zero,add_zero] at v
  refine ⟨k,t,v.congr (filter_all _ => ?_)⟩
  change source e (r 0) + tx 0 (gate e r) = r
  refine (tx_sp _).symm.trans ((congrArg₂ tx ?_ ?_).trans (tx_sp _))
  · exact add_zero _
  · rw [sp_add,sp_tx,gate,add_sub_cancel]

lemma centered {k : Hy ℤ} {t : ℝ} (n : Near (𝓝 (source e t)) (x + k • tx (B).P 0)) :
    redHalo e x := by
  have v := (n.map g.cdGate.continuous.continuousAt).congr
    (filter_all _ => g.gate_per.zsmul k x)
  rw [show gate e (source e t) = 0 from sub_self _] at v
  exact gate_iff.mpr v

lemma shift (h : redHalo e x) (d : ‖x-y‖ ≺ 1) : redHalo e y :=
  let ⟨k,t,n⟩ := g.center h
  g.centered («k» := k) (t := t) (Glazier.near_replace n
    (by simpa only [add_sub_add_right_eq_sub] using d))

lemma cdc : ContDiff ℝ ∞ (B).tag.coord := by
  have : (B).tag.coord = fun x => sp ((B).unX x) :=
    funext fun _ => (sp_tx ..).symm
  rw [this]; exact g.cdUn.sp

lemma red_coord : redHalo e x ↔ ‖(B).tag.coord x‖ ≺ 1 := by
  have norm : (‖(B).tag.coord x‖ ≺ 1) ↔ Near (𝓝 0) ((B).tag.coord x) := by
    simp only [near_nhds_iff,dist_zero_right]
  rw [norm]
  constructor
  · intro h
    obtain ⟨k,t,n⟩ := g.center h
    have v := n.map g.cdc.continuous.continuousAt
    rw [show (B).tag.coord (source e t) = 0 from by
      change ((B).frame t).inv _ = 0
      rw [source,Frame.Slot.pt,sp_tx]; exact (g.porch.frame_ok _).inv_X _] at v
    exact v.congr (filter_all _ => g.coord_per.zsmul k x)
  · intro h
    obtain ⟨k,t,n⟩ := g.season (x 0)
    have w : Near (𝓝 (tx t (0 : V 3))) ((B).unX (x + k • tx (B).P 0)) :=
      (n.prodMk (h.congr (filter_all _ => (g.coord_per.zsmul k x).symm))).map
        (continuous_fst.tx continuous_snd).continuousAt
    have v := w.map g.cdX.continuous.continuousAt
    rw [show (B).X _ = source e t from Frame.chart_tx ..] at v
    exact g.centered (v.congr (filter_all _ => g.ref_chart_inverse _))

lemma slight (y : Hy (V 4)) : ‖wx y - y‖ ≺ 1 := by
  have v : ‖wx y - y‖ ≲ pulse.σ :=
    Budget.bound_base.mp (g.pose.reg.backward y 0).val
  ugrow [v,pulse.σ_sub,pulse.a_sub]

lemma continuous : Ev (Continuous wx) := by
  rw [show (Ev (Continuous wx)) = (Ev (∀ y, ContinuousAt wx y)) from by
    simp only [continuous_iff_continuousAt]]
  refine ev_forall.mpr fun y => (g.pose.reg.backward y 0).cd.mono fun n => ?_
  have m := n.continuousAt.comp
    (continuousAt_const (y := p) |>.prodMk continuousAt_id)
  change ContinuousAt (wx - id) y at m
  simpa using m.add continuousAt_id

lemma near_wx (h : redHalo e y) : redHalo e (wx y) :=
  g.shift h (by simpa only [norm_sub_rev] using g.slight y)

lemma near_uz (h : redHalo e y) : ‖sp (uz y)‖ ≺ 1 := by
  have this [UIdx] : sp (uz y) = (B).tag.coord (wx y) := sp_tx ..
  simpa only [this] using g.red_coord.mp (g.near_wx h)

lemma rates : Ev ((c).r = (tag).r) := g.pose.reg.rates

lemma coord (y : Hy (V 4)) : Ev ((c).coord y = (tag).coord (wx y)) :=
  filter_all _ => congrFun ¡(g.pose.reg.coord) y

lemma wz (y : Hy (V 4)) : Ev (wx y 0 = y 0) :=
  filter_all _ => (¡(g.pose.reg.time (wx y))).symm.trans
    (congrArg (· 0) ((¡(g.pose.reg.right)) y))

lemma depth (y : Hy (V 4)) : Ev ((c).ρ y = D y) :=
  filter_all _ => by unfold View.ρ; rw [¡(g.coord y),¡(g.rates)]

lemma halo_coord : redHalo e y ↔ ‖(c).coord y‖ ≺ 1 := by
  have h : redHalo e y ↔ redHalo e (wx y) :=
    ⟨g.near_wx,fun n => g.shift n (g.slight y)⟩
  rw [h,g.red_coord]
  constructor <;> intro v <;> vgrow [g.coord y, v]

lemma weights : (tag).r.Weights := g.sector.weights

lemma small_v (h : redHalo e x) : (tag).v x ≺ 1 := by
  unfold View.v; vgrow [g.red_coord.mp h]

lemma small_d (h : redHalo e x) : (tag).ρ x ≺ 1 := by
  have v : Near (𝓝 0) ((tag).coord x) := by
    simpa [near_nhds_iff] using g.red_coord.mp h
  simpa [View.ρ,near_zero_iff] using
    v.map ((g.weights.continuous_rho.comp continuous_id.sp).continuousAt)

lemma tiny (h : redHalo e y) : D y ≺ 1 := g.small_d (g.near_wx h)

lemma cap (h : redHalo e y) : Ev (y ∈ (M).cap (-1)) := by
  have zr : 0 < (M).Z := by
    unfold Mold.Z; linarith only [g.mold.hi,g.mold.lo]
  have rr : 0 < (M).R := g.mold.core_valid.R.1
  have hv : Ev (|(tag).v y| ≤ (M).R * (M).Z) := by ugrow [g.small_v h,rr,zr]
  have hd : Ev ((tag).ρ y ≤ (M).R) := by ugrow [g.small_d h, rr]
  exact filter_all _ => (g.mold.box_fits y ⟨¡hv,¡hd⟩).2.trans (by norm_num)

lemma seam (h : redHalo e y) : Ev (y ∈ WD ↔
    (tag).v (wx y) < D y * ((B).M.hi - D y ^ (B).M.δ)) := by
  have hc : Ev (‖(c).coord y‖ ≤ (M).rad) := by ugrow [g.halo_coord.mp h,g.mold.rad_pos]
  exact filter_all _ => by
    rw [Mold.mem_D, and_iff_right ¡(g.cap h), imp_iff_right ¡hc,¡(g.depth y),add_zero,
      g.refine.hi,g.refine.δ,View.v,¡(g.coord y)]
    rfl

omit g [Layout.Suit] [Aperture.Data] [Next.West] [Fill.Rim] in
lemma sp_un : [UIdx] → sp (uz y) = (tag).coord (wx y) :=
  fun [_] => sp_tx ..

omit g [Layout.Suit] [Aperture.Data] [Next.West] [Fill.Rim] in
lemma rho_un : [UIdx] → (S).ρ (sp (uz y)) = D y :=
  fun [_] => by rw [sp_un]; rfl

lemma sector_mem (h : redHalo e y) (wd : Ev (y ∈ WD)) : Ev (uz y ∈ (S).domain) := by
  have vr : Ev ((S).bot < (tag).v (wx y)) := by
    ugrow [g.small_v (g.near_wx h),g.sector.bot_neg]
  have dr : Ev (D y < (S).R) := by ugrow [g.tiny h, g.sector.R.1]
  exact filter_all _ => by
    refine ⟨trivial,?_⟩
    unfold Sector.space
    rw [Set.mem_ofPred_eq,rho_un,sp_un]
    refine ⟨¡dr,¡vr, ((¡(g.seam h)).mp ¡wd).trans_le ?_⟩
    refine mul_le_mul_of_nonneg_left (sub_le_sub ?_ le_rfl) (g.weights.rho_nonneg _)
    exact le_add_of_nonneg_right zero_le_one

lemma ref_E {y : Hy (V 4)} (hz : Ev (uz y ∈ (S).domain)) : Ev (wx y ∈ (B).E) :=
  hz.mono fun v => g.porch.sector_sub ⟨_,v,g.ref_chart_inverse _⟩

lemma align {y : Hy (V 4)} (hz : Ev (uz y ∈ (S).domain)) : Ev (X e p (uz y) = y) :=
  filter_all _ => by
    rw [← (¡(g.pose.reg.sector)) ¡hz, Function.comp_apply,Function.comp_apply,g.ref_chart_inverse]
    exact (¡(g.pose.reg.right)) y

lemma exterior (hz : Ev (uz y ∈ (S).domain)) : Ev (y ∈ outside e B p) :=
  filter_all _ => (¡(g.align hz)) ▸ (¡(g.pose.sector)) ¡hz

lemma near_seam_lane (h : redHalo e y) (cl : Ev (wx y ∈ closure (F).lanes))
    (d : Ev (0 < D y)) : Ev (y ∈ WD) := by
  have he : Ev (‖(tag).coord (wx y)‖ ≤ Layout.ε e) := by
    ugrow [g.eps,g.red_coord.mp (g.near_wx h)]
  have db : Ev (D y ≤ 1) := by ugrow [g.tiny h]
  exact filter_all _ => (¡(g.seam h)).mpr (by
    have v : |(tag).v (wx y)| ≤ (Layout.cost e - 9) * D y :=
      g.halo.lanes ¡cl ¡he
    apply ((le_abs_self _).trans v).trans_lt
    rw [mul_comm]
    refine mul_lt_mul_of_pos_left ?_ ¡d
    have s : D y ^ (B).M.δ ≤ 1 :=
      Real.rpow_le_one (¡d).le ¡db g.sector.δ.1.le
    linarith only [s,g.hi])

end Rig

/-! ## Echo clock -/

def serial {n : ℕ} (f : Fleet n) (x : V 4) : ℤ :=
  Classical.epsilon fun k => ∃ i s l, f.Echo i k s l x

section

variable (p)

def intercept : Hy (V 4 → ℝ) :=
  fun y => -((tag).r.κ * (serial F (wx y) * (F).P))

def stamp : Hy (V 4 → ℝ) :=
  fun y => (tag).r.κ * y 0 + intercept p y

def clock : Hy (V 4 → ℝ) := fun y => Real.exp (stamp p y)

def rail : Hy (Set (V 4)) := wx ⁻¹' (F).lanes

end

omit [Keys] [Album.Base] [Base] [Layout] [Plan] [Mount] [Layout.Suit]
  [Aperture.Data] [Next.West] [Wrap.Data] [Fill.Rim] in
lemma echo {n : ℕ} {f : Fleet n} {x} (h : x ∈ f.lanes) :
    ∃ i s l, f.Echo i (serial f x) s l x :=
  let ⟨i,k,s,l,w⟩ := h
  Classical.epsilon_spec (show ∃ k i s l, f.Echo i k s l x from ⟨k,i,s,l,w⟩)

namespace Rig

variable (g : Rig p)
include g

lemma step_coord (x : V 4) (k : ℤ) :
    (tag).coord (x - (F).step k) = (tag).coord x := by
  have : (F).step k = k • tx (B).P 0 := by
    rw [Fleet.step,g.porch.period]
    ext i
    cases i using Fin.cases <;> simp
  rw [this]
  exact (g.coord_per.zsmul k).sub_eq x

lemma tick (l : Ev (y ∈ rail p)) :
    (redHalo e y ↔ clock p y ≺ 1) ∧ (redHalo e y → clock p y ≐ D y) := by
  let x : Hy (V 4) := wx y - (F).step (serial F (wx y))
  obtain ⟨i,m⟩ := ev_exists.mp (l.mono (fun w => echo (show wx y ∈ (F).lanes from w)))
  obtain ⟨s,m⟩ := ev_exists.mp m
  obtain ⟨a,m⟩ := ev_exists.mp m
  change Ev ((F).On i s a x) at m
  have cc [UIdx] : (tag).coord x = (tag).coord (wx y) := g.step_coord ..
  have w : Ev ((tag).r.d 0 (x 0) = clock p y) := filter_all _ => by
    rw [Frame.Rates.d_eq, sub_zero]
    unfold clock stamp intercept
    have : x 0 = wx y 0 - serial F (wx y) * (F).P := rfl
    rw [this,¡(g.wz y),mul_comm,mul_sub,sub_eq_add_neg]
  have v : redHalo e y ↔ (tag).r.d 0 (x 0) ≺ 1 :=
    (show redHalo e y ↔ redHalo e (wx y) from
      ⟨g.near_wx,fun h => g.shift h (g.slight y)⟩).trans
      (g.red_coord.trans ((show _ ↔ ‖(tag).coord x‖ ≺ 1 by simp only [cc]).trans
        (g.tail.tiny_iff m)))
  refine ⟨v.trans ?_,fun h => ?_⟩
  · constructor <;> intro d <;> ugrow [w,d]
  · have t := (g.tail.back m (v.mp h)).2
    have b : (tag).r.d 0 (x 0) ≐ (tag).ρ x := ⟨t.scale,t.rho⟩
    simp only [View.ρ,cc] at b
    change (tag).r.d 0 (x 0) ≐ D y at b
    ugrow [w,b]

lemma rail_loc (l : Ev (y ∈ rail p)) :
    Ev (∀ᶠ t in 𝓝 y, t ∈ rail p ∧ intercept p t = intercept p y) :=
  filter_all _ => by
    obtain ⟨_,_,_,w⟩ := echo (show wx y ∈ (F).lanes from ¡l)
    filter_upwards [(¡(g.continuous)).continuousAt (g.geo.near w)] with t ht
    obtain ⟨_,_,_,v⟩ := echo ht.lanes
    refine ⟨ht.lanes, ?_⟩
    unfold intercept
    rw [(g.geo.unique v ht).2.1]

lemma through (h : redHalo e y) (l : Ev (y ∈ rail p)) :
    Ev (y ∈ WD) := by
  apply g.near_seam_lane h (l.mono fun t => subset_closure t)
  have hd : Ev (0 ≤ D y) := filter_all _ => g.weights.rho_nonneg _
  have b : Ev (0 < clock p y) := filter_all _ => Real.exp_pos _
  ugrow [hd,b,(g.tick l).2 h]

lemma band (h : redHalo e y) (l : Ev (y ∈ rail p)) :
    Ev (uz y ∈ (S).band) :=
  filter_all _ => ⟨¡(g.sector_mem h (g.through h l)), fun m => g.porch.low m
    (by rw [Function.comp_apply,g.ref_chart_inverse]; exact ¡l)⟩

end Rig

/-! ## Mask -/

def floor : Hy ℝ := pulse.K ^ (-1 / 100000000 : ℝ)

omit [Keys] [Album.Base] [Base] [Layout] [Plan] [Mount] [Layout.Suit]
  [Aperture.Data] [Next.West] [Wrap.Data] [Fill.Rim] in
lemma floor_pos : Ev (0 < floor) := pulse.huge.rpow_pos _

section
variable (p)

/-- Clock threshold; use the log depth so that all derivatives of the
taper are small. -/
def taper : Hy (V 4 → ℝ) :=
  fun y => Real.smoothTransition (stamp p y - Real.log floor)

open Classical in
def mask : Hy (V 4 → ℝ) :=
  fun y => if y ∈ rail p then
      14 + taper p y * ((j).ρ (wx y) - 14)
    else 14

end

omit [Aperture.Data] [Next.West] [Fill.Rim] in
lemma on_mask (m : Ev (mask p y < 5)) : Ev (y ∈ rail p) :=
  m.mono fun h => by
    contrapose! h
    simp only [mask, ite_eq_right h]
    norm_num

namespace Rig

variable (g : Rig p)
include g

lemma on_depth (h : redHalo e y) (h14 : Ev (mask p y ≠ 14)) : floor ≲ D y := by
  have l : Ev (y ∈ rail p) := h14.mono fun v => by
    contrapose! v; rw [mask,ite_eq_right v]
  have a : Ev (floor ≤ clock p y) :=
    filter_all _ => by
      by_contra! w
      have u : taper p y = 0 := Real.smoothTransition.zero_of_nonpos
        (sub_nonpos.mpr ((Real.le_log_iff_exp_le ¡floor_pos).mpr w.le))
      exact (¡h14) (by rw [mask,ite_eq_left ¡l,u,zero_mul,add_zero])
  ugrow [a,floor_pos,(g.tick l).2 h]

lemma depth_low (h : redHalo e y) (m : Ev (mask p y < 5)) : floor ≲ D y :=
  g.on_depth h (m.mono fun z => (z.trans (by norm_num)).ne)

lemma rays (h : redHalo e y) (m : Ev (mask p y < 5)) : Ev (wx y ∈ (B).rays 9) := by
  have l := on_mask m
  have d := g.ref_E (g.sector_mem h (g.through h l))
  exact filter_all _ => by
    refine ⟨¡d,¡l, (trim_lt (by norm_num)).mp ?_⟩
    have v := ¡m
    rw [mask,ite_eq_left ¡l,(g.wears.lane ¡l).1] at v
    have o : 0 ≤ taper p y := Real.smoothTransition.nonneg _
    have u : taper p y ≤ 1 := Real.smoothTransition.le_one _
    change trim ((F).size ((F).label (wx y))) < 9
    by_contra! a
    linarith only [v,u,mul_nonneg o (sub_nonneg.mpr a)]

open scoped _root_.ContDiff in
lemma catches (h : redHalo e y) (d : floor ≺ D y) (f : Here e B (wx y)) :
    Ev (mask p y < 0.1) := by
  have l : Ev (y ∈ rail p) := f.1
  have a : Ev (Real.exp 1 * floor ≤ clock p y) := by
    have b : Ev (0 < clock p y) := filter_all _ => Real.exp_pos _
    ugrow [b,d,(g.tick l).2 h]
  have n := f.2.map (((F).cd_size (m := ∞)).continuous.continuousAt)
  have v := n (gt_mem_nhds (show (F).size 0 < 0.1 by norm_num [Fleet.size]))
  exact filter_all _ => by
    have u : taper p y = 1 := Real.smoothTransition.one_of_one_le
      (le_sub_iff_add_le.mpr (Real.exp_le_exp.mp (by
        rw [Real.exp_add,Real.exp_log ¡floor_pos]
        exact ¡a)))
    rw [mask,ite_eq_left ¡l,u,one_mul,add_sub_cancel,(g.wears.lane ¡l).1]
    exact (trim_lt (by norm_num)).mpr ¡v

lemma depth_cont : Ev (Continuous D) :=
  g.continuous.mono fun h => g.weights.continuous_rho.comp ((g.cdc.continuous.comp h).sp)

lemma germ (h : redHalo e y) (P : Hy (V 4 → Prop))
    (test : ∀ r : Hy (V 4), redHalo e r → D y - D r ≺ floor → Ev (P r)) :
    Ev (∀ᶠ r in 𝓝 y, P r) := by
  have k : floor ≺ 1 := by unfold floor; ugrow [pulse.K_pos,pulse.K_sub]
  have v : Ev (∀ r, ‖y-r‖ < floor → |D y - D r| < floor^2 → P r) :=
    ev_forall.mpr fun r => ev_imp.mpr fun t => ev_imp.mpr fun d =>
      test _ (g.shift h (by ugrow [t,k])) (by ugrow [d,k,floor_pos])
  exact filter_all _ => by
    have c₀ := (¡(g.depth_cont)).continuousAt (x := y)
    filter_upwards [Metric.ball_mem_nhds y ¡floor_pos,
      c₀ (Metric.ball_mem_nhds _ (sq_pos_of_pos ¡floor_pos))] with r tr dr
    rw [Set.mem_preimage, Metric.mem_ball, dist_comm,Real.dist_eq] at dr
    rw [Metric.mem_ball,dist_comm,dist_eq_norm] at tr
    exact (¡v) _ tr dr

lemma rests (h : redHalo e y) (d : D y ≺ floor) :
    Ev (mask p =ᶠ[𝓝 y] fun _ => 14) :=
  g.germ h (fun r => mask p r = 14) fun r hr dr => by
    by_contra n
    have a := g.on_depth hr (ev_not.mpr n)
    exact (show D r ≺ floor by ugrow [d,dr]).not_bound a

lemma rests_off (h : redHalo e y) (d : floor ≲ D y) (nl : Ev (y ∉ rail p)) :
    Ev (mask p =ᶠ[𝓝 y] fun _ => 14) := by
  by_cases cl : Ev (wx y ∈ closure (F).lanes)
  · have n : Ev (0 ≤ D y) := filter_all _ => g.weights.rho_nonneg _
    have wd := g.near_seam_lane h cl (by ugrow [n,d,floor_pos])
    have ex := g.ref_E (g.sector_mem h wd)
    exact filter_all _ => by
      have m := ¡ex
      have v := g.wears.off g.geo (g.core.subset (subset_closure m.1))
        (g.core.finite m.1) m.2 ¡nl
      filter_upwards [(¡(g.continuous)).continuousAt v] with r hr
      simp [mask,hr.1]
  · exact filter_all _ => by
      have v : ∀ᶠ r in 𝓝 (wx y), r ∉ (F).lanes :=
        by simpa only [mem_closure_iff_frequently,not_frequently] using ¡(ev_not.mpr cl)
      filter_upwards [(¡(g.continuous)).continuousAt v] with r hr
      rw [mask, ite_eq_right (show r ∉ rail p from hr)]

end Rig

/-! ## Undoing band zooms -/

section
omit [Keys] [Album.Base] [Base] [Layout] [Plan] [Mount] [Layout.Suit]
  [Aperture.Data] [Next.West] [Wrap.Data] [Fill.Rim]

variable {E G I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup I] [NormedSpace ℝ I]
  {b : Budget} {n : ℕ} {A w : Hy ℝ} {f : Hy (E → G)} {v : Hy (G → I)} {r : Hy E}

abbrev Fee (f : Hy (E → G)) (r : Hy E) :=
  AllJetAt .base 1 (fun a => f a - f r) r

lemma id_fee : Fee (fun a => a) r :=
  (AllJetAt.comp_add_left (-r) (.id (by simp; exact .zero))).congr
    (filter_all _ => .of_forall fun _ => sub_eq_neg_add ..)

lemma fee_of (h : AllJetAt .base 1 f r) : Fee f r :=
  h.sub (.const h.val)

lemma Fee.comp (h : Fee v (f r)) (k : Fee f r) : Fee (v ∘ f) r :=
  h.comp_centered k

lemma slice {q : Hy G} {a : Hy (E × G → I)}
    (h : JetAt b n A a (r,q)) : JetAt b n A (fun t => a (r,t)) q :=
  h.comp_centered (f := fun t => (r,t))
    (by simp only [Prod.mk_sub_mk,sub_self]
        exact .prodMk .zero ((id_fee n).mono_budget (Budget.base_le _))) (.const _)

lemma zoom_cost (h : 1 ≲[b] w) (k : JetAt b n w f r)
    (a : JetAt b n A v (f r)) : JetAt b n (A * w ^ n) (v ∘ f) r :=
  .of_bound («B» := (n.factorial : ℝ) * jnorm n v (f r) * max 1 (jnorm n f r) ^ n)
    (.mul (.mul_left (.const _) a.bound) ((h.max k.bound).pow n)) (filter_all _ =>
      ⟨(¡(a.cd)).comp r ¡(k.cd),jnorm_comp ¡(a.cd) ¡(k.cd)⟩)

lemma zoom_centered (h : 1 ≲[b] w) (k : JetAt b n w (fun t => f t - f r) r)
    (a : JetAt b n A v (f r)) : JetAt b n (A * w ^ n) (v ∘ f) r := by
  have l := zoom_cost h k (a.congr_point (filter_all _ =>
    (add_sub_cancel _ _).symm) |>.comp_add_left (f r))
  simpa only [Function.comp_def,add_sub_cancel] using l

lemma Id_fee {u : Hy (E → E)} (h : AllJetAt .base 1 (u-id) r) : Fee u r :=
  ((fee_of h).add id_fee).congr (filter_all _ => .of_forall fun _ => by
    simp only [Pi.sub_apply,id_eq]; abel)

lemma periodic_jet {k : Hy E} (h : AllJetAt b A f (r+k))
    (per : Ev (Function.Periodic f k)) : AllJetAt b A f r :=
  ((h.congr_point (filter_all _ => add_comm _ _)).comp_add_left k).congr
    (per.mono fun p => .of_forall fun y => by beta_reduce; rw [add_comm _ y,p])

end

namespace Rig

variable (g : Rig p)
include g
open scoped _root_.ContDiff

lemma unX_fee (h : redHalo e x) : Fee (B).unX x := by
  obtain ⟨k,t,n⟩ := g.center h
  refine Id_fee (periodic_jet (.of_near ((g.cdUn.sub contDiff_id).contDiffAt) n)
    (filter_all _ => Function.Periodic.zsmul («c» := tx (B).P 0) ?_ k))
  intro x
  show tx (x 0 + (B).P) ((tag).coord _) - _ =
    tx (x 0) ((tag).coord x) - x
  rw [g.coord_per,id_eq, ← add_zero ((tag).coord x),tx_add, add_sub_add_right_eq_sub,
    add_zero]

lemma forward_fee (x : Hy (V 4)) : Fee (Y e p) x :=
  Id_fee fun k => (slice (g.pose.reg.forward x k)).mono (by ugrow [pulse.σ_sub,pulse.a_sub])

lemma back_fee (y : Hy (V 4)) : Fee wx y :=
  Id_fee fun k => (slice (g.pose.reg.backward y k)).mono (by ugrow [pulse.σ_sub,pulse.a_sub])

lemma uz_fee (h : redHalo e y) : Fee uz y :=
  (g.unX_fee (g.near_wx h)).comp (g.back_fee y)

lemma X_fee (h : ‖sp z‖ ≺ 1) : Fee (B).X z := by
  obtain ⟨k,t,n⟩ := g.season (z 0)
  have s : Near (𝓝 0) (sp z) := by simpa [near_nhds_iff] using h
  have v : Near (𝓝 (tx t 0)) (z + k • tx (B).P 0) :=
    ((n.prodMk s).map (continuous_fst.tx continuous_snd).continuousAt).congr
      (filter_all _ => by
        refine (congrArg₂ tx rfl ?_).trans (tx_sp (z + k • tx (B).P 0))
        change sp z = sp z + k • sp (tx (B).P (0 : V 3))
        simp)
  refine Id_fee (periodic_jet (.of_near ((g.cdX.sub contDiff_id).contDiffAt) v)
    (filter_all _ => Function.Periodic.zsmul ?_ k))
  intro x
  show tx (x 0 + (B).P) (((B).frame (x 0 + (B).P)).X _) - _ =
    tx (x 0) (((B).frame (x 0)).X (sp x)) - x
  rw [g.porch.frame_per, sp_add,sp_tx,add_zero,id_eq,
    ← add_zero (((B).frame (x 0)).X _),tx_add,add_sub_add_right_eq_sub,add_zero]

lemma uz_cont : Ev (Continuous uz) :=
  g.continuous.mono fun v => g.cdUn.continuous.comp v

lemma uz_left (hz : Ev (uz y ∈ (S).domain)) :
    Ev (X e p ∘ uz =ᶠ[𝓝 y] id) := by
  have v : Ev (∀ w, uz w ∈ (S).domain → X e p (uz w) = w) :=
    ev_forall.mpr fun _ => ev_imp.mpr g.align
  exact filter_all _ =>
    Eventually.mono ((¡(g.uz_cont)).continuousAt (g.sector.isOpen_domain.mem_nhds ¡hz))
      fun w hw => (¡v) w hw

lemma active_fee (h : redHalo e y) (hz : Ev (uz y ∈ (S).domain)) :
    Fee (X e p) (uz y) := by
  have v := (g.forward_fee _).comp (g.X_fee (g.near_uz h))
  refine AllJetAt.congr v (filter_all _ => by
    have s := ¡(g.pose.reg.sector)
    have m := ¡hz
    filter_upwards [g.sector.isOpen_domain.mem_nhds m] with r hr
    rw [s m,s hr])

lemma band_depth (hb : Ev (uz y ∈ (S).band)) : Ev (0 < D y) :=
  filter_all _ => by rw [← rho_un]; exact g.sector.ρ_pos ¡hb

local notation "un" => Sector.unzoom S

local notation "w" => (D y)⁻¹

section
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
  (h : redHalo e y)
  (hb : Ev (((board e).unX ∘ Z e p) y ∈ (board e).S.band))
  {b : Budget} {n : ℕ} {A : Hy ℝ}
include h hb

lemma tariff : 1 ≲ w := by ugrow [g.band_depth (y := y) hb,g.tiny h]

lemma pull : AllJetAt .base w (un (uz y) ∘ uz) y := by
  let L : Hy (V 4 →L[ℝ] V 4) := (S).r.scaleL ((S).ρ (sp (uz y)))⁻¹
  have k : Ev (‖L‖ ≤ max w 1) :=
    filter_all _ => by
      unfold L; rw [rho_un]
      exact g.sector.weights.norm_scaleL (inv_pos.mpr ¡(g.band_depth (y := y) hb))
  have t : ‖L‖ ≲[Budget.base] w :=
    (Budget.Bound.of_le (.of_forall (norm_nonneg _)) k).trans
      (.max .rfl (Budget.bound_base.mpr (g.tariff h hb)))
  exact ((g.uz_fee h).clm_comp t).mono (by ugrow [])

lemma on_cam {f : Hy (V 4 → G)} (k : JetAt b n A (f ∘ (S).zoom (uz y)) 0) :
    JetAt b n (A * w ^ n) (f ∘ uz) y := by
  have l := (g.pull h hb n).mono_budget (Budget.base_le b)
  have u : 1 ≲[b] w := by ugrow [g.tariff h hb]
  apply (zoom_cost u l (k.congr_point
    (filter_all _ => ((S).unzoom_self _).symm))).congr
  exact filter_all _ => .of_forall fun _ =>
    (congrArg f (g.sector.zoom_unzoom ¡hb _)).symm

lemma raw {f : Hy (V 4 → G)} (k : JetAt b n A (f ∘ zoom e B p (uz y)) 0) :
    JetAt b n (A * w ^ n) f y :=
  (g.on_cam h hb (f := f ∘ X e p) k).congr ((g.uz_left (hb.mono (·.1))).mono fun v =>
    v.mono fun _ u => (congrArg f u).symm)

lemma raw_pad {f : Hy (Next.Pad → G)} {s : Hy ℝ}
    (k : JetAt b n A (fun a => f (zoom e B p (uz y) a.1,a.2)) (0,s)) :
    JetAt b n (A * w ^ n) f (y,s) := by
  let inv : Hy (Next.Pad → Next.Pad) := fun a => (un (uz y) (uz a.1),a.2)
  have fst : Fee (fun a => a.1) (y,s) := id_fee.fst
  have j1 := (g.pull h hb).comp_centered (f := Prod.fst) (x := (y,s)) fst
  have cost : AllJetAt .base w (fun a => inv a - inv (y,s)) (y,s) :=
    (j1.sub (.const j1.val)).prodMk
      ((id_fee (r := (y,s))).snd.mono (Budget.bound_base.mpr (g.tariff h hb)))
  have u : 1 ≲[b] w := by ugrow [g.tariff h hb]
  apply (zoom_centered (f := inv) u ((cost n).mono_budget (Budget.base_le b))
    (k.congr_point (filter_all _ => Prod.ext ((S).unzoom_self _).symm rfl))).congr
  exact filter_all _ => by
    have a := ¡(g.uz_left (hb.mono (·.1)))
    filter_upwards [(continuousAt_fst (p := (y,s))).eventually a] with t ht
    symm
    refine congrArg f (Prod.ext ?_ rfl)
    change X e p ((S).zoom (uz y) (un (uz y) (uz t.1))) = _
    rw [g.sector.zoom_unzoom ¡hb]; exact ht

end

open Real (smoothTransition)

omit [Keys] [Album.Base] [Base] [Layout] [Plan] [Mount] [Layout.Suit]
  [Aperture.Data] [Next.West] [Wrap.Data] [Fill.Rim] g in
lemma j_trans (r : Hy ℝ) : AllJetAt .base 1 smoothTransition r := by
  by_cases n : Ev (r < 0)
  · exact AllJetAt.zero.congr (filter_all _ =>
      (gt_mem_nhds ¡n).mono fun _ v => Real.smoothTransition.zero_of_nonpos v.le)
  by_cases l : Ev (1 < r)
  · exact (AllJetAt.const (.const ‖(1 : ℝ)‖)).congr (filter_all _ =>
      (lt_mem_nhds ¡l).mono fun _ v => Real.smoothTransition.one_of_one_le v.le)
  exact AllJetAt.of_compact isCompact_Icc (fun _ _ => Real.smoothTransition.contDiffAt)
    (filter_all _ => ⟨le_of_not_gt ¡(ev_not.mpr n), le_of_not_gt ¡(ev_not.mpr l)⟩)

lemma taper_fee (l : Ev (y ∈ rail p)) : AllJetAt .base 1 (taper p) y := by
  refine AllJetAt.comp_centered (f := fun r => stamp p r - Real.log floor) (j_trans _) ?_
  refine (((id_fee (r := y)).apply 0).const_smul (.const (tag).r.κ)).mono (by ugrow []) |>.congr ?_
  exact (g.rail_loc l).mono fun v => v.mono fun r u => by
    unfold stamp; beta_reduce
    rw [u.2]
    simp [mul_sub]

omit [Layout.Suit] [Aperture.Data] [Next.West] [Fill.Rim] g in
lemma floor_depth {n : ℕ} (hn : n ≤ 10) (h : floor ≲ D y) :
    1 * w ^ n ≲ Glazier.rate pulse := by
  have k : w ≲ floor⁻¹ := by ugrow [h,floor_pos]
  have a : Ev (1 ≤ floor⁻¹) := by unfold floor; ugrow [pulse.K_pos,pulse.K_sub]
  have l : Ev (floor⁻¹ ^ n ≤ floor⁻¹ ^ 10) := a.mono fun h => pow_le_pow_right₀ h hn
  have s : floor⁻¹ ^ 10 ≲ Glazier.rate pulse := by
    unfold floor Glazier.rate; ugrow [pulse.K_pos,pulse.K_sub]
  have nn : Ev (0 ≤ floor⁻¹ ^ n) := a.mono fun h => pow_nonneg (zero_le_one.trans h) _
  ugrow [k.pow n,l,s,a,nn]

lemma jmask (h : redHalo e y) :
    JetAt .base 6 (Glazier.rate pulse) (mask p) y := by
  have ct : JetAt .base 6 (Glazier.rate pulse) (fun _ => (14 : ℝ)) y :=
    .const (by ugrow [(Glazier.rates pulse).1])
  by_cases d : floor ≲ D y
  · by_cases l : Ev (y ∈ rail p)
    · have b := g.band h l
      have sj := g.silver.mask.2 (uz y) b
      have raw := (g.on_cam h b (f := (j).ρ ∘ (B).X) (sj 6)).mono
        (Budget.bound_base.mpr (floor_depth (by decide) d))
      refine (ct.add (((g.taper_fee l 6).mul (raw.sub ct) (.const _)).mono
        (by ugrow []))).congr ?_
      exact (g.rail_loc l).mono fun v => v.mono fun _ u => by
        beta_reduce
        rw [mask,ite_eq_left u.1,Function.comp_apply,Function.comp_apply,Function.comp_apply,
          g.ref_chart_inverse]
    · exact ct.congr (g.rests_off h d (ev_not.mpr l))
  · exact ct.congr (g.rests h (by ugrow [d]))

/-! ## Slow profile and substrate -/

lemma shadow (h : redHalo e y) : AllJetAt .base 1 (under e p) y := by
  obtain ⟨f,-,-,s⟩ := g.album.shadow
  obtain ⟨k,t,n⟩ := g.center h
  refine periodic_jet (fun i => ?_) (filter_all _ => (¡(g.pose.under_periodic)).zsmul k)
  have v := s p g.small (source e t)
  refine JetAt.of_iter
    (n.index_pair.ev (v.eventually_contDiffAt (WithTop.coe_le_coe.mpr le_top) (by simp)))
    (fun m hm => ?_)
  obtain ⟨l,-,a⟩ := (Set.finite_le_nat i).isCompact.exists_near (x := m) hm
  have q : Ev (m = l) := a.ev (p := fun k => k = l) (by simp)
  obtain ⟨r,_,v⟩ := (v.near_jet n (k := l) (WithTop.coe_le_coe.mpr le_top)).bounded
  exact (Budget.Bound.of_le (.of_forall (norm_nonneg _))
    (filter_all _ => by rw [¡q]; exact (¡v).le)).trans (.const r)

lemma warm (h : redHalo e y) (hz : Ev (uz y ∈ (S).domain)) :
    Glazier.Warm (u e p y) := by
  obtain ⟨k,t,n⟩ := g.center h
  have a := g.mold.ok.aligned
  have v := (n.map (a.good t).reg.cd.continuousAt).congr
    (filter_all _ => a.periodic_g.zsmul k y)
  have ℓ := (g.pose.honed y ((g.exterior hz).mono fun m => subset_closure m.1)).close
  have m := Glazier.near_replace v (by simpa only [norm_sub_rev] using ℓ)
  have s := (a.good t).reg.sliced_near.self_of_nhds
  exact ⟨_,Reduced.good_encode s,
    (m.map (Reduced.encode_cd (n := 0) contDiffAt_id s).continuousAt).congr
      ((m.ev s.eventually_symm).mono fun hs =>
        Reduced.encode_decode ((Reduced.sliced_decode _).mp (hs (Reduced.decode_sym _))))⟩

lemma lin_eq (h : redHalo e y) (wd : Ev (y ∈ WD)) :
    Ev (westCoeff p y = Reduced.form.lin (param e B p y,WJ.j2 (u e p) y)) :=
  filter_all _ => ((¡(((g.west h).inside wd).2))).trans (by
    show Reduced.form.lin (param e B p y, WJ.j2 (u e p) (tx (y 0) (sp y))) = _
    rw [tx_sp])

lemma param_cost (h : redHalo e y) (wd : Ev (y ∈ WD)) : ‖param e B p y‖ ≲ 1 :=
  ((g.west h).inside wd).1

lemma stripe (h : redHalo e y) (hb : Ev (uz y ∈ (S).band)) :
    Stripe e B (j).φ p (uz y) (D y) := by
  have v := g.pose.stripe (uz y) hb (g.near_uz h)
  simpa only [rho_un] using v

lemma bounded (h : redHalo e y) (wd : Ev (y ∈ WD)) (k : ‖WJ.j2 (u e p) y‖ ≲ 1) :
    ‖(westCoeff p y).c‖ ≲ 1 := by
  have t : Glazier.Placid (param e B p y) (WJ.j2 (u e p) y) :=
    ⟨g.param_cost h wd,k,g.warm h (g.sector_mem h wd)⟩
  have s := (g.lin_eq h wd).mono fun hx => congrArg (fun t : WJ.LC SymIx ℝ => ‖t.c‖) hx
  ugrow [t.c,s]

lemma lower (h : redHalo e y) (wd : Ev (y ∈ WD)) (l : Ev (uz y ∈ (S).lower)) :
    ‖(westCoeff p y).c‖ ≲ 1 := by
  refine g.bounded h wd (j2_of_jet ((g.shadow h 2).congr (filter_all _ => by
    filter_upwards [(¡(g.uz_cont)).continuousAt (g.sector.isOpen_lower.mem_nhds ¡l),
      ¡(g.uz_left (g.sector_mem h wd))] with t lt et
    have v := ((¡(g.pose.lower)) (uz t) lt).2.1
    change X e p (uz t) = t at et
    rwa [et] at v)))

end Rig

variable (p y) in
structure Session : Prop extends Rig p where
  red : redHalo e y
  wd : Ev (y ∈ WD)
  band : Ev (uz y ∈ (S).band)

omit [Keys] [Album.Base] [Base] [Layout] [Plan] [Mount] [Layout.Suit]
  [Aperture.Data] [Next.West] [Wrap.Data] [Fill.Rim] in
lemma get_tiny {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {n : ℕ} {A : Hy ℝ}
    {f : Hy (E → G)} {t : Hy E}
    (k : Wrap.Tiny n A f t) : JetAt .base n (A / pulse.K ^ 20) f t :=
  ⟨k.1, by ugrow [k.2,pulse.K_poly]⟩

namespace Session

open Glazier SmoothBranching.WJ

local notation "r" => Wrap.rep e p
local notation "d" => D y
local notation "Q" => Glazier.angleAt r (Scale.K pulse) y

variable (s : Session p y)
include s

lemma tiny : d ≺ 1 := s.toRig.tiny s.red

lemma pos : Ev (0 < d) := s.toRig.band_depth s.band

lemma decay : Wrap.weight e d ≲ d ^ 10000000000 := by
  have hd : Ev (d ≤ 1) := by ugrow [s.tiny]
  have le : 10000000000 ≤ e.θ.S / 2 := by have := s.high; omega
  exact .of_le (filter_all _ => pow_nonneg (¡(s.pos)).le _) (filter_all _ =>
    pow_le_pow_of_le_one (¡(s.pos)).le ¡hd le)

lemma general : General e B (j).φ p y :=
  s.toRig.pose.general y (s.toRig.exterior (s.band.mono (·.1)))

lemma stripe : Stripe e B (j).φ p (uz y) d :=
  s.toRig.stripe s.red s.band

lemma eval0 : JetAt .base 2 (dust pulse) (u e p - (r).eval pulse.K) y := by
  have hi : Ev (2 ≤ e.θ.S / 2) := .of_forall (by intro; have := s.high; omega)
  exact (slice ((get_tiny s.general.eval).of_le hi)).mono (by
    unfold dust; ugrow [pulse.K_sub])

lemma bg : JetAt .base 6 1 (r).g y :=
  recover (s.toRig.raw s.red s.band (s.stripe.slow 6)) (s.toRig.shadow s.red 6)
    (by ugrow [s.tiny,s.decay,s.pos])

lemma bg2 : JetAt .base 2 1 (r).g y := s.bg.of_le (filter_all _ => by decide)

lemma phase : JetAt .base 7 (1 * d⁻¹ ^ 7) (r).φ y :=
  s.toRig.raw s.red s.band (s.stripe.phase 7)

lemma sharp : JetAt pulse.sub 3 (pulse.a * Wrap.weight e d * d⁻¹ ^ 3) (r).amp Q :=
  s.toRig.raw_pad s.red s.band (s.stripe.amp _ 3)

lemma amp : JetAt .base 3 (Phase.small pulse) (r).amp Q :=
  small_jet (s.sharp.mono (by ugrow [s.decay,s.tiny,s.pos]))

lemma paint : Paint pulse (param e B p) (u e p) r (westCoeff p) y where
  g := s.bg2
  warm := by
    have a := s.toRig.warm s.red (s.band.mono (·.1))
    have b : ‖(r).amp Q‖ ≲ Phase.small pulse := Budget.bound_base.mp s.amp.val
    have t : Warm ((r).eval pulse.K y) :=
      a.replace (by simpa only [norm_sub_rev] using diff_value s.eval0 dust_negl)
    refine t.replace ?_
    change ‖(r).g y + pulse.K⁻¹ • (r).amp Q - (r).g y‖ ≺ 1
    simp only [add_sub_cancel_left]
    vgrow [b,Glazier.small_negl (s := pulse),pulse.K_sub]
  param := s.toRig.param_cost s.red s.wd
  lin_eq := s.toRig.lin_eq s.red s.wd
  eval := s.eval0

lemma silent (sh : floor ≺ d) (off : Ev (0.2 ≤ mask p y)) :
    Ev ((r).amp =ᶠ[𝓝 Q] 0) := by
  have t : Ev (∀ᶠ v in 𝓝 y, 0.1 ≤ mask p v → uz v ∈ (S).domain →
      ∀ θ, (r).amp (v,θ) = 0) :=
    s.toRig.germ s.red _ fun v hv dv =>
      ev_imp.mpr fun out => ev_imp.mpr fun hz => ev_forall.mpr fun θ => by
        by_contra t
        have f := (s.toRig.pose.general v (s.toRig.exterior hz)).support θ (ev_not.mpr t)
        have big : floor ≺ D v := by ugrow [sh,dv]
        exact (out.and (s.toRig.catches hv big f)).exists.elim fun _ h =>
          not_lt.mpr h.1 h.2
  exact filter_all _ => by
    have q : ∀ᶠ v in 𝓝 y, ∀ θ, (r).amp (v,θ) = 0 := by
      have l : 0.1 < mask p y := lt_of_lt_of_le (by norm_num) ¡off
      have m := (¡((s.toRig.jmask s.red).cd)).continuousAt (le_mem_nhds l)
      have z := (¡(s.toRig.uz_cont)).continuousAt
        (s.toRig.sector.isOpen_domain.mem_nhds (¡(s.band)).1)
      filter_upwards [¡t,m,z] with _ p a b using p a b
    exact (continuousAt_fst (p := Q) |>.eventually q).mono fun _ w => w _

lemma faded (off : Ev (0.2 ≤ mask p y)) :
    JetAt .base 3 (dust pulse * d ^ 20) (r).amp Q := by
  by_cases h : d ≲ floor
  · refine ⟨s.sharp.cd, ?_⟩
    have decay := s.decay
    unfold floor at h
    unfold dust
    ugrow [h,s.sharp.bound,decay,s.pos,pulse.a_sub,pulse.K_sub,pulse.K_pos]
  · exact JetAt.zero.congr (s.silent (by ugrow [h]) off)

lemma spill (off : Ev (0.2 ≤ mask p y)) : ‖(westCoeff p y).c‖ ≲ 1 := by
  apply s.toRig.bounded s.red s.wd
  have a := (s.faded off).of_le (filter_all _ => by decide : Ev (2 ≤ 3))
  have q := s.phase.of_le (filter_all _ => by decide : Ev (2 ≤ 7))
  have v : ‖Glazier.raw r pulse.K y‖ ≲ dust pulse * d ^ 20 := jFast_bound a
  have k := eval_jet s.bg2.cd q.cd a.cd
  have m := diff_jet s.eval0 (eval_cd s.bg2.cd q.cd a.cd)
  have est := modulate_bound pulse.K (by ugrow [pulse.K_sub]) (j2 (r).g y) _
    (by ugrow [s.pos,s.tiny]) (cov_bound q) (Glazier.raw r pulse.K y)
  unfold dust at v m
  let t : Hy (Jet2 (Ten ℝ)) := modulate pulse.K (j2 (r).g y) (jCov (r).φ y) (Glazier.raw r pulse.K y)
  have calc0 : Ev (j2 (u e p) y = j2 (r).g y + (t - j2 (r).g y) -
      (j2 ((r).eval pulse.K) y - j2 (u e p) y)) :=
    filter_all _ => by rw [¡k]; unfold t; abel
  unfold t at calc0
  vgrow [calc0,m,v,est,j2_of_jet s.bg2,s.pos,s.tiny,pulse.K_sub]

lemma ray (m : Ev (mask p y < 5)) : Ev ((B).X (uz y) ∈ (B).rays 9) :=
  (s.toRig.rays s.red m).mono fun t => by
    rw [Function.comp_apply,s.toRig.ref_chart_inverse]; exact t

lemma phase_low (m : Ev (mask p y < 5)) : JetAt .base 7 (rate pulse) (r).φ y :=
  s.phase.mono (Budget.bound_base.mpr
    (Rig.floor_depth (by decide) (s.toRig.depth_low s.red m)))

lemma eik (m : Ev (mask p y < 5)) :
    JetAt .base 1 (dust pulse) (Wrap.defect e B p).2 y := by
  refine (s.toRig.raw s.red s.band (get_tiny (s.stripe.eik (s.ray m) 1))).mono ?_
  have l := s.toRig.depth_low s.red m
  unfold floor at l
  unfold dust
  ugrow [l,pulse.K_pos,pulse.K_sub]

lemma del : Ev (ContDiffAt ℝ 1 (Wrap.defect e B p).1 Q) ∧
    ‖dTheta (Wrap.defect e B p).1 Q‖ ≲ dust pulse := by
  constructor
  · exact (s.general.del_joint (Q).2 1).mono fun t =>
      t.comp (f := fun v => (p,v)) Q (contDiffAt_const.prodMk contDiffAt_id)
  · have a := s.toRig.raw_pad s.red s.band (get_tiny (s.stripe.angle (Q).2 1))
    refine (Budget.bound_base.mp a.val).trans ?_
    unfold dust
    ugrow [s.decay,s.tiny,s.pos,pulse.K_sub]

end Session

namespace Rig

variable (g : Rig p)
include g

lemma marked (h : redHalo e y) (m : Ev (mask p y < 5)) : Session p y :=
  ⟨g,h,g.through h (on_mask m),g.band h (on_mask m)⟩

lemma mild (h : redHalo e y) (off : Ev (0.2 ≤ mask p y)) :
    ‖(westCoeff p y).c‖ ≲ 1 := by
  by_cases wd : Ev (y ∈ WD)
  · by_cases l : Ev (uz y ∈ (S).lower)
    · exact g.lower h wd l
    · have s : Session p y :=
        ⟨g,h,wd,filter_all _ => ⟨¡(g.sector_mem h wd),¡(ev_not.mpr l)⟩⟩
      exact s.spill off
  · exact (g.west h).outside (ev_not.mpr wd)

end Rig

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Phase.Red
