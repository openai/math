module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Admiralty.Tower.Travel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL.Theory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Bow.Sails
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KRing
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Wing settings, moves, probes

* Actual wing at wall settings; formulas on stage
* Move in affine variable
* Probe certification on stage
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Admiralty.Tower

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KArith

/-!
## Actual camera wing at a wall setting

The filled wing produced by the lens has a simple description
on the stage, by its formulas and the fact that this is plain
(untiled) geometry.

-/

section

open ZoomCalc Luma Split Bow Duhamel
open scoped Matrix

variable [Request] [Design] [Block]

variable {b : Tower} {U U' a : K4} {z z' : Here} {v v' : Param} {t s : K}

open Silo Silo.Tabs

open Relay.Lens DSL Stave

open Set

/-- Sky-and-point of a stage location. -/
def air (b : Tower) (z : Here) : Here := (z.1,b.send z.2)

theorem air_lifts (b : Tower) : Lifts b.air :=
  .pair (.fst .id) (b.warm.port.lifts.comp (.snd .id) (mapsTo_univ ..))

def wet (b : Tower) (l c : Fn) (v : Param) : Load K :=
  ⟨(b.load v).g, fun U => c (b.air (v,U)), fun U => l (b.air (v,U))⟩

def wetShot (b : Tower) (l c : Fn) (v : Param) :=
  b.cfg.shot (b.wet l c v)

/-- Camera setting with given physical walls. -/
structure Tack (b : Tower) where
  l : Fn
  c : Fn
  r : Gear
  plain : r.tiled = false
  solo : ∃ h, ∀ v, Shot.Solo h r (b.wetShot l c v)
  quality : Wing.Quality r (fun v => lens.wing (b.wetShot l c v))

def sew (u : Coord K) : K4 := ![u.1 0, u.1 1, u.1 2, u.2]
def seam (x : K4) : Coord K := (fun i => x i.castSucc,x 3)

theorem seam_sew (u) : seam (sew u) = u := by
  refine Prod.ext (funext ?_) rfl
  intro i
  fin_cases i <;> rfl

theorem sew_unit (i) : sew (Wing.unit i) = Pi.single i 1 :=
  splice_unit _

section
variable (b)

theorem into_out (a) : b.cfg.into (b.cfg.out a) = a := by
  have e i := inv_mul_cancel_left₀ b.length (a i)
  exact funext (four (e _) (e _) (e _) (e _))

theorem out_into (u) : b.cfg.out (b.cfg.into u) = u := by
  have e i := mul_inv_cancel_left₀ b.length (u.1 i)
  refine Prod.ext (funext ?_) (mul_inv_cancel_left₀ b.length u.2)
  intro i
  fin_cases i
  · exact e 0
  · exact e 1
  · exact e 2

theorem into_addr (z) : b.cfg.into (b.addr z) = b.astern z := b.into_out _

theorem y_addr (z) : (b.addr z).1 2 / b.step = b.astern z 2 := by
  rw [← into_y,into_addr]

theorem s_addr (z) : (b.addr z).2 / b.step = b.time z := by
  rw [← into_s,into_addr]

/-- Take the image on the belt. -/
def here (v) (u) := b.run v (b.cfg.into u)

theorem addr_here (v u) : b.addr (b.here v u) = u := by
  rw [addr,here,back_run,out_into]

theorem here_addr (z) : b.here z.1 (b.addr z) = z := by
  rw [here,into_addr,run_back]

theorem staff_eq (z) : b.staff z = b.cfg.J z.2 * b.fore z := by
  rw [Boat.staff,Boat.J,b.apply_back]
  rfl

end

namespace Tack
variable (k : b.Tack)

def wall := k.l ∘ b.air
def canvas := k.c ∘ b.air
def lamp (z) := b.glows z * k.wall z
def tarp (z) := b.cloth z * k.canvas z

def shot (v) := b.wetShot k.l k.c v

def wing (v) := lens.wing (k.shot v)
abbrev chart (v) := (k.wing v).chart
abbrev warp (v) := (k.wing v).warp
abbrev rule (v) := ruling (k.wing v)

theorem position (z) : (k.chart z.1).pos (b.addr z) = b.send z.2 := by
  change b.send (b.trail z.1 (b.cfg.into _)) = _
  rw [into_addr,b.apply_back]

theorem light (z) : (k.chart z.1).light (b.addr z) = k.lamp z := by
  change _ * b.m.light ops (b.cfg.into _) *
    k.wall (z.1,b.trail z.1 (b.cfg.into (b.addr z))) = _
  rw [into_addr,b.apply_back]
  rfl

theorem canvas_eq (z) : (k.wing z.1).canvas (b.addr z) = k.tarp z := by
  change _ * b.m.canvas ops (b.cfg.into _) *
    k.canvas (z.1,b.trail z.1 (b.cfg.into (b.addr z))) = _
  rw [into_addr,b.apply_back]
  rfl

theorem shine (z) : (k.wing z.1).shine (b.addr z).1 = b.shine z := by
  change _ * b.m.shine ops (_ / b.step) = _
  rw [b.y_addr]
  rfl

theorem hinge (z) : (k.wing z.1).hinge (b.addr z) = b.hinge z := by
  change b.m.hinge ops (_ / b.step) = _
  rw [b.s_addr]
  rfl

theorem here_light (v u) : (k.chart v).light u = k.lamp (b.here v u) := by
  rw [← k.light,b.addr_here]; rfl

theorem here_pos (v u) : (k.chart v).pos u = b.send (b.here v u).2 := rfl

theorem lit_mark (l : k.lamp z ≠ 0) : b.Mark (b.astern z) :=
  glows_mark (mul_ne_zero_iff.mp l).1

theorem here_mark {u} (l : (k.chart v).light u ≠ 0) :
    b.Mark (b.astern (b.here v u)) :=
  k.lit_mark (by rwa [← k.here_light])

theorem here_on {u} (l : (k.chart v).light u ≠ 0) : b.On (b.here v u) :=
  (k.here_mark l).lineup
end Tack

/-! ## Deck coherence -/

section
variable [ArcTheory]

theorem On.overlap (h : b.On z) (m : mer z'.2 ≤ 3) (e : b.air z = b.air z') :
    b.time z' = b.time z ∧ b.astern z' 2 = b.astern z 2 := by
  rcases z with ⟨v,U⟩; rcases z' with ⟨v',U'⟩
  change (v,b.send U) = (v',b.send U') at e
  obtain ⟨rfl,s⟩ := Prod.mk.inj e
  obtain ⟨u,d,rfl⟩ := Boat.overlap h.small m s
  change b.back v _ 3 = _ ∧ b.back v _ 2 = _
  rw [(Boat.deck d v).back]
  exact ⟨add_zero _,add_zero _⟩

theorem On.overlap_on (h : b.On z) (m : mer z'.2 ≤ 3) (e : b.air z = b.air z') :
    b.On z' := by
  obtain ⟨p,q⟩ := h.overlap m e
  refine ⟨by rw [q]; exact h.lineup.inner,by rw [q]; exact h.lineup.outer,?_⟩
  change b.time z' ∈ _
  exact p.symm ▸ h.time

theorem Tack.lamp_overlap (k : b.Tack) (h : b.On z) (m : mer z'.2 ≤ 3)
    (e : b.air z = b.air z') : k.lamp z = k.lamp z' := by
  obtain ⟨p,q⟩ := h.overlap m e
  unfold time at p
  simp only [Tack.lamp,Tack.wall,Function.comp_apply,e,glows,Mount.light,p,q]

end

namespace Tack
variable (k : b.Tack)
variable [Relay.Lens.Theory]

theorem legal (v) : Wing.Legal k.r (b.load v).g (k.wing v) := by
  obtain ⟨h,u⟩ := k.solo
  exact (valid h k.r).legal (u v)

theorem simple (v) : (k.wing v).Plain := (k.legal v).plain k.plain

/-- If lit, a stage location and lamp value. -/
theorem active {x} (h : (k.chart v).pad x ≠ 0) :
    ∃ U, b.On (v,U) ∧ b.send U = x ∧ k.lamp (v,U) = (k.chart v).pad x := by
  have ok : (k.chart v).Legal := (k.legal v).chart
  have p := lt_of_le_of_ne (ok.pad x).1 h.symm
  obtain ⟨i,_,w⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((ok.sum_share p).trans_ne one_ne_zero)
  have q := lt_of_le_of_ne (ok.share i x).1 w.symm
  have e := ok.light_back p q
  exact ⟨_,k.here_on (e.trans_ne h),ok.pos_back p q,(k.here_light v _).symm.trans e⟩

theorem pad [ArcTheory] (m : mer z.2 ≤ 3) :
    (k.chart z.1).pad (b.send z.2) = k.lamp z := by
  have ok : (k.chart z.1).Legal := (k.legal z.1).chart
  by_cases h : k.lamp z = 0
  · by_cases p : (k.chart z.1).pad (b.send z.2) = 0
    · exact p.trans h.symm
    obtain ⟨u,a,e,l⟩ := k.active p
    exact l.symm.trans (k.lamp_overlap a m (Prod.ext rfl e))
  rw [← k.light] at h
  rw [← k.position,ok.pad_at (lt_of_le_of_ne (ok.light _).1 (Ne.symm h)),k.light]

/-! ## Lens formulas on stage -/

theorem formulas (h : b.On z) :
    Formulas k.r (k.shot z.1) (k.wing z.1) (lens.mu (k.shot z.1)) (b.addr z) := by
  obtain ⟨fee,u⟩ := k.solo
  refine (valid fee k.r).formulas (u z.1) ?_
  change _ ≤ b.m.ink ops (b.cfg.into (b.addr z))
  rw [into_addr,h.lineup.ink]
  karith

def slopePt (b : Tower) (z : Here) : Coord K := ((b.addr z).1,b.tilt z)

theorem slope (h : b.On z) :
    (k.warp z.1).slope (b.addr z) = b.tilt z :=
  (k.formulas h).slope

theorem bend (h : b.On z) :
    (k.warp z.1).bend (b.addr z) = slopePt b z :=
  Prod.ext rfl (k.slope h)

theorem plus (h : b.On z) :
    (k.warp z.1).plus ((k.warp z.1).bend (b.addr z)) = b.gate false z := by
  refine (k.formulas h).plus.trans ?_
  change b.m.gate ops (_ / b.step) = b.m.gate ops _
  rw [b.s_addr]
  rfl

theorem minus (h : b.On z) :
    (k.warp z.1).minus ((k.warp z.1).bend (b.addr z)) = b.gate true z := by
  refine (k.formulas h).minus.trans ?_
  change b.m.gate ops (-(_ / b.step)) = b.m.gate ops _
  rw [b.s_addr]
  rfl

theorem stretch (h : b.On z) :
    difZ (k.warp z.1).aff ((k.warp z.1).bend (b.addr z)) (0,1) = (b.rate z)⁻¹ :=
  (k.formulas h).stretch

theorem gain (h : b.On z) :
    difZ (k.warp z.1).g ((k.warp z.1).bend (b.addr z)) (0,1) = b.charge z / b.rate z :=
  (k.formulas h).gain

section
variable [GenericTheory] [ArcTheory] [ElemTheory] [FourierTheory] [Solver] [IntegrationTheory] [TransferTheory] [FilterTheory]

theorem weight (h : b.On z) (μ) :
    (k.wing z.1).w μ (b.addr z) = b.cache z :=
  (k.formulas h).primitive μ |>.trans (h.cache_eq (lens.mu (k.shot z.1) μ))

theorem pol (h : b.On z) (μ) :
    (k.wing z.1).pol μ (b.addr z) = b.polarization z := by
  let y := lens.mu (k.shot z.1) μ
  refine ((k.formulas h).pol μ).trans ?_
  change root ((b.shot z.1).screen y _) * rot (- (b.shot z.1).angle y _) = _
  rw [h.angle_eq,b.screen_eq]
  rfl

theorem g (h : b.On z) :
    (k.warp z.1).g ((k.warp z.1).bend (b.addr z)) = b.abscissa z := by
  refine (k.formulas h).g.trans ?_
  rw [k.weight h]
  exact b.pair_q z.1 (b.addr z).1 _

theorem leg (h : b.On z) :
    (k.wing z.1).leg ((k.warp z.1).bend (b.addr z)) =
      b.tilt z * b.abscissa z - b.cache z 1 1 * (-b.step) := by
  refine (k.formulas h).leg.trans ?_
  rw [k.weight h,k.g h,← b.pair_p z.1 (b.addr z).1]
  rfl

end

/-! ## Derivatives -/

theorem hit (v μ u) : (k.wing v).hit μ u = (k.chart v).pos u := by
  simp [Wing.hit,Wing.enter,(k.simple v).skew,chart]

omit [Relay.Lens.Theory] in
private theorem pos_has [ArcTheory] {X : Type} [Add X] [SMul K X] {x d : X}
    {u : X → Coord K} {w : Coord K} (h : HasDifZ u x d w) (e : u x = b.addr z) :
    HasDifZ (fun t => (k.chart z.1).pos (u t)) x d (b.staff z *ᵥ sew w) := by
  have f := (has_splice h).comp (b.chart_at z.1 _)
  rw [(b.chart_der _ _ _).difZ,e,show b.unit (splice (b.addr z)) = _ from b.into_addr z] at f
  exact f

omit [Relay.Lens.Theory] in
theorem dif_pos [ArcTheory] (z w) :
    difZ (k.chart z.1).pos (b.addr z) w = b.staff z *ᵥ sew w :=
  (k.pos_has .id rfl).difZ

theorem jac [ArcTheory] (z μ) : (k.wing z.1).jac μ (b.addr z) = b.staff z := by
  ext i j
  simp only [Wing.jac,k.hit,Matrix.of_apply]
  have d := k.pos_has (w := Wing.unit j)
    (HasDifZ.id (x := (μ,b.addr z)) (v := (k.wing z.1).direction (b.addr z) j)).snd rfl
  rw [d.difZ,sew_unit,Matrix.mulVec_single_one]
  rfl

section
omit [Relay.Lens.Theory]

section
open scoped ZoomCalc.KRing
variable [ElemTheory]

private theorem phase_has {X : Type} [Add X] [SMul K X] {x d : X}
    {u : X → Launch K} {w : Coord K} (h : HasDifZ u x d w.1) (e : u x = (b.addr z).1) :
    HasDifZ (fun t => b.cfg.phase ops (u t)) x d (b.pole z ⬝ᵥ sew w) := by
  -- Same phase computation as in Bow.ReadyPath.
  have t := has_mul_left
    (has_mul_left (has_radius (has_div_const (h.apply 2) b.cfg.len)) b.m.speed) b.cfg.len
  rw [e,b.y_addr] at t
  let y := b.astern z 2
  have r : b.pole z ⬝ᵥ sew w = w.1 0 - b.m.b * w.1 1 -
      b.cfg.len * (b.m.speed * (y * (w.1 2 / b.cfg.len) / Bow.radius y)) := by
    rw [dot_four]
    change 1 * w.1 0 + -b.m.b * w.1 1 +
      -(b.m.speed * y / Bow.radius y) * w.1 2 + 0 * w.2 = _
    kring [b.length]
  rw [r]
  exact ((h.apply 0).sub (has_mul_left (h.apply 1) _)).sub t

theorem opt (z μ) : (k.wing z.1).opt μ (b.addr z) = b.pole z := by
  funext j
  have d := phase_has (z := z) (w := Wing.unit j)
    (HasDifZ.id (x := (μ,b.addr z)) (v := (k.wing z.1).direction (b.addr z) j)).snd.fst rfl
  rw [sew_unit,dotProduct_single,mul_one] at d
  exact d.difZ

theorem dif_u (z μ) (w : K × Launch K) :
    difZ (Function.uncurry (k.wing z.1).u) (μ,(b.addr z).1) w =
      b.pole z ⬝ᵥ sew (w.2,0) :=
  (phase_has (z := z) (w := (w.2,0))
    (HasDifZ.id (x := (μ,(b.addr z).1)) (v := w)).snd rfl).difZ

end

theorem dif_fine (v l d) : difZ (k.wing v).fine l d = b.cfg.fine ⬝ᵥ d := by
  have h : HasDifZ (fun l => b.cfg.fine ⬝ᵥ l) l d (b.cfg.fine ⬝ᵥ d) :=
    HasDifZ.sum fun i _ => (HasDifZ.id.apply i).const_smul _
  exact h.difZ

theorem mesh (v l) : (k.wing v).mesh l = Matrix.diagonal b.cfg.diag := by
  have h (d) : HasDifZ (k.wing v).knit l d (fun i => b.cfg.diag i * d i) :=
    hasDifZ_pi_iff.mpr fun i => (HasDifZ.id.apply i).const_smul _
  ext i j
  rw [Wing.mesh,Matrix.of_apply,(h _).difZ,Matrix.diagonal_apply]
  simp only [Pi.single_apply]
  split <;> simp

theorem gear : k.r.Valid := (k.solo.choose_spec 0).valid
theorem b_nonneg : 0 ≤ k.r.b := k.gear.η_nonneg.trans k.gear.η_le

def palette : DSL.Palette Unit (Fin 3) := ⟨0,fun _ => k.rule⟩

theorem good : k.palette.Quality k.r.b k.r.b k.r.cost :=
  ⟨le_rfl,k.b_nonneg,k.b_nonneg,k.gear.cost_nonneg,
    fun _ => k.quality.chart,fun _ => k.quality.warp⟩

end
variable [DSL.ChartTheory]

theorem velocity [ArcTheory] (l : k.lamp z ≠ 0) :
    (k.rule z.1).velocity (b.send z.2) = (b.rate z)⁻¹ • (b.staff z).col 3 := by
  have h := (k.lit_mark l).lineup
  rw [← k.light] at l
  rw [← k.position]
  refine (k.good.vision.velocity_pos (b := ()) (v := z.1)
    (lt_of_le_of_ne ((k.legal _).chart.light _).1 l.symm)).trans ?_
  change difZ (k.warp _).aff ((k.warp z.1).bend _) (0,1) • difZ (k.chart z.1).pos _ (0,1) = _
  rw [k.stretch h,k.dif_pos,show sew (0,1) = Pi.single 3 1 from sew_unit 3,
    Matrix.mulVec_single_one]

end Tack

end

/-!
## The actual move

In physical coordinates, identify a move with its intrinsic
evaluation. Use only light on a short segment; change variables
from slope to affine.

-/

section

open ZoomCalc Luma Split Bow Duhamel
open scoped Matrix

variable [Request] [Design] [Block]

variable {b : Tower} {U U' a : K4} {z z' : Here} {v v' : Param} {t s : K}

open Silo Silo.Tabs

open Relay.Lens DSL Stave

open Set Filter

private theorem chain {f : K → K} {g : K → KC} {df dg}
    (h : HasDifZ f t 1 df) (k : HasDifZ g (f t) 1 dg) :
    HasDifZ (fun x => g (f x)) t 1 (df • dg) := by
  have d := h.limZ_value.sub (.const (f t))
  rw [sub_self] at d
  refine hasDifZ_iff_limZ.mpr ((h.limZ.smul (k.limZ_slopeZ.comp d.tendsto)).congr ?_)
  exact Eventually.of_forall fun u => by
    dsimp only
    rw [smul_eq_mul, mul_smul, smul_slopeZ, smul_eq_mul, mul_one, add_sub_cancel]

private theorem change_dial [IntegrationTheory]
    {x d : K → K} (l : LiftsOn x watch) (v : LiftsOn d watch)
    (dif : ∀ t ∈ watch, HasDifZ x t 1 (d t)) (m : StrictMonoOn x watch)
    {f : K → KC} (h : Lifts f)
    (support : ∀ y, f y ≠ 0 → ∃ t ∈ watch, x t = y) :
    integralZ volumeZ f = integralZ dial (fun t => d t • f (x t)) := by
  let y := x (-hour)
  have a : -hour ∈ watch := watch_eq ▸ left_mem_uIcc
  have b : hour ∈ watch := watch_eq ▸ right_mem_uIcc
  have e := m.monotoneOn a b a.2
  calc
    _ = integralZ (boxZ y (x hour)) f := by
      refine volumeZ_eq_boxZ h ?_ ?_
      · exact fun _ => e
      intro u n
      obtain ⟨t,c,rfl⟩ := support u n
      rw [boxZ_set_k,uIcc_of_le e]
      exact ⟨m.monotoneOn a c c.1,m.monotoneOn c b c.2⟩
    _ = integralZ (boxZ y (x hour)) f - integralZ (boxZ y (x (-hour))) f := by
      rw [show x (-hour) = y from rfl]
      have eq := boxZ_add_k (a := y) (b := y) (c := y) (h.mono (subset_univ _))
      rw [show integralZ (boxZ y y) f = 0 by exact (add_eq_left.mp eq), sub_zero]
    _ = _ := by
      symm
      refine integralZ_eq_sub (f := fun t => integralZ (boxZ y (x t)) f) ?_ ?_ ?_
      · rw [watch_eq]
        exact liftsOn_boxZ (.const _) l (h.comp (.snd .id) (mapsTo_univ ..))
      · rw [watch_eq]
        exact v.smul (h.comp l (mapsTo_univ ..))
      intro t s
      have t' : t ∈ watch := watch_eq ▸ uIoo_subset_uIcc_self s
      refine chain (g := fun u => integralZ (boxZ y u) f) (dif _ t') (hasDifZ_primitive h (subset_univ _) ?_)
      exact ⟨0,subset_univ _⟩

namespace Tack

variable (k : b.Tack) (m : Travel) {f : Here → KC}

/-- Move downstairs. -/
def move (f : Here → KC) (x : Here) :=
  m.toMove.op (k.rule x.1) (fun y => f (x.1,y)) x.2

/-- Slope argument at a child. -/
def sidePt (b : Tower) (z : Here) (t : K) := ((b.addr z).1,t)

open ChirpPair

section
variable (ω : Param → Wing K) {gear : Gear} (quality : Wing.Quality gear ω)

def stripOf (f : Here → KC) (v : Param) (i : Launch K) (x : K) (y : K) :=
  let a := fun t : K => (i,t)
  let u := ((ω v).warp).unbend (a y)
  kernel (fun y => ((ω v).warp).g (a y)) m.kernel m.scale x y *
    ((ruling (ω v)).weight m.side m.child m.guard (a y) *
      f (v,((ω v).chart).pos u))

include quality
private theorem limit_lifts (side : Side) :
    Lifts (fun y : Param × Coord K => ((ω y.1).warp).limit side y.2) := by
  cases side
  · exact quality.warp.plus.lifts
  · exact quality.warp.minus.lifts

private theorem stripOf_lifts (l : Lifts f) (v : Param) (i x) : Lifts (stripOf m ω f v i x) := by
  let a := fun t : K => (i,t)
  let warp := (ω v).warp
  let c := (ω v).chart
  let u y := warp.unbend (a y)
  have p : Lifts (fun y => (v,a y)) := .pair (.const _) (.pair (.const _) .id)
  have g : Lifts (fun y => warp.g (a y)) :=
    quality.warp.g.lifts.comp p (mapsTo_univ ..)
  have w : Lifts (fun y => warp.limit m.side (a y)) :=
    (limit_lifts ω quality _).comp p (mapsTo_univ ..)
  have j : Lifts (fun y => (v,u y)) :=
    .pair (.const _) (.pair (.const _) (quality.warp.aff.lifts.comp p (mapsTo_univ ..)))
  have e : Lifts (fun y => c.light (u y)) :=
    quality.chart.light.lifts.comp j (mapsTo_univ ..)
  have r : Lifts (fun y => c.pos (u y)) :=
    quality.chart.pos.lifts.comp j (mapsTo_univ ..)
  have kg : Lifts (ChirpPair.gap (fun y => warp.g (a y)) m.scale x) :=
    .smul (.const _) (.sub (.pair .id g) (.const _))
  exact .mul (m.legal.kernel.uniform.lifts.comp kg (mapsTo_univ ..))
    (.mul (.mul (lifts_flash e m.child).ofK (lifts_flash w m.guard).ofK)
      (l.comp (.pair (.const v) r) (mapsTo_univ ..)))

end

/-- Edge integrand in slope. -/
def strip (f : Here → KC) (z : Here) :=
  stripOf m k.wing f z.1 (b.addr z).1 (b.tilt z)

theorem strip_lifts (l : Lifts f) (z) : Lifts (k.strip m f z) :=
  stripOf_lifts m k.wing k.quality l z.1 _ _

variable [Relay.Lens.Theory]

theorem slope_at (h : b.On (b.atTime z t)) :
    (k.warp z.1).bend (b.addr (b.atTime z t)) = sidePt b z (b.tilt (b.atTime z t)) := by
  refine (k.bend h).trans ?_
  rw [slopePt,addr_at]
  rfl

theorem unbend (v u) :
    (k.warp v).unbend ((k.warp v).bend u) = u :=
  Prod.ext rfl ((k.legal v).warp.aff_slope u.1 u.2)

theorem limit (h : b.On z) :
    (k.warp z.1).limit m.side ((k.warp z.1).bend (b.addr z)) = b.gate m.forward z := by
  unfold Travel.forward
  cases m.side
  · exact k.plus h
  · exact k.minus h

theorem strip_support (y : K) (n : k.strip m f z y ≠ 0) :
    ∃ t ∈ watch, b.tilt (b.atTime z t) = y := by
  let w := k.warp z.1
  let a := sidePt b z y
  let u := w.unbend a
  let t := u.2 / b.step
  have ueq : u = b.addr (b.atTime z t) := by
    rw [addr_at]
    exact Prod.ext rfl (mul_div_cancel₀ _ b.length).symm
  have l : flare m.child ((k.chart z.1).light u) ≠ 0 :=
    (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp n).2).1).1
  rw [ueq] at l
  have l' : flash m.child (k.lamp (b.atTime z t)) ≠ 0 := by
    rw [← k.light]
    exact fun e => l ((congrArg KC.ofK e).trans (by simp))
  have mk := k.lit_mark (flash_ne l')
  refine ⟨t,watch_in ?_,?_⟩
  · simpa only [time_at] using (show |b.time (b.atTime z t)| ≤ 1.5 from mk.time)
  · rw [← k.slope mk.lineup,← ueq]
    exact (k.legal z.1).warp.slope_aff a.1 a.2

variable [GenericTheory] [ArcTheory] [ElemTheory] [FourierTheory] [Solver] [IntegrationTheory] [TransferTheory] [FilterTheory]

theorem kernel_eq (h : b.On z) (ht : b.On (b.atTime z t)) :
    kernel (fun y => (k.warp z.1).g (sidePt b z y)) m.kernel m.scale
      (b.tilt z) (b.tilt (b.atTime z t)) = m.χ b z t := by
  have r : (k.warp z.1).g (sidePt b z (b.tilt z)) = b.abscissa z := by
    rw [show sidePt b z (b.tilt z) = slopePt b z from rfl, ← k.bend h]
    exact k.g h
  have c : (k.warp z.1).g (sidePt b z (b.tilt (b.atTime z t))) = b.abscissa (b.atTime z t) := by
    rw [← k.slope_at ht]
    exact k.g ht
  rw [Travel.χ,m.at_slope]
  simp only [kernel, ChirpPair.gap, ChirpPair.sig,r,c]

theorem strip_at (h : b.On z) (ht : b.On (b.atTime z t)) :
    (b.step * b.rate (b.atTime z t)) • k.strip m f z (b.tilt (b.atTime z t)) =
      ((m.density b k.wall (b.atTime z t) : KC) * f (b.air (b.atTime z t))) * m.χ b z t := by
  let u := b.atTime z t
  let y := b.tilt u
  let w := k.warp u.1
  let c := k.chart u.1
  change _ • (kernel (fun y => (k.warp z.1).g (sidePt b z y)) _ _ _ (b.tilt u) *
    ((flare m.child (c.light (w.unbend (sidePt b z y))) *
      flare m.guard (w.limit m.side (sidePt b z y))) *
      f (u.1,c.pos (w.unbend (sidePt b z y))))) = _
  have slope : sidePt b z y = (k.warp u.1).bend (b.addr u) := (k.slope_at ht).symm
  rw [k.kernel_eq m h ht,slope,k.unbend,k.position,k.light,k.limit m ht]
  rw [Algebra.smul_def]
  change (↑(b.step*b.rate u) : KC) *
    (_ * (((↑(flash m.child (k.lamp u)) : KC) * ↑(flash m.guard (b.gate m.forward u))) *
      f (b.air u))) =
      (↑((b.step*b.rate u) * (flash m.child (k.lamp u) * flash m.guard (b.gate m.forward u))) : KC)
        * f (b.air u) * _
  simp only [KC.ofK_mul]
  ring

theorem edge (h : b.On z) (l : Lifts f) :
    m.toMove.onChart (k.rule z.1) (fun y => f (z.1,y)) (b.addr z) =
      m.travel b (fun u => (m.density b k.wall u : KC) * f (b.air u)) z := by
  unfold Move.onChart
  rw [show (k.rule z.1).warp = k.warp z.1 from rfl,k.bend h]
  change integralZ volumeZ (k.strip m f z) = _
  rw [change_dial ((b.tilt_gem.slot_lift h).mono watch_sub)
    (.mul (.const b.step) ((b.rate_gem.slot_lift h).mono watch_sub))
    (fun t v => h.has_tilt (watch_sub v)) (h.increasing.mono watch_sub)
    (k.strip_lifts m l _) (k.strip_support m)]
  exact integralZ_congr (fun t v => k.strip_at m h (h.atTime (watch_sub (dial_set ▸ v))))

omit [Relay.Lens.Theory] [GenericTheory] [ArcTheory] [ElemTheory] [FourierTheory] [Solver] [IntegrationTheory] [TransferTheory] [FilterTheory] in
theorem dark {x : Here} (e : (k.chart x.1).pad x.2 = 0) : k.move m f x = 0 := by
  change (↑(flash m.root ((k.chart x.1).pad _)) : KC) * _ = _
  rw [show flash m.root _ = 0 from not_ne_iff.mp (fun h => flash_ne h e)]
  simp

theorem move_eq [ChartTheory] (l : Lifts f) (h : b.On z) :
    k.move m f (b.air z) = m.trace b k.wall (f ∘ b.air) z := by
  by_cases e : k.lamp z = 0
  · rw [k.dark m ((k.pad h.small).trans e)]
    unfold Travel.trace
    rw [show m.lamp b k.wall z = 0 from not_ne_iff.mp (fun w => flash_ne w e)]
    simp
  rw [← k.light] at e
  have p := lt_of_le_of_ne ((k.legal z.1).chart.light _).1 (Ne.symm e)
  change m.toMove.op _ (fun y => f (z.1,y)) (b.send z.2) = _
  rw [← k.position]
  refine (k.good.vision.move_pos (b := ()) (v := z.1) p m.toMove _).trans ?_
  change flare _ ((k.chart z.1).light _) *
    m.toMove.onChart (k.rule z.1) _ _ = _
  rw [k.light,k.edge m h l]
  rfl
end Tack

end

/-!
## A stage watch criterion for pose probes

Given probes on which the gems, physical port Jacobian and walls
stay temperate we can verify the required wing probes directly.
No access to derivatives of the walls is needed.

-/

open ZoomCalc Luma Split Bow Duhamel
open scoped Matrix

variable [Request] [Design] [Block]

variable {b : Tower} {U U' a : K4} {z z' : Here}  {t s : K}

open Silo Silo.Tabs

open Relay.Lens DSL Stave

variable {S : Scale}

private theorem det_rot (x) : (rot x).det = 1 := by
  simp only [Matrix.det_fin_two,rot,Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
  karith [K.sin_sq_add_cos_sq x]

private theorem ortho (x) : rot x * (rot x)ᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot, Matrix.mul_apply,Fin.sum_univ_two] <;>
    karith [K.sin_sq_add_cos_sq x]

theorem On.pol_low (h : b.On z) : Low 0 (b.polarization z).det := by
  rw [polarization,Matrix.det_mul,det_rot,mul_one]
  rw [Matrix.det_fin_two]
  simp only [root,Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one,mul_zero,sub_zero]
  rw [← mul_div_assoc,inv_mul_cancel₀ h.sqrt_diag.ne_zero,one_div]
  have p : Price 0 (b.plate z).det := (show Price 0 (1.1 : K) by zprice []).of_le
    (by karith [h.det.1]) h.det.2
  zprice [p.sqrt,h.sqrt_det]

theorem On.row_low (h : b.On z) :
    Low 0 ((b.polarization z * (b.polarization z)ᵀ) 0 0) := by
  rw [polarization,Matrix.transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (rot _),
    ortho,Matrix.one_mul]
  simp only [Matrix.mul_apply, Fin.sum_univ_two,Matrix.transpose_apply,root,
    Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
  have p : Price 0 (b.plate z 0 0) := (show Price 0 (1.1 : K) by zprice []).of_le
    (by karith [h.diagonal.1]) h.diagonal.2
  have g : Low 0 ((b.plate z 0 0).sqrt⁻¹ * (b.plate z 0 0).sqrt⁻¹) := by
    zprice [p.sqrt,h.sqrt_diag]
  rintro ⟨q,e,x⟩
  exact g ⟨q,e,x.of_le (mul_self_nonneg _) (le_add_of_nonneg_right (mul_self_nonneg _))⟩

theorem ok_dot_const (h : Fair S) {f : S.I → K4} (x : ∀ i, S.ok (fun j => f j i))
    (v : K4) : S.ok (fun j => f j ⬝ᵥ v) := by
  simp only [dotProduct,Fin.sum_univ_four]
  exact h.add (h.add (h.add (h.mul (x 0) (h.const _)) (h.mul (x 1) (h.const _)))
    (h.mul (x 2) (h.const _))) (h.mul (x 3) (h.const _))

theorem bright_ne (h : Bright t) : t ≠ 0 := by
  obtain ⟨c,p,e⟩ := h
  exact ((show (0 : K) < K.real c by rw [← map_zero K.real]; exact K.real_strictMono p).trans_le e).ne'

theorem bright_shift (h : Bright t) (d : High 0 (s-t)) : Bright s := by
  obtain ⟨c,p,e⟩ := h
  have cp : 0 < K.real c := by rw [← map_zero K.real]; exact K.real_strictMono p
  refine ⟨c/2,by positivity,?_⟩
  rw [map_div₀,map_ofNat]
  have x : High 0 ((s-t)/K.real c) := by zprice [d,cp.ne']
  karith [e,((le_div_iff₀ cp).mp (abs_le.mp (Boat.dust x)).1),cp]

/-- Location of a physical probe on stage. We use the same spectator
at all indices as given by the probe, not just on its test domain.
-/
structure Watch (k : b.Tack) (S : Scale) (v : S.I → Param) (x : S.I → K4) where
  U : S.I → K4
  fair : Fair S
  here (i) : i ∈ S.dom → b.On (v i,U i)
  send (i) : i ∈ S.dom → b.send (U i) = x i
  test {f} : b.Gem f → Temper S (fun i => f (v i,U i))
  port (m n) : Temper S (fun i => b.cfg.J (U i) m n)
  wall : Temper S (fun i => k.wall (v i,U i))
  canvas : Temper S (fun i => k.canvas (v i,U i))

namespace Watch

variable {k : b.Tack} {v : S.I → Param} {x : S.I → K4}
variable (w : Watch k S v x)

abbrev loc (i : S.I) : Here := (v i,w.U i)
def addr (i) := b.addr (w.loc i)
abbrev jac (i) := b.staff (w.loc i)

theorem origin : b.On (w.loc S.o) := w.here _ w.fair.root

theorem staff_low [ArcTheory] {i} (h : i ∈ S.dom) : Low 0 (w.jac i).det :=
  (b.volume_price (w.here i h).small).2

section
variable [ArcTheory] [Relay.Lens.Theory]

theorem pad_eq (i) (h : i ∈ S.dom) : (k.chart (v i)).pad (x i) = k.lamp (w.loc i) := by
  rw [← w.send i h]; exact k.pad (z := w.loc i) (w.here i h).small

end

section
variable [GenericTheory] [ArcTheory] [ElemTheory] [FourierTheory] [Solver] [IntegrationTheory] [TransferTheory] [FilterTheory]

theorem staff (m n) : Temper S (fun i => w.jac i m n) := by
  simp only [jac,b.staff_eq,Matrix.mul_apply]
  exact Temper.sum w.fair fun j _ =>
    (w.port m j).mul w.fair (w.test (b.fore_gem j n))

omit [TransferTheory] [FilterTheory]

theorem lamp : Temper S (fun i => k.lamp (w.loc i)) :=
  (w.test b.glows_gem).mul w.fair w.wall

variable [Relay.Lens.Theory]

-- w does not occur in the conclusion unless included

include w

theorem pad : Temper S (fun i => (k.chart (v i)).pad (x i)) :=
  w.lamp.congr w.fair fun i h => (w.pad_eq i h).symm

variable (lit : Bright ((k.chart (v S.o)).pad (x S.o)))
include lit

theorem bright (i) (h : i ∈ S.dom) : Bright (k.lamp (w.loc i)) := by
  rw [← w.pad_eq i h]; exact bright_shift lit (w.pad.high h)

theorem lighting : Lit S x (fun i => k.chart (v i)) w.addr := by
  intro i h
  change Bright ((k.chart (w.loc i).1).light _) ∧ _
  exact ⟨(k.light (w.loc i)).symm ▸ w.bright lit i h,
    (k.position (w.loc i)).trans (w.send _ h)⟩

end

variable [GenericTheory] [ArcTheory] [ElemTheory] [FourierTheory] [Solver] [IntegrationTheory] [TransferTheory] [FilterTheory]

theorem inv_rate : Temper S (fun i => (b.rate (w.loc i))⁻¹) :=
  (w.test b.rate_gem).inv w.fair w.origin.exact_rate.2

theorem inverts : Inverts S (fun i => k.rule (v i)) w.addr := by
  have ok (d) (j) : S.ok (fun i => ((w.jac i)⁻¹ *ᵥ d) j) :=
    ok_dot_const w.fair
      (fun n => (Temper.inverse w.fair w.staff (w.staff_low w.fair.root) j n).ok) _
  refine ⟨fun i d => seam ((w.jac i)⁻¹ *ᵥ d),?_,fun _ _ => ok _ _,fun _ => ok _ _⟩
  intro i h d
  change seam ((w.jac i)⁻¹ *ᵥ difZ (k.chart (w.loc i).1).pos (b.addr (w.loc i)) d) = _
  rw [k.dif_pos, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (w.staff_low h).ne_zero.isUnit,Matrix.one_mulVec,seam_sew]

variable [Relay.Lens.Theory]

theorem palette : Range S 0 (fun i => k.rule (v i)) w.addr where
  pos h j := by
    have a := ok_dot_const w.fair (fun n => (w.staff j n).ok) (sew h)
    exact w.fair.congr a fun i _ => (congrFun (k.dif_pos (w.loc i) h).symm j)
  inv := w.inverts
  stretch := w.fair.congr w.inv_rate.ok fun _ h => (k.stretch (w.here _ h)).symm
  slope := by
    refine Temper.quiet ((w.test b.tilt_gem).congr w.fair ?_)
    exact fun _ h => (k.slope (w.here _ h)).symm
  g := w.fair.congr (w.test b.abscissa_gem).ok fun _ h => (k.g (w.here _ h)).symm
  gSlope := by
    refine Temper.quiet (((w.test b.charge_gem).div w.fair
      (w.test b.rate_gem) w.origin.exact_rate.2).congr w.fair ?_)
    exact fun _ h => (k.gain (w.here _ h)).symm
  plus := by
    refine Temper.gate ((w.test (b.gate_gem false)).congr w.fair ?_)
    exact fun _ h => (k.plus (w.here _ h)).symm
  minus := by
    refine Temper.gate ((w.test (b.gate_gem true)).congr w.fair ?_)
    exact fun _ h => (k.minus (w.here _ h)).symm

theorem jac_temper (μ m n) :
    Temper S (fun i => (k.wing (v i)).jac μ (w.addr i) m n) :=
  (w.staff m n).congr w.fair fun i _ =>
    congrArg (fun M => M m n) (k.jac (w.loc i) μ).symm

theorem pol_temper (μ m n) :
    Temper S (fun i => (k.wing (v i)).pol μ (w.addr i) m n) :=
  (w.test (b.polarization_gem m n)).congr w.fair fun _ h =>
    congrArg (fun M => M m n) (k.pol (w.here _ h) μ).symm

theorem focus (μ) : Focus S (fun i => k.wing (v i)) w.addr μ where
  jac := by
    refine ⟨fun m n => (w.jac_temper μ m n).ok,
      (Temper.det w.fair (w.jac_temper μ)).firm ?_⟩
    change Low 0 ((k.wing (w.loc S.o).1).jac μ (b.addr _)).det
    rw [k.jac]
    exact w.staff_low w.fair.root
  root := by
    have e (i) : (k.wing (v i)).opt μ (w.addr i) 0 = 1 :=
      congrFun (k.opt (w.loc i) μ) 0
    simp only [e]
    exact (Temper.one w.fair).firm (by zprice [])
  w_ m n := w.fair.congr (w.test (b.cache_gem m n)).ok fun _ h =>
    congrArg (fun M => M m n) (k.weight (w.here _ h) μ).symm
  pol m n := (w.pol_temper μ m n).ok
  relative := by
    have low : Low 0 ((k.wing (w.loc S.o).1).pol μ (b.addr (w.loc S.o))).det := by
      rw [k.pol w.origin μ]
      exact w.origin.pol_low
    refine Temper.little_matrix w.fair fun m n => ?_
    simp only [Matrix.mul_apply]
    refine Temper.sum w.fair fun j _ => ?_
    exact Temper.mul (.const w.fair
      (Temper.inverse w.fair (w.pol_temper μ) low m j).price) w.fair (w.pol_temper μ j n)
  cq := by
    have e (i M) : Wing.pair M ((k.wing (v i)).q (w.addr i).1) = M 0 0 :=
      b.pair_q (v i) (w.addr i).1 _
    simp only [e]
    refine Temper.firm ?_ ?_
    · simp only [Matrix.mul_apply]
      exact Temper.sum w.fair fun j _ => (w.pol_temper μ 0 j).mul w.fair (w.pol_temper μ 0 j)
    · rw [show (k.wing (v S.o)).pol μ (w.addr S.o) = _ from k.pol w.origin μ]
      exact w.origin.row_low

theorem snap (r : Gear) (lit : Bright ((k.chart (v S.o)).pad (x S.o))) :
    Snap S r 0 (fun i => k.wing (v i)) w.addr where
  palette := w.palette
  leg := by
    have q := ((w.test b.tilt_gem).mul w.fair (w.test b.abscissa_gem)).sub w.fair
      ((w.test (b.cache_gem 1 1)).mul w.fair (.const w.fair b.step_price.neg))
    exact w.fair.congr q.ok fun _ h => (k.leg (w.here _ h)).symm
  shine := by
    refine Temper.quiet ((w.test b.shine_gem).congr w.fair ?_)
    exact fun i _ => (k.shine (w.loc i)).symm
  canvas := by
    refine Temper.quiet (((w.test b.cloth_gem).mul w.fair w.canvas).congr w.fair ?_)
    exact fun i _ => (k.canvas_eq (w.loc i)).symm
  hinge := w.fair.congr (w.test b.hinge_gem).ok fun i _ => (k.hinge (w.loc i)).symm
  q m n := w.fair.const (Matrix.single (0 : Fin 2) 0 1 m n)
  p m n := w.fair.const (Matrix.single (1 : Fin 2) 1 (-b.step) m n)
  theta h := by
    refine w.fair.congr (w.fair.const 0) ?_
    intro i _
    dsimp only
    rw [(k.simple _).theta]
    exact (HasDifZ.const 0).difZ.symm
  mesh m n := by simp only [k.mesh]; exact w.fair.const _
  mesh_det := by
    simp only [k.mesh]
    have nz := ((k.legal _).mesh (w.lighting lit _ w.fair.root).1).det_low.ne_zero
    rw [k.mesh] at nz
    obtain ⟨p,e⟩ := exists_exact nz
    exact ⟨p,e,w.fair.little (fun _ _ => by rw [sub_self]; exact High.zero)⟩
  fine h := by simp only [k.dif_fine]; exact w.fair.const _
  u μ h := w.fair.congr
    (ok_dot_const w.fair (fun i => (w.test (b.pole_gem i)).ok) (sew (h.2,0)))
    (fun i _ => (k.dif_u (w.loc i) μ h).symm)
  skew_fst μ j := w.fair.congr (w.fair.const 0) (fun _ _ => by rw [(k.simple _).skew]; rfl)
  skew_snd μ := w.fair.congr (w.fair.const 0) (fun _ _ => by rw [(k.simple _).skew]; rfl)
  unskew_fst μ j := w.fair.congr (w.fair.const 0) (fun _ _ => by rw [(k.simple _).unskew]; rfl)
  unskew_snd μ := w.fair.congr (w.fair.const 0) (fun _ _ => by rw [(k.simple _).unskew]; rfl)
  drift μ := by
    have e (v u) : (k.wing v).drift μ u = 0 := by rw [(k.simple v).drift]; rfl
    simp only [e]
    exact ⟨w.fair.const _,w.fair.little fun _ _ => by rw [sub_self]; exact High.zero⟩
  pose _ := w.focus _

include w in
theorem tempo [ChartTheory] : Tempo S x (fun i => k.wing (v i)) := by
  intro p
  refine ⟨fun j => (w.inv_rate.mul w.fair (w.staff j 3)).congr w.fair ?_,
    w.addr,w.lighting p,fun _ _ => w.jac_temper ..⟩
  intro i h
  have e := k.velocity (bright_ne (w.bright p _ h))
  rw [show b.send (w.loc i).2 = _ from w.send _ h] at e
  exact congrFun e.symm j
end Watch

/-- Criterion generated even when dark: if active somewhere
we have a watch. -/
def Tack.Alert (k : b.Tack) (S : Scale) (v : S.I → Param) (x : S.I → K4) :=
  ∀ i ∈ S.dom, (k.chart (v i)).pad (x i) ≠ 0 → Nonempty (Watch k S v x)

namespace Tack.Alert
variable {k : b.Tack} {v : S.I → Param} {x : S.I → K4}
  (alert : k.Alert S v x) (fair : Fair S)
include alert fair

theorem watch (lit : Bright ((k.chart (v S.o)).pad (x S.o))) :
    Nonempty (Watch k S v x) :=
  alert _ fair.root (bright_ne lit)

variable [Relay.Lens.Theory] [GenericTheory] [ArcTheory] [ElemTheory] [FourierTheory] [Solver] [IntegrationTheory]

theorem pad : Temper S (fun i => (k.chart (v i)).pad (x i)) := by
  by_cases e : Nonempty (Watch k S v x)
  · exact e.some.pad
  exact (Temper.zero fair).congr fair fun i h => Eq.symm (not_ne_iff.mp (fun n => e (alert _ h n)))

variable [TransferTheory] [FilterTheory]

theorem see (r : Gear) (lit : Bright ((k.chart (v S.o)).pad (x S.o))) :
    ∃ addr, Lit S x (fun i => k.chart (v i)) addr ∧
      Snap S r 0 (fun i => k.wing (v i)) addr := by
  obtain ⟨w⟩ := alert.watch fair lit
  exact ⟨_,w.lighting lit,w.snap r lit⟩

theorem tempo [ChartTheory] : Tempo S x (fun i => k.wing (v i)) :=
  fun lit => (alert.watch fair lit).some.tempo lit
end Tack.Alert

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Admiralty.Tower
