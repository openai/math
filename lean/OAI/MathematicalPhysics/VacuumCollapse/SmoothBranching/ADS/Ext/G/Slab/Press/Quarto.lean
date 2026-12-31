module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Press.Recorder
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoPorchTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.FringeSpool

/-!
# Fitting the sheets

For a press request at a working day:
* radial calibration and clearance
* reading sizes in the compact body coordinates
* position of the shutter seat
* collar needed for sampling and controlling the defect
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Press

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix Ultra.Auction

open Bill Ax Cal Ultra Filter Topology MeasureTheory ZoomCalc
open scoped ContDiff Matrix.Norms.Elementwise Matrix
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open Shutter

variable [Zoom]

/-! ## Translating the calibration -/

section

omit [Zoom]

variable {A : Type} [AddCommGroup A]

def hop (a : A) : Col 4 A := vec4 a 0 0 0

@[simp] theorem hop_time (a : A) : hop a 0 = a := rfl

theorem hop_after (a : A) (i : Fin 3) : hop a i.succ = 0 := by fin_cases i <;> rfl

theorem hop_add (a b : A) : hop (a+b) = hop a + hop b := by
  funext i
  cases i using Fin.cases <;> simp [hop_after]

theorem hop_sub (a b : A) : hop (a-b) = hop a - hop b := by
  funext i
  cases i using Fin.cases <;> simp [hop_after]

@[simp] theorem space_hop (a : ℝ) : sp (hop a) = 0 := funext (hop_after _)

@[simp] theorem sp_add_hop (x : X4) (a : ℝ) : sp (x + hop a) = sp x := by
  change sp x + sp (hop a) = _; simp

@[simp] theorem radial_hop (x : X4) (a : ℝ) : srad (x + hop a) = srad x := by simp [srad]

def advance (a : ℝ) (s : Seed ℝ) : Seed ℝ :=
  { s with cloth := fun x => s.cloth (x + hop a) }

theorem Nominal.advance {C η : ℝ} {s : Seed ℝ} {e : ℝ}
    (h : Nominal C η s e) (a : ℝ) : Nominal C η (advance a s) e where
  ticks := h.ticks
  span := h.span
  scale := h.scale
  gap := h.gap
  smooth := ContDiff.comp (f := fun x => x + hop a) h.smooth (by fun_prop)
  air := by
    have e : hop a = tx a 0 := ext4 rfl rfl rfl rfl
    simpa only [Press.advance, e, recenter] using air_recenter h.air a

theorem radial_lip (x y : X4) : |srad x - srad y| ≤ 2 * ‖x-y‖ := by
  have aux (x y : X4) : srad x - srad y ≤ 2 * ‖x-y‖ := by
    have a : srad x ≤ srad (x-y) + srad y := by
      simpa [srad] using! rad_add_le (sp x - sp y) (sp y)
    exact (sub_le_iff_le_add.mpr a).trans ((rad_le _).trans (mul_le_mul
      (by norm_num [Real.sqrt_le_iff]) (norm_sp_le _) (norm_nonneg _) (by norm_num)))
  exact abs_sub_le_iff.mpr ⟨aux x y, norm_sub_rev x y ▸ aux y x⟩

theorem depth_lip (x y : X4) : |depth x - depth y| ≤ 2 * ‖x-y‖ := by
  rw [depth, depth, sub_sub_sub_cancel_left, abs_sub_comm]
  exact radial_lip x y

@[simp] theorem radial_sub_hop (x : X4) (t : ℝ) : srad (x - hop t) = srad x := by
  simpa using (radial_hop (x - hop t) t).symm

end

/-! ## Cursor geometry -/

variable {X : XK} {x : Hy X4} {T : K} {t : Hy ℝ}

theorem read_hop (h : Reads T t) : Reads (hop T) (hop t) := by
  intro i
  cases i using Fin.cases
  · exact h
  simp only [hop_after]; exact .zero

theorem read_radius (h : Reads X x) : Reads (AxK.srad X) (srad x) := by
  unfold AxK.srad srad SmoothBranching.rad
  exact .sqrt (.sum fun i _ => .mul (h i.succ) (h i.succ))

theorem read_depth (h : Reads X x) : Reads (G.z X) (depth x) :=
  .sub (.div .pi_const (.ofNat 2) (by norm_num)) (read_radius h)

structure Address (T : K) (t : Hy ℝ) (X : XK) (x : Hy X4) : Prop where
  base : Reads T t
  reads : Reads X (x + hop t)

namespace Address

variable (a : Address T t X x)
include a

theorem time : Reads (X 0 - T) (x 0) := by simpa using (a.reads 0).sub a.base

theorem radius : Reads (AxK.srad X) (srad x) := by simpa using read_radius a.reads

theorem wall : Reads (G.z X) (depth x) := by simpa [depth] using read_depth a.reads

end Address

theorem marks_radius (h : 0 < AxK.srad X) : Marks X (hop t) AxK.srad srad := by
  simp only [Marks, radial_sub_hop]
  change DrawsAt (fun X => AxK.srad X) _ _
  unfold AxK.srad srad SmoothBranching.rad dotProduct
  refine .sqrt (.sum fun i _ => ?_) (K.sqrt_pos.mp h)
  exact .mul (DrawsAt.id.apply i.succ) (DrawsAt.id.apply i.succ)

theorem marks_factor (h : 0 < AxK.srad X) : Marks X (hop t) omega omegaR :=
  DrawsAt.cos (marks_radius h)

/-! ## Clearances -/

def Room (A B : K) := ¬ Haze 0 B A

namespace Room

variable {A B C : K}

theorem mk (h : A < B) (g : Low 0 (B-A)) : Room A B := fun w => w.elim h.not_ge g

theorem lt (h : Room A B) : A < B := lt_of_not_ge (fun e => h (.inl e))

theorem low (h : Room A B) : Low 0 (B-A) := fun w => h (.inr w)

theorem size (h : Room 0 B) : Low 0 B := by simpa using h.low

theorem post (h : Room A B) (g : Haze 0 B C) : Room A C := fun w => h (g.trans w)

theorem pos (h : 0 < B) (g : Low 0 B) : Room 0 B := mk h (by simpa)

end Room

/-- Day assumptions plus the retreat parameters. -/
structure Run (d : Day) (e e' : K) (r : ℝ) : Prop extends Session d r where
  before : d.ret ≤ e
  room : Room e e'
  last : e' ≤ 1

def middle (e e' : K) : K := (e + e') / 2

variable {d : Day} {e e' : K} {r : ℝ}

namespace Run

variable (s : Run d e e' r)
include s

theorem first : 0 ≤ e := s.ground.mem.1.trans s.before

theorem first_mem : e ∈ Set.Icc (-1) 1 :=
  ⟨(by norm_num : (-1:K) ≤ 0).trans s.first, s.room.lt.le.trans s.last⟩

theorem last_mem : e' ∈ Set.Icc (-1) 1 :=
  ⟨s.first_mem.1.trans s.room.lt.le,s.last⟩

theorem half : Low 0 ((e'-e)/2) := by
  simpa using s.room.low.div (.ofNat 2) (by norm_num)

theorem left : Room e (middle e e') := by
  refine .mk (by unfold middle; linarith only [s.room.lt]) ?_
  rw [middle, show (e + e')/2 - e = (e'-e)/2 by ring]
  exact s.half

theorem right : Room (middle e e') e' := by
  refine .mk (by unfold middle; linarith only [s.room.lt]) ?_
  rw [middle, show e' - (e + e')/2 = (e'-e)/2 by ring]
  exact s.half

theorem m_room : Room 0 d.booth.m :=
  .pos s.good.ticks.m_pos (exact_lane_m s.good.ticks s.good.frugal).low

theorem begin_room : Room 0 (d.booth.laneLow e) :=
  s.m_room.post (.inl (laneLow_mem s.good.ticks s.first_mem).1)

theorem lane {A B : K} (h : Room A B) : Room (d.booth.laneLow A) (d.booth.laneLow B) :=
  .mk (laneLow_lt s.good.ticks h.lt) (low_laneLow_sub s.good.ticks s.good.frugal h.low)

theorem late (h : X ∈ d.booth.Ice e') :
    Room (d.booth.laneLow (middle e e')) (AxK.srad X) :=
  (s.lane s.right).post ((ice_haze s.good.ticks s.good.frugal s.last_mem).mp h).1

theorem early (h : Haze 0 (d.booth.laneLow (middle e e')) (AxK.srad X)) :
    Room (d.booth.laneLow e) (AxK.srad X) := (s.lane s.left).post h

end Run

/-! ## Positions where we control the defect, and a small neighborhood -/

structure Border (d : Day) (e : K) (r : ℝ) (X : XK) : Prop where
  lane : Room (d.booth.laneLow e) (AxK.srad X)
  wall : Haze r 0 (G.z X)

theorem haze_cap {u c : K} {p : ℝ} (h : Haze p 0 u) (hp : 0 < c) (hl : Low p c) :
    -c < u := by
  have b : Haze p (-u) 0 := by simpa using h.neg
  simpa using neg_lt_neg (b.lt hp (by simpa))

namespace Border

variable (b : Border d e r X)
include b

theorem lane_mem (hz : 0 ≤ G.z X) : X ∈ d.booth.Lane e :=
  ⟨b.lane.lt.le, sub_nonneg.mp hz⟩

theorem ice (hz : 0 ≤ G.z X) : X ∈ d.booth.Ice e :=
  lane_subset_ice (b.lane_mem hz)

variable (s : Run d e e' r)
include s

theorem room : Room 0 (AxK.srad X) :=
  s.begin_room.post (.inl b.lane.lt.le)

theorem defect : Price d.k (WAction.B omega d.g X) := by
  rcases le_total 0 (G.z X) with h|h
  · exact s.ein _ (ice_mono s.good.ticks s.before (b.ice h))
  · have hy : Haze (σG/200) 0 (G.z X) :=
      b.wall.mono ((by norm_num : σG/200 ≤ σG).trans s.rate.1)
    have hm : X ∈ Day.hall := abs_le.mpr
      ⟨(haze_cap hy (mon_pos _) (ExactPrice.mon _).low).le,h.trans (mon_pos _).le⟩
    rw [s.vac X hm]; exact .zero

theorem wall_gt : -d.booth.halo < G.z X :=
  haze_cap (b.wall.mono s.positive.le) s.good.ticks.halo_pos
    (exact_lane_halo s.good.ticks s.good.frugal).low

theorem dom : X ∈ d.booth.Dom d.ret := by
  constructor
  · apply le_trans _ b.lane.lt.le
    refine mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right ?_ s.good.ticks.gap_pos.le)) s.good.ticks.m_pos.le
    linarith only [s.ground.mem.2,s.first]
  · have h := b.wall_gt s
    unfold G.z at h
    have h' := mul_nonneg (sub_nonneg.mpr s.ground.mem.2) s.good.ticks.halo_pos.le
    linarith only [h,h']

theorem det [PorchTheory] : Low 0 (d.g X).det :=
  (s.ground.report.metric (b.dom s)).det.low

variable (a : Address T t X x)
include a

theorem radius : 1 ≲[thin] srad x := by
  simpa using a.radius.low_iff.mp (b.room s).size

theorem range : Ev (srad x ∈ Set.Icc 0 4) := by
  have h : -1 < G.z X := lt_of_le_of_lt
    (neg_le_neg (s.good.ticks.halo_le.trans (by norm_num))) (b.wall_gt s)
  filter_upwards [(Reads.one.neg).ev_lt a.wall h] with _ e
  unfold depth at e
  exact ⟨rad_nonneg _, by linarith only [e,Real.pi_le_four]⟩

theorem size : srad x ≲[thin] 1 := by
  have h : Ev (0 ≤ srad x ∧ srad x ≤ 4) := b.range s a
  aprice [h]

theorem factor : Rapid (stepR r) 1 omegaR x := by
  have hv : ‖sp x‖ ≲[thin] 1 := by
    have h : Ev (‖sp x‖ ≤ srad x) := .of_forall (norm_le_rad _)
    aprice [h,b.size s a]
  have g : Lens ⊤ 1 sp x :=
    ((Lens.shift x).space.add (Lens.const hv)).eq (.of_forall fun y => (sub_add_cancel ..).symm)
  exact ((g.radial (b.radius s a)).thenDo
    (.compact (f := Real.cos) isCompact_Icc
      (fun _ _ => .of_contDiff Real.contDiff_cos) (b.range s a))).magnify (by eprice [s.positive])

end Border

theorem radius_change {y : Hy X4} {l : Hy ℝ} (h : ‖x-y‖ ≺[thin] l) :
    srad x - srad y ≺[thin] l := by
  have w : Ev (|srad x - srad y| ≤ 2 * ‖x-y‖) := .of_forall (radial_lip ..)
  aprice [w,h]

theorem wall_change {y : Hy X4} {l : Hy ℝ} (h : ‖x-y‖ ≺[thin] l) :
    depth x - depth y ≺[thin] l := by
  have w : Ev (|depth x - depth y| ≤ 2 * ‖x-y‖) := .of_forall (depth_lip ..)
  aprice [w,h]

namespace Address

variable (a : Address T t X x)
include a

theorem nudge (b : Border d e r X) (hr : 0 ≤ r)
    (v : Hy X4) (hv : ‖v‖ ≺[thin] 1) :
    ∃ Y, Address T t Y (x + stepR r • v) ∧ Border d e r Y := by
  obtain ⟨V,hV⟩ := read_vector hv.bound
  let Y := X + mon r • V
  let y : Hy X4 := x + stepR r • v
  have c : Address T t Y y :=
    ⟨a.base, (a.reads.add ((Reads.mon _).smul hV)).congr (.of_forall (add_right_comm ..))⟩
  have h : ‖x-y‖ ≺[thin] stepR r := by
    simp [y,norm_smul]
    eprice [hv]
  exact ⟨_, c,
    b.lane.post (.inr (((a.radius.sub c.radius).high_iff.mpr (radius_change h)).mono hr)),
    b.wall.trans (.inr ((a.wall.sub c.wall).high_iff.mpr (wall_change h)))⟩

end Address

/-! ## Clearance of the seat and of a later surface point -/

def opening (e e' : K) : Hy ℝ := rep (middle e e')

def gate (d : Day) (e e' : K) : Hy Rim := rim d.raw.toTicks (opening e e')

structure Ready (d : Day) (e e' : K) (r C : ℝ) (m : Machine C)
    : Prop extends Run d e e' r where
  air : Ev (d.raw.air C m.η ∧ d.raw.m ≤ m.η ∧ d.raw.gap ≤ m.η)

namespace Ready

variable {C : ℝ} {m : Machine C} (s : Ready d e e' r C m)
include s

local notation "u" => gate d e e'

theorem nominal : Ev (Nominal C m.η d.raw (opening e e')) := by
  have w : Reads (middle e e') (opening e e') := .rep _
  filter_upwards [s.air,s.good.traces.filed,w.ev_pos (s.first.trans_lt s.left.lt),
    w.ev_lt .one (s.right.lt.trans_le s.last)] with _ a b lo hi
  exact ⟨b.ticks,⟨lo.le,hi.le⟩,a.2.1,a.2.2,a.1,duplex.contDiff.comp b.cloth.smooth⟩

theorem read_m : Reads d.booth.m (u).m := s.good.traces.ticks 0

theorem faculty : Faculty u where
  frame := s.nominal.mono fun a => (m.anchor _ _ a).1
  low := by simpa using s.read_m.low_iff.mp s.m_room.size

theorem angle :
    Reads (d.booth.laneLow (middle e e')) ((u).angle edge) := by
  have g : Reads d.booth.gap d.raw.gap := s.good.traces.ticks 3
  have a : Reads (d.booth.laneLow (middle e e'))
      ((u).m * aperture d.raw.toTicks (opening e e')) :=
    s.read_m.mul (.add (.ofNat 3) (.mul (.add (.ofNat 10) (.rep _)) g))
  exact a.congr (s.faculty.frame.mono fun h => by
    rw [h.edge_angle, gate, edge_radius])

theorem outlet {q y : Hy X4} (seat : Seated u q y) (ht : Reads T t) :
    ∃ X, Address T t X ((u).seat q y) ∧ Border d e r X ∧ 0 ≤ G.z X := by
  obtain ⟨X₀,h₀⟩ := read_vector seat.safe.size
  obtain ⟨X₁,h₁⟩ := read_vector seat.safeAt.size
  let X := X₁ + hop T
  have a : Address T t X ((u).seat q y) := ⟨ht,h₁.add (read_hop ht)⟩
  have pos := a.wall.nonneg seat.safeAt.wall
  have lo : d.booth.laneLow (middle e e') ≤ AxK.srad X₀ := by
    apply s.angle.le (read_radius h₀)
    filter_upwards [seat.frame,seat.desk] with _ f h
    rw [f.radius h]
    exact f.mono.monotoneOn ⟨le_rfl, f.mq.le⟩ (f.zone h) (f.zone h).1
  have diff : High 0 (AxK.srad X - AxK.srad X₀) := by
    apply (a.radius.sub (read_radius h₀)).high_iff.mpr
    simp only [Rim.seat, stepR_zero]
    aprice [seat.pair.back_radius,seat.tiny]
  exact ⟨X,a,⟨s.early (Haze.trans (.inl lo) (.inr (by simpa using diff.neg))),.inl pos⟩,pos⟩

variable (g f : Hy Field4)

local notation "pg" => Page.mk u (stepR r) g f

theorem foundation : Foundation (pg).cell r :=
  ⟨s.faculty,.of_forall (stepR_pos _),⟨.rfl,.rfl⟩,
    show stepR r ≺[thin] 1 by eprice [s.positive]⟩

theorem later_border (hx : X ∈ d.booth.Ice e') (hz : 0 < G.z X) : Border d e r X :=
  ⟨s.early (.inl (s.late hx).lt.le),.inl hz.le⟩

theorem window (a : Address T t X x)
    (hx : X ∈ d.booth.Ice e') (hz : 0 < G.z X) (ht : Ev (|x 0| ≤ 99.1)) :
    Window (pg).cell r x := by
  have b := s.later_border hx hz
  have h := a.radius.sub s.angle
  have tp := a.wall.ev_pos hz
  have safe : Safe x :=
    ⟨norm_from_radius (by aprice [ht]) (b.size s.toRun a),
      b.radius s.toRun a,tp.mono le_of_lt⟩
  obtain ⟨l,hl⟩ := exists_low hz.ne'
  refine ⟨⟨s.foundation g f,safe,tp,h.ev_pos (sub_pos.mpr (s.late hx).lt),?_,ht⟩,
    l,a.wall.low_iff.mp hl⟩
  simpa using! h.low_iff.mp (s.late hx).low

end Ready

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Press
