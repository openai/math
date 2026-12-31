module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Coast
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Position
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Cmd.Pennant
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.RepairTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Admiralty
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Bow.Sails
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KBnd
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Iso.Axial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DScopeSwoop
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Admiralty.Tempest

/-!
# Crossings and tapering at the private edge

* Holding the edge (geometry and regularity).
* Occupation and pair checks in private calibration.
* Pinning rooms for rescue; tender interface also for shimmer.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Cmd

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open scoped KBnd KArith

/-!
# Holding the edge

We coordinate the wall taper for crossings with the glider. This includes
the finite-difference geometry in the meridian, angular control, aperture
compatibility and regularity.
-/

/-!
## How the rays cross the annular tube

Meridian geometry for private disk beams, ADS `tprivate`. The edge is
almost circular and the rays cross it with angle bounded away from
tangential. At the two ends of a beam we want to put the final wall
transition in the last short-chord zone, even though its depth scale can be
far tinier than our error in position. We show that the direction holds
exactly for pairs (also on the edges of a cone used for propagation), and
we get the needed control on pocket angle change.

Here is the main geometric step: an outward displacement, if both points
are in the tube, costs at least a definite fraction of its size in pitch,
and costs at least a definite fraction of the pocket angle change. We use
the position estimates on the glider charts from `tglide`. Then even if
the first point were below the relevant pitch band, an outward displacement
could not end up inside it -- use an intermediate value argument.
-/

section
open Ultra ZoomCalc

open Stage Glide Set ZoomCalc.BigZ
open ZoomCalc.Cart (size)
variable [Zoom]

theorem span [IntegrationTheory] {f f' : K → K} {D} (l : LiftsOn f D)
    (d : ∀ s ∈ D, HasDifZ f s 1 (f' s)) (a b) (g : uIcc a b ⊆ D) :
    ∃ s ∈ uIcc a b, f b - f a = f' s * (b - a) := by
  have z {a b} (o : a < b) (k : Icc a b ⊆ D) :=
    mean_valueZ o (l.mono k) (fun s p => d s (k ⟨p.1.le, p.2.le⟩))
  rcases lt_trichotomy a b with ha|rfl|hb
  · rw [uIcc_of_le ha.le] at g ⊢
    obtain ⟨_, ⟨i, j⟩, e⟩ := z ha g
    exact ⟨_, ⟨i.le, j.le⟩, e⟩
  · exact ⟨_, left_mem_uIcc, by rw [sub_self, sub_self, mul_zero]⟩
  · rw [uIcc_comm, uIcc_of_le hb.le] at g ⊢
    obtain ⟨_, ⟨i, j⟩, e⟩ := z hb g
    exact ⟨_, ⟨i.le, j.le⟩, by karith [e]⟩

/-- Pointing outward with radial component bounded below. -/
structure Outward (z z' : KV 2) (L : K) : Prop where
  room : size z ≤ 20
  room' : size z' ≤ 20
  nonneg : 0 ≤ L
  rise : 0.335 * L ≤ z 0 * (z' 0 - z 0) + z 1 * (z' 1 - z 1)
  gap : size (z' - z) ≤ 1.01 * L

variable {z z' : KV 2} {L : K}

/-! ## Edge estimates -/

theorem abs_mul_le {a b x y : K} (ha : |a| ≤ x) (hb : |b| ≤ y) :
    |a*b| ≤ x*y := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

namespace Outward

/-- Reduction to radial and tangential components at the first sighting. -/
theorem radial {L c s dx dy dp dt : K}
    (hl : 0 ≤ L)
    (hc : |c| ≤ 1) (hs : |s| ≤ 1) (n : s^2 + c^2 = 1)
    (h : 0.3349 * L ≤ c*dx + s*dy)
    (x : |dx| ≤ 1.01 * L)
    (y : |dy| ≤ 1.01 * L)
    (u : |dx + c*dp - -s*dt| ≤ 0.00001*|dp| + 0.0251*|dt|)
    (v : |dy + s*dp - c*dt| ≤ 0.00001*|dp| + 0.0251*|dt|) :
    0.2 * L ≤ -dp ∧ |dt| ≤ 10 * -dp := by
  let e := 0.00001*|dp| + 0.0251*|dt|
  change _ ≤ e at u v
  have p : 0.3349 * L ≤ -dp + 2*e := by
    karith [h, n * dp, abs_le.mp (abs_mul_le hc u), abs_le.mp (abs_mul_le hs v)]
  have mp : |c*dp - -s*dt| ≤ e + 1.01*L := by
    rw [abs_le]; constructor <;> karith [abs_le.mp u, abs_le.mp x]
  have mt : |s*dp - c*dt| ≤ e + 1.01*L := by
    rw [abs_le]; constructor <;> karith [abs_le.mp v, abs_le.mp y]
  have lp : |dp| ≤ 2*e + 2.02*L := by
    rw [abs_le]; constructor <;>
      karith [n * dp, abs_le.mp (abs_mul_le hc mp), abs_le.mp (abs_mul_le hs mt)]
  have lt : |dt| ≤ 2*e + 2.02*L := by
    rw [abs_le]; constructor <;>
      karith [n * dt, abs_le.mp (abs_mul_le hs mp), abs_le.mp (abs_mul_le hc mt)]
  dsimp only [e] at p lp lt
  constructor <;> karith [p, hl, lp, lt]

theorem gap' [GenericTheory] (o : Outward z z' L) (i) :
    |z' i - z i| ≤ 1.01 * L :=
  (abs_apply_le_size (z' - z) i).trans o.gap

theorem rise' [GenericTheory] (o : Outward z z' L) {t : K}
    (near : ∀ i, |z i - circle t i| ≤ 0.00001) :
    0.3349 * L ≤ t.cos * (z' 0 - z 0) + t.sin * (z' 1 - z 1) := by
  change _ ≤ circle t 0 * _ + circle t 1 * _
  karith [o.nonneg, o.rise, abs_le.mp (abs_mul_le (near 0) (o.gap' 0)),
    abs_le.mp (abs_mul_le (near 1) (o.gap' 1))]

theorem norm {t : K} (near : ∀ i, |z i - circle t i| ≤ 0.00001) :
    |z 0 ^ 2 + z 1 ^ 2 - 1| ≤ 0.0000401 := by
  have est {x y : K} (hy : |y| ≤ 1) (e : |x-y| ≤ 0.00001) :
      |x^2 - y^2| ≤ 0.00002005 := by
    rw [sq_sub_sq]
    kbnd [hy, e]
  have a := abs_le.mp (est (y := t.cos) (by kbnd []) (near 0))
  have b := abs_le.mp (est (y := t.sin) (by kbnd []) (near 1))
  rw [abs_le]
  constructor <;> karith [a, b, t.sin_sq_add_cos_sq]

theorem short (o : Outward z z' L) {t t' : K}
    (near : ∀ i, |z i - circle t i| ≤ 0.00001)
    (near' : ∀ i, |z' i - circle t' i| ≤ 0.00001) :
    L ≤ 0.00012 := by
  karith [abs_le.mp (norm near), abs_le.mp (norm near'), o.rise,
    sq_nonneg (z' 0 - z 0), sq_nonneg (z' 1 - z 1)]

end Outward

/-! ## Readings -/

/-- Interpolation in the dimensionless meridian. -/
def point (z z' : KV 2) (t : K) := z + t • (z' - z)

namespace Outward
open scoped KArith.Vector
variable [GenericTheory] {t : K}

theorem size_point (o : Outward z z' L) (ht : t ∈ Icc 0 1) :
    size (point z z' t) ≤ 20 := by
  rw [show point z z' t = (1-t) • z + t • z' by unfold point; kmodule K]
  apply (Cart.size_add_le ..).trans
  rw [Cart.size_smul, Cart.size_smul, abs_of_nonneg (sub_nonneg.mpr ht.2),
    abs_of_nonneg ht.1]
  karith [o.room * ht.2, o.room' * ht.1]

theorem split (o : Outward z z' L) (ht : t ∈ Icc 0 1) :
    Outward z (point z z' t) (t * L) ∧
    Outward (point z z' t) z' ((1-t) * L) := by
  have nn := sub_nonneg.mpr ht.2
  obtain u := o.size_point ht
  constructor
  · refine ⟨o.room, u, mul_nonneg ht.1 o.nonneg, ?_, ?_⟩
    · simp only [point, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      karith [o.rise * ht.1]
    · rw [point, add_sub_cancel_left, Cart.size_smul, abs_of_nonneg ht.1]
      karith [o.gap * ht.1]
  · refine ⟨u, o.room', mul_nonneg nn o.nonneg, ?_, ?_⟩
    · simp only [point, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      karith [o.rise * ht.2,
        sq_nonneg (z' 0 - z 0) * ht.1 * ht.2, sq_nonneg (z' 1 - z 1) * ht.1 * ht.2]
    · rw [show z' - point z z' t = (1-t) • (z' - z) by unfold point; kmodule K,
          Cart.size_smul, abs_of_nonneg nn]
      karith [o.gap * ht.2]

end Outward

section
variable [Request] [Design] [Block] [Ridge] [Loop]

@[expose] public section

/-- Disk layout hypotheses. -/
structure Rim (b : Belt) (a : Ann K) : Prop where
  pos : a.toSpine.Position b
  belt : ∃ w, b.Regular w
  ann : ∃ w, a.Regular w
  lane : b.lane ≠ .main

end

/-- Depth at a meridian point. -/
def depth (b : Belt) (a : Ann K) (z) := a.level (b.send 0 0 z)

/-- Sighting in the tube, meridian point `z`. -/
structure Fix (b : Belt) (a : Ann K) (z : KV 2) (p t : K) : Prop where
  wide : a.Wide p
  pose : a.pose b p t = z

variable {b : Belt} {a : Ann K} {p t p' t' : K}

namespace Rim
variable (h : Rim b a)
include h

theorem orient : a.orient = 1 := h.pos.orient.trans (ite_eq_right h.lane)
theorem unit : a.a = 1 := h.pos.depth.trans (ite_eq_right h.lane)
theorem level (x) : a.level x = a.pitch x - a.pdag := by
  rw [Ann.level, Ann.x, h.unit, one_mul]

theorem chart (g : Fix b a z p t) (u v) :
    a.chart (vec4 u v p t) = b.send u v z := by
  rw [h.pos.chart g.wide]
  change b.send u v (a.pose b p t) = _
  rw [g.pose]

theorem depth_fix (g : Fix b a z p t) :
    depth b a z = p - a.pdag := by
  obtain ⟨_, r⟩ := h.ann
  rw [depth, h.level, ← h.chart g, r.pitch_chart g.wide]
  rfl

theorem depth_send (z u v) :
    a.level (b.send u v z) = depth b a z := by
  obtain ⟨_, r⟩ := h.ann
  obtain ⟨_, s⟩ := h.belt
  have e := s.send_shift u v 0 0 z
  rw [zero_add, zero_add] at e
  rw [depth, h.level, h.level, e, r.pitch_rot, r.pitch_time]

theorem near [GenericTheory] (g : Fix b a z p t) (i) :
    |z i - circle t i| ≤ 0.00001 := by
  rw [← g.pose]
  exact (abs_apply_le_size _ i).trans (h.pos.pose _ g.wide)

theorem pose_find {q : KV 4} (g : q ∈ a.toSpine.band) :
    b.find (a.chart q) = a.pose b (q 2) (q 3) ∧
      a.chart q ∈ Belt.room := by
  obtain ⟨_, s⟩ := h.belt
  have r : size (a.pose b (q 2) (q 3)) ≤ 20 :=
    (s.box_small (h.pos.box _ g)).le.trans (by karith)
  rw [h.pos.chart g]
  exact ⟨s.find_send _ _ r, s.send_mem _ _ r⟩

theorem fix_of {q : KV 4} (g : q ∈ a.toSpine.band)
    (e : a.chart q = b.send 0 0 z) (r : size z ≤ 20) :
    Fix b a z (q 2) (q 3) := by
  obtain ⟨_, s⟩ := h.belt
  refine ⟨g, ?_⟩
  rw [← (h.pose_find g).1, e, s.find_send _ _ r]

/-! ## Finite differences of the annular position -/

variable [ArcTheory]

theorem pose_reg {I : Set K} {p t : K → K} (lp : Lifts p) (lt : Lifts t)
    (dp : ∀ x, HolAt p x) (dt : ∀ x, HolAt t x)
    (g : ∀ x ∈ I, a.Wide (p x)) :
    LiftsOn (fun x => a.pose b (p x) (t x)) I ∧
      ∀ x ∈ I, HolAt (fun y => a.pose b (p y) (t y)) x := by
  obtain ⟨_, r⟩ := h.ann
  obtain ⟨_, s⟩ := h.belt
  let q := fun x => vec4 0 0 (p x) (t x)
  have lq : Lifts q := by
    apply LiftsOn.pi
    intro j; fin_cases j
    · exact .const _
    · exact .const _
    · exact lp
    · exact lt
  have dq (x) : HolAt q x := by
    rw [holAt_pi_iff]
    intro j; fin_cases j
    · exact .const _
    · exact .const _
    · exact dp x
    · exact dt x
  have ok : MapsTo q I a.toSpine.band := fun x hx => g x hx
  have ok' : MapsTo (fun x => a.chart (q x)) I Belt.room :=
    fun _ hx => (h.pose_find (ok hx)).2
  refine ⟨s.find_rate.lifts.comp (r.chart_reg.lifts.comp (lq.mono (subset_univ _)) ok) ok', ?_⟩
  intro x hx
  have c : HolAt a.chart (q x) := ⟨_, r.chart_reg.hol _ (ok hx)⟩
  have d : HolAt b.find (a.chart (q x)) := ⟨_, s.find_rate.hol _ (ok' hx)⟩
  exact (d.comp c).comp (dq x)

variable [GenericTheory] [IntegrationTheory]

theorem pitch_step (g : a.Wide p) (g' : a.Wide p') (t : K) (i) :
    |a.pose b p' t i - a.pose b p t i + circle t i * (p' - p)| ≤
      0.00001 * |p' - p| := by
  have ok (x) (hx : x ∈ uIcc p p') : a.Wide x := by
    rw [Spine.Wide, abs_sub_lt_iff] at *
    rcases mem_uIcc.mp hx with ⟨l, r⟩ | ⟨l, r⟩ <;> constructor <;> karith [l, r, g, g']
  obtain ⟨l, d⟩ := h.pose_reg .id (.const t) (fun _ => .id) (fun _ => .const _) ok
  obtain ⟨x, hx, e⟩ := span (l.apply i)
    (f' := fun x => a.poseP b x t i)
    (fun x hx => ((d x hx).hasDifZ 1).apply i) p p' (fun _ h => h)
  have m := h.pos.poseP t (ok _ hx)
  rw [h.orient, one_smul] at m
  rw [e, ← add_mul]
  exact abs_mul_le ((abs_apply_le_size _ i).trans m) le_rfl

theorem angle_step (g : a.Wide p) (small : |t' - t| ≤ 0.025) (i) :
    |a.pose b p t' i - a.pose b p t i - Glide.tangent t i * (t' - t)| ≤
      0.0251 * |t' - t| := by
  obtain ⟨l, d⟩ := h.pose_reg (.const p) .id (fun _ => .const _) (fun _ => .id)
    (fun _ (_ : _ ∈ uIcc t t') => g)
  obtain ⟨x, hx, e⟩ := span (l.apply i)
    (f' := fun x => a.poseT b p x i)
    (fun x hx => ((d x hx).hasDifZ 1).apply i) t t' (fun _ h => h)
  have m : |a.poseT b p x i - Glide.tangent x i| ≤ 0.00001 :=
    (abs_apply_le_size _ i).trans (h.pos.poseT x g)
  have n : |Glide.tangent x i - Glide.tangent t i| ≤ |x-t| := by
    fin_cases i
    · change |-x.sin - -t.sin| ≤ _
      rw [← neg_sub', abs_neg]
      exact K.abs_sin_sub_sin_le ..
    · exact K.abs_cos_sub_cos_le ..
  have d : |x-t| ≤ 0.025 := by
    rw [abs_le]
    rcases mem_uIcc.mp hx with ⟨l, r⟩ | ⟨l, r⟩ <;> constructor <;>
      karith [l, r, abs_le.mp small]
  rw [e, ← sub_mul]
  refine abs_mul_le ?_ le_rfl
  exact (abs_sub_le _ (Glide.tangent x i) _).trans (by karith [m, n, d])

theorem pair (o : Outward z z' L)
    (g : Fix b a z p t) (g' : Fix b a z' p' t')
    (small : |t' - t| ≤ 0.025) :
    0.2 * L ≤ depth b a z - depth b a z' ∧
    |t' - t| ≤ 10 * (depth b a z - depth b a z') := by
  have e (i) :
      |z' i - z i + circle t i * (p' - p) - Glide.tangent t i * (t' - t)| ≤
        0.00001 * |p' - p| + 0.0251 * |t' - t| := by
    have u := h.pitch_step g.wide g'.wide t i
    have v := h.angle_step g'.wide small i
    rw [← g.pose, ← g'.pose, abs_le]
    constructor <;> karith [abs_le.mp u, abs_le.mp v]
  rw [h.depth_fix g, h.depth_fix g', sub_sub_sub_cancel_right, ← neg_sub]
  exact Outward.radial o.nonneg (by kbnd []) (by kbnd []) t.sin_sq_add_cos_sq
    (o.rise' (h.near g)) (o.gap' 0) (o.gap' 1) (e 0) (e 1)

theorem pair_of_mem (o : Outward z z' L)
    (m : b.send 0 0 z ∈ a.toSpine.tube)
    (m' : b.send 0 0 z' ∈ a.toSpine.tube) :
    0.2 * L ≤ depth b a z - depth b a z' ∧
    ∃ p t p' t', Fix b a z p t ∧ Fix b a z' p' t' ∧
      |t' - t| ≤ 10 * (depth b a z - depth b a z') := by
  obtain ⟨_, r⟩ := h.ann
  obtain ⟨_, s⟩ := h.belt
  obtain ⟨q, w, e⟩ := r.onto m
  have g := h.fix_of w e o.room
  have tiny : L ≤ 0.00012 := by
    obtain ⟨_, u, f⟩ := r.onto m'
    exact o.short (h.near g) (h.near (h.fix_of u f o.room'))
  have close (i) :
      |b.send 0 0 z' i - a.chart q i| ≤ 0.00025 * a.len := by
    rw [h.pos.len, e]
    have f := s.send_lip 0 0 0 0 o.room' o.room
    rw [sub_self, abs_zero, max_self] at f
    exact (abs_apply_le_size _ i).trans (f.trans
      (by karith [s.len_pos, s.len_pos * o.gap, s.len_pos * tiny]))
  obtain ⟨q', w', e', d⟩ := r.branch_near _ w m' close (by karith [r.len.pos])
  have g' := h.fix_of w' e' o.room'
  have small := (d 3).trans (show _ ≤ 0.025 from (div_le_iff₀ r.len.pos).mpr (by karith))
  have k := h.pair o g g' small
  exact ⟨k.1, _, _, _, _, g, g', k.2⟩

end Rim

namespace Rim
variable (h : Rim b a)
include h

theorem quiet_pos : 0 < a.quiet :=
  let ⟨_, r⟩ := h.ann
  r.quiet.pos

theorem tube (g : depth b a z ∈ Icc (-(2*a.quiet)) (2*a.quiet)) :
    b.send 0 0 z ∈ a.toSpine.tube := by
  obtain ⟨_, r⟩ := h.ann
  rw [depth, h.level] at g
  show |a.pitch (b.send 0 0 z) - a.p₀| < a.wide
  rw [abs_lt]
  constructor <;> karith [g.1, g.2, r.near_small, r.quiet_small, r.quiet.pos, abs_le.mp r.pdag]

variable [GenericTheory] [IntegrationTheory]

theorem intermediate (o : Outward z z' L)
    {m} (k : m ∈ uIcc (depth b a z) (depth b a z')) :
    ∃ y i j, depth b a y = m ∧ Outward z y i ∧ Outward y z' j := by
  let q := fun t => vec4 0 0 (point z z' t 0) (point z z' t 1)
  have pq (t) : bot2 (q t) = point z z' t := by funext i; fin_cases i <;> rfl
  have ql : LiftsOn q (uIcc 0 1) := by
    have p : LiftsOn (point z z') (uIcc 0 1) :=
      (.add (.const _) (.smul .id (.const _)))
    apply LiftsOn.pi
    intro i; fin_cases i
    · exact .const _
    · exact .const _
    · exact p.apply 0
    · exact p.apply 1
  have d : LiftsOn (fun x => depth b a (point z z' x)) (uIcc 0 1) := by
    obtain ⟨_, k⟩ := h.ann
    obtain ⟨_, s⟩ := h.belt
    have send := s.send_rate.lifts.comp ql (by
      rw [uIcc_of_le zero_le_one]; intro t ht
      show size (bot2 (q t)) ≤ 20
      rw [pq]; exact o.size_point ht)
    apply ((k.pitch_lifts.comp send (mapsTo_univ ..)).sub (.const a.pdag)).congr
    intro x _
    change a.pitch (b.send4 (q x)) - _ = depth b a _
    rw [depth, h.level, Belt.send4, pq]
    rfl
  obtain ⟨t, ht, e⟩ := intermediate_valueZ d (y := m) (by
    simp only [point, zero_smul, add_zero, one_smul, add_sub_cancel]
    exact k)
  rw [uIcc_of_le zero_le_one] at ht
  exact ⟨_, _, _, e, o.split ht⟩

variable [ArcTheory]

theorem block (o : Outward z z' L) {u v}
    (lo : -(2*a.quiet) ≤ u) (hi : v ≤ 2*a.quiet)
    (d : u < v) (f : depth b a z ≤ u) (g : v ≤ depth b a z') : False := by
  obtain ⟨_, _, _, rfl, _, o'⟩ := h.intermediate o (mem_uIcc.mpr (.inl ⟨f, d.le.trans g⟩))
  obtain ⟨_, _, _, rfl, k, _⟩ := h.intermediate o' (mem_uIcc.mpr (.inl ⟨d.le, g⟩))
  have e := (h.pair_of_mem k (h.tube ⟨lo, d.le.trans hi⟩)
    (h.tube ⟨lo.trans d.le, hi⟩)).1
  karith [d, e, k.nonneg]

/-- Transversal drop and angular control near the disk edge. -/
theorem ebb (o : Outward z z' L)
    (low : depth b a z ≤ a.quiet) (high : -a.quiet ≤ depth b a z') :
    0.2 * L ≤ depth b a z - depth b a z' ∧
    ∃ p t p' t', Fix b a z p t ∧ Fix b a z' p' t' ∧
      |t' - t| ≤ 10 * (depth b a z - depth b a z') := by
  have pos := h.quiet_pos
  apply h.pair_of_mem o
  · apply h.tube
    refine ⟨le_of_not_gt (fun e => ?_), by karith [low, pos]⟩
    exact h.block o le_rfl (by karith [pos]) (by karith [pos]) e.le high
  · apply h.tube
    refine ⟨by karith [pos, high], le_of_not_gt (fun e => ?_)⟩
    exact h.block o (by karith [pos]) le_rfl (by karith [pos]) low e.le

omit [ArcTheory]
section
omit h [IntegrationTheory] [Request] [Design] [Block] [Ridge] [Loop]

omit [GenericTheory] in
lemma length_sq (z : KV 2) :
    length2 z ^ 2 = z 0 ^ 2 + z 1 ^ 2 ∧ 0 ≤ length2 z := by
  rw [length2, dotProduct, Fin.sum_univ_two, ← pow_two, ← pow_two]
  exact ⟨K.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)), K.sqrt_nonneg _⟩

lemma box (z : KV 2) : size z ≤ length2 z := by
  apply size_vector_le (length_sq z).2
  intro i
  refine abs_le_of_sq_le_sq ?_ (length_sq z).2
  rw [(length_sq z).1]
  fin_cases i
  · exact le_add_of_nonneg_right (sq_nonneg _)
  · exact le_add_of_nonneg_left (sq_nonneg _)

omit [GenericTheory] in
lemma grows (o : Outward z z' L) : length2 z ≤ length2 z' := by
  refine le_of_sq_le_sq ?_ (length_sq z').2
  karith [o.nonneg, o.rise, (length_sq z).1, (length_sq z').1,
    sq_nonneg (z 0-z' 0), sq_nonneg (z 1-z' 1)]

end

omit [IntegrationTheory] [GenericTheory] in
lemma exterior {x} (hx : -a.quiet ≤ a.level x) :
    length2 (b.find x) < 1.1 ∧ ∃ t z, b.send t z (b.find x) = x := by
  obtain ⟨_, r⟩ := h.ann
  have large : -(1.25 * a.wide) ≤ a.orient * (a.pitch x - a.p₀) := by
    rw [h.orient]
    rw [h.level] at hx
    karith [hx, abs_le.mp r.pdag, r.near_small, r.quiet_small, r.quiet.pos]
  exact ⟨(h.pos.exterior large).1, (h.pos.exterior large).2.1⟩

omit [IntegrationTheory] [GenericTheory] in
lemma inner (size : size z ≤ 20) (hz : -a.quiet ≤ depth b a z) : length2 z < 1.1 := by
  obtain ⟨_, s⟩ := h.belt
  simpa only [s.find_send 0 0 size] using (h.exterior hz).1

lemma pool (hz : -a.quiet ≤ depth b a z) (hi : length2 z < 1.1) : length2 z ≤ 1.04 := by
  apply le_of_not_gt
  intro large
  have double : length2 (z + z) = 2 * length2 z := by
    apply (sq_eq_sq₀ (length_sq _).2 (mul_nonneg (by karith) (length_sq _).2)).mp
    rw [mul_pow, (length_sq _).1, (length_sq _).1]
    simp only [Pi.add_apply]
    karith
  have o : Outward z (z + z) (length2 z) := {
    room := by karith [box z, hi]
    room' := by karith [box (z+z), hi, double]
    nonneg := (length_sq z).2
    rise := by simp only [Pi.add_apply]; karith [(length_sq z).1, large, large * (length_sq z).2]
    gap := by rw [add_sub_cancel_right]; karith [box z, large]
  }
  have far : depth b a (z+z) ≤ -a.quiet := by
    apply le_of_not_gt
    intro g
    karith [h.inner o.room' g.le, double, large]
  obtain ⟨y, _, _, e, o₁, o₂⟩ := h.intermediate o (mem_uIcc.mpr (.inr ⟨far, hz⟩))
  have m : b.send 0 0 y ∈ a.toSpine.tube :=
    h.tube ⟨by karith [e, h.quiet_pos], by karith [e, h.quiet_pos]⟩
  have s : size y ≤ 4 := by karith [box y, grows o₂, double, hi]
  karith [large, grows o₁, abs_le.mp (h.pos.radius s m)]

/-- If not far below the edge, we are within radius 1.04
in the meridian. -/
public theorem reach {x} (hx : -a.quiet ≤ a.level x) :
    ∃ t z p, length2 p ≤ 1.04 ∧ b.send t z p = x := by
  obtain ⟨k, _, _, e⟩ := h.exterior hx
  exact ⟨_, _, _, h.pool (by rwa [← h.depth_send _ _ _, e]) k, e⟩

omit [IntegrationTheory] in
public theorem radius {x} (hx : -0.01*a.quiet ≤ a.level x) : AxK.srad x ≤ 4 := by
  obtain ⟨k, t, z, e⟩ := h.exterior (x := x) (by karith [h.quiet_pos, hx])
  obtain ⟨_, s⟩ := h.belt
  have r := (s.send_near t z ((box _).trans (k.le.trans (by karith)))).1
  rw [e] at r
  karith [le_trans (le_abs_self _) r]

end Rim
end

/-! ## Port in the meridian -/

open Bow

@[expose] public section

/-- The working portion of the port from beam geometry uses these
belt coordinates with its own rotated choice of meridian axes. -/
def Inlet [Request] [Design] [Block] [Ridge] [Loop] (a : Ann K) (c : Setup K) : Prop :=
  ∃ d : Seat, Rim d.belt a ∧ ∀ U, mer U ≤ 3 → c.port U = d.map U

/-- Prescription for motion. If we go forward along the ray,
we must start not far to the left of zero; likewise in reverse. -/
def Go (s t : K) : Prop :=
  (-0.01 ≤ s ∧ s ≤ t) ∨ (t ≤ s ∧ s ≤ 0.01)

/-- Estimate used to keep rays on one side of a moving cutoff. -/
structure Drop (a : Ann K) (x y : KV 4) (d : K) : Prop where
  gap : |d| ≤ 10 * (a.level x - a.level y)
  sight : ∃ q q', a.Wide (q 2) ∧ a.chart q = x ∧ a.Wide (q' 2) ∧ a.chart q' = y ∧
    |a.a * q' 3 - a.a * q 3| ≤ 10 * (a.level x - a.level y)

end

public theorem Drop.mono {a : Ann K} {x y : KV 4} {d} (h : Drop a x y d) :
    a.level y ≤ a.level x := by karith [h.gap, abs_nonneg d]

namespace Inlet

variable {U V : Space K}

variable [Request] [Design] (d : Seat)

open scoped Matrix

lemma dot (U V : Space K) :
    d.mer U 0 * d.mer V 0 + d.mer U 1 * d.mer V 1 = U 2 * V 2 + U 3 * V 3 := by
  have : d.mer U ⬝ᵥ d.mer V = bot2 U ⬝ᵥ bot2 V := by
    rw [Seat.mer, Seat.mer, dotProduct_comm, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, d.axis.transpose_mul, Matrix.one_mulVec,
      dotProduct_comm]
  rw [dotProduct, dotProduct, Fin.sum_univ_two, Fin.sum_univ_two] at this
  exact this

theorem outward [GenericTheory] (hu : mer U ≤ 3) (hv : mer V ≤ 3)
    (y : |U 3| ≤ 0.83)
    (k : 0.345 ≤ |U 2|) (o : U 2 ∈ uIcc 0 (V 2))
    (f : |U 3 - V 3| ≤ |U 2 - V 2| / 100) :
    Outward (d.mer U) (d.mer V) |U 2 - V 2| := by
  have e : 0.345 * |U 2 - V 2| ≤ U 2 * (V 2 - U 2) := by
    rcases mem_uIcc.mp o with ⟨l, r⟩ | ⟨l, r⟩
    · rw [abs_of_nonneg l] at k
      rw [abs_of_nonpos (sub_nonpos.mpr r)]
      karith [k * r]
    · rw [abs_of_nonpos r] at k
      rw [abs_of_nonneg (sub_nonneg.mpr l)]
      karith [k * l]
  have d' := abs_le.mp (abs_mul_le y f)
  have un := abs_nonneg (U 2 - V 2)
  refine ⟨(d.size_mer _).trans (hu.trans (by karith)),
    (d.size_mer _).trans (hv.trans (by karith)), un, ?_, ?_⟩
  · karith [dot d U V, dot d U U, e, d', un]
  · refine (Rim.box _).trans (le_of_sq_le_sq ?_ (by karith [un]))
    rw [(Rim.length_sq _).1]
    have sq := sq_le_sq.mpr (f.trans (le_abs_self _))
    simp only [Pi.sub_apply]
    karith [dot d U V, dot d V V, dot d U U, sq, sq_abs (U 2 - V 2), sq_nonneg (U 2 - V 2)]

variable [Block] [Ridge] [Loop]
variable {a : Ann K} {c : Setup K} (h : Inlet a c)
include h

public theorem quiet : 0 < a.quiet :=
  let ⟨_, r, _⟩ := h
  r.quiet_pos

theorem core (low : mer U ≤ 0.9) : a.quiet < a.level (c.port U) := by
  obtain ⟨n, r, d⟩ := h
  obtain ⟨_, k⟩ := r.ann
  have cent := r.pos.center (n.time U) (n.az U) ((n.mer_length U).le.trans low)
  rw [r.orient] at cent
  rw [d U (by kbnd [low]), Seat.map, r.level]
  karith [cent, abs_le.mp k.pdag, k.near_small, k.quiet_small, k.quiet.pos]

theorem tip (y : |U 3| ≤ 0.83) (low : a.level (c.port U) ≤ a.quiet) :
    0.345 ≤ |U 2| := by
  apply le_of_not_gt
  intro l
  exact low.not_gt (h.core (by unfold mer; kbnd [l, y]))

variable [GenericTheory]

/-- In the part of the port used by lines, a lower depth bound keeps
the position within a controlled radius. -/
theorem inside (hu : mer U ≤ 3)
    (high : -a.quiet ≤ a.level (c.port U)) : mer U < 1.1 := by
  obtain ⟨n, r, d⟩ := h
  rw [d U hu, Seat.map, r.depth_send] at high
  rw [← n.mer_length]
  exact r.inner ((n.size_mer _).trans (hu.trans (by karith))) high

variable [ArcTheory] [IntegrationTheory]

theorem fall (hu : mer U ≤ 3) (hv : mer V ≤ 3) (y : |U 3| ≤ 0.83)
    (o : U 2 ∈ uIcc 0 (V 2))
    (d : |U 3 - V 3| ≤ |U 2 - V 2| / 100)
    (low : a.level (c.port U) ≤ a.quiet)
    (high : -a.quiet ≤ a.level (c.port V))
    {f} (small : |f| ≤ 2 * |U 2 - V 2|) :
    Drop a (c.port U) (c.port V) f := by
  have w := h.tip y low
  obtain ⟨n, r, s⟩ := h
  rw [s U hu, Seat.map, r.depth_send] at low
  rw [s V hv, Seat.map, r.depth_send] at high
  rw [s U hu, s V hv, Seat.map, Seat.map]
  obtain ⟨g, _, t, _, t', c, c', k⟩ := r.ebb (outward n hu hv y w o d) low high
  constructor
  · rw [r.depth_send, r.depth_send]
    karith [g, small]
  · refine ⟨_, _, c.wide, r.chart c _ _, c'.wide, r.chart c' _ _, ?_⟩
    rw [r.depth_send, r.depth_send, r.unit, one_mul, one_mul]
    exact k

theorem leads (m : Leads U V)
    (low : a.level (c.port U) ≤ a.quiet)
    (high : -a.quiet ≤ a.level (c.port V)) :
    a.level (c.port V) ≤ a.level (c.port U) :=
  let ⟨u, v, y, _, o, d, _⟩ := m
  (h.fall u v (y.trans (by karith)) o d low high (f := 0)
    (by rw [abs_zero]; karith [abs_nonneg (U 2 - V 2)])).mono

end Inlet

open Stave
namespace Travel
variable {w : ℝ} {ε : K} {c : Setup K} {g : Sky → Load K} {r : Gear}
  (h : Travel w ε c g r)
include h

def grade : Grade := ⟨ε, h.cold.1, h.tiny⟩

variable [Keel]

theorem path_ok : ReadyPath w h.grade c g :=
  ⟨h.warm, h.guarantees.warm, h.guarantees.works,
   h.cut.trans (K.real_strictMono.monotone cutoff_good.2.1)⟩

variable [ArcTheory] [GenericTheory] [IntegrationTheory] {v : Sky}

theorem horiz {p} (u : c.mount.Line p) (v) :
    0.99 * |p 3| ≤ |(c.path (g v)).trail p 2| ∧ |(c.path (g v)).trail p 2| ≤ 1.01 * |p 3| := by
  simpa only [show launch p 2 = 0 from rfl, sub_zero] using (h.path_ok.depart v u).x

theorem transverse {p} (u : c.mount.Line p) (v) : |(c.path (g v)).trail p 3| ≤ 0.83 := by
  have y := (h.path_ok.depart v u).y
  rw [show launch p 3 = p 2 from rfl] at y
  kbnd [y, h.path_ok.tune.band_abs u.1 ⟨by karith, by karith, by karith⟩, u.2]

variable [Request] [Design] [Block] [Ridge] [Loop]

/-- Edge crossing, in terms of line geometry. With `p` viewed as the
point used at `q` in a primitive, `q` can be even closer to the edge,
and the angular motion is controlled by the difference in depths. -/
theorem drop {a : Ann K} (i : Inlet a c) {p q}
    (u : c.mount.Line p) (w : c.mount.Line q) (ruling : setTime q (p 3) = p)
    (go : Go (p 3) (q 3)) :
    let x := (c.path (g v)).trail
    a.level (c.port (x p)) ≤ a.quiet →
    -a.quiet ≤ a.level (c.port (x q)) →
    Drop a (c.port (x p)) (c.port (x q)) (q 3 - p 3) := by
  intro x low high
  have y := h.transverse u v
  have large : 0.1 ≤ |p 3| := by karith [i.tip y low, (h.horiz u v).2]
  have k : p 3 ∈ uIcc 0 (q 3) := by
    rcases go with ⟨l, r⟩ | ⟨l, r⟩
    · refine mem_uIcc.mpr (.inl ⟨le_of_not_gt (fun e => ?_), r⟩)
      karith [l, large, abs_of_nonpos e.le]
    · refine mem_uIcc.mpr (.inr ⟨l, le_of_not_gt (fun e => ?_)⟩)
      karith [r, large, abs_of_nonneg e.le]
  have s := h.path_ok.secant v w k
  rw [ruling] at s
  change Separate (x p) (x q) _ at s
  have t := h.path_ok.depart v u
  have o : x p 2 ∈ uIcc 0 (x q 2) := by
    rcases mem_uIcc.mp k with ⟨l, r⟩ | ⟨l, r⟩
    · exact mem_uIcc.mpr (.inl ⟨t.order.1 l, s.order.2 (sub_nonpos.mpr r)⟩)
    · exact mem_uIcc.mpr (.inr ⟨s.order.1 (sub_nonneg.mpr l), t.order.2 r⟩)
  refine i.fall ((h.ray u v).bound.trans (by karith)) ((h.ray w v).bound.trans (by karith))
    y o ?_ low high ?_
  · karith [s.y, s.x.1, abs_nonneg (p 3 - q 3)]
  · karith [s.x.1, abs_nonneg (p 3 - q 3), abs_sub_comm (q 3) (p 3)]

end Travel

end

/-!
## Putting the pen through the disk wall

In ADS `tprivate` the final layer C taper is inside the footprint
of H short chords. For private birth we also use a continuation
without this taper. Here we implement such tapers using scalar
shutters multiplying the regular apertures, with `wax` interpolating.
As wax increases, we apply the taper to canvas before light; wherever
the canvas shutter can still transmit, the light shutter is fully open.

This part is generic in the disk data (`Inlet`). Here `H` is in depth
units.
-/

section
open Ultra ZoomCalc

open Glide Stage Bow Set Silo.Warden
variable [Zoom]

@[expose] public section

def shutter (H i j l r wax x : K) :=
  1 - ramp ops i j wax * (1 - ramp ops l r (x / H))

abbrev front (H : K) := shutter H 0.2 0.4 0.4 0.5
abbrev back (H : K) := shutter H 0.5 0.7 0.2 0.3

/-- The wall specification. -/
structure Film (a : Ann K) (H : K) (c : Setup K) (d : Load K) (wax : K) : Prop where
  canvas (U) : d.wall U = front H wax (a.level (c.port U))
  light (U) : d.wallLight U = back H wax (a.level (c.port U))

/-- Choose off, sliding or on. -/
def Slider (wax : Sky → K) : Prop :=
  (∃ k, wax = fun _ => k) ∨ wax = fun v => v 2

end

variable {H wax x : K}

namespace shutter
public section

variable {i j l r : K}

theorem mem : shutter H i j l r wax x ∈ Icc 0 1 := by
  unfold shutter
  kbnd [Shade.ramp_range i j wax, Shade.ramp_range l r (x/H)]

theorem off (h : i < j) (hw : wax ≤ i) :
    shutter H i j l r wax x = 1 := by
  rw [shutter, Shade.ramp_left h hw, zero_mul, sub_zero]

theorem clear (P : 0 < H) (h : l < r) (hx : r * H ≤ x) :
    shutter H i j l r wax x = 1 := by
  rw [shutter, Shade.ramp_right h ((le_div_iff₀ P).mpr hx), sub_self, mul_zero, sub_zero]

theorem open_of_ne (P : 0 < H) (g : i < j) (h : l < r)
    (hw : j ≤ wax) (v : shutter H i j l r wax x ≠ 0) :
    l * H < x := by
  apply lt_of_not_ge
  intro hx
  apply v
  rw [shutter, Shade.ramp_right g hw, Shade.ramp_left h ((div_le_iff₀ P).mpr hx), sub_zero, mul_one, sub_self]

theorem minimum (P : 0 < H) (h : l < r) {x'} (hx : x ≤ l * H) :
    shutter H i j l r wax x ≤ shutter H i j l r wax x' := by
  rw [shutter, Shade.ramp_left h ((div_le_iff₀ P).mpr (by karith [hx])), shutter]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (Shade.ramp_range _ _ _).1 _) (Shade.ramp_range _ _ _).1) _

theorem mono (P : 0 < H) (h : l < r) :
    Monotone (shutter H i j l r wax) :=
  fun _ _ e => sub_le_sub_left
    (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (Shade.ramp_mono h (div_le_div_of_nonneg_right e P.le)) _) (Shade.ramp_range _ _ _).1) _

theorem front_off : front H 0 x = 1 := off (by karith) (by karith)
theorem front_clear (P : 0 < H) (hx : 0.5 * H ≤ x) : front H wax x = 1 :=
  clear P (by karith) hx

theorem back_level (P : 0 < H) (v : back H 1 x ≠ 0) : 0.2 * H ≤ x :=
  (open_of_ne P (by karith) (by karith) (by karith) v).le

theorem light (P : 0 < H) (v : 0 < front H wax x) : back H wax x = 1 := by
  rcases le_total wax 0.5 with hw|hw
  · exact off (by karith) hw
  · have k := open_of_ne P (by karith) (by karith) (by karith [hw]) v.ne'
    exact clear P (by karith) (by karith [P, k])

end
end shutter

variable {a : Ann K} {c : Setup K} {d : Load K} {w : ℝ} {D : Set K}

section
variable [Request] [Design] [Block] [Ridge] [Loop]

/-- Geometry of the shutter in its setting. -/
public structure Pier (a : Ann K) (H : K) (c : Setup K) : Prop where
  inlet : Inlet a c
  pos : 0 < H
  room : 10 * H ≤ a.quiet

public theorem Pier.wall [ArcTheory] [IntegrationTheory] [GenericTheory]
    (s : Pier a H c) (p : Port w D c) (g : Film a H c d wax) : Wall D d where
  wall U := by rw [g.canvas]; exact shutter.mem
  wallLight U := by rw [g.light]; exact shutter.mem
  light := by intro U; rw [g.canvas, g.light]; exact shutter.light s.pos
  plateau h := by
    rw [g.canvas]
    exact shutter.front_clear s.pos (by
      have k := s.inlet.core (h.trans (by karith))
      karith [k, s.pos, s.room])
  decay {U V} h := by
    rw [g.canvas, g.canvas]
    rcases le_total a.quiet (a.level (c.port U)) with i|i
    · exact shutter.mem.2.trans_eq
        (shutter.front_clear s.pos (by karith [i, s.room, s.pos])).symm
    rcases le_total (a.level (c.port V)) (-a.quiet) with j|j
    · exact shutter.minimum s.pos (by karith) (by karith [j, s.room, s.pos])
    exact shutter.mono s.pos (by karith) (s.inlet.leads h i j)
  wall_deck h U := by rw [g.canvas, g.canvas, p.deck h]
  light_deck h U := by rw [g.light, g.light, p.deck h]

end

/-! ## Width of a wall

Pitch in the wall is a clipped function, not required smooth globally.
On the depth range needed, `RepairTheory.ramp` already yields a smooth
composition. Then we compose with the port.
-/

local notation "Plane" => Sky × Space K

@[expose] public def Steady (c : Setup K) : Prop :=
  ∀ ⦃u v : KV 4⦄ ⦃r : ℝ⦄, 0 ≤ r → High r (u-v) → High r (c.port u - c.port v)

theorem port_comp {u b : ℝ}
    (p : UniformZ b c.port) (cp : Steady c)
    {f : KV 4 → K} (k : UniformZ u f) (nn : 0 ≤ u) (hb : u ≤ b) :
    UniformZ b (fun y : Plane => f (c.port y.2)) where
  lifts := k.lifts.comp (p.lifts.comp (.snd .id) (mapsTo_univ ..)) (mapsTo_univ ..)
  hol x := by
    have move : MapsTo Prod.snd (disc b x) (disc b x.2) :=
      fun _ hy => mem_disc.mpr (mem_disc.mp hy).snd
    exact (k.hol _).comp ((p.hol _).comp (.snd .id) move)
      (fun _ hy => mem_disc.mpr (cp nn ((mem_disc.mp hy).snd.mono hb)))

theorem width_slider [ElemTheory] {m : Sky → K} (s : Slider m)
    {i j : K} (k : Price 0 (j-i)⁻¹) {b : ℝ} (hb : 0 ≤ b) :
    UniformZ b (fun y : Plane => ramp ops i j (m y.1)) := by
  rcases s with ⟨_, rfl⟩|rfl
  · exact ⟨.const _, fun _ => .const _⟩
  let g := fun y : Plane => (y.1 2 - i) * (j-i)⁻¹
  simp only [ramp, ops, div_eq_mul_inv]
  refine ⟨?_, ?_⟩
  · exact .smoothTransition (.mul (.sub ((LiftsOn.id.fst).apply 2) (.const _)) (.const _))
  · intro x
    have u : Hol g (disc b x) :=
      .mul (.sub ((Hol.id.fst).apply 2) (.const _)) (.const _)
    apply (hol_smoothTransition (g x)).comp u
    intro y hy
    rw [mem_disc]
    unfold g
    rw [← sub_mul, sub_sub_sub_cancel_right]
    exact ((((mem_disc.mp hy).fst.apply 2).mul_price k).mono (by rwa [add_zero]))

/-- Width requested of a shutter. When fully off, no width is charged. -/
@[expose] public def Charged (a : Ann K) (H : K) (m : Sky → K) (b : ℝ) : Prop :=
  (∀ v, m v = 0) ∨
    (∃ s r, a.Regular s ∧ 0 ≤ r ∧ Price (-r) H⁻¹ ∧ 2*s + r ≤ b)

variable [Request] [Design] [Block] [Ridge] [Loop]

namespace Pier

theorem unit (s : Pier a H c) : a.a = 1 :=
  let ⟨_, h, _⟩ := s.inlet
  h.unit

variable [RepairTheory] (s : Pier a H c) {b : ℝ}
include s

theorem width_position (p : UniformZ b c.port) (cp : Steady c)
    {l t : K} (hl : |l| ≤ 1) (ht : |t| ≤ 1) (k : Price 0 (t-l)⁻¹)
    {v r : ℝ} (ann : a.Regular v) (nr : 0 ≤ r) (ps : Price (-r) H⁻¹)
    (bill : 2*v + r ≤ b) :
    UniformZ b (fun y : Plane => ramp ops l t (a.level (c.port y.2) / H)) := by
  have hw {x : K} (hx : |x| ≤ 1) : |x * H| ≤ a.a * a.wide / 2 := by
    rw [s.unit, abs_mul, abs_of_pos s.pos]
    karith [s.room, s.pos, ann.quiet_small, ann.near_small, s.pos * hx]
  have inv : Price (-r) ((t-l)*H)⁻¹ := by
    rw [mul_inv_rev]
    simpa only [add_zero] using ps.mul k
  have k := RepairTheory.ramp ann (hw hl)
    (by rw [sub_mul, add_sub_cancel]; exact hw ht) nr inv
  convert port_comp p cp k (by karith [ann.width, nr]) bill using 1
  funext y
  rw [ramp, div_sub' s.pos.ne', div_div, mul_comm H l, mul_comm H (t-l)]
  rfl

variable [ElemTheory]
variable (p : UniformZ b c.port) (cp : Steady c)
  {m : Sky → K} (move : Slider m) (ch : Charged a H m b) (nn : 0 ≤ b)
include p cp move ch nn

theorem shutter_width {i j l r : K} (ij : i < j) (hi : 0 ≤ i)
    (hl : |l| ≤ 1) (hr : |r| ≤ 1) (k : Price 0 (j-i)⁻¹) (t : Price 0 (r-l)⁻¹) :
    UniformZ b (fun y : Plane => shutter H i j l r (m y.1) (a.level (c.port y.2))) := by
  rcases ch with off | ⟨_, _, ann, nr, ps, bill⟩
  · simp_rw [off, shutter.off ij hi]
    exact ⟨.const _, fun _ => .const _⟩
  · have x := width_slider move k nn
    have y := s.width_position p cp hl hr t ann nr ps bill
    exact ⟨.sub (.const _) (x.lifts.mul (.sub (.const _) y.lifts)),
      fun z => .sub (.const _) ((x.hol z).mul (.sub (.const _) (y.hol z)))⟩

public theorem widths {g : Sky → Load K} (film : ∀ v, Film a H c (g v) (m v)) :
    UniformZ b (fun y : Plane => (g y.1).wall y.2) ∧
    UniformZ b (fun y : Plane => (g y.1).wallLight y.2) := by
  simp_rw [fun v => (film v).canvas, fun v => (film v).light]
  have k {x : K} (e : |x| ≤ 10) : Price 0 x :=
    (Price.ofNat 10).of_abs_le (e.trans (le_abs_self _))
  constructor <;>
    exact s.shutter_width p cp move ch nn (by kbnd []) (by kbnd []) (by kbnd []) (by kbnd [])
      (k (by kbnd [])) (k (by kbnd []))

end Pier
end

/-! ## Physical wings at the wall -/

section
open Ultra ZoomCalc
open DSL Stave Glide Stage Bow Relay

variable [Zoom] {a : Ann K} {H : K}

/-- Physical passage near the wall, at one setting of the slider. -/
public structure Anchorage (a : Ann K) (H wax : K) (w : Wing K) : Prop where
  water {x y} : D.Geo.Swoop w x y → a.level x ≤ a.quiet → -a.quiet ≤ a.level y → ∃ d, Drop a x y d
  canvas {p} : 0 < w.shine p.1 → 0 < w.canvas p →
    (0.5 * H ≤ a.level (w.chart.pos p) ∨ (wax = 0 ∧ -a.quiet ≤ a.level (w.chart.pos p))) →
      w.canvas p = 1

variable {c : Setup K} {wax : K}

/-- Canvas with walling is dominated by canvas without it.
No assumption that two shots use the same metric needed. -/
public theorem Film.le {d d' : Load K}
    (f : Film a H c d wax) (k : Film a H c d' 0) (p) :
    (wing c d).canvas p ≤ (wing c d').canvas p := by
  change c.canvas ops d (c.path d) _ ≤ c.canvas ops d' (c.path d') _
  rw [Setup.canvas, Setup.canvas, f.canvas, k.canvas, shutter.front_off]
  exact mul_le_mul_of_nonneg_left shutter.mem.2
    (Shade.mul (Shade.awake c) (Shade.canvas ..)).1

theorem Film.lamp {d : Load K}
    (f : Film a H c d 1) (ph : 0 < H) {x} (hx : D.Geo.Lamp (wing c d) x) :
    0.2 * H ≤ a.level x := by
  obtain ⟨_, p, rfl⟩ := hx
  change 0 < c.light ops d (c.path d) _ at p
  rw [Setup.light, f.light] at p
  exact shutter.back_level ph (right_ne_zero_of_mul p.ne')

namespace Travel

variable [Keel] {w : ℝ} {ε : K} {g : Sky → Load K} {r : Gear}
  (h : Travel w ε c g r) {v : Sky}
include h
local notation "b" => wing c (g v)

theorem lamp {x} (hp : 0 < (b).chart.pad x) : D.Geo.Lamp b x :=
  let ⟨_, k⟩ := h.fits
  Bow.Commission.representative ⟨h.path_ok, k⟩ hp

omit [Keel] in
lemma narrow : 0.1 * c.mount.ℓ ≤ 0.01 := by karith [h.ready.radius]

variable [ArcTheory] [GenericTheory] [IntegrationTheory]
variable [Request] [Design] [Block] [Ridge] [Loop]

public theorem way (i : Inlet a c) (p : Space K) (t : K)
    (hn : c.mount.Band 0.52 1.65 0.77 (p 2)) (hp : |p 3| ≤ 1.5) (ht : |t| ≤ 1.5)
    (move : (p 3 ≤ t ∧ t ≤ 0.1 * c.mount.ℓ) ∨ (t ≤ p 3 ∧ -(0.1 * c.mount.ℓ) ≤ t)) :
    let x := a.level ((b).chart.pos (c.out p))
    let y := a.level ((b).chart.pos (c.out (Function.update p 3 t)))
    0 ≤ x → y ≤ 0.01 * a.quiet → |p 3 - t| ≤ 10 * (y - x) := by
  rw [show Function.update p 3 t = setTime p t by funext j; fin_cases j <;> rfl]
  have on : c.mount.Line p := ⟨h.path_ok.tune.band_mono hn
    ⟨by karith, by karith, by karith⟩, by karith [hp]⟩
  have go : Go t (p 3) := move.elim (fun k => .inr ⟨k.1, k.2.trans h.narrow⟩)
    (fun k => .inl ⟨(neg_le_neg h.narrow).trans k.2, k.1⟩)
  simp only [show (b).chart.pos = fun u => c.port ((c.path (g v)).trail (c.into u)) from rfl, h.into]
  intro high low
  exact (h.drop i (p := setTime p t) ⟨on.1, show |t| ≤ _ by karith [ht]⟩ on rfl go
    (by karith [low, i.quiet]) (by karith [high, i.quiet])).gap

theorem canvas_short (i : Inlet a c)
    {p} (cp : 0 < (b).canvas p) (deep : -a.quiet ≤ a.level ((b).chart.pos p)) :
    |c.into p 3| ≤ 1.3 := by
  have on := h.line (zero_lt_one.trans_eq ((h.valid.quality.meets v).aperture.light cp).symm)
  have e := (mer_box (i.inside (h.path_ok.diam v on) deep).le).1
  karith [(h.horiz on v).1, e]

variable [Lens.Theory]

theorem water (i : Inlet a c)
    {x y} (u : D.Geo.Swoop b x y) (low : a.level x ≤ a.quiet) (high : -a.quiet ≤ a.level y) :
    ∃ d, Drop a x y d := by
  obtain ⟨l, s, t, p, q, rfl, rfl, w⟩ := u
  rw [(h.formulas p).plus, (h.formulas p).minus] at w
  refine ⟨_, h.drop i (h.line p) (h.line q) ?_ ?_ low high⟩
  · rw [into_s]
    exact (into_set c (l, t) s).symm
  rw [into_s, into_s]
  have diag {x} (hx : 0 < c.mount.gate ops x) : x ≤ 0.01 :=
    (Shade.ramp_end h.path_ok.tune.gate_gap hx).trans h.narrow
  rcases w with ⟨d, u⟩ | ⟨d, u⟩
  · exact .inl ⟨neg_le.mp (diag u), div_le_div_of_nonneg_right d h.warm.len_pos.le⟩
  · exact .inr ⟨div_le_div_of_nonneg_right d h.warm.len_pos.le, diag u⟩

public theorem anchorage (i : Pier a H c) (f : Film a H c (g v) wax) :
    Anchorage a H wax b where
  water := h.water i.inlet
  canvas {p} sh cp deep := by
    let x := a.level ((b).chart.pos p)
    have dp : -a.quiet ≤ x ∧ front H wax x = 1 := by
      rcases deep with d|⟨rfl, d⟩
      · change _ ≤ x at d
        exact ⟨by karith [i.room, i.pos, d], shutter.front_clear i.pos d⟩
      · exact ⟨d, shutter.front_off⟩
    change 0 < c.awakeVal * c.mount.shine ops (p.1 2 / c.len) at sh
    rw [← into_y, Mount.shine] at sh
    have t := h.path_ok.tune
    have k := Shade.band_wide t.length.1 ⟨by karith, by karith, by karith⟩ (Shade.right sh (Shade.awake c))
    change c.canvas ops (g v) (c.path (g v)) (c.into p) = _
    have e := Shade.awake_one (Shade.left sh (Shade.awake c))
    rw [Setup.canvas, f.canvas, e, one_mul]
    change _ * front H wax x = _
    rw [dp.2, mul_one, Mount.canvas]
    exact Shade.full t.length.1 ⟨⟨by karith, by karith, by karith⟩, by karith⟩
      ⟨t.band_mono k ⟨by karith, by karith, by karith⟩, h.canvas_short i.inlet cp dp.1⟩

public theorem coast [Forecast] {j : Hall K} {s : Slip} (i : Pier j.ann s.dial.Hdiam c)
    (f : Film j.ann s.dial.Hdiam c (g v) 1) :
    Coast j s b where
  hit := h.hit _
  pad hp := f.lamp i.pos (h.lamp hp)
  level := f.lamp i.pos
  danger sh cp ne := le_of_not_gt fun d => ne ((h.anchorage i f).canvas sh cp (.inl d.le))
  water {x y} u low := by
    change j.ann.level y ≤ _ at low
    obtain ⟨_, t⟩ := h.water i.inlet u (by karith [low, i.room, i.pos])
      (by karith [f.lamp i.pos u.lamp_stop, i.room, i.pos])
    obtain ⟨_, _, k, v, k', v', p⟩ := t.sight
    exact ⟨t.mono, _, _, ⟨_, k', v', rfl⟩, ⟨_, k, v, rfl⟩, p⟩

end Travel

open Rotate

variable {r : ℝ}

public theorem level (reg : a.Regular r) (t z x) :
    a.level ((Iso.az t z).pos x) = a.level x := by
  rw [Ann.level, Iso.pos_az_eq, reg.pitch_time, reg.pitch_rot]
  rfl

theorem sight (reg : a.Regular r) (t z) {x y} (g : D.Geo.Sight a x y) :
    D.Geo.Sight a ((Iso.az t z).symm.pos x) y := by
  rw [Iso.symm_az, Iso.pos_az_eq]
  obtain ⟨q, w, rfl, rfl⟩ := g
  refine ⟨_, ?_, reg.chart_slide w _ _, ?_⟩
  · exact (show slide (-t) (-z) q 2 = q 2 from add_zero _).symm ▸ w
  · exact congrArg (a.a * ·) (add_zero _)

/-- Change of observer. -/
public theorem coast_spin [Request] [Design] [Forecast]
    {h : Hall K} {s : Slip} {w : Wing K} (t z) (reg : h.ann.Regular r) (f : Coast h s w) :
    Coast h s (Breeze.wing (Iso.az t z) w) := by
  let i := Iso.az t z
  have move (x) : h.level (i.symm.pos x) = h.level x := by
    dsimp only [i]; rw [Iso.symm_az]; exact level reg ..
  constructor
  · intro u a; rw [Breeze.wing_hit, f.hit]; rfl
  · intro x p; exact (f.pad p).trans_eq (level reg ..)
  · rintro _ ⟨_, p, rfl⟩
    exact (f.level ⟨_, p, rfl⟩).trans_eq (move _).symm
  · intro a u p ne
    exact (move _).le.trans (f.danger u p ne)
  · intro x y g
    obtain ⟨l, m, n, p, q, rfl, rfl, d⟩ := g
    simp only [show (Breeze.wing (Iso.az t z) w).chart.pos = fun x => i.symm.pos (w.chart.pos x) from rfl,
      move]
    intro low
    obtain ⟨e, _, _, u, v, b⟩ := f.water ⟨l, m, n, p, q, rfl, rfl, d⟩ low
    exact ⟨e, _, _, sight reg t z u, sight reg t z v, b⟩

end

/-! ## Hitting the core marks

When the flotilla uses a pencil to cover a point, that wing
really is at full illumination (provided we haven't taped up
that point).
-/

section
open ZoomCalc Glide Bow

variable [Request] [Design] [Forecast] [Block] [Ridge] [Loop] [Net] [Zoom]

public theorem spotted {f : Flotilla} {a e v x} (h : f.Rigged a e)
    (hit : f.Hits a e v x) (on : (f.cfg a e).awake = true)
    {g : Load K} (eq : g.g = f.g v)
    (clear : ∀ U, (f.cfg a e).port U = x → g.wall U = 1) :
    let b := (f.cfg a e).shot g
    ∃ α, b.chart.pos α = x ∧ b.shine α.1 = 1 ∧ b.canvas α = 1 := by
  let c := f.cfg a e
  have path : c.path g = c.path (f.load a e v) := by
    unfold Setup.path Setup.metric
    rw [eq, h.field]
  obtain ⟨q, m, k⟩ := hit
  have loc : c.port ((c.path g).trail (c.into (c.out q))) = x := by rw [path]; exact k
  have inv : c.into (c.out q) = q :=
    have u i := inv_mul_cancel_left₀ h.warm.len_pos.ne' (q i)
    funext (four (u _) (u _) (u _) (u _))
  have aw : c.awakeVal = 1 := ite_eq_left on
  have hl : 0 < c.mount.ℓ := h.warm.bounds.ready.pos.trans_le h.warm.bounds.ready.small
  have band {i o r : K} (hi : 0.4 ≤ i) (ho : o ≤ 2.1) (hr : 0.64 ≤ r) :
      c.mount.Band i o r (q 2) := by
    have hy : c.mount.Band 0.4 2.1 0.64 (q 2) := m.1
    unfold Mount.Band at *
    split
    · next k => rw [ite_eq_left k] at hy; karith [hy, hi*hl]
    · next k => rw [ite_eq_right k] at hy; exact ⟨by karith [hy.1, ho*hl], hy.2.trans hr⟩
  refine ⟨c.out q, loc, ?_, ?_⟩
  · change c.awakeVal * c.mount.shine ops ((c.out q).1 2 / c.len) = _
    rw [aw, one_mul, ← into_y, inv]
    unfold Mount.shine
    exact Shade.band_full hl ⟨by karith, by karith, by karith⟩ (band (by karith) (by karith) (by karith))
  · change c.canvas ops g (c.path g) (c.into (c.out q)) = _
    rw [Setup.canvas, aw, one_mul, clear _ loc, mul_one, inv]
    unfold Mount.canvas
    exact Shade.full hl ⟨⟨by karith, by karith, by karith⟩, by karith⟩
      ⟨band (by karith) (by karith) (by karith), m.2.trans (by karith)⟩

end

/-!
# Private-birth pens

At private birth we first extend the crossings through a quiet lip,
using this to apply rescue. Then we retract them, interpolating
between this configuration and the usual one. We check pair criteria
for this process.
-/

/-!
## Rescue room

At private birth we first use the crossing pens extending well out,
without wall taper. We show room criteria for rescue there, including
the ability to put sharp-profile pins at standard levels within
the quiet band.
-/

section
open Ultra ZoomCalc

open Stage Glide Fill Fill.Birth Silo Stage.Scenario

variable [Request] [Design] [Forecast] [Block] [Bell] [AlmanacTables]
  [Script] [Ridge] [Loop]
variable [Desk] [Desk.Compact] [Scenario]

variable [Aperture] [Vista]

/-- Can pin a sharp rescue zone with a monotone level cutoff. -/
public structure PocketPin (j : Center) (l : Lamp) (a b : ℝ) (pin : K4 → K) : Prop where
  range (x) : pin x ∈ Set.Icc 0 1
  mono {x y} : ann.level x ≤ ann.level y → pin x ≤ pin y
  left {x} : ann.level x ≤ K.real a * ann.quiet → pin x = 0
  right {x} : K.real b * ann.quiet ≤ ann.level x → pin x = 1
  sharp : (site j l).Sharp (fun _ => pin)
  period (i) : Ward.Lattice (site j l).mz i → ∀ x, pin (i.pos x) = pin x

variable [Cap] [Echo] {j : Center} {l : Lamp} {R : KMat 2 2}
variable [AxK.Theory] [Loop.Layout] [FourierTheory] [Warden.RepairTheory]
variable (h : Home j) (g : Chalice j l R)
include h g

open Bow in
public theorem pin {a b : ℝ} (ha : -1 ≤ a) (ab : a < b) (hb : b ≤ 1) :
    ∃ f, PocketPin j l a b f := by
  let u := K.real a * ann.quiet
  let v := K.real b * ann.quiet
  have uv : u < v := mul_lt_mul_of_pos_right (K.real_strictMono ab) h.quiet_pos
  have vl : v ≤ ann.quiet :=
    (mul_le_mul_of_nonneg_right (K.real_strictMono.monotone hb) h.quiet_pos.le).trans_eq
      (by rw [map_one, one_mul])
  refine ⟨fun x => ramp ops u v (ann.level x),
    fun _ => Shade.ramp_range ..,
    fun e => Shade.ramp_mono uv e,
    fun e => Shade.ramp_left uv e,
    fun e => Shade.ramp_right uv e, ?_, ?_⟩
  · have lo : -ann.quiet ≤ u :=
      (by rw [map_neg, map_one, neg_one_mul] : -ann.quiet = K.real (-1) * ann.quiet).trans_le
        (mul_le_mul_of_nonneg_right (K.real_strictMono.monotone ha) h.quiet_pos.le)
    have inv : Price (-s 475) (v-u)⁻¹ := by
      rw [show v-u = K.real (b-a) * ann.quiet by rw [map_sub, sub_mul]]
      simpa only [zero_add] using
        ((ExactPrice.real (sub_pos.mpr ab).ne').mul h.quiet_exact).inv.price
    have r := h.echoed.regular
    have k : ann.quiet ≤ ann.a * ann.wide / 2 := by
      rw [h.ann_a]; karith [r.quiet_small, r.near_small, h.quiet_pos]
    have w := Warden.RepairTheory.ramp r ((abs_le.mpr ⟨lo, uv.le.trans vl⟩).trans k)
      (by rw [add_sub_cancel]; exact (abs_le.mpr ⟨lo.trans uv.le, vl⟩).trans k)
      (by eprice []) inv
    apply g.level h (f := ramp ops u v) _ 1 (fun _ hx => Shade.ramp_right uv (vl.trans hx))
    exact ⟨w.lifts, fun x => (w.hol x).mono (disc_anti (by eprice []))⟩
  · rintro _ ⟨_, _, rfl, _⟩ x
    rw [h.level_az]

/-- Tender extends the crossings to sharp-profile pinned rooms. -/
public theorem shelter [Forecast.Ready] {ι : Type} {w : ι → Sky → Wing K}
    {H : K}
    (t : ∀ i v, Anchorage ann H 0 (w i v))
    (p : ∀ i v, ∃ r, (w i v).Aperture r) :
    (site j l).Sheltered w room where
  wide _ := h.wide_room _
  covers i v {_} ht := by
    intro b a hx sh can
    have d := g.depth (g.room_inside ht.2 hx)
    exact (le_of_lt (by karith) : (0.9:K) ≤ 1).trans_eq ((t i v).canvas
      ((show 0 < (0.95:K) by karith).trans_le sh) (by karith [can])
      (.inr ⟨rfl, by karith [d, h.quiet_pos]⟩)).symm
  cushion {u v} nn lt hi := by
    let a := -0.01 * v
    obtain ⟨b, ab, b'⟩ := exists_between (show a < -0.01 * u by unfold a; karith [lt])
    have al : -1 ≤ a := by unfold a; karith [hi]
    have bh : b ≤ 1 := by karith [b', nn]
    obtain ⟨f, k⟩ := pin h g al ab bh
    have left {x} (hx : f x ≠ 0) : K.real a * ann.quiet ≤ ann.level x :=
      le_of_not_gt fun e => hx (k.left e.le)
    refine ⟨f, k.range, k.sharp, k.period, fun _ hx => k.right (hx _ b'),
      fun _ hn _ d => le_trans (mul_le_mul_of_nonneg_right (K.real_strictMono d).le h.quiet_pos.le)
        (left hn), ?_⟩
    intro i z c q sh cv hx s move
    obtain ⟨_, ctl⟩ := p i z
    let y := c.chart.pos (q.1, s)
    rcases le_total ann.quiet (ann.level y) with hi|low
    · refine (k.range _).2.trans_eq (k.right (le_trans ?_ hi)).symm
      exact (mul_le_mul_of_nonneg_right (K.real_strictMono.monotone bh) h.quiet_pos.le).trans_eq
        (by rw [map_one, one_mul])
    · have sw := move.swoop ctl ⟨by karith [sh], by karith [cv]⟩
      have at_x := left ((show 0 < (0.39:K) by karith).trans_le hx).ne'
      obtain ⟨_, e⟩ := (t i z).water sw low (by
        have k := mul_le_mul_of_nonneg_right (K.real_strictMono.monotone al) h.quiet_pos.le
        rw [map_neg, map_one, neg_one_mul] at k
        exact k.trans at_x)
      exact k.mono e.mono

end

/-!
## Crossing in private weather

The sharper weather in year one. For two crossing pens we use
again the static geometry of loft: this gives clearance itself.
Here we check also the probe criteria for crossing, given shimmer
checks on key ingredients. A similar derivation for short-chord
crossings uses clearance on an occupation zone.
-/

section
open Ultra ZoomCalc

open Bow Silo Stave DSL Admiralty
open Silo.Tabs D.Geo.Pair
open scoped Matrix

section
variable [Zoom]

/-- Global temper check for weather on the disk. -/
structure Fairway (P : Weather (Fin 3)) (g : Sky → Metric K) : Prop where
  fair (c) : c ∈ P → Fair c.scale
  base (c) : c ∈ P → ∀ j k, Temper c.scale (fun i => Function.uncurry g (c.visit i) j k)

/-- One pen's shimmer probe checks and point geometry. -/
structure Topsail (P : Weather (Fin 3)) (gap : ℝ) (tag : K) (r : Gear)
    (g : Sky → Metric K) (s : Sky → Stave K) : Prop extends Skipper gap tag r g s where
  solo : Solo P r 0 g s post
  tempo (e) (c) : c ∈ P → Tempo c.scale (fun i => (c.visit i).2) (fun i => (s (c.visit i).1).wing e)

lemma gate_congr {s : Scale} (f : Fair s) {u v : s.I → K} (h : s.Gate u)
    (eq : Set.EqOn v u s.dom) : s.Gate v := by
  rcases h with h|⟨ok, p, _⟩
  · left
    intro i hi
    rw [eq hi]
    exact h i hi
  · right
    refine ⟨f.congr ok eq.symm, f.little ?_⟩
    intro i hi
    rw [eq hi, eq f.root]
    exact p i hi

namespace Topsail

variable {P : Weather (Fin 3)} {gap : ℝ} {tag tag' : K} {r r' : Gear}
  {g : Sky → Metric K} {s s' : Sky → Stave K}
  (h : Topsail P gap tag r g s) (fw : Fairway P g)
include h fw

/-- Contact test for crossing pens. -/
theorem pass [ChartTheory] (k : Topsail P gap tag' r' g s')
    (pos : 0 < gap) (sep : K.real gap ≤ |tag - tag'|) (e') :
    Cross P r 0 g s post
      (fun v => (Passport.ruling s' e' v).chart) (fun v => (Passport.ruling s' e' v).velocity) := by
  have eq (v x) : High 0 (g v x - g v x) := by rw [sub_self]; exact .zero
  refine cross_of_no_ride (fun _ hc => (fw.fair _ hc).toLegal)
    (fun _ _ _ ha hp => .inl ((h.speed k.toSkipper eq pos sep ha hp _).mono
      (mul_nonneg (by norm_num) h.nonneg)))
    (fun _ _ _ hb => (dull hb).elim) ?_
  rintro c ⟨hc, _⟩
  refine ⟨?_, fun hb => (dull hb).elim⟩
  intro e z _ hx
  have fair := fw.fair c hc
  obtain ⟨_, a, lit, jac⟩ := h.tempo e c hc hx
  let v := fun i => (c.visit i).1
  let x := fun i => (c.visit i).2
  let w := fun i => (s (v i)).wing e
  let u := fun i => Passport.ruling s' e' (v i)
  have epos {i} (hi : i ∈ c.scale.dom) : (w i).hit z (a i) = x i :=
    ((h.flies _ _).hit _ _).trans (lit i hi).2
  refine ⟨a, lit, gate_congr fair ((k.solo c hc).pad e')
    (fun i hi => congrArg _ (epos hi)), ?_⟩
  intro hp
  have root := fair.root
  let o := c.scale.o
  have root_x : Bright ((u o).chart.pad (x o)) := by
    rw [← epos root]; exact hp
  refine Temper.clear ?_ (h.speed k.toSkipper eq pos sep (lit _ root).1
    ((lit _ root).2.symm ▸ root_x) z)
  have m : Temper c.scale (fun i => -((fun j => (w i).jac z (a i) j 3) ⬝ᵥ
      (g (v i) (x i) *ᵥ (u i).velocity (x i)))) :=
    (Temper.dotProduct fair (jac z) (Temper.mulVec fair (fw.base _ hc)
      (k.tempo e' c hc root_x).1)).neg fair
  refine m.congr fair ?_
  intro i hi
  rw [← epos hi]
  rfl

variable [ArcTheory]

omit h fw in
theorem smooth_major {g : K → Wing.M4} {x v : K → K4}
    (center : Loft gap tag (g 0) (x 0) (v 0))
    (field : ∀ j k, Temper Tabs.arc (fun t => g t j k))
    (fly : ∀ j, Temper Tabs.arc (fun t => v t j)) {b} (hb : 0 ≤ b) :
    SmoothMajor 0 0 b 0 g x (fun t => g t *ᵥ v t) := by
  have momentum := Temper.mulVec fair_arc field fly
  have rescale := (momentum 0).inv fair_arc center.time.low
  refine ⟨center.major (price_matrix_iff.mpr fun j k => (field j k).price) hb,
    arc_pi_iff.mpr fun j => (momentum j).ok,
    (momentum 0).firm center.time.low, ?_⟩
  intro t ht
  rw [mul_zero, add_zero]
  exact high_pi_iff.mpr (fun j => (rescale.mul fair_arc (momentum j)).high ht)

/-- Lapel criterion for crossing the short chords. -/
theorem lapel {g' : Metric K} {occ : Set (State (Fin 3))}
    (eq : ∀ v x, (v, x) ∈ occ → g' x = g v x) :
    Lapel P 0 0 r g' occ s post where
  wing := fun _ _ _ _ hx ha he => h.major_wing ha he
    (by rw [eq _ _ hx, sub_self]; exact .zero) _
  wing_smooth := by
    intro v x probe reg occ e z _ w hp
    obtain ⟨_, a, lit, jac⟩ := h.tempo e _ probe.1 hp
    refine ⟨a, lit, ?_⟩
    intro y
    have hit (t) : y t = (w t).chart.pos (a t) := (h.flies _ _).hit ..
    have ex {t} (ht : t ∈ delta) : y t = x t := (hit _).trans (lit _ ht).2
    have ep {t} (ht : t ∈ delta) : g' (y t) = g (v t) (x t) := by rw [ex ht, eq _ _ (occ _ ht)]
    refine ⟨reg.congr (fun _ ht => (ex ht).symm), fun _ => smooth_major (gap := gap) (tag := tag)
      ?_ (fun j k => Temper.congr (fw.base _ probe.1 j k) fair_arc
        (fun _ ht => congrArg (fun M => M j k) (ep ht).symm)) (jac z) h.nonneg⟩
    rw [ep zero_mem_delta, ← ex zero_mem_delta, hit]
    rw [(h.flies _ _).jac]
    exact (h.flies _ _).light (Bow.Shade.bright (lit _ zero_mem_delta).1)
  sail := fun _ hb => (dull hb).elim
  sail_smooth := fun _ _ _ hb => (dull hb).elim

end Topsail
end

open Stage Glide Fill Fill.Birth Silo Stage.Scenario

variable [Request] [Design] [Forecast] [Block] [Bell] [AlmanacTables]
  [Script] [Loop]
variable [Desk] [Desk.Compact] [Scenario]

open Admiralty

variable [Aperture] [Vista] [Net] [Relay.Press] [Engine]
  [ArcTheory] [IntegrationTheory] [FourierTheory] [ChartTheory]
  {j : Center} {l : Lamp} {R : KMat 2 2} {d : Camera}

public theorem licensed (p : Fill.Birth.Pass) (sh : Shimmer j l R d)
    (eq : ∀ v x, x ∈ occ → ann.gCart x = nom R v x)
    (leaf : today.leaflet.Good today.year)
    (equip : ∀ a ∈ C, let o := d.pose p R
      Passport.Equipped toll (o.gear toll a) o.base (o.stave a) (o.band a) (o.mast a))
    (mast : ∀ a ∈ C, (d.pose p R).mast a = post)
    (health : ∀ v x, Healthy (nom R v x))
    (fly : ∀ a ∈ C, ∀ v e, Flies Net.gap (tag today.odd a) (nom R v) ((d a).wing p v e)) :
    Passport.Outer (p.wx j l) toll (d.pose p R) full ann occ 0 := by
  let o := d.pose p R
  have fair : Fairway (p.wx j l) o.base :=
    ⟨fun c hc => ⟨p.valid _ _ c hc, p.block hc⟩, sh.temper p⟩
  have top {a} (ha : a ∈ C) :
      Topsail (p.wx j l) Net.gap (tag today.odd a) (o.gear toll a) o.base (o.stave a) :=
    ⟨⟨(equip a ha).quality, health, fly a ha⟩,
      by rw [← mast a ha, ← toll_wide]; exact (sh.glint ha).solo p,
      (sh.glint ha).tempo p⟩
  refine ⟨⟨fun _ => leaf, equip _, fun ha => (sh.glint ha).solo p, ?_⟩, ?_⟩
  · intro a b ha hb ne e
    rw [mast a ha, Passport.Against, toll_wide]
    exact (top ha).pass fair (top hb) Net.pos
      (tag_gap (fun h => ne.ne' (congrArg Prod.snd h))) e
  · intro a ha
    rw [mast a ha, toll_wide]
    exact (top ha).lapel fair eq

end

/-! ## Coverage helpers for shimmer -/

open ZoomCalc Stage Glide Fill Fill.Birth Silo Stage.Scenario Admiralty

variable [Request] [Design] [Forecast] [Block] [Vista] [Bell] [AlmanacTables]
  [Script] [Ridge] [Loop] [Net] [Relay.Press] [Engine]
variable [Desk] [Desk.Compact] [Scenario] {j : Center} {R : KMat 2 2}
variable {d : Camera} {f : Flotilla}

public theorem pbThere (s : Brigade j R d f)
    {a v x} (ha : a ∈ C) (hit : f.Hits a false v x) :
    D.Studio.Rescue.There ((d a).wing .ca v false) x := by
  have h := s.sails.ships a (s.cells ▸ ha) false
  rw [(s.lines ha .ca).wing]
  let l := glazed (f.cfg a false) f.g .ca v
  obtain ⟨α, u, i, o⟩ := spotted h hit (s.awake ha false) (g := l) rfl
    (fun _ _ => shutter.front_off)
  exact ⟨α, u.symm, le_trans (by karith) i.ge, le_trans (by karith) o.ge⟩

public theorem pbPool [GenericTheory] [IntegrationTheory] [Cap] [Echo]
    (h : Home j) (s : Brigade j R d f) {x} (hx : -ann.quiet ≤ ann.level x) :
    f.Pool x := by
  have r : Rim f.belt ann := by
    obtain ⟨_, _, reg⟩ := s.sails.belt
    rw [s.belt] at reg ⊢
    exact ⟨h.echoed.position, ⟨_, reg⟩, ⟨_, h.echoed.regular⟩, fun e => by cases e⟩
  exact r.reach hx

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Cmd
