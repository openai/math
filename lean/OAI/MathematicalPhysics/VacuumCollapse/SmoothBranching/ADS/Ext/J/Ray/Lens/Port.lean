module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Lens.Paper
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Helm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Tour.Range

/-!
# Transport of the perturbation

* Rim: Smaller ticket radii
* Shed: Incoming cost through the old spatial stops
* Fan: Orbital window
* Envelope: The transported incoming Hamiltonian
* Port: Reading the chart
* Station: Lens assembly
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Lens

set_option autoImplicit false

@[expose] public section

noncomputable section

/-!
# Rim: Smaller ticket radii

Here we take account of the scale allowances and the precise
neighborhood cutoffs on the two sides of the normal form. We have
ample room to pass back and forth between cutoffs in terms of
physical or action variables, and in terms of our axial tiles in
the various coordinates.
-/

section

open ZoomCalc

open Rotor T.Glide

variable [Zoom] [Request] [Design] [Forecast] (s : Tour)

/-- Cutoff range. -/
abbrev ok (k : ℝ) := 0 ≤ k ∧ k ≤ 9

abbrev rim (k) := s.lip k - loss s
abbrev early (k) := s.lip k - 0.1 * loss s
abbrev mid (k) := s.lip k - 0.5 * loss s

/-- Further allowances we use in fitting the chart. -/
structure Funded (c : Chord s) : Prop extends Sound s c where
  space {k l} : k + 1 ≤ l → s.lip l + limit s ≤ s.lip k
  last : s.gy 0.38 ≤ s.lip 15
  short {k} : 0 ≤ k → 0 ≤ s.radius k
  max_unit : s.unit ≤ s.g
  spin_fits : 2 * s.radius 12 + s.zoomCost + limit s ≤ s.spinCost
  spin_nonneg : 0 ≤ s.spinCost
  zoom_small : s.zoomCost ≤ s.g
  fare3 : s.gy 400 ≤ s.fare 3
  fare6 : s.fare 3 + s.gy 400 ≤ s.fare 6
  fare7 : s.fare 6 ≤ s.fare 7
  fare8 : s.fare 7 ≤ s.fare 8
  fare10 : s.fare 8 ≤ s.fare 10
  budget_large : s.gy 400 ≤ s.budget 0.25
  budget_margin : s.budget 0.24 + s.g ≤ s.budget 0.25
  on_band {i z} : Price (s.lip 12) ((z : Point).1 2 - s.p i) → s.On z
  action_cost {k i a} : ok k → c.p.Bowl i k a →
    Price (s.lip k) (a 2 + (s.lab i a).ell)

namespace Funded

variable {s} {i : s.index} {n : Stem} {c : Chord s} {k l : ℝ}
variable {b : Bag} {z : Point} {x : Orbit}

variable (h : Funded s c)
include h

theorem rim_min (hk : k ≤ 14) : s.gy 0.38 ≤ rim s k := by
  zprice [h.last,h.space (show k+1 ≤ 15 by zprice [hk]),h.geo_pos]

theorem lip_max (hk : 0 ≤ k) : s.lip k ≤ s.g := by zprice [h.short hk,h.max_unit]

theorem floor_cost : s.cost3 ≤ s.g := by zprice [h.reserve,h.geo_pos]

theorem loss_pos : 0 < loss s := by zprice [h.geo_pos]

theorem rim_gap (gap : k + 1 ≤ l) : s.lip l + loss s ≤ rim s k := by
  zprice [h.space gap,h.geo_pos]

theorem rim_lip (gap : k + 1 ≤ l) : s.lip l ≤ rim s k :=
  (le_add_of_nonneg_right h.loss_pos.le).trans (h.rim_gap gap)

theorem rim_mid : rim s k ≤ mid s k := by zprice [h.geo_pos]

theorem mid_early : mid s k ≤ early s k := by zprice [h.geo_pos]

theorem lip_rim : rim s k ≤ s.lip k := by zprice [h.geo_pos]

theorem office_rim (hk : k ≤ 14) : office s ≤ rim s k := by zprice [h.rim_min hk,h.pos]

theorem route_rim (hk : k ≤ 14) : route s ≤ rim s k := h.route_office.trans (h.office_rim hk)

theorem route_ok (hk : ok k) : route s ≤ rim s k :=
  h.route_rim (hk.2.trans (by norm_num))

theorem zero_rim (hk : k ≤ 14) : 0 ≤ rim s k := h.zero_route.trans (h.route_rim hk)

/-! ### New cutoff -/

open Osc

theorem branch_bowl (hk : k ≤ 14) (gb : b ∈ branches s (rim s k) i n)
    (shell : Price (s.gy 300) (c.p.R i (newPort s i b))) (gap : k+1 ≤ l) :
    c.p.New i l (newPort s i b) := by
  have v := branches_load (h.zero_rim hk) gb
  have p := (pre_high gb).price.mono (h.rim_lip gap)
  have t : Price (s.lip l) (b.2 0) := p.fst
  have x : Price (s.lip l) (b.1 2) := p.snd.fst
  have r : Price (s.lip l) (b.2 2) := p.snd.snd
  refine ⟨v.pos,v.exact,?_,?_,shell⟩
  · rw [h.target_pitch i v.pos.ne']
    zprice [t,scale_fee s]
  · rw [h.target_ratio i v.pos.ne']
    unfold area
    zprice [x,r,scale_fee s]

variable [PlaneTheory]

theorem bowl_branch (hk : ok k) (gb : c.p.New i k (newPort s i b)) :
    ∃ n, b ∈ branches s (rim s k) i n := by
  have pos : 0 < b.2 1 := gb.pos
  have ex : ExactPrice 0 (b.2 1) := gb.axial
  have t := gb.pitch
  rw [h.target_pitch i pos.ne'] at t
  have I := gb.osc
  rw [h.target_ratio i pos.ne'] at I
  have p : Price (2*s.lip k) (b.1 2 ^ 2 + b.2 2 ^ 2) := by
    simp only [area] at I
    zprice [I,scale_fee s]
  have x : Price (2*s.lip k) (b.1 2 ^ 2) :=
    p.of_abs_le (by rw [abs_of_nonneg (sq_nonneg _)]; exact (le_add_of_nonneg_right
      (sq_nonneg _)).trans (le_abs_self _))
  have r : Price (2*s.lip k) (b.2 2 ^ 2) := by simpa using p.sub x
  have w := h.action_cost hk gb
  rw [Sound.target_due] at w
  let y : X4 := ![b.1 0,b.1 1,0,(pl s i).iθ (b.1 3)]
  refine ⟨⟨y,b.2 1,rfl,pos,ex⟩,?_⟩
  rw [branches_mem,disc_ax,disc_four]
  simp only [branch,y,setClock,Plane.getFour,(h.calculus i).θ_iθ,
    sub_self,High.zero,true_and,and_true,sub_zero]
  refine ⟨?_,?_,?_,?_⟩
  · zprice [x,h.geo_pos]
  · zprice [t,scale_fee s,h.geo_pos]
  · zprice [r,h.geo_pos]
  · zprice [w,h.n_low i ex.low,h.geo_pos]

theorem new_leaf (hk : ok k) (hx : c.p.New i k x) :
    ∃ n, x ∈ leaves s (rim s k) i n :=
  h.bowl_branch hk (b := loadNew s i x) (by
    rw [h.portLoad i (show x.2 1 ≠ 0 from hx.pos.ne')]
    exact hx)

variable [ArcTheory]

theorem capture_new (hk : ok k) (hb : b ∈ tickets s i n)
    (hx : c.p.New i k (c.right i b)) : ∃ n, b ∈ buds s (rim s k) i n := by
  obtain ⟨_,h'⟩ := h.new_leaf hk hx
  exact ⟨_,h.read_right hb ▸ h.readRight_mem (h.route_ok hk) h'⟩

theorem reaches_new (hk : ok k) (hb : b ∈ buds s (rim s k) i n)
    (shell : Price (s.gy 300) (c.p.R i (c.right i b))) (gap : k+1 ≤ l) :
    c.p.New i l (c.right i b) :=
  h.branch_bowl (hk.2.trans (by norm_num))
    (h.tgt_mem (h.d_route.trans (h.route_ok hk)) hb) shell gap

variable [GeometryTheory]

/-! ### Old cutoff -/

omit [PlaneTheory] in
theorem old_stop (hk : ok k) (hz : s.Old i k z) :
    ∃ n, z ∈ stops s (early s k) i n := by
  have t := h.route_ok hk
  have le : s.cost1 ≤ s.lip k - s.cost2 := by zprice [t,h.geo_pos,h.reserve]
  obtain ⟨_,d⟩ := h.find_stop le ⟨hz.pos,hz.axial⟩
    (hz.pitch.high (by zprice [h.geo_pos])) (hz.dir.high (by zprice [h.geo_pos]))
  exact ⟨_,disc_anti (by zprice [h.geo_pos]) d⟩

omit [PlaneTheory] in
theorem old_root (hk : ok k) (hz : view x ∈ stops s (early s k) i n)
    (e : Price s.g (owe s x)) : x ∈ roots s (mid s k) i n :=
  disc_anti (by zprice [h.geo_pos])
    (h.roots_of_stop (by zprice [h.route_ok hk,h.reserve,h.geo_pos]) hz
      (e.high (by zprice [h.lip_max hk.1,h.geo_pos])))

omit [PlaneTheory] [GeometryTheory] [ArcTheory] in
theorem office_mid (hk : ok k) : office s ≤ mid s k :=
  (h.office_rim (hk.2.trans (by norm_num))).trans h.rim_mid

variable [TransferTheory] [FilterTheory]

omit [GeometryTheory] in
theorem root_read (hk : ok k) (hx : x ∈ roots s (mid s k) i n) :
    c.readLeft i x ∈ buds s (rim s k) i n :=
  disc_anti (by zprice [h.geo_pos]) (h.readLeft_mem (h.office_mid hk) hx)

theorem capture_old (hk : ok k) (hb : b ∈ tickets s i n)
    (hz : s.Old i k (view (c.left i b))) (e : Price s.g (owe s (c.left i b))) :
    ∃ n, b ∈ buds s (rim s k) i n := by
  obtain ⟨_,h'⟩ := h.old_stop hk hz
  exact ⟨_,h.read_left hb ▸ h.root_read hk (h.old_root hk h' e)⟩

theorem reaches_old (hk : ok k) (hb : b ∈ buds s (rim s k) i n) (gap : k+1 ≤ l) :
    s.Old i l (view (c.left i b)) := by
  have t := h.route_ok hk
  have z := roots_stop (h.left_mem t hb)
  have r := h.stops_rich (by zprice [t,h.reserve,h.geo_pos]) z
  refine ⟨⟨r.pos,?_,?_⟩,r.exact⟩
  · exact (h.street_high (stops_street z)).price.mono (by zprice [h.rim_gap gap,h.geo_pos])
  · exact (h.stops_dir (by zprice [t,h.reserve,h.geo_pos]) z).price.mono
      (by zprice [h.rim_gap gap,h.geo_pos])

end Funded
end

/-!
# Shed: Incoming cost through the old spatial stops

Here we read the incoming data in the smaller axial tiles. There is
enough uniformity to read holomorphically on discs of very high price.
For rotational variation of sufficient price in the new variables,
we'll show separately that the window still has enough room.
-/

section

open ZoomCalc

open Rotor T.Glide

variable [Zoom] [Request] [Design] [Forecast] (s : Tour)

open Tour

/-- Unscaled swirl arguments. -/
def raw (i : s.index) (z : Point) : Coord := (retrace s i z.1,ksp (dir s z))

def resize (w : Coord) : Coord := (dil s.scale⁻¹ w.1,s.scale⁻¹ • w.2)

def args (i) (z) := resize s (raw s i z)

/-- Stops at which we'll read the incoming data. -/
abbrev shed := stops s (s.lip 11)

def target (n : Stem) : Coord := (n.y,0)

def normalize (z : Point) : Point := (z.1,(z.2 0)⁻¹ • z.2)

abbrev shortSide := s.unit + s.radius 12 + s.zoomCost
abbrev longSide := 2*s.unit + s.zoomCost

/-- Raw argument variations we can accommodate in a window. -/
structure Snug (w v : Coord) : Prop where
  all : w ∈ disc (shortSide s) v
  slow : High (longSide s) (w.1 1 - v.1 1)
  last : High (s.fare 3) (w.1 3 - v.1 3)

theorem resize_sub (w v) : resize s w - resize s v = resize s (w-v) :=
  Prod.ext (funext fun _ => (mul_sub ..).symm) (smul_sub ..).symm

variable {s} {i : s.index} {n : Stem} {z : Point} {c : Chord s}

theorem Snug.trans {u v w} (k : Snug s u v) (l : Snug s v w) : Snug s u w :=
  ⟨disc_subset l.all k.all, k.slow.sub_trans l.slow, k.last.sub_trans l.last⟩

namespace Funded

variable (h : Funded s c)
include h

theorem shed_base : s.cost1 ≤ s.lip 11 :=
  h.base_route.trans ((h.route_rim (by norm_num)).trans h.lip_rim)

theorem window {u v} (k : Snug s u v) :
    resize s u ∈ s.window (resize s v) := by
  have d := mem_disc.mp k.all
  constructor
  · refine mem_box.mpr (Plane.byFour ?_ ?_ ?_ ?_)
    · simp only [resize,dil,dilWeight,Plane.getFour,← mul_sub]
      have a : High (shortSide s) (u.1 0 - v.1 0) := d.fst.apply 0
      zprice [a,scale_fee s,h.short (k:=12) (by norm_num)]
    · simp only [resize,dil,dilWeight,Plane.getFour,← mul_sub]
      zprice [k.slow,scale_fee s]
    · simp only [resize,dil,dilWeight,Plane.getFour,← mul_sub]
      have a : High (shortSide s) (u.1 2 - v.1 2) := d.fst.apply 2
      zprice [a,scale_fee s]
    · simpa [resize,dil,dilWeight] using k.last
  · simp only [mem_disc,resize,← smul_sub]
    have a : High (shortSide s) (u.2 - v.2) := d.snd
    zprice [a,scale_fee s]

theorem snug_auto {u v} (hu : u ∈ disc (s.fare 3) v) : Snug s u v := by
  have e := mem_disc.mp hu
  have margin := h.rim_min (k:=12) (by norm_num)
  exact ⟨disc_anti (by zprice [h.fare3,h.max_unit,h.zoom_small,h.pos,margin,h.geo_pos]) hu,
    (e.fst.apply 1).mono (by zprice [h.fare3,h.max_unit,h.zoom_small,h.pos]), e.fst.apply 3⟩

theorem shed_stable (hz : z ∈ shed s i n) : disc s.g z ⊆ shed s i n :=
  fun _ hy => disc_subset hz (disc_anti (h.lip_max (by norm_num)) hy)

variable [ArcTheory] [GeometryTheory]

omit [GeometryTheory] in
theorem shed_rich (hz : z ∈ shed s i n) : Rich (z.2 0) :=
  h.stops_rich (by zprice [h.shed_base,h.geo_pos]) hz

theorem good_raw : Good (shed s) (raw s) :=
  ((h.good_retrace (by zprice [h.shed_base,h.geo_pos])).bind Good.id.fst
    (fun _ _ _ => stops_street)).pair (h.good_dir h.shed_base).tail

theorem good_args : Good (shed s) (args s) :=
  (Good.pi (fun j => (h.good_raw.fst.apply j).const_mul _)).pair
    ((Good.const _).smul h.good_raw.snd)

theorem raw_centered (hz : z ∈ shed s i n) :
    raw s i z ∈ disc (rim s 11) (target n) := by
  have y := h.retrace_mem (by zprice [h.shed_base,h.geo_pos]) (stops_street hz)
  have d := h.stops_dir h.shed_base hz
  rw [disc_prod]
  refine ⟨disc_anti (by zprice [h.geo_pos]) y,?_⟩
  simpa [target,raw,mem_disc] using d.ksp.mono (show rim s 11 ≤ _ by zprice [h.geo_pos])

theorem deep (hz : z ∈ shed s i n) : args s i z ∈ s.deep := by
  have p := (mem_disc.mp (h.raw_centered hz)).price.mono (h.rim_lip (l:=12) (by norm_num))
  have a : Price (s.lip 12) ((raw s i z).1 2) := by
    simpa [target,n.axis] using p.fst.apply 2
  have b : Price (s.lip 12) (raw s i z).2 := by simpa [target] using p.snd
  simp only [Tour.deep,Set.mem_ofPred_eq,args,resize,dil,dilWeight,Plane.getFour]
  exact Price.pair (by zprice [a,scale_fee s]) (by zprice [b,scale_fee s])

omit h [ArcTheory] [GeometryTheory] in
theorem dil_cancel (y) : dil s.scale (dil s.scale⁻¹ y) = y := by
  apply funext
  apply Plane.byFour <;>
    simp [dil,dilWeight,inv_pow,mul_inv_cancel_left₀ (scale_fee s).ne_zero,
      mul_inv_cancel_left₀ (pow_ne_zero _ (scale_fee s).ne_zero)]

theorem swirl_args (hz : z ∈ shed s i n) :
    s.swirl i (args s i z) = normalize z := by
  have hax : dir s z 0 = 0 := by
    simp [dir, (h.street_heading h.shed_base (stops_street hz)).axial,
      inv_mul_cancel₀ (h.shed_rich hz).pos.ne']
  have d : s.scale • ktx 0 (args s i z).2 = dir s z := by
    rw [← ktx_smul,mul_zero,← hax]
    change ktx _ (s.scale • (s.scale⁻¹ • _)) = _
    rw [smul_inv_smul₀ (scale_fee s).ne_zero]
    exact ktx_ksp _
  have k : pen s.b (s.p i) s.scale (args s i z).1 = z.1 := by
    change walk s i (dil s.scale (dil s.scale⁻¹ (retrace s i z.1))) = _
    rw [dil_cancel]
    exact (h.way i).into_back
      (h.street_strip (by zprice [h.shed_base,h.geo_pos]) (stops_street hz))
  rw [Tour.swirl,k]
  change (z.1,gl s.b z.1 + s.scale • ktx 0 _) = _
  rw [d,dir,add_sub_cancel]
  rfl

theorem shed_optical (hz : z ∈ shed s i n) : s.Optical z :=
  h.stops_optical h.shed_base hz

omit [GeometryTheory] in
theorem shed_ne (hz : z ∈ shed s i n) : z.2 ≠ 0 :=
  fun e => (h.shed_rich hz).pos.ne' (congrFun e 0)

theorem snug_fee {X} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
    {f : X → Point} {x y : X} (g : Hol f (disc s.g x))
    (m : Set.MapsTo f (disc s.g x) (shed s i n))
    (hy : y ∈ disc (s.fare 6) x) : Snug s (raw s i (f y)) (raw s i (f x)) := by
  have v := ((h.good_raw.hol i n).comp g m).sub (Hol.const (target n))
  have k := v.high_sub_disc (fun _ hu => (mem_disc.mp (h.raw_centered (m hu))).price)
    (disc_anti (by zprice [h.fare6,h.fare3,h.pos]) hy) mem_disc_self (mem_disc.mp hy)
  apply h.snug_auto
  have r := h.rim_min (k:=11) (by norm_num)
  simpa [mem_disc] using k.mono (show s.fare 3 ≤ _ by zprice [r,h.fare6,h.pos])

end Funded

variable (s)

/-- Complete hypotheses when an incoming course is given. -/
structure Trip (c : Chord s) (g : s.Gate) (t : Tempo) (H : Graph) : Prop extends Funded s c where
  gate : s.Closed g
  course : s.Course g t H

namespace Trip

variable {s} {g : s.Gate} {t : Tempo} {H : Graph}
variable (h : Trip s c g t H)
include h
variable [ArcTheory] [GeometryTheory]

theorem at_shed (hz : z ∈ shed s i n) :
    H z = z.2 0 * H (s.swirl i (args s i z)) := by
  have p := (h.shed_rich hz).pos
  have e : H (normalize z) = (z.2 0)⁻¹ * H z :=
    h.course.conic (h.shed_ne hz) (inv_pos.mpr p)
  rw [h.swirl_args hz,e,mul_inv_cancel_left₀ p.ne']

theorem paid (hz : z ∈ shed s i n) : Price (s.budget 0.25) (H z - pil s.b z) := by
  have ax := h.shed_rich hz
  have e : pil s.b z = z.2 0 * pil s.b (s.swirl i (args s i z)) := by
    rw [h.swirl_args hz,normalize,(h.shed_optical hz).conic _ (inv_pos.mpr ax.pos),
      mul_inv_cancel_left₀ ax.pos.ne']
  rw [h.at_shed hz,e,← mul_sub]
  simpa using ax.exact.price.mul (h.course.paid i _ (h.deep hz))

theorem lifts_shed : LiftsOn (fun x => H x.2) (shed s).region :=
  ((LiftsOn.id.snd.snd.apply 0).mul
    (h.course.lifts.comp (f := fun x : s.index × Point => (x.1,args s x.1 x.2))
      (LiftsOn.id.fst.pair h.good_args.lifts)
      (fun _ ⟨_,hz⟩ => ⟨trivial,h.deep hz⟩))).congr (fun _ ⟨_,hz⟩ => (h.at_shed hz).symm)

theorem shed_hol {X} [Arcs X] {U} {f : X → Point}
    (hz : z ∈ shed s i n) (k : Hol f U) (m : Set.MapsTo f U (shed s i n))
    (d : ∀ x ∈ U, Snug s (raw s i (f x)) (raw s i z)) :
    Hol (fun x => H (f x)) U :=
  ((k.snd.apply 0).mul
    ((h.course.hol i _ (h.deep hz)).comp ((h.good_args.hol i n).comp k m)
      (fun _ hx => h.window (d _ hx)))).congr (fun _ hx => (h.at_shed (m hx)).symm)

end Trip
end

/-!
# Fan: Orbital window

We study the face reached by reading a ticket from new variables,
when those variables move under the rotor group with small parameters.
The argument is in two parts:

* For pure rotational variation we work through an entire price-zero
  disc, staying in the same leaf. Back on the position side this even
  doubles our transverse order in the second coordinate: the rotation
  acts there by a quadratic displacement, and the core map has in that
  coordinate only second-order corrections. It also preserves the
  clock. For sufficiently small parameters we obtain window control
  by the holomorphic secant estimate.
* From that locus, for the other variations it suffices to have a
  coarse radius estimate.
-/

section

open ZoomCalc

open Rotor T.Glide

variable [Zoom] [Request] [Design] [Forecast] (s : Tour)

open Tour

/-- Leaves large enough for the new cutoff and for the orbital probes. -/
abbrev canopy := leaves s (rim s 9)

namespace Chord
variable {s} (c : Chord s)

/-- Old spatial data, read from the new variables. -/
def peek (i) (x) := view (c.left i (c.readRight i x))
def beatRate (i) (x) := c.rate i (c.readRight i x)
def peekRaw (i) (x) := raw s i (c.peek i x)
end Chord

def solo (β : K) : Actions := ![0,0,0,β]
abbrev rotate (β) := act (solo β)

variable {s} {c : Chord s} {i : s.index} {n : Stem} {b : Bag} {x : Orbit}

namespace Funded
variable (h : Funded s c)
include h

theorem canopy_le : route s ≤ rim s 9 := h.route_rim (by norm_num)

theorem canopy_leaf (hx : x ∈ canopy s i n) : x ∈ leaves s (route s) i n :=
  leaves_mono h.canopy_le hx

theorem canopy_rich (hx : x ∈ canopy s i n) : Rich (x.2 1) :=
  leaves_rich h.zero_route (h.canopy_leaf hx)

theorem canopy_stable [ArcTheory] (hx : x ∈ canopy s i n) :
    disc s.g x ⊆ canopy s i n :=
  h.leaves_stable (h.zero_route.trans h.canopy_le) hx
    (by zprice [h.lip_max (k:=9) (by norm_num),h.geo_pos])

/-! ### Rotation in the target bag -/

omit h [Request] [Design] [Forecast] in
def swing (β : K) (b : Bag) : Bag :=
  let X := β.cos * b.1 2 + β.sin * b.2 2
  let R := β.cos * b.2 2 - β.sin * b.1 2
  (![b.1 0,b.1 1 + (b.1 2 * b.2 2 - X * R)/2,X,b.1 3],
    ![b.2 0,b.2 1,R,b.2 3])

theorem swing_rot (hb : b.2 1 ≠ 0) (β : K) :
    rotate β (newPort s i b) = newPort s i (swing β b) := by
  have X : xx (newPort s i b) = κ s i * b.1 2 := rfl
  have R := h.target_yy i hb
  have sx : rotx β (newPort s i b) = κ s i * (swing β b).1 2 := by
    rw [rotx,X,R]; simp only [swing,Plane.getFour]; ring
  have sr : roty β (newPort s i b) = κ s i * (swing β b).2 2 := by
    rw [roty,X,R]; simp only [swing,Plane.getFour]; ring
  simp only [rotate,act,solo,Plane.getFour,add_zero,spin,X,R,sx,sr]
  simp only [Rotor.ax,newPort,ort,unpack,tim,nval,swing,Plane.getFour]
  let w := swing β b
  refine Prod.ext (funext (Plane.byFour rfl ?_ rfl rfl)) (funext (Plane.byFour rfl rfl ?_ rfl))
  · let z := cz s i * b.1 0
    let t := dz s i * b.1 3
    let D := (b.1 2 * b.2 2 - w.1 2 * w.2 2) / 2
    change z + cu s i * b.1 1 + t +
      (κ s i * b.1 2 * (κ s i * b.2 2) - κ s i * w.1 2 * (κ s i * w.2 2)) / 2 =
      z + cu s i * (b.1 1 + D) + t
    rw [← h.κsq]
    unfold D
    ring
  · change b.2 1 * (κ s i * w.2 2) = cu s i * b.2 1 * w.2 2 / κ s i
    rw [eq_div_iff (h.κ0 i),← h.κsq]
    ring

omit h in
theorem swing_cost {q : ℝ} (q₀ : 0 ≤ q) (hb : b ∈ branches s q i n) (β) :
    swing β b ∈ branches s q i n ∧ High (2*q) ((swing β b).1 1 - b.1 1) := by
  rw [branches_mem,disc_four,disc_ax,show (branch s i n).1 2 = 0 from n.axis,
    sub_zero] at hb ⊢
  have X : High q ((swing β b).1 2) := by
    simp only [swing,Plane.getFour]
    zprice [hb.1.2.2.1,hb.2.2.2.1,Price.cos β,Price.sin β]
  have R : High q ((swing β b).2 2) := by
    simp only [swing,Plane.getFour]
    zprice [hb.1.2.2.1,hb.2.2.2.1,Price.cos β,Price.sin β]
  have u : High (2*q) ((swing β b).1 1 - b.1 1) := by
    let d := (b.1 2*b.2 2 - (swing β b).1 2 * (swing β b).2 2) / 2
    change High _ (b.1 1 + d - _)
    rw [add_sub_cancel_left]
    unfold d
    zprice [hb.1.2.2.1,hb.2.2.2.1,X,R]
  exact ⟨⟨⟨hb.1.1,(u.mono (by zprice [q₀])).sub_trans hb.1.2.1,
    X,hb.1.2.2.2⟩, hb.2.1,hb.2.2.1,R,hb.2.2.2.2⟩,u⟩

theorem rotate_load (hx : x ∈ canopy s i n) (β) :
    loadNew s i (rotate β x) = swing β (loadNew s i x) := by
  have ne : (loadNew s i x).2 1 ≠ 0 := (h.canopy_rich hx).pos.ne'
  nth_rw 1 [← h.portLoad i (h.canopy_rich hx).pos.ne']
  rw [h.swing_rot ne]
  exact h.loadPort i (b := swing β _) ne

theorem rotate_mem (hx : x ∈ canopy s i n) (β) : rotate β x ∈ canopy s i n := by
  rw [canopy,leaves_mem,h.rotate_load hx β]
  exact (swing_cost (h.zero_route.trans h.canopy_le) (leaves_mem.mp hx) β).1

variable [ArcTheory]

theorem act_mem (hx : x ∈ canopy s i n) {β : K} {t}
    (ht : t ∈ disc s.g (solo β)) : act t x ∈ canopy s i n := by
  apply h.canopy_stable (h.rotate_mem hx (t 3))
  rw [disc_four] at ht
  rw [disc_prod,Set.mem_prod,disc_four]
  refine ⟨?_,mem_disc_self⟩
  simp only [rotate,act,solo,Plane.getFour,add_zero,add_sub_cancel_left,
    add_sub_add_right_eq_sub,sub_self]
  simp only [solo,Plane.getFour,sub_zero] at ht
  exact ⟨ht.1,ht.2.1,High.zero,ht.2.2.1⟩

/-! ### Holomorphic readback to shed -/

variable [PlaneTheory] [TransferTheory] [FilterTheory]

omit [TransferTheory] [FilterTheory] in
theorem canopy_ticket (hx : x ∈ canopy s i n) : c.readRight i x ∈ tickets s i n :=
  ticket h.canopy_le (h.readRight_mem h.canopy_le hx)

theorem peek_mem (hx : x ∈ canopy s i n) : c.peek i x ∈ shed s i n :=
  let k := h.rim_gap (k:=9) (l:=11) (by norm_num)
  disc_anti (by zprice [k,h.geo_pos])
    (roots_stop (h.left_mem h.canopy_le (h.readRight_mem h.canopy_le hx)))

theorem good_canopyTicket : Good (canopy s) c.readRight :=
  h.good_readRight.mono (fun _ _ _ => h.canopy_leaf)

theorem good_peek : Good (canopy s) c.peek :=
  (h.good_left.bind h.good_canopyTicket (fun _ _ _ => h.canopy_ticket)).project

omit [TransferTheory] [FilterTheory] in
theorem peekRaw_pos (hx : x ∈ canopy s i n) :
    (c.peekRaw i x).1 = (c.readRight i x).1 :=
  (h.way i).back_into (h.in_sleeve (h.ticket_src (h.canopy_ticket hx)))

omit [TransferTheory] [FilterTheory] in
theorem peek_debit (hx : x ∈ canopy s i n) :
    High (2*rim s 9) ((loadNew s i x).1 1 - (c.peekRaw i x).1 1) := by
  rw [h.peekRaw_pos hx,Chord.readRight,Chord.fromTgt]
  simp only [Plane.getFour,sub_sub_cancel]
  have le := h.d_route.trans h.canopy_le
  exact h.debit_high le (h.findX_high le (leaves_mem.mp hx))

omit [TransferTheory] [FilterTheory] in
theorem peek_rotate (hx : x ∈ canopy s i n) (β) :
    High (2*rim s 9) ((c.peekRaw i (rotate β x)).1 1 - (c.peekRaw i x).1 1) ∧
    (c.peekRaw i (rotate β x)).1 3 = (c.peekRaw i x).1 3 := by
  have k := h.rotate_mem hx β
  constructor
  · apply (h.peek_debit k).sub_symm.sub_trans
    rw [h.rotate_load hx]
    exact (swing_cost (h.zero_route.trans h.canopy_le) (leaves_mem.mp hx) β).2.sub_trans
      (h.peek_debit hx)
  · have e (x : Orbit) :
        (c.readRight i x).1 3 = (pl s i).iθ ((loadNew s i x).1 3) := rfl
    rw [h.peekRaw_pos k,h.peekRaw_pos hx,e,e,h.rotate_load hx]
    simp only [swing,Plane.getFour]

variable [GeometryTheory] [ElemTheory]

theorem good_beatRate : Good (canopy s) c.beatRate :=
  h.good_rate.bind h.good_canopyTicket (fun _ _ _ => h.canopy_ticket)

theorem rotate_hol (hx : x ∈ canopy s i n) :
    Hol (fun β => c.peekRaw i (rotate β x)) (disc 0 0) := by
  have f : Hol solo (disc 0 0) :=
    hol_pi_iff.mpr (Plane.byFour (.const 0) (.const 0) (.const 0) Hol.id)
  have r : Hol (fun β => rotate β x) (disc 0 0) := by
    apply (hol_act (z := x) (h.canopy_rich hx).exact (solo 0)).comp (f.pair (.const x))
    exact fun _ ht => ⟨disc_four.mpr ⟨by simp [solo], by simp [solo], by simp [solo],
      mem_disc.mp ht⟩,mem_disc_self⟩
  have g := h.good_raw.bind h.good_peek (fun _ _ _ => h.peek_mem)
  exact (g.hol i n).comp r (fun _ _ => h.rotate_mem hx _)

/-! ### Snugness for pure rotations -/

theorem snug_rotate (hx : x ∈ canopy s i n) {β} (k : High s.spinCost β) :
    Snug s (c.peekRaw i (rotate β x)) (c.peekRaw i x) := by
  have e0 : rotate 0 x = x := by
    have : solo 0 = 0 := funext (Plane.byFour rfl rfl rfl rfl)
    rw [rotate,this,act_zero (h.canopy_rich hx).pos.ne']
  have g := h.rotate_hol hx
  have k' : High s.spinCost (β-0) := by simpa using k
  have k₀ := mem_disc.mpr (k'.mono h.spin_nonneg)
  refine ⟨?_,?_,?_⟩
  · have d (a) : Price (rim s 11) (c.peekRaw i (rotate a x) - target n) :=
      (mem_disc.mp (h.raw_centered (h.peek_mem (h.rotate_mem hx a)))).price
    have l := (g.sub (Hol.const (target n))).high_sub_disc (fun a _ => d a)
      k₀ mem_disc_self k'
    rw [e0,sub_sub_sub_cancel_right] at l
    exact mem_disc.mpr (l.mono (by zprice [h.spin_fits,h.rim_lip (k:=11) (l:=12) (by norm_num),h.geo_pos]))
  · have l := ((g.fst.apply 1).sub (Hol.const ((c.peekRaw i x).1 1))).high_sub_disc
      (fun a _ => (h.peek_rotate hx a).1.price) k₀ mem_disc_self k'
    rw [e0,sub_self,sub_zero,sub_zero] at l
    exact l.mono (by zprice [h.spin_fits,h.rim_lip (k:=9) (l:=12) (by norm_num),h.geo_pos])
  · rw [(h.peek_rotate hx β).2,sub_self]
    exact High.zero

/-! ### Whole fan -/

end Funded

abbrev testFan (s : Tour) (x : Orbit) := s.fan ×ˢ disc (s.fare 10) x

namespace Funded
variable (h : Funded s c)
include h

theorem g_fare6 : s.g ≤ s.fare 6 := by zprice [h.pos,h.fare3,h.fare6]

theorem fan_offset {w} (hw : w ∈ testFan s x) :
    High s.spinCost (w.1 3) ∧ w ∈ disc (s.fare 6) (solo (w.1 3),x) := by
  have k := mem_box.mp hw.1
  have le := h.fare7.trans h.fare8
  refine ⟨?_,?_⟩
  · simpa using k 3
  · rw [disc_prod,Set.mem_prod]
    refine ⟨disc_anti le (disc_four.mpr ⟨k 0,k 1,k 2,?_⟩),disc_anti (le.trans h.fare10) hw.2⟩
    simp [solo]

theorem fan_close :
    testFan s x ⊆ disc 0 (0 : Actions) ×ˢ disc 0 x := by
  intro w hw
  obtain ⟨d,e⟩ := h.fan_offset hw
  have k := disc_anti (h.pos.le.trans h.g_fare6) e
  rw [disc_prod] at k
  refine ⟨disc_subset (disc_four.mpr ?_) k.1,k.2⟩
  simpa [solo] using d.mono h.spin_nonneg

variable [ArcTheory]

theorem act_disc (hx : x ∈ canopy s i n) (β) :
    Set.MapsTo (Function.uncurry act) (disc s.g (solo β,x)) (canopy s i n) := by
  rw [disc_prod]
  exact fun _ k => h.act_mem (h.canopy_stable hx k.2) k.1

theorem fan_canopy (hx : x ∈ canopy s i n) :
    Set.MapsTo (Function.uncurry act) (testFan s x) (canopy s i n) :=
  fun _ k => h.act_disc hx _ (disc_anti h.g_fare6 (h.fan_offset k).2)

variable [ElemTheory]

theorem fan_hol (hx : x ∈ canopy s i n) :
    Hol (Function.uncurry act) (testFan s x) :=
  (hol_act (z:=x) (h.canopy_rich hx).exact 0).mono h.fan_close

variable [PlaneTheory] [GeometryTheory] [TransferTheory] [FilterTheory]

theorem fan_snug (hx : x ∈ canopy s i n) {w} (hw : w ∈ testFan s x) :
    Snug s (c.peekRaw i (act w.1 w.2)) (c.peekRaw i x) := by
  obtain ⟨d,e⟩ := h.fan_offset hw
  have a : Hol (Function.uncurry act) (disc s.g (solo (w.1 3),x)) := by
    rw [disc_prod]
    exact (hol_act (z:=x) (h.canopy_rich hx).exact _).mono
      (Set.prod_mono (disc_anti h.pos.le) (disc_anti h.pos.le))
  have g := (h.good_peek.hol i n).comp a (h.act_disc hx _)
  exact (h.snug_fee g (fun _ k => h.peek_mem (h.act_disc hx _ k)) e).trans (h.snug_rotate hx d)

end Funded
end

/-!
# Envelope: The transported incoming Hamiltonian

We take the difference of the incoming graph from the pilot and
carry it through the chart with the rate of the ticket. This file
checks the full envelope conditions, including orbital width,
spectrum, and support. Outside the new bore the formula needn't
have a good interpretation in terms of tickets.
-/

section

open ZoomCalc

open Rotor T.Glide

variable [Zoom] [Request] [Design] [Forecast] (s : Tour)

open Tour

def Chord.payload {s : Tour} (c : Chord s) (H : Graph) : s.Field :=
  fun i x => c.beatRate i x * (H (c.peek i x) - pil s.b (c.peek i x))

variable {s} {c : Chord s} {g : s.Gate} {t : Tempo} {H : Graph}
variable {i : s.index} {n : Stem} {x : Orbit} {b : Bag} {z : Point}

section
omit [Request] [Design] [Forecast]

theorem turn_z : Turn 0 := by simp [Turn]

theorem rich_one : Rich 1 := ⟨one_pos,.one⟩

/-- Fourier coefficients of an affine combination on the slide orbit. -/
theorem active_affine [FourierTheory] {f : Orbit → K} {a b : K}
    (eq : ∀ p q, f (slide p q x.1,x.2) = a * H (slide p q z.1,z.2) - b)
    {l} (k : Active t f x l) : l = 0 ∨ t.Active H z l := by
  obtain ⟨r,kr,rfl,ne⟩ := k
  by_cases h : r = 0
  · left
    subst r
    exact Prod.ext (zero_mul _) rfl
  right
  refine ⟨r,kr,rfl,fun e => ne ?_⟩
  simp only [eq,KC.ofK_sub,KC.ofK_mul,← smul_eq_mul (KC.ofK a)]
  rw [fourierCoeffZ_sub,fourierCoeffZ_smul,e,fourierCoeffZ_const _ kr,ite_eq_right h,smul_zero,sub_self]

omit [Zoom]

theorem zero_ok : ok 0 := by constructor <;> norm_num
theorem nine_ok : ok 9 := by constructor <;> norm_num

end

namespace Funded
variable (h : Funded s c)
include h

theorem shed_fee : s.cost3 ≤ s.lip 11 := by
  zprice [h.rim_min (k:=11) (by norm_num),h.reserve,h.geo_pos]

theorem in_canopy [PlaneTheory] (hx : c.p.New i 9 x) :
    ∃ n, x ∈ canopy s i n :=
  h.new_leaf nine_ok hx

variable [PlaneTheory] [ArcTheory] [TransferTheory] [FilterTheory] [GeometryTheory]

theorem peekPilot : Good (canopy s) (fun i x => pil s.b (c.peek i x)) :=
  (h.good_pil h.shed_fee).bind h.good_peek (fun _ _ _ => h.peek_mem)

omit [TransferTheory] [FilterTheory] [GeometryTheory] in
theorem payload_ticket (hb : b ∈ tickets s i n) :
    c.payload H i (c.right i b) =
      c.rate i b * (H (view (c.left i b)) - pil s.b (view (c.left i b))) := by
  rw [Chord.payload,Chord.beatRate,Chord.peek,h.read_right hb]

theorem payload_jump (hx : x ∈ canopy s i n)
    {v : X4} (v₂ : v 2 = 0) (v₃ : Turn (v 3)) {a} (ha : Rich a) :
    c.payload H i (jump v a x) =
      c.beatRate i x * (H ((c.peek i x).1 + v,a • (c.peek i x).2) - a * pil s.b (c.peek i x)) := by
  have t := h.canopy_ticket hx
  obtain ⟨_,u⟩ := transfer_mem t v₂ ha
  have e := h.right_transfer t v₂ v₃ a
  rw [h.right_read (h.canopy_leaf hx)] at e
  rw [← e,h.payload_ticket u,h.rate_transfer t v₂ v₃ ha.pos,h.left_transfer t v₂ v₃,
      ← h.pil_jump h.shed_base (h.peek_mem hx) v₂ v₃ ha.pos]
  rfl

theorem payload_shift (hx : x ∈ canopy s i n)
    {v : X4} (v₂ : v 2 = 0) (v₃ : Turn (v 3)) :
    c.payload H i (x.1+v,x.2) =
      c.beatRate i x * (H ((c.peek i x).1+v,(c.peek i x).2) - pil s.b (c.peek i x)) := by
  simpa only [jump,one_smul,one_mul] using h.payload_jump (H:=H) hx v₂ v₃ rich_one

theorem payload_slide (hx : x ∈ canopy s i n) (p q : K) :
    c.payload H i (slide p q x.1,x.2) =
      c.beatRate i x * (H (slide p q (c.peek i x).1,(c.peek i x).2) - pil s.b (c.peek i x)) :=
  h.payload_shift hx rfl turn_z

theorem owe_of_right (hb : b ∈ tickets s i n)
    (shell : Price (s.gy 300) (c.p.R i (c.right i b))) :
    Price (s.gy 299) (owe s (c.left i b)) := by
  rw [h.bridge hb] at shell
  zprice [shell,(h.rate_cost hb).2,h.floor_cost]

omit h [PlaneTheory] [ArcTheory] [TransferTheory] [FilterTheory] [GeometryTheory] in
theorem pitch_relation {u v : Orbit} {N : K}
    (old : u.2 1 = N) (new : v.2 1 = N) (time : v.2 0 = u.2 0) :
    s.pitch i (view u) - (s.lab i (action v)).pitch =
      -s.scale * ct s i * owe s u / (s.scale^2 * cu s i * N) := by
  let R (t z : K) := s.scale * (ct s i * t + cz s i * z) / (s.scale^2 * cu s i * z)
  change R (-pil s.b _) (u.2 1) - R (v.2 0) (v.2 1) = _
  rw [old,new,time]
  unfold R owe
  rw [← sub_div]
  congr 1
  ring

theorem pitch_gap (hb : b ∈ tickets s i n)
    (shell : Price (s.gy 300) (c.p.R i (c.right i b))) :
    Price 0 (s.pitch i (view (c.left i b)) - (s.lab i (action (c.right i b))).pitch) := by
  rw [pitch_relation (v:=c.right i b) (h.left_ax hb) rfl (h.time_eq hb)]
  zprice [h.owe_of_right hb shell,(h.rich hb).exact,h.pct i,h.lcu i,scale_fee s,h.reserve,
    h.max_unit,h.geo_pos]

omit [TransferTheory] [FilterTheory] [PlaneTheory] in
theorem pitch_normalize (hz : z ∈ shed s i n) :
    s.pitch i (normalize z) = s.pitch i z := by
  let Q := s.scale^2 * cu s i
  let N (t n : K) := s.scale * (ct s i * t + cz s i * n)
  let a := (z.2 0)⁻¹
  change N (-pil s.b (z.1,a • z.2)) (a * z.2 0) / (Q * (a * z.2 0)) =
    N (-pil s.b z) (z.2 0) / (Q * z.2 0)
  have ha : 0 < a := inv_pos.mpr (h.shed_rich hz).pos
  rw [(h.shed_optical hz).conic _ ha,
    show N (-(a * pil s.b z)) (a * z.2 0) = a * N (-pil s.b z) (z.2 0) by unfold N; ring,
    mul_left_comm Q a,mul_div_mul_left _ _ ha.ne']

theorem pitch_payload (hx : x ∈ canopy s i n) (shell : Price (s.gy 300) (c.p.R i x)) :
    Price 0 (s.pitch i (normalize (c.peek i x)) - (s.lab i (action x)).pitch) := by
  rw [h.pitch_normalize (h.peek_mem hx)]
  have k := h.pitch_gap (h.canopy_ticket hx)
  rw [h.right_read (h.canopy_leaf hx)] at k
  exact k shell
end Funded

namespace Trip
variable (h : Trip s c g t H)
include h
variable [PlaneTheory] [ArcTheory] [TransferTheory] [FilterTheory] [GeometryTheory]

theorem affine (hx : x ∈ canopy s i n) (p q : K) :
    let z := c.peek i x
    let y := normalize z
    c.payload H i (slide p q x.1,x.2) =
      c.beatRate i x * z.2 0 * H (slide p q y.1,y.2) - c.beatRate i x * pil s.b z := by
  intro z y
  rw [h.payload_slide hx,mul_sub]
  have hz := h.peek_mem hx
  have a := (h.shed_rich hz).pos
  have zn := h.shed_ne hz
  have e : H (slide p q y.1,y.2) = (z.2 0)⁻¹ * H (slide p q z.1,z.2) :=
    h.course.conic (show ((slide p q z.1,z.2) : Point).2 ≠ 0 from zn) (inv_pos.mpr a)
  rw [e,mul_assoc,mul_inv_cancel_left₀ a.ne']

theorem spectrum [FourierTheory] (hx : c.p.New i 9 x) (l)
    (a : Active t (c.payload H i) x l) : g i s.pages (s.lab i (action x)).pitch l := by
  obtain ⟨_,hz⟩ := h.in_canopy hx
  rcases active_affine (h.affine hz) a with rfl | k
  · exact h.gate.mono (Nat.zero_le _) (h.gate.zero i _)
  have r := h.course.spectrum i _ (h.deep (h.peek_mem hz)) l
  rw [h.swirl_args (h.peek_mem hz)] at r
  exact h.gate.recenter (r k) (h.pitch_payload hz hx.shell)

omit [PlaneTheory] [GeometryTheory] [TransferTheory] [FilterTheory] in
theorem on_hard (hz : z ∈ shed s i n) (k : Hard H z) : s.Old i 0 z := by
  have p : Price (s.lip 12) (z.1 2 - s.p i) :=
    (h.street_high (stops_street hz)).price.mono
      ((h.rim_lip (by norm_num)).trans h.lip_rim)
  obtain ⟨j,v⟩ := h.course.support z (h.on_band p) (h.shed_ne hz) k
  have e : i = j := by
    by_contra ne
    have both := p.sub_symm.sub_trans
      (v.pitch.mono ((h.rim_lip (by norm_num)).trans h.lip_rim))
    zprice [both,h.spaced ne,h.geo_pos,h.rim_gap (k:=12) (l:=15) (by norm_num)]
  exact ⟨e.symm ▸ v,(h.shed_rich hz).exact⟩

theorem soft (hx : c.p.New i 9 x) (no : ¬ c.p.New i 1 x) (a : K) :
    c.payload H i (slide 0 a x.1,x.2) = c.payload H i x := by
  obtain ⟨_,hz⟩ := h.in_canopy hx
  suffices k : H (slide 0 a (c.peek i x).1,(c.peek i x).2) = H (c.peek i x) by
    rw [h.payload_slide hz,k]; rfl
  by_contra ne
  have u := h.on_hard (h.peek_mem hz) ⟨a,ne⟩
  have e := h.right_read (h.canopy_leaf hz)
  have r : Price (s.gy 300) (c.p.R i (c.right i (c.readRight i x))) := by rw [e]; exact hx.shell
  have tick := h.canopy_ticket hz
  obtain ⟨_,w⟩ := h.capture_old zero_ok tick u ((h.owe_of_right tick r).mono (by zprice [h.pos]))
  apply no
  rw [← e]
  exact h.reaches_new zero_ok w r (by norm_num)

variable [ElemTheory] [FourierTheory]

theorem envelope : s.Envelope c.p g t s.pages (s.budget 0.24) (c.payload H) where
  spectrum := h.spectrum
  soft := h.soft
  periodic hx v d := by
    obtain ⟨_,hz⟩ := h.in_canopy hx
    rw [h.payload_shift hz d.pitch d.circuit,
      h.course.periodic _ (h.shed_ne (h.peek_mem hz)) v d]
    rfl
  conic {i x} hx a p e := by
    obtain ⟨_,hz⟩ := h.in_canopy hx
    have k := h.payload_jump (H:=H) hz (v:=0) rfl turn_z ⟨p,e⟩
    have sc : H ((c.peek i x).1, a • (c.peek i x).2) = a * H (c.peek i x) :=
      h.course.conic (h.shed_ne (h.peek_mem hz)) p
    rw [jump,add_zero,add_zero,sc,← mul_sub,mul_left_comm _ a] at k
    exact k
  paid hx := by
    obtain ⟨_,hz⟩ := h.in_canopy hx
    exact ((h.rate_cost (h.canopy_ticket hz)).1.mul (h.paid (h.peek_mem hz))).mono
      (by zprice [h.budget_margin,h.floor_cost])
  lifts := by
    have L := h.lifts_shed.comp
      (LiftsOn.id.fst.pair h.good_peek.lifts) (fun _ ⟨_,hz⟩ => ⟨_,h.peek_mem hz⟩)
    exact (h.good_beatRate.lifts.mul (L.sub h.peekPilot.lifts)).mono (fun _ => h.in_canopy)
  orb {i x} hx := by
    obtain ⟨n,hz⟩ := h.in_canopy hx
    have A := h.fan_hol hz
    have m := h.fan_canopy hz
    have k := h.shed_hol (h.peek_mem hz) ((h.good_peek.hol i n).comp A m)
      (fun _ w => h.peek_mem (m w)) (fun _ => h.fan_snug hz)
    exact ((h.good_beatRate.hol i n).comp A m).mul (k.sub ((h.peekPilot.hol i n).comp A m))

end Trip
end

/-!
# Port: Reading the chart

We now take an incoming spatial point with a prescribed (small)
energy discrepancy. We turn this into old ambient variables, read
the ticket, and hence reach new ambient variables. This gives all
the chart data; in particular the discrepancy in the new variables
for the transported Hamiltonian is given by the ticket rate.
-/

section

open ZoomCalc

open Rotor T.Glide

variable [Zoom] [Request] [Design] [Forecast] (s : Tour)

open Tour

abbrev Pier (i : s.index) := {x // s.Depart i x}
abbrev port : Tiles (Pier s) (Point × K) :=
  fun _ x => disc (s.fare 7) x.val

def start (H : Graph) (x : Point × K) := board x.1 (x.2 - H x.1)

namespace Chord

variable {s} (c : Chord s) (H : Graph)

def pass (i) (x) := c.readLeft i (start H x)

def chart : s.Chart where
  S := c.paper
  go i x := c.right i (c.pass H i x)
  rate i x := c.rate i (c.pass H i x)

end Chord

variable {s} {c : Chord s} {g : s.Gate} {t : Tempo} {H : Graph}
variable {i : s.index} {n : Stem} {x y : Point × K}

abbrev Here (s : Tour) (i : s.index) (n : Stem) (x : Point × K) :=
  x.1 ∈ stops s (early s 8) i n ∧ Price (s.fare 6) x.2

omit [Zoom] [Request] [Design] [Forecast] in
theorem eight_ok : ok 8 := by constructor <;> norm_num

theorem depart_tiles (hx : s.Depart i x) : x ∈ port s i ⟨x,hx⟩ := mem_disc_self

theorem quay_tiles : s.quay ⊆ (port s).region := fun _ hx => ⟨_,depart_tiles hx⟩

namespace Funded
variable (h : Funded s c)
include h

theorem g_fare7 : s.g ≤ s.fare 7 := h.g_fare6.trans h.fare7

theorem office_fare : office s ≤ s.fare 7 := by zprice [h.g_fare7,h.pos]

theorem here_stable (hx : Here s i n x) (hy : y ∈ disc (s.fare 7) x) : Here s i n y := by
  have k := h.lip_max (k:=8) (by norm_num)
  rw [disc_prod] at hy
  refine ⟨disc_subset hx.1 (disc_anti (by zprice [h.g_fare7,k,h.geo_pos]) hy.1),?_⟩
  simpa using ((mem_disc.mp hy.2).price.mono h.fare7).add hx.2

theorem here_shed (hx : Here s i n x) : x.1 ∈ shed s i n :=
  disc_anti ((h.rim_lip (by norm_num)).trans (h.rim_mid.trans h.mid_early)) hx.1

variable [ArcTheory] [GeometryTheory]

theorem here (hx : s.Depart i x) : ∃ n, Here s i n x :=
  let ⟨_,hz⟩ := h.old_stop eight_ok hx.1
  ⟨_,hz,hx.2⟩

theorem tile_here (d : Pier s i) : ∃ n, ∀ x ∈ port s i d, Here s i n x :=
  let ⟨_,k⟩ := h.here d.property
  ⟨_,fun _ => h.here_stable k⟩

end Funded

namespace Trip
variable (h : Trip s c g t H)
include h
variable [ArcTheory] [GeometryTheory]

theorem start_fee (hx : Here s i n x) :
    Price (s.gy 400) (owe s (start H x)) := by
  rw [owe,start,view_board]
  change Price _ (x.2 - H x.1 + _)
  rw [sub_add_eq_add_sub,← sub_sub_eq_add_sub]
  exact (hx.2.mono (by zprice [h.fare6,h.fare3,h.pos])).sub
    ((h.paid (h.here_shed hx)).mono h.budget_large)

theorem start_root (hx : Here s i n x) : start H x ∈ roots s (office s) i n :=
  disc_anti (h.office_mid eight_ok) <| h.old_root eight_ok
    (by rw [start,view_board]; exact hx.1)
    ((h.start_fee hx).mono (by zprice [h.pos]))

theorem good_start : Good (port s) (fun _ => start H) := by
  apply Good.id.fst.embark
  apply Good.id.snd.sub
  constructor
  · apply h.lifts_shed.comp (LiftsOn.id.fst.pair LiftsOn.id.snd.fst)
    rintro _ ⟨d,hx⟩
    obtain ⟨_,k⟩ := h.tile_here d
    exact ⟨_,h.here_shed (k _ hx)⟩
  · intro i d
    obtain ⟨_,k⟩ := h.tile_here d
    have z := h.here_shed (k _ mem_disc_self)
    refine h.shed_hol z Hol.id.fst (fun _ hx => h.here_shed (k _ hx)) ?_
    intro x hx
    exact h.snug_fee Hol.id.fst (fun _ hy => h.shed_stable z
      (mem_disc.mpr (mem_disc.mp hy).fst)) (disc_anti h.fare7 hx)

variable [PlaneTheory] [TransferTheory] [FilterTheory]

theorem tick (hx : Here s i n x) : c.pass H i x ∈ tickets s i n :=
  h.readLeft_ticket (h.start_root hx)

theorem left (hx : Here s i n x) : c.left i (c.pass H i x) = start H x :=
  h.left_read (h.start_root hx)

theorem spatial (hx : Here s i n x) : view (c.left i (c.pass H i x)) = x.1 := by
  rw [h.left hx,start,view_board]

theorem face_pair (hx : Here s i n x) :
    (c.chart H).pair i x = face s i (c.pass H i x) :=
  Prod.ext (congrArg Prod.fst (h.left hx)).symm rfl

theorem good_pass : Good (port s) (c.pass H) :=
  h.good_readLeft.comp h.good_start fun _ d =>
    let ⟨_,k⟩ := h.tile_here d
    ⟨_,fun _ hx => h.start_root (k _ hx)⟩

theorem mapPass (i) (d : Pier s i) :
    ∃ n, Set.MapsTo (c.pass H i) (port s i d) (tickets s i n) :=
  let ⟨_,k⟩ := h.tile_here d
  ⟨_,fun _ hx => h.tick (k _ hx)⟩

theorem good_go : Good (port s) (c.chart H).go :=
  h.good_right.comp h.good_pass h.mapPass

theorem good_cost [ElemTheory] : Good (port s) (c.chart H).rate :=
  h.good_rate.comp h.good_pass h.mapPass

/-! ### Discrepancy and cutoff correspondence -/

theorem lands (hx : Here s i n x) :
    c.p.R i ((c.chart H).go i x) + c.payload H i ((c.chart H).go i x) =
      (c.chart H).rate i x * x.2 := by
  change c.p.R i (c.right i _) + c.payload H i (c.right i _) = c.rate i _ * _
  rw [h.bridge (h.tick hx),h.payload_ticket (h.tick hx),← mul_add,
    owe,h.spatial hx,h.left hx,start]
  change c.rate i _ * (x.2 - H x.1 + pil s.b x.1 + _) = _
  congr 1
  abel

theorem from_old (hx : Here s i n x) {k l} (ok : ok k) (g : k+1 ≤ l)
    (old : s.Old i k x.1) : c.p.New i l ((c.chart H).go i x) := by
  have e : Price (s.gy 400) (owe s (c.left i (c.pass H i x))) :=
    h.left hx ▸ h.start_fee hx
  rw [← h.spatial hx] at old
  obtain ⟨_,t⟩ := h.capture_old ok (h.tick hx) old (e.mono (by zprice [h.pos]))
  refine h.reaches_new ok t ?_ g
  rw [h.bridge (h.tick hx)]
  exact ((h.rate_cost (h.tick hx)).1.mul e).mono (by zprice [h.floor_cost,h.pos])

theorem from_new (hx : Here s i n x) {k l} (ok : ok k) (g : k+1 ≤ l)
    (new : c.p.New i k ((c.chart H).go i x)) : s.Old i l x.1 := by
  obtain ⟨_,t⟩ := h.capture_new ok (h.tick hx) new
  rw [← h.spatial hx]
  exact h.reaches_old ok t g

/-! ### Equivariance -/

theorem ride (hx : Here s i n x)
    {v : X4} (v₂ : v 2 = 0) (v₃ : Turn (v 3)) {a} (ha : Rich a)
    (e : start H y = jump v a (start H x)) :
    (c.chart H).go i y = jump v a ((c.chart H).go i x) := by
  obtain ⟨_,m⟩ := transfer_mem (h.tick hx) v₂ ha
  rw [← h.left hx,← h.left_transfer (h.tick hx) v₂ v₃] at e
  change c.right i (c.readLeft i (start H y)) = jump _ _ (c.right i _)
  rw [e,h.read_left m,h.right_transfer (h.tick hx) v₂ v₃]

theorem ride_shift (hx : Here s i n x)
    (v : X4) (v₂ : v 2 = 0) (v₃ : Turn (v 3)) (e : H (Chart.shift v x.1) = H x.1) :
    (c.chart H).go i (Chart.shift v x.1,x.2) =
      (((c.chart H).go i x).1 + v, ((c.chart H).go i x).2) := by
  rw [h.ride hx v₂ v₃ rich_one]
  · rw [jump,one_smul]
  · rw [jump,one_smul,start,e]
    rfl

theorem ride_scale (hx : Here s i n x)
    (a : K) (ha : 0 < a) (ea : ExactPrice 0 a) :
    (c.chart H).go i (Chart.scalePt a x.1,a*x.2) =
      OpticK.scale a ((c.chart H).go i x) := by
  have e : H (Chart.scalePt a x.1) = a * H x.1 :=
    h.course.conic (h.shed_ne (h.here_shed hx)) ha
  rw [h.ride hx (v:=0) rfl turn_z ⟨ha,ea⟩]
  · rw [jump,add_zero]
    rfl
  · rw [jump,add_zero,start,e,← mul_sub]
    exact Prod.ext rfl (ktx_smul ..)

/-! ### Chart assembly -/

theorem fits : (c.chart H).paper ⊆ (pages s).region := by
  rintro ⟨i,z⟩ ⟨x,d,m⟩
  obtain ⟨_,hx⟩ := h.here d
  rw [h.face_pair hx] at m
  obtain ⟨_,p⟩ := h.polar_page (h.tick hx)
  exact ⟨_,h.pages_stable p (disc_anti h.office_fare m)⟩

variable [ElemTheory]

theorem run (d : s.Depart i x) : (c.chart H).Run c.p (c.payload H) H i x := by
  obtain ⟨_,hx⟩ := h.here d
  have t := h.tick hx
  have rc := h.rate_cost t
  have w := h.floor_cost.trans h.g_fare7
  refine {
    hol := h.good_go.hol _ ⟨_,d⟩
    price := Price.pair ?_ ((h.right_price t).mono (by zprice [w,h.geo_pos]))
    rate := ⟨rc.1.mono (neg_le_neg w),rc.2.mono w⟩
    hol_rate := h.good_cost.hol _ ⟨_,d⟩
    new := h.from_old hx eight_ok (by norm_num) d.1
    near := h.from_old hx (by constructor <;> norm_num) (by norm_num)
    hard := h.from_new hx (by constructor <;> norm_num) (by norm_num)
    lip := h.from_new hx (by constructor <;> norm_num) (by norm_num)
    conic := h.ride_scale hx
    shift := h.ride_shift hx
    dst := ?_
    spat := ?_
    time := ?_
    lands := h.lands hx
  }
  · rw [← h.spatial hx]
    exact (h.position_gap t).mono (by zprice [w,h.geo_pos])
  · rw [h.face_pair hx]
    exact h.mixed_right t
  · rw [h.face_pair hx, show (c.chart H).S = c.paper from rfl,h.mixed_left t,← h.spatial hx]
    rfl
  · change (c.right i _).2 0 = _
    rw [h.time_eq t,h.left hx]
    rfl

theorem valid : (c.chart H).Valid c.p (c.payload H) H where
  lifts := h.good_go.lifts.mono quay_tiles
  lifts_rate := h.good_cost.lifts.mono quay_tiles
  run := h.run
  lifts_S := h.good_paper.lifts.mono h.fits
  price_S i z m := by
    obtain ⟨_,p⟩ := h.fits m
    exact (h.cut_price (x:=flatten z) p).mono (by zprice [h.floor_cost,h.g_fare7,h.geo_pos])
  periodic_S i z m u k := by
    obtain ⟨_,p⟩ := h.fits m
    exact h.paper_period p k
  hol_S i z m := by
    obtain ⟨_,p⟩ := h.fits m
    exact (h.good_paper.hol _ _).mono (fun _ r => h.pages_stable p (disc_anti h.office_fare r))

end Trip
end

/-!
# Station: Lens assembly

Closing the allowances used throughout the lens chart by the
actual ranges in a tour. The assembled theory is used in both
ray normalizations.
-/

section

open ZoomCalc

section
open scoped Toll

variable [Zoom] [Request] [Design] [Forecast] {s : Tour}

theorem tuned [PlaneTheory] [IntegrationTheory] (h : s.Ready) : Tuned s where
  toReady := h
  plane i := (h.frame_valid i).plane
  tiny := by rtoll s
  geo_pos := s.geo_pos
  big_unit := by rtoll s
  Lθ := h.lifts_θ
  Liθ := h.lifts_iθ
  LW := h.lifts_W
  Lc := h.lifts_c
  LΦ := h.lifts_Φ

variable {c : Chord s} (a : Concert s c)
include a

theorem sound : Sound s c where
  toConcert := a
  margin := by rtoll s
  sound_drift i := (a.frame_valid i).drift
  positiveCu := a.cu_pos
  Lct := a.lifts_ct
  Lcu := a.lifts_cu
  Lcz := a.lifts_cz
  Lτ := a.lifts_τ
  Ldz := a.lifts_dz

theorem funded [PlaneTheory] : Funded s c where
  toSound := sound a
  space {k l} g := by
    apply le_trans (add_le_add_left (s.lip_anti g) _)
    unfold Tour.lip
    rw [s.radius_step (k+1), s.radius_step k, add_mul, one_mul]
    rtoll s
  last := by rtoll s
  short g := le_trans (by rtoll s) (s.radius_mono g)
  max_unit := by rtoll s
  spin_fits := by rtoll s
  spin_nonneg := by rtoll s
  zoom_small := by rtoll s
  fare3 := by rtoll s
  fare6 := by rtoll s
  fare7 := by rtoll s
  fare8 := by rtoll s
  fare10 := by rtoll s
  budget_large := by rtoll s
  budget_margin := by rtoll s
  on_band e :=
    (a.close_of_price s.fit12 e).trans
      (mul_le_mul_of_nonneg_right (by norm_num) a.scene.center_pos.le)
  action_cost hk w :=
    let g := s.fits hk.1 (hk.2.trans (by norm_num))
    (w.ellipse a.song.pilot a.toReady g).mono (by rtoll s [g.2])

end

theorem theory [PlaneTheory] [ArcTheory] [TransferTheory] [FilterTheory] [ElemTheory]
    [IntegrationTheory] [GenericTheory] [FourierTheory] [GeometryTheory] : LensTheory where
  station s h := by
    obtain ⟨c,a⟩ := (tuned h).concert
    refine ⟨c.p, a.song.pilot, ?_⟩
    intro g closed t H course
    have τ : Trip s c g t H := ⟨funded a,closed,course⟩
    exact ⟨_,_,τ.envelope,τ.valid⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.Ray.Lens.theory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Lens
