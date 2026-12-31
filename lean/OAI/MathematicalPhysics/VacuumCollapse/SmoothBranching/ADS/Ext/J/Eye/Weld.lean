module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Eye.Loom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Eye.Forge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.JunctionTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Bench
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EZPrice

/-!
# Welding a plate at the junction

Optical companion to the vacuum earnings. The mission can issue
the junction ledger at full optical precision (also across the
hard spectrum tests). Then there is just *one* energy construction
and one station normalization to do here; we needn't match
inactive and active constructions separately.

We perform the depth cutoff and global plate weld already with
the un-normalized energy. This provides a valid plate, *paid* on
the whole door. In the station, lacking axiality or a marker at
this stage is not a problem: we can run the normalization on this
very plate, feed the paths a step at a time (see Forge),
and get the desired marker in the end.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Eye

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

open D Ultra T.Glide
open scoped Matrix

variable [Zoom] [Request] [Design] [Forecast]

/-- Junction station conditions for a weld. -/
structure Requests {r : Purse} (u : Bench r) (spine : Spine K) (book : Book)
    (p : Plate K) (w : Wind r.active) : Prop where
  book_valid : book.Valid u.s
  proper : ∃ G, u.c.Proper u.s G
  hatch : u.c.Hatched u.s spine
  wheel (t) : Ray.Wheel u.s book t
  regular : spine.Regular u.s.seam
  flown : spine.Flown u.s.seam
  frame : u.s.frame = spine.frame u.pJ u.s.α
  interior : |u.pJ - spine.p₀| < spine.quiet / 2
  lead : r.Ready 17 .refinement u.lead
  lee : r.Lee (0.8 * u.c.xJ) 0.47 (r.width 76) u.lead p
  axis : r.Axis (Ride.bay r) p
  calm : r.Calm (Ride.bay r) p
  ready : r.Ready 16 .merged w
  rear : r.SameOn u.lead w 0 (r.door (mon (u.s.fy (0.33 * u.s.w))))
  close (X) : X ∈ slab u.s.toParams u.c.toRoom →
    Price (u.s.fy (0.75 * u.s.cost)) (w.g 0 X - (r.h.ann.gCart X).map (algebraMap K KC))
  fitting : Fitting ⟨u.s, spine, r.h.ann, u.pJ, book⟩ u.c.toRoom r.y.time.merged w

namespace Loom

variable (s : Loom)

abbrev stern := mon (s.fy (0.33*s.w))
abbrev bay := mon (s.fy (0.32*s.w))

def glaze (x : X4) : K :=
  K.smoothTransition (20*s.front⁻¹*s.ann.level x - 18) *
  K.smoothTransition (2 - s.stern⁻¹*s.ann.level x)

def stitch (r : Purse) (H : Ham) (p : Plate K) : Plate K where
  S := p.S
  H z := s.glaze z.1 * Energy r H 0 z + (1-s.glaze z.1) * p.H z

/-! ### Depth cutoff -/

theorem front_pos : 0 < s.front := mon_pos _
theorem stern_pos : 0 < s.stern := mon_pos _
theorem bay_pos : 0 < s.bay := mon_pos _

theorem front_size : ExactPrice s.frontCost s.front := ExactPrice.mon _
theorem stern_size : ExactPrice (s.fy (0.33*s.w)) s.stern := ExactPrice.mon _

theorem after : 10*s.front < s.stern := by
  apply Forge.beat s.stern_pos s.stern_size.low
  exact ((Price.ofNat 10).mul s.front_size.price).high
    (by unfold Params.frontCost; eprice [s.weight_pos])

theorem stop : 10*s.stern < mon s.topVal :=
  Forge.beat (mon_pos _) (ExactPrice.mon _).low
    (((Price.ofNat 10).mul s.stern_size.price).high (by eprice [s.weight_pos]))

theorem shelter : 10 * mon s.topVal < s.bay :=
  Forge.beat s.bay_pos (ExactPrice.mon _).low
    (((Price.ofNat 10).mul (Price.mon _)).high (by eprice [s.weight_pos]))

theorem glaze_price (x) : Price 0 (s.glaze x) :=
  ((Price.smoothTransition _).mul (Price.smoothTransition _)).mono (by simp)

variable {s} {x : X4}

theorem canvas_iff : x ∈ s.canvas ↔
    0.86 * s.front ≤ s.ann.level x ∧ s.ann.level x ≤ mon s.topVal := Iff.rfl

theorem glaze_one (lo : 0.95*s.front ≤ s.ann.level x)
    (hi : s.ann.level x ≤ s.stern) : s.glaze x = 1 := by
  rw [glaze, K.smoothTransition.one_of_one_le, K.smoothTransition.one_of_one_le, one_mul]
  · rw [le_sub_comm, inv_mul_le_iff₀ s.stern_pos]; linarith only [hi]
  · rw [le_sub_iff_add_le, mul_comm 20, mul_assoc, le_inv_mul_iff₀ s.front_pos]
    linarith only [lo]

theorem reach (h : s.glaze x ≠ 0) :
    0.90*s.front ≤ s.ann.level x ∧ s.ann.level x ≤ 2*s.stern := by
  constructor
  · by_contra! k
    apply h
    rw [glaze, K.smoothTransition.zero_of_nonpos, zero_mul]
    rw [sub_nonpos,mul_comm 20,mul_assoc,inv_mul_le_iff₀ s.front_pos]
    linarith only [k]
  · by_contra! k
    apply h
    rw [glaze, K.smoothTransition.zero_of_nonpos (a := 2 - _), mul_zero]
    rw [sub_nonpos,le_inv_mul_iff₀ s.stern_pos]
    linarith only [k]

theorem on (h : s.glaze x ≠ 0) : x ∈ s.canvas := by
  rw [canvas_iff]
  constructor <;> linarith only [reach h,s.stop,s.after,s.front_pos]

theorem door_full (lo : Fuzzy s.front (s.ann.level x)) (h : s.glaze x ≠ 1) :
    s.stern ≤ s.ann.level x := by
  have l := lo.coeff (lo.nonneg s.front_pos.le) (show (1:ℝ) < 21/20 by norm_num)
  rw [map_div₀,map_ofNat,map_ofNat] at l
  by_contra! k
  exact h (glaze_one (by linarith only [l,s.front_pos]) k.le)

abbrev cost77 (s : Loom) := s.fy (c 77)

namespace Square

variable (g : s.Square)
include g

theorem roll : 10 * s.xJ < s.stern :=
  Forge.beat s.stern_pos s.stern_size.low
    (((Price.ofNat 10).mul g.x_price.price).high (by eprice [s.weight_pos]))

theorem full (h : Here s.scene x) : s.glaze x = 1 := by
  have h : |s.ann.level x - s.xJ| ≤ 0.01 * s.xJ := h
  apply glaze_one <;> linarith only [abs_le.mp h,g.lower,g.roll,s.front_pos]

theorem here (h : x ∈ pocket s.toParams s.toRoom) : Here s.scene x := by
  have k : Price (s.ny (-s.v 230.31)) ((s.ann.pitch x-s.pJ)/s.α) := h
  have p := g.ann.a.val.mul (k.mul s.α_fee.price)
  rw [div_mul_cancel₀ _ s.α_fee.low.ne_zero,← slant] at p
  change Price _ (s.ann.level x - s.xJ) at p
  have m := ((Price.ofNat 100).mul p.abs).high
    (show s.fy s.w < _ by eprice [s.weight_pos])
  change |s.ann.level x - s.xJ| ≤ 0.01 * s.xJ
  linarith only [Forge.beat g.x_pos g.x_price.low m]

theorem level_lifts : LiftsOn s.ann.level Set.univ :=
  (LiftsOn.const _).mul (g.ann.pitch_lifts.sub (.const _))

theorem glaze_lifts : LiftsOn s.glaze Set.univ :=
  (((LiftsOn.const _).mul g.level_lifts).sub (.const _)).smoothTransition.mul
    ((LiftsOn.const _).sub ((LiftsOn.const _).mul g.level_lifts)).smoothTransition

variable [RoomTheory] [ArcTheory]

omit [ArcTheory] in
theorem level_hol (h : x ∈ s.canvas) : Hol s.ann.level (disc s.cost77 x) :=
  (Hol.const _).mul (((g.ann.pitch_reg.hol _ (g.tube h)).mono
    (fun _ k => (mem_disc.mp k).mono (by eprice [s.weight_pos]))).sub (.const _))

theorem level_rate (h : x ∈ s.canvas) {y} (k : y ∈ disc s.cost77 x) :
    High (s.fy (c 76)) (s.ann.level y - s.ann.level x) := by
  have t := g.tube h
  have d := mem_disc.mp k
  have i := (g.ann.pitch_reg.hol _ t).high_sub_disc (g.ann.pitch_reg.val _ t)
    (d.mono (by eprice [s.weight_pos])) (by simp) d
  rw [Ann.level,Ann.level,slant]
  exact (g.ann.a.val.mul_high i).mono (by eprice [s.weight_pos])

theorem disc_sub (h : s.glaze x ≠ 0) : disc s.cost77 x ⊆ s.canvas := by
  intro y k
  have d := (Price.ofNat 100).mul_high (g.level_rate (on h) k).abs
  have b := Forge.beat s.front_pos s.front_size.low
    (d.mono (by unfold Params.frontCost; eprice [s.weight_pos]))
  rw [canvas_iff]
  have n : -|s.ann.level y - s.ann.level x| ≤ s.ann.level y - s.ann.level x := neg_abs_le _
  constructor <;>
    linarith only [reach h,b,n,le_abs_self (s.ann.level y - s.ann.level x),s.stop,s.after]

theorem glaze_hol [ElemTheory] (h : x ∈ s.canvas) : Hol s.glaze (disc s.cost77 x) := by
  let f (y) := 20*s.front⁻¹*s.ann.level y - 18
  let t (y) := 2 - s.stern⁻¹*s.ann.level y
  refine ((hol_smoothTransition (f x)).comp ?_ ?_).mul
    ((hol_smoothTransition (t x)).comp ?_ ?_)
  · exact ((Hol.const _).mul (g.level_hol h)).sub (.const _)
  · intro y k
    rw [mem_disc]
    dsimp only [f]
    rw [sub_sub_sub_cancel_right,← mul_sub]
    exact (((Price.ofNat 20).mul s.front_size.inv.price).mul_high (g.level_rate h k)).mono
      (by unfold Params.frontCost; eprice [s.weight_pos])
  · exact (Hol.const _).sub ((Hol.const _).mul (g.level_hol h))
  · intro y k
    rw [mem_disc]
    dsimp only [t]
    rw [sub_sub_sub_cancel_left,← mul_sub]
    exact (s.stern_size.inv.price.mul_high (g.level_rate h k).sub_symm).mono
      (by eprice [s.weight_pos])

end Square

/-- Initial plate has already been reused on the rear for this wind. -/
structure Task (s : Loom) (r : Purse) (back : Back) (w : Wind r.active)
    (H : Ham) (p : Plate K) : Prop extends s.Focus r back w H where
  valid : r.Valid
  diam : 0 < r.z.dial.Ldiam
  tier (x : X4) : r.tier 0.33 x ≤ tab r 241.10
  stern : r.Lee s.stern 0.33 (r.width 77) w p
  axis : r.Axis s.bay p
  calm : r.Calm s.bay p
  book : s.book.Valid s.toStage
  wheel (t) : Ray.Wheel s.toStage s.book t
  integral : IntK s.axial

namespace Task

variable {r : Purse} {back : Back} {w : Wind r.active} {H : Ham} {p : Plate K}
  (g : s.Task r back w H p)

include g

local notation "P" => stitch s r H p

variable {z : Plate.Pt K}

theorem graph : Plate.Regular (r.width 77) p.H := g.stern.valid.graph

theorem level (x) : r.h.level x = s.ann.level x := by rw [g.ann]; rfl

theorem contained (h : x ∈ s.canvas) : x ∈ r.box s.bay ∧ |r.h.level x| ≤ s.bay := by
  obtain ⟨a,b⟩ := canvas_iff.mp h
  have l := s.bottom_pos.le.trans a
  have m : s.ann.level x ≤ s.bay := by linarith only [b,l,s.shelter]
  constructor
  · change _ ∧ _
    rw [g.level]
    exact ⟨(mul_nonpos_of_nonpos_of_nonneg (by norm_num) g.diam.le).trans l,m⟩
  · rwa [g.level,abs_of_nonneg l]

omit g in
theorem off (e : s.glaze z.1 = 0) : (P).H z = p.H z := by
  simp only [stitch,e,zero_mul,sub_zero,one_mul,zero_add]

theorem patch : r.Patch s.bay p P := by
  intro z _ k
  exact ⟨rfl,(off (by_contra fun h => k (g.contained (on h)).1)).symm⟩

theorem conic : Plate.Conic (P).H := by
  intro z hz u hu
  have ec : Plate.Conic (Energy r H 0) := (beacon r).conic _ _
  dsimp only [stitch]
  rw [ec hz hu,g.graph.conic hz hu]
  change s.glaze z.1 * _ + (1 - s.glaze z.1) * _ = _
  ring

theorem cost : s.cost77 = r.width 77 := (g.width _).symm

variable [RoomTheory] [Silo.Warden.LowTheory]

theorem lifts : LiftsOn (P).H Plate.band := by
  let d (z : Plate.Pt K) := s.ann.level z.1
  have dl : LiftsOn d Plate.band := g.level_lifts.comp LiftsOn.id.fst (Set.mapsTo_univ ..)
  have a : DetectOn Plate.band
      (fun z => 0.86*s.front < d z ∧ d z < mon s.topVal) :=
    (DetectOn.lt (.const _) dl).and (DetectOn.lt dl (.const _))
  have b : DetectOn Plate.band
      (fun z => d z < 0.90*s.front ∨ 2*s.stern < d z) :=
    (DetectOn.lt dl (.const _)).or (DetectOn.lt (.const _) dl)
  refine LiftsOn.glue₂ a b ?_ ?_ ?_
  · intro z _
    apply or_iff_not_imp_right.mpr
    intro k
    push Not at k
    constructor <;> linarith only [k,s.front_pos,s.stern_pos,s.stop]
  · have l : LiftsOn (fun z => s.glaze z.1) Plate.band :=
      g.glaze_lifts.comp LiftsOn.id.fst (Set.mapsTo_univ ..)
    refine LiftsOn.add (.mul (l.mono (fun z h => h.1)) ?_)
      ((((LiftsOn.const _).sub l).mul g.graph.lifts).mono (fun z h => h.1))
    exact g.flight.lifts_energy.comp ((LiftsOn.const 0).pair .id) (fun z h =>
      ⟨g.vest (canvas_iff.mpr ⟨h.2.1.le,h.2.2.le⟩), Plate.band_subset_slit h.1⟩)
  · refine (g.graph.lifts.mono (fun z h => h.1)).congr (fun z h => (off ?_).symm)
    by_contra k
    exact h.2.elim (reach k).1.not_gt (reach k).2.not_gt

omit [RoomTheory] [Silo.Warden.LowTheory] g in
theorem agree {y : Plate.Pt K} (d : s.ann.pitch y.1 = s.ann.pitch z.1)
    (l : p.H y = p.H z) (e : z.1 ∈ s.canvas → Energy r H 0 y = Energy r H 0 z) :
    (P).H y = (P).H z := by
  have c : s.glaze y.1 = s.glaze z.1 := by simp only [glaze,Ann.level,d]
  dsimp only [stitch]
  rw [l,c]
  by_cases h : s.glaze z.1 = 0
  · rw [h,zero_mul,zero_mul]
  · rw [e (on h)]

theorem spin : Plate.Spin r.h.mz (P).H :=
  fun θ h z hz => agree (g.toSquare.ann.pitch_rot _ _) (g.stern.spinH θ h z hz)
    fun k => g.flight.spin g.valid (g.vest k) hz h 0

theorem time : Plate.Time r.y.time.merged (P).H :=
  fun t h z hz => agree (by
    have d : (Plate.shift t z).1 = AxK.shiftT t z.1 := by
      funext i; cases i using Fin.cases <;> simp [Plate.shift,AxK.shiftT,ktx,ksp]
    rw [d,g.toSquare.ann.pitch_time]) (g.stern.timeH t h z hz)
    fun k => g.flight.time g.valid (g.vest k) hz h 0

theorem axial_away [HullTheory] (z : Plate.Pt K) (hz : z ∈ Plate.slit)
    (hx : z.1 ∈ r.box s.bay) (away : ¬Here s.scene z.1) : Plate.AxialAt (P).H z :=
  fun θ => agree (g.toSquare.ann.pitch_rot _ _) (g.axis z hz hx θ)
    fun k => g.axial hz k (away ∘ g.here) θ

variable [ArcTheory]

theorem paid : Plate.Paid (-(r.width 77)) (P).H := by
  intro z hz
  by_cases h : s.glaze z.1 = 0
  · rw [off h]
    exact g.graph.paid z hz
  have k := s.glaze_price z.1
  exact ((k.mul (g.flight.exact (g.vest (on h)) hz).price).mono
    (by rw [zero_add,neg_nonpos]; exact g.graph.nonneg)).add
    (((Price.one.sub k).mul (g.graph.paid z hz)).mono (by simp))

variable [ElemTheory] [HullTheory]

theorem energy_hol (hz : z ∈ Plate.band) (h : s.glaze z.1 ≠ 0) :
    Hol (Energy r H 0) (disc s.cost77 z) := by
  have cn : 0 ≤ s.cost77 := g.cost.trans_ge g.graph.nonneg
  have k := on h
  intro u a m
  refine g.flight.arc75 a (.const _) ?_ ?_ ?_
    (Plate.disc_subset_band hz cn (m (by simp))) g.active ?_
  · intro t ht
    rw [g.width]
    exact ((mem_disc.mp (m ht)).sub_trans
      (mem_disc.mp (m (by simp))).sub_symm).mono (by eprice [s.weight_pos])
  · intro; simp
  · exact fun _ ht => ⟨0,g.vest (g.disc_sub h (mem_disc.mp (m ht)).fst)⟩
  · intro b hb
    exact (g.tin g.ceiling hb).width _ k a.fst
      (fun _ ht => (mem_disc.mp (m ht)).fst.mono (by eprice [s.weight_pos]))

theorem in_hol (hz : z ∈ Plate.band) (h : s.glaze z.1 ≠ 0) :
    Hol (P).H (disc (r.width 77) z) := by
  have l : Hol (fun y => s.glaze y.1) (disc s.cost77 z) :=
    fun _ a m => g.glaze_hol (on h) a.fst (fun _ ht => (mem_disc.mp (m ht)).fst)
  have e := g.energy_hol hz h
  rw [g.cost] at e l
  exact (l.mul e).add (((Hol.const _).sub l).mul (g.graph.hol _ hz))

theorem hol (z) (hz : z ∈ Plate.band) : Hol (P).H (disc (r.width 77) z) := by
  by_cases k : ∀ y ∈ disc (r.width 77) z, s.glaze y.1 = 0
  · exact (g.graph.hol z hz).congr (fun y h => (off (k y h)).symm)
  push Not at k
  obtain ⟨y,hy,h⟩ := k
  rw [← disc_eq hy]
  exact g.in_hol (Plate.disc_subset_band hz g.graph.nonneg hy) h

theorem valid_plate : (P).Valid (r.width 77) where
  mix := g.stern.valid.mix
  graph := ⟨g.graph.nonneg,g.conic,g.hol,g.lifts,g.paid⟩
  safe := g.stern.valid.safe

theorem keel : r.Keel 0.33 (r.width 77) P :=
  { g.stern.toKeel with
    valid := g.valid_plate
    timeH := g.time
    spinH := g.spin }

/-! ### Passing the fit through a cutoff

The energy contribution lives where the mixed function vanishes,
so this *exactly* computes the target — even where the mixed function
doesn't vanish.
-/

variable [Plate.Theory]

theorem target (hz : z ∈ Plate.band) :
    (P).target z = s.glaze z.1 * Energy r H 0 z + (1-s.glaze z.1) * p.target z := by
  have m := Plate.band_subset_slit hz
  have empty {z : Plate.Pt K} (hy : z ∈ Plate.band) (h : s.glaze z.1 ≠ 0) :
      ∀ᶠ y in nhdsZ z, p.S y = 0 := by
    refine Filter.mem_of_superset (disc_mem_nhdsZ s.cost77) (fun y k => g.calm y ?_ ?_)
    · exact Plate.band_subset_slit (Plate.disc_subset_band hy
        (g.cost.trans_ge g.graph.nonneg) k)
    · exact (g.contained (g.disc_sub h (mem_disc.mp k).fst)).2
  have read := g.stern.valid.read
  by_cases h : s.glaze z.1 ≠ 0
  · rw [(read.still m (empty hz h)).2,(g.valid_plate.read.still m (empty hz h)).2]
    rfl
  push Not at h
  have n : s.glaze (p.back z).1 = 0 := by
    by_contra k
    have s' := read.back_map.slit_mem m
    have eq := (read.still s' (empty (read.back_map.band_mem hz) k)).1
    have i := read.pos_back s'
    rw [eq,read.pos_back m] at i
    exact k (i ▸ h)
  rw [h,zero_mul,sub_zero,one_mul,zero_add]
  have e := read.local_eq g.valid_plate m (Filter.Eventually.of_forall fun _ => rfl)
  rwa [off n,sub_self,sub_eq_zero] at e

omit [Request] [Design] [Forecast] [RoomTheory] [Silo.Warden.LowTheory] [ArcTheory]
  [ElemTheory] [HullTheory] [Plate.Theory] g in
theorem pay_mix {e p b k : K} {t : ℝ} (c : Price 0 k)
    (h : k ≠ 0 → Price t (e-b))
    (j : k ≠ 1 → Price t (p-b)) : Price t (k*e+(1-k)*p-b) := by
  rw [show k*e+(1-k)*p-b = k*(e-b)+(1-k)*(p-b) by ring]
  apply Price.add
  · by_cases n : k = 0
    · rw [n,zero_mul]; exact Price.zero
    exact (c.mul (h n)).mono (by simp)
  · by_cases n : k = 1
    · rw [n,sub_self,zero_mul]; exact Price.zero
    exact ((Price.one.sub c).mul (j n)).mono (by simp)

theorem lee : r.Lee s.front 0.33 (r.width 77) w P := by
  refine ⟨g.keel, fun x hx ξ n c => ?_⟩
  rw [g.target (Purse.band n x)]
  apply pay_mix (s.glaze_price x)
  · intro h
    have v := g.vest (on h)
    rw [Cadence.project_zero] at v
    exact (g.flight.fee v n).mono (g.tier _)
  · intro h
    exact g.stern.pays x
      ⟨.of_le (by rw [← g.ann]; exact door_full (by rw [g.ann]; exact hx.1) h),hx.2⟩ ξ n c

/-! ### Running the normalization -/

section
omit [ArcTheory] [HullTheory] [ElemTheory] [Plate.Theory]

theorem setup : s.j.Setup where
  stage := g.stage
  axial := g.integral
  scene := ⟨g.x_pos,g.regular,g.flown,g.toSquare.ann.a⟩
  center := g.x_price
  interior := g.interior
  frame_eq := g.frame
  healthy := g.station
  wheel := g.wheel

omit [Silo.Warden.LowTheory]

theorem showing (z : Ray.Point) (hz : z ∈ Plate.slit) (h : s.scene.On z) :
    draw s.scene P z = s.view r H z := by
  rw [draw_shows _ _ _ hz h]
  change (P).H (s.cot z) = _
  have k : Here s.scene (s.cot z).1 := by
    change |s.ann.level _ - _| ≤ _
    rw [Ann.level,g.cot_pitch h]
    exact h
  simp only [stitch,g.full k,view,one_mul,sub_self,zero_mul,add_zero]

omit [RoomTheory]

theorem plot (f : r.y.f = r.z.x) : Plot r s.scene where
  menu := g.menu
  weight := g.weight.trans f.symm
  ann := g.ann
  center := g.x_pos
  price := g.x_price.price.mono
    (show s.fy ((s.v 233)⁻¹) ≤ _ by eprice [s.weight_pos])
  low := g.x_price.low.mono
    (show _ ≤ s.fy ((s.v 229)⁻¹) by eprice [s.weight_pos])
end

variable [Block] [Ray.Rule] [Plate.GraftTheory] [PlaneTheory]
  [(unitZ : MeasureZ (K × K)).Finite] [Ray.JunctionTheory]

variable {rule : Plate.Rule} {d : Plate.Date}

omit [Plate.Theory] in
theorem gift (f : Forge r rule d) :
    ∃ h, Relation.ReflTransGen (Ray.Route s.scene (tempo r)) (draw s.scene P) h ∧
      Ray.Gift s.scene (tempo r) h := by
  have u := g.plot f.stride
  have i := g.input g.showing (f.tempo_valid u) rfl (f.conic u g.conic) (f.periodic u g.keel)
  obtain ⟨_,_,l,m,n⟩ := Ray.JunctionTheory.normalize s.j g.book g.setup _ _ i
  exact ⟨_,(.tail (.single l) m),n⟩

theorem finish [Plate.PrecomposeTheory] (f : Forge r rule d) :
    ∃ q, r.Lee s.front 0.33 (r.width 77) w q ∧
      r.Dent rule d s.bay (4*s.front) p q ∧ r.Calm (4*s.front) q := by
  have a : 4*s.front < 0.99*s.xJ := by linarith only [g.lower,g.x_pos]
  have b : 1.01*s.xJ < s.bay := by linarith only [g.upper,s.shelter,g.x_pos]
  have k : r.Calm (4*s.front) P := g.calm.mono (by linarith only [a,b,g.x_pos])
  obtain ⟨q,h,n,c⟩ := f.install (g.plot f.stride) g.lee a b k g.axial_away
    (draw_shows _ _) (g.gift f) (by eprice [r.z.pos]) (by eprice [r.z.pos]) (by norm_num)
  exact ⟨q,h,n.before g.patch,c⟩

end Task
end Loom

/-- Optical plate output. -/
def Weld [Block] (r : Purse) (rule : Plate.Rule) (d : Plate.Date) : Prop :=
  ∀ (u : Bench r) (spine : Spine K) (book : Book) (p : Plate K) (w : Wind r.active),
    Requests u spine book p w →
      ∃ q, r.Lee (Ride.front r) 0.33 (r.width 77) w q ∧
        r.Dent rule d (Ride.bay r) (4*Ride.front r) p q ∧
        r.Calm (4*Ride.front r) q

def loom {r : Purse} (u : Bench r) (spine : Spine K) (book : Book) : Loom :=
  ⟨u.c.toRoom,u.s,spine,book⟩

abbrev rearCost (r : Purse) := (Ride.param r).fy (0.33 * (Ride.param r).w)

variable [Block] [Ray.Rule]

/-- Calendar and workspace checks for welding. -/
structure Shop (r : Purse) (rule : Plate.Rule) (d : Plate.Date) (back : Back) : Prop where
  valid : r.Valid
  forge : Forge r rule d
  mission : Mission r back
  rear : r.At (mon (rearCost r))
  cap : r.active.cap ≤ r.y.page.v 241.28
  light (u : Bench r) spine book : (loom u spine book).Square → (loom u spine book).Light back

namespace Shop

variable {r : Purse} {rule : Plate.Rule} {d : Plate.Date} {back : Back}
  {u : Bench r} {spine : Spine K} {book : Book} {p : Plate K} {w : Wind r.active}
  (s : Shop r rule d back) (h : Requests u spine book p w)

local notation "L" => loom u spine book

include h

omit [Block] [Ray.Rule] in
theorem square : (L).Square :=
  ⟨h.proper,h.hatch,h.regular,h.interior,h.flown,h.frame⟩

include s

theorem focus {H} (f : Flight r w .merged back H) : (L).Focus r back w H where
  toSquare := square h
  toLight := s.light _ _ _ (square h)
  menu := rfl
  weight := s.forge.stride
  ann := rfl
  cap := s.cap
  fitting := h.fitting
  flight := f
  close x hx := by
    rw [bed,w.metric_zero]
    refine price_matrix_iff.mpr fun i j => ?_
    have k := (price_matrix_iff.mp (h.close x hx) i j).re
    simp at k
    exact k

variable [RawTheory]

theorem reuse : r.Lee (L).stern 0.33 (r.width 77) w p := by
  have g := square h
  have l : r.Lee (L).stern 0.33 (r.width 77) u.lead p :=
    h.lee.mono s.valid
      (.of_le (show 0.8 * (L).xJ ≤ _ by linarith only [g.roll,g.x_pos]))
      (by norm_num) (by eprice [r.z.pos])
  exact l.reuse l.toKeel s.valid (h.lead.charged_zero s.valid) (h.ready.charged_zero s.valid)
    s.rear (by norm_num) (by eprice [r.z.pos]) h.rear (fun _ _ _ => ⟨rfl,rfl⟩)

theorem task : ∃ H, (L).Task r back w H p := by
  obtain ⟨H,f⟩ := s.mission h.ready
  exact ⟨H, {
    toFocus := s.focus h f
    valid := s.valid
    diam := s.forge.diam
    tier := fun x => (s.forge.cap (by norm_num) x).trans (by eprice [r.z.pos])
    stern := s.reuse h
    axis := h.axis
    calm := h.calm
    book := h.book_valid
    wheel := h.wheel
    integral := s.forge.mz_int }⟩

omit h

theorem weld [Plate.Theory] [Plate.GraftTheory] [Plate.PrecomposeTheory]
    [PlaneTheory] [RoomTheory] [Ray.JunctionTheory] [Silo.Warden.LowTheory]
    [ArcTheory] [ElemTheory] [HullTheory] [(unitZ : MeasureZ (K × K)).Finite] :
    Weld r rule d := by
  intro _ _ _ _ _ k
  obtain ⟨_,g⟩ := s.task k
  exact g.finish s.forge

end Shop

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Eye
