module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Inverse
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.PoleGuarantee
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wax.RangeVein
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastPrism
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Angle.Train
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastWardrobeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Heng
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# The gauge of polar alignment

Work in either polar cap at fixed spectator, on overlap of
the pole and wall layers in scaled coordinates.
The gauges are `cosine` and `zeta` from the chamber; for each
of the two wall copies they measure the **relative** angle.
See ADS `rgeo` (alignment incidence) and `rell` on the pole sheet.

Here we begin with the one-cap estimates and proceed to gauges as needed
in the line tests on the pier.
We include secancy: if two incidences are sufficiently close and
the mismatch angle at both is extremely small, they must concern the
same wall copy, and along a suitable path their separation would
force a change in angle. Thus along a wall or pole ray any two close
thin crossings are extremely close. We can use either

* a polar chord: velocity almost tangent to the gnomonic plane;
  angle difference mainly from the rotation of the wall heading,
* or a steep secant: radial change detected via the rapid winding
  of the pole rays.

No requirement that the original ray through them is part of a
single active window, or even that this window is open.

Later in this file we also investigate the mixed-angle scale,
pricing the interaction of wall and pole rays, and using
the price in pen pair tests.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Angle

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped VBrace ZoomCalc.Brace

section

open Ultra ZoomCalc Set ZoomCalc.Cart ZoomCalc.BigZ DSL
open scoped Matrix

variable [Zoom]

/-! ## The overlap of interest -/

structure Port (x : V4 K) : Prop where
  radial : |x 1| ≤ 0.9
  angle : a x ∈ Icc 0.2 0.68

section
variable {x z : V4 K} {i j : Bool} {F : Fan K} {C : Conduit K}
  {p : ℝ}

theorem Port.quay (h : Port x) : x ∈ Pole.quay := ⟨h.radial, h.angle.2⟩

theorem Port.shelf_near (h : Port x) (d : size (z-x) ≤ 0.001) : z ∈ shelf := by
  change |z 1| ≤ 0.91 ∧ a z ∈ Icc 0.16 0.71
  vbrace [h.radial, h.angle, d, a_lip z x]

theorem Port.shelf (h : Port x) : x ∈ Pole.shelf :=
  ⟨by brace [h.radial], by brace [h.angle]⟩

theorem Port.overlap [GenericTheory] (h : Port x) : x ∈ Pole.overlap :=
  shelf_buffer.subset h.shelf

/-- Thin coincidence incidence in the scaled cap. -/
structure Tick (F : Fan K) (C : Conduit K) (p : ℝ) (i : Bool) (x : V4 K) : Prop where
  port : Port x
  seam : Seam F C
  nonneg : 0 ≤ p
  dot : 0 ≤ F.cosine C i x
  thin : High p (F.zeta C i x)

section
variable [GenericTheory] [ArcTheory] [ElemTheory] [IntegrationTheory]

namespace Tick
variable (h : Tick F C p i x)
include h

theorem cosine : 0.99 ≤ F.cosine C i x := by
  have k := (h.thin.mono h.nonneg).abs_lt (by zprice [] : Low 0 (0.1:K))
  apply le_of_sq_le_sq _ h.dot
  rw [eq_sub_of_add_eq (h.seam.circle i h.port.overlap)]
  brace [k]

theorem nearby (d : size (z-x) ≤ 1e-12) :
    z ∈ overlap ∧ 0.8 ≤ F.cosine C i z := by
  have hz := h.port.shelf_near (d.trans (by brace))
  refine ⟨shelf_buffer.subset hz, ?_⟩
  vbrace [h.cosine, d, h.seam.cos_lip i z hz x h.port.shelf]

theorem same (k : Tick F C p j z) (d : size (z-x) ≤ 1e-12) : j = i := by
  by_contra e
  have hj : j = !i := by cases i <;> cases j <;> first | rfl | exact (e rfl).elim
  subst j
  exact (k.seam.opposed i k.port.overlap).not_gt (by brace [(h.nearby d).2, k.cosine])

theorem unique (k : Tick F C p j x) : i = j :=
  k.same h (by rw [sub_self, size_zero]; brace)

/-- Compare along a path. The derivative is expressed as a known scalar
multiple (`D`) times a normalized direction whose angle rate is
bounded below. -/
theorem sweep (k : Tick F C p j z)
    (q w : K → V4 K) (D : K) (hx : q 0 = x) (hz : q 1 = z)
    (hq : LiftsOn q (Icc 0 1))
    (tip : ∀ t ∈ Icc 0 1, Tip t 1 q (D • w t))
    (brief : ∀ t ∈ Icc 0 1, size (q t-x) ≤ 1e-12)
    (detect : ∀ t ∈ Icc 0 1,
      q t ∈ overlap → 0.8 ≤ F.cosine C i (q t) →
      Low 0 (difZ (F.zeta C i) (q t) (w t))) :
    High p D := by
  have e := (h.same k (hz ▸ brief 1 (right_mem_Icc.mpr zero_le_one))).symm
  subst j
  have on t ht := h.nearby (brief t ht)
  have hol t ht := (h.seam.tip_zeta i (on t ht).1 0).hol
  obtain ⟨t, ht, m⟩ := mean_valueZ zero_lt_one
    ((h.seam.lifts_zeta i).comp hq (fun _ hu => (on _ hu).1)) fun t ht =>
      let s := Ioo_subset_Icc_self ht
      ((tip t s).through (hol t s)).dif
  have s := Ioo_subset_Icc_self ht
  rw [hz, hx, sub_zero, mul_one, (hol t s).difZ_dir_smul, smul_eq_mul] at m
  zprice [m, h.thin, k.thin, detect t s (on t s).1 (on t s).2]

end Tick

/-! ## Steep secants and steep derivatives -/

theorem radial_rate (h : Seam F C) (hx : x ∈ overlap)
    (hx' : 0.8 ≤ F.cosine C i x)
    (v : V4 K) (hv : size v ≤ 2) (vr : 1 ≤ v 1) :
    Low 0 (difZ (F.zeta C i) x v) := by
  zprice +sign [(h.radial i hx v hv vr hx').1]

omit [ArcTheory] [ElemTheory] [IntegrationTheory] in
private theorem normalize {v : V4 K} (h : steep v) (hv : v 1 ≠ 0) :
    ∃ u : V4 K, size u ≤ 2 ∧ 1 ≤ u 1 ∧ v 1 • u = v := by
  refine ⟨(v 1)⁻¹ • v, ?_, (inv_mul_cancel₀ hv).symm.le, smul_inv_smul₀ hv v⟩
  rw [size_smul, abs_inv, inv_mul_le_iff₀ (abs_pos.mpr hv), mul_comm]
  exact h

namespace Tick
variable (h : Tick F C p i x)
include h

theorem slope {v : V4 K} (hv : steep v) (lo : Low 0 (v 1)) :
    Low 0 (difZ (F.zeta C i) x v) := by
  obtain ⟨u, hu, r, e⟩ := normalize hv lo.ne_zero
  have k := radial_rate h.seam h.port.overlap
    ((by brace : (0.8:K) ≤ 0.99).trans h.cosine) u hu r
  rw [← e, (h.seam.tip_zeta i h.port.overlap u).hol.difZ_dir_smul, smul_eq_mul]
  zprice [lo, k]

theorem across (k : Tick F C p j z)
    (s : steep (z-x)) (d : size (z-x) ≤ 1e-12) :
    High p (size (z-x)) := by
  suffices hi : High p ((z-x) 1) by
    unfold steep at s
    zprice +sign [hi, s, size_nonneg (z-x)]
  by_cases e : (z-x) 1 = 0
  · rw [e]; exact .zero
  obtain ⟨u, hu, r, v⟩ := normalize s e
  refine h.sweep k (fun t => x + t • (z-x)) (fun _ => u) _
    (by simp) (by simp)
    ((LiftsOn.const x).add (LiftsOn.id.smul (.const _))) ?_ ?_
    (fun _ _ g b => radial_rate h.seam g b u hu r)
  · intro t _
    exact (((Tip.id t 1).smul (.const (z-x))).constAdd x).set (by rw [v]; simp)
  · intro t ht
    rw [add_sub_cancel_left, size_smul]
    brace [ht, d]

end Tick

/-! ## Polar chords -/

theorem chord_rate (h : Seam F C) (hx : x ∈ overlap)
    (hx' : 0.8 ≤ F.cosine C i x) :
    Low 0 (difZ (F.zeta C i) x (F.along x)) := by
  zprice +sign [Sizes.sign i, (h.along i hx hx').1]

omit [ArcTheory] [ElemTheory] [IntegrationTheory] in
private theorem length {b c : V4 K} {d : K}
    (e : c-b = d • (![0, 0, 0, 1] : V4 K)) :
    size (c-b) = |d| := by
  rw [e, size_smul, Sizes.four]
  simp

theorem chord_tip (h : Chamber F) {b : V4 K} (hb : b ∈ cabin) (d : K) :
    Tip b (d • (![0, 0, 0, 1] : V4 K)) F.Z (d • F.along (F.Z b)) := by
  rw [Fan.along, h.left hb, Fan.V, ← (h.hol hb).difZ_dir_smul]
  exact Tip.ofHol (h.hol hb) _

theorem Tick.chord {b c : V4 K} (h : Tick F C p i (F.Z b)) (k : Tick F C p j (F.Z c))
    (hb : b ∈ cabin) (hc : c ∈ cabin)
    {D : K} (e : c-b = D • (![0, 0, 0, 1] : V4 K))
    (d : |D| ≤ 1e-20) :
    High p D := by
  let g (t : K) := b + t • (c-b)
  have m : MapsTo g (Icc 0 1) cabin := fun t => cabin_solid c hc b hb t
  refine h.sweep k (fun t => F.Z (g t)) (fun t => F.along (F.Z (g t))) _
    (by simp [g]) (by simp [g])
    (h.seam.lifts.comp ((LiftsOn.const b).add (LiftsOn.id.smul (.const _))) m)
    ?_ ?_ (fun _ _ => chord_rate h.seam)
  · intro t ht
    exact ((((Tip.id t 1).smul (.const (c-b))).constAdd b).set
      (by rw [← e]; simp)).thenTip (chord_tip h.seam.toChamber (m ht) D)
  · intro t ht
    refine (h.seam.z_lip _ (m ht) b hb).trans ?_
    rw [show g t - b = t • (c-b) by exact add_sub_cancel_left ..,
      size_smul, length e]
    brace [ht, d]

/-! ## The wake test -/

/-- Steep and with radial component of valuation zero. -/
structure Hook (v : V4 K) : Prop where
  sharp : steep v
  radial : ExactPrice 0 (v 1)

namespace Hook

variable {v : V4 K}

/-- The winding chart's tile coordinate also detects such a velocity. -/
theorem decode (k : Hook v) (h : Chamber F) (hx : x ∈ deck) :
    ExactPrice 0 (difZ F.decode x v 1) := by
  have p := (h.radial_decode hx v).trans
    (mul_le_mul_of_nonneg_left k.sharp (by brace))
  have q := (abs_abs_sub_abs_le_abs_sub (difZ F.decode x v 1) (v 1)).trans p
  have limits : |difZ F.decode x v 1| ≤ 2 * |v 1| ∧
      |v 1| ≤ 2 * |difZ F.decode x v 1| := by
    constructor <;> linarith only [(abs_le.mp q).1, (abs_le.mp q).2]
  zprice +sign [k.radial, limits.1, limits.2]

omit [ArcTheory] [ElemTheory] [IntegrationTheory] in
theorem shrink {d : K} (hd : ExactPrice 0 d) (k : Hook (d • v)) : Hook v := by
  have s := k.sharp
  rw [steep, size_smul, Pi.smul_apply, smul_eq_mul, abs_mul, mul_left_comm,
    mul_le_mul_iff_right₀ (abs_pos.mpr hd.ne_zero)] at s
  exact ⟨s, by zprice [hd, show ExactPrice 0 (d * v 1) from k.radial]⟩

end Hook

variable {B : Bay K} {β : ℝ}

omit [GenericTheory] [ArcTheory] [ElemTheory] [IntegrationTheory] in
theorem exact_tenth (h : Lode.Temper B β)
    {d} (hd : |d| ∈ Icc (B.p^10) (1/B.p^10)) :
    ExactPrice 0 d := by
  zprice +sign [hd.1, hd.2, h.p, h.grain]

omit [IntegrationTheory] in
/-- A wall velocity, put in cap coordinates. -/
theorem wake (h : Lode.Temper B β) (hx : 0 < B.r (x 1))
    {v : V4 K} {H : V2 K} (w : wakes B x H v) (s : size H ≤ 1) :
    Hook (difZ (B.cap gloss) (B.cart gloss x) v) := by
  obtain ⟨d, hd, t, ht, j, hj, u, hu, e⟩ := w
  have ed : ExactPrice 0 d := by
    zprice +sign [hd.1, hd.2, h.p, h.grain]
  apply Hook.shrink ed
  have yn : 0 < B.orient (B.cart gloss x) 3 := by
    rw [Bay.orient_cart_third]
    exact div_pos hx (secant_pos _)
  rw [← (B.cap_hol _ yn).difZ_dir_smul, e, B.dif_cap _ _ yn, h.pull_velocity x _ hx,
    Bay.scale, put_time, put_one, y_put, mul_div_mul_left _ _ h.s.ne']
  constructor
  · rw [steep, put_one, Sizes.four, put_one]
    refine max_le ?_ (max_le (le_mul_of_one_le_left (abs_nonneg _) (by brace)) ?_) <;>
      vbrace expanding [Bay.h] [s, ht, hj, hu, h.ee.symm] h.small_e
  · rw [put_one]
    zprice +sign [hj.1, hj.2, h.coin_h]

/-! ## Back to unscaled chord parameter -/

omit [GenericTheory] [ArcTheory] [ElemTheory] [IntegrationTheory] in
theorem chord_velocity (B : Bay K) :
    B.dcoord (0, 1) =
    (B.unit gloss)⁻¹ • (![0, 0, 0, 1] : V4 K) :=
  ext4 (by exact (mul_zero _).symm)
    ((zero_div _).trans (mul_zero _).symm)
    ((zero_div _).trans (mul_zero _).symm)
    ((one_div _).trans (mul_one _).symm)

theorem guided (h : Chamber F) (hb : F.bay.Positive)
    {u : Coord K} (hmem : F.bay.normCoord gloss u ∈ cabin) :
    Tip u (0, 1) (fun a => F.bay.cap gloss (F.guide.Z a))
      ((F.bay.unit gloss)⁻¹ • F.along (F.Z (F.bay.normCoord gloss u))) := by
  have t := (Tip.id u (0, 1)).coord F.bay
  rw [chord_velocity] at t
  apply (t.thenTip (chord_tip h hmem _)).congr
  exact Filter.Eventually.of_forall fun a =>
    congrArg (F.bay.cap gloss) (congrArg F.guide.Z (hb.param_normCoord a))

omit [GenericTheory] [ArcTheory] [ElemTheory] [IntegrationTheory] in
private theorem vertical (l : Launch K) (t s : K) :
    withLast l t - withLast l s = (t-s) • (![0, 0, 0, 1] : V4 K) := by
  funext i
  fin_cases i <;> simp [withLast]

theorem polar_secant (hb : Lode.Temper B β)
    {l : Launch K} {s t : K}
    (h : Tick F C p i (F.Z (B.normCoord gloss (l, s))))
    (k : Tick F C p j (F.Z (B.normCoord gloss (l, t))))
    (hs : B.normCoord gloss (l, s) ∈ cabin) (ht : B.normCoord gloss (l, t) ∈ cabin)
    (d : |t-s| ≤ B.p^30) : High p (t-s) := by
  have small : |(t-s)/B.unit gloss| ≤ 1e-20 := by
    change |(t-s)/(B.p * K.sqrt 3)| ≤ 1e-20
    brace [d, hb.ee.symm] hb.small_e
  have e : B.normCoord gloss (l, t) - B.normCoord gloss (l, s) =
      ((t-s)/B.unit gloss) • (![0, 0, 0, 1] : V4 K) :=
    by rw [sub_div]; exact vertical (B.normLabel l) _ _
  zprice [h.chord k hs ht e small, hb.coin_unit]

end

/-! ## Through a valuation width -/

structure Inlet (F : Fan K) (C : Conduit K) (x : V4 K) : Prop extends Port x where
  seam : Seam F C
  field : Hol F.Z (disc 0 (F.decode x))
  wall (i : Bool) : Hol (C.H i) (disc 0 x)

namespace Inlet
variable [GenericTheory] [ArcTheory] [ElemTheory] [IntegrationTheory]
variable (h : Inlet F C x)
include h

omit [ArcTheory] [ElemTheory] [IntegrationTheory] in
theorem box : disc 0 x ⊆ hold :=
  deck_disc h.toPort.overlap.1

theorem swirl : Swirl (around 0 x) 0 F.decode where
  hol {f} hf hm :=
    Chamber.arc_decode (fun _ => F) (fun _ _ => h.seam.toChamber)
      (fun _ ht => h.box (hm ht))
      (h.seam.disc_decode (h.box mem_disc_self))
      (fun _ ht => by rw [h.seam.right (h.box mem_disc_self)]; exact hm ht)
      hf (fun _ av => h.field av)
  moves {z} hz := high_by (mem_disc.mp hz) (by zprice [])
    (h.seam.decode_lip z (h.box hz) x (h.box mem_disc_self))

theorem along : Swirl (around 0 x) 0 F.along where
  hol := h.swirl.thenHol (h.field.hol_difZ_const (.disc ..) _)
  moves hz := h.seam.high_v (h.seam.mem (h.box hz)) (h.seam.mem (h.box mem_disc_self))
    (h.swirl.moves hz)

theorem aim : Quiet (around 0 x) 0 F.aim := by
  have hx := h.box mem_disc_self
  have k := (h.along.quiet le_rfl (price_size.mp
    ((Price.ofNat 2).of_le (size_nonneg _) (h.seam.along_bounds hx).1))).yTail
  have lo : Low 0 (gloss.norm (y (F.along x))) := by
    have b : 0.5 ≤ gloss.norm (y (F.along x)) := by brace [h.seam.speed hx]
    zprice +sign [b]
  have sq : Low 0 (y (F.along x) ⬝ᵥ y (F.along x)) := by
    rw [← norm_sq]
    zprice [lo]
  exact (((k.dot2 k).sqrt sq).inv lo).smul k

omit [ArcTheory] [ElemTheory] [IntegrationTheory] in
theorem shelf (d : High 0 (z-x)) : z ∈ Pole.shelf :=
  h.shelf_near (small_by d (by zprice []) (by brace))

theorem other (i) : Quiet (around 0 x) 0 (C.H i) where
  hol := h.wall i
  moves hz := high_by (mem_disc.mp hz) (by zprice [])
    (h.seam.wall.h_lip i _ (shelf_bank (h.shelf hz)) x (shelf_bank h.toPort.shelf))
  nonneg := le_rfl
  price := price_size.mp (Price.one.of_le (size_nonneg _)
    (h.seam.wall.point i x h.toPort.overlap.2).h_size)

theorem wet (i) : Hol (F.zeta C i) (disc 0 x) ∧ Hol (F.cosine C i) (disc 0 x) :=
  ⟨(h.aim.dot2 (h.other i).turn).hol, (h.aim.dot2 (h.other i)).hol⟩

end Inlet
end

/-! ## Putting the two caps together -/

open Room Room.Polaris

def side (X : V4 K) : Bool :=
  if X 3 < 0 then true else false

structure Gauge where
  F : Bool → Fan K
  C : Bool → Conduit K

namespace Gauge
variable (G : Gauge)

abbrev bay (b) := (G.F b).bay
abbrev cap (b) := (G.bay b).cap gloss

def z (i : Bool) (X : V4 K) :=
  let b := side X
  (G.F b).zeta (G.C b) i (G.cap b X)

def dot (i : Bool) (X : V4 K) :=
  let b := side X
  (G.F b).cosine (G.C b) i (G.cap b X)

/-- Work at an active position X and cap b. -/
structure Bank (P : Pier) (b : Bool) (X : V4 K) : Prop
    extends Inlet (G.F b) (G.C b) (G.cap b X) where
  north : 2 ≤ (G.bay b).orient X 3
  cap_hol : Hol (G.cap b) (disc 0 X)
  high {u Y} : 0 ≤ u → Y ∈ P.box u X → High u (G.cap b Y - G.cap b X)
  cost {v : V4 K} : Price 0 v → Price 0 ((AxK.dr X ⬝ᵥ v) / P.s) →
    Price 0 (difZ (G.cap b) X v)
  outward : Hook (difZ (G.cap b) X (P.s • AxK.dr X))

structure SetAt (P : Pier) : Prop where
  z : P.lines.z = G.z
  dot : P.lines.dot = G.dot
  south (b) : (G.bay b).south = b
  temper (b) : ∃ β, Lode.Temper (G.bay b) β
  seam (b) : Seam (G.F b) (G.C b)
  bank {b X} : X ∈ P.lines.active → side X = b → G.Bank P b X

variable {G} {P : Pier} {X Y : V4 K} {i j b : Bool}

theorem Bank.pos (h : G.Bank P b X) : 0 < (G.bay b).orient X 3 :=
  (by brace : (0:K) < 2).trans_le h.north

/-- Lifting through the cap choice. -/
private theorem paste {f : Bool → V4 K → K} {S : Set (V4 K)}
    (h : ∀ b, LiftsOn (f b) {x ∈ S | side x = b})
    (far : ∀ X ∈ S, 2 ≤ |X 3|) :
    LiftsOn (fun X => f (side X) X) S := by
  obtain ⟨l, r⟩ := h true
  obtain ⟨u, q⟩ := h false
  refine ⟨fun X : V4 ℝ => if X 3 < 0 then l X else u X, fun X hX Y e => ?_⟩
  change Reads (f (side X) X) _
  have ne : X 3 ≠ 0 := abs_pos.mp ((by brace : (0:K)<2).trans_le (far X hX))
  rcases lt_or_gt_of_ne ne with neg | pos
  · have b : side X = true := ite_eq_left neg
    rw [b]
    exact (r ⟨hX, b⟩ e).congr (((e 3).ev_lt .zero neg).mono (fun g => (ite_eq_left g).symm))
  · have b : side X = false := ite_eq_right pos.not_gt
    rw [b]
    exact (q ⟨hX, b⟩ e).congr (((e 3).ev_pos pos).mono (fun g => (ite_eq_right g.not_gt).symm))

theorem side_near {B : Bay K} (north : 2 ≤ B.orient X 3) (d : High 0 (Y-X)) :
    side Y = B.south := by
  have n := (d.apply 3).abs_lt (by zprice [] : Low 0 (1:K))
  rw [Pi.sub_apply] at n
  unfold Bay.orient at north
  cases hs : B.south
  · rw [hs, ite_eq_right (by decide)] at north
    exact ite_eq_right (not_lt.mpr (by brace [north, n]))
  · rw [hs, ite_eq_left rfl] at north
    change 2 ≤ - X 3 at north
    exact ite_eq_left (by brace [north, n])

namespace SetAt
variable (h : G.SetAt P)
include h

theorem eq_z (hb : side X = b) (i : Bool) :
    P.lines.z i X = (G.F b).zeta (G.C b) i (G.cap b X) := by
  rw [h.z, Gauge.z, hb]

theorem eq_dot (hb : side X = b) (i : Bool) :
    P.lines.dot i X = (G.F b).cosine (G.C b) i (G.cap b X) := by
  rw [h.dot, Gauge.dot, hb]

theorem side_near (k : G.Bank P b X) (d : High 0 (Y-X)) :
    side Y = b :=
  (Gauge.side_near k.north d).trans (h.south b)

theorem side_bank (k : G.Bank P b X) : side X = b :=
  h.side_near k mem_disc_self

theorem pos (b : Bool) : (G.bay b).Positive :=
  (h.temper b).choose_spec.toPositive

theorem cart (k : G.Bank P b X) :
    X = (G.bay b).cart gloss (G.cap b X) :=
  ((h.pos b).cart_cap X k.pos).symm

theorem height (X) (hx : X ∈ P.lines.active) : 2 ≤ |X 3| := by
  have p := (h.bank hx rfl).north
  unfold Bay.orient at p
  split at p
  · exact le_trans p (neg_le_abs _)
  · exact le_trans p (le_abs_self _)

theorem lifts_cap (b : Bool) : LiftsOn (G.cap b) {X ∈ P.lines.active | side X = b} :=
  let ⟨_, l⟩ := (G.bay b).exists_link
  ⟨_, (l.cap (h.pos b)).mono fun _ hx => (h.bank hx.1 hx.2).pos.ne'⟩

theorem hot (k : G.Bank P b X) (t : P.Hot i X) :
    Tick (G.F b) (G.C b) 0 i (G.cap b X) where
  port := k.toPort
  seam := k.seam
  nonneg := le_rfl
  dot := (h.eq_dot (h.side_bank k) i) ▸ t.1
  thin := (h.eq_z (h.side_bank k) i) ▸ t.2

variable [GenericTheory] [ArcTheory] [ElemTheory] [IntegrationTheory]

theorem pair (hx : X ∈ P.lines.active) (i : Bool) :
    (P.lines.dot i X)^2 + (P.lines.z i X)^2 = 1 := by
  rw [h.eq_dot rfl, h.eq_z rfl]
  exact (h.seam _).circle i (h.bank hx rfl).overlap

theorem unique (hx : X ∈ P.lines.active) (t : P.Hot i X) (t' : P.Hot j X) : i = j :=
  let k := h.bank hx rfl
  (h.hot k t).unique (h.hot k t')

theorem lifts (i : Bool) :
    LiftsOn (P.lines.z i) P.lines.active ∧ LiftsOn (P.lines.dot i) P.lines.active := by
  rw [h.z, h.dot]
  exact ⟨paste (fun b => ((h.seam b).lifts_zeta i).comp (h.lifts_cap b)
      (fun _ hx => (h.bank hx.1 hx.2).overlap)) h.height,
    paste (fun b => ((h.seam b).lifts_cos i).comp (h.lifts_cap b)
      (fun _ hx => (h.bank hx.1 hx.2).overlap)) h.height⟩

theorem wet {u} (hu : 0 ≤ u) (i : Bool) (hx : X ∈ P.lines.active) :
    Hol (P.lines.z i) (P.box u X) ∧ Hol (P.lines.dot i) (P.box u X) := by
  have k := h.bank hx rfl
  have hw := k.wet i
  have hc := k.cap_hol.mono (show P.box u X ⊆ _ from fun _ hy => hy.1.mono hu)
  have hm : MapsTo (G.cap (side X)) (P.box u X) (disc 0 (G.cap (side X) X)) :=
    fun _ hy => (k.high hu hy).mono hu
  exact ⟨(hw.1.comp hc hm).congr (fun _ hy => (h.eq_z (h.side_near k (hy.1.mono hu)) i).symm),
    (hw.2.comp hc hm).congr (fun _ hy => (h.eq_dot (h.side_near k (hy.1.mono hu)) i).symm)⟩

theorem move {u} (hu : 0 ≤ u) (i : Bool) (hx : X ∈ P.lines.active) (hy : Y ∈ P.box u X) :
    High u (P.lines.z i Y - P.lines.z i X) ∧ High u (P.lines.dot i Y - P.lines.dot i X) := by
  have k := h.bank hx rfl
  have r := k.high hu hy
  have s := h.side_near k (hy.1.mono hu)
  have m := k.shelf (r.mono hu)
  rw [h.eq_z s, h.eq_z rfl, h.eq_dot s, h.eq_dot rfl]
  exact ⟨high_by r (by zprice []) (k.seam.zeta_lip i _ m _ k.toPort.shelf),
    high_by r (by zprice []) (k.seam.cos_lip i _ m _ k.toPort.shelf)⟩

theorem tip (k : G.Bank P b X) (i : Bool) (v) :
    Tip X v (P.lines.z i)
      (difZ ((G.F b).zeta (G.C b) i) (G.cap b X) (difZ (G.cap b) X v)) :=
  ((Tip.ofHol ((G.bay b).cap_hol X k.pos) v).through
    (k.seam.tip_zeta i k.overlap 0).hol).congr <|
      (Filter.eventually_mem_set.mpr (disc_mem_nhdsZ 0)).mono fun _ d =>
        (h.eq_z (h.side_near k d) i).symm

/-- Lines for the pier. -/
theorem line {u} (hu : 0 ≤ u)
    (region : P.slab ⊆ P.lines.region)
    (active : ∀ X ∈ P.slab, X ∈ P.lines.active ↔ LEstd (0.225 * P.p) (Polaris.u X)) :
    P.LineOK u where
  region := region
  active := active _
  z i := ⟨(h.lifts i).1.mono inter_subset_right, fun hx => (h.wet hu i hx.2).1⟩
  dot i := ⟨(h.lifts i).2.mono inter_subset_right, fun hx => (h.wet hu i hx.2).2⟩
  pair i {x} hx := (add_comm ..).trans (h.pair hx.2 i)
  slope i {x} hx {v} p q := by
    have k := h.bank hx.2 rfl
    rw [(h.tip k i v).val]
    refine price_by (k.cost p q) (by zprice [] : Price 0 (210000:K))
      (Pole.dif_bound (k.seam.tip_zeta i k.overlap 0).hol (fun w s => ?_) _)
    rw [Sizes.scalar]
    exact (k.seam.bound i k.overlap w (s.trans (by brace))).2
  radial {x i} hx t := by
    have k := h.bank hx.2 rfl
    rw [(h.tip k i _).val]
    exact (h.hot k t).slope k.outward.sharp k.outward.radial.low
  disjoint hx := h.unique hx.2

end SetAt

variable [Request] [Design] [Block]

omit [Request] [Design] [Block] in
theorem box_pace {x y : Pin} (d : P.lines.frame.pace x y) :
    y.2 ∈ P.box P.lines.frame.T x.2 := by
  refine ⟨d.1.snd, ?_⟩
  rw [Pier.R, Pier.R, ← sub_div, sub_sub_sub_cancel_right]
  exact d.2

namespace SetAt
variable (h : G.SetAt P)
include h

variable [GenericTheory] [ArcTheory] [ElemTheory] [IntegrationTheory]

/-- Lines for probe secancy. -/
theorem mark (u : P.lines.frame.T = s 302) : Wax.VeinMark P where
  pair i _ hx := h.pair hx i
  unique _ hx := h.unique hx
  hol i _ hx :=
    (h.wet (by rw [u]; positivity) i hx).1.comp Hol.id.snd
      (fun _ => box_pace)
  move i _ _ hx d :=
    let e : 0 ≤ P.lines.frame.T := by rw [u]; positivity
    let k := h.move e i hx (box_pace d)
    ⟨u ▸ k.1, k.2.mono e⟩

end SetAt

/-! ## Reading secancy for either family -/

variable {f : Half K} {l : Launch K} {r t : K}

abbrev lit (f : Half K) (u) := Stave.Bright (f.light u)

def Gleam (f : Half K) : Prop :=
  ∀ u, lit f u → HolAt f.win.pos u

/-- Following the polar fan in a fixed cap. -/
structure Follows (F : Fan K) (f : Half K) (u : Coord K) : Prop where
  side : Angle.side (f.win.pos u) = F.bay.south
  mem : F.bay.normCoord gloss u ∈ cabin
  like : f.win.pos =ᶠ[nhdsZ u] F.guide.Z

structure Station (G : Gauge) (P : Pier) : Prop extends SetAt G P where
  copy (b b' : Bool) : G.bay b' = { G.bay b with south := b' }
  radius : ∃ d : ℝ, 0 < d ∧ ∀ b, K.real d ≤ (G.bay b).p^30

theorem light (t : Wax.hit P f l i r) : 0 < f.light (l, r) :=
  let ⟨_, hp, le⟩ := t.2.1
  ((map_zero K.real).symm.trans_lt (K.real_strictMono hp)).trans_le le

namespace Station
variable (h : G.Station P)
include h

theorem tick (k : G.Bank P b (f.win.pos (l, r))) (t : Wax.hit P f l i r) :
    Tick (G.F b) (G.C b) (s 302) i (G.cap b (f.win.pos (l, r))) where
  port := k.toPort
  seam := k.seam
  nonneg := by positivity
  dot := (h.eq_dot (h.side_bank k) i) ▸ t.2.2.1
  thin := (h.eq_z (h.side_bank k) i) ▸ t.2.2.2

variable [GenericTheory] [ArcTheory] [ElemTheory] [IntegrationTheory]

theorem hit_rate (g : Gleam f) (k : G.Bank P b (f.win.pos (l, r)))
    (t : Wax.hit P f l i r) :
    difZ (fun u => P.lines.z i (f.win.pos (l, u))) r 1 =
    difZ ((G.F b).zeta (G.C b) i) (G.cap b (f.win.pos (l, r)))
      (difZ (G.cap b) (f.win.pos (l, r)) (difZ f.win.pos (l, r) (0, 1))) :=
  ((((Tip.const l).pair (.id r 1)).through (g _ t.2.1)).thenTip (h.tip k i _)).val

variable {m sh : Bool}

/-- Secancy through wall contacts. -/
theorem wall (g : Gleam f) (w : ∀ b, Sounds (G.bay b) (G.C b) m f sh) :
    Wax.VeinCross P f l where
  transverse {i r} t := by
    let b := side (f.win.pos (l, r))
    let k : G.Bank P b _ := h.bank t.1 rfl
    have a := (w b).angle (.inl (light t)) k.quay (h.cart k)
    have px : 0 < (G.bay b).r (G.cap b (f.win.pos (l, r)) 1) := by
      rw [(h.pos b).r_cap]
      exact k.pos.trans_le ((G.bay b).radius_ge _)
    have d := wake (h.temper b).choose_spec px a.2.1
      (k.seam.wall.point m _ k.overlap.2).h_size
    rw [← h.cart k] at d
    rw [h.hit_rate g k t]
    exact (h.tick k t).slope d.sharp d.radial.low
  secant := by
    obtain ⟨d, p, z⟩ := h.radius
    refine ⟨d, p, ?_⟩
    intro i r j s a c small _
    let b := side (f.win.pos (l, s))
    let k : G.Bank P b _ := h.bank c.1 rfl
    have hb : side (f.win.pos (l, r)) = b := by
      have j' := h.bank a.1 rfl
      apply Eq.trans _ (h.south b)
      exact (w b).same_cap (.inl (light c)) k.quay (h.cart k) (light a) j'.quay
        ((h.cart j').trans (by rw [← h.copy]))
    have j' := h.bank a.1 hb
    have test := (w b).brief (light c) (light a) k.quay (h.cart k)
      j'.quay (h.cart j') (small.trans (z b))
    have hi := (h.tick k c).across (h.tick j' a) test.1 test.2.2
    zprice +sign [hi, test.2.1, (h.temper b).choose_spec.grain, (h.pos b).p]

end Station

omit [Request] [Design] [Block] in
theorem Follows.pos {J : Fan K} {u : Coord K}
    (h : Follows J f u) (pos : J.bay.Positive) :
    J.Z (J.bay.normCoord gloss u) = J.bay.cap gloss (f.win.pos u) := by
  rw [Fan.Z, pos.param_normCoord, show f.win.pos u = _ from h.like.choose_spec mem_disc_self]

variable [GenericTheory] [ArcTheory] [ElemTheory] [IntegrationTheory]

omit [Request] [Design] [Block] in
theorem Follows.velocity {J : Fan K} {u : Coord K}
    (h : Follows J f u) (pos : J.bay.Positive) (c : Chamber J)
    (north : 0 < J.bay.orient (f.win.pos u) 3) (hol : HolAt f.win.pos u) :
    difZ (J.bay.cap gloss) (f.win.pos u) (difZ f.win.pos u (0, 1)) =
    (J.bay.unit gloss)⁻¹ • J.along (J.bay.cap gloss (f.win.pos u)) := by
  have t := guided c pos h.mem
  rw [h.pos pos] at t
  exact ((Tip.ofHol hol (0, 1)).through (J.bay.cap_hol _ north)).val.symm.trans
    (t.congr (h.like.symm.mono fun _ e => congrArg (J.bay.cap gloss) e)).val

namespace Station
variable (h : G.Station P)
include h

/-- Secancy through polar contacts. -/
theorem pole (g : Gleam f) (follows : ∀ u, lit f u → Follows (G.F b) f u) :
    Wax.VeinCross P f l where
  transverse {i r} t := by
    have p := follows _ t.2.1
    have k := h.bank t.1 (p.side.trans (h.south b))
    have lo := chord_rate k.seam k.overlap
      ((by brace : (0.8:K) ≤ 0.99).trans (h.tick k t).cosine)
    rw [h.hit_rate g k t,
      p.velocity (h.pos b) k.seam.toChamber k.pos (g _ t.2.1),
      (k.seam.tip_zeta i k.overlap 0).hol.difZ_dir_smul, smul_eq_mul]
    zprice [lo, (h.temper b).choose_spec.coin_unit]
  secant := by
    obtain ⟨d, p, z⟩ := h.radius
    refine ⟨d, p, ?_⟩
    have visit {i r} (t : Wax.hit P f l i r) : Tick (G.F b) (G.C b) (s 302) i
        ((G.F b).Z ((G.bay b).normCoord gloss (l, r))) := by
      have e := follows _ t.2.1
      rw [e.pos (h.pos b)]
      exact h.tick (h.bank t.1 (e.side.trans (h.south b))) t
    intro i r j s a c small _
    exact polar_secant (h.temper b).choose_spec (visit c) (visit a)
      (follows _ c.2.1).mem (follows _ a.2.1).mem (small.trans (z b))

end Station
end Gauge
end

/-!
# The mixed-angle scale

Work where a wall ray meets a pole ray. The scale of their separation is

`spin + difference in angular directions`,

and the order of the ring (background quadratic form, directions time
normalized) is this scale **squared**. This includes through alignment
of the gnomonic headings.

Here we do the direction estimate in the cap frame: take velocities
normalized so that their gnomonic projections have length 1. The radial
components give quantitative separation, on the spin scale, even after
normalization by time. Thus the scale isn't higher than what one sees
on directions. Conversely, the scale controls all spatial components of
the velocity difference; then solve for time by regularity of the null
equation (using a polarization). This works also when the rays are shot
with slightly different metrics.

Then:

* At mixed meetings: price the real interaction; in particular,
  read the chime with the chart decoder via the chamber.
* The meter criterion: going from pointwise estimates and
  propagation to year pair and probe tests.

See ADS `rgeo` on polar rays and angular alignment.
-/

section
open Ultra ZoomCalc Set ZoomCalc.Cart ZoomCalc.BigZ
open scoped Matrix

variable [Zoom]

namespace Wedge

variable {α β : ℝ}

/-! ## Physical measurements

`Roost`: a point in a cap near the pole. Here we can
price velocities in the unscaled spherical frame or
Cartesian frame, interchangeably.
-/

structure Roost (B : Bay K) (x : V4 K) (β : ℝ) : Prop where
  temper : Lode.Temper B β
  box : |x 1| ≤ 1 ∧ a x ≤ 1

variable {B : Bay K} {x : V4 K}

namespace Roost
variable (h : Roost B x β)
include h

theorem range : B.r (x 1) ∈ Icc 2.99 3.01 := by
  unfold Bay.r Bay.R Bay.h rp
  brace [h.box, h.temper.ee.symm] h.temper.small_e h.temper.small_s

theorem pos : 0 < B.r (x 1) := by brace [h.range]

theorem transverse : size (B.p • y x) ≤ 0.01 := by
  vbrace [h.box, h.temper.ee.symm] h.temper.small_e

theorem height : 2 ≤ B.orient (B.cart gloss x) 3 := by
  rw [Bay.orient_cart_third]
  vbrace [h.range, h.transverse]

theorem unit_forward (v : V4 K) (hv : size v ≤ 1) :
    size (B.velocity gloss x v) ≤ 100 := by
  unfold Bay.velocity
  vbrace [hv, h.range, h.transverse, Sizes.sign B.south]

theorem unit_backward (v : V4 K) (hv : size v ≤ 1) :
    size (B.pull (B.cart gloss x) v) ≤ 100 := by
  let X := B.cart gloss x
  have hx : gloss.radius X ∈ Icc 2.99 3.01 :=
    B.radius_cart x h.pos.le ▸ h.range
  have hp : 2 ≤ B.orient X 3 := h.height
  change size (B.pull X v) ≤ 100
  unfold Bay.pull radial Bay.twist
  vbrace [hx, hp, hv, Sizes.sign B.south]

variable [ArcTheory] [ElemTheory] [GenericTheory]

theorem forward (v) : size (B.velocity gloss x v) ≤ 100 * size v := by
  obtain rfl | hv := eq_or_ne v 0
  · rw [show B.velocity gloss x 0 = 0 from
      (h.temper.velocityLinear x).map_zero, size_zero, mul_zero]
  have p := size_pos.mpr hv
  have k := h.unit_forward ((size v)⁻¹ • v) (by
    rw [size_smul, abs_of_pos (inv_pos.mpr p), inv_mul_cancel₀ p.ne'])
  rwa [h.temper.velocity_smul, size_smul, abs_of_pos (inv_pos.mpr p),
    inv_mul_le_iff₀ p, mul_comm] at k

theorem backward (v) : size v ≤ 100 * size (B.velocity gloss x v) := by
  obtain e | e := eq_or_ne (B.velocity gloss x v) 0
  · have ev : v = 0 := by
      have z : B.velocity gloss x 0 = 0 := (h.temper.velocityLinear x).map_zero
      exact ((h.temper.pull_velocity x v h.pos).symm.trans
        (congrArg _ (e.trans z.symm))).trans (h.temper.pull_velocity x 0 h.pos)
    rw [e, ev, size_zero, mul_zero]
  let d := size (B.velocity gloss x v)
  have p : 0 < d := size_pos.mpr e
  have k := h.unit_backward (B.velocity gloss x (d⁻¹ • v)) (by
    rw [h.temper.velocity_smul, size_smul, abs_of_pos (inv_pos.mpr p)]
    exact (inv_mul_cancel₀ p.ne').le)
  rwa [h.temper.pull_velocity x _ h.pos, size_smul, abs_of_pos (inv_pos.mpr p),
    inv_mul_le_iff₀ p, mul_comm] at k

theorem price_iff (v) : Price α (B.velocity gloss x v) ↔ Price α v :=
  ⟨fun e => price_by e (by zprice []) (h.backward v),
    fun e => price_by e (by zprice []) (h.forward v)⟩

end Roost

/-! ## Gnomonic arrows -/

def project (v : V4 K) := (v 0)⁻¹ • v

structure Arrow where
  t : K
  j : K
  u : V2 K

namespace Arrow

def components (a : Arrow) (B : Bay K) := put a.t (B.s * a.j) a.u

def speed (a : Arrow) (B : Bay K) (x : V4 K) :=
  B.velocity gloss x (a.components B)

/-- Velocity divided by its Cartesian time component. -/
def dir (a : Arrow) (B : Bay K) (x : V4 K) :=
  project (a.speed B x)

structure Valid (a : Arrow) : Prop where
  time : a.t ∈ Icc 2 10
  radial : |a.j| ≤ 1
  unit : a.u ⬝ᵥ a.u = 1

theorem time (a : Arrow) (B x) : a.speed B x 0 = bitSign B.south * a.t := by
  dsimp only [speed, Bay.velocity]
  rw [Sizes.orient]
  rfl

namespace Valid
variable {a : Arrow} (ha : a.Valid)
include ha

theorem exact : ExactPrice 0 a.t := by
  zprice +sign [ha.time.1, ha.time.2]

theorem clock (B x) : ExactPrice 0 (a.speed B x 0) := by
  rw [Arrow.time]
  zprice [ha.exact, Sizes.sign B.south]

theorem components [GenericTheory] (h : Roost B x β) : Price 0 (a.components B) := by
  have p : Price 0 a.j := by zprice +sign [ha.radial]
  have q : Price 0 a.u :=
    price_size.mp (Price.one.of_le (size_nonneg _) (unit_size ha.unit))
  unfold Arrow.components put
  zprice [h.temper.cost, h.temper.beta, p, q, ha.exact]

theorem price [GenericTheory] [ArcTheory] [ElemTheory] (h : Roost B x β) :
    Price 0 (a.speed B x) :=
  (h.price_iff _).mpr (ha.components h)

end Valid
end Arrow

/-- The null relation and time-energy estimate used below.
`v` will be an arrow velocity. -/
structure Flux (g : KMat 4 4) (v : V4 K) : Prop where
  symm : g.IsSymm
  price : Price 0 g
  null : v ⬝ᵥ (g *ᵥ v) = 0
  energy : (g *ᵥ v) 0 / v 0 ∈ Icc (-0.35) (-0.32)

structure Crossing (B : Bay K) (x : V4 K) (β : ℝ)
    (a b : Arrow) (g g' : KMat 4 4) : Prop extends Roost B x β where
  pole : a.Valid
  wall : b.Valid
  shallow : |a.j| ≤ 1e-11
  steep : b.j ≥ 1e-7
  flux : Flux g (a.speed B x)
  other : Flux g' (b.speed B x)
  close : Price β (g'-g)

variable {g g' : KMat 4 4}

private theorem polarize {v w : V4 K} (h : Flux g v) (h' : Flux g' w) :
    (v-w) ⬝ᵥ ((g *ᵥ v) + (g' *ᵥ w)) = v ⬝ᵥ ((g'-g) *ᵥ w) := by
  have e : w ⬝ᵥ (g *ᵥ v) = v ⬝ᵥ (g *ᵥ w) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, h.symm.eq, dotProduct_comm]
  simp only [sub_dotProduct, dotProduct_add, e, Matrix.sub_mulVec,
    dotProduct_sub, h.null, h'.null]
  abel

private theorem price_project_sub {v w : V4 K}
    (hv : Price 0 v) (lv : ExactPrice 0 (v 0)) (lw : ExactPrice 0 (w 0))
    (h : Price α (v-w)) :
    Price α (project v - project w) := by
  have p : Price α ((v 0)⁻¹ - (w 0)⁻¹) := by
    rw [inv_sub_inv lv.ne_zero lw.ne_zero]
    zprice [show Price α (w 0 - v 0) from h.sub_symm 0, lv, lw]
  unfold project
  rw [← sub_add_sub_cancel _ ((w 0)⁻¹ • v), ← sub_smul, ← smul_sub]
  zprice [hv, h, lw, p]

private def dt (t : K) : V4 K := ![t, 0, 0, 0]

private theorem velocity_dt (B : Bay K) (x) (t : K) :
    B.velocity gloss x (dt t) = dt (bitSign B.south * t) := by
  have e : y (dt t) = 0 := ext2 rfl rfl
  simp only [Bay.velocity, e, dotProduct_zero]
  cases hs : B.south <;> simp [Bay.orient, hs, dt, bitSign]

private theorem solve {v w : V4 K} {t : K}
    (hv : Price 0 v) (hw : Price 0 w)
    (h : Flux g v) (h' : Flux g' w) (close : Price α (g'-g))
    (energy : Low 0 ((g *ᵥ v + g' *ᵥ w) 0))
    (spatial : Price α ((v-w) - dt t)) : Price α (v-w) := by
  let p := g *ᵥ v + g' *ᵥ w
  have hp : Price 0 p := by unfold p; zprice [hv, hw, h.price, h'.price]
  have hp₁ : Price α ((v-w) ⬝ᵥ p) := by
    unfold p
    rw [polarize h h']
    zprice [close, hv, hw]
  have hp₂ : Price α (((v-w) - dt t) ⬝ᵥ p) := by zprice [spatial, hp]
  rw [sub_dotProduct, show dt t ⬝ᵥ p = t * p 0 by
    rw [dot4]
    change _ + 0 * p 1 + 0 * p 2 + 0 * p 3 = _
    simp only [zero_mul, add_zero]; rfl] at hp₂
  have ht : Price α t := by
    zprice [hp₁, hp₂, show Low 0 (p 0) from energy]
  have e : Price α (dt t) := by unfold dt; zprice [ht]
  exact sub_add_cancel (v-w) _ ▸ spatial.add e

namespace Crossing
variable {a b : Arrow} (h : Crossing B x β a b g g')
include h

private theorem energy :
    Low 0 ((g *ᵥ a.speed B x + g' *ᵥ b.speed B x) 0) := by
  have hv := h.flux.energy
  have hw := h.other.energy
  rw [Arrow.time] at hv hw
  rw [Pi.add_apply]
  apply (by zprice [] : ExactPrice 0 (1:K)).low.of_abs_le
  rw [abs_one]
  rw [← div_mul_cancel₀ ((g *ᵥ a.speed B x) 0) (h.pole.clock B x).ne_zero,
    ← div_mul_cancel₀ ((g' *ᵥ b.speed B x) 0) (h.wall.clock B x).ne_zero,
    Arrow.time, Arrow.time]
  unfold bitSign at hv hw ⊢
  by_cases hs : B.south = true
  · rw [ite_eq_left hs] at hv hw ⊢
    brace [hv, hw, h.pole.time, h.wall.time]
  · rw [ite_eq_right hs] at hv hw ⊢
    brace [hv, hw, h.pole.time, h.wall.time]

variable [ArcTheory] [ElemTheory] [GenericTheory]

theorem to_dir (hs : α ≤ β) (hp : Price α (a.u - b.u)) :
    Price α (a.dir B x - b.dir B x) := by
  have hv := h.pole.price h.toRoost
  have hw := h.wall.price h.toRoost
  apply price_project_sub hv (h.pole.clock _ _) (h.wall.clock _ _)
  apply solve (t:=bitSign B.south * (a.t - b.t)) hv hw h.flux h.other (h.close.mono hs) h.energy
  let L := h.temper.velocityLinear x
  rw [← velocity_dt B x]
  change Price α (L _ - L _ - L _)
  rw [← map_sub, ← map_sub]
  apply (h.price_iff _).mpr
  have hs' := h.temper.cost.price.mono hs
  intro i
  fin_cases i
  · change Price α ((a.t - b.t) - (a.t - b.t))
    rw [sub_self]; exact .zero
  · change Price α ((B.s * a.j - B.s * b.j) - 0)
    zprice +sign [hs', h.pole.radial, h.wall.radial]
  · exact (hp 0).sub .zero
  · exact (hp 1).sub .zero

def jump (B : Bay K) (a b : Arrow) :=
  a.t⁻¹ • a.components B - b.t⁻¹ • b.components B

omit [GenericTheory] in
theorem velocity_jump :
    B.velocity gloss x (jump B a b) =
    (bitSign B.south : K) • (a.dir B x - b.dir B x) := by
  have q (c : Arrow) :
      (bitSign B.south : K) • c.dir B x = c.t⁻¹ • c.speed B x := by
    have hs : (bitSign B.south : K) ≠ 0 := by cases B.south <;> simp [bitSign]
    rw [Arrow.dir, project, Arrow.time, smul_smul, mul_inv, ← mul_assoc, mul_inv_cancel₀ hs, one_mul]
  rw [smul_sub, q, q]
  let L := h.temper.velocityLinear x
  change L (jump B a b) = _
  rw [jump, map_sub, map_smul, map_smul]
  rfl

/-- Quantitative separation, including if spin has price zero. -/
theorem gap :
    1e-11 * B.s ≤ size (a.dir B x - b.dir B x) := by
  have hj := h.backward (jump B a b)
  rw [h.velocity_jump, size_smul, Sizes.sign, one_mul] at hj
  have e : (jump B a b) 1 = (a.t⁻¹ * a.j - b.t⁻¹ * b.j) * B.s := by
    change a.t⁻¹ * (B.s*a.j) - b.t⁻¹ * (B.s*b.j) = _
    ring
  have p : 1e-11 * 100 ≤ |a.t⁻¹ * a.j - b.t⁻¹ * b.j| := by
    brace [h.shallow, h.pole.time, h.wall.time, h.steep]
  have q := ((Sizes.size_vec_le ..).mp hj).2 1
  rw [e, abs_mul, abs_of_pos h.temper.s] at q
  apply le_of_mul_le_mul_left _ (by brace : (0:K)<100)
  rw [← mul_assoc, mul_comm _ (1e-11:K)]
  exact (mul_le_mul_of_nonneg_right p h.temper.s.le).trans q

theorem of_dir (p : Price α (a.dir B x - b.dir B x)) :
    Price α (a.u - b.u) := by
  have hj : Price α (jump B a b) := by
    apply (h.price_iff _).mp
    rw [h.velocity_jump]
    zprice [Sizes.sign B.south, p]
  have hu := price_size.mp (Price.one.of_le (size_nonneg _) (unit_size h.pole.unit))
  have hv := price_size.mp (Price.one.of_le (size_nonneg _) (unit_size h.wall.unit))
  let u := a.t⁻¹ • a.u
  let v := b.t⁻¹ • b.u
  have hp : Price α (u-v) := by
    intro i
    fin_cases i
    · exact hj 2
    · exact hj 3
  have hq : Price 0 (u+v) := by
    unfold u v
    zprice [hu, hv, h.pole.exact, h.wall.exact]
  have hr : Price α ((u+v) ⬝ᵥ (u-v)) := by zprice [hp, hq]
  rw [add_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm v u,
    sub_add_sub_cancel] at hr
  simp only [u, v, smul_dotProduct, dotProduct_smul, h.pole.unit, h.wall.unit,
    smul_eq_mul, mul_one, ← sq] at hr
  rw [sq_sub_sq] at hr
  have lo : 0.1 ≤ a.t⁻¹ + b.t⁻¹ := by brace [h.pole.time, h.wall.time]
  have e := sub_smul a.t⁻¹ b.t⁻¹ b.u
  have r : u-v = a.t⁻¹ • (a.u-b.u) + (a.t⁻¹-b.t⁻¹) • b.u := by
    rw [smul_sub, e, sub_add_sub_cancel]
  rw [r] at hp
  zprice +sign [hp, hv, h.pole.exact, lo, hr]

theorem dir_iff :
    Price α (a.dir B x - b.dir B x) ↔ α ≤ β ∧ Price α (a.u - b.u) := by
  refine ⟨fun hp => ⟨?_, h.of_dir hp⟩, fun hp => h.to_dir hp.1 hp.2⟩
  zprice +sign [h.gap, h.temper.cost, h.temper.s, price_size.mpr hp]

end Crossing

/-! ## Reading ring prices -/

/-- Ring estimate. Characterized by price tests on the
displacement in heading angle (u,v) and the spin. -/
def Fare (β : ℝ) (u v : V2 K) (z : K) :=
  ∀ α, Price (2*α) z ↔ α ≤ β ∧ Price α (u-v)

namespace Fare
variable {u v u' v' : V2 K} {z z' : K} (h : Fare β u v z)
include h

theorem low : Low (2*β) z := by
  rintro ⟨q, hq, hz⟩
  exact (lt_div_iff₀' (by norm_num) |>.mpr hq).not_ge
    ((h (q/2)).mp (by rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ)≠0)]; exact hz)).1

theorem carry (h' : Fare β u' v' z') (hz : ExactPrice α z)
    (same : ∀ q, q ≤ β → (Price q (u-v) ↔ Price q (u'-v'))) :
    ExactPrice α z' := by
  have e (q) : Price q z ↔ Price q z' := by
    rw [← mul_div_cancel₀ q (by norm_num : (2:ℝ)≠0), h _, h']
    exact and_congr_right (same _)
  exact ⟨(e _).mp hz.price, fun ⟨_, p, k⟩ => hz.low ⟨_, p, (e _).mpr k⟩⟩

end Fare

theorem Crossing.fare [ArcTheory] [ElemTheory] [GenericTheory]
    {a b : Arrow} (h : Crossing B x β a b g g') {z : K}
    (small : -z ≤ 100 * size (a.dir B x - b.dir B x)^2)
    (large : 0.1 * size (a.dir B x - b.dir B x)^2 ≤ -z) :
    Fare β a.u b.u z := by
  intro p
  rw [← h.dir_iff, show Price p _ ↔ Price p (size (a.dir B x - b.dir B x)) from price_size.symm]
  zprice +sign [small, large, size_nonneg (a.dir B x - b.dir B x)]

/-! ## Along probes

Two tests to carry the estimate: movement no larger than
spin; and focusing through the line probe (relative zeta
movement).
-/

variable {u v u' v' : V2 K}

theorem same_of_slow (hu : Price β (u' - u)) (hv : Price β (v' - v)) :
    ∀ q, q ≤ β → (Price q (u-v) ↔ Price q (u'-v')) := by
  intro q hq
  exact ⟨fun p => ((hu.mono hq).sub_trans p).sub_trans (hv.sub_symm.mono hq),
    fun p => ((hu.sub_symm.mono hq).sub_trans p).sub_trans (hv.mono hq)⟩

structure Rose (u v : V2 K) : Prop where
  one : u ⬝ᵥ u = 1
  two : v ⬝ᵥ v = 1

namespace Rose
variable (h : Rose u v)
include h
variable [GenericTheory]

theorem west : Price 0 u :=
  price_size.mp (Price.one.of_le (size_nonneg _) (unit_size h.one))
theorem east : Price 0 v :=
  price_size.mp (Price.one.of_le (size_nonneg _) (unit_size h.two))

theorem far (hc : u ⬝ᵥ v ≤ 0.9) : ExactPrice 0 (u-v) := by
  refine ⟨h.west.sub h.east, fun p => ?_⟩
  have k : (u-v) ⬝ᵥ v ≤ -0.1 := by rw [sub_dotProduct, h.two]; brace [hc]
  zprice +sign [h.east, p, k]

theorem near (hc : 0 ≤ u ⬝ᵥ v) :
    Price α (u-v) ↔ Price α (u ⬝ᵥ J v) := by
  have pj : Price 0 (J v) := by unfold J; zprice [h.east]
  constructor
  · intro hp
    rw [← sub_zero (u ⬝ᵥ J v), ← dot_self_J v, ← sub_dotProduct]
    zprice [pj, hp]
  · intro hz
    have pc : Price α ((u ⬝ᵥ v)-1) := by
      have e := pythagoras v u
      rw [h.two, h.one, mul_one, dotProduct_comm v u, dotProduct_comm (J v)] at e
      have d : ((u ⬝ᵥ v)+1)*((u ⬝ᵥ v)-1) = -(u ⬝ᵥ J v)^2 := by linear_combination e
      zprice +sign [d, hz, hc, h.west, h.east, pj]
    have e := resolve v u
    rw [h.two, one_smul, dotProduct_comm v u, dotProduct_comm (J v)] at e
    have k : ((u ⬝ᵥ v)-1) • v + (u ⬝ᵥ J v) • J v = u-v := by
      rw [sub_smul, one_smul, sub_add_eq_add_sub, e]
    zprice [k, pc, hz, pj, h.east]

theorem same_of_line (h' : Rose u' v') {s : K} (hs : 0 < s) (p : ExactPrice β s)
    (dc : High 0 (u' ⬝ᵥ v' - u ⬝ᵥ v))
    (dz : 0 ≤ u ⬝ᵥ v → High 0 ((u' ⬝ᵥ J v' - u ⬝ᵥ J v)/(s+|u ⬝ᵥ J v|))) :
    ∀ q, q ≤ β → (Price q (u-v) ↔ Price q (u'-v')) := by
  intro q hq
  by_cases hc : u ⬝ᵥ v ≤ 0.8
  · have hc' : u' ⬝ᵥ v' ≤ 0.9 := by
      have k := dc.abs_lt (by zprice [] : Low 0 (0.1:K))
      brace [hc, k]
    rw [(h.far (by brace [hc])).price_iff, (h'.far hc').price_iff]
  · have cp : 0 ≤ u ⬝ᵥ v := (by brace : (0:K) ≤ 0.8).trans (le_of_not_ge hc)
    have cp' : 0 ≤ u' ⬝ᵥ v' := by zprice +sign [dc, le_of_not_ge hc]
    rw [h.near cp, h'.near cp']
    zprice +sign [dz cp, hs, p, hq]

end Rose

/-! ## Comparing two chamber headings

Measure in the scaled coordinates: input points
and the normalized rays themselves. To compare
the polar headings, secular error need only be
paid at *one* label. -/

theorem price_aim [GenericTheory] [ArcTheory] [ElemTheory] [IntegrationTheory]
    {F G : Fan K} {z : V4 K} (h : Chamber F) (k : Chamber G)
    (hx : x ∈ hold) (hz : z ∈ hold) (p : Price α (z-x))
    (pos : Price α (G.Z (F.decode x) - F.Z (F.decode x)))
    (vel : Price α (G.V (F.decode x) - F.V (F.decode x))) :
    Price α (G.aim z - F.aim x) := by
  have d : Price α (G.decode z - F.decode x) := by
    apply (k.price_iff (k.mem hz) (h.mem hx)).mp
    rw [h.right hx] at pos
    rw [k.right hz]
    exact p.sub_trans pos.sub_symm
  have a : Price α (G.along z - F.along x) :=
    (price_by d (by zprice []) (k.v_lip _ (k.mem hz) _ (h.mem hx))).sub_trans vel
  let v := y (G.along z)
  let w := y (F.along x)
  have t : Price α (v-w) := by
    intro i
    fin_cases i
    · exact a 2
    · exact a 3
  have r : Price α (gloss.norm v - gloss.norm w) :=
    price_by (c := 2) t (by zprice []) (by rw [Sizes.scalar]; exact norm_diff v w)
  have e : gloss.norm v • (G.aim z-F.aim x) =
      (v-w) - (gloss.norm v - gloss.norm w) • F.aim x := by
    rw [smul_sub, sub_smul]
    change gloss.norm v • face v - _ = (v-w) - (gloss.norm v • F.aim x - gloss.norm w • face w)
    rw [norm_face (show 0 < gloss.norm v from k.speed_pos hz),
      norm_face (show 0 < gloss.norm w from h.speed_pos hx)]
    abel
  have lo : 0.5 ≤ gloss.norm v := by brace [k.speed hz]
  have c := price_size.mp (Price.one.of_le (size_nonneg _) (h.aim_size hx))
  zprice +sign [lo, e, t, r, c]

end Wedge
end

/-!
# At mixed meetings

A pole ray meets a wall ray on the overlap region near
the polar caps. They have quantitative directional separation
and there is also transversality in the strip labels
(the chime).

* The wall trajectory goes steeply **across** the radial
  overlap. On such a direction the polar chart's decoder
  reads the radial component, up to tiny errors, in the strip
  label, so one of the chimes is a unit. The other uses
  the wall strip-label test, which detects directions like
  the polar one.
* Wedge estimates come into play: we can price the ring by
  the difference of heading angles and spin, handling **all**
  levels, not just head-on or near parallel.

See ADS `rgeo` angle estimates; these are pointwise tests, not
yet along probes.
-/

section

open Ultra ZoomCalc Set DSL ZoomCalc.Cart ZoomCalc.BigZ Geod Stave Wedge
open scoped Matrix

variable [Zoom]

/-! ## What to know at a shot point -/

abbrev metric (f : Half K) (u : Coord K) := f.shot.g (f.win.pos u)
abbrev ray (f : Half K) (u : Coord K) := difZ f.win.pos u (0, 1)

def Live (f : Half K) (u : Coord K) := 0 < f.light u ∨ ∃ i, 0 < f.mark i u

structure Cue (f : Half K) (u : Coord K) : Prop where
  hol : HolAt f.win.pos u
  like : f.win.pos =ᶠ[nhdsZ u] f.guide.Z
  head : f.shot.head 0 u = ray f u
  null : (metric f u).det ≠ 0 → ray f u ⬝ᵥ (metric f u *ᵥ ray f u) = 0
  gradient : f.shot.gradient u = f.grad u

variable {f g : Half K} {u v : Coord K}

namespace Cue
variable (h : Cue f u)
include h

theorem pos : f.win.pos u = f.guide.Z u :=
  eq_of_eventuallyEq_nhdsZ h.like

theorem dif [ArcTheory] (d) :
    difZ f.guide.Z u d = difZ f.win.pos u d :=
  ((h.hol.hasDifZ d).congr h.like).difZ

theorem heading [ArcTheory] : f.guide.heading u = ray f u :=
  h.dif _

end Cue

theorem positive {x} (b : Bright x) : 0 < x :=
  let ⟨_, hp, le⟩ := b
  ((map_zero K.real).symm.trans_lt (K.real_strictMono hp)).trans_le le

theorem spark {r} (h : f.Groom r) (b : Live f u) : Bright (f.ink u) := by
  have e : ∃ i, f.haze i u = 1 :=
    b.elim (fun k => ⟨_, h.haze_light true k⟩) fun ⟨_, k⟩ => ⟨_, h.haze_mark k⟩
  obtain ⟨i, t⟩ := e
  rw [h.check (.inl (.inl ⟨i, t.symm ▸ zero_lt_one⟩))]
  exact ⟨1, one_pos, (map_one K.real).le⟩

section
variable [ArcTheory] [ShootAPI] [Geod.LensTheory]

theorem cue {r} (h : f.Groom r) (b : Live f u) : Cue f u := by
  have j := spark h b
  have e : f.win.pos =ᶠ[nhdsZ u] f.guide.Z := (h.seat j).pos
  obtain ⟨_, t⟩ := (h.seat j).guide
  change f.guide.Ready _ _ u at t
  have y := Ruling.holAt_ride t
  have z : HolAt f.guide.Z u := y.fst
  have d : ray f u = f.guide.heading u :=
    ((z.hasDifZ _).congr e.symm).difZ
  refine ⟨z.congr e.symm, e, (h.head j).trans d.symm, ?_, h.gradient j⟩
  have m : metric f u = f.guide.g (f.guide.Z u) := by
    rw [metric, h.pos j]; rfl
  rw [d, dotProduct_comm, m]
  exact fun ne => (Ruling.row t ne (0, 1)).trans (by simp)

theorem gleam {r} (h : f.Groom r) : Gauge.Gleam f :=
  fun _ b => (cue h (.inl (positive b))).hol

end

/-! ## Normalization

Represent a velocity as an arrow (gnomonic speed one),
up to multiplication by a valuation unit. -/

structure ArrowAt (B : Bay K) (x : V4 K) (f : Half K) (u : Coord K)
    (a : Arrow) : Prop extends Cue f u where
  valid : a.Valid
  prop : ∃ d : K, ExactPrice 0 d ∧ a.speed B x = d • ray f u

variable {B : Bay K} {x : V4 K} {β : ℝ} {a b : Arrow}

namespace ArrowAt
variable (h : ArrowAt B x f u a)
include h

theorem time : ExactPrice 0 (ray f u 0) := by
  obtain ⟨d, p, q⟩ := h.prop
  have k := h.valid.clock B x
  rw [q, Pi.smul_apply, smul_eq_mul] at k
  zprice [p, k]

theorem dir : f.shot.dir u = a.dir B x := by
  obtain ⟨d, p, q⟩ := h.prop
  rw [Lens.Shot.dir, Lens.Shot.time, h.head, Arrow.dir, project, q, Pi.smul_apply, smul_eq_mul, smul_smul,
    mul_inv, mul_comm _ (ray f u 0)⁻¹, mul_assoc, inv_mul_cancel₀ p.ne_zero, mul_one]

theorem speed_null (j : (metric f u).det ≠ 0) :
    a.speed B x ⬝ᵥ (metric f u *ᵥ a.speed B x) = 0 := by
  obtain ⟨_, _, q⟩ := h.prop
  rw [q, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, h.null j, smul_zero, smul_zero]

theorem chime_ray
    (p : ExactPrice 0 (g.shot.gradient v ⬝ᵥ ray f u)) :
    ExactPrice 0 (g.shot.chime f.shot v u) := by
  rw [Lens.Shot.chime, Lens.Shot.dir, Lens.Shot.time, h.head, dotProduct_smul, smul_eq_mul]
  zprice [p, h.time]

theorem chime_arrow
    (p : ExactPrice 0 (g.shot.gradient v ⬝ᵥ a.speed B x)) :
    ExactPrice 0 (g.shot.chime f.shot v u) := by
  rw [Lens.Shot.chime, h.dir, Arrow.dir, project, dotProduct_smul, smul_eq_mul]
  zprice [p, h.valid.clock B x]

end ArrowAt

section
variable [ArcTheory] [ElemTheory]

/-! ## The wall arrow -/

theorem wall (temp : Lode.Temper B β) (h : Cue f u) {H : V2 K}
    (s : H ⬝ᵥ H = 1) (w : wakes B x H (ray f u)) :
    ∃ a, ArrowAt B x f u a ∧ a.u = H ∧ 1e-7 ≤ a.j := by
  obtain ⟨d, hd, t, ht, j, hj, z, hz, e⟩ := w
  let a : Arrow := ⟨t/z, j/z, H⟩
  refine ⟨a, ⟨h, ⟨?_, ?_, s⟩, d/z, ?_, ?_⟩, rfl, ?_⟩
  · dsimp only [a]; brace [ht, hz]
  · dsimp only [a]; brace [hj, hz]
  · zprice +sign [hd.1, hd.2, temp.p, temp.grain, hz.1, hz.2]
  · rw [div_eq_inv_mul, ← smul_smul, e, ← temp.velocity_smul]
    have ne : z ≠ 0 := by brace [hz]
    have q (i) : H i = z⁻¹ * (z * H i) := (inv_mul_cancel_left₀ ne _).symm
    exact congrArg (B.velocity gloss x) (ext4 (div_eq_inv_mul ..)
      (show B.s * (j/z) = z⁻¹ * (B.s*j) by ring) (q _) (q _))
  · dsimp only [a]; brace [hj, hz]

end

/-! ## The pole arrow and chime -/

/-- Data identifying a shot point in the pole layer,
including that the point lies in the quay. -/
structure Badge (F : Fan K) (β : ℝ) (f : Half K) (u : Coord K) (x : V4 K) : Prop
    extends Cue f u where
  temper : Lode.Temper F.bay β
  chamber : Chamber F
  guide : f.guide = F.guide
  tile : f.fringe.tile = F.bay.tile
  mem : F.bay.normCoord gloss u ∈ cabin
  fires : ∃ w, Lode.Fires F β w (F.bay.normCoord gloss u) u
  cap : F.bay.cap gloss (f.win.pos u) = x
  quay : x ∈ quay

variable {F : Fan K}

namespace Badge
variable (h : Badge F β f u x)
include h

theorem roost : Roost F.bay x β :=
  ⟨h.temper, h.quay.1.trans (by brace), h.quay.2.trans (by brace)⟩

theorem deck : x ∈ deck :=
  ⟨h.quay.1.trans (by brace), h.quay.2.trans (by brace)⟩

theorem north : 0 < F.bay.orient (f.win.pos u) 3 := by
  rw [h.pos, h.guide]; exact h.fires.choose_spec.north

theorem cart : f.win.pos u = F.bay.cart gloss x := by
  rw [← h.cap, h.temper.cart_cap _ h.north]

theorem follows : Gauge.Follows F f u := by
  refine ⟨?_, h.mem, by rw [← h.guide]; exact h.like⟩
  rw [h.cart]
  exact Gauge.side_near h.roost.height mem_disc_self

variable [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]

theorem decode : F.decode x = F.bay.normCoord gloss u := by
  rw [← h.cap, ← h.follows.pos h.temper.toPositive, h.chamber.left h.mem]

theorem velocity :
    F.bay.pull (f.win.pos u) (ray f u) =
      F.bay.unscale ((F.bay.unit gloss)⁻¹ • F.along x) := by
  have p := h.follows.velocity h.temper.toPositive h.chamber h.north h.hol
  rw [F.bay.dif_cap _ _ h.north, h.cap] at p
  rw [← p, h.temper.unscale_scale]

theorem arrow :
    ∃ a, ArrowAt F.bay x f u a ∧ a.u = F.aim x ∧
      a.t ∈ Icc 3 7 ∧ |a.j| ≤ 1e-12 := by
  let S := gloss.norm (y (F.along x))
  let d := K.sqrt 3 / S
  let w := F.bay.pull (f.win.pos u) (ray f u)
  have d_range : d ∈ Icc 1.7 1.74 := by
    unfold d S; brace [h.chamber.speed (deck_hold h.deck)]
  let j := d * F.bay.h * ((F.bay.unit gloss)⁻¹ * F.along x 1)
  have shallow : |j| ≤ 1e-12 := by
    change |d * (F.bay.e * F.bay.p) * ((F.bay.p * K.sqrt 3)⁻¹ * F.along x 1)| ≤ _
    brace [d_range, h.chamber.along_bounds (deck_hold h.deck), h.temper.ee.symm] h.temper.small_e
  have time : d * w 0 ∈ Icc 3 7 := by
    have e : w 0 ∈ Icc 2 4 := by
      rw [show w 0 = F.bay.orient (ray f u) 0 from rfl,
        Sizes.orient, mul_comm, ← h.heading, h.guide]
      exact h.fires.choose_spec.time
    brace [d_range, e]
  let a : Arrow := ⟨d * w 0, j, F.aim x⟩
  have valid : a.Valid :=
    ⟨⟨(by brace : (2:K)≤3).trans time.1, time.2.trans (by brace)⟩,
      shallow.trans (by brace), h.chamber.aim_unit (deck_hold h.deck)⟩
  refine ⟨a, ⟨h.toCue, valid, d, by zprice +sign [d_range.1, d_range.2], ?_⟩, rfl, time, shallow⟩
  have factor : d * F.bay.p * (F.bay.unit gloss)⁻¹ = S⁻¹ := by
    have e := h.temper.p.ne'
    have q : K.sqrt 3 ≠ 0 := by brace
    change K.sqrt 3 / S * F.bay.p * (F.bay.p * K.sqrt 3)⁻¹ = _
    field_simp
  have angular (i) : F.aim x i = d * y w i := by
    rw [show w = _ from h.velocity, Bay.unscale, y_put, y_smul]
    change S⁻¹ * y (F.along x) i = d * (F.bay.p * ((F.bay.unit gloss)⁻¹ * y (F.along x) i))
    rw [← factor]; ring
  have radial : F.bay.s * j = d * w 1 := by
    rw [show w = _ from h.velocity, Bay.unscale, put_one, Pi.smul_apply, smul_eq_mul]
    unfold j; ring
  have eq : a.components F.bay = d • w :=
    ext4 rfl radial (angular 0) (angular 1)
  rw [Arrow.speed, eq, h.temper.velocity_smul, ← h.cap]
  exact congrArg (d • ·) (h.temper.velocity_pull _ _ h.north)

/-- Differentiating through normalized labels reads the inverse derivative. -/
theorem dif (d : Coord K) :
    difZ F.decode x
        (difZ (F.bay.cap gloss) (f.win.pos u) (difZ f.guide.Z u d)) =
      F.bay.dcoord d := by
  rw [h.toCue.dif]
  have p := (Tip.ofHol h.hol d).through (F.bay.cap_hol _ h.north)
  have q := ((Tip.id u d).coord F.bay).through (h.chamber.hol h.mem)
  have e := (p.congr (h.follows.like.mono fun _ hx =>
    congrArg (F.bay.cap gloss) (hx.trans
      (congrArg _ (h.temper.param_normCoord _)).symm))).val.symm.trans q.val
  rw [e, ← h.decode, h.chamber.dif_left h.deck]

end Badge

private theorem column (D : Guide K) (u) (i) :
    (D.jac u).col i = difZ D.Z u (Wing.unit i) := by
  have e : Room.Pairs.unpack (Ruling.δ i) = Wing.unit i := by
    fin_cases i <;> exact Prod.ext (ext3 rfl rfl rfl) rfl
  rw [Ruling.guide_col, e]

private theorem transport {J : KMat 4 4} (h : J.det ≠ 0)
    (L : V4 K →ₗ[K] K) (p : V4 K) (k : ∀ i, L (J.col i) = p i) (w : V4 K) :
    ((J⁻¹)ᵀ *ᵥ p) ⬝ᵥ w = L w := by
  rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
  set v := J⁻¹ *ᵥ w
  have e : w = ∑ i, v i • J.col i := by
    calc w = J *ᵥ v := by
             rw [show v = J⁻¹ *ᵥ w from rfl, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
               (isUnit_iff_ne_zero.mpr h), Matrix.one_mulVec]
         _ = _ := by
           funext i
           simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  rw [dotProduct_comm, e]
  simp only [map_sum, map_smul, k]
  rfl

namespace Badge
variable [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]
variable (h : Badge F β f u x)
include h

/-- The strip gradient, in terms of the decoder. -/
theorem read (w : V4 K) :
    f.shot.gradient u ⬝ᵥ w =
    F.bay.h * difZ F.decode x (difZ (F.bay.cap gloss) (f.win.pos u) w) 1 := by
  have p := F.bay.cap_hol _ h.north
  have q := h.chamber.hol_decode h.deck
  let L : V4 K →ₗ[K] K :=
    { toFun := fun w =>
        F.bay.h * difZ F.decode x (difZ (F.bay.cap gloss) (f.win.pos u) w) 1
      map_add' := fun _ _ => by rw [p.difZ_dir_add, q.difZ_dir_add, Pi.add_apply, mul_add]
      map_smul' := fun _ _ => by
        rw [p.difZ_dir_smul, q.difZ_dir_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm]; rfl }
  rw [h.gradient, Half.grad, h.tile]
  refine transport (by rw [h.guide]; exact h.fires.choose_spec.jac.ne_zero) L _ ?_ w
  intro i
  rw [column, ((Tip.id _ _).tile F.bay).val]
  dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk]
  rw [h.dif]
  change F.bay.h * ((Wing.unit i).1 1 / (F.bay.s * F.bay.h)) = _ / F.bay.s
  rw [← div_div, mul_div_cancel₀ _ h.temper.coin_h.ne_zero]

theorem test (w : V4 K) (k : Hook (difZ (F.bay.cap gloss) (F.bay.cart gloss x) w)) :
    ExactPrice 0 (f.shot.gradient u ⬝ᵥ w) := by
  rw [h.read, h.cart]
  zprice [h.temper.coin_h, k.decode h.chamber h.deck]

end Badge

/-! ## Fare for both rings -/

structure Song (β : ℝ) (U V : V2 K) (f g : Half K) (u v : Coord K) : Prop
    extends Rose U V where
  ring : Fare β U V (f.shot.ring g.shot u v)
  ring' : Fare β U V (g.shot.ring f.shot v u)
  chime : ExactPrice 0 (f.shot.chime g.shot u v)
  chime' : ExactPrice 0 (g.shot.chime f.shot v u)

structure Tuned (B : Bay K) (x : V4 K) (g g' : KMat 4 4) : Prop where
  first : Heng.Frame B.s (B.cart gloss x) g
  second : Heng.Frame B.s (B.cart gloss x) g'
  close : size (g - g') ≤ 1e-20 * (1e-11 * B.s)^2

theorem ArrowAt.ray (h : ArrowAt B x f u a)
    (k : Heng.Frame B.s (B.cart gloss x) (metric f u)) :
    Heng.Ray (metric f u) (a.speed B x) :=
  ⟨(h.valid.clock B x).ne_zero, h.speed_null k.det_ne⟩

variable [GenericTheory]

theorem ArrowAt.flux (h : ArrowAt B x f u a)
    (k : Heng.Frame B.s (B.cart gloss x) (metric f u)) :
    Flux (metric f u) (a.speed B x) where
  symm := k.symm
  price := price_size.mp ((Price.ofNat 5).of_le (size_nonneg _) k.norm)
  null := (h.ray k).null
  energy := k.energy_ratio (h.ray k)

variable [ArcTheory] [ElemTheory]

theorem rings (r : Roost B x β) (h : ArrowAt B x f u a) (k : ArrowAt B x g v b)
    (small : |a.j| ≤ 1e-12) (large : 1e-7 ≤ b.j)
    (t : Tuned B x (metric f u) (metric g v)) :
    Fare β a.u b.u (f.shot.ring g.shot u v) ∧
    Fare β a.u b.u (g.shot.ring f.shot v u) := by
  have p := h.ray t.first
  have q := k.ray t.second
  have close := t.close
  have close' : Price β (metric f u - metric g v) := by
    refine price_size.mp (Price.of_le ?_ (size_nonneg _) close)
    zprice [r.temper.beta, r.temper.cost]
  have cross : Crossing B x β a b (metric f u) (metric g v) :=
    ⟨r, h.valid, k.valid, small.trans (by brace), large, h.flux t.first, k.flux t.second, close'.sub_symm⟩
  have gap : Heng.Apart (B.cart gloss x) (metric f u) (metric g v)
      (a.speed B x) (b.speed B x) (1e-11 * B.s) :=
    ⟨mul_pos (by brace) r.temper.s, by brace [t.first.small], close, .inl cross.gap⟩
  rw [Lens.Shot.ring, Lens.Shot.ring, h.dir, k.dir]
  have c := gap.ring t.first t.second p q
  have gap' : Heng.Apart (B.cart gloss x) (metric g v) (metric f u)
      (b.speed B x) (a.speed B x) (1e-11 * B.s) :=
    ⟨gap.pos, gap.le, (size_sub_rev ..).trans_le gap.close,
      .inl (by rw [size_sub_rev]; exact cross.gap)⟩
  have c' := gap'.ring t.second t.first q p
  refine ⟨cross.fare c.far c.near, cross.fare ?_ ?_⟩
  · rw [size_sub_rev]
    exact c'.far
  · rw [size_sub_rev]
    exact c'.near

/-- The pointwise meeting estimates. -/
theorem song [IntegrationTheory] {H : V2 K} (h : Badge F β f u x) (k : Cue g v)
    (s : H ⬝ᵥ H = 1)
    (w : wakes F.bay x H (ray g v))
    (t : tests F.bay x (g.shot.gradient v))
    (tune : Tuned F.bay x (metric f u) (metric g v)) :
    Song β (F.aim x) H f g u v := by
  obtain ⟨a, ha, U, time, small⟩ := h.arrow
  obtain ⟨b, hb, V, large⟩ := wall h.temper k s w
  obtain ⟨p, q⟩ := rings h.roost ha hb small large tune
  rw [← U, ← V]
  refine ⟨⟨ha.valid.unit, hb.valid.unit⟩, p, q, hb.chime_ray ?_, ha.chime_arrow ?_⟩
  · exact h.test _ (wake h.temper h.roost.pos w (unit_size s))
  · exact exact_tenth h.temper (t _ time _ small _ ((unit_size ha.valid.unit).trans (by brace)))

end

/-!
# Passing meeting estimates to the pen pair tests

Snapshot *pointwise* diameter (the `Fare` scale), as
a function of position and spectator, is the geometric
quantity here. We check it only where required to do
ring pricing, and chimes are separate (units).
The caliber depends also on both wing choices.

Estimates for mixed meetings on a single year
or across years prove strong clearance and propagate
along the probes, even discarding the extra lease
and stamp conditions here.
-/

open ZoomCalc DSL Room Wedge Stave

variable [Zoom]

structure Meter where
  here : Set Pin
  U : Pin → V2 K
  V : Pin → V2 K

namespace Meter
variable (m : Meter)

def gap (x) := m.U x - m.V x

def same (β : ℝ) (x y : Pin) :=
  ∀ q, q ≤ β → (Price q (m.gap x) ↔ Price q (m.gap y))

def holds (β : ℝ) (u : K → Pin) :=
  ∀ t ∈ delta, u 0 ∈ m.here → u t ∈ m.here → m.same β (u 0) (u t)

def Contact (f : K → Half K) (sh : Bool) (x : Pin) (a : Coord K) :=
  (f x.1).win.pos a = x.2 ∧
    (Bright ((f x.1).light a) ∨ Bright ((f x.1).mark sh a))

def Tickets (β : ℝ) (f g : K → Half K) (s t : Bool) :=
  ∀ ⦃x a b⦄, Contact f s x a → Contact g t x b →
    x ∈ m.here ∧ Fare β (m.U x) (m.V x) ((f x.1).shot.ring (g x.1).shot a b) ∧
    ExactPrice 0 ((f x.1).shot.chime (g x.1).shot a b)

namespace Tickets
variable {m} {β : ℝ} {f g : K → Half K} {s t : Bool}
  (h : m.Tickets β f g s t)
include h

theorem strong {c} (c₀ : 0 ≤ c) (pay : 2*β ≤ c) (v) :
    Spark.Strong c s (f v) (g v) where
  ring l r e :=
    (h (x:=(v, _)) ⟨rfl, .inl l⟩ ⟨e.symm, .inl r⟩).2.1.low.mono pay
  chime l r e :=
    (h (x:=(v, _)) ⟨rfl, .inr l⟩ ⟨e.symm, .inl r⟩).2.2.low.mono c₀

theorem sync {u} (k : m.holds β u)
    {a b : Spark.Label}
    (p : ∀ z ∈ delta, (f (u z).1).win.pos (a z) = (u z).2)
    (q : ∀ z ∈ delta, (g (u z).1).win.pos (b z) = (u z).2) (e) :
    Spark.Sync 0 .clear s e (fun z => f (u z).1) (fun z => g (u z).1) a b where
  sep n := by contradiction
  phase n := by contradiction
  ring _ l r := by
    have j z hz := h (x:=u z) ⟨p z hz, .inl (l z hz)⟩ ⟨q z hz, .inl (r z hz)⟩
    have m₀ := j 0 zero_mem_delta
    obtain ⟨c, hc⟩ := exists_exact m₀.2.1.low.ne_zero
    refine ⟨c, fun z hz => ?_, fun n => (lt_irrefl _ n).elim⟩
    exact m₀.2.1.carry (j z hz).2.1 hc (k z hz m₀.1 (j z hz).1)
  chime _ l r :=
    ⟨0, fun z hz => (h (x:=u z) ⟨p z hz, .inr (l z hz)⟩ ⟨q z hz, .inl (r z hz)⟩).2.2,
      fun n => (lt_irrefl _ n).elim⟩

end Tickets
end Meter

open Stage Silo

variable [Request] [Design] [Forecast] [PiecerAll]

structure Concert (β : ℝ) (a b : Take) (t : Toll) (test : Meter → Prop) : Prop where
  pay : 0 ≤ β ∧ 2*β ≤ (a.costume t).h + (b.costume t).h
  tickets (i j : Bool) : ∃ m : Meter,
    m.Tickets β (a.half i) (b.half j) a.short b.short ∧
    m.Tickets β (b.half j) (a.half i) b.short a.short ∧
    test m

namespace Concert
variable {β} {a b : Take} {t : Toll} {test} (h : Concert β a b t test)
include h

theorem swap : Concert β b a t test where
  pay := by rw [add_comm]; exact h.pay
  tickets i j :=
    let ⟨_, p, q, r⟩ := h.tickets j i
    ⟨_, q, p, r⟩

theorem duet (mixed : EitherRole a.role b.role .wall .pole) (j) :
    a.Duet b t j .clear where
  pledge :=
    { strong := fun _ i =>
        let ⟨_, p, _⟩ := h.tickets i j
        let ⟨s, l⟩ := h.pay
        p.strong ((mul_nonneg zero_le_two s).trans l) l
      weak := fun e => by contradiction
      tiled := fun e => by contradiction
      roll := fun e => by contradiction
      rolled := fun e => by contradiction
      holds := fun e => by contradiction }
  concord e := by contradiction
  sparkles _ _ k := (k mixed).elim

theorem synced (u : K → Pin) (k : ∀ m, test m → m.holds β u) (j) :
    let c := (a.costume t).pull (fun s => (u s).1)
    let d := (b.costume t).pull (fun s => (u s).1)
    Spark.Synced 0 c d j .clear (fun s => (u s).2) (glaze c) (glaze d) :=
  fun i _ _ l r =>
    let ⟨m, p, _, t⟩ := h.tickets i j
    p.sync (k m t) l.pos r.pos i

end Concert

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Angle
