module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Polaris.Port.Davit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Polaris.Port.Whistle

/-!
# The polar solver

The first half makes a two-moment request and thereby
reduces the problem to matching with balanced moments. The
second half does the match (splice
through a gauge jump).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Polaris.Port

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

/-!
# Zeroth moment constraints

For use in matching through the waist we take moments of the
*tangential block* of the residual density, localized suitably.
On a disk where the full chords stay in the aisle, approximate
TT is a consequence of the divergence law, at much better
accuracy than the size of the error itself.

Integrating the ordinary-divergence terms loses the two boundary
values (cutoff is correct here thanks to the exterior accuracy);
the lower-order bending terms can have the cylinder connection
substituted, thanks also to smallness of the radial slots by
`Reaches.flux`. The radial equation thus recovers the trace; here
it matters that the radial slots are small also **after moment
and angular differentiation**, by exact width recovery for full
chord integrals.
-/

section

open Ultra ZoomCalc Cal
open scoped Matrix

variable [Zoom]

open EE.Spot
open Pier (tang)
variable {e : Port} {b : Bool} {y : V} {s u t : Turn} {p : ℝ} {f g : Field4}

/-- Cut stress with flux and divergence estimates in the chart. -/
structure Law (e : Port) (b : Bool) (u : Turn) (p : ℝ) (g f : Field4) : Prop
    extends Piece e b u p f where
  tuned : e.Tuned b g
  flux : ∀ y ∈ e.aisle b u, Price (p + 3 * e.boost) (f y *ᵥ ray)
  div : ∀ y ∈ e.aisle b u, Price (p + 3 * e.boost) (divDen g f y)

theorem Ready.off_cap [AxK.Theory] (h : e.Ready) (k : e.core₂ < radius₂ (q y)) :
    y ∉ e.aisle b u :=
  fun a => k.not_ge (h.dot_hall a.1 (aisle_hall a))

theorem price_div (conn : Price 0 (christ g y)) (k : Price p (f y))
    (d : Price p (dm f y)) : Price p (divDen g f y) :=
  price_pi_iff.mpr fun i =>
    Price.add (Price.sum fun a _ => (d.apply a).entry a i)
      (Price.sum fun a _ => Price.sum fun j _ =>
        mulL (((conn.apply i).apply a).apply j) (k.entry a j))

namespace Wick
variable (w : e.Wick b s u)

def error (f : Field4) : Field4 := fun y => w.residual y • stress b f y

/-- Mask the gauge target (paired with the negative of
`Wick.error` for the density target). -/
def correction (g : Field4) (y : V) := w.gauge y • (-e.hem b g y)

theorem zero (a : y ∈ e.shelf b u) : w.error f y = 0 := by
  rw [error, (w.untouched a).1, zero_smul]

theorem correction_zero (a : y ∈ e.shelf b u) : w.correction g y = 0 := by
  rw [correction, (w.untouched a).2, zero_smul]

variable (k : e.Funded s p g f)
include k

theorem correction_price (a : y ∈ e.pad) : Price p (w.correction g y) := by
  by_cases z : w.gauge y = 0
  · rw [correction, z, zero_smul]
    exact .zero
  exact smulL (w.g.price _) (k.hem b y
    ⟨by_contra fun n => z (w.cut a n).2.1, by_contra fun n => z (w.loose a n)⟩).neg

variable [AxK.Theory] (h : e.Ready)
include h

theorem correction_eq (a : y ∈ e.aisle b u ∩ e.arm u) :
    w.correction g y = -e.hem b g y := by
  rcases w.through a.1 with v | ⟨r, d, z⟩
  · rw [correction, v.2 a.2, one_smul]
  · rw [correction, k.off_hem h d z, neg_zero, smul_zero]

variable [ArcTheory]

theorem error_price (a : y ∈ e.aisle b u) :
    Price (300 * e.cap) (w.error f y - stress b f y) := by
  rcases w.through a with v | ⟨r, d, z⟩
  · rw [error, v.1, one_smul, sub_self]
    exact .zero
  · have m := h.stress_price a.1 (k.exterior r d _ ⟨aisle_hall a, z.2⟩)
    exact (smulL (w.r.price _) m).sub m

theorem piece : e.Piece b u p (w.error f) where
  reg := (w.r.reg h b).smul (h.reg_stress b k.weft)
  zero _ := w.zero
  cap y a n := by rw [error, (w.cut a (h.off_cap n)).1, zero_smul]
  symm _ _ := (stress_symm (k.weft.symm _)).smul _
  price y a := by
    by_cases c : y ∈ e.aisle b s
    · exact smulL (w.r.price _) (h.stress_price a (k.equation _ c.2))
    · rw [error, (w.cut a c).1, zero_smul]
      exact .zero

variable [ZoomTheory] [KerrK.Theory]

theorem reg_correction [TransferTheory] [FilterTheory] : e.Reg b (w.correction g) :=
  (w.g.reg h b).smul (k.fit.reg_hem h b).neg

variable [EE.Theory]

theorem error_div (d : s < u) (a : y ∈ e.aisle b u) :
    Price (p + 3 * e.boost) (divDen (pull b g) (w.error f) y) := by
  have se := (w.piece k h).reg
  have st := h.reg_stress b k.weft
  have q : Screen (e.spin + e.spin) (300 * e.cap) y (w.error f - stress b f) :=
    ⟨(se.sub st).hol_disc h a.1, fun _ n =>
      w.error_price k h (h.aisle_near a (h.cell_box b _ (h.disc_cell b _ n)))⟩
  apply dock _ ((k.fit.div_price h k.weft a.1 (k.div _ (aisle_mono d a).2)).mono
    (by linarith [h.boost_pos]))
  rw [← (divDen_linear _).sub (niceM_zoom.mpr (se.holAt h a.1))
    (niceM_zoom.mpr (st.holAt h a.1))]
  have conn := ((k.fit.tuned h b).conn h a.1).left
  have m : p + 3 * e.boost + (e.spin + e.spin) ≤ 300 * e.cap := by
    linarith [k.cap, h.boost_pos, h.spin_room, h.W_room, h.H_room, h.cap_room]
  exact price_div conn (q.price.mono (by linarith [h.spin_pos])) (q.dm'.price.mono (by linarith))

theorem law [TransferTheory] [FilterTheory] [Radial.Theory] (d : s < u) :
    e.Law b u p (pull b g) (w.error f) where
  toPiece := w.piece k h
  tuned := k.fit.tuned h b
  div _ := w.error_div k h d
  flux y a := by
    have v := w.piece k h
    refine (h.reaches_aisle.flux h h.boost_pos
      (by linarith [h.T_pos, h.G_room, h.boost_room, h.spin_room])
      (k.fit.fair h b) v.reg (fun _ z => v.symm _ z.1) (fun _ z => v.price _ z.1)
      (fun _ z => (w.error_div k h d z).mono (by linarith [h.boost_pos]))
      (fun _ z => ?_) a).mono (by linarith [h.boost_pos])
    rw [v.zero _ (h.shelf_rim z.1.1 z.2)]
    exact .zero

end Wick

def turnBend (x : KV 2) (l : Fin 4) : M →ₗ[K] K where
  toFun f := bend x (tang f) l
  map_add' := by simp [bend, tang_add, mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro c f
    simp only [bend, tang_smul, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm ..

/-- Approximate divergence operator, bending only by the cylinder
connection on tangential indices. -/
def turnLaw (f : Field4) (x : KV 2) (l : Fin 4) (y : V) :=
  (∑ i, dm f y i i l) + turnBend x l (f y)

namespace Law
variable (w : e.Law b u p g f)
include w

theorem last (m : y ∈ e.aisle b u) (i) : Price (p + 3 * e.boost) (f y i 3) := by
  rw [← mulVec_axis (f y) 3 i]
  exact (w.flux _ m).apply _

variable [AxK.Theory] [ArcTheory] [KerrK.Theory]

theorem point (h : e.Ready) (m : y ∈ e.aisle b u) (l) :
    Price (p + 3 * e.boost) (turnLaw f (q y) l y) := by
  have cost i j := (((w.tuned.conn h m.1).left.apply l).apply i).apply j
  have n j : Price (p + 3 * e.boost) (f y 3 j) := (w.symm _ m.1).apply 3 j ▸ w.last m j
  apply dock _ ((w.div _ m).apply l)
  change Price _ ((_ + (∑ i, ∑ j, astral (q y) i j l * f y (up i) (up j))) -
    ((∑ i, dm f y i i l) + (∑ i, ∑ j, christ g y l i j * f y i j)))
  rw [add_sub_add_left_eq_sub, sum4, ← sub_sub, ← Finset.sum_sub_distrib]
  refine Price.sub (.sum fun i _ => ?_) (.sum fun j _ => mulL (cost 3 j) (n j))
  rw [sum4, ← sub_sub, ← Finset.sum_sub_distrib]
  refine Price.sub (.sum fun j _ => ?_) (mulL (cost _ 3) (w.last m _))
  rw [← sub_mul, ← neg_sub]
  exact ((w.tuned.astral_gap h m.1 l i j).neg.mul ((w.price _ m.1).entry _ _)).mono
    (by linarith [h.spin_room, h.boost_pos])

end Law

/-! ## Chord integrals -/

theorem total_entry (e : Port) (f : Field4) (i j y) :
    e.total f y i j = e.total (fun z => f z i j) y :=
  e.total_map f (Matrix.entryLinearMap _ _ i j) y

def endband (e : Port) (l : K) := l = e.P.lowEdge ∨ l = e.P.highEdge

theorem Ready.ends (h : e.Ready) {l} (m : e.endband l) : l ∈ e.P.band := by
  rcases m with rfl | rfl
  · exact h.low
  · exact h.high

namespace Piece
variable (k : e.Piece b u p f) (h : e.Ready)
include k h

theorem lever : e.Piece b u p (e.lever f) where
  reg := k.reg.lever
  zero y m := by rw [Port.lever, k.zero y m, smul_zero]
  cap y a d := by rw [Port.lever, k.cap y a d, smul_zero]
  symm _ a := (k.symm _ a).smul _
  price _ a := smulL (h.band_price a.1) (k.price _ a)

variable [AxK.Theory]

theorem end_zero {l} (m : e.endband l) (a : y ∈ e.pad) : f (e.setR y l) = 0 :=
  k.zero _ (h.shelf_rim (h.pad_setR a.2 (h.ends m)) (h.rim_near_edge m y (by simp [box])))

theorem edge {l} (m : e.endband l) : e.Edge l f := by
  intro y a
  refine (Hol.const 0).congr (fun z n => (k.zero z (h.shelf_rim ?_ (h.rim_near_edge m y n))).symm)
  exact pad_near (h.pad_setR a.2 (h.ends m)) (e.box_mono h.T_pos.le n)

variable [ArcTheory] [TransferTheory] [FilterTheory] [IntegrationTheory]

theorem hol_total (a : y ∈ e.pad) : Hol (e.total f) (disc e.P.T y) :=
  k.reg.hol_total h (k.edge h (.inl rfl)) (k.edge h (.inr rfl)) a

theorem reg_total : e.Reg b (e.total f) :=
  k.reg.total h (k.edge h (.inl rfl)) (k.edge h (.inr rfl))

omit [TransferTheory] [FilterTheory] in
theorem dm_tang (a : y ∈ e.pad) (i j l) :
    e.total (fun z => dm f z (up i) j l) y = dm (e.total f) y (up i) j l := by
  change _ = difZ (fun z => e.total f z j l) y _
  rw [funext (total_entry e f j l)]
  exact ((k.reg.entry j l).total_dif h a (axis_last i)).symm

theorem dm_ray (a : y ∈ e.pad) (j l) :
    e.total (fun z => dm f z 3 j l) y = 0 :=
  (k.reg.entry j l).total_dif_ray h a
    (by rw [k.end_zero h (.inl rfl) a]; rfl)
    (by rw [k.end_zero h (.inr rfl) a]; rfl)

theorem turn_total (a : y ∈ e.pad) (x l) :
    e.total (turnLaw f x l) y =
      (∑ i, dm (e.total f) y (up i) (up i) l) + bend x (tang (e.total f y)) l := by
  unfold turnLaw
  rw [total_add, ← total_map, total_sum, sum4, k.dm_ray h a, add_zero]
  simp only [k.dm_tang h a]
  rfl

end Piece

namespace Piece
variable (k : e.Piece b u p f) (h : e.Ready)
include k h

theorem symm_total (a : y ∈ e.pad) : (e.total f y).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, total_entry, total_entry]
  exact h.total_congr (fun _ v => (k.symm _ (h.pad_setR a.2 v)).apply i j)

theorem zero_total (a : y ∈ e.pad) (m : e.core₂ < radius₂ (q y)) :
    e.total f y = 0 :=
  slot_zero fun v i => k.cap _ (h.pad_setR a.2 (h.band_interval i))
    (by rw [q_setR]; exact m)

variable [IntegrationTheory] [GenericTheory]

theorem price_total (a : y ∈ e.pad) : Price p (e.total f y) :=
  h.price_total k.reg.lifts a (fun _ v => k.price _ (h.pad_setR a.2 v))

/-- Also if the radius of the argument isn't actually in the band. -/
theorem price_total' (a : q y ∈ e.cone) : Price p (e.total f y) := by
  rw [← total_rad _ _ y e.P.lowEdge]
  exact k.price_total h (h.pad_setR a h.low)

end Piece

def post (e : Port) (x) := e.seat 0 x e.P.lowEdge

/-- Tangential zeroth moment, extended by zero to the whole angular
coordinate plane. -/
def chord (e : Port) (f : Field4) : KV 2 → Panel :=
  e.cone.indicator fun x => tang (e.total f (e.post x))

variable {x : KV 2} {ρ : K}

@[simp] theorem q_post (e : Port) (x) : q (e.post x) = x := q_pt ..

namespace Ready
variable (h : e.Ready)
include h

theorem post_pad (a : x ∈ e.cone) : e.post x ∈ e.pad :=
  ⟨by rw [post, h.seat_r]; exact h.low, by rwa [q_post]⟩

theorem post_disk (σ : e.Scope u t ρ) (b) (m : x ∈ Two.disk ρ) :
    e.post x ∈ e.aisle b u :=
  h.seat_disk σ b 0 m h.low

theorem cone_disk (σ : e.Scope u t ρ) (m : x ∈ Two.disk ρ) : x ∈ e.cone :=
  q_post e x ▸ (h.post_disk σ false m).1.2

end Ready

theorem lifts_post (e : Port) : Lifts e.post :=
  liftsOn_pt (.const _) .id (.const _)

theorem hol_post (e : Port) {U} : Hol e.post U :=
  fun _ a _ => arc_pt (.const _) a (.const _)

theorem disc_post (e : Port) : Set.MapsTo e.post (disc p x) (disc p (e.post x)) := by
  intro z d
  change High _ (pt _ _ _ - pt _ _ _)
  rw [pt_sub, sub_self, sub_self]
  exact high_pt .zero d .zero

theorem chord_post (f) (a : x ∈ e.cone) :
    e.chord f x = tang (e.total f (e.post x)) :=
  Set.indicator_of_mem a _

namespace Piece
variable (k : e.Piece b u p f) (h : e.Ready)
include k h

theorem chord_symm (x) : (e.chord f x).IsSymm := by
  by_cases d : x ∈ e.cone
  · rw [chord_post f d]
    exact (k.symm_total h (h.post_pad d)).submatrix up
  · rw [chord, Set.indicator_of_notMem d]
    exact Matrix.isSymm_zero

theorem chord_total (a : y ∈ e.pad) : e.chord f (q y) = tang (e.total f y) := by
  have i : e.post (q y) = e.setR (noon y) e.P.lowEdge := by simp [post, seat, noon, setR, withRad]
  rw [chord_post f a.2, i, total_rad, ← noon_shift]
  exact congrArg tang (k.reg.slot_time h a h.low h.high _)

variable [IntegrationTheory]

theorem chord_lifts : Lifts (e.chord f) :=
  h.lifts_cone
    (((h.lifts_total k.reg.lifts).comp (e.lifts_post.mono (Set.subset_univ _))
      (fun _ => h.post_pad)).linear tangential)
    (fun x a d => by
      rw [k.zero_total h (h.post_pad a) (by rwa [q_post])]
      rfl)

variable [AxK.Theory] [ArcTheory] [TransferTheory] [FilterTheory]

theorem chord_hol (x) : Hol (e.chord f) (disc e.P.T x) := by
  by_cases a : x ∈ e.cone
  · exact (hol_tang ((k.hol_total h (h.post_pad a)).comp e.hol_post
      e.disc_post)).congr
      (fun _ n => (chord_post f (cone_near a (High.mono n h.T_pos.le))).symm)
  · refine (Hol.const 0).congr (fun z n => (Set.indicator_of_notMem (fun m => a ?_) _).symm)
    exact cone_near m (by simpa only [neg_sub] using (High.mono n h.T_pos.le).neg)

theorem chord_stress [GenericTheory] : Two.Stress e.P.T p (e.chord f) where
  lifts := k.chord_lifts h
  hol := k.chord_hol h
  symm := k.chord_symm h
  price x := by
    by_cases a : x ∈ e.cone
    · rw [chord_post _ a]
      exact price_tang (k.price_total h (h.post_pad a))
    · rw [chord, Set.indicator_of_notMem a]
      exact .zero

theorem chord_dm (a : y ∈ e.pad) (i j l) :
    dm (e.total f) y (up i) (up j) (up l) =
      difZ (e.chord f) (q y) (leg i) j l := by
  have d := has_q y (axis (up i))
  rw [q_axis] at d
  change difZ (fun z => e.total f z (up j) (up l)) y (axis (up i)) = _
  apply HasDifZ.difZ
  exact ((d.comp ⟨_, k.chord_hol h _⟩).entryZ j l).congr
    ((h.wide_pad.near a).mono (fun _ m => congrArg (fun f : Panel => f j l) (k.chord_total h m)))

theorem total_dip (a : y ∈ e.pad) (l) :
    e.total (turnLaw f (q y) (up l)) y = dip (e.chord f) (q y) l := by
  rw [k.turn_total h a, dip, k.chord_total h a, Fin.sum_univ_succ]
  simp only [k.chord_dm h a, leg_zero, leg_succ, difZ_dir_zero, Matrix.zero_apply, zero_add]

end Piece

/-- Through this chord we enjoy the flux and divergence estimates
with a little clearance for angular differentiation. -/
def filled (e : Port) (b : Bool) (u : Turn) (y : V) :=
  ∀ v ∈ e.P.band, e.setR y v ∈ e.aisle b u

namespace Ready
variable (h : e.Ready)
include h

theorem filled_near [AxK.Theory] (k : e.filled b u y) {z} (n : z ∈ disc e.P.T y) :
    e.filled b u z :=
  fun _ v => h.aisle_near (k _ v) (h.box_setR n (by simp))

theorem filled_disk (σ : e.Scope u t ρ) (b) (m : q y ∈ Two.disk ρ) :
    e.filled b u y :=
  fun _ v => σ.fills b (by rwa [q_setR]) (by rwa [h.r_setR])

end Ready

namespace Law
variable [IntegrationTheory] [GenericTheory] (k : e.Law b u p g f) (h : e.Ready)
include k h

theorem total_last (m : e.filled b u y) (i) :
    Price (p + 3 * e.boost) (e.total f y i 3) := by
  rw [← total_rad _ _ y e.P.lowEdge, total_entry]
  exact h.price_total (k.reg.lifts.entry _ _) (m _ h.low).1
    (fun _ v => by rw [setR_setR]; exact k.last (m _ v) _)

variable [AxK.Theory] [ArcTheory] [TransferTheory] [FilterTheory]

theorem dm_last (a : y ∈ e.pad) (m : e.filled b u y) (i) :
    Price (p + e.boost) (dm (e.total f) y i i 3) := by
  have s : Screen e.P.T (p + 3 * e.boost) y (fun z => e.total f z i 3) :=
    ⟨(k.hol_total h a).entryZ i 3, fun _ n => k.total_last h (h.filled_near m n) i⟩
  exact (s.dif (price_axis i)).price.mono (by linarith [h.T_pos, h.G_room, h.boost_room])

variable [KerrK.Theory]

theorem integrated (a : y ∈ e.pad) (m : e.filled b u y) (l) :
    Price (p + e.boost) (e.total (turnLaw f (q y) l) y) := by
  have d : LiftsOn (turnLaw f (q y) l) e.pad :=
    (Reg.sum (fun i => (((k.reg.dm' h).proj i).entry i l))).lifts.add (k.reg.lifts.linear _)
  apply h.price_total d a
  intro v n
  have c := k.point h (m _ n) l
  rw [q_setR] at c
  exact c.mono (by linarith [h.boost_pos])

theorem tr (a : y ∈ e.pad) (m : e.filled b u y) :
    Price (p + e.boost) (Two.tr (q y) (e.chord f (q y))) := by
  have d := k.integrated h a m 3
  rw [k.turn_total h a, bend_three, ← sub_eq_add_neg, ← k.chord_total h a] at d
  simpa only [sub_sub_cancel] using (Price.sum (s := Finset.univ) (fun i _ => k.dm_last h a m (up i))).sub d

theorem dive (a : y ∈ e.pad) (m : e.filled b u y) :
    Price (p + e.boost) (Two.dive (e.chord f) (q y)) := by
  refine price_dive ⟨_, k.chord_hol h _⟩ (k.chord_symm h _) (fun i => ?_)
  rw [← k.total_dip h a]
  exact k.integrated h a m _

theorem tt (σ : e.Scope u t ρ) : Two.ApproxTT ρ (p + e.boost) (e.chord f) where
  trace x m := by
    rw [← q_post e x]
    exact k.tr h (h.post_disk σ b m).1 (h.filled_disk σ b (by rwa [q_post]))
  divergence x m := by
    rw [← q_post e x]
    exact k.dive h (h.post_disk σ b m).1 (h.filled_disk σ b (by rwa [q_post]))

def request (k : e.Law b u p g f) (h : e.Ready) (σ : e.Scope u t ρ) :
    e.Joint p ρ :=
  ⟨_, _, k.chord_stress h, (k.lever h).chord_stress h, k.tt h σ⟩

end Law

/-! ## Ask for and balance moments -/

theorem lower_sub (x i j) : Two.lower x (i - j) = Two.lower x i - Two.lower x j := by
  rw [Two.lower, mul_sub, sub_mul, smul_sub]
  rfl

theorem lie_zero (x) : Two.lieCov 0 x = 0 := by
  have z : ktx 0 (0 : KV 2) = 0 := by ext i; fin_cases i <;> rfl
  ext i j
  simp only [Two.lieCov, Pi.zero_apply, Matrix.add_apply, Matrix.transpose_apply, Matrix.of_apply]
  rw [show ksp (0 : KV 3) = 0 from rfl, z, Pi.zero_apply, Pi.zero_apply,
    show difZ 0 x _ = (0 : KV 3) from difZ_const 0 _ _,
    show difZ 0 x _ = (0 : KV 3) from difZ_const 0 _ _]
  simp

variable {X Y X' Y' : KV 2 → Panel}

theorem Balanced.of_small [AxK.Theory] (m : ∀ x ∈ Two.disk ρ,
    Price 0 x ∧ Price (p + e.boost) (X x) ∧ Price (p + e.boost) (Y x)) :
    e.Balanced p ρ X Y := by
  refine ⟨fun x k => (m x k).2.1, 0, 0,
    ⟨fun _ => .const 0, .const 0, fun _ => .zero⟩,
    ⟨fun _ => .const 0, .const 0, fun _ => .zero⟩, fun x k => ?_⟩
  rw [lie_zero, Pi.zero_apply, zero_smul, add_zero, sub_zero]
  exact price_lower (m x k).1 (m x k).2.2

theorem Balanced.change [AxK.Theory] (j : e.Balanced p ρ X Y)
    (m : ∀ x ∈ Two.disk ρ, Price 0 x ∧ Price (p + e.boost) (X' x - X x) ∧
      Price (p + e.boost) (Y' x - Y x)) :
    e.Balanced p ρ X' Y' := by
  obtain ⟨d, V, c, v, w, g⟩ := j
  refine ⟨fun x k => dock (m x k).2.1 (d x k), V, c, v, w, fun x k => ?_⟩
  apply dock _ (g x k)
  rw [sub_sub_sub_cancel_right, ← lower_sub]
  exact price_lower (m x k).1 (m x k).2.2

theorem chord_sub (e : Port) (f g) (x) :
    e.chord (f - g) x = e.chord f x - e.chord g x := by
  by_cases a : x ∈ e.cone
  · rw [chord_post _ a, chord_post _ a, chord_post _ a, ← tang_sub, ← total_sub]
    rfl
  · simp only [chord, Set.indicator_of_notMem a, sub_zero]

theorem lever_sub (e : Port) (f g : Field4) :
    e.lever (f - g) = e.lever f - e.lever g := by
  funext y
  exact smul_sub _ _ _

theorem post_setR (e : Port) (x v) :
    e.setR (e.post x) v = pt 0 x (3 + e.P.s * v) := by
  simp [post, seat, setR, withRad]

theorem chord_moment (b f) (a : x ∈ e.cone) :
    e.chord (stress b f) x = e.P.moment b f 0 x := by
  simp only [chord_post _ a, total, slot, post_setR, Pier.moment, pow_zero, one_smul]
  rfl

namespace Ready
variable (h : e.Ready)
include h

theorem lever_moment (b f) (a : x ∈ e.cone) :
    e.chord (e.lever (stress b f)) x = e.P.moment b f 1 x := by
  simp only [chord_post _ a, total, slot, lever, h.r_setR]
  simp only [post_setR, Pier.moment, pow_one]
  rfl

variable [IntegrationTheory] [GenericTheory]

theorem chord_price (σ : e.Scope u t ρ) (m : x ∈ Two.disk ρ)
    (l : LiftsOn f e.pad) (k : ∀ y ∈ e.aisle b u, Price p (f y)) :
    Price p (e.chord f x) := by
  rw [chord_post _ (h.cone_disk σ m)]
  exact price_tang (h.price_total l (h.post_disk σ b m).1
    (fun _ v => k _ (h.filled_disk σ b (by rwa [q_post]) _ v)))

variable [AxK.Theory] [ArcTheory]

theorem chord_gap (σ : e.Scope u t ρ) (m : x ∈ Two.disk ρ)
    (l : LiftsOn f e.pad) (j : Lifts g)
    (k : ∀ y ∈ e.aisle b u, Price p (f y - stress b g y)) :
    Price p (e.chord f x - e.P.moment b g 0 x) ∧
      Price p (e.chord (e.lever f) x - e.P.moment b g 1 x) := by
  have a := h.cone_disk σ m
  rw [← chord_moment _ _ a, ← h.lever_moment _ _ a, ← chord_sub, ← chord_sub, ← lever_sub]
  have v := l.sub (h.lifts_stress b j)
  exact ⟨h.chord_price σ m v k,
    h.chord_price (b := b) σ m ((e.reg_r b).lifts.smul v)
      (fun _ d => smulL (h.band_price d.1.1) (k _ d))⟩

end Ready

/-- Balanced on the disk, with zeroth and first moments of the
very same field. -/
def TruePair (e : Port) (p : ℝ) (ρ : K) (f : Field4) :=
  e.Balanced p ρ (e.chord f) (e.chord (e.lever f))

theorem Ready.cap_high (h : e.Ready) (k : p ≤ 225 * e.cap) :
    p + e.boost ≤ 300 * e.cap := by
  linarith [h.boost_pos, h.spin_room, h.W_room, h.H_room, h.cap_room]

namespace Wick
variable [IntegrationTheory] [GenericTheory] [AxK.Theory] [ArcTheory]
  (w : e.Wick b s u) (h : e.Ready)
include h

theorem initial (σ : e.Scope u t ρ) (k : e.Funded s e.H g f)
    (j : e.Prepared f) : e.TruePair e.H ρ (w.error f) := by
  obtain ⟨D, l, gap, v⟩ := j.moments
  apply Balanced.of_small
  intro x m
  have c := v ρ (h.whole σ) b x m
  have a := h.chord_gap σ m (w.piece k h).reg.lifts l (b := b) (p := e.H + e.boost) (by
    intro y i
    have z := h.stress_price (f := f - D) i.1 (gap _ (aisle_hall i))
    rw [stress_sub, Pi.sub_apply] at z
    rw [← sub_add_sub_cancel (w.error f y) (stress b f y)]
    exact ((w.error_price k h i).mono (h.cap_high k.cap)).add z)
  exact ⟨h.cone_price (h.cone_disk σ m), dock a.1 c.1, dock a.2 c.2⟩

theorem update (σ : e.Scope u t ρ) (k : e.Funded s p g f)
    {f' p'} (k' : e.Funded s p' g f')
    (j : e.Balanced p ρ (e.chord (w.error f) + e.P.moment b (f' - f) 0)
      (e.chord (e.lever (w.error f)) + e.P.moment b (f' - f) 1)) :
    e.TruePair p ρ (w.error f') := by
  apply j.change
  intro x m
  rw [Pi.add_apply, Pi.add_apply, ← sub_sub, ← sub_sub (e.chord (e.lever _) _),
    ← chord_sub, ← chord_sub, ← lever_sub]
  refine ⟨h.cone_price (h.cone_disk σ m), h.chord_gap σ m
    ((w.piece k' h).reg.lifts.sub (w.piece k h).reg.lifts)
    (k'.weft.lifts.sub k.weft.lifts) (fun y i => ?_)⟩
  rw [stress_sub, Pi.sub_apply, Pi.sub_apply, sub_sub_sub_comm]
  exact ((w.error_price k' h i).sub (w.error_price k h i)).mono (h.cap_high k.cap)

end Wick

/-! ## Reduction to an impulse construction -/

/-- Data for one balanced problem with a gauge target. -/
structure Source (e : Port) (b : Bool) (u : Turn) (p : ℝ) (g f : Field4)
    (d : V → V) : Prop extends Law e b u (p - e.G / 100) (pull b g) f where
  lo : e.H ≤ p
  fit : e.Fit g
  dReg : e.Reg b d
  dZero : ∀ y ∈ e.shelf b u, d y = 0
  dCap : ∀ y ∈ e.pad, e.core₂ < radius₂ (q y) → d y = 0
  dPrice : ∀ y ∈ e.pad, Price (p - e.G / 100) (d y)

/-- The patch before trimming to the aisle. -/
structure Weld (e : Port) (b : Bool) (t : Turn) (p : ℝ) (g f : Field4)
    (d : V → V) (k : Field4) : Prop where
  reg : e.Reg b k
  symm : ∀ y ∈ e.pad, (k y).IsSymm
  price : ∀ y ∈ e.pad, Price p (k y)
  zero : ∀ y ∈ e.shelf b t, k y = 0
  density : ∀ y ∈ e.aisle b t, Price (p + e.G)
    (e.vacuum (pull b g + k) y - e.vacuum (pull b g) y + f y)
  gauge : ∀ y ∈ e.aisle b t ∩ e.arm t, Price (p + e.G)
    (N (DeT.w (pull b g + k) (pull b e.bg) - e.needle b g) y - d y)

def Solder (e : Port) : Prop :=
  ∀ {b u t p g f d ρ}, u < t → e.Scope u t ρ →
    e.Source b u p g f d → e.TruePair p ρ f → ∃ k, e.Weld b t p g f d k

variable [AxK.Theory] [ArcTheory]

namespace Wick
open Filter

variable (w : e.Wick b s u) (h : e.Ready)
include h

omit [ArcTheory] in
theorem trim_eq (k : Field4) (a : y ∈ e.aisle b u) :
    (fun z => w.trim z • k z) =ᶠ[nhdsZ y] k := by
  refine mem_nhdsZ.mpr ⟨e.P.T + e.spin, fun z n => ?_⟩
  change w.trim z • k z = k z
  rw [w.whole (h.aisle_near a (h.disc_box _ _ n)), one_smul]

variable [TransferTheory] [FilterTheory] [ZoomTheory] [KerrK.Theory] [EE.Theory]
  [Radial.Theory]

theorem source (su : s < u) (lo : e.H ≤ p) (k : e.Funded s (p - e.G / 100) g f) :
    e.Source b u p g (w.error f) (w.correction g) where
  toLaw := w.law k h su
  lo := lo
  fit := k.fit
  dReg := w.reg_correction k h
  dZero _ := w.correction_zero
  dCap y a m := by rw [correction, (w.cut a (h.off_cap m)).2.1, zero_smul]
  dPrice _ := w.correction_price k

theorem patch (S : e.Solder) (su : s < u) (ut : u < t)
    (σ : e.Scope u t ρ) (lo : e.H ≤ p) (k : e.Funded s (p - e.G / 100) g f)
    (v : e.TruePair p ρ (w.error f)) :
    ∃ L, e.Patch b t p g f L := by
  obtain ⟨l, m⟩ := S ut σ (w.source h su lo k) v
  let L y := w.trim y • l y
  have z (y) (a : y ∈ e.aisle b t) :
      pull b g + L =ᶠ[nhdsZ y] pull b g + l :=
    .add .rfl (w.trim_eq h l (aisle_mono ut a))
  refine ⟨L, ⟨(w.tr.reg h b).smul m.reg,
    fun y a => by unfold L; rw [m.zero y a, smul_zero],
    fun y a c => by unfold L; rw [(w.cut a (h.off_cap c)).2.2, zero_smul],
    fun _ a => (m.symm _ a).smul _, fun _ a => smulL (w.tr.price _) (m.price _ a)⟩, ?_, ?_⟩
  · intro y a
    rw [vacuum_congr _ (z _ a)]
    have n := (w.error_price k h (aisle_mono ut a)).mono
      (show p + e.G ≤ 300 * e.cap by linarith [h.cap_high k.cap, h.boost_room, h.G_pos])
    have d := (m.density y a).sub n
    rwa [add_sub_assoc, sub_sub_cancel] at d
  · intro y a
    have n := m.gauge _ a
    rw [w.correction_eq k h ⟨aisle_mono ut a.1, arm_mono ut a.2⟩, sub_neg_eq_add] at n
    rwa [N, difZ_congr ((gauge_congr _ (z _ a.1)).sub .rfl)]

end Wick

variable [TransferTheory] [FilterTheory] [ZoomTheory] [KerrK.Theory] [EE.Theory]
  [Radial.Theory] [IntegrationTheory] [GenericTheory]

namespace Authority
variable {I : Type} {F : I → Field4 → Field4} {i : I}
  (a : e.Authority F) (h : e.Ready)
include a h

theorem adjust (su : s < u) (σ : e.Scope u t ρ) (w : ∀ b, e.Wick b s u)
    (k : e.Funded s p g (F i g))
    (d : (p = e.H ∧ e.Prepared (F i g)) ∨ e.H + e.G ≤ p) :
    ∃ j, e.Funded s (p - e.G / 100) g (F j g) ∧ ∀ b, e.TruePair p ρ ((w b).error (F j g)) := by
  have l : p - e.G / 100 ≤ p := by linarith [h.G_pos]
  rcases d with ⟨rfl, start⟩ | d
  · exact ⟨i, a.fund (k.weaken l (by intro x _; rw [sub_self]; exact .zero)) (l.trans k.cap),
      fun b => (w b).initial h σ k start⟩
  · obtain ⟨j, r⟩ := a.update i k.fit d k.cap (h.whole σ)
      (fun b => ((w b).law k h su).request h σ)
    have k' := a.fund (k.weaken (f' := F j g) l r.bound) (l.trans k.cap)
    exact ⟨j, k', fun b => (w b).update h σ k k' (r.moments b)⟩

theorem conclude [Muffle.Theory] [Ell.GaugeTheory] (S : e.Solder) :
    ∃ i g, e.Bridge g (F i g) := by
  apply a.finish h
  intro s t p i g st lo k d
  obtain ⟨u, su, ut⟩ := exists_between st
  obtain ⟨ρ, σ⟩ := h.scope ut
  let w b := (h.wick b su).some
  obtain ⟨j, k', v⟩ := a.adjust h su σ w k d
  exact ⟨j, k'.toKept, fun b => (w b).patch h S su ut σ lo k' (v b)⟩

end Authority
end

/-!
# Leading radial match modulo gauge

We work throughout the polar chart (so radius is the last coordinate).
Our source has already had its two moments balanced. The radial
problem has its natural primitive from either end; on the disk
of full chords we check its jump. The first moment, in particular,
was prepared modulo gauge and trace on the cylinder — this gives a
covector on the slab accounting for this jump in the important
(tangential) slots.

We glue across the waist, tapering out this infinitesimal gauge.
Precisely:

* On the arms, our metric correction `raw` is exactly the primitive
  from its own end. Use the radial lemma (for density and gauge).
* On the disk, we can also use the radial lemma on one primitive
  patched across the **full chords**, `float`, based at one end:
  now the discrepancy from the desired impulse can be paid for by
  adjusting the auxiliary gauge target (and paying the small
  tangential error).
* `float` differs from `raw` by a pure infinitesimal gauge (based
  at the anchor). Thus the two yield effectively the same density.
  Indeed the effect of this gauge can be computed using the
  linearization at the anchor itself, with a small result via the
  Lie identity. See `Fit.switch` for that estimate.

This solves a single balanced problem; `Authority.conclude` does
the rest.
-/

open Ultra ZoomCalc Cal
open scoped Matrix

variable [Zoom]

open EE.Spot Filter
open Pier (tang)

variable {e : Port} {b : Bool} {y : V} {u t : Turn} {ρ : K}
  {p : ℝ} {f g : Field4} {d ξ : V → V}

/-- Impulse field used for primitives. Metric and conormal arguments
set at the cylinder. -/
def drum (f : Field4) (d : V → V) : Field4 := fun y => pulse (q y) (f y) (d y)

theorem total_tang (e : Port) (f : Field4) (y) :
    tang (e.total f y) = e.total (fun z => tang (f z)) y :=
  e.total_map f tangential y

namespace Ready
variable (h : e.Ready)
include h

theorem drum_total (f d y) :
    tang (e.total (drum f d) y) = tang (shellLoad (q y) (e.total f y)) := by
  rw [total_map, total_tang, total_tang]
  apply h.total_congr
  intro v _
  rw [drum, q_setR, pulse_tang]

theorem drum_lever (f d y) :
    tang (e.total (e.lever (drum f d)) y) = tang (shellLoad (q y) (e.total (e.lever f) y)) := by
  rw [total_map, total_tang, total_tang]
  apply h.total_congr
  intro v _
  rw [lever, lever, map_smul, tang_smul, tang_smul, drum, q_setR, pulse_tang]

theorem drum_jump (f d y) :
    tang (e.jump (drum f d) y) =
    e.r y • tang (shellLoad (q y) (e.total f y)) -
    tang (shellLoad (q y) (e.total (e.lever f) y)) := by
  rw [jump, tang_sub, tang_smul, h.drum_total, h.drum_lever]

end Ready

/-- A broad gauge potential that accounts for the jump where the
two metric primitives are to be compared. -/
structure Hook (e : Port) (b : Bool) (ρ : K) (p : ℝ) (m : Field4) (ξ : V → V) : Prop where
  reg : e.Reg b ξ
  size : ∀ y ∈ e.pad, Screen e.P.T (p - e.G / 100) y ξ
  match_jump : ∀ y ∈ e.court ρ, Price (p + e.boost)
    (tang (deform (e.stay b) ξ y - e.jump m y))

theorem hol_stack {U} {X : V → KV 3} {c : V → K} (x : Hol X U) (v : Hol c U) :
    Hol (fun y => stack (X y) (c y)) U := by
  refine hol_pi_iff.mpr (fun i => lastCases i ?_ ?_)
  · intro j; simp only [stack_up]; exact x.apply j
  · simpa only [stack_last]

theorem Reg.stack {X : V → KV 3} {c : V → K} (x : e.Reg b X) (v : e.Reg b c) :
    e.Reg b (fun y => stack (X y) (c y)) := by
  refine pi (fun i => lastCases i ?_ ?_)
  · intro j; simp only [stack_up]; exact x.proj j
  · simpa only [stack_last]

namespace Ready
variable [AxK.Theory] (h : e.Ready)
include h

theorem q_price (a : y ∈ e.pad) {z} (n : z ∈ disc e.P.T y) : Price 0 (q z) :=
  h.cone_price (cone_near a.2 (disc_q (High.mono n h.T_pos.le)))

omit [AxK.Theory] in
theorem reg_two {F R : Type} [Arcs F] [Prices F] [Reps F R] {c : KV 2 → F}
    (v : Two.Regular e.P.T p c) (b) : e.Reg b (fun y => c (q y)) :=
  ⟨v.lifts.comp (liftsOn_q .id) (fun _ _ => trivial),
    fun _ _ => (hol_q (v.hol _)).mono (fun _ n => (h.cell_box _ _ n).1),
    fun _ _ => rfl⟩

variable [ArcTheory] [KerrK.Theory] {X : KV 2 → KV 3} {c : KV 2 → K}

theorem reg_crown (x : Two.Regular e.P.T p X) (v : Two.Regular e.P.T p c)
    (k : e.Reg b f) : e.Reg b (crown X c f) := by
  have s := h.reg_q b lifts_shell hol_shell
  have t := (h.reg_q b lifts_volt hol_volt).inv h (fun _ a => exact_volt (h.cone_price a.2))
  have r : e.Reg b (fun y => tracePart (q y) (f y)) :=
    (((Reg.const _).mul t).mul ((Reg.const _).mul (s.pair k))).neg
  exact ((Reg.const _).smul (h.reg_two x b)).stack
    ((Reg.const _).mul (((Reg.const _).mul (h.reg_two v b)).add r))

theorem screen_crown (x : Two.Regular e.P.T p X) (v : Two.Regular e.P.T p c)
    (k : Screen e.P.T p y f) (a : y ∈ e.pad) :
    Screen e.P.T p y (crown X c f) := by
  refine ⟨?_, fun _ n => price_crown (h.q_price a n) (x.price _) (v.price _) (k.bound _ n)⟩
  have sub : disc e.P.T (q y) ⊆ disc 0 (q y) := fun _ n => High.mono n h.T_pos.le
  have s := hol_q ((hol_shell _).mono sub)
  have t := (hol_q ((hol_volt _).mono sub)).inv (fun _ n => exact_volt (h.q_price a n))
  have r : Hol (fun z => tracePart (q z) (f z)) (disc e.P.T y) :=
    (((Hol.const _).mul t).mul ((Hol.const _).mul (hol_pair s k.hol))).neg
  exact hol_stack ((Hol.const _).smul (hol_q (x.hol _)))
    ((Hol.const _).mul (((Hol.const _).mul (hol_q (v.hol _))).add r))

end Ready

theorem Piece.screen_total [AxK.Theory] [ArcTheory] [IntegrationTheory] [GenericTheory]
    [TransferTheory] [FilterTheory] (k : e.Piece b u p f) (h : e.Ready)
    (a : y ∈ e.pad) : Screen e.P.T p y (e.total f) :=
  ⟨k.hol_total h a, fun _ n => k.price_total' h
    (cone_near a.2 (disc_q (High.mono n h.T_pos.le)))⟩

namespace Source
variable (w : e.Source b u p g f d) (h : e.Ready)
include w h

theorem drummer [AxK.Theory] [ArcTheory] [KerrK.Theory] :
    e.Piece b u (p - e.G / 100) (drum f d) where
  reg := w.reg.pulses w.dReg h
  symm _ a := pulse_symm _ (w.symm _ a) _
  price _ a := price_pulse (h.cone_price a.2) (w.price _ a) (w.dPrice _ a)
  zero y a := by rw [drum, w.zero _ a, w.dZero _ a, pulse_zero]
  cap y a n := by rw [drum, w.cap _ a n, w.dCap _ a n, pulse_zero]

variable [IntegrationTheory] [GenericTheory]

theorem total_tiny (σ : e.Scope u t ρ) (v : e.TruePair p ρ f)
    (m : y ∈ e.court ρ) : Price (p + e.boost) (e.total f y) := by
  have tiny := v.1 _ (court_disk m)
  rw [w.chord_total h m.1] at tiny
  exact price_slots (w.symm_total h m.1) tiny
    (fun _ => (w.total_last h (h.filled_disk σ b (court_disk m)) _).mono
      (by linarith [h.G_pos, h.boost_room]))

variable [AxK.Theory] [ArcTheory] [KerrK.Theory] [TransferTheory] [FilterTheory]
  [ZoomTheory]

theorem hook (σ : e.Scope u t ρ) (v : e.TruePair p ρ f) :
    ∃ ξ, e.Hook b ρ p (drum f d) ξ := by
  obtain ⟨X, c, x, l, r⟩ := v.2
  let n := e.total (e.lever f)
  let ξ := crown X c n
  have piece := w.lever h
  have size y (a : y ∈ e.pad) : Screen e.P.T (p - e.G / 100) y ξ :=
    h.screen_crown x l (piece.screen_total h a) a
  refine ⟨ξ, h.reg_crown x l (piece.reg_total h), size, fun y m => ?_⟩
  have bal := r _ (court_disk m)
  rw [piece.chord_total h m.1] at bal
  have s : Price (p + e.boost) (stretch ξ y + tang (shellLoad (q y) (n y))) :=
    stretch_balance ⟨_, x.hol _⟩ bal
  have tiny := smulL (h.band_price m.1.1)
    (price_tang (price_shellLoad (h.cone_price m.1.2) (w.total_tiny h σ v m)))
  rw [tang_sub, h.drum_jump, ← sub_add_sub_cancel _ (stretch ξ y), sub_sub_eq_add_sub]
  exact ((stretch_error (size y m.1).price ((h.tuned_stay b).astral_gap h m.1)).mono
    (by linarith [h.G_pos, h.boost_room, h.spin_room])).add (s.sub tiny)

end Source

namespace Reg
variable [AxK.Theory] [ArcTheory]
  (k : e.Reg b f) (h : e.Ready)
include k h

theorem n_entry (a : y ∈ e.pad) (i j) :
    N f y i j = N (fun z => f z i j) y :=
  (((k.holAt h a).hasDifZ ray).entryZ i j).difZ.symm

theorem n_symm (s : ∀ z ∈ e.pad, (f z).IsSymm) (a : y ∈ e.pad) : (N f y).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, k.n_entry h a, k.n_entry h a]
  exact difZ_congr ((h.wide_pad.near a).mono (fun _ m => (s _ m).apply i j)) _

variable [TransferTheory] [FilterTheory]

theorem normal : e.Reg b (N f) := k.dif h ray

theorem nn_add (v : e.Reg b g) (a : y ∈ e.pad) :
    N (N (f + g)) y = N (N f) y + N (N g) y := by
  have z : N (f + g) =ᶠ[nhdsZ y] N f + N g :=
    (h.wide_pad.near a).mono fun _ m => (k.holAt h m).difZ_add (v.holAt h m) ray
  rw [N, difZ_congr z]
  exact ((k.normal h).holAt h a).difZ_add ((v.normal h).holAt h a) ray

theorem nn_entry (a : y ∈ e.pad) (i j) :
    N (N f) y i j = N (N (fun z => f z i j)) y := by
  rw [(k.normal h).n_entry h a]
  exact difZ_congr ((h.wide_pad.near a).mono (fun _ m => k.n_entry h m i j)) _

theorem nn_symm (s : ∀ z ∈ e.pad, (f z).IsSymm) (a : y ∈ e.pad) :
    (N (N f) y).IsSymm :=
  (k.normal h).n_symm h (fun _ => k.n_symm h s) a

end Reg

theorem deform_scale [ArcTheory] {c : K}
    (h : HolAt ξ y) (m : d =ᶠ[nhdsZ y] fun z => c • ξ z) :
    deform g d y = c • deform g ξ y := by
  have u i j : dv d y i j = c * dv ξ y i j := by
    exact ((((h.apply j).hasDifZ (axis i)).const_smul c).congr
      (m.symm.fun_comp fun v => v j)).difZ
  ext i j
  simp only [deform, Matrix.add_apply, Matrix.transpose_apply, Matrix.of_apply,
    Matrix.smul_apply, nablaCov, EE.nablaCov, u, here m, Pi.smul_apply, smul_eq_mul]
  rw [mul_add, mul_sub, mul_sub, Finset.mul_sum, Finset.mul_sum]
  simp only [mul_left_comm c]

theorem slot_entry (e : Port) (f : Field4) (y l r i j) :
    e.slot f y l r i j = e.slot (fun z => f z i j) y l r :=
  map_integralZ (boxZ l r) (fun v => f (e.setR y v)) (Matrix.entryLinearMap _ _ i j)

namespace Piece
variable (k : e.Piece b u p f) (h : e.Ready) {l : K}
include k h

theorem symm_jump (a : y ∈ e.pad) : (e.jump f y).IsSymm :=
  ((k.symm_total h a).smul _).sub ((k.lever h).symm_total h a)

theorem symm_prim (m : l ∈ e.P.band) (a : y ∈ e.pad) : (e.prim f l y).IsSymm := by
  ext i j
  rw [prim, Matrix.transpose_apply, slot_entry, slot_entry]
  exact integralZ_congr (fun _ v =>
    (k.symm _ (h.pad_setR a.2 (Ready.band_box m a.1 v))).apply i j)

theorem symm_twice (m : l ∈ e.P.band) (a : y ∈ e.pad) : (e.twice f l y).IsSymm :=
  (((k.symm_prim h m a).smul _).sub ((k.lever h).symm_prim h m a)).smul _

theorem untouched [AxK.Theory] (a : y ∈ e.shelf b u) :
    e.twice f (e.edge y) y = 0 :=
  twice_zero fun _ i => k.zero _ (h.shelf_along a i)

variable [AxK.Theory] [ArcTheory] [TransferTheory] [FilterTheory] [IntegrationTheory]

theorem reg_jump : e.Reg b (e.jump f) :=
  k.reg.jump h (k.edge h (.inl rfl)) (k.edge h (.inr rfl))

theorem reg_twice (m : e.endband l) : e.Reg b (e.twice f l) :=
  k.reg.twice h (h.ends m) (k.edge h m)

theorem nn_twice (m : e.endband l) (a : y ∈ e.pad) : N (N (e.twice f l)) y = f y :=
  k.reg.dif_dif_twice h (h.ends m) (k.edge h m) a

theorem hol_jump (a : y ∈ e.pad) :
    Hol (e.jump f) (disc e.P.T y) :=
  (e.hol_r.smul (k.hol_total h a)).sub ((k.lever h).hol_total h a)

omit [AxK.Theory] [ArcTheory] [TransferTheory] [FilterTheory]

theorem price_twice [GenericTheory] (a : y ∈ e.pad) :
    Price (p + 2 * e.spin) (e.twice f e.P.lowEdge y) ∧ Price p (e.jump f y) :=
  h.price_twice k.reg h.low a (fun _ v => k.price _ (h.pad_setR a.2 v))

end Piece

/-! ## Matched patch construction -/

/-- Data of a gauge splice. -/
structure Rig (e : Port) (b : Bool) (u : Turn) (ρ : K) (p : ℝ) (m : Field4) where
  piece : e.Piece b u (p - e.G / 100) m
  splice : e.Splice
  ξ : V → V
  hook : e.Hook b ρ p m ξ

namespace Rig
variable {m : Field4} (r : e.Rig b u ρ p m)

/-- The taper includes the overall factor of the second primitive. -/
def mask (y) := e.P.s ^ 2 * r.splice.gate y

/-- Covector generating the gauge. -/
def key (y) := r.mask y • r.ξ y

/-- Modification of the metric primitive if gauged. -/
def ballast (y) := r.mask y • (deform (e.stay b) r.ξ y - e.jump m y)

/-- Alternate correction used for the density estimate through the court. -/
def float := e.twice m e.P.lowEdge + r.ballast

/-- Actual correction (before trimming). -/
def raw := r.float - deform (e.stay b) r.key

variable (h : e.Ready)
include h

theorem symm_ballast (a : y ∈ e.pad) : (r.ballast y).IsSymm :=
  ((deform_symm ..).sub (r.piece.symm_jump h a)).smul _

theorem symm_float (a : y ∈ e.pad) : (r.float y).IsSymm :=
  (r.piece.symm_twice h h.low a).add (r.symm_ballast h a)

theorem symm_raw (a : y ∈ e.pad) : (r.raw y).IsSymm :=
  (r.symm_float h a).sub (deform_symm ..)

theorem price_mask (y) : Price (2 * e.spin) (r.mask y) :=
  mulR (by simpa only [Nat.cast_ofNat] using h.s_price.price.pow 2) (r.splice.silk.price y)

theorem screen_mask (y) : Screen (e.P.T + e.spin) (2 * e.spin) y r.mask :=
  ⟨(Hol.const _).mul ((r.splice.silk.hol y).mono (h.disc_box ..)),
    fun _ _ => r.price_mask h _⟩

theorem screen_key (a : y ∈ e.pad) :
    Screen (e.P.T + e.spin) (2 * e.spin + (p - e.G / 100)) y r.key := by
  have v := (r.hook.size _ a).narrow (le_add_of_nonneg_right h.spin_pos.le) le_rfl
  exact ⟨(r.screen_mask h y).hol.smul v.hol,
    fun _ n => (r.price_mask h _).smul (v.bound _ n)⟩

variable [AxK.Theory]

theorem reg_mask : e.Reg b r.mask :=
  (Reg.const _).mul (r.splice.silk.reg h b)

theorem reg_key : e.Reg b r.key :=
  (r.reg_mask h).smul r.hook.reg

omit [AxK.Theory] in
theorem mask_outside (a : y ∈ e.pad) (arm : y ∈ e.arm t) :
    r.mask =ᶠ[nhdsZ y] fun _ => e.P.s ^ 2 * e.side y :=
  mem_nhdsZ.mpr ⟨e.P.T + e.spin, fun z n =>
    congrArg _ (r.splice.outside a (arm_clear arm) z (h.disc_box _ _ n))⟩

variable [ArcTheory] [IntegrationTheory]

theorem raw_outside (a : y ∈ e.pad) (arm : y ∈ e.arm t) :
    r.raw =ᶠ[nhdsZ y] e.twice m (e.edge y) := by
  filter_upwards [h.wide_pad.near a, eventually_eventually_nhdsZ (r.mask_outside h a arm)]
    with z az eq
  have key_eq : r.key =ᶠ[nhdsZ z] fun x => (e.P.s ^ 2 * e.side y) • r.ξ x :=
    eq.mono (fun x v => congrArg (· • r.ξ x) v)
  rw [raw, float, Pi.sub_apply, Pi.add_apply, ballast, here eq,
    deform_scale (r.hook.size z az).holAt key_eq, smul_sub, add_sub_assoc, sub_sub_cancel_left]
  unfold side edge
  split
  · rw [mul_zero, zero_smul, neg_zero, add_zero]
  · rw [mul_one, ← r.piece.reg.jump_identity h az, ← sub_eq_add_neg, sub_sub_cancel]

theorem untouched (m : y ∈ e.shelf b u) : r.raw y = 0 := by
  have k : y ∈ e.arm u := h.shelf_arm m
  rw [here (r.raw_outside h m.1 k)]
  exact r.piece.untouched h m

theorem rim (a : y ∈ e.pad) (v : y ∈ e.rim) :
    r.raw =ᶠ[nhdsZ y] 0 :=
  mem_nhdsZ.mpr ⟨e.P.T + e.spin, fun _ n =>
    r.untouched h (h.shelf_near (h.shelf_rim a v) (h.disc_box _ _ n))⟩

theorem door (a : y ∈ e.pad) (v : y ∈ e.door) :
    r.float =ᶠ[nhdsZ y] 0 := by
  change e.r y = e.P.lowEdge at v
  have rim := h.past_low v.le
  have c : y ∈ e.shelf b u := h.shelf_rim a rim
  have k : y ∈ e.arm u := h.shelf_arm c
  have d : e.r y ≤ e.P.j := by
    rw [v, Pier.lowEdge]
    linarith [(abs_le.mp h.hall.waist).1, h.epStd.pos]
  filter_upwards [r.rim h a rim, r.raw_outside h a k, r.mask_outside h a k] with z q i w
  rw [i, edge, ite_eq_left d] at q
  rw [float, Pi.add_apply, ballast, w, side, ite_eq_left d, mul_zero, zero_smul, add_zero]
  exact q

variable [TransferTheory] [FilterTheory]

theorem nn_raw (a : y ∈ e.pad) (arm : y ∈ e.arm t) :
    N (N r.raw) y = m y :=
  (nn_congr (r.raw_outside h a arm)).trans (r.piece.nn_twice h (by unfold edge endband; split <;> simp) a)

variable [ZoomTheory] [KerrK.Theory]

theorem reg_ballast : e.Reg b r.ballast :=
  (r.reg_mask h).smul ((r.hook.reg.deformed h
    ((h.reg_stay b).conn h ((h.tuned_stay b).fair h))).sub (r.piece.reg_jump h))

theorem reg_float : e.Reg b r.float :=
  (r.piece.reg_twice h (.inl rfl)).add (r.reg_ballast h)

theorem reg_raw : e.Reg b r.raw :=
  (r.reg_float h).sub ((r.reg_key h).deformed h
    ((h.reg_stay b).conn h ((h.tuned_stay b).fair h)))

theorem nn_float (a : y ∈ e.pad) :
    N (N r.float) y = m y + N (N r.ballast) y := by
  rw [float, (r.piece.reg_twice h (.inl rfl)).nn_add h (r.reg_ballast h) a,
    r.piece.nn_twice h (.inl rfl) a]

variable [GenericTheory]

theorem screen_ballast (a : y ∈ e.pad) :
    Screen (e.P.T + e.spin) (2 * e.spin + (p - e.G / 100 - e.P.T)) y r.ballast := by
  have k := (r.hook.size y a).deformed
    (fair_conn (h.fair_stay b a) ((h.tuned_stay b).det h a)) h.T_pos.le
  have sub : disc (e.P.T + e.spin) y ⊆ disc e.P.T y := fun _ n => (h.disc_box _ _ n).1
  refine ⟨(r.screen_mask h y).hol.smul ((k.hol.sub (r.piece.hol_jump h a)).mono sub),
    fun z n => (r.price_mask h _).smul ((k.bound z (sub n)).sub ?_)⟩
  have az := pad_near a (e.box_mono h.T_pos.le (h.disc_box _ _ n))
  exact (r.piece.price_twice h az).2.mono (sub_le_self _ h.T_pos.le)

theorem price_float (a : y ∈ e.pad) : Price p (r.float y) := by
  have it : e.G + e.P.T ≤ e.spin := by
    linarith [h.T_pos, h.G_room, h.boost_room, h.spin_room]
  exact Price.add ((r.piece.price_twice h a).1.mono (by linarith [h.T_pos, h.G_pos]))
    ((r.screen_ballast h a).price.mono (by linarith [h.G_pos, h.spin_pos]))

theorem price_raw (a : y ∈ e.pad) : Price p (r.raw y) := by
  have v := (r.screen_key h a).deformed
    (fair_conn (h.fair_stay b a) ((h.tuned_stay b).det h a))
    (add_nonneg h.T_pos.le h.spin_pos.le)
  exact (r.price_float h a).sub (v.price.mono (by
    linarith [h.T_pos, h.G_room, h.boost_room, h.spin_room]))

theorem nn_ballast (a : y ∈ e.pad) :
    Price (p - e.G) (N (N r.ballast) y) :=
  (((r.screen_ballast h a).dif price_ray).dif price_ray).price.mono
    (by linarith [h.T_pos, h.G_room])

theorem nn_tang_ballast (a : y ∈ e.court ρ) :
    Price (p + 20000 * e.G) (tang (N (N r.ballast) y)) := by
  have tiny z (n : z ∈ disc (e.P.T + e.spin) y) :
      Price (2 * e.spin + (p + e.boost)) (tang (r.ballast z)) := by
    rw [ballast, tang_smul]
    exact (r.price_mask h _).smul
      (r.hook.match_jump _ (h.reaches_court.wide a (h.disc_box _ _ n)))
  apply price_matrix_iff.mpr
  intro i j
  rw [tang_entry, (r.reg_ballast h).nn_entry h a.1]
  have s : Screen (e.P.T + e.spin) (2 * e.spin + (p + e.boost)) y
      (fun z => r.ballast z (up i) (up j)) :=
    ⟨(r.screen_ballast h a.1).hol.entryZ _ _, fun z n => (tiny z n).entry i j⟩
  exact ((s.dif price_ray).dif price_ray).price.mono
    (by linarith [h.T_pos, h.G_room, h.boost_room])

theorem nn_tension (a : y ∈ e.court ρ) :
    Price (p + 20000 * e.G)
      (N (N r.ballast) y - sinew (tension (N (N r.ballast) y))) :=
  price_after_tension
    ((r.reg_ballast h).nn_symm h (fun _ => r.symm_ballast h) a.1)
    (r.nn_tang_ballast h a)

theorem equivalent [EE.Theory] [ElemTheory] (v : e.Fit g) (lo : e.H ≤ p)
    (a : y ∈ e.pad) :
    Price (p + e.G) (e.vacuum (pull b g + r.raw) y - e.vacuum (pull b g + r.float) y) := by
  have c : r.float - r.raw = deform (e.stay b) r.key := sub_sub_cancel _ _
  exact swap ((v.switch h a (r.reg_float h) (r.reg_raw h)
    (fun _ k => (r.price_float h k).mono lo) (fun _ k => (r.price_raw h k).mono lo)
    (by rw [c]) (r.screen_key h a)).mono
    (by linarith [h.T_pos, h.G_room, h.boost_room, h.spin_room]))

end Rig

/-! ## The two radial estimates -/

variable [AxK.Theory] [ArcTheory] [KerrK.Theory]

namespace Source
variable (w : e.Source b u p g f d) (h : e.Ready)
include w h

variable [TransferTheory] [FilterTheory] [ZoomTheory] [Radial.Theory] [Radial.Gauged]

theorem estimate {Z S} {k : Field4} {target : V → V} (z : e.Reaches Z S)
    (sub : Z ⊆ e.aisle b u)
    (reg : e.Reg b k)
    (symm : ∀ y ∈ e.pad, (k y).IsSymm)
    (price : ∀ y ∈ e.pad, Price p (k y))
    (zero : ∀ y ∈ Z ∩ S, k =ᶠ[nhdsZ y] 0)
    (cost : ∀ y ∈ Z, Price (p - e.G) (target y))
    (nn : ∀ y ∈ Z, Price (p + 20000 * e.G) (N (N k) y - drum f target y))
    (here : y ∈ Z) :
    Price (p + e.G) (e.vacuum (pull b g + k) y - e.vacuum (pull b g) y + f y) ∧
      Price (p + e.G) (N (DeT.w (pull b g + k) (pull b e.bg) - e.needle b g) y - target y) := by
  have v y (a : y ∈ Z) : Price (p - e.G) (f y) :=
    (w.price _ (z.pad a)).mono (by linarith [h.G_pos])
  have small : e.P.T + 100000 * (2 * e.G) ≤ e.spin := by
    linarith [h.T_pos, h.G_room, h.boost_room, h.spin_room]
  have lo : 1000 * (2 * e.G) ≤ p - e.G := by
    linarith [h.T_pos, h.G_pos, h.W_room, h.H_room, w.lo]
  rw [show p + e.G = p - e.G + 2 * e.G by ring]
  refine z.correct (b := b) h (by linarith [h.G_pos]) small lo (w.tuned.fair h)
    ((h.tuned_bg b).fair h) ?_ here
  exact {
    symm := fun _ a => w.symm _ (z.pad a)
    pay := v
    pay_d := cost
    flux := fun _ a => (w.flux _ (sub a)).mono (by linarith [h.G_pos, h.boost_room])
    symm_k := fun _ a => symm _ (z.pad a)
    reg := reg
    pays := ⟨_, fun _ a => price _ (z.pad a)⟩
    zero := zero
    nn := fun _ a _ j =>
      chain ((nn _ a).mono (by linarith [h.G_pos]))
        ((w.tuned.pulse_gap h (z.pad a) j (v _ a) (cost _ a)).mono (by linarith [h.T_pos, h.G_pos]))
  }

variable [IntegrationTheory] [GenericTheory] (r : e.Rig b u ρ p (drum f d))

theorem arms (a : y ∈ e.aisle b u ∩ e.arm t) :
    Price (p + e.G) (e.vacuum (pull b g + r.raw) y - e.vacuum (pull b g) y + f y) ∧
      Price (p + e.G) (N (DeT.w (pull b g + r.raw) (pull b e.bg) - e.needle b g) y - d y) := by
  refine w.estimate h h.reaches_arm Set.inter_subset_left
    (r.reg_raw h) (fun _ => r.symm_raw h) (fun _ => r.price_raw h)
    (fun _ i => r.rim h i.1.1.1 i.2)
    (fun _ i => (w.dPrice _ i.1.1).mono (by linarith [h.G_pos]))
    (fun _ i => ?_) a
  rw [r.nn_raw h i.1.1 i.2, sub_self]
  exact .zero

variable [ElemTheory] [EE.Theory]

theorem in_court (σ : e.Scope u t ρ) (a : y ∈ e.court ρ) :
    Price (p + e.G) (e.vacuum (pull b g + r.raw) y - e.vacuum (pull b g) y + f y) := by
  let target z := d z + tension (N (N r.ballast) z)
  have cost z (i : z ∈ e.court ρ) : Price (p - e.G) (target z) :=
    ((w.dPrice _ i.1).mono (by linarith [h.G_pos])).add (price_tension (r.nn_ballast h i.1))
  have nn z (i : z ∈ e.court ρ) :
      Price (p + 20000 * e.G) (N (N r.float) z - drum f target z) := by
    rw [r.nn_float h i.1]
    unfold drum target
    rw [pulse_gauge, add_sub_add_left_eq_sub]
    exact r.nn_tension h i
  apply dock _ (w.estimate h h.reaches_court (σ.includeCourt b)
    (r.reg_float h) (fun _ => r.symm_float h) (fun _ => r.price_float h)
    (fun _ i => r.door h i.1.1 i.2) cost nn a).1
  rw [add_sub_add_right_eq_sub, sub_sub_sub_cancel_right]
  exact r.equivalent h w.fit w.lo a.1

theorem weld (ut : u < t) (σ : e.Scope u t ρ) :
    e.Weld b t p g f d r.raw where
  reg := r.reg_raw h
  symm _ := r.symm_raw h
  price _ := r.price_raw h
  zero _ i := r.untouched h (shelf_mono ut i)
  density y a := by
    by_cases i : y ∈ e.arm t
    · exact (w.arms h r ⟨aisle_mono ut a, i⟩).1
    · exact w.in_court h r σ (h.in_court σ a (waist_of_not i))
  gauge _ a := (w.arms h r ⟨aisle_mono ut a.1, a.2⟩).2

end Source

variable [TransferTheory] [FilterTheory] [ZoomTheory] [Radial.Theory] [Radial.Gauged]
  [IntegrationTheory] [GenericTheory] [ElemTheory] [EE.Theory] [Muffle.Theory]

theorem Ready.solder (h : e.Ready) : e.Solder := by
  intro b u t p g f d ρ ut σ w v
  obtain ⟨ξ, k⟩ := w.hook h σ v
  let r : e.Rig b u ρ p (drum f d) := ⟨w.drummer h, h.splice.some, ξ, k⟩
  exact ⟨_, w.weld h r ut σ⟩

theorem solve [Ell.GaugeTheory] {I : Type} {F : I → Field4 → Field4}
    (h : e.Ready) (a : e.Authority F) :
    ∃ i g, e.Bridge g (F i g) :=
  a.conclude h h.solder

omit [Zoom] in
theorem provider [Ell.GaugeTheory] : EraseTheory where
  solve := solve

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Room.Polaris.Port.provider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Polaris.Port
