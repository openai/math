module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Lantern.Spindle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Lantern.Porch.Porch
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Ramp
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KRing

/-!
# Movement of a lantern

Perturbation estimate for the ray, including momentum. This will
do multiple duty: controlling drift; handling pairs of years;
moving the poses for sharper analytic widths; high precision
at dawn.

* `Swell`: compare launches through the slab. Need metric
  precision only along a ray, not on a whole band (for dawn).
  Can compare at the same label, but also allow small displacements;
  this lets us deduce the more basic Lipschitz estimate at fixed
  metric.
* Coordinate motions: describe the other metric after rotating and
  time-translating.
* `Twin`: stability of the plot (polar coordinates) at a label.
* `Fleet`: broad assumptions plus drift inputs; obtain `Helm`,
  so ready to use plate estimates of `Spindle`.

Second part: the particular (equatorial) bridge plate **at dawn**,
especially radial drop; composition to third order; sharper drift.

Cf. ADS rgeo.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Lantern

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped ZoomCalc.KRing ZoomCalc.ZMove KArith
section

open DSL Ultra ZoomCalc
open Silo Stave Stage
open scoped Matrix ZoomCalc.Fast.Table ZoomCalc.Fast
open Geod

open ZoomCalc.Cart (size)
open Set
open Lake

variable [Zoom]
namespace Keel

variable [Request] [Design] [Block] [Grain] [Lake]

/-- Along the ruling shot by `q`. -/
def Range (k : Keel K) (l : Ledger K) (q : K4) : Set K4 :=
  (fun u => (sail l.nom (k.z l q) u).1) '' uIcc 0 (k.time l q)

def Echo (k : Keel K) (l : Ledger K) (q : K4) (m : Ledger K) (η : K) : Prop :=
  ∀ x ∈ k.Range l q, ∀ j ≤ 1, ∀ v, size v ≤ 1 →
    size (iterZ j (l.nom - m.nom) x v) ≤ η

/-- Phase and velocity at the end. -/
def wake (k : Keel K) (l : Ledger K) (q : K4) :=
  (k.guide l).ride (k.label q)

def oars (k : Keel K) (l : Ledger K) (q : K4) :=
  Geod.vel l.nom (k.wake l q)

structure Swell (k : Keel K) (l : Ledger K) (q : K4) (m : Ledger K) (r : K4) (η : K) : Prop where
  left : k.Wet l q
  right : k.Wet m r
  calm : Calm η
  echo : k.Echo l q m η
  metric : size (m.nom (k.anchor r) - l.nom (k.anchor q)) ≤ canopy^2 * η
  yaw : |k.yaw m r - k.yaw l q| ≤ η
  move : size (r-q) ≤ η
  anchor : size (k.anchor r - k.anchor q) ≤ 1000 * η

namespace Swell

variable {k : Keel K} {l m : Ledger K} {q r : K4} {η : K}
variable (w : k.Swell l q m r η)
include w
variable [GenericTheory]

lemma pier : size (k.pier r - k.pier q) ≤ η := by
  apply four; dsimp [Keel.pier, physical, slice, fourLe]
  dip aux w.calm.factor [factorize η, w.move, w.left.wind]

variable [AxK.Theory]

lemma near : k.Nearby l q m r η := by
  refine ⟨w.left, w.right, w.calm, w.pier, w.anchor, w.yaw, ?_⟩
  dip aux w.calm.factor via [gram] [factorize η, w.right.bow_diff w.calm w.pier,
    w.left.bow, w.right.bow, w.left.slate.norm, w.right.slate.norm, w.metric]

variable [ArcTheory] [Geod.Theory]

lemma ends :
    size (k.hop m r - k.hop l q) ≤ η * canopy^37 ∧
      size (Geod.vel m.nom (k.hop m r) - Geod.vel l.nom (k.hop l q)) ≤ η * canopy^37 := by
  have x := w.left.service.along w.right.profile (a := (k.z m r, k.time m r)) (e := η*canopy^35)
    (by dip [w.calm.2]) w.left.planted w.left.t
    (fun u hu j hj v hv => (w.echo _ ⟨u, hu, rfl⟩ j hj v hv).trans
      (by dip aux w.calm.factor [factorize η]))
    (by rw [BigZ.size_sub_rev, BigZ.size_prod]; dsimp [time]; rw [Cart.size_k]
        dip aux w.calm.factor [w.near.z, w.near.lam, w.left.lam, w.left.step, w.move, factorize η])
  rw [BigZ.size_prod] at x
  change max (size (k.hop l q - k.hop m r))
    (size (Geod.vel l.nom (k.hop l q) - Geod.vel m.nom (k.hop m r))) ≤ _ at x
  dip aux w.calm.factor [id x, load, factorize η]

lemma wake : size (k.wake m r - k.wake l q) ≤ η * canopy^40 := by
  rw [Keel.wake, Keel.wake, w.right.ride, w.left.ride, BigZ.size_prod]
  dsimp [Round.rescale]
  dip aux w.calm.factor [w.ends, w.near.lam, w.left.lam, w.left.frame.bounds.1, factorize η]

lemma oars : size (k.oars m r - k.oars l q) ≤ η * canopy^40 := by
  rw [Keel.oars, Keel.oars, Keel.wake, Keel.wake, w.right.ride, w.left.ride, vel_rescale, vel_rescale]
  dip aux w.calm.factor [w.ends, w.near.lam, w.left.lam, w.left.frame.bounds.2, factorize η]

end Swell

variable [GenericTheory] [AxK.Theory] [ArcTheory] [Geod.Theory]
variable {k : Keel K} {l : Ledger K} {q : K4}

namespace Wet
variable (h : k.Wet l q)
include h

lemma range : k.Range l q ⊆ Round.band := by
  rintro _ ⟨u, hx, rfl⟩
  have : |u| ≤ 4 := by rcases mem_uIcc.mp hx with a|a <;> dip [h.t, a]
  exact (h.service.read h.planted this).frame.band.trans (by dip)

lemma echo {m : Ledger K} {η} (g : Round.jetClose l.nom m.nom η) : k.Echo l q m η :=
  fun _ hx j hj => g _ (h.range hx) j (hj.trans (by decide))

omit [AxK.Theory] [ArcTheory] [Geod.Theory] in
/-- Change of environment at fixed label. -/
lemma swell_at {m : Ledger K} (g : k.Wet m q) {η} (c : Calm η)
    (e : k.Echo l q m η) (y : |k.yaw m q - k.yaw l q| ≤ η) :
    k.Swell l q m q η := by
  refine ⟨h, g, c, e, ?_, y, ?_, ?_⟩
  · rw [BigZ.size_sub_rev]
    have a : k.anchor q ∈ k.Range l q := ⟨0, left_mem_uIcc, by dsimp; rw [sail_zero, k.z_anchor]⟩
    exact (e _ a 0 (by decide) 0 (by dip)).trans
      (by dip aux c.factor [factorize η])
  all_goals rw [sub_self, Cart.size_zero]; dip [c.1]

end Wet

end Keel

/-! ## Lipschitz estimate at fixed metric -/

section
variable [GenericTheory] [IntegrationTheory]

open ZoomCalc.Cart in
lemma segment {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
    {s : Set K4} (hs : Convex K s) {c : K} (hc : 0 ≤ c) {f : K4 → A} (lift : LiftsOn f s)
    (h : ∀ x ∈ s, ∀ v, size v ≤ 1 → ∃ y, HasDifZ f x v y ∧ size y ≤ c)
    {p q} (hp : p ∈ s) (hq : q ∈ s) :
    size (f q - f p) ≤ size (q-p) * c := by
  let m := size (q-p)
  have m0 : 0 ≤ m := size_nonneg _
  by_cases e : q = p
  · rw [e, sub_self, size_zero, sub_self, size_zero, zero_mul]
  have hm : 0 < m := BigZ.size_pos.mpr (sub_ne_zero.mpr e)
  have ev : size (m⁻¹ • (q-p)) ≤ 1 := by
    rw [size_smul, abs_of_pos (inv_pos.mpr hm)]
    exact (inv_mul_cancel₀ hm.ne').le
  let line (t : K) := p + t • (q-p)
  have hs' : MapsTo line (Icc 0 1) s := fun _ ht => hs.add_smul_sub_mem hp hq ht
  choose! d hd hle using (fun t ht => h (line t) (hs' ht) _ ev)
  refine size_le_iff.mpr ⟨mul_nonneg m0 hc, fun i => ?_⟩
  have hl : LiftsOn line (Icc 0 1) :=
    (LiftsOn.const p).add (LiftsOn.id.smul (.const _))
  have df (t : K) (ht : t ∈ Ioo 0 1) :
      HasDifZ (fun z => coord (f (line z)) i) t 1 (coord (m • d t) i) := by
    have k := (hd t (Ioo_subset_Icc_self ht)).dir_smul m
    rw [smul_inv_smul₀ hm.ne'] at k
    have dl : HasDifZ (fun z => f (line z)) t 1 (m • d t) := k.congr_line
      (.of_forall fun z => by simp [line, add_smul, ← add_assoc])
    exact (dl.linear coord.toLinearMap).apply i
  obtain ⟨t, ht, g⟩ := mean_valueZ zero_lt_one ((lift.comp hl hs').coord.apply i) df
  simp only [line, one_smul, add_sub_cancel, zero_smul, add_zero, sub_zero, mul_one] at g
  rw [map_sub, Pi.sub_apply, g]
  refine (abs_coord_le_size ..).trans ?_
  rw [size_smul, abs_of_nonneg m0]
  exact mul_le_mul_of_nonneg_left (hle t (Ioo_subset_Icc_self ht)) m0

end

lemma convex (g : Plate) (d : K) : Convex K (g.slab d) := by
  intro x hx y hy a b ha hb e
  refine ⟨convex_Icc _ _ hx.1 hy.1 ha hb e, abs_le.mpr ?_⟩
  rw [Pi.add_apply, ← Convex.combo_self e (K.real g.start), add_add_add_comm,
    Pi.smul_apply, Pi.smul_apply, ← smul_add, ← smul_add]
  exact convex_Icc _ _ (abs_le.mp hx.2) (abs_le.mp hy.2) ha hb e

namespace Keel

variable [Request] [Design] [Block] [Grain] [Lake]
variable [GenericTheory] [AxK.Theory] [ArcTheory]
variable {k : Keel K} {l : Ledger K} {q v : K4}

open Filter

lemma Wet.anchor_has (h : k.Wet l q) (hv : size v ≤ 1) :
    ∃ u, HasDifZ k.anchor q v u ∧ size u < 1000 := by
  let a := vec4 (v 0) (v 1) (k.spin * v 2) 0
  have b : size a ≤ 1 := by apply four; dsimp [a, fourLe]; dip [hv, h.spin]
  refine ⟨_, (polar_has (k.pier q) a).congr_line (.of_forall fun t => ?_), ?_⟩
  · rw [anchor]
    congr 1
    apply ext4 <;> dsimp [pier, slice, Bridge.physical, a] <;> kring +merge
  · dip [polar_bound (x := k.pier q) (by dip [h.radius]), id b]

variable [Geod.Theory]

lemma Inlet.swell_dir (h : k.Inlet l q) (hv : size v ≤ 1) :
    ∀ᶠ t in puncturedZ 0, k.Swell l q l (q+t • v) |t| := by
  obtain ⟨u, d, s⟩ := h.anchor_has hv
  have metric : size (difZ l.nom (k.anchor q) u) < canopy^2 := by
    have g : (1000 : K) • ((1000:K)⁻¹ • u) = u := smul_inv_smul₀ (by dip) _
    rw [← g, h.nom_hol.difZ_dir_smul]
    dip [h.slate.diff ((1000:K)⁻¹ • u) (by dip [s]), load]
  filter_upwards [ev_tiny (show 0 < tide 646 by dip),
    puncturedZ_le ((limZ_line q v).tendsto.eventually h.wet), eventually_est d s,
    eventually_est (d.comp h.nom_hol) metric] with t ht g b m
  have w : size (q + t • v - q) ≤ |t| := by
    rw [add_sub_cancel_left, Cart.size_smul]
    exact mul_le_of_le_one_right ht.1.le hv
  refine ⟨h.toWet, g, ht, ?_, mul_comm |t| _ ▸ m, (h.steady ..).trans ?_, w, mul_comm |t| _ ▸ b⟩
  · intro x hx j hj v hv
    rw [sub_self, show iterZ j (0 : K4 → Mat4 K) x v = 0 from iterZ_const_zero ..,
      Cart.size_zero]; exact ht.1.le
  · exact (mul_le_of_le_one_left (Cart.size_nonneg _) (by dip)).trans w

namespace Armada

variable {f : K → Ledger K} {w : ℝ} (g : k.Armada f w)
include g
variable [ElemTheory]

lemma wake_lip [IntegrationTheory] {p} (hq : q ∈ k.g.slab 0) (hp : p ∈ k.g.slab 0) (x : K) :
    size (k.wake (f x) p - k.wake (f x) q) ≤ size (p-q) * canopy^40 := by
  refine segment (convex ..) (by dip) ?_ ?_ hq hp
  · refine (g.ride_lifts.comp ((LiftsOn.const x).pair .id) (fun _ _ => trivial)).congr ?_
    intro u hu
    change k.wake (f x) (k.tack u) = _
    rw [k.tack_self (by dip [hu])]
  · intro z hz v hv
    have j := (g.floats x).inlet hz
    have d : HolAt (k.wake (f x)) z := (holRide (g.ready j.toWet)).comp (k.label_hol z)
    exact ⟨_, d.hasDifZ _, derivative_est (d.hasDifZ v) ((j.swell_dir hv).mono fun _ a => a.wake)⟩

end Armada
end Keel

/-! ## Pulling a year back under angular and clock shifts

We'll do it in a way that transports all launches, so we can use
`Geod.Motion.Match`. The second metric's profile is also required
in this frame.
-/

open AxK

def reach (t z : K) (x : K4) : K4 := shiftT t (rot z x)

def stir (t z : K) (x : Phase K) : Phase K := (reach t z x.1, rot z x.2)

def pull (t z : K) (l : Ledger K) : Ledger K where
  nom x := (rotM z)ᵀ * l.nom (reach t z x) * rotM z
  graze := {l.graze with ζ := fun a b c => l.graze.ζ (a+t) b (c+z)}

def motion (t z : K) : Motion := ⟨rotM z, t • dt⟩

section
variable [AxK.Theory]

lemma reach_eq (t z) : reach t z = (motion t z).pos := by
  funext x
  rw [reach, shiftT_eq_add_smul, ← rotM_mulVec]
  rfl

lemma inv_rotM (z) : (rotM z)⁻¹ = (rotM z)ᵀ := by
  apply Matrix.inv_eq_left_inv
  rw [transpose_rotM, ← rotM_add, neg_add_cancel, rotM_zero]

lemma stir_eq (t z) : stir t z = (motion t z).phase := by
  funext x
  rw [stir, reach_eq, Motion.phase, motion]
  dsimp
  rw [inv_rotM, Matrix.transpose_transpose, rotM_mulVec]

lemma reach_arc (t z) {x} (h : Arc x) : Arc (fun u => reach t z (x u)) := by
  have a := (Arc.const t).pair (hol_rot_const z h (mapsTo_univ ..))
  have b := hol_shiftT a (mapsTo_univ ..)
  exact b

lemma reach_sub (t z x y) : reach t z x - reach t z y = rotM z *ᵥ (x-y) := by
  rw [reach_eq, Motion.pos, Motion.pos, add_sub_add_right_eq_sub, Matrix.mulVec_sub]; rfl

lemma Keel.view_reach (k : Keel K) (t z l) (x : K4) :
    k.view (l+z) (reach t z x) = shift t z (k.view l x) := by
  apply ext4
  · exact Eq.refl (x 0 + t) -- explicit to avoid expensive private defeq
  · change longitude _ _ = longitude _ _ + z
    rw [longitude, reach, rot_shiftT, ← rot_add, neg_add', sub_add_cancel, longitude,
      add_right_comm l]
    rfl
  · change (srad (reach t z x) - 3) / _ = (srad x - 3) / _
    rw [reach, srad_shiftT, srad_rot]
  · change AxK.latitude (reach t z x) = AxK.latitude x
    rw [AxK.latitude, reach, cylrad_shiftT, cylrad_rot]; rfl

end

namespace Keel

variable (k : Keel K)

lemma label_shift (t z q) :
    k.label (shift t z q) = k.label q + (jump k.e t z, 0) := by
  rw [label, shift_eq, enc_add]
  congr 1
  simp [jump, enc]; rfl

lemma decode_shift (t z x) :
    k.decode (x+(jump k.e t z, 0)) = shift t z (k.decode x) := by
  rw [decode, dec_add, shift_eq]
  congr 1
  apply ext4
  · change k.σ * K.sqrt 27 * (k.σ * t / K.sqrt 27) = t
    rw [mul_assoc, mul_div_cancel₀ _ s27.ne', σ_twice]
  · exact k.σ_twice _
  · simp [jump, dec]
  · rfl

lemma angle_pull (t z l x) :
    k.angle (pull t z l) x = k.angle l (x+jump k.e t z) := by
  unfold angle
  split
  · have e : dec k.spin k.e (x+jump k.e t z, 0) = shift t z (k.decode (x, 0)) := by
      simpa [decode] using k.decode_shift t z (x, 0)
    rw [e]; rfl
  · rfl

lemma yaw_pull (t z l x) :
    k.yaw (pull t z l) x = k.yaw l (shift t z x) := by
  rw [yaw, yaw, angle_pull, label_shift]; rfl

variable [Grain]

lemma j_pull (t z l x) :
    (k.guide (pull t z l)).j x = (k.guide l).j (x+jump k.e t z) := by
  have e : k.gap (x+jump k.e t z) = k.gap x := by simp [gap, jump]
  dsimp [guide]
  rw [angle_pull, tilt, tilt, e]

lemma match_pull [ArcTheory] [AxK.Theory] {w : ℝ} (hw : 0 ≤ w) (t z l a) :
    (motion t z).Match w (k.guide (pull t z l)) (k.guide l) a (jump k.e t z) where
  det := (det_rotM z).symm ▸ one_ne_zero
  price := (price_rotM _).mono (neg_nonpos.mpr hw)
  launch := by
    refine ⟨0, fun x _ => ?_⟩
    rw [← reach_eq]
    exact ⟨(k.shift_launch ..).1, (k.shift_launch ..).2, (k.j_pull ..).symm⟩
  metric _ _ := ⟨0, fun x _ => by rw [← reach_eq]; rfl⟩

variable [Request] [Design] [Block] [Lake]

/-- Profiles and service in transformed frames. -/
structure Around (f : K → Ledger K) : Prop where
  profile (v t z) : Round.Profile drop k.spin (tide 295) (pull t z (f v)).nom
  service (v t z) : Round.Service ballast drop k.spin (tide 295) (pull t z (f v)).nom

variable {k}

namespace Armada
variable {f : K → Ledger K} {w : ℝ}
variable (g : k.Armada f w)
include g

lemma turn [ArcTheory] [AxK.Theory] (a : k.Around f) (t z) :
    k.Armada (fun v => pull t z (f v)) w where
  nonneg := g.nonneg
  exact := g.exact
  low := g.low
  uniform := by
    simp_rw [angle_pull]
    refine ⟨g.uniform.lifts.comp (.pair (.fst .id) (.add (.snd .id) (.const _))) (mapsTo_univ ..), ?_⟩
    intro p u h hu
    apply g.uniform.hol (p.1, p.2+_) (h.fst.pair (h.snd.add (.const _)))
    intro s hs
    rw [mem_disc, Prod.mk_sub_mk, add_sub_add_right_eq_sub]
    exact hu hs
  bound v x := by rw [angle_pull]; exact g.bound ..
  floats v := {
    ready := (g.floats v).ready
    wind := (g.floats v).wind
    profile := a.profile v t z
    service := a.service v t z
    yard q := by rw [yaw_pull]; exact (g.floats v).yard _
    steady q r := by
      rw [yaw_pull, yaw_pull]
      exact (g.floats v).steady _ _ |>.trans (by rw [shift_eq, shift_eq, add_sub_add_right_eq_sub])
    yaw_hol q := by
      rw [funext (k.yaw_pull t z (f v))]
      simp_rw [shift_eq]
      exact ((g.floats v).yaw_hol _).comp (.add .id (.const _)) }
  symm v x := by
    dsimp [pull, Matrix.IsSymm]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, g.symm v _, Matrix.transpose_transpose, mul_assoc]
  pay v x := by
    dsimp [pull]; zprice [g.pay v (reach t z x), price_rotM z]
  metric := by
    dsimp [pull]
    constructor
    · rw [reach_eq]
      unfold Motion.pos
      zmove [g.metric.lifts]; exact mapsTo_univ ..
    · intro p u h hu
      have b := g.metric.hol (p.1, reach t z p.2) (h.fst.pair (reach_arc t z h.snd)) (by
        intro s hs
        rw [mem_disc, Prod.mk_sub_mk, reach_sub]
        refine (mem_disc.mp (hu hs)).fst.pair ?_
        have e : High w ((u s).2 - p.2) := (mem_disc.mp (hu hs)).snd
        zprice [e, price_rotM z])
      zmove [b]

variable [ArcTheory] [AxK.Theory] [GenericTheory] [ElemTheory] [Geod.Theory]

lemma wake_shift (a : k.Around f) (t z v) {q : K4} (s : q ∈ k.g.slab (-5e-4)) :
    k.wake (f v) (shift t z q) = stir t z (k.wake (pull t z (f v)) q) := by
  have m := g.turn a t z
  have r := g.ready (v := v) (q := shift t z q) ⟨g.floats v, s⟩
  rw [label_shift] at r
  rw [stir_eq, wake, wake, label_shift]
  exact (k.match_pull g.nonneg ..).ride
    (m.ready ⟨m.floats v, s⟩) r _ mem_disc_self

lemma run_shift (a : k.Around f) (t z v) (q : K4) :
    k.run (f v) (shift t z q) = shift t z (k.run (pull t z (f v)) q) := by
  change k.view (q 1+z) (k.wake (f v) (shift t z (k.tack q))).1 = _
  rw [g.wake_shift a t z v (k.tack_mem q)]
  exact k.view_reach ..

end Armada

/-! ## Prefixes of the phase ray -/

section
omit [Request] [Design] [Block] [Lake]

/-- Change affine time only. -/
def pause (q : K4) (u : K) : K4 := Function.update q 3 u

variable (k) (l : Ledger K) (q : K4)

omit [Grain] in
lemma label_pause (u) : k.label (pause q u) = ((k.label q).1, u) := rfl

lemma time_pause (u) : k.time l (pause q u) = k.lam l q * u := rfl

omit [Grain] in
lemma reel (t) (u) (hu : u ∈ Icc (0:K) 1) : t*u ∈ uIcc 0 t := by
  have e := image_const_mul_uIcc t 0 1
  rw [mul_zero, mul_one, uIcc_of_le zero_le_one] at e
  exact e ▸ mem_image_of_mem _ hu

end

variable {l : Ledger K} {q : K4}

lemma Inlet.pause (h : k.Inlet l q) {u} (hu : u ∈ uIcc 0 (q 3)) : k.Inlet l (pause q u) := by
  apply h.toFloats.inlet
  refine ⟨h.interior.1, ?_⟩
  have b : |k.start + q 3| ≤ 1.249 - 0 := h.interior.2
  change |k.start + u| ≤ _
  rcases mem_uIcc.mp hu with a|a <;>
    rw [abs_le] <;> constructor <;>
      karith [abs_le.mp b, a, h.start.1, h.start.2]

lemma Post.pause {f : K → Ledger K} {v : K} (h : k.Post q f v) {u}
    (hu : u ∈ uIcc 0 (q 3)) : k.Post (pause q u) f v :=
  ⟨h.toInlet.pause hu, h.helm⟩

lemma Post.oars [GenericTheory] [AxK.Theory] [ArcTheory] [Geod.Theory] [ElemTheory]
    {f : K → Ledger K} {v : K} (h : k.Post q f v) :
    (k.guide (f v)).heading (k.label q) = k.oars (f v) q := by
  rw [h.heading, Keel.oars, wake, h.ride, vel_rescale]

/-! ## Stability of the chart -/

structure Twin (k : Keel K) (l m : Ledger K) (q : K4) (η : K) : Prop where
  left : k.Inlet l q
  right : k.Inlet m q
  calm : Calm η
  echo : k.Echo l q m η
  yaw : |k.yaw m q - k.yaw l q| ≤ η

def verse (k : Keel K) (l : Ledger K) (q : K4) := k.song l (k.label q).1

namespace Twin
variable {m : Ledger K} {η : K} (p : k.Twin l m q η)
include p
variable [GenericTheory]

lemma swell : k.Swell l q m q η := p.left.swell_at p.right.toWet p.calm p.echo p.yaw

omit [GenericTheory] in
lemma verse : |k.verse m q - k.verse l q| ≤ η := by
  rw [Keel.verse, Keel.verse, song, song, add_sub_add_left_eq_sub, ← mul_sub, ← sub_div]
  change |k.gap (k.label q).1 * ((k.yaw m q - k.yaw l q)/beta)| ≤ _
  dip aux p.calm.factor [p.yaw, beta_mem, p.left.gap_mem, factorize η]

variable [AxK.Theory] [ArcTheory] [Geod.Theory]

lemma oars : size (k.oars m q - k.oars l q) ≤ η / tide 402 := by
  dip aux p.calm.factor [p.swell.oars, factorize η]

lemma run [ElemTheory] :
    size (k.run m q - k.run l q) ≤ η / tide 402 := by
  rw [p.left.run, p.right.run]
  have a := p.swell.ends.1
  rw [BigZ.size_prod, Prod.fst_sub] at a
  have b := polarInv_lip p.right.ahead p.left.ahead (by dip [p.left.frame.band])
  let u t := polarInv (q 1) (k.hop t q).1
  have c : size (u m - u l) ≤ η / drop := by
    exact b.trans (by dip aux p.calm.factor [(max_le_iff.mp a).1, factorize η])
  apply four
  change |u m 0 - u l 0| ≤ _ ∧ |u m 1 - u l 1| ≤ _ ∧
    |(u m 2 - 3)/k.spin - (u l 2 - 3)/k.spin| ≤ _ ∧ |u m 3 - u l 3| ≤ _
  rw [← sub_div, sub_sub_sub_cancel_right]
  dip aux p.calm.factor [c, p.left.spin, factorize η]

lemma run_shift [ElemTheory] (t z : K) :
    size (shift t z (k.run m q) - shift t z (k.run l q)) ≤ η / tide 402 := by
  rw [shift_eq, shift_eq, add_sub_add_right_eq_sub]
  exact p.run

lemma wake_shift (t z : K) :
    size (stir t z (k.wake m q) - stir t z (k.wake l q)) ≤ η / tide 402 := by
  have r : size (rotM z) ≤ 1 := by apply rows; dsimp [fourLe, rotM, rows4]; dip
  rw [stir, stir, Prod.mk_sub_mk, reach_sub, ← rotM_mulVec, ← rotM_mulVec,
    ← Matrix.mulVec_sub, BigZ.size_prod]
  have b := p.swell.wake
  rw [BigZ.size_prod, Prod.fst_sub, Prod.snd_sub, max_le_iff] at b
  dsimp
  dip aux p.calm.factor [b, r, factorize η]

end Twin

/-! ## Drift condition -/

/-- A controlled shift; the option of `δ = 1` is for arbitrarily large shifts. -/
def Toss (v w t z δ : K) : Prop :=
  δ = 1 ∨ (|w-v| ≤ δ ∧ |t| ≤ δ ∧ |z| ≤ δ ∧ δ ≤ 1)

/-- Drift inputs for the family of the year. -/
structure Fleet (k : Keel K) (f : K → Ledger K) (c : ℝ) : Prop
    extends k.Armada f c where
  around : k.Around f
  jet {v w t z δ} : Toss v w t z δ →
    Round.jetClose (f v).nom (pull t z (f w)).nom (tide 646 * δ)
  yaw {v w t z δ} : Toss v w t z δ → ∀ q,
    |k.yaw (f w) (shift t z q) - k.yaw (f v) q| ≤ tide 646 * δ

namespace Fleet

variable {f : K → Ledger K} {c : ℝ} (h : k.Fleet f c)
include h

lemma mono {d} (e : c ≤ d) : k.Fleet f d :=
  {h with toArmada := h.toArmada.mono e}

variable [ArcTheory] [AxK.Theory] [GenericTheory] [Geod.Theory]
variable {v w t z δ : K}

lemma twin (g : Toss v w t z δ) (d : 0 < δ) (s : q ∈ k.g.slab 0) :
    k.Twin (f v) (pull t z (f w)) q (tide 646 * δ) :=
  let a := (h.floats v).inlet s
  ⟨a, ((h.toArmada.turn h.around t z).floats w).inlet s,
    ⟨mul_pos (by dip) d, by rcases g with g|g <;> dip [g]⟩,
    a.echo (h.jet g), by rw [yaw_pull]; exact h.yaw g q⟩

variable [ElemTheory]

lemma steady (g : Toss v w t z δ) (s : q ∈ k.g.slab 0) :
    size (k.run (f w) (shift t z q) - shift t z (k.run (f v) q)) ≤ δ * tide 640 ∧
    size (k.wake (f w) (shift t z q) - stir t z (k.wake (f v) q)) ≤ δ * tide 640 := by
  by_cases d : 0 < δ
  · rw [h.toArmada.run_shift h.around,
      h.toArmada.wake_shift h.around t z w (by dip [s])]
    have e : tide 646 * δ / tide 402 ≤ δ * tide 640 := by
      rw [mul_comm, mul_div_assoc]; exact mul_le_mul_of_nonneg_left (by dip) d.le
    exact ⟨((h.twin g d s).run_shift ..).trans e, ((h.twin g d s).wake_shift ..).trans e⟩
  rcases g with g|g
  · exact (d (by rw [g]; exact zero_lt_one)).elim
  have e : δ = 0 := (le_of_not_gt d).antisymm ((abs_nonneg _).trans g.1)
  subst δ
  simp at g
  obtain ⟨w, rfl, rfl⟩ := g
  rw [sub_eq_zero.mp w]
  have a : shift 0 0 = id := by funext x; apply ext4 <;> simp [shift]
  simp [a, stir, reach, rot_zero, shiftT_zero, Cart.size_zero]

lemma helm : k.Helm f where
  floats := h.floats
  ready v _ s := ⟨_, _, h.toArmada.ready ((h.floats v).inlet s).toWet⟩
  hol v _ s := (h.toArmada.hol_seen ((h.floats v).inlet s).toWet).at_disc mem_disc_self
  wide := ⟨_, h.toArmada.broad⟩
  drift a b c d s := (h.steady (Or.inr ⟨a, b, c, d⟩) s).1

end Fleet
end Keel
end

/-!
# The bridge at dawn

The bridge pencil can be run through a short collar where the
radius (scaled) drops from its launch value by approximately
`0.26 / (2*0.75) * latitude^2`.
We follow the second-order radial law, with high accuracy on
the initial slope.

The drop criterion is needed also on extremely small scales of
latitude. We'll work in normalized ruling time.
-/

open scoped ZoomCalc.FPrice

open DSL Ultra ZoomCalc
open Silo Stave Stage
open scoped Matrix ZoomCalc.Fast.Table ZoomCalc.Fast
open Geod

open ZoomCalc.Cart (size)
open Set Matrix Lake
open Filter

variable [Zoom]

/-! ## Radial second derivative -/

section
def dot (f : K → K) (t : K) := difZ f t 1

variable [ArcTheory]

lemma double {f : K → K} {t : K} (h : HolAt f t) :
    HasDifZ (dot f) t 1 (Round.sec f t) :=
  (h.holAt_difZ_const 1).hasDifZ 1

lemma radial_accel [ElemTheory] {f g e : K → K} {a b c t : K} (p : HolAt f t) (q : HolAt g t)
    (u0 : |g t| ≤ 100) (u : ∀ᶠ x in nhdsZ t, |g x| ≤ 100)
    (h : (fun x => f x - (a + b*coshK (g x) + c*sinhK (g x))) =ᶠ[nhdsZ t] e) :
    Round.sec f t =
    Round.sec e t +
     (b*((coshK (g t)*dot g t)*dot g t + sinhK (g t)*Round.sec g t) +
      c*((sinhK (g t)*dot g t)*dot g t + coshK (g t)*Round.sec g t)) := by
  have v := (double p).sub
    ((dmul b ((sinh_dif (q.hasDifZ 1) u0).mul (double q))).add
     (dmul c ((cosh_dif (q.hasDifZ 1) u0).mul (double q))))
  apply sub_eq_iff_eq_add.mp
  symm
  refine (v.congr (g := dot e) ?_).difZ
  filter_upwards [u, eventually_eventually_nhdsZ h, p.eventually, q.eventually] with x d j m n
  exact (((m.hasDifZ 1).sub
    ((dshift a (dmul b (cosh_dif (n.hasDifZ 1) d))).add
     (dmul c (sinh_dif (n.hasDifZ 1) d)))).congr j).difZ.symm

end

lemma portion {s t : K} (h : t ∈ uIcc 0 s) :
    ∃ c ∈ Icc 0 1, c*s = t := by
  rw [← segment_eq_uIcc, segment_eq_image'] at h
  simpa using h

section
variable [IntegrationTheory]

lemma secant0 {t : K} {f f' : K → K} (a : Lifts f)
    (b : ∀ x ∈ uIcc 0 t, HasDifZ f x 1 (f' x)) :
    ∃ x ∈ uIcc 0 t, f t = f 0 + f' x * t := by
  rcases lt_trichotomy 0 t with h|h|h
  · rw [uIcc_of_le h.le] at *
    obtain ⟨x, q, r⟩ := mean_valueZ h (a.mono (subset_univ _))
      (fun x g => b x (Ioo_subset_Icc_self g))
    exact ⟨x, Ioo_subset_Icc_self q, by karith [r]⟩
  · subst t; exact ⟨0, left_mem_uIcc, by simp⟩
  · rw [uIcc_of_ge h.le] at *
    obtain ⟨x, q, r⟩ := mean_valueZ h (a.mono (subset_univ _))
      (fun x g => b x (Ioo_subset_Icc_self g))
    exact ⟨x, Ioo_subset_Icc_self q, by karith [r]⟩

lemma parabolic [ArcTheory] (c t : K) {f : K → K} (a : Lifts f) (b : Lifts (dot f))
    (p : ∀ x ∈ uIcc 0 t, HolAt f x) :
    ∃ x ∈ uIcc 0 t, ∃ y ∈ uIcc 0 t,
      f t = f 0 + c/2 * t^2 + dot f 0 * t + (Round.sec f y - c) * x * t := by
  obtain ⟨x, hx, e⟩ := secant0 (a.sub ((LiftsOn.const (c/2)).mul (LiftsOn.id.mul LiftsOn.id))) (t := t)
    (fun u h => ((p u h).hasDifZ 1).sub (dmul _ ((HasDifZ.id (x := u) (v := 1)).mul .id)))
  obtain ⟨y, hy, d⟩ := secant0 b (t := x)
    (fun u h => double (p u (uIcc_subset_uIcc_left hx h)))
  refine ⟨x, hx, y, uIcc_subset_uIcc_left hx hy, ?_⟩
  rw [← dot, d] at e; karith [e]

end

/-! ## Crest of the bridge -/

variable [Request] [Design] [Block] [Grain] [Lake]

/-- Porch condition. -/
def nearCrest (q : K4) : Prop :=
  |q 2 - 0.24| ≤ tide 270.9 ∧ |q 3| ≤ tide 270.9

def mist := tide 800 * K.sqrt (K.sqrt (tide 800))
def spray := tide 800 * K.sqrt (tide 800)

namespace Keel

/-- The floating family uses the bridge plate, and at the chosen spectator
we have the special yaw and equator bounds. -/
structure Shoal (k : Keel K) (f : K → Ledger K) (v : K) : Prop extends k.Helm f where
  plate : k.g = .eq
  wing : k.σ = 1
  yaw (q : K4) : |k.yaw (f v) q| ≤ spray
  equator : ∀ p ∈ dawnCollar scale k.spin, p 3 = 0 →
    ∀ i, i ≠ 2 → |Harbor.chart AxK.polar (f v).nom p 2 i| ≤ spray

/-- One label. -/
structure Crest (k : Keel K) (q : K4) (f : K → Ledger K) (v : K) :
    Prop extends k.Post q f v where
  shoal : k.Shoal f v
  close : nearCrest q

section
variable (k : Keel K) (l : Ledger K) (q : K4)

/-- Label along the normalized geodesic. -/
def atTime (t : K) := pause q (t / k.lam l q)

/-- Through normalized time. -/
def curve (i : Fin 4) (t : K) := k.run l (k.atTime l q t) i

end

variable [GenericTheory] [ArcTheory] [ElemTheory] [AxK.Theory] [Geod.Theory]

-- fixed theories

set_option linter.unusedSectionVars false

lemma Shoal.crest {k : Keel K} {f : K → Ledger K} {v} (h : k.Shoal f v) {q}
    (a : nearCrest q) : k.Crest q f v := by
  have s : K.real k.g.start ∈ Icc 0 0.78 := (h.floats v).start
  exact ⟨h.post (q := q) (by dip via [nearCrest] [s, a]) _, h, a⟩

namespace Crest
variable {k : Keel K} {q : K4} {f : K → Ledger K} {v : K} (h : k.Crest q f v)
include h

lemma σ : k.σ = 1 := h.shoal.wing
lemma lat : k.lat = 0 := k.lat_eq h.shoal.plate

lemma pitch : k.pitch = 0.5 := by
  rw [Keel.pitch, h.shoal.plate, show Plate.eq.pitch = 1/2 by unfold Plate.eq; norm_num]
  change K.real _ = _
  rw [map_div₀, map_one, map_ofNat]; karith

lemma vel : k.vel = 0 := by rw [Keel.vel, h.shoal.plate]; exact map_zero _
lemma start : k.start = 0 := by rw [h.start_eq, h.lat, lapK, K.sin_zero, zero_div, K.arcsin_zero]
lemma radius : |q 2 - 0.24| ≤ tide 270.9 := h.close.1
lemma short : |q 3| ≤ tide 270.9 := h.close.2

lemma rate : |k.lam (f v) q - 1| ≤ drop^997 := h.σ ▸ h.lam.1
lemma pier : k.pier q 3 = 0 := by change k.σ * k.lat = 0; rw [h.lat, mul_zero]
lemma clock_near : |k.clock (f v) q| ≤ 2 * tide 270.9 := by dip [h.short, h.σ, h.clock]

lemma bumps :
    |coshK (k.clock (f v) q) - 1| ≤ 50 * tide 270.9 ∧
    |sinhK (k.clock (f v) q)| ≤ 50 * tide 270.9 := by
  have g := hyper_diff (y := 0) h.clock_short (by dip)
  rw [show coshK 0 = 1 by rw [coshK, neg_zero, K.exp_zero]; karith,
      show sinhK 0 = 0 by rw [sinhK, neg_zero, sub_self, zero_div], sub_zero, sub_zero] at g
  dip [h.clock_near, id g]

lemma plotR :
    |k.plot (f v) q 2 - 0.24| ≤ tide 270.85 := by
  have a : |k.plot (f v) q 2 - q 2| ≤ 100 * tide 270.9 := by
    rw [show q 2 = k.rayPitch (f v) q + (q 2 - k.rayPitch (f v) q) * 1 + 0 by karith,
      ← sub_add_sub_cancel _ (k.rayPitch (f v) q + (q 2 - k.rayPitch (f v) q) *
      coshK (k.clock (f v) q) + k.V0 (f v) q * sinhK (k.clock (f v) q))]
    dip [h.rad_err, h.rayPitch, h.pitch, h.bumps, h.radius, h.V0, h.vel, h.σ]
  dip [id a, h.radius]

lemma wingLat : |k.wingLat (f v) q| ≤ tide 270.85 := by
  have a := sin_coercive (show |k.latTrial q| < 2 by dip [h.latTrial]) (y := 0) (by dip)
  rw [sub_zero, h.latTrial_sin, K.sin_zero, sub_zero, spell, h.start, zero_add] at a
  have b : |K.sin (q 3)| ≤ tide 270.9 := by
    rw [← sub_zero (K.sin _), ← K.sin_zero]
    dip [h.short] with [q 3 - 0]
  dip [a, b, h.maxZ, h.short, h.lat_close]

lemma plotY : |k.plot (f v) q 3| ≤ tide 270.85 := by
  simpa [Keel.wingLat, h.σ] using h.wingLat

lemma end_clear : Round.clear k.spin (k.hop (f v) q).1 :=
  Or.inl (show 0.001 ≤ |k.plot (f v) q 2 - 0.005| by dip [h.plotR])

lemma climb : |k.climb (f v) q - K.sqrt 0.75| ≤ 1e-30 := by
  have a : |k.cosine (f v) q - K.cos 0| ≤ tide 270.85 := by
    dip via [Keel.cosine] [h.wingLat] with [k.wingLat (f v) q - 0]
  rw [K.cos_zero] at a
  dip via [Keel.climb, root] [a, h.pitch]

/-! Sharp initial rate -/

lemma pier_collar : k.pier q ∈ dawnCollar scale k.spin := by
  constructor
  · change |(3 + k.spin * q 2 - 3) / k.spin - _| ≤ _
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ h.pos.ne']
    dip [h.radius]
  · rw [h.pier]; dip

lemma chart : Harbor.chart AxK.polar (f v).nom (k.pier q) = k.G (f v) q := by
  simp only [Harbor.chart, AxK.jac_polar]; rfl

lemma stray_small : size (stray (k.gram (f v) q)) ≤ 10 * spray := by
  have a := h.shoal.equator _ h.pier_collar h.pier
  rw [h.chart] at a
  rw [k.gram_physical, diagonal_transpose]
  apply four
  simp only [fourLe, stray, units, diagonal_mul, mul_diagonal]
  dsimp
  dip via [spray] [a 0 (by decide), a 1 (by decide), a 3 (by decide), h.σ]

lemma initial : |k.V0 (f v) q| ≤ 0.01*mist := by
  rw [Keel.V0, h.V, h.w2]
  dip via [spray, mist]
    [h.shoal.yaw q, h.ratio, h.radial, h.neat.bounds.2, h.stray_small, h.rate, h.spin]

/-! Fixing the launch, take the curve (using normalized time as parameter).
The input label at any time between 0 and the specified time still
satisfies `Crest`, with definitionally the same launch; the curve
then is definitionally the same one. -/

lemma here : k.atTime (f v) q (k.time (f v) q) = q := by
  rw [atTime, time, mul_div_cancel_left₀ _ h.lam_ne, pause, Function.update_eq_self]

/-- Any earlier normalized time, either direction. -/
lemma pause {t} (u : t ∈ uIcc 0 (k.time (f v) q)) :
    k.Crest (k.atTime (f v) q t) f v := by
  have a : |t| ≤ |k.time (f v) q| := by
    obtain ⟨c, b, rfl⟩ := portion u
    rw [abs_mul, abs_of_nonneg b.1]
    exact mul_le_of_le_one_left (abs_nonneg _) b.2
  refine h.shoal.crest ⟨h.radius, show |t / k.lam (f v) q| ≤ _ from ?_⟩
  rw [abs_div, div_le_iff₀ (abs_pos.mpr h.lam_ne), mul_comm]
  apply a.trans
  rw [time, abs_mul]
  exact mul_le_mul_of_nonneg_left h.short (abs_nonneg _)

lemma time_at (t : K) :
    k.time (f v) (k.atTime (f v) q t) = t :=
  mul_div_cancel₀ _ h.lam_ne

lemma endpoint (i) : k.curve (f v) q i (k.time (f v) q) = k.run (f v) q i := by
  rw [curve, h.here]

lemma at_has (t : K) : HasDifZ (k.atTime (f v) q) t 1 ((1 / k.lam (f v) q) • stepCol) := by
  apply hasDifZ_pi_iff.mpr
  intro i
  by_cases e : i = 3
  · subst i; simp [stepCol]; rw [← one_div]; exact ddiv _ (HasDifZ.id (x := t) (v := 1))
  · simp [atTime, Keel.pause, e, stepCol]; exact .const _

lemma at_hol (t : K) : HolAt (k.atTime (f v) q) t := by
  suffices Hol (k.atTime (f v) q) (disc 0 t) from this.at_disc mem_disc_self
  intro z a _; apply atFour <;> simp [atTime, Keel.pause, div_eq_mul_inv] <;> zmove [a]

lemma at_lifts : Lifts (k.atTime (f v) q) := by
  apply LiftsOn.pi
  apply atFour <;> simp [atTime, Keel.pause] <;> zmove

lemma holo (i t) : HolAt (k.curve (f v) q i) t := by
  obtain ⟨_, g⟩ := h.helm.wide
  exact (((g.hol (v, k.atTime (f v) q t)).at_disc mem_disc_self).comp
    (f := fun t => (v, k.atTime (f v) q t))
    ((HolAt.const v).pair (h.at_hol t))).apply i

lemma slope (t) (i) :
    dot (k.curve (f v) q i) t =
      k.change (k.atTime (f v) q t) f v (0, (1 / k.lam (f v) q) • stepCol) i := by
  obtain ⟨_, g⟩ := h.helm.wide
  have d := ((HasDifZ.const v).pair (h.at_has t)).comp
    ((g.hol (v, k.atTime (f v) q t)).at_disc mem_disc_self)
  exact (d.apply i).difZ

lemma slope_end (i) :
    dot (k.curve (f v) q i) (k.time (f v) q) =
      (1 / k.lam (f v) q) * k.change q f v (0, stepCol) i := by
  rw [h.slope, h.here, Keel.change,
    show ((0:K), (1 / k.lam (f v) q) • stepCol) = (1 / k.lam (f v) q) • ((0:K), stepCol)
      by simp, h.toPost.chart.difZ_dir_smul]
  rfl

lemma lifts (i) : Lifts (k.curve (f v) q i) := by
  obtain ⟨_, g⟩ := h.helm.wide
  exact (g.lifts.comp ((LiftsOn.const v).pair h.at_lifts) (fun _ _ => trivial)).apply i

lemma liftsDot [TransferTheory] [FilterTheory] (i) : Lifts (dot (k.curve (f v) q i)) := by
  obtain ⟨_, g⟩ := h.helm.wide
  have d := g.lifts.difZ_local (fun x _ => ⟨subset_univ _, g.hol x⟩)
  rw [show dot (k.curve (f v) q i) = _ from funext (fun t => h.slope t i)]
  exact (d.comp (((LiftsOn.const v).pair h.at_lifts).pair (LiftsOn.const _))
    (fun _ _ => ⟨trivial, trivial⟩)).apply i

lemma y_speed :
    |dot (k.curve (f v) q 3) (k.time (f v) q) - K.sqrt 0.75| ≤ 1e-20 := by
  rw [h.slope_end]
  dip [h.climb, h.col_lat_near h.column, h.rate, h.σ]

lemma r_speed :
    dot (k.curve (f v) q 2) (k.time (f v) q) = k.VEnd (f v) q := by
  rw [h.slope_end, h.col_rad h.column, one_div, inv_mul_cancel_left₀ h.lam_ne]

lemma germ :
    k.curve (f v) q 2 =ᶠ[nhdsZ (k.time (f v) q)]
      fun u => Round.R k.spin (Geod.sail (f v).nom (k.z (f v) q) u).1 := by
  have a := contAtZ_iff_limZ.mp (h.at_hol (k.time (f v) q)).contAtZ
  rw [h.here] at a
  filter_upwards [a.tendsto.eventually h.room] with t g
  have b := h.toFloats.wet g
  rw [curve, run, b.path g, hop, h.time_at]
  rfl

lemma tau_hol : HolAt (Round.tau (f v).nom (k.z (f v) q)) (k.time (f v) q) := by
  have b := h.read.wide.comp (f := fun t => (k.z (f v) q, t)) ((HolAt.const _).pair .id)
  exact ((b.fst.apply 0).div (.const _) s27.ne').sub (.const _)

lemma accel :
    |Round.sec (k.curve (f v) q 2) (k.time (f v) q) - -0.26| ≤ 1e-20 := by
  have e :
      (fun x =>
        let t := Round.tau (f v).nom (k.z (f v) q) x
        k.curve (f v) q 2 x - (k.rayPitch (f v) q + (q 2-k.rayPitch (f v) q)*coshK t +
          k.V0 (f v) q*sinhK t)) =ᶠ[nhdsZ (k.time (f v) q)]
      Round.errR k.spin (f v).nom (k.z (f v) q) := by
    filter_upwards [h.germ] with x hx
    dsimp
    rw [hx, Round.errR, Round.trialR, k.z_anchor, h.R]; rfl
  have a := ev_close (contAtZ_iff_limZ.mp h.tau_hol.contAtZ) (by dip : (0:K)<1)
  rw [radial_accel (h.holo _ _) h.tau_hol (h.clock_short.le.trans (by dip)) ?_ e,
    dot, h.tick.difZ, ← Keel.clock]
  · dip [h.read.rad_sec h.end_clear, h.read.tau_sec, h.speed, h.radius, h.pitch,
      h.rayPitch, h.V0, h.vel, h.σ, h.bumps, Lake.load]
  · filter_upwards [a] with x hx
    rw [Cart.size_k, ← Keel.clock] at hx
    dip [id hx, h.clock_short]

lemma zero : k.curve (f v) q 2 0 = q 2 ∧ k.curve (f v) q 3 0 = 0 := by
  have a : k.atTime (f v) q 0 3 = 0 := zero_div _
  rw [curve, curve, (h.pause left_mem_uIcc).start_run a]
  exact ⟨rfl, h.pier⟩

lemma initial_speed : |dot (k.curve (f v) q 2) 0| ≤ 0.01*mist := by
  have a := (h.pause left_mem_uIcc).r_speed
  rw [VEnd, hop, h.time_at, sail_zero] at a
  change dot (k.curve (f v) q 2) 0 = k.V0 (f v) q at a
  rw [a]; exact h.initial

end Crest

lemma drop_algebra (a t r y u e b c : K)
    (Y : y = u*t)
    (R : r = a + -0.26/2 * t^2 + b*t + e*(c*t)*t)
    (U : |u - K.sqrt 0.75| ≤ 1e-20) (B : |b| ≤ 0.01*mist)
    (E : |e| ≤ 1e-20) (C : c ∈ Icc 0 1) :
    |a-r - (0.26/0.75/2) * y^2| ≤ 1e-10 * y^2 + mist * |y| := by
  have n : |0.26/2 - (0.26/0.75/2)*u^2 - e*c| ≤ 1e-10 * u^2 := by dip [U, E, C]
  have m : |b| ≤ mist * |u| := by dip via [mist] [B, U]
  rw [Y, mul_pow, ← mul_assoc _ (u^2), abs_mul]
  rw [show a-r - 0.26/0.75/2*u^2*t^2 =
    (0.26/2 - 0.26/0.75/2*u^2 - e*c)*t^2 + -(b*t) by karith [R]]
  apply (abs_add_le ..).trans
  rw [abs_mul, abs_of_nonneg (sq_nonneg t), abs_neg, abs_mul,
    ← mul_assoc _ (u^2), ← mul_assoc mist]
  exact add_le_add (mul_le_mul_of_nonneg_right n (sq_nonneg _))
    (mul_le_mul_of_nonneg_right m (abs_nonneg _))

namespace Crest
variable {k : Keel K} {q : K4} {f : K → Ledger K} {v : K} (h : k.Crest q f v)
include h

/-- Radial drop, with very small linear loss. -/
theorem dip_bound [IntegrationTheory] [TransferTheory] [FilterTheory] :
    |q 2 - k.run (f v) q 2 - (0.26/0.75/2) * (k.run (f v) q 3)^2| ≤
    1e-10 * (k.run (f v) q 3)^2 + mist * |k.run (f v) q 3| := by
  obtain ⟨x, hx, X⟩ := secant0 (h.lifts 3) (t := k.time (f v) q)
    (f' := dot (k.curve (f v) q 3)) (fun x _ => (h.holo 3 x).hasDifZ 1)
  obtain ⟨s, hs, y, hy, R⟩ := parabolic (-0.26) (k.time (f v) q)
    (h.lifts 2) (h.liftsDot 2) (fun t _ => h.holo 2 t)
  rw [h.endpoint, h.zero.1] at R
  rw [h.endpoint, h.zero.2, zero_add] at X
  obtain ⟨c, g, rfl⟩ := portion hs
  have a := (h.pause hx).y_speed
  have b := (h.pause hy).accel
  rw [h.time_at] at a b
  exact drop_algebra _ _ _ _ _ _ _ _ X R a h.initial_speed b g

lemma launch_col (z : q 3 = 0) :
    bodily k.spin (difZ (k.run (f v)) q stepCol) = k.launchV (f v) q := by
  have a := h.column
  rw [IsColumn, push, Bridge.tangent, ← h.chart_dif, ← h.run, h.start_run z, ← Keel.pier,
    hop, time, z, mul_zero, sail_zero, h.sail_vel, smul_inv_smul₀ h.lam_ne,
    Keel.bow, ← mulVec_mulVec, ← launchV] at a
  have d := h.polar_bounds.2.1
  rw [← h.run, h.start_run z, ← Keel.pier] at d
  have n : (AxK.polarJac (k.pier q)).det ≠ 0 := by dip [id d]
  rw [← leftInv n (Bridge.bodily _ _), a, leftInv n]

lemma unscale {u v : K4} {c : K} (e : c ≠ 0) (i : bodily k.spin v = c • u) :
    c⁻¹ • v = Function.update u 2 (u 2 / k.spin) := by
  rw [← inv_smul_smul₀ e u, ← i]
  apply ext4 <;> dsimp [bodily, Function.update]
  rw [mul_left_comm c⁻¹ k.spin, mul_div_cancel_left₀ _ h.pos.ne']

theorem launched (z : q 3 = 0) :
    let m := Harbor.chart AxK.polar (f v).nom (physical k.spin q)
    ∀ u : K4,
      let j := m *ᵥ u
      u ⬝ᵥ j = 0 → 0 < u 3 → j 0 = -1 →
      j 1 = -K.sqrt 27 * (1/2 + (k.spin*q 2)/10^5) →
      j 2 = (f v).graze.ζ (q 0) (q 2) (q 1) →
      ∃ c, difZ (k.run (f v)) q (vec4 0 0 0 c) = Function.update u 2 (u 2 / k.spin) := by
  rw [show physical k.spin q = k.pier q by
        apply ext4
        · rfl
        · rfl
        · rfl
        · exact z.trans h.pier.symm,
      h.chart]
  dsimp only
  intro u nu p t l r
  have a := k.launchV_bridge _ h.valid h.clear h.σ _ nu p t
    (by rw [l, aim, h.pitch]; karith)
    (by rw [r, yaw, k.angle_label _ _ h.pos.ne', ite_eq_left h.shoal.plate, h.σ]; karith)
  let c := (k.ratio q / K.sqrt 27)⁻¹
  refine ⟨c, ?_⟩
  rw [show vec4 0 0 0 c = c • stepCol by
      apply ext4 <;> dsimp [stepCol, Pi.single, Function.update] <;> kring,
    h.chart_single.difZ_dir_smul]
  exact h.unscale (by dip [h.ratio]) ((h.launch_col z).trans a)

end Crest

/-! ## Paying for low jets

Apply the rough composition criterion `Porch.Theory`. Though we
need the estimate only near the crest, the low jet argument
works throughout.
-/

def brace := (tide 680)⁻¹

lemma brace_bill :
    brace^Porch.power ≤ (tide 719)⁻¹ := by
  rw [brace, tide, tide, ← inv_pow, ← inv_pow, ← pow_mul]
  apply pow_le_pow_right₀ (one_le_inv₀ Lake.controls.small.1 |>.mpr
    (Lake.controls.small.2.trans (by dip)))
  have h : Slot.Valid 680 := by decide
  have g : Porch.power ≤ s 680 := (Slot.base_step _).le.trans (s_start h)
  refine le_trans ?_ (s_step h (by decide) (by decide))
  refine le_trans (Nat.mul_le_mul_left _ g) (le_trans ?_ (Slot.pow_step _).le)
  rw [← sq]
  exact Nat.pow_le_pow_right (s_pos h) (by omega)

def Coarse (l : Ledger K) : Prop :=
  ∀ x i, i ≤ 4 → ∀ v, size v ≤ 1 → size (iterZ i l.nom x v) ≤ (tide 650)⁻¹

lemma shear_bound : size shear ≤ 2 := by
  refine BigZ.size_matrix_le (by dip) fun i j => ?_
  rw [shear, transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, Cart.size_k]
  split_ifs <;> dip

namespace Wet
variable {k : Keel K} {l : Ledger K} {q : K4} (h : k.Wet l q)
include h

lemma porchReady (g : Coarse l) : Porch.Ready k l (k.label q).1 brace where
  radial := h.rho
  frame := ⟨_, by dip via [brace] [shear_bound, units_diag k],
    fun a => (k.frame l a).trans (mul_assoc ..)⟩
  det := by
    change _ ≤ |(k.socket l q).E.det|
    rw [(k.port l q).det]
    dip via [brace] [h.bow_det]
  gap := by dip via [brace] [h.gap_mem]
  b := by
    change _ ≤ (k.socket l q).b
    rw [(k.port l q).b]
    dip via [brace] [h.neat.2.2]
  delta := by
    change _ ≤ (k.socket l q).delta
    rw [(k.port l q).delta]
    dip via [brace] [h.neat.2.2]
  metric := by rw [k.point]; exact h.slate.norm.trans (by dip via [brace])
  regular := by rw [k.point]; dip via [brace] [h.slate.det]
  hol := by rw [k.point]; exact h.nom_hol
  cost := fun i hi v b => (g _ _ (hi.2.trans (by decide)) v b).trans (by dip via [brace])

lemma porch_cost (g : Coarse l) :
    Bounded3 brace (Porch.endpoint l) (Porch.fromLabel k l (k.lam l q) q) := by
  change Bounded3 brace (Round.record l.nom) (k.z l q, k.time l q)
  rintro j ⟨hj, hj'⟩
  interval_cases j <;> intro d hd
  · rw [iterZ_one]
    exact (h.halo.diff _).trans (by dip via [brace] [id hd, Lake.load])
  · exact (h.halo.hess d hd).trans (by dip via [brace])
  · exact (h.halo.third _ (by dip) (fun _ _ => g _ _ le_rfl) d hd).trans (by dip via [brace])

lemma density :
    size (ksp (k.hop l q).1) ≤ 4 ∧ 1 ≤ AxK.cylrad (k.hop l q).1 := by
  have g := h.frame.band
  rw [← h.polar_plot, AxK.srad_polar h.patch.1] at g
  rw [← h.polar_plot, AxK.cylrad_polar h.patch.1]
  constructor
  · rw [AxK.polar, ksp_ktx]
    dip [id g, (Sky.axes ((Bridge.physical k.spin (k.plot l q)) 1)
      ((Bridge.physical k.spin (k.plot l q)) 3)).1]
  · change 1 ≤ _ * K.cos (k.plot l q 3)
    rw [h.lat_cos, ← Keel.cosine]
    dip [id g, h.cosine]

lemma porch (g : Coarse l) (t : Porch.Turns k l brace) :
    Porch.Fresh k l q (k.lam l q) brace where
  big := by dip via [brace]
  spin := by dip via [brace] [h.spin]
  pitch := by dip via [brace] [h.deck]
  radial := by dip via [brace] [h.rad]
  duration := by dip via [brace] [h.step]
  rate := by dip via [brace] [h.lam]
  ready := h.porchReady g
  turns := t
  space := h.density.1.trans (by dip via [brace])
  cyl := le_trans (by dip via [brace]) h.density.2
  view := le_trans (by dip via [brace]) h.ahead
  radius := by change _ ≤ AxK.srad (k.hop l q).1; dip via [brace] [h.frame.band]
  hol := h.halo.hol
  cost := h.porch_cost g

lemma porch_ride (c : K) (n : c ≠ 0) :
    Porch.ride k l c q = k.plot l q := by
  have a := h.fuel.reach _ h.lam_ne
  rw [Keel.time, mul_div_cancel_left₀ _ h.lam_ne, ← h.seed] at a
  have b := a.scale (inv_ne_zero n)
  rw [div_inv_eq_mul, mul_comm] at b
  have e : Porch.here k l c q = ((k.guide l).ride (k.label q)).1 := by
    have g := congrArg Prod.fst b.2
    exact g
  rw [Porch.ride, e, h.ride]; rfl

end Wet

theorem Inlet.low [Porch.Theory] {k : Keel K} {l : Ledger K} {q} (h : k.Inlet l q)
    (g : Coarse l) (t : Porch.Turns k l brace) :
    Bounded3 (tide 719)⁻¹ (k.run l) q := by
  have a : k.run l =ᶠ[nhdsZ q] Porch.ride k l (k.lam l q) := by
    filter_upwards [h.room] with r u
    have s := h.toFloats.wet u
    rw [s.porch_ride _ h.lam_ne, Keel.run, s.path u]; rfl
  intro i hi d hd
  rw [iterZ_congr a]
  exact (Porch.Theory.fees (h.porch g t) i hi d hd).trans brace_bill

end Keel

/-! ## Sharper drift during initialization

Use the extra metric hypotheses on the dawn collar.
Assume here the general fleet conditions at some width;
we need no improvement to that width except for
single-metric holomorphy near our ray.
-/

lemma tide_price {p} (h : ExactPrice p scale) (r) :
    ExactPrice (p * s r) (tide r) := by
  rw [mul_comm]
  exact h.pow _

lemma tide_price_one (h : ExactPrice 1 scale) (r) :
    ExactPrice (s r) (tide r) := by simpa using tide_price h r

lemma mist_price (h : ExactPrice 1 scale) :
    ExactPrice (1.25 * s 800) mist := by
  unfold mist; fprice [tide_price_one h 800] <;> dip

omit [Zoom] [Grain] [Lake] in
lemma space_slot : feeSpace 1 ≤ s 700 := by
  unfold feeSpace
  eprice []

lemma billed (h : ExactPrice 1 scale) {y} (p : Price (s 700) y) :
    |y| ≤ tide 699 := by
  have e : (s 699:ℝ) < s 700 := by eprice []
  zprice +sign [tide_price_one h 699, p, e, show 0 < tide 699 by dip]

open AxK

namespace Keel
variable [GenericTheory] [ArcTheory] [ElemTheory] [AxK.Theory] [Geod.Theory]

-- fixed theories

set_option linter.unusedSectionVars false

namespace Crest
variable {k : Keel K} {q : K4} {f : K → Ledger K} {v : K} (h : k.Crest q f v)
include h

lemma belt :
    (srad (k.hop (f v) q).1 - 3) / k.spin ∈ Icc 0.075 1.95 := by
  change k.plot (f v) q 2 ∈ _
  dip [h.plotR]

lemma height : |(k.hop (f v) q).1 3| ≤ 5*tide 270.85 := by
  have r := h.frame.band
  rw [← h.polar_plot, srad_polar h.patch.1] at r
  rw [← h.polar_plot]
  change |(physical k.spin (k.plot (f v) q) 2)*K.sin (k.plot (f v) q 3)| ≤ _
  have b : |K.sin (k.plot (f v) q 3)| ≤ tide 270.85 := by
    rw [← sub_zero (K.sin _), ← K.sin_zero]
    dip [h.plotY] with [k.plot (f v) q 3 - 0]
  dip [id r, b]

lemma above (i : ExactPrice 1 scale) {x} (hx : x ∈ disc (s 700) (k.hop (f v) q).1) :
    ∃ p ∈ dawnCollar scale k.spin, polar p = x := by
  have a := High.price hx
  have c := billed i (price_cylrad_sub a)
  obtain ⟨p, d, rfl⟩ := exists_polar (by dip [c, h.density] : 0 < cylrad x)
  have r := billed i (price_srad_sub a)
  rw [srad_polar d] at r
  refine ⟨p, ⟨?_, ?_⟩, rfl⟩
  · have b := h.plotR
    change |(srad (k.hop (f v) q).1 - 3)/k.spin - 0.24| ≤ _ at b
    rw [← sub_add_sub_cancel _ ((srad (k.hop (f v) q).1 - 3)/k.spin), ← sub_div,
      sub_sub_sub_cancel_right]
    dip [id b, id r, h.spin]
  · have g : |p 2 * K.sin (p 3) - (k.hop (f v) q).1 3| ≤ tide 699 :=
      billed i (a.apply 3)
    have n : 2 ≤ p 2 := by dip [id r, h.frame.band]
    have t : |K.sin (p 3)| ≤ 3*tide 270.85 := by
      rw [← mul_div_cancel_left₀ (K.sin _) (by dip [n] : p 2 ≠ 0)]
      dip [id g, id r, h.frame.band, h.height]
    have z : |p 3| < 2 := d.2.trans_le (by dip [pi_bounds])
    have b := sin_coercive (y := 0) z (by dip)
    rw [K.sin_zero, sub_zero, sub_zero] at b
    dip [id b, t]

end Crest

def nom (f : K → Ledger K) (v : K) := (f v).nom

lemma sun_single {dw : ℝ} {spin μ : K} {f : K → Ledger K}
    (sun : SharpSun dw spin μ (nom f)) (v) {x}
    (r : (srad x-3)/spin ∈ Icc 0.075 1.95) : Hol (f v).nom (disc (feeSpace dw) x) := by
  intro y h u
  simpa only [nom, zero_div, rot_zero, shiftT_zero] using
    sun v x r (h.pair (.const (v, 0, 0))) (fun _ b => ⟨u b, mem_disc_self⟩)

structure Pale (k : Keel K) (f : K → Ledger K) : Prop where
  fleet : ∃ b, k.Fleet f b
  shoal (v) : k.Shoal f v
  exact : ExactPrice 1 scale
  sun : ∃ μ, SharpSun 1 k.spin μ (nom f)
  top : DawnTop 1 scale (tide 800) k.spin (nom f)

namespace Pale
variable {k : Keel K} {f : K → Ledger K} (p : k.Pale f)
include p

lemma plain (w) {x}
    (r : (srad x-3)/k.spin ∈ Icc 0.075 1.95) : Hol (f w).nom (disc (s 700) x) := by
  obtain ⟨_, a⟩ := p.sun
  exact (sun_single a w r).mono fun _ h => High.mono h space_slot

variable {v : K} (w t z : K) {q : K4} (h : k.Crest q f v)
include h

lemma hol :
    Hol ((f v).nom - (pull t z (f w)).nom) (disc (s 700) (k.hop (f v) q).1) := by
  intro y a m
  refine (p.plain v h.belt a m).sub ?_
  have r : (srad (reach t z (k.hop (f v) q).1)-3) / k.spin ∈ Icc 0.075 1.95 := by
    rw [reach, srad_shiftT, srad_rot]; exact h.belt
  have d := p.plain w r (reach_arc t z a) (by
    intro x g
    change High _ (reach t z _ - reach t z _)
    rw [reach_sub]
    zprice [m g, price_rotM z])
  change Arc (fun u => (rotM z)ᵀ * (f w).nom (reach t z (y u)) * rotM z)
  zmove [d]

lemma cheap (x) (hx : x ∈ disc (s 700) (k.hop (f v) q).1) :
    Price (1.5 * s 800) (((f v).nom - (pull t z (f w)).nom) x) := by
  have a : Price (1.5 * s 800) ((f w).nom (reach t z x) - rotM z * (f v).nom x * (rotM z)ᵀ) := by
    obtain ⟨_, b, rfl⟩ := h.above p.exact hx
    exact p.top.variation rfl _ b v w t z
  have o : (rotM z)ᵀ * rotM z = 1 := by rw [transpose_rotM, ← rotM_add, neg_add_cancel, rotM_zero]
  have b : Price (1.5 * s 800)
      ((rotM z)ᵀ * ((f w).nom (reach t z x) - rotM z * (f v).nom x * (rotM z)ᵀ) * rotM z) := by
    fprice [a, price_rotM z]
  rw [mul_sub, sub_mul, ← mul_assoc, ← mul_assoc, o, one_mul, mul_assoc _ (rotM z)ᵀ, o, mul_one] at b
  have d := b.neg
  rw [neg_sub] at d
  exact d

lemma jet (j) (g : j ≤ 1) (d) (s : size d ≤ 1) :
    size (iterZ j ((f v).nom - (pull t z (f w)).nom) (k.hop (f v) q).1 d) ≤ mist := by
  have b : Price (1.4 * Block.s 800) (iterZ j ((f v).nom - (pull t z (f w)).nom)
      (k.hop (f v) q).1 d) := by
    interval_cases j
    · rw [iterZ_zero]
      exact (p.cheap w t z h _ mem_disc_self).mono (by eprice [])
    rw [iterZ_one]
    have a : Price 0 d := by
      apply Cart.price_size.mp
      zprice +sign [s, Cart.size_nonneg d]
    exact ((p.hol w t z h).price_difZ_disc (p.cheap w t z h)
      mem_disc_self (a.apply _)).mono (by eprice [])
  have c : (1.25 : ℝ)*Block.s 800 < 1.4*Block.s 800 := by eprice []
  zprice +sign [Cart.price_size.mpr b, c, mist_price p.exact, show 0 < mist by dip via [mist]]

lemma twin : k.Twin (f v) (pull t z (f w)) q mist := by
  obtain ⟨_, a⟩ := p.fleet
  refine ⟨h.toInlet, ((a.turn a.around t z).floats w).inlet h.interior,
    ⟨by dip via [mist], by dip via [mist]⟩, ?_, ?_⟩
  · rintro _ ⟨x, i, rfl⟩
    have b := p.jet w t z (h.pause i)
    rw [hop, h.time_at] at b
    exact b
  · rw [yaw_pull]
    dip via [mist, spray] [(p.shoal w).yaw (shift t z q), h.shoal.yaw q]

theorem drift :
    Price (1.1 * s 800) (k.run (f w) (shift t z q) - shift t z (k.run (f v) q)) := by
  obtain ⟨_, a⟩ := p.fleet
  rw [a.run_shift a.around]
  have b := (p.twin w t z h).run_shift t z
  have c := (mist_price p.exact).price.div (tide_price_one p.exact 402).low
  apply Cart.price_size.mp
  exact (c.of_le (Cart.size_nonneg _) b).mono (by eprice [])

end Pale
end Keel

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Lantern
