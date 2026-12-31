module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge.Voyager.Coast
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Writer
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge.Curtain
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.BigZ
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseSupNorm
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBEEZoom
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Stage.Scenario

/-!
# Voyages of the waste sector

This finishes the bridge's sector provisions at dawn and in iteration.

* Stack lift, including exact representative coordinates at a given
  radius. 'Spit': the satellite certificate transferred via each
  world's scales; supplies 'Shoal' in any zoom.
* 'spit': actual certificate, from the pitch controls of the original
  private annuli. The gradient is read just near signal transitions.
* 'Grain': raw waste, also a certificate for transfer. 'Cruise':
  builds a sector from these certificates, down to vanishing twist
  by path to axis.
* 'Gangway': making the certificate. It even works with the different
  choices of actual depth origin throughout the years.
  'Coastal', 'morning': close the certificate and dawn contract.
* Packing for the years, closing 'Curtain'.

## Stack lift and satellite transfer
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge.Voyager

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KArith
section

open ZoomCalc Ell J.Anchor Glide Stage

open ZoomCalc.Cart Ultra

lemma fix_ev {α : Type} [Finite α] {P : Hy (α → Prop)} (h : Ev (∃ i, P i)) :
    ∃ i, Ev (P i) := by
  by_contra! k
  have t : Ev (∀ i, ¬P i) := Filter.eventually_all.mpr fun i => ev_not.mpr (k i)
  exact ev_not.mp (t.mono fun z e => z e.choose e.choose_spec) h

variable [Zoom] [AxK.Theory]

def astack (x : V 4) : Set (V 4) :=
  {y | Ax.srad y = Ax.srad x ∧ |y 3| ≤ |x 3|}

lemma readsStack {x y : KV 4} {a b : Hy (V 4)} (p : Reads x a) (q : Reads y b)
    (h : Ev (b ∈ astack a)) : y ∈ Canals.stack x :=
  ⟨(AxK.model_srad trivial q).eq (AxK.model_srad trivial p) (h.mono fun e => e.1),
    (q.apply 3).abs.le (p.apply 3).abs (h.mono fun e => e.2)⟩

omit [Zoom] [AxK.Theory] in
lemma shunt (a b : V 4) (p : 0 < Ax.cylrad b) (z : ℝ) (h : |z| ≤ |a 3|) :
    let k := √(Ax.srad a^2-z^2)/Ax.cylrad b
    vec4 (b 0) (k * b 1) (k * b 2) z ∈ astack a := by
  intro k
  have t : 0 ≤ Ax.srad a^2-z^2 := by
    rw [Ax.srad_sq]
    karith [sq_le_sq.mpr h, sq_nonneg (a 1), sq_nonneg (a 2)]
  refine ⟨(sq_eq_sq₀ (Ax.srad_nonneg _) (Ax.srad_nonneg _)).mp ?_, h⟩
  rw [Ax.srad_sq]
  change (k*b 1)^2 + (k*b 2)^2 + z^2 = _
  rw [mul_pow, mul_pow, ← mul_add, ← Ax.cylrad_sq]
  unfold k
  rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ p.ne'), Real.sq_sqrt t]
  karith

lemma liftStack {x y : KV 4} {a : Hy (V 4)} (h : Reads x a)
    (p : 0 < AxK.cylrad x) (hy : y ∈ Canals.stack x) :
    ∃ b : Hy (V 4), Reads y b ∧ Ev (b ∈ astack a) := by
  have q : 0 < AxK.cylrad y := by
    refine p.trans_le (le_of_sq_le_sq ?_ (AxK.cylrad_nonneg _))
    rw [AxK.cylrad_sq, AxK.cylrad_sq]
    karith [congrArg (· ^ 2) hy.1, AxK.srad_sq x, AxK.srad_sq y, sq_le_sq.mpr hy.2]
  let b : Hy (V 4) := rep y
  have hb : Reads y b := .rep _
  let z : Hy ℝ := min |a 3| (max (-|a 3|) (b 3))
  have hz : Reads (y 3) z := by
    rw [← min_eq_right (abs_le.mp hy.2).2, ← max_eq_right (abs_le.mp hy.2).1]
    exact (h.apply 3).abs.min ((h.apply 3).abs.neg.max (hb.apply 3))
  have r := AxK.model_cylrad trivial hb
  let k : Hy ℝ := √(Ax.srad a^2-z^2)/Ax.cylrad b
  have hk : Reads (1:K) k := by
    have g := ((((AxK.model_srad trivial h).pow 2).sub (hz.pow 2)).sqrt.div r q.ne')
    rw [← hy.1, AxK.srad_sq, add_sub_cancel_right, ← AxK.cylrad_sq, K.sqrt_sq q.le, div_self q.ne'] at g
    exact g
  refine ⟨vec4 (b 0) (k * b 1) (k * b 2) z, ?_, (r.ev_pos q).mono fun e =>
    shunt _ _ e _ (abs_le.mpr ⟨le_min (neg_le_self (abs_nonneg _)) (le_max_left ..), min_le_left ..⟩)⟩
  have s i := (one_mul (y i) ▸ hk.mul (hb.apply i) : Reads (y i) (k * b i))
  intro i; fin_cases i
  · exact hb.apply 0
  · exact s 1
  · exact s 2
  · exact hz

omit [AxK.Theory]
variable [GenericTheory]
open ZoomCalc.BigZ

lemma near_patch {x : KV 4} (h : size (bot2 x) ≤ 10) : NearZ x Belt.patch := by
  refine ⟨0, fun y (k : High 0 (y-x)) => ?_⟩
  have k' (i) : |y i-x i| ≤ 1 := by
    have a := (k.apply i).abs_lt_mon
    rw [mon_zero] at a
    exact a.le
  have t : size (bot2 y - bot2 x) ≤ 1 := by
    apply size_vector_le_iff.mpr
    intro i; fin_cases i
    · exact k' 2
    · exact k' 3
  exact (size_le_size_sub_add _ _).trans ((add_le_add t h).trans (by karith))

omit [GenericTheory] in
lemma readsSingle (i : Fin 2) :
    Reads (Pi.single i 1 : KV 2) (fun [_] => (Pi.single i 1 : V 2)) := by
  intro j
  change Reads ((Pi.single i 1 : KV 2) j) ((Pi.single i 1 : V 2) j)
  by_cases h : j = i
  · simp only [h, Pi.single_eq_same]; exact .one
  · simp only [Pi.single_eq_of_ne h]; exact .zero

variable [Request] [Design] [Block] [Ridge] [Loop]

lemma send_draw {a : Belt} {b} (t : a.Transfer b) {z} (h : size z ≤ 10) :
    DrawsAt (a.send 0 0) (b.send 0 0) z := by
  have d : DrawsAt (stack2 0) (stack2 0) z := by
    apply DrawsAt.pi
    intro i; fin_cases i
    · exact .zero
    · exact .zero
    · exact DrawsAt.id.apply 0
    · exact DrawsAt.id.apply 1
  have u := near_patch (x:=stack2 0 z) (by rwa [bot2_stack2])
  have p := (t.send.drawsAt t.send_tame u).comp d
  simp only [Belt.send4, BeltR.send4, bot2_stack2] at p
  exact p

/-- Block scales, read at the current world. -/
abbrev weight (u : UIdx) (t : ℝ) := (@Block.scale _ _ _ u) ^ t

abbrev tickle (p : ℝ → ℝ) := 1000 * p (s 475)

abbrev barge (u : UIdx) (i) := BeltR.world u (.disk i)

abbrev buoy (u : UIdx) (off : V 4 → ℝ) (i) := (-off) ∘ (barge u i).send 0 0

def shoalCost (u : UIdx) (off : V 4 → ℝ) (i : Center) (j : Fin 2) (z : V 2) :=
  |tickle (weight u) * fderiv ℝ (buoy u off i) z (Pi.single j 1) - z j|

/-- Satellite certificate for all zooms. -/
structure Spit (u : UIdx) (off : V 4 → ℝ) : Prop where
  patch (x) : -2 ≤ off x →
    |Ax.srad x - 3| ≤ 0.01 ∧ |x 3| ≤ 0.01 ∧
    ∃ i, i ≠ 1 ∧ ‖(barge u i).find x‖ ≤ 2
  fill (x y) : 0.9 ≤ off x → y ∈ astack x → off x ≤ off y + 0.01
  center (i) : i ≠ 1 → ∀ z, ‖z‖ ≤ 0.25 → buoy u off i z ≤ -1.5
  slope (i) : i ≠ 1 → ∀ j z, ‖z‖ ≤ 5 → |buoy u off i z| ≤ 1.5 →
    shoalCost u off i j z ≤ 0.01

abbrev brine (m : Magnitude) := 1000 * m.pow (s 475)

/-- Link scales to the current block world. -/
structure Log (m : Magnitude) (v : ℝ) (u : Hy UIdx) : Prop extends Breakwater m v where
  scale (t) : Reads (m.pow t) (weight u t)

variable {m : Magnitude} {v : ℝ} {u : Hy UIdx}

namespace Log

omit [GenericTheory]

variable (r : Log m v u)
include r

lemma salty : 0 < brine m :=
  mul_pos (by karith) (r.valid.pos _)

lemma drag : Reads (brine m) (tickle (weight u)) :=
  (Reads.ofNat 1000).mul (r.scale _)

lemma transfer (i) : (pier m i).Transfer (barge u i) :=
  (r.reg _).transfer ⟨r.scale, Ev.of_forall rfl⟩

end Log

variable {w : ℝ} {g : KV 4 → K} {off : Hy (V 4 → ℝ)}
  (r : Log m v u) (a : Exclusion w g off)
include r a

lemma draw (i) {z} (h : size z ≤ 10) :
    DrawsAt (mer (pier m i) (-g)) (buoy u off i) z :=
  ((a.models.drawsAt a.rate.tame .univ).comp (send_draw (r.transfer _) h)).neg

lemma drag_dif [TransferTheory] (i j) {z} (h : size z ≤ 10) {y : Hy (V 2)} (p : Reads z y) :
    Reads |brine m * difZ (mer (pier m i) (-g)) z (Pi.single j 1) - z j|
      (shoalCost u off i j y) :=
  ((r.drag.mul ((draw r a i h).reads_difZ p (readsSingle _))).sub (p.apply _)).abs

namespace Spit
variable (p : Ev (Spit u off))
include p

open Hem (decimal)

lemma sun [TransferTheory] [ArcTheory] (i) (k : i ≠ 1) :
    Sun (pier m i) (-g) (brine m) 1.4 (-1.5) where
  lifts := LiftsOn.neg ⟨_, a.models⟩
  time t x := congrArg Neg.neg (a.time t x)
  rot y x := congrArg Neg.neg (a.rot y x)
  kpos := r.salty
  deep := by karith
  center {z} h := by
    have y := Reads.rep z
    have d := draw r a i (h.trans (by karith))
    have b : Ev (‖rep z‖ < 0.25) := y.size.ev_lt (decimal ..) (by karith [h])
    exact (d.reads y).le (decimal ..).neg
      ((p.and b).mono fun w => w.1.center i k (rep z) w.2.le)
  slope {z} h f := by
    have b : size z ≤ 10 := h.trans (by karith)
    have l := send_at (r.reg (.disk i)) (b.trans (by karith))
    refine ⟨(HolAt.neg ⟨_, a.width.hol _⟩).comp l, fun j => ?_⟩
    have y := Reads.rep z
    have c := y.size.ev_lt (.ofNat _) (show _ < 5 by karith [h])
    have d := ((draw r a i b).reads y).abs.ev_lt (decimal ..) (show _ < 1.5 by karith [f])
    refine (drag_dif r a i j b y).le (decimal ..) ?_
    exact ((p.and c).and d).mono fun w => w.1.1.slope i k j (rep z) w.1.2.le w.2.le

variable [AxK.Theory]

omit [GenericTheory] in
lemma out {x} (h : -1.8 ≤ g x) :
    Outlying m x ∧ 0 < AxK.cylrad x := by
  have y := Reads.rep x
  have t := (Reads.ofNat _).neg.ev_lt (a.models trivial y) (show -2 < _ by karith [h])
  have k := (p.and t).mono fun z => z.1.patch _ z.2.le
  obtain ⟨i, e⟩ := fix_ev (k.mono fun z => z.2.2)
  have d := r.reg (.disk i)
  have s := ((AxK.model_srad trivial y).sub (.ofNat _)).abs.le (decimal ..)
    (k.mono fun z => z.1)
  have v := (y.apply _).abs.le (decimal ..) (k.mono fun z => z.2.1)
  have room := d.room_of_near (s.trans (by karith)) (v.trans (by karith))
  have c : 0 < AxK.cylrad x := lt_of_lt_of_le (by karith) room.2
  exact ⟨⟨i, (ev_const.mp (e.mono fun z => z.1)),
      ((r.transfer i).find room y).size.le (.ofNat _) (e.mono fun z => z.2),
      d.send_find room.1 c⟩, c⟩

theorem shoal [TransferTheory] [ArcTheory] : Shoal m g where
  outside h := (out r a p h).1
  vertical {x y} h k := by
    have c := (out r a p (le_trans (by karith) h)).2
    obtain ⟨z, e, l⟩ := liftStack (.rep x) c k
    have d := a.models trivial (.rep x)
    have t := (decimal ..).ev_lt d (show 0.9 < _ by karith [h])
    exact d.le ((a.models trivial e).add (decimal ..))
      (((p.and t).and l).mono fun q => q.1.1.fill _ _ q.1.2.le q.2)
  disk i k := ⟨_, sun r a p i k⟩

end Spit
end

/-!
## The satellite certificate at dawn
-/

section

open ZoomCalc Ell J.Anchor Glide Stage

open ZoomCalc.Cart Ultra

open Gate Filter

variable [Request] [Design] [Block] [Forecast] [Ridge] [Loop] [Fleet]

abbrev ice (i) := (Fleet.naked (.disk i)).spine

variable {i : Center} {x : KV 4}

omit [Forecast] [Ridge] [Loop] [Fleet] in
lemma fixed_beat : brine .base = beat := mul_comm ..

variable [GenericTheory]

lemma disk_sharp (h : -8 ≤ count i x) :
    size ((diskB i).find x) < 1.1 := by
  have g := Fleet.good (.disk i)
  have a := (abs_lt.mp (high_lt g.regular.wide
    (times_beat (Price.ofNat 8).neg))).1
  apply lt_of_le_of_lt (size_length _)
  refine (g.position.exterior ?_).1
  rw [disk_orient g, one_mul]
  change _ < -8*beat at a
  exact le_trans (by karith [a, g.regular.wide.pos]) ((le_div_iff₀ beat_pos).mp h)

lemma pole (i) {z} (h : size z ≤ 0.25) : sign i ((diskB i).send 0 0 z) = 4 := by
  have g := Fleet.good (.disk i)
  refine Clip.zoom.far_right (by karith) ((le_div_iff₀ beat_pos).mpr ?_)
  have a := g.position.center 0 0 (length_small (h.trans (by karith)))
  rw [disk_orient g, one_mul] at a
  have b := (abs_lt.mp (high_lt g.regular.wide (times_beat (Price.ofNat 4)))).2
  refine le_trans ?_ a
  change 4*beat < _ at b
  karith [b, g.regular.wide.pos]

variable [Belt.Geometry] [Loop.Layout]

abbrev dawn : Hy UIdx := fun [u : UIdx] => u

omit [Forecast] [Fleet] [GenericTheory] in
lemma log : Log .base 1 dawn := by
  obtain ⟨δ, p, t⟩ := Breakwater.policy
  refine ⟨t _ _ ⟨zero_le_one, fun a => by rw [one_mul]; exact ExactPrice.mon _,
      mon_pos, mon_zero, mon_add, mon_strictAnti⟩ ?_,
    mon_reads⟩
  have k : 0 < K.real δ := by rw [←map_zero K.real]; exact K.real_strictMono p
  rw [←abs_of_pos k]
  exact ((ExactPrice.real p.ne').low.mon_lt_abs (by price [])).le

abbrev air (i) := mer (diskB i) (-alarm)

lemma loud (h : -2 ≤ alarm x) :
    ∃ i, i ≠ 1 ∧ alarm x = sign i x - 0.02 ∧ Halo (diskB i) x ∧
      size ((diskB i).find x) < 1.1 :=
  let ⟨i, k, e⟩ := (solo x).from_some
  have e : alarm x = sign i x - 0.02 := e
  have t : sign i x ≠ -4 := ne_of_gt (by karith [h, e])
  ⟨i, k, e, sign_halo t, disk_sharp (by karith [outskirts t])⟩

lemma seen (i) (k : i ≠ 1) {z} (h : size z ≤ 0.25) :
    air i z ≤ -2 := by
  let x := (diskB i).send 0 0 z
  have t : sign i x - 0.02 ≤ alarm x := (solo x).at_least k
  have e : sign i x = 4 := pole i h
  show -alarm x ≤ _
  karith [t, e]

lemma heard {z} (h : size z ≤ 5) (l : |air i z| ≤ 1.5) :
    size z ≤ 4 ∧ |count i ((diskB i).send 0 0 z)| ≤ 2 := by
  let x := (diskB i).send 0 0 z
  change |-alarm x| ≤ _ at l
  obtain ⟨s, t⟩ := abs_le.mp l
  obtain ⟨j, _, e, g, a⟩ := loud (x:=x) (by karith [t])
  have f : (diskB i).find x = z := (disk_reg i).find_send 0 0 (h.trans (by karith))
  have : i = j := by
    by_contra ne
    refine (Belt.disk_apart log.pos ne (m:=.base) (X:=x) ?_).not_ge (g.apart _)
    rw [f]
    exact (BigZ.abs_apply_le_size z 0).trans (h.trans (by karith))
  subst j
  rw [f] at a
  exact ⟨by karith [a], abs_le.mpr ⟨(audible (by norm_num)).2.mp (show -2 ≤ sign i x by karith [t, e]),
    (audible (by norm_num)).1.mp (show sign i x ≤ 2 by karith [s, e])⟩⟩

lemma reveal (k : i ≠ 1) (h : |count i x| ≤ 3) :
    (ice i).p₀ + beat*(0.02 - -alarm x) = (ice i).pitch x := by
  have t : sign i x = count i x := Clip.zoom.inner (h.trans (by karith))
  have e : alarm x = sign i x - 0.02 :=
    (solo x).local_eq k (by karith [t, (abs_le.mp h).1])
  rw [e, t, show 0.02 - -(count i x - 0.02) = count i x by ring,
    count, mul_div_cancel₀ _ beat_pos.ne']
  show (ice i).p₀ + ((ice i).pitch x - (ice i).p₀) = _
  ring

lemma current [ArcTheory] (k : i ≠ 1) {z} (h : size z ≤ 5)
    (l : |air i z| ≤ 1.5) (a : HolAt (air i) z) (j) :
    |brine .base * difZ (air i) z (Pi.single j 1) - z j| ≤ 0.001 := by
  obtain ⟨d, t⟩ := heard h l
  have p : (diskB i).send 0 0 z ∈ (ice i).tube :=
    count_tube ((Price.ofNat 2).of_abs_le (t.trans (le_abs_self _)))
  have r := (Fleet.good (.disk i)).position.gradient d p j
  rw [disk_orient (Fleet.good _), one_mul] at r
  have e : (fun y => (ice i).p₀ + beat*(0.02 - air i y)) =ᶠ[nhdsZ z] mer (diskB i) (ice i).pitch := by
    have c := (send_draw (log.transfer i) (h.trans (by karith))).tendsto
    filter_upwards [c.eventually (eventually_high_nhdsZ (s 476))] with y s
    apply reveal k
    rw [←sub_add_cancel (count i _) (count i ((diskB i).send 0 0 z))]
    refine (abs_add_le ..).trans ?_
    exact (add_le_add (Annual.Opening.small (count_high i (mem_disc.mpr s))).le t).trans (by karith)
  have u := (((HasDifZ.const (ice i).p₀).add
    (((HasDifZ.const 0.02).sub (a.hasDifZ (Pi.single j 1))).const_smul beat)).congr e).difZ
  rw [smul_eq_mul, zero_add, zero_sub, mul_neg] at u
  rw [fixed_beat, ←abs_neg, sub_eq_add_neg, neg_add, neg_neg, ←u]
  exact r

open Hem (decimal)
open Annual (warp)
open Silo

omit [Forecast] [Fleet] [GenericTheory] [Ridge] [Loop] [Loop.Layout] [Belt.Geometry] in
lemma watch (x : Hy (V 2)) {c : ℝ} (b : Ev (‖x‖ ≤ c)) : ∃ y : KV 2, Reads y x :=
  ((Moderate.const c).of_bound (.of_le (.of_forall (norm_nonneg _)) b)).exists_norm_value

variable [Vista] [Fill.Flask] [Marks]

omit [GenericTheory] [Belt.Geometry] [Loop.Layout] in
lemma inland : Ev (∀ x, -2 ≤ Vista.off x → Ax.srad x ≤ 8) :=
  Marks.array.mono fun a x h => le_of_not_gt fun b => by
    obtain ⟨i, _, e⟩ := (a.solo x).from_some
    simp only [Marks.off] at h
    rw [e, a.low _ _ (le_trans (by karith [b]) (le_abs_self _))] at h
    karith [h]

variable [AxK.Theory]

def berth (u : UIdx) (x : V 4) :=
  |Ax.srad x - 3| ≤ 0.01 ∧ |x 3| ≤ 0.01 ∧
    ∃ i, i ≠ 1 ∧ ‖(barge u i).find x‖ ≤ 2

lemma landing : Ev (∀ x, -2 ≤ Vista.off x → berth dawn x) := by
  have t : Ev (∀ x, ‖x‖ ≤ 10 → -2 ≤ Vista.off x → berth dawn x) := by
    refine for_small fun x y r => ev_imp.mpr fun e => ?_
    obtain ⟨i, k, _, a, b⟩ := loud (x:=x) ((Reads.ofNat _).neg.le (Marks.flare_etch.model trivial r) e)
    have g := a.close (disk_reg i)
    have s : Ev (|Ax.srad y-3| < 0.01) :=
      ((AxK.model_srad trivial r).sub (.ofNat _)).abs.ev_lt (decimal ..)
        (g.1.trans_lt (by karith))
    have h : Ev (|y 3| < 0.01) := (r.apply _).abs.ev_lt (decimal ..)
      (g.2.trans_lt (by karith))
    have l := ((log.transfer i).find (a.room (disk_reg i)) r).size.ev_lt (.ofNat _) (b.trans (by karith : (1.1:K) < 2))
    exact ((s.and h).and l).mono fun z => ⟨z.1.1.le, z.1.2.le, i, k, z.2.le⟩
  filter_upwards [t, inland, Marks.flare_etch.badge] with _ t v a x h
  obtain ⟨n, r⟩ := Annual.unit x (v x h)
  exact t (warp n x) r (by rwa [warp, a.time])

lemma wash :
    Ev (∀ x y, 0.9 ≤ Vista.off x → y ∈ astack x → Vista.off x ≤ Vista.off y + 0.01) := by
  have t : Ev (∀ x, ‖x‖ ≤ 10 → ∀ y, ‖y‖ ≤ 10 → y ∈ astack x → Vista.off x ≤ Vista.off y + 0.01) :=
    for_small fun x _ r => for_small fun y _ s => ev_imp.mpr fun e =>
      ((Marks.flare_etch.model trivial r).ev_lt
        ((Marks.flare_etch.model trivial s).add (decimal ..)) (show alarm x < alarm y + 0.01 by
          karith [alarm_stack (readsStack r s e)])).mono fun z => z.le
  filter_upwards [t, inland, Marks.flare_etch.badge] with _ t v a x y h k
  have r := v x (by karith [h])
  obtain ⟨_, p⟩ := Annual.unit x r
  obtain ⟨_, q⟩ := Annual.unit y (by rwa [k.1])
  have g := t _ p _ q k
  rwa [warp, warp, a.time, a.time] at g

variable [Outlook]

omit [AxK.Theory]

omit [GenericTheory] [Belt.Geometry] [Loop.Layout] in
lemma alarm_good : Exclusion (s 476) alarm Vista.off :=
  Marks.block_off ▸ Outlook.exclusion

lemma sandy :
    Ev (∀ i, i ≠ 1 → ∀ z, ‖z‖ ≤ 0.25 → buoy dawn Vista.off i z ≤ -1.5) := by
  refine Filter.eventually_all.mpr fun i => ev_imp.mpr fun e =>
    ev_forall.mpr fun y => ev_imp.mpr fun h => ?_
  obtain ⟨x, r⟩ := watch y h
  have b := r.size.le (decimal ..) h
  have a := seen i (ev_const.mp e) b
  exact (((draw log alarm_good i (b.trans (by karith))).reads r).ev_lt (decimal ..).neg
    (show air i x < -1.5 by karith [a])).mono fun z => z.le

variable [ArcTheory] [TransferTheory]

lemma wind :
    Ev (∀ i, i ≠ 1 → ∀ j z, ‖z‖ ≤ 5 → |buoy dawn Vista.off i z| ≤ 1.5 →
      shoalCost dawn Vista.off i j z ≤ 0.01) := by
  refine Filter.eventually_all.mpr fun i => ev_imp.mpr fun e =>
    Filter.eventually_all.mpr fun j => ev_forall.mpr fun y => ev_imp.mpr fun h => ev_imp.mpr fun k => ?_
  obtain ⟨x, r⟩ := watch y h
  have s : size x ≤ 5 := r.size.le (.ofNat _) h
  have t : size x ≤ 10 := by karith [s]
  have g := ((draw log alarm_good i t).reads r).abs.le (decimal ..) k
  have f : HolAt (air i) x :=
    (HolAt.neg ⟨_, Marks.flare_etch.hol _⟩).comp (send_at (disk_reg i) (s.trans (by karith)))
  have a := current (ev_const.mp e) s g f j
  have u := (drag_dif log alarm_good i j t r).ev_lt (decimal ..)
    (a.trans_lt (by karith : (0.001:K)<0.01))
  exact u.mono fun z => z.le

variable [AxK.Theory]

theorem spit : Ev (Spit dawn Vista.off) := by
  filter_upwards [landing, wash, sandy, wind] with _ a b c d
  exact ⟨a, b, c, d⟩

end

/-!
## Waste transfer & reach to axis
-/

section

open ZoomCalc Ell J.Anchor Glide Stage

open ZoomCalc.Cart Ultra

open Room.Station EE.Spot

variable [Request] [Design] [Block]

/-- In inequalities for a raw annulus we test the level at time 0. -/
def noon (b : Ann ℝ) (x : V 4) := b.level (Ax.shiftT (-x 0) x)

/-- Real-world waste certificate. -/
structure Grain (u : UIdx) (b : Ann ℝ) (off : V 4 → ℝ) (g : Ground ℝ) : Prop where
  region : Region (Function.support g.SD)
  disk (x) : g.SD x ≠ 0 → ∀ y ∈ astack x,
    1.5 ≤ off y ∨ noon b y ≤ -(b.a * b.wide)
  source (x) : g.S x ≠ 0 →
    1.5 ≤ off x ∨ noon b x ≤ -weight u (s 579.6)
  gauge (x) : g.H x ≠ 0 →
    1.5 ≤ off x ∨ noon b x ≤ weight u (s 579)
  vac (x) : |Ax.srad x - 3| ≤ 0.45 → g.S x = 0 → ricci g.venue x = 0

variable [Zoom] [Ridge] [Loop]

/-- Situation with both waste and satellite certificates. -/
structure Cruise (m : Magnitude) (u : Hy UIdx) (b : Ann K) (B : Hy (Ann ℝ))
    (off : KV 4 → K) (raw : Hy (V 4 → ℝ)) (g : Hy (Ground ℝ)) (v w : ℝ) : Prop where
  log : Log m v u
  walk : Boardwalk m v b w
  link : b.Link B
  shoal : Shoal m off
  model : ModelsOn off raw Set.univ
  grain : Ev (Grain u B raw g)
  firm : Fill.Firm (v* s 579.75) .main 1 (Ground.shadow g).venue g.venue

omit [Request] [Design] [Block] [Ridge] [Loop] in
lemma readLevel [AxK.Theory] {b : Ann K} {B : Hy (Ann ℝ)} (h : b.Link B) {w}
    (r : b.Regular w) : ModelsOn b.level (noon B) Set.univ := by
  intro x _ y p
  have k := h.pitch trivial (AxK.model_shiftT trivial ((p.apply 0).neg.pair p))
  simp only [Function.uncurry, r.pitch_time] at k
  exact h.a.mul (k.sub h.pdag)

namespace Cruise

variable {m : Magnitude} {u : Hy UIdx} {b : Ann K} {B : Hy (Ann ℝ)}
  {off : KV 4 → K} {raw : Hy (V 4 → ℝ)} {g : Hy (Ground ℝ)} {v w : ℝ}
  (c : Cruise m u b B off raw g v w)
include c

variable {x : KV 4}
open Hem (decimal)

section
variable [AxK.Theory]

lemma land {a : Hy (V 4)} (p : Reads x a) {d : K} {D : Hy ℝ}
    (k : Reads d D) (e : Ev (1.5 ≤ raw a ∨ noon B a ≤ D)) :
    1.5 ≤ off x ∨ b.level x ≤ d :=
  (ev_or.mp e).imp ((decimal ..).le (c.model trivial p))
    ((readLevel c.link c.walk.reg trivial p).le k)

lemma source_clear (h : x ∈ Canals.hull (Function.support g.S)) :
    1.5 ≤ off x ∨ b.level x ≤ -m.pow (s 579.6) :=
  let ⟨_, p, e⟩ := h
  c.land p (c.log.scale _).neg ((c.grain.and e).mono fun g => g.1.source _ g.2)

lemma no_waste (h : x ∈ Pathway m b off) : x ∉ Canals.hull (Function.support g.S) := by
  intro e
  rcases c.source_clear e with k|k
  · exact (k.trans h.2.1).not_gt (by karith)
  · exact (h.2.2.trans k).not_gt (neg_lt_neg (c.log.valid.anti (by price [])))

lemma vac_read (h : x ∈ Pathway m b off) {a : Hy (V 4)} (p : Reads x a) :
    Ev (ricci g.venue a = 0) := by
  have e : Ev (g.S a = 0) := of_not_not fun k => c.no_waste h ⟨_, p, ev_not.mpr k⟩
  have r : Ev (|Ax.srad a-3| < 0.45) :=
    ((AxK.model_srad trivial p).sub (.ofNat _)).abs.ev_lt (decimal ..) (h.1.trans_lt (by karith))
  exact ((c.grain.and e).and r).mono fun z => z.1.1.vac _ z.2.le z.1.2

variable [GenericTheory]

omit [AxK.Theory] in
lemma harbor {d : K} (k : d ≤ m.pow (s 579)) (h : 1.5 ≤ off x ∨ b.level x ≤ d) :
    Tiny m x ∧ 0 < AxK.cylrad x := by
  suffices t : ∃ l, Halo ⟨m, l⟩ x by
    obtain ⟨l, g⟩ := t
    exact ⟨c.walk.coast.tiny g, lt_of_lt_of_le (by karith) (g.room (c.log.reg _)).2⟩
  rcases h with t|t
  · obtain ⟨_, _, e⟩ := c.shoal.outside (le_trans (by karith) t)
    exact ⟨_, e⟩
  · exact ⟨_, c.walk.halo (t.trans (k.trans (c.walk.deep.le.trans (by karith [c.walk.span_pos]))))⟩

lemma disk (h : x ∈ Canals.hull (Function.support g.SD)) {y} (e : y ∈ Canals.stack x) :
    Tiny m y ∧ (1.5 ≤ off y ∨ b.level y ≤ -span b) := by
  obtain ⟨a, p, d⟩ := h
  have t {z} {u : Hy (V 4)} (q : Reads z u) (l : Ev (u ∈ astack a)) :
      1.5 ≤ off z ∨ b.level z ≤ -span b :=
    c.land q (c.link.a.mul c.link.wide).neg
      (((c.grain.and d).and l).mono fun v => v.1.1.disk _ v.1.2 _ v.2)
  have k : -span b ≤ m.pow (s 579) :=
    (neg_nonpos.mpr c.walk.span_pos.le).trans (c.log.valid.pos _).le
  obtain ⟨_, q, l⟩ := liftStack p (c.harbor k (t p (.of_forall ⟨rfl, le_rfl⟩))).2 e
  exact ⟨(c.harbor k (t q l)).1, t q l⟩

end

open scoped Matrix.Norms.Elementwise
open Filter

lemma metric (x) : IsMetricAt (Ground.shadow g).venue x :=
  ⟨Cal.niceM_zoom.mpr ⟨_, c.firm.width.hol _⟩, Eventually.of_forall c.firm.symm,
    ne_of_lt ((c.firm.wholes x).det.trans_lt (by karith))⟩

variable [AxK.Theory] [TransferTheory]

lemma vacuum (h : x ∈ Pathway m b off) :
    ∀ᶠ y in nhdsZ x, ricci (Ground.shadow g).venue y = 0 :=
  (eventually_nearZ_of_reads (fun z => ricci g.venue z = 0) (fun _ p => c.vac_read h p)).mono
    fun y e =>
      (((c.firm.models.drawsAt c.firm.tame .univ).spot_ricci (c.metric y).det_ne).reads (.rep _)).eq
        Reads.zero ((e (.rep y)).mono fun z => z.self_of_nhds)

variable [AxisTwistTheory] [ArcTheory]

omit c [Request] [Design] [Block] [Ridge] [Loop] [AxK.Theory] [TransferTheory] [AxisTwistTheory] in
lemma flat {f : KV 4 → K} (a : HolAt f x) (h : ∀ i, Cal.D i f x = 0) (z) : difZ f x z = 0 := by
  have e : z = ∑ i, z i • (Pi.single i 1 : KV 4) := by
    ext j; simp [Pi.single_apply]
  have t i : a.difZLinear (Pi.single i 1) = 0 := h i
  change a.difZLinear z = 0
  rw [e, map_sum]
  simp only [map_smul, t, smul_zero, Finset.sum_const_zero]

lemma current (j) :
    Current (Pathway m b off) (fun x => Orbit.Z (Ground.shadow g).venue x j) := by
  have a x : HolAt (fun y => Orbit.Z (Ground.shadow g).venue y j) x :=
    AxisTwistTheory.nice_Z (c.metric x) j
  refine ⟨(AxisTwistTheory.lifts_Z (v* s 579.75) c.firm.models.lifts
    (fun x _ => ⟨Set.subset_univ _, c.firm.width.hol x, (c.metric x).det_ne⟩)).apply j,
      fun _ => a _, fun {x} h => flat (a x) (fun i => ?_)⟩
  exact AxisTwistTheory.conserved_Z (Λ:=0) (c.metric x)
    ((c.vacuum h).mono fun y e => ⟨c.firm.toric rfl y, e.trans (zero_smul ..).symm⟩) i j

theorem sector [GenericTheory] [Loop.Layout] [ElemTheory] [IntegrationTheory] [SolveAPI.Basic] :
    Sector m b off g where
  main h :=
    have t := h.trans (show _ ≤ 0.2*span b from mul_le_mul_of_nonneg_right (by karith) c.walk.span_pos.le)
    ⟨c.walk.coast.tiny (c.walk.halo t), c.shoal.quiet c.walk t⟩
  near h :=
    have t := c.walk.low_of_near h
    ⟨((c.walk.halo t).close (c.log.reg _)).1.trans (by karith), c.shoal.quiet c.walk t⟩
  satellite h := c.shoal.satellite c.walk h
  radial_gap _ _ h t :=
    c.walk.apart (h.trans (mul_le_mul_of_nonneg_right (by karith) c.walk.span_pos.le))
      (c.shoal.outside (le_trans (by karith) t))
  star_main := c.walk.stars
  star_satellite := c.shoal.stars c.walk.coast
  region := c.grain.mono Grain.region
  disk h _ e := c.disk h e
  source h :=
    have t := c.source_clear h
    ⟨(c.harbor ((neg_nonpos.mpr (c.log.valid.pos _).le).trans (c.log.valid.pos _).le) t).1, t⟩
  gauge h :=
    let ⟨_, r, e⟩ := h
    have t := c.land r (c.log.scale _) ((c.grain.and e).mono fun g => g.1.gauge _ g.2)
    ⟨(c.harbor le_rfl t).1, t⟩
  active r a d := by
    constructor
    · obtain ⟨_, p⟩ := c.vacuum ⟨r, a.trans (by karith), d⟩
      exact p mem_disc_self
    · funext j
      obtain ⟨y, e, t⟩ := c.walk.walk c.shoal (c.current j) r a d
      exact t.trans (congrFun (AxisTwistTheory.axis_Z e) j)

end Cruise

end

/-!
## Stocking the certificate
-/

section

open ZoomCalc Ell J.Anchor Glide Stage

open ZoomCalc.Cart Ultra

open Room.Station Silo Gate Canals

open Annual (warp unit)

lemma district {f : FieldM} (a : SourceM f) (c : Focus f) :
    Region (Function.support f) where
  radial x h :=
    let ⟨l, r⟩ := abs_le.mp (c h)
    ⟨by karith [l], by karith [r]⟩
  time t x h e := h (((a.toric x).time t).symm.trans e)
  axial z x h e := h (by rw [←Ax.rot_neg_rot z x, (a.toric _).axial, e, mul_zero, zero_mul])
  rev x h e := h (by rw [←Ax.rev_rev x, a.rev _, e, mul_zero, zero_mul])

abbrev Dock (b : Ann ℝ) (off : V 4 → ℝ) (d : ℝ) (x : V 4) :=
  1.5 ≤ off x ∨ noon b x ≤ d

lemma moor {b : Ann ℝ} {off : V 4 → ℝ} (h : Badge off) {d x i}
    (e : Dock b off d (warp i x)) :
    Dock b off d x := by
  unfold Dock noon warp at e
  rw [h.time, ←Ax.shiftT_add, show -(Ax.shiftT _ x 0) + _ = -x 0 by change -(x 0+_) + _ = _;ring] at e
  exact e

lemma landing_rule {E} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V 4 → E} (a : Focus f ∧ Annual.Tail f) {off : V 4 → ℝ} (h : Badge off)
    {b : Ann ℝ} {d}
    (p : ∀ x, ‖x‖ ≤ 10 → f x ≠ 0 → Dock b off d x)
    (x) (k : f x ≠ 0) : Dock b off d x :=
  let ⟨_, t⟩ := unit x (by karith [(abs_le.mp (a.1 k)).2])
  moor h (p _ t (by rwa [a.2.period]))

variable [Request] [Design] [Block] [Forecast] [Ridge] [Loop] [Fleet] [Cap]

/-- Use at dawn and for actual schedules alike. -/
structure Gangway (b : Ann K) (B : Hy (Ann ℝ)) (z : Glide.Spot K) : Prop where
  echo : Echoed (.base .main) b B (annWidth .main)
  related : Related .main b z

class Coastal [Vista] [Backdrop] : Prop where
  sat : Ev (Spit dawn Vista.off)
  cargo {b} {B : Hy (Ann ℝ)} {z} : Gangway b B z → Ev (Grain dawn B Vista.off dawnGround)

namespace Gangway

variable {b : Ann K} {B : Hy (Ann ℝ)} {z : Glide.Spot K} (g : Gangway b B z)
  {x : KV 4}
include g

variable [Belt.Geometry] [Loop.Layout]

lemma walk : Boardwalk .base 1 b (annWidth .main) :=
  ⟨log.toBreakwater, g.echo.position, g.echo.regular⟩

section
omit [Belt.Geometry] [Loop.Layout]

lemma a_cost : ExactPrice (1.9*hVal) b.a := by
  rw [g.echo.position.depth, ite_eq_left rfl]
  exact ExactPrice.mon _

variable [Forecast.Ready]

lemma drift (x) :
    Price (s 580) (tickPhase .main x - (b.pitch x - b.pdag)) := by
  have d : Price (s 580) (b.pdag - b.p₀) := by
    have h := g.echo.regular.pdag
    rw [g.echo.quiet, quiet_eq] at h
    exact Price.of_mon (h.trans (div_le_self (mon_pos _).le (by karith)))
  rw [show tickPhase .main x - (b.pitch x - b.pdag) =
    (tickPhase .main x - (b.pitch x - b.p₀)) + (b.pdag-b.p₀) by ring]
  exact (phase_delta g.related x).price.add d

lemma lip (h : Wick.wide x) : b.level x < mon (s 579) := by
  have t := (Price.of_mon h).sub ((g.drift x).mono (by price []))
  rw [sub_sub_cancel] at t
  exact (abs_lt.mp (((g.a_cost.price.mul t).high (by price [] : (s 579:ℝ)<_)).abs_lt_mon)).2

lemma seam (h : Wick.collar true x) : b.level x < -mon (s 579.6) := by
  change b.a * _ < _
  rw [mul_comm, ←lt_div_iff₀ g.echo.regular.a.pos, neg_div]
  have f := ((Price.mon (s 579.6)).div g.a_cost.low).high (by price [] : (s 579.57:ℝ) < _)
  have d := (abs_lt.mp (f.sub ((g.drift x).high (by price []))).abs_lt_mon).2
  have t : mon (s 579.57) ≤ -tickPhase .main x := h.2
  karith [t, d]

end

variable [GenericTheory]

lemma cache (h : Islands (s 472.1) x) :
    1.5 < alarm x ∨ b.level x < -span b := by
  obtain ⟨i, t⟩ := h.loud
  by_cases k : i = 1
  · subst i
    exact Or.inr (g.walk.cup ((sign_halo (by rw [t]; norm_num)).core_pitch
      log.toBreakwater.toMapKit g.walk.pos))
  · exact Or.inl (lt_of_lt_of_le (by rw [t]; karith) ((solo x).at_least k))

variable [Forecast.Ready]

lemma waste (h : Wick.waste true x) :
    1.5 < alarm x ∨ b.level x < -mon (s 579.6) :=
  h.elim (fun c => Or.inr (g.seam c)) (fun i => (g.cache i).imp_right fun t => t.trans (neg_lt_neg
    ((mon_strictAnti (by price [] : (s 579:ℝ) < s 579.6)).trans
      (g.walk.deep.trans (by karith [g.walk.span_pos])))))

variable [AxK.Theory] [Fill.Flask] [Vista] [Marks]

omit [Forecast.Ready] [GenericTheory] [Belt.Geometry] [Loop.Layout] in
lemma dock {y : Hy (V 4)} (r : Reads x y) {d : K} {D : Hy ℝ} (k : Reads d D)
    (h : 1.5 < alarm x ∨ b.level x < d) : Ev (Dock B Vista.off D y) :=
  h.elim
    (fun s => ((Hem.decimal ..).ev_lt (Marks.flare_etch.model trivial r) s).mono
      (fun z => Or.inl z.le))
    (fun s => ((readLevel g.echo.link g.echo.regular trivial r).ev_lt k s).mono
      (fun z => Or.inr z.le))

open scoped Matrix.Norms.Elementwise
variable [Respond] [Radii.Spec] [RawFamily] [Freeze] [Breakfast]

lemma source :
    Ev (∀ x, (tray true).S x ≠ 0 → Dock B Vista.off (-weight dawn (s 579.6)) x) := by
  have t : Ev (∀ x, ‖x‖ ≤ 10 → (tray true).S x ≠ 0 →
      Dock B Vista.off (-weight dawn (s 579.6)) x) :=
    for_small fun _ _ r => ev_imp.mpr fun e =>
      g.dock r (log.scale _).neg (g.waste ((Breakfast.main true).source ⟨_, r, e⟩))
  exact (((focus_source true).and Marks.flare_etch.badge).and t).mono
    fun z => landing_rule z.1.1 z.1.2 z.2

omit [GenericTheory] in
lemma gauge :
    Ev (∀ x, (tray true).H x ≠ 0 → Dock B Vista.off (weight dawn (s 579)) x) := by
  have t : Ev (∀ x, ‖x‖ ≤ 10 → (tray true).H x ≠ 0 →
      Dock B Vista.off (weight dawn (s 579)) x) :=
    for_small fun _ _ r => ev_imp.mpr fun e =>
      g.dock r (log.scale _) (.inr (g.lip ((Breakfast.main true).gauge ⟨_, r, e⟩)))
  exact (((focus_gauge true).and Marks.flare_etch.badge).and t).mono
    fun z => landing_rule z.1.1 z.1.2 z.2

omit [Forecast.Ready] in
lemma disk :
    Ev (∀ x, (tray true).D x ≠ 0 → ∀ y ∈ astack x,
      Dock B Vista.off (-(B.a*B.wide)) y) := by
  have t : Ev (∀ x, ‖x‖ ≤ 10 → (tray true).D x ≠ 0 → ∀ y, ‖y‖ ≤ 10 →
      y ∈ astack x → Dock B Vista.off (-(B.a*B.wide)) y) :=
    for_small fun _ _ r => ev_imp.mpr fun e => for_small fun _ _ q => ev_imp.mpr fun l =>
      g.dock q (g.echo.link.a.mul g.echo.link.wide).neg (g.cache
        (((Breakfast.main true).hide ⟨_, r, e⟩).down (readsStack r q l)))
  filter_upwards [t, focus_disk true, Marks.flare_etch.badge] with _ t a h x k y l
  have r : Ax.srad x ≤ 8 := by karith [(abs_le.mp (a.1 k)).2]
  obtain ⟨_, p⟩ := unit x r
  obtain ⟨_, q⟩ := unit y (by rwa [l.1])
  exact moor h (t _ p (by rwa [a.2.period]) _ q l)

omit g

theorem coastal [Backdrop] [Fill.Table] [Dressed] [KRespond] [Threshold] [SealTheory]
    [Outlook] [ArcTheory] [TransferTheory] : Coastal where
  sat := spit
  cargo g := by
    rw [Farm.farm]
    filter_upwards [focus_disk true, (Breakfast.main true).disk.source,
      g.disk, g.source, g.gauge, vacuum true] with _ f a d s h v
    exact ⟨district a f.1, d, s, h, fun x r e =>
      (v x r e).ricci.trans (zero_smul ..)⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.T.Bridge.Voyager.Gangway.coastal

end Gangway

variable [Vista] [Backdrop] [Outlook] [Coastal] [Loop.Layout] [Belt.Geometry]
  [GenericTheory] [ArcTheory] [ElemTheory] [IntegrationTheory] [TransferTheory]
  [SolveTheory] [AxisTwistTheory] [AxK.Theory]

theorem morning [FinalMain] [Early] [Early.Echo] [Early.Inner] [Root] : Dawn where
  sector :=
    have g : Gangway Early.annK Early.ann (Early.spotK 0) := ⟨Early.Echo.dawn, Early.Inner.related⟩
    Cruise.sector ⟨log, g.walk, g.echo.link,
      Spit.shoal log Outlook.exclusion Coastal.sat,
      Outlook.exclusion.models, Coastal.cargo g, by
        have t := (Outlook.view .main).firm
        rw [axle, ite_eq_left rfl] at t
        exact t⟩
  resources := Root.dawn

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.T.Bridge.Voyager.morning

end

/-!
## Yearly waste certificates
-/

section

open ZoomCalc Ell J.Anchor Glide Stage

open ZoomCalc.Cart Ultra

open Room.Station Silo

variable [Request] [Design] [Forecast] [Block] [Ridge] [Loop]
  [Loop.Layout] [Belt.Geometry]

def toll := Breakwater.policy.choose

omit [Forecast] in
lemma below : Ev (weight dawn εVal ≤ toll) := by
  have p : 0 < toll := Breakwater.policy.choose_spec.1
  refine ((log.scale εVal).ev_lt (.real toll) ?_).mono fun z => z.le
  have k : 0 < K.real toll := by rw [←map_zero K.real]; exact K.real_strictMono p
  rw [←abs_of_pos k]
  exact (ExactPrice.real p.ne').low.mon_lt_abs εVal_pos

variable [Vista] [Backdrop]

def parcel (u : UIdx) (B : Ann ℝ) :=
  letI : UIdx := u
  weight u εVal ≤ toll ∧ Spit u Vista.off ∧ Grain u B Vista.off dawnGround

def test : EnvTest :=
  fun p => p.lane = .main → parcel p.world p.env.ann

stage_ok test

variable [Script]

theorem testDisk [Play] [DiskEnv] : test.Disk :=
  ⟨fun j => Ev.of_forall fun _ _ (e : Lane.disk _ = .main) => by cases e⟩

theorem testMain [Fleet] [Cap] [FinalMain] [Early] [Play] [Writer.Main]
    [MainEnv] [Writer.Main.ann.Packed] [Coastal] : test.Main :=
  have g : Ev (parcel dawn Writer.Main.ann) :=
    below.and (Coastal.sat.and (Coastal.cargo ⟨Writer.Main.good.echo, Writer.Main.good.related⟩))
  ⟨g.mono fun e _ _ _ => show parcel dawn MainEnv.env.ann by rw [Writer.main_ann];exact e⟩

attribute [local instance] Scenario.calendar
open Stage.Scenario

variable [test.Read] [Outlook] [Survey] [Cap] [Echo]

section

variable [Zoom] [Desk] [Desk.Compact] [Scenario] (l : Scenario.lane = .main)
include l

lemma afloat [GenericTheory] [AxK.Theory] [ArcTheory] [TransferTheory] :
    Cruise mag Scenario.world ann point.env.ann nowOff nowOffR point.ground
      Calendar.dw spineWidth := by
  have e : Ev (parcel Scenario.world point.env.ann) :=
    point_good.mono fun h => test.Read.get point h l
  have r : Log mag Calendar.dw Scenario.world := by
    have d : Calendar.dw = magWt := by
      unfold magWt
      split
      · exact Calendar.dw_late ‹_›
      · exact Calendar.dw_early ‹_›
    rw [d]
    exact ⟨Breakwater.policy.choose_spec.2 _ _ mag_valid
      ((mag_reads _).le (.real toll) (e.mono fun z => z.1)), mag_reads⟩
  have h := Echo.holds
  rw [Scenario.belt, l] at h
  refine ⟨r, ⟨r.toBreakwater, h.position, h.regular⟩, h.link,
    Spit.shoal r Survey.exclusion (e.mono fun z => z.2.1), Survey.exclusion.models, ?_, ?_⟩
  · filter_upwards [e] with _ z
    unfold point
    rw [l]
    exact z.2.2
  · have t := Survey.view.firm
    rw [nowAxle, l, ite_eq_left rfl] at t
    exact t

end

theorem curtain [GenericTheory] [AxK.Theory] [ArcTheory] [TransferTheory]
    [IntegrationTheory] [ElemTheory] [AxisTwistTheory] [SolveTheory] [Stock] :
    Curtain where
  sector l := (afloat l).sector
  resources l := Stock.later l

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.T.Bridge.Voyager.testMain
  SmoothBranching.ADS.Ext.T.Bridge.Voyager.testDisk
  SmoothBranching.ADS.Ext.T.Bridge.Voyager.curtain

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge.Voyager
