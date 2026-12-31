module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.RegularStages.Basic
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CascadeTransport.Pedal
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Rotor
import OAI.MathematicalPhysics.NavierStokes.StableCascade.FrameRegistration.Raw.Road
import OAI.Analysis.AsymptoticField.SequenceGrowth.GrowthTac
import OAI.Analysis.AsymptoticField.Tropical.LargeParameterEstimates
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Convoys: travel methods for any bookings

Bundle the drive stages and the passenger equation into the track and
ride stages. Except for emissions, each passenger is independent once
the exterior and walls are given: the method applies to the private as well
as public passengers.

This file does *not* need the geometry of booking boxes: it is generic
in a price certificate for the individual cradles (`Rotor.Turns`).
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.RightDerivative

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.Tropical OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.CascadeTransport

open Analysis.AsymptoticField RegularStages CapsuleExposure ParabolicEvolution Set
open scoped FastCol FastVector FastWire

variable [Scale] [p : Params]

/-!
## Via a real crossing

Eventually, representatives of air at gate give coefficients with
*exact* snapshot formulas. We get a ticket for physical passage
(preload claim also, including at cut points of a mesh).
The shot is through the whole leg but has a strict prefix law.
-/

namespace Raw

variable {i : ℕ}

abbrev cutPrice := PhysicalCascade.high 929.4

/-- Physical evolution law for the trimmed packet. -/
def Evolution (l : Leg) (i : ℕ) (w : Wire) (x : Stream l i) (d : ℝ → R3 → R3) : Prop :=
  HasDtR (fun t => ⇑(x t)) d (Icc l.start l.stop) ∧
    ∀ t ∈ Ico l.start l.stop, ∀ u, ‖d t u‖ ≤ cutPrice i ∧
      ((‖u‖ ≤ radius (lands l) i ∧ d t u = rhs w t (x t) u) ∨
       (JetBoundAt 2 1 1 (x t) u (PhysicalCascade.chilly 0.01 i) ∧
         ‖d t u‖ ≤ PhysicalCascade.chilly 0.01 i))

namespace ReadyToGo

abbrev soft := PhysicalCascade.vpow (-0.258)
abbrev still := PhysicalCascade.vpow (-0.508)
abbrev light := PhysicalCascade.vpow (-0.62)
abbrev drop := PhysicalCascade.vpow (-1)

end ReadyToGo

open ReadyToGo

/-- Raw qualifications at a port: good coefficients and a small local wall.
For a preload assertion one may impose a stronger prefix condition on this wall. -/
structure ReadyToGo (l : Leg) (r : PacketTravel.Pod) (x : Pond i) (y : Throttle) : Prop where
  at_raw : Fueled.At l x
  fuel : Fueled l r x y
  diff : ‖y.1.2‖ ≤ light i
  ell {t} : t ∈ Ico l.start l.stop → G y.1 t = y.1.2 t ∧ cushion i ^ 2 • 1 ≤ G y.1 t
  tiny : ‖y.2‖ ≤ soft i
  quiet : ‖y.2.gusts‖ ≤ still i
  wet : ‖x.2.1‖ ≤ drop i

/-- Safety allowances at a grade. -/
structure CrossFare (k i : ℕ) : Prop where
  target : 4 * driftFactor k * (still i + 2 * (8 * (PhysicalCascade.high 900 i)⁻¹)) ≤ blurWidth i
  trim : Trim.factor k * 2 ≤ PhysicalCascade.high 900 i
  fee : overhead k ≤ PhysicalCascade.high 900 i

/-- Physical crossing certificate for a single wire. -/
structure Ticket (l : Leg) (r : PacketTravel.Pod) (x : Pond i) (w : Wire) : Prop where
  ready : ReadyToGo l r x (throttle l r x)
  drive : w = (throttle l r x).1
  cleared : Cleared l i w
  allowance {k} : k ≤ high → CrossFare k i
  cloak {u} (h : ‖u‖ ≤ radius (lands l) i + 1) : cloak i u = 1
  trimmed (z) (hz : ‖z‖ ≤ PhysicalCascade.high 929.35 i) :
    let path := shoot l i w z
    ‖path‖ ≤ cutPrice i ∧ ∃ d, Evolution l i w path d

end Raw

class Crossing [Width] [MemoryGeometry.Roster] [PacketTravel.Direct] [PacketTravel.Reservation]
    [Express] [Fleet] [Gimbal] : Prop where
  tickets {l a a₀} : Gate l a → Represents a₀ a →
    Ev i, ∀ j, Raw.Ticket l ((Atlas.late l).pod i j) (Raw.pond (a₀ i) j)
      (Raw.drive l i j (a₀ i))

/-!
## Drive to ticket

Apply the parabolic estimates. With the gate activated, the motor
coefficients are small and sufficiently elliptic, so prime for the
pedal stage. Moreover we get the ticket for physical crossing through
trimmed trajectories.
-/

namespace Raw
open Decay

open ReadyToGo

abbrev depth := PhysicalCascade.vpow 0.02

variable {l : Leg} {i : ℕ}

namespace ReadyToGo

variable {r : PacketTravel.Pod} {x : Pond i} {y} (h : ReadyToGo l r x y)
include h

lemma power_le {t} (ht : t ∈ Ico l.start l.stop) : |(dial x t).power| ≤ 8 := by
  let d := dial x t
  have ⟨a, b⟩ := max_le_iff.mp (h.at_raw.2 t ht)
  have m : FrameRegistration.Raw.Safe d.pose.2.1 := FrameRegistration.Raw.length_bounds
    (FrameRegistration.Raw.mem_goodSim.mpr (max_le_iff.mp b).1)
  have g : FrameRegistration.Raw.Safe d.α := FrameRegistration.Raw.near_one (by
    rw [Dial.α, add_sub_cancel_left]
    change |d.fog.1 - 0| ≤ _ at a
    rwa [sub_zero] at a)
  change |d.α / d.pose.2.1 ^ 2| ≤ _
  rw [abs_of_pos (div_pos g.pos (pow_pos m.pos _)), div_eq_mul_inv, ← inv_pow]
  exact (mul_le_mul g.2 (pow_le_pow_left₀ (inv_nonneg.mpr m.pos.le) m.inv_le _)
    (sq_nonneg _) zero_le_two).trans (by norm_num)

lemma bounds {t} (ht : t ∈ Ico l.start l.stop) {k} (hk : k ≤ high) {c}
    (hn : mass k (dial x t).near ≤ c) :
    mass k (y.1.1 t) ≤ soft i + 8 * c ∧
    mass k (Sm.swing (y.1.1 t)) ≤ still i + 2 * (8 * c) := by
  have b := mass_factor _ k (h.power_le ht) hn
  rw [Rotor.blend h.fuel ht, map_add Sm.swing]
  constructor
  · exact mass_add
      (((y.2 t).norm_atOrder_mono hk).trans ((y.2.norm_apply_le _).trans h.tiny)) b
  · exact mass_add
      (((y.2.gusts t).norm_atOrder_mono hk).trans ((y.2.gusts.norm_apply_le _).trans h.quiet))
      ((Sm.swing_norm (((dial x t).power • (dial x t).near).atOrder k)).trans
        (mul_le_mul_of_nonneg_left b zero_le_two))

end ReadyToGo

namespace Ticket

variable {r : PacketTravel.Pod} {x : Pond i} {w} (h : Ticket l r x w)
include h

lemma drift {t} (ht : t ∈ Ico l.start l.stop) (u) :
    w.1 t u = (dial x t).full (podData r t) u := by
  rw [h.drive]
  exact h.ready.fuel.drift ht u

lemma diffusion {t} (ht : t ∈ Ico l.start l.stop) :
    G w t = (dial x t).diffusivity (podData r t) := by
  rw [h.drive, (h.ready.ell ht).1, h.ready.fuel.diffusion ht]

/-- On a prefix with light near field at a high grade, pay that grade
for the path at the cut point. On the full leg, pay it everywhere. -/
lemma preload {k} (hk : k ≤ high) {t} (ht : t ∈ Icc l.start l.stop)
    (hw : ∀ s ∈ Ico l.start t, mass k (dial x s).near ≤ (PhysicalCascade.high 900 i)⁻¹) :
    Ready k l.start t (blurWidth i) w ∧
    ∀ u, (u = t ∨ t = l.stop) →
      ∀ z, mass k (shoot l i w z u) ≤ PhysicalCascade.high 900 i * mass k z.toSm := by
  have rd : Ready k l.start t (blurWidth i) w := by
    refine (h.cleared.ok.first ht).ready (h.allowance hk).target fun s hs => ?_
    rw [h.drive]
    exact (h.ready.bounds ⟨hs.1, hs.2.trans_le ht.2⟩ hk (hw s hs)).2
  refine ⟨rd, fun u hu z => ?_⟩
  have e : flow l.start l.stop w z.toSm u = flow l.start t w z.toSm u := by
    rcases hu with rfl | rfl
    · exact h.cleared.ok.replay (packet z) rd.ok ht le_rfl (fun _ _ => ⟨rfl, rfl⟩)
    · rfl
  rw [h.cleared.at_time, e]
  refine (Trim.op_mass ..).trans ((mul_le_mul_of_nonneg_left ((weight_at ..).trans
    (rd.bound (packet z))) (Trim.factor_pos _).le).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h.allowance hk).trim (mass_nonneg ..)

end Ticket

variable [HarmonicTransfer.FarApart]

/-! ### Through exact motors

There are precise raw tickets for verification — using the *actual*
formula motor on the entire leg. All the estimates are deterministic;
here quantifying over the ready ports follows fixing a large-enough
scale index (in the filter).
-/

lemma brisk (l) : Ev i, ∀ r (x : Pond i) y, ReadyToGo l r x y → Brisk l i y.1 := by
  have b : Ev i, soft i + 8 * drop i ≤ PhysicalCascade.vpow (-0.255) i := by growth
  have c : Ev i, still i + 2 * (8 * drop i) ≤ PhysicalCascade.vpow (-0.505) i := by growth
  have d : Ev i, light i ≤ PhysicalCascade.vpow (-0.255) i := by growth
  filter_upwards [b, c, d] with i u v w
  intro r x y h
  have f (t) : ‖y.1.1 t‖ ≤ PhysicalCascade.vpow (-0.255) i ∧
      ‖Sm.swing (y.1.1 t)‖ ≤ PhysicalCascade.vpow (-0.505) i := by
    by_cases ht : t ∈ Ico l.start l.stop
    · have e := h.bounds ht (show grade ≤ high by decide) ((x.2.1.norm_apply_le t).trans h.wet)
      exact ⟨e.1.trans u, e.2.trans v⟩
    · rw [(h.fuel.off ht).1, map_zero, norm_zero]
      exact ⟨(scalePower_pos ..).le, (scalePower_pos ..).le⟩
  exact ⟨fun _ ht => (h.ell ht).2, max_le ((Breeze.norm_le_iff _).mpr fun _ => (f _).1)
    (h.diff.trans w), fun _ => (f _).2⟩

lemma clear (l) : Ev i, ∀ r (x : Pond i) y, ReadyToGo l r x y → Cleared l i y.1 := by
  filter_upwards [brisk l, brisk_move l] with i b m
  exact fun _ _ _ h => m _ (b _ _ _ h) _ (by rw [sub_self, norm_zero]; exact (scalePower_pos ..).le)

lemma safe (l) : Ev i, ∀ r (x : Pond i) y, ReadyToGo l r x y →
    Safe 2 (fogCost * depth i) l.start l.stop (blurWidth i) y.1 := by
  have d : Ev i, charge (relief 2 / blurWidth i) (fogCost * depth i)
      (light i) (reserve i) (hush i) ≤ 1/4 := by
    unfold charge
    growth
  filter_upwards [d, clear l] with i c ok
  intro r x y h
  have g := ok _ _ _ h
  exact ⟨_, _, _, c, fun t _ =>
    ⟨(norm_G_le ..).trans h.diff,
      ((y.1.1 t).norm_apply_le 0).trans
        ((y.1.1.norm_apply_le t).trans ((le_max_left ..).trans g.bound)),
      (mass_mono _ (show 2 ≤ grade by decide)).trans (g.hush t)⟩⟩

lemma allowance : Ev i, ∀ k ≤ high, CrossFare k i := by
  refine (finite_Iic _).eventually_all.mpr fun k _ => ?_
  have b : Ev i, 4 * driftFactor k * (still i + 2 * (8 * (PhysicalCascade.high 900 i)⁻¹)) ≤
      blurWidth i := by growth
  have d : Ev i, Trim.factor k * 2 ≤ PhysicalCascade.high 900 i := by growth
  have c : Ev i, overhead k ≤ PhysicalCascade.high 900 i := by growth
  filter_upwards [b, d, c] with i q u w using ⟨q, u, w⟩

abbrev bottom := PhysicalCascade.high 929.35

lemma ice (c : ℝ) : Ev i,
    c * (Real.exp (-depth i) * (2 * bottom i)) ≤ PhysicalCascade.chilly 0.01 i := by
  filter_upwards [eventually_funded, holds_le_scalePower (p.S_pos 9000) |c|] with i hi hc
  bank [hc]

theorem tickets (l) : Ev i, ∀ r (x : Pond i),
    let y := throttle l r x
    ReadyToGo l r x y → Ticket l r x y.1 := by
  have c : Ev i, radius (lands l) i + 1 ≤ cloakScale i := by
    cases l <;> simp only [radius, Dock.power] <;> growth
  have d : Ev i, reserve i ≤ 1 := by growth
  have b : Ev i, Trim.factor grade * (2 * bottom i) ≤ cutPrice i := by growth
  have v : Ev i, Trim.factor 0 * (200 * reserve i * (2 * bottom i)) ≤ cutPrice i := by growth
  filter_upwards [c, d, b, v, clear l, safe l, allowance,
    ice (Trim.factor 2), ice (Trim.factor 0 * 200)]
    with i clo one price speed ok hs pre e f
  intro r x y h
  have g := ok _ _ _ h
  have w := g.bound.trans one
  refine ⟨h, rfl, g, fun hk => pre _ hk, fun hu => cloak_eq_one (hu.trans clo), fun z hz => ?_⟩
  have p := mul_le_mul_of_nonneg_left hz zero_le_two
  refine ⟨(g.price z).trans ((mul_le_mul_of_nonneg_left p (Trim.factor_pos _).le).trans price),
    _, (g.moves z).eval, fun t ht u => ⟨?_, ?_⟩⟩
  · exact (((g.d z t).atOrder 0).norm_apply_le _).trans
      ((g.speed z (show 0 ≤ 2 by decide) t).trans
        ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left p
          (mul_nonneg (by norm_num) (scalePower_pos ..).le)) (Trim.factor_pos _).le).trans speed))
  · rw [g.at_time]
    rcases lt_or_ge ‖u‖ (radius (lands l) i / 2) with hu|hu
    · exact .inl ⟨by linarith only [g.wide, hu], warm _ hu ..⟩
    rw [mul_assoc] at f
    exact .inr (cold _ g.ok w (packet z) (g.away z) (scalePower_pos ..).le (hs _ _ _ h)
      ((mass_mono _ (show 2 ≤ grade by decide)).trans hz) e f ⟨ht.1, ht.2.le⟩ hu)

end Raw

namespace Rotor.Turns

variable [Width] [MemoryGeometry.Roster] [HarmonicTransfer.FarApart] {l : Leg} {a : Atlas l}
variable (h : Turns a) {x} (d : Open a x)
include h d

lemma ready {X} (hx : Represents X x) {j : PortAt l} {J} (hj : Represents J j) :
    Ev i,
      let r := a.pod i (J i)
      let p := Raw.pond (X i) (J i)
      Raw.ReadyToGo l r p (Raw.throttle l r p) := by
  have rx := soak_represents hx hj
  have tiny := d.dry j
  have wet : ‖(soak j 1 x).2.1‖ < Real.exp (Expo.visc * -1) :=
    (norm_cget_le ..).trans_lt (((le_max_left ..).trans d.door.water).trans_lt (by trop))
  have r := (h.rep hj d.door rx).snd
  filter_upwards [h.prices J, (d.door.ok j).at_raw rx,
    r.eventually_lt (tiny.1.trans_lt (show _ < Real.exp (Expo.visc * -0.258) by trop)),
    growth_iff_le_scalePower.mp (tiny.osc r) (Expo.visc * -0.508) (Real.exp_lt_exp.mp (by trop)),
    rx.snd.fst.eventually_lt wet] with i p u v c w
  exact ⟨u, p.runs u, (p.viscosity u).1, (fun ht => (p.viscosity u).2 _ ht), v.le, c, w.le⟩

lemma brisk (j) : ∃ w, Represents w ((motor a j).out x) ∧ (Ev i, Raw.Brisk l i (w i)) := by
  obtain ⟨_, hx⟩ := exists_represents x
  obtain ⟨_, hj⟩ := exists_represents j
  refine ⟨_, h.motor_represents d.door hx hj, ?_⟩
  filter_upwards [Raw.brisk l, h.ready d hx hj] with i u v using u _ _ _ v

theorem bound (j) : ‖(motor a j).out x‖ ≤ Real.exp (-0.255 * Expo.visc) := by
  obtain ⟨_, r, b⟩ := h.brisk d j
  rw [mul_comm]
  exact r.norm_le_exp_iff.mpr (Growth.of_le_scalePower (b.mono fun _ v => v.bound))

theorem primed (j) : Primed l ((motor a j).out x) :=
  let ⟨_, r, b⟩ := h.brisk d j
  Primed.of_brisk r b

theorem tickets {X} (hx : Represents X x) :
    Ev i, ∀ j, Raw.Ticket l (a.pod i j) (Raw.pond (X i) j) (raw a i j (X i)) := by
  refine holds_all_dep.mpr fun J => ?_
  filter_upwards [Raw.tickets l, h.ready d hx (Ultra.represents_mk J)] with i u v using u _ _ v

end Rotor.Turns

/-! ## Assembling arrays of lanes -/

namespace Rotor
open Budget MemoryGeometry

section Gather
omit p
variable {A : VS} {ι E : RepresentativeSequence Type} [∀ i, Fintype (ι i)]
  [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]

def gather (P : A.X → Prop) (f : Ultra ι → A ⇝ VS.of (DCol E)) :
    A ⇝ VS.of (ColArray ι E) where
  Ok := P
  out x := ColArray.ofFn fun j => (f j).out x
  push x v := ColArray.ofFn fun j => (f j).push x v

/-- Nearly internal family of runs, on a domain that may be bigger than
the stage domain (here, allowing arbitrary passengers). -/
def Series (f : Ultra ι → A ⇝ VS.of (DCol E)) (D : Set A.X) : Prop :=
  NearlyInternalOn (fun p : Dot A.X × Ultra ι => (f p.2).run p.1) {p | p.1.val ∈ D}

namespace Series

variable [∀ i, Nonempty (ι i)] {f : Ultra ι → A ⇝ VS.of (DCol E)} {D} (h : Series f D)
  (P : A.X → Prop)
include h

lemma ni : NearlyInternalOn (gather P f).out D :=
  ColArray.niOn_ofFn
    ((h.comp ((NearlyInternalOn.id.fst.prod NearlyInternalOn.id.fst).prod NearlyInternalOn.id.snd)
    (fun _ g => g.1)).fst)

lemma read {x : Dot A.X} (d : x.val ∈ D) (j) :
    dget ((gather P f).run x) j = (f j).run x :=
  dget_tile (h.comp ((NearlyInternalOn.const x).prod NearlyInternalOn.id) (fun _ _ => d)) j

lemma lookup {x} (d : x ∈ D) (j) : cget ((gather P f).out x) j = (f j).out x :=
  congrArg Prod.fst (h.read P (x := (x, 0)) d j)

lemma vary {x} (d : x ∈ D) (v j) :
    cget ((gather P f).push x v) j = (f j).push x v :=
  congrArg Prod.snd (h.read P (x := (x, v)) d j)

lemma reg {L} (hb : 1 ≤ L) (hr : ∀ j, (f j).Reg L)
    (hd : ∀ x, P x → x ∈ D) (ok : ∀ {x}, P x → ∀ j, (f j).Ok x)
    (safe : ∀ {x y}, P x → ‖y - x‖ ≤ L⁻¹ → P y) :
    (gather P f).Reg L where
  one := hb
  ni := (h.ni P).mono hd
  safe := safe
  slope {x} u := by
    have d := hd _ u
    apply Arrow.exists_clm _ _ (zero_le_one.trans hb)
    · exact fun v w => ColArray.ext fun j => by
        rw [cget_add, h.vary P d, h.vary P d, h.vary P d, (hr j).push (ok u j), map_add]
    · exact fun c v => ColArray.ext fun j => by
        rw [cget_smul, h.vary P d, h.vary P d, (hr j).push (ok u j), map_smul]
    · exact fun v => ColArray.norm_le_iff.mpr fun j => by
        rw [h.vary P d]
        exact (hr j).norm_push (ok u j) v
  taylor u e := by
    refine ColArray.norm_le_iff.mpr fun j => ?_
    have d := hd _ u
    rw [cget_sub, cget_sub, h.lookup P d, h.lookup P (hd _ (safe u e)), h.vary P d]
    exact (hr j).taylor (ok u j) e

end Series

end Gather

/-! ## Paths -/

variable [Width] {l : Leg} {k : Crew}

/-- Arbitrary port choice also for unused batches. -/
def rail (l k) : Ultra (Idx k) → PortAt l :=
  if h : rides l k then uport h else fun _ => Classical.ofNonempty

section
omit [Scale] p

lemma rail_board (h : rides l k) : rail l k = uport h := dite_eq_left h

lemma rail_ni (l k) : NearlyInternal (rail l k) := by
  unfold rail
  split
  · exact Ultra.ni_map _
  · exact NearlyInternalOn.const _

end

variable [Roster]

def seat (a : Atlas l) (k : Crew) (j : Ultra (Idx k)) :
    Load l k ⇝ VS.of (Stream l) :=
  (pedal l).comp <| ((motor a (rail l k j)).comp .fst).prod
    ((Arrow.lin (A := Batch (embarks l) k)
      (B := VS.of (Parcel (embarks l))) fun z => cget z j).comp .snd)

abbrev full (a : Atlas l) (k) (x : (Load l k).X) : Prop :=
  Open a x.1 ∧ ‖x.2‖ ≤ cap

def path (a : Atlas l) (k) : Load l k ⇝ Track l k :=
  gather (full a k) (seat a k)

abbrev pathFee := fee 929.345

namespace Turns

variable [HarmonicTransfer.FarApart] {a : Atlas l} (h : Turns a)
include h

attribute [local irreducible] motor in
theorem series (k) : Series (seat a k) {x | Open a x.1} := by
  let D := {p : Dot (Load l k).X × Ultra (Idx k) | Open a p.1.val.1}
  have nd : NearlyInternalOn (fun p => (motor a (rail l k p.2)).run p.1.l) D :=
    h.ni_run.comp ((NearlyInternalOn.id.fst.fst.fst.prod NearlyInternalOn.id.fst.snd.fst).prod
      ((rail_ni l k).comp NearlyInternalOn.id.snd (mapsTo_univ ..))) (fun _ u => u)
  obtain ⟨m, hm⟩ := nd
  refine ⟨fun i p => Raw.shot l i (m i p) (p.1.1.2 p.2, p.1.2.2 p.2),
    fun _ p d r => ?_⟩
  exact Pedal.stamp ((motor a (rail l k p.2)).run p.1.l) (dget p.1.r p.2)
    (h.primed d _) (hm d r) ((r.1.1.2.cget r.2).prod (r.1.2.2.cget r.2))

open Arrow in
lemma seat_reg (k j) : (seat a k j).Reg pathFee :=
  ((Pedal.reg _).comp (((h.reg _).comp reg_fst).prod
    (((lin_get j).reg.comp reg_snd).mono (by trop)))).mono (by trop)

theorem path_reg (k) : (path a k).Reg pathFee := by
  apply (h.series k).reg _ (by trop) (h.seat_reg k) (fun _ u => u.1)
  · exact fun u j => ⟨⟨⟨trivial, u.1⟩, trivial, trivial⟩, h.primed u.1 _,
      (norm_cget_le _ j).trans u.2⟩
  · intro x y hx d
    obtain ⟨b, c⟩ := max_le_iff.mp d
    exact ⟨h.safe hx.1 (b.trans (by trop)), um_transfer hx.2 c (by trop)⟩

theorem path_out {x : (Load l k).X} (hx : Open a x.1) (j) :
    cget ((path a k).out x) j =
      (pedal l).out ((motor a (rail l k j)).out x.1, cget x.2 j) :=
  (h.series k).lookup _ hx j

theorem path_push {x : (Load l k).X} (hx : Open a x.1) (v j) :
    cget ((path a k).push x v) j =
      let m := motor a (rail l k j)
      (pedal l).push (m.out x.1, cget x.2 j) (m.push x.1 v.1, cget v.2 j) :=
  (h.series k).vary _ hx v j

theorem path_run (x : Dot (Load l k).X) (hx : Open a x.l.val) (j) :
    dget ((path a k).run x) j =
      (pedal l).run ⦗(motor a (rail l k j)).run x.l, dget x.r j⦘ :=
  (h.series k).read _ hx j

theorem path_stamp (r : rides l k) (x : Dot (Load l k).X) (hx : Open a x.l.val) (j) :
    Stamp l ((motor a (uport r j)).run x.l) (dget x.r j) (dget ((path a k).run x) j) := by
  rw [← rail_board r, h.path_run _ hx]
  exact Pedal.stamp _ _ (h.primed hx _)

theorem path_le {x : (Load l k).X} (hx : Open a x.1) : ‖(path a k).out x‖ ≤ ‖x.2‖ := by
  refine ColArray.norm_le_iff.mpr fun j => ?_
  rw [h.path_out hx]
  exact (Pedal.price (h.primed hx _) _).trans (norm_cget_le ..)

end Turns

def rig (a : Atlas l) : Rig l where
  drive := motor a
  track := path a
  rawDrive := raw a

theorem Turns.path_represents [HarmonicTransfer.FarApart] {a : Atlas l} (h : Turns a)
    (r : rides l k) {x₀ x} (hx : Represents x₀ x) (d : Open a x.1) :
    Represents (fun i => Raw.tracks (rig a) r i (x₀ i)) ((path a k).out x) := by
  refine ColArray.represents_iff.mpr fun j => ?_
  rw [h.path_out d, rail_board r]
  have hj := Ultra.represents_mk j
  exact Pedal.shots (h.primed d _)
    (h.motor_represents d.door hx.1 (Ultra.represents_map _ hj)) (hx.2.cget hj)

/-! ## Landing -/

section
omit [Roster]

abbrev rawPost (l k i) (x : (Track l k).raw i) : (Batch (lands l) k).raw i :=
  fun j => (x j).pkt l.stop

def postAll (l k) : (Track l k).X →L[𝓡] (Batch (lands l) k).X :=
  cLin _ _ (rawPost l k)

lemma post_tracks (l k) : LinDesc (postAll l k) (rawPost l k) :=
  .contract (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j =>
      (Breeze.norm_apply_le ..).trans (norm_le_pi_norm _ j))

lemma post_get (x : (Track l k).X) (j) : cget (postAll l k x) j = Pedal.post l (cget x j) := by
  obtain ⟨_, rx⟩ := exists_represents x
  obtain ⟨_, rj⟩ := exists_represents j
  exact (((post_tracks l k).rep rx).cget rj).eq (PktStream.trace_represents (rx.cget rj)
    (show Represents (fun _ => l.stop) (Hyper.std l.stop) from rfl))

end

def trip (a : Atlas l) (k) : Load l k ⇝ Batch (lands l) k :=
  { (Arrow.smul cap).comp <| ((collect l).comp .fst).prod
      ((Arrow.clm (postAll l k)).comp (path a k)) with
    Ok := full a k }

def book (a : Atlas l) : Method l where
  gate := Open a
  ride := trip a

variable {a : Atlas l}

lemma trip_out (a : Atlas l) {k} (x : (Load l k).X) :
    (trip a k).out x = (collect l).out x.1 • postAll l k ((path a k).out x) := rfl

lemma trip_push (a : Atlas l) {k} (x : (Load l k).X) (v) :
    (trip a k).push x v =
      (collect l).push x.1 v.1 • postAll l k ((path a k).out x) +
      (collect l).out x.1 • postAll l k ((path a k).push x v) := rfl

lemma trip_lands (a : Atlas l) {k} (x : Dot (Load l k).X) (j) :
    dget ((trip a k).run x) j = dscale (gain x.l) (finish (dget ((path a k).run x) j)) := by
  simp only [dget, Arrow.run, Dot.val, Dot.vel, trip_out, trip_push, cget_smul, cget_add]
  rw [post_get, post_get]
  exact Prod.ext rfl (add_comm ..)

namespace Turns
variable [HarmonicTransfer.FarApart] (h : Turns a)
include h

open Arrow in
lemma trip_reg (k) : (trip a k).Reg (fee 929.35) := by
  have c : (collect l).Reg 1 := collect_reg l
  have p := post_tracks l k
  have g := (reg_clm _ le_rfl p.ni p.norm).comp (h.path_reg k)
  have m : 1 ≤ cap := by trop
  refine reg_congr (((reg_smul m).comp (((c.comp reg_fst).mono (by trop)).prod g)).mono (by trop))
    ?_ rfl rfl
  exact fun x => ⟨fun u => ⟨⟨⟨trivial, trivial⟩, u, trivial⟩, max_le (u.1.door.gain.trans m)
    ((p.bound _).trans ((h.path_le u.1).trans u.2))⟩, fun v => v.1.2.1⟩

lemma trip_represents (r : rides l k) {x₀ x} (hx : Represents x₀ x) (d : Open a x.1) :
    Represents (fun i => Raw.landsAt (rig a) r i (x₀ i)) ((trip a k).out x) := by
  rw [trip_out]
  exact (forecast_represents hx.1.1).2.2.1.smul ((post_tracks ..).rep (h.path_represents r hx d))

theorem law : Rig.Law (book a) (rig a) where
  warm u := u.door.warm
  water u := u.door.water
  refill u _ := h.refill u
  drive_ni := h.ni_run
  drive_reg := h.reg
  drive_ok _ _ := Iff.rfl
  track_reg k := (h.path_reg k).mono (by trop)
  track_ok _ _ := Iff.rfl
  cap _ _ u _ := h.path_le u
  stamp := h.path_stamp
  lands x := trip_lands a x
  track_represents := h.path_represents
  ride_represents := h.trip_represents

end Turns

theorem Turns.trip_tie [HarmonicTransfer.FarApart] {a : Atlas .issue} (h : Turns a) {x y}
    (hx : Open a x) (hy : Open a y) (t : Tie x y) (k z) :
    (trip a k).out (x, z) = (trip a k).out (y, z) ∧
      (path a k).out (x, z) = (path a k).out (y, z) := by
  have r : (path a k).out (x, z) = (path a k).out (y, z) := by
    refine ColArray.ext fun j => ?_
    rw [h.path_out hx, h.path_out hy, h.tie hx.door hy.door t]
  exact ⟨by rw [trip_out, trip_out, r]; rfl, r⟩

/-! ## Through action on a single passenger -/

variable [HarmonicTransfer.FarApart]

section
omit [Width] [Roster]
open Pedal

lemma action {w : Dot Motor} (h : Primed l w.val)
    {c : Dot 𝓡} (hc : ‖c.val‖ ≤ 1) (h' : ‖c.val - 1‖ ≤ margin) :
    ∃ a, (∀ z, dscale c (finish ((pedal l).run ⦗w, z⦘)) = a.run z) ∧ ThroughPrice l a := by
  obtain ⟨b, e⟩ := linear h w.vel
  let a := b.chain (Action.scale c (post l).toLinearMap)
  have run (z) : dscale c (finish ((pedal l).run ⦗w, z⦘)) = a.run z := by
    rw [e, Action.chain_run]; rfl
  have sf z : c.val • post l ((pedal l).out (w.val, z)) = (a z).val :=
    congrArg Prod.fst (run (z, 0))
  have bound z : ‖post l ((pedal l).out (w.val, z))‖ ≤ ‖z‖ :=
    ((PktStream.tracks_trace _).bound _).trans (Pedal.price h z)
  refine ⟨a, run, ?_, ?_, ?_⟩
  · intro z; rw [← sf]; exact um_smul_left hc (bound z)
  · intro z; rw [← sf, map_smul]; exact um_smul_left hc (low h z)
  · intro z
    let z' := Pkt.view 2 (post l ((pedal l).out (w.val, z)))
    have e : c.val • z' - z' = (c.val - 1) • z' := by rw [sub_smul, one_smul]
    rw [← sf, map_smul, ← sub_add_sub_cancel _ z', e]
    refine um_add ?_ (Pedal.close h z)
    rw [norm_smul]
    exact mul_le_mul (h'.trans (by trop)) ((Pkt.view_le _ _).trans (bound z))
      (norm_nonneg _) (Real.exp_pos _).le

end

namespace Turns
variable (h : Turns a)
include h

lemma exit {x : (Load l k).X} (hx : Open a x.1) (j) :
    cget ((trip a k).out x) j =
      (collect l).out x.1 • Pedal.post l ((pedal l).out
        ((motor a (rail l k j)).out x.1, cget x.2 j)) := by
  rw [trip_out, cget_smul, post_get, h.path_out hx]

theorem fare : Fare (book a) := by
  refine ⟨h.trip_reg, fun _ _ => Iff.rfl, ?_⟩
  intro x hx k
  change Open a x.val at hx
  constructor
  intro j
  obtain ⟨f, s, t⟩ := action (c := gain x) (w := (motor a (rail l k j)).run x)
    (h.primed hx _) hx.door.gain hx.door.rate
  refine ⟨f, fun z => ?_, t⟩
  change dget ((trip a k).run ⦗x, z⦘) j = _
  rw [trip_lands, h.path_run ⦗x, z⦘ hx]
  exact s _

/-! ## Quotes given only through-drive costs -/

theorem fresh {x y} (hx : Open a x) (hy : Open a y) (cx : (collect l).out x = 1)
    (cy : (collect l).out y = 1) {ε} (he : 0 ≤ ε)
    (hd : ∀ j, ‖(motor a j).out x - (motor a j).out y‖ ≤ Real.exp (0.7 * Expo.visc) * ε)
    {z} (hz : ‖z‖ ≤ cap) (z') :
    ‖Pkt.viewAll 0 ((trip a k).out (x, z) - (trip a k).out (y, z'))‖ ≤
      max (renewalFee * ε) ‖Pkt.viewAll 0 (z - z')‖ := by
  rw [← sub_add_sub_cancel _ ((trip a k).out (y, z)), map_add]
  refine um_add' ?_ (h.fare.difference hy z z')
  refine ColArray.norm_le_iff.mpr fun j => ?_
  rw [Pkt.cget_viewAll, cget_sub, map_sub, h.exit hx, h.exit hy, cx, cy, one_smul, one_smul]
  exact (Pedal.renew (h.primed hx _) (h.primed hy _) _).trans
    ((mul_le_mul (hd _) ((norm_cget_le ..).trans hz) (norm_nonneg _) (by positivity)).trans
      (by rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right (by trop) he))

lemma sharp {x v : (Load l k).X} (hx : Open a x.1) (hz : ‖x.2‖ ≤ cap)
    (hc : ‖(collect l).push x.1 v.1‖ ≤ q)
    (hd : ∀ j, let w := (motor a j).push x.1 v.1
               ‖w.1‖ ≤ q ^ 500 / Real.exp PacketTravel.pitchExp ∧ ‖w.2‖ ≤ 1) :
    ‖(trip a k).push x v‖ ≤ max sharpFee ‖v.2‖ := by
  rw [trip_push]
  have b := ((post_tracks ..).bound _).trans ((h.path_le (x := x) hx).trans hz)
  refine um_add (le_max_of_le_left ?_)
    (um_smul_left hx.door.gain (((post_tracks ..).bound _).trans ?_))
  · rw [norm_smul]
    exact (mul_le_mul hc b (norm_nonneg _) (Real.exp_pos _).le).trans (by trop)
  · refine ColArray.norm_le_iff.mpr fun j => ?_
    rw [h.path_push hx]
    refine (Pedal.slope (h.primed hx _) ..).trans (max_le
      (le_max_of_le_right (norm_cget_le ..)) (le_max_of_le_left ?_))
    obtain ⟨m, n⟩ := hd (rail l k j)
    trop [m, n, (norm_cget_le x.2 j).trans hz]

end Turns
end Rotor

end StableCascade.CascadeTransport

end

end OAI.MathematicalPhysics.NavierStokes
