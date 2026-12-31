module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CascadeTransport.Signature
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PacketTravel.Cradle
public import OAI.Analysis.VectorCalculus.MatrixIdentities
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Atlas
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.FrameRegistration.Raw.Road
public import OAI.Analysis.Calculus.JetBounds.Special
public import OAI.Analysis.AsymptoticField.Tropical.LargeParameterEstimates
import OAI.Analysis.VectorCalculus.Adjugate


open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Tropical
open OAI.Analysis.Calculus.JetBounds OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

/-!
## Seat of a booking

Each pod (travelling affine chart) supplies a `Ribbon.Ride`.
The seat varies continuously through the leg.
-/

namespace StableCascade

open Set Filter Topology
open scoped FastVector

namespace Ribbon.Seat

/-- Distance between seats measured in the forward map. -/
instance : MetricSpace Seat :=
  MetricSpace.induced (fun p : Seat => (p.lin, p.c))
    (fun p q h => ext' p q (Prod.mk.inj h).1 (Prod.mk.inj h).2) inferInstance

theorem isometry_coords : Isometry (fun p : Seat => (p.lin, p.c)) :=
  fun _ _ => rfl

@[fun_prop] theorem continuous_lin : Continuous lin :=
  isometry_coords.continuous.fst

@[fun_prop] theorem continuous_c : Continuous c :=
  isometry_coords.continuous.snd

theorem continuous_of_coords {X : Type*} [TopologicalSpace X] {f : X → Seat}
    (hl : Continuous (fun x => (f x).lin)) (hc : Continuous (fun x => (f x).c)) :
    Continuous f :=
  isometry_coords.isEmbedding.isInducing.continuous_iff.mpr (hl.prodMk hc)

@[fun_prop] theorem continuous_det : Continuous det :=
  differentiable_det.continuous.comp continuous_lin

@[fun_prop] theorem continuous_coeff : Continuous coeff :=
  (continuous_det.inv₀ det_ne).smul continuous_lin

@[fun_prop] theorem continuous_inv : Continuous inv := by
  rw [show inv = _ from funext inv_eq]
  exact continuous_iff_continuousAt.mpr fun p =>
    ((contDiffAt_inverse (k := 0) p.det_ne).continuousAt).comp continuous_lin.continuousAt

lemma push_sum (s : Seat) {ι : Type*} [Fintype ι] (w : ι → Wind) :
    s.push (∑ j, w j) = ∑ j, s.push (w j) :=
  map_sum (show Wind →ₗ[ℝ] Wind from ⟨⟨s.push, s.push_add⟩, fun a g => s.push_smul g a⟩) w _

end Ribbon.Seat

open Ribbon
namespace PacketTravel.Pod

/-- Moving coordinates from a booking. -/
def ride (p : Pod) (t : ℝ) : Ride where
  A := if h : (p.arm t).det ≠ 0 then (mat_isInvertible.mpr h).choose else .refl ..
  c := p.center t
  A' := p.speed t
  c' := p.velocity t

def seat (p : Pod) (t : ℝ) : Seat := (p.ride t).toSeat

namespace Sound

variable {p : Pod} {x : MemoryGeometry.Root} {l : Leg}

theorem seat_lin (h : p.Sound x l) {t} (ht : t ∈ Icc l.start l.stop) :
    (p.seat t).lin = p.arm t := by
  simp only [seat, ride, Seat.lin, dite_eq_left (h.det_pos t ht).ne']
  exact (mat_isInvertible.mpr (h.det_pos t ht).ne').choose_spec

theorem place (h : p.Sound x l) {t} (ht : t ∈ Icc l.start l.stop) (u : R3) :
    (p.seat t).place u = p.arm t u + p.center t := by rw [Seat.place, h.seat_lin ht]; rfl

theorem moves (h : p.Sound x l) : Ride.Moves p.ride (Icc l.start l.stop) where
  c := ⟨h.center_cont.continuousOn, fun _ _ => (h.center_deriv _).mono inter_subset_right⟩
  lin := by
    refine ⟨h.arm_cont.continuousOn.congr (fun _ ht => h.seat_lin ht), fun t ht => ?_⟩
    exact ((h.arm_deriv t).mono inter_subset_right).congr
      (fun _ hs => h.seat_lin hs.1) (h.seat_lin ht)

theorem continuousOn (h : p.Sound x l) : ContinuousOn p.seat (Icc l.start l.stop) :=
  continuousOn_iff_continuous_domRestrict.mpr <| Seat.continuous_of_coords
    (continuousOn_iff_continuous_domRestrict.mp h.moves.lin.cont)
    (continuousOn_iff_continuous_domRestrict.mp h.moves.c.cont)

end Sound
end PacketTravel.Pod

namespace MemoryGeometry.Root

/-- Coefficient for a packet pushforward at unit visibility. -/
abbrev flux (x : Root) := x.Em ^ (-3.05 : ℝ) * x.h x.Em ^ 3

end MemoryGeometry.Root
end StableCascade

/-! ## Exact deliveries -/

namespace StableCascade.CascadeTransport

open Analysis.AsymptoticField MemoryGeometry RegularStages CapsuleExposure PacketTravel Ribbon Set
open scoped FastVector

namespace Raw

variable [Scale] [Params] [Width]

/-- Emitting tracks at an instant, with any finite grade. -/
abbrev tracksAt {l k i} (m : ℕ) (w : (Track l k).raw i) (t : ℝ) (j : Idx k i) : Sm m :=
  (w j t).atOrder m

/-- Local deliveries at an instant, with any finite grade. -/
abbrev nearAt {p i} (m : ℕ) (w : (Near p).raw i) (t : ℝ) (j : Cell p i) : Sm m :=
  (w j t).atOrder m

abbrev Snip (i : ℕ) :=
  Sol 1000200 (AmbientField.P i) ×
  SolG (AmbientField.radiusLow i) (AmbientField.P i) ×
    SolG (AmbientField.radiusHigh i) (AmbientField.P i)

abbrev Take (i : ℕ) :=
  SmTime 1000200 (AmbientField.P i) × AmbientField.Raw.Wall i

abbrev harvestAt {i} (h : Take i) (t : ℝ) : Snip i :=
  (h.1 t, h.2.1 t, h.2.2 t)

/-- Smaller than the lab's working region. -/
abbrev core (i : ℕ) := tripWidth i ^ (0.4 : ℝ)

def shade (i : ℕ) : R3 → ℝ :=
  cutBall 0 (core i) (tripWidth i ^ (0.45 : ℝ))

variable {l : Leg} {k : Crew} {i : ℕ}

variable [Roster] [PacketTravel.Direct] [Reservation]

/-- The unposed seats of a leg. -/
abbrev unposed (l i) (t : ℝ) (j : Cell (route l) i) : Seat :=
  ((Atlas.late l).pod i j).seat t

abbrev posed (l i) (t : ℝ) (F : Frame) (j : Cell (route l) i) : Seat :=
  (unposed l i t j).trans F.seat

/-- Packet vorticity emitted by a crew according to a map of seats. -/
def emit (r : rides l k) (P : Cell (route l) i → Seat) (w : (Track l k).raw i) (t : ℝ) :
    Wind :=
  ∑ j, (Root.system i).flux • (P (port r j)).push (w j t)

/-- Clearance from emitting packets. The query too should be in our cabin. -/
def Gap (r : rides l k) (P : Cell (route l) i → Seat) (d : ℝ) (y : R3) : Prop :=
  ‖y‖ ≤ (Root.system i).e 218.5 ∧
    ∀ j u, ‖u‖ ≤ radius (lands l) i → d ≤ ‖y - (P (port r j)).place u‖

abbrev lowGap (i) := ((Root.system i).e 212)⁻¹
abbrev highGap (i) := ((Root.system i).big 497)⁻¹

abbrev wetFee (i) := (Root.system i).high 900

/-- Requisite to read proxies. -/
abbrev tame (p : Vapor ℝ) : Prop := ‖p - calm‖ ≤ 1 / 4
abbrev group (p : Vapor ℝ) := FrameRegistration.Raw.frame p.2.1
abbrev mainFrame (p : Vapor ℝ) := FrameRegistration.Raw.frame p.2.2

/-- Conditions for reading the far deliveries: given the indicated
clearance, undoing frame changes and rates one gets b exactly.
For the low copy of the Main return we need the larger clearance. -/
structure Delivery (r : rides l k) (P : Cell (route l) i → Seat) (b : Wind)
    (p : Vapor ℝ) (h : Snip i) : Prop where
  fax {y} : Gap r P (highGap i) y → h.1 y = b y
  low {z} : Gap r P (lowGap i) ((mainFrame p).space z) →
    (mainFrame p).seat.lin (h.2.1 z) = (1 + p.1) • b ((mainFrame p).space z)
  high {z} : Gap r P (highGap i) ((mainFrame p).space z) →
    (mainFrame p).seat.lin (h.2.2 z) = (1 + p.1) • b ((mainFrame p).space z)

namespace Water

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def via (t : ℝ) (x y : E) := x + t • (y - x)

/-- Two estimates along one chord, with fraction `t`, input distance
`d` and price `P`. -/
structure Along (t d P : ℝ) (x y z : E) : Prop where
  lip : ‖y - x‖ ≤ P * d
  defect : ‖z - x - t • (y - x)‖ ≤ P * t * d ^ 2

abbrev Damped (l : Leg) (v : Steam) := ∀ t ∈ l.spin, tame (vapor v t)

end Water

open Water in
/-- Wet emissions on a fixed leg, for one emitting crew. -/
structure Snapshot (l k i)
    (lab : (Track l k).raw i → (Near (route l)).raw i)
    (cast : Steam → (Track l k).raw i → Take i) : Prop where
  shade_one {u} : ‖u‖ ≤ core i → shade i u = 1
  lab_lin : IsLinearMap ℝ lab
  cast_chord {x y} (hx : Damped l x) (hy : Damped l y) {d} (hd : ‖y - x‖ ≤ d)
      {w z} {A} (hA : 1 ≤ A) (hw : ‖w‖ ≤ A) (hz : ‖z - w‖ ≤ d)
      {s} (hs : s ∈ Icc (0 : ℝ) 1) :
    Along s d (wetFee i * A) (cast x w) (cast y z) (cast (via s x y) (via s w z))
  lab_off (w) {t} : t ∉ Ico l.start l.stop → ∀ j, lab w j t = 0
  cast_off (p w) {t} : t ∉ Ico l.start l.stop → harvestAt (cast p w) t = 0
  lab_fee (w t) (n : ℕ) (hn : n ≤ 1000011) :
    ‖nearAt n (lab w) t‖ ≤ wetFee i * ‖tracksAt n w t‖
  lab_formula (r : rides l k) (w) {t} (ht : t ∈ Ico l.start l.stop) (j u) :
    lab w j t u = shade i u •
      (unposed l i t j).turn (biotSavart 0 (emit r (unposed l i t) w t)) u
  cast_formula (r : rides l k) (p w) {t} (ht : t ∈ Ico l.start l.stop)
      (hp : tame (vapor p t)) :
    let P := posed l i t (group (vapor p t))
    Delivery r P (biotSavart 0 (emit r P w t)) (vapor p t) (harvestAt (cast p w) t)
  /-- Oscillation can use just the change in the packets at low order. -/
  osc (D) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ p q w z, ∀ t ∈ Ico l.start l.stop, ∀ s ∈ Ico l.start l.stop,
      ‖tracksAt 1000000 w t‖ ≤ D → ‖tracksAt 1000000 z s‖ ≤ D →
      tame (vapor p t) → tame (vapor q s) →
      dist t s < δ → dist (vapor p t) (vapor q s) < δ →
      dist (tracksAt 0 w t) (tracksAt 0 z s) < δ →
      dist (nearAt 1000000 (lab w) t) (nearAt 1000000 (lab z) s) < ε ∧
      dist (harvestAt (cast p w) t) (harvestAt (cast q z) s) < ε

/-! ## Support, posing and clearance -/

omit [Roster] [PacketTravel.Direct] [Reservation] in
lemma emit_support {r : rides l k} {P} {w : (Track l k).raw i} {t x}
    (hx : x ∈ Function.support (emit r P w t)) :
    ∃ j u, ‖u‖ ≤ radius (lands l) i ∧ (P (port r j)).place u = x := by
  rw [Function.mem_support, emit, Finset.sum_apply] at hx
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  let s := P (port r j)
  have h : w j t (s.home x) ≠ 0 := fun he => hj (by
    rw [Pi.smul_apply, Seat.push, he, map_zero, smul_zero])
  exact ⟨j, _, by simpa using (w j).support_subset t h, Seat.place_home ..⟩

lemma posed_eq (r : rides l k) (w : (Track l k).raw i) (t : ℝ) (F : Frame) :
    emit r (posed l i t F) w t = F.seat.push (emit r (unposed l i t) w t) := by
  rw [emit, emit, Seat.push_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Seat.push_smul, posed, Seat.trans_push]

lemma Snapshot.lab_pose {lab cast} (h : Snapshot l k i lab cast)
    (r : rides l k) (w) {t} (ht : t ∈ Ico l.start l.stop) (j u) (F : Frame) :
    F.l⁻¹ ^ 2 • lab w j t u = shade i u •
      (posed l i t F j).turn (biotSavart 0 (emit r (posed l i t F) w t)) u := by
  rw [h.lab_formula r w ht, posed_eq, posed, Seat.trans_turn,
    F.seat_turn, F.seat_push, F.symm.bs_vort, F.pull_pull_symm,
    Seat.turn_smul, Pi.smul_apply, smul_comm]

/-- The concurrent outbound legs. In physical use their posed cradles have
separation; see e.g. the clearance estimates of Helm. -/
abbrev opposite (l l' : Leg) : Prop :=
  (l = .toMain ∧ l' = .sail) ∨ (l = .sail ∧ l' = .toMain)

end Raw

variable [Scale] [Params] [Width]
variable [Roster] [PacketTravel.Direct] [Reservation] [Wet]

class Wet.SnapLaw : Prop where
  good : Ev i, ∀ l k, Raw.Snapshot l k i (Wet.rawLab l k i) (Wet.rawCast l k i)

end StableCascade.CascadeTransport

/-! ## Bounds on cradles -/

namespace StableCascade.CascadeTransport.Raw

open Analysis.AsymptoticField MemoryGeometry CapsuleExposure PacketTravel Ribbon Set
open scoped FastVector

variable [Scale] [p : Params]

variable [sep : Separated p] {i : ℕ}
include sep

lemma radius_core {d : Dock} [Funded i] : radius d i < core i := by
  cases d <;> simp only [radius, Dock.power] <;> bank

lemma core_width [Funded i] : core i < tripWidth i := by bank

lemma radius_width [Funded i] {d : Dock} : radius d i ≤ tripWidth i :=
  (radius_core.trans core_width).le

variable {l : Leg} {q : Pod} (h : q.Sound (Root.system i) l) {t}
    (ht : t ∈ Icc l.start l.stop)
include h ht

-- `Funded` explicit throughout: `bank` asks for it even on
-- bills where no slack ends up spent.
theorem pod_bounds [Funded i] : (q.seat t).Bounds (Root.system i).V where
  lin := by
    rw [h.seat_lin ht]
    bank [h.arm_bound _ ht]
  inv := by
    rw [Seat.inv_eq (q.seat t), h.seat_lin ht]
    bank [h.inv_bound _ ht]
  c := (h.center_bound _ ht).trans (by bank)

theorem pod_radius [Funded i] {u : R3} (hu : ‖u‖ ≤ tripWidth i) :
    ‖q.arm t u‖ ≤ scalePower (-0.5 * Expo.visc) i := by
  refine ((q.arm t).le_opNorm u).trans ?_
  bank [hu, h.arm_bound t ht]

theorem pod_cabin [Funded i] {F : Frame} (hF : F.seat.Bounds 10) {u : R3}
    (hu : ‖u‖ ≤ tripWidth i) :
    ‖((q.seat t).trans F.seat).place u‖ ≤ (Root.system i).e 219 := by
  rw [Seat.trans_place, h.place ht]
  refine (hF.place _).trans ?_
  bank [pod_radius h ht hu, h.center_bound t ht, norm_add_le (q.arm t u) (q.center t)]

end StableCascade.CascadeTransport.Raw

end

end OAI.MathematicalPhysics.NavierStokes
