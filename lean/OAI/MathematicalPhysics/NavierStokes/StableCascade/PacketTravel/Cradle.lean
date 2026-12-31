module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PacketJourneySegments
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PacketTravel.Layout
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Root
public import OAI.Analysis.AsymptoticField.ValuationHistory.HistorySpaces
public import OAI.Analysis.AsymptoticField.Matrix
public import OAI.Analysis.AsymptoticField.VectorRepresentation
public import OAI.Analysis.VectorCalculus.ScopedInstances
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.RegionGeometry
import OAI.Analysis.AsymptoticField.MatrixJet
import OAI.Analysis.AsymptoticField.Tropical.NormRules


open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace StableCascade

open Analysis.AsymptoticField HarmonicTransfer TwoRegionControl Set Metric
open scoped FastVector FastCol Matrix Matrix.Norms.Elementwise

namespace PacketTravel

/-! ## The pods (real cradles) -/

/-- Chart with time derivatives. -/
structure Pod where
  center : ℝ → R3
  arm : ℝ → Mat 3 3
  velocity : ℝ → R3
  speed : ℝ → Mat 3 3

/-- Path conditions for a pod. -/
structure Pod.Runs (p : Pod) : Prop where
  center_cont : Continuous p.center
  arm_cont : Continuous p.arm
  center_cad : IsCad p.center
  arm_cad : IsCad p.arm
  velocity_cad : IsCad p.velocity
  speed_cad : IsCad p.speed
  center_deriv (t) : HasDerivWithinAt p.center (p.velocity t) (Ici t) t
  arm_deriv (t) : HasDerivWithinAt p.arm (p.speed t) (Ici t) t

/-- Real receipts on a pod. -/
structure Pod.Sound (p : Pod) (x : MemoryGeometry.Root) (l : Leg) : Prop extends p.Runs where
  center_bound (t) (ht : t ∈ Icc l.start l.stop) : ‖p.center t‖ ≤ x.spanW (-8)
  velocity_bound (t) (ht : t ∈ Ico l.start l.stop) : ‖p.velocity t‖ ≤ x.big 400
  arm_bound (t) (ht : t ∈ Icc l.start l.stop) : ‖p.arm t‖ ≤ x.Q ^ 4 * x.h x.Em
  speed_bound (t) (ht : t ∈ Ico l.start l.stop) : ‖p.speed t‖ ≤ x.Q ^ 4 * x.h x.Em
  inv_bound (t) (ht : t ∈ Icc l.start l.stop) :
    ‖(p.arm t).inverse‖ ≤ x.Q ^ 4 / x.h x.Em
  det_pos (t) (ht : t ∈ Icc l.start l.stop) : 0 < (p.arm t).det

/-- Entrance to the main chamber. -/
structure Lands (p : Pod) (x : MemoryGeometry.Root) (s : R3) : Prop where
  dep : p.center Leg.toMain.start = x.start none s
  dep_arm : p.arm Leg.toMain.start = x.h x.Em • 1
  endpt : p.center Leg.toMain.stop = s
  endpt_arm : p.arm Leg.toMain.stop = x.h x.Em • 1

/-- Passage of a side cell to the next minus chamber. -/
structure Returns (p : Leg → Pod) (x : MemoryGeometry.Root) (i : Fin 3) (s : R3) : Prop where
  dep : (p .sail).center Leg.sail.start = x.start (some i) s
  dep_arm : (p .sail).arm Leg.sail.start = x.h x.Em • 1
  tie : (p .sail).center Leg.sail.stop = (p .issue).center Leg.issue.start
  tie_arm : (p .sail).arm Leg.sail.stop = (p .issue).arm Leg.issue.start
  issue : (p .issue).center Leg.issue.stop =
    x.n⁻¹ • (p .arrive).center Leg.arrive.start
  issue_arm : (p .issue).arm Leg.issue.stop =
    x.n⁻¹ • (p .arrive).arm Leg.arrive.start
  arrival : (p .arrive).center Leg.arrive.stop = x.finish (some i) s
  arrival_arm : (p .arrive).arm Leg.arrive.stop = (x.n * x.h x.Em) • 1

/-! ## Sharp geometry of a reservation -/

variable [Scale] [p : Params]

/-- Full domain of bookings: a room for the direct trip or
one slab of the side trip. -/
def abroad : House → Set AsymptoticVector3
  | none => closedBall 0 (e 239)
  | some i => slab i

/-- Agreed aperture stretch. -/
abbrev ratio : 𝓡 := cpowN (p.B 1000 * p.S 981)

/-- Expected determinant wrt the $s$ labels at departure. -/
def charge : House → 𝓡
  | none => 1
  | some _ => rSide ^ 3 / ratio

def magnify : Leg → 𝓡
  | .arrive => Nscl
  | _ => 1

/-- Jet price in sharp norm for whole rooms. -/
abbrev toll : ℝ := Real.exp (p.B 390)

abbrev pitchExp : ℝ := -(2 / 3) * Expo.visc + (Expo.memOrd - 2 * Ex.N)

/-- Departure cell length. -/
abbrev pitch : 𝓡 := cpowN pitchExp

def diagonalFare : Fin 3 → 𝓡 :=
  ![rSide * (Nscl ^ 3) ^ 2 * ratio⁻¹, rSide * (Nscl ^ 3)⁻¹, rSide * (Nscl ^ 3)⁻¹]

/-- Departure derivative wrt the labels. -/
def slope : House → AsymptoticMatrix3
  | none => 1
  | some _ => Matrix.diagonal diagonalFare

/-- Linear part of a cradle or its velocity. -/
def cradleBar (h : House) (g : AsymptoticVector3 → AsymptoticVector3)
    (s : AsymptoticVector3) : AsymptoticMatrix3 :=
  pitch • (jacobianWithin univ g s * (slope h)⁻¹)

/-- Positions and velocities on the whole label box. Think:
the logbook for a particular house on a particular leg. -/
structure Logbook where
  pos : Hyper ℝ → AsymptoticVector3 → AsymptoticVector3
  vel : Hyper ℝ → AsymptoticVector3 → AsymptoticVector3

/-- A booking log for one room, plus realization.
(`pod` has a house parameter only as an index hint.) -/
structure Entry extends Logbook where
  pod : ℕ → House → R3 → Pod

/-- Cradle matrix at any site. -/
def Entry.arm (e : Entry) (h : House) (t : Hyper ℝ) (s : AsymptoticVector3) : AsymptoticMatrix3 :=
  cradleBar h (e.pos t) s

/-- Velocity of the arm. This is represented by the derivative
in real time (right derivative), not a derivative in Col at joins. -/
def Entry.speed (e : Entry) (h : House) (t : Hyper ℝ) (s : AsymptoticVector3) : AsymptoticMatrix3 :=
  cradleBar h (e.vel t) s

/-- Reciprocal width for arm jet expenses. -/
abbrev berth : ℝ := Real.exp (p.B 400)

/-- Sharp and realization guarantees for each booking entry. -/
structure Entry.Ok (e : Entry) (l : Leg) (h : House) : Prop where
  extent (t) (ht : t ∈ l.full) (s) (hs : s ∈ abroad h) :
    ‖e.pos t s‖ ≤ ‖spanW (-7)‖
  jet (t) (ht : t ∈ l.full) (s) (hs : s ∈ abroad h) :
    JetBound (closedBall 0 toll⁻¹) (e.pos t) s toll
  jet_vel (t) (ht : t ∈ l.active) (s) (hs : s ∈ abroad h) :
    JetBound (closedBall 0 toll⁻¹) (e.vel t) s toll
  det (t) (ht : t ∈ l.full) (s) (hs : s ∈ abroad h) :
    (jacobianWithin univ (e.pos t) s).det = magnify l ^ 3 * charge h
  co {t} (ht : t ∈ l.full) {s s'} (hs : s ∈ abroad h) (hs' : s' ∈ abroad h) :
    ‖s - s'‖ ≤ toll * ‖ratio‖ * ‖e.pos t s - e.pos t s'‖
  reg_pos {t} : t ∈ l.full → RegularOn (e.pos t) (abroad h)
  reg_vel {t} : t ∈ l.active → RegularOn (e.vel t) (abroad h)
  carries (k s) : (e.pod k h s).Runs
  represents_center {t : RepresentativeSequence ℝ} {a} (ht : Represents t a) (ha : a ∈ l.full)
      {s} {z} (hs : VRep s z) (hz : z ∈ abroad h) :
    VRep (fun k => (e.pod k h (s k)).center (t k)) (e.pos a z)
  represents_velocity {t : RepresentativeSequence ℝ} {a} (ht : Represents t a) (ha : a ∈ l.active)
      {s} {z} (hs : VRep s z) (hz : z ∈ abroad h) :
    VRep (fun k => (e.pod k h (s k)).velocity (t k)) (e.vel a z)
  represents_arm {t : RepresentativeSequence ℝ} {a} (ht : Represents t a) (ha : a ∈ l.full)
      {s} {z} (hs : VRep s z) (hz : z ∈ abroad h) :
    MRep (fun k => (e.pod k h (s k)).arm (t k)) (e.arm h a z)
  represents_speed {t : RepresentativeSequence ℝ} {a} (ht : Represents t a) (ha : a ∈ l.active)
      {s} {z} (hs : VRep s z) (hz : z ∈ abroad h) :
    MRep (fun k => (e.pod k h (s k)).speed (t k)) (e.speed h a z)

/-! ## The bookings -/

/-- Reservations. Portion used by each trip is specified by the leg. -/
structure Tickets where
  side : Leg → Fin 3 → Entry

/-- ToMain trip always uses the same reservation. -/
class Direct where
  ticket : Entry

/-- ToMain geometry. -/
class DirectOk [Direct] : Prop where
  ok : Direct.ticket.Ok .toMain none

/-- At a common resolution, positive-order jets gain the resolution scale;
the slabs stay apart at that scale except for allowed tighter gaps. -/
abbrev Tickets.Gauge (T : Tickets) (l : Leg) (t : Hyper ℝ) (δ : ℝ) : Prop :=
  Resolution ratio toll δ (t.col ∈ Ioo tApproach tPack) (fun i => (T.side l i).pos t)

structure Tickets.Ok [Direct] (T : Tickets) : Prop where
  ok (l i) (hl : l ≠ .toMain) : (T.side l i).Ok l (some i)
  gauge (l) (hl : l ≠ .toMain) (t) (ht : t ∈ l.full) : ∃ δ, T.Gauge l t δ
  apart (i t) (ht : t ∈ Leg.sail.full)
      (s) (hs : s ∈ abroad (some i)) (r) (hr : r ∈ abroad none) :
    toll⁻¹ ≤ ‖(T.side .sail i).pos t s - Direct.ticket.pos t r‖

/-- Set at calibration. -/
class Reservation where
  tickets : Tickets

/-- Comfort of the chosen booking, geometric part. -/
class Secure [Reservation] [Direct] : Prop where
  ok : Reservation.tickets.Ok

/-- Literal endpoint contracts for ToMain. -/
class DirectLands [Direct] : Prop where
  lands : Ev k, ∀ s, Lands (Direct.ticket.pod k none s) (MemoryGeometry.Root.system k) s

def Tickets.Returns (T : Tickets) : Prop :=
  Ev k, ∀ i s, PacketTravel.Returns (fun l => (T.side l i).pod k (some i) s)
    (MemoryGeometry.Root.system k) i s

/-- Literal endpoint contracts for Side. -/
class ThroughBooking [Reservation] : Prop where
  returns : Reservation.tickets.Returns

/-- Applying to Direct or side tickets. -/
class PodLaw : Prop where
  sound {e : Entry} {l h} : e.Ok l h →
    Ev k, ∀ s, (MemoryGeometry.Root.system k).Site h s →
      (e.pod k h s).Sound (MemoryGeometry.Root.system k) l

/-- Valid sites and convenient polynomial parametrization to
include **all passengers** in booking estimates. The cube is
of standard size even when a side spans disparate scales.
Decoder is a polynomial with no denominator issues. -/
class Census : Prop where
  /-- The same coordinates work for encoding sites through all trips. -/
  cube (h) : ∃ read : AsymptoticVector3 → AsymptoticVector3, ∃ write :
    RepresentativeSequence (R3 → R3),
    Regular read ∧
    MapsTo read (closedBall 0 1) (abroad h) ∧
    (∀ c ∈ closedBall 0 1, JetBound (closedBall 0 1) read c toll) ∧
    (∀ s : RepresentativeSequence R3, (Ev k, (MemoryGeometry.Root.system k).Site h (s k)) →
      (Ev k, ∀ j, write k (s k) j ∈ Icc 0 1) ∧
      ∃ c ∈ closedBall 0 1, VRep (fun k => write k (s k)) c ∧ VRep s (read c))

theorem Census.site [Census] (h) (s : RepresentativeSequence R3)
    (hs : Ev k, (MemoryGeometry.Root.system k).Site h (s k)) : ∃ z ∈ abroad h, VRep s z := by
  obtain ⟨_, _, _, maps, _, read⟩ := Census.cube h
  obtain ⟨_, _, hz, _, hs'⟩ := read s hs
  exact ⟨_, maps hz, hs'⟩

/-! ## Deductions from the geometry -/

lemma isOpen_abroad (h) : IsOpen (abroad h) := by
  cases h
  · exact IsUltrametricDist.isOpen_closedBall _ (by trop [])
  · exact isOpen_slab _

lemma abroad_wide [Separated p] (h) {s} (hs : s ∈ abroad h) : closedBall s toll⁻¹ ⊆ abroad h := by
  intro t ht
  rw [mem_closedBall, dist_eq_norm] at ht
  have close (j) : ‖t j - s j‖ ≤ toll⁻¹ := (norm_le_pi_norm (t - s) j).trans ht
  cases h with
  | none =>
    rw [abroad, mem_closedBall, dist_zero_right] at hs ⊢
    trop [ht, hs]
  | some i =>
    obtain ⟨x, z, y, l, p, n, b⟩ := hs
    have z' : ‖(t 1 - axis i 1) - (s 1 - axis i 1)‖ ≤ toll⁻¹ := by simpa using close 1
    have deep (he : i ≠ 2) : ‖t 2 - s 2‖ < ‖s 2‖ := by trop [close 2, l he]
    refine ⟨by trop [x, close 0], by trop [z, z'], by trop [y, close 2],
      fun h => by trop [deep h, l h], ?_, ?_, fun h => by trop [close 2, b h]⟩
    · exact fun hi => col_pos (p hi).le (deep (by rw [hi]; decide))
    · intro hi
      apply neg_pos.mp
      apply col_pos (neg_nonneg.mpr (n hi).le)
      rw [neg_sub_neg, norm_sub_rev, norm_neg]
      exact deep (by rw [hi]; decide)

lemma pitch_pos : 0 < pitch := cpowN_pos _

omit p in
lemma magnify_pos (l) : 0 < magnify l := by
  cases l <;> first | exact zero_lt_one | exact cpowN_pos _

omit p in
lemma magnify_large (l) : 1 ≤ ‖magnify l‖ := by
  cases l <;> simp only [magnify, norm_one, le_refl]
  trop []

lemma charge_pos (h : House) : 0 < charge h := by
  cases h
  · exact zero_lt_one
  · exact div_pos (pow_pos (cpowN_pos _) _) (cpowN_pos _)

private lemma charge_bound [Separated p] (h) : ‖charge h‖⁻¹ ≤ toll * ‖ratio‖ := by
  cases h <;> unfold charge <;> trop []

theorem slope_det (h : House) : (slope h).det = charge h := by
  cases h with
  | none => rw [slope, Matrix.det_one, charge]
  | some i =>
    rw [slope, Matrix.det_diagonal, Fin.prod_univ_three, charge, div_eq_mul_inv]
    let a := Nscl ^ 3
    have ha : a ≠ 0 := pow_ne_zero _ (cpowN_pos _).ne'
    change (rSide * a ^ 2 * ratio⁻¹) * (rSide * a⁻¹) * (rSide * a⁻¹) = _
    calc
      _ = rSide ^ 3 * ratio⁻¹ * (a * a⁻¹) ^ 2 := by ring
      _ = _ := by rw [mul_inv_cancel₀ ha, one_pow, mul_one]

theorem slope_bound [Separated p] (h : House) :
    ‖slope h‖ ≤ Real.exp (p.B 250) := by
  cases h with
  | none =>
    rw [slope, norm_one]
    exact Real.one_le_exp (p.B_pos _).le
  | some i =>
    rw [slope, Matrix.norm_diagonal]
    apply (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr
    intro j
    have b : ‖rSide * (Nscl ^ 3)⁻¹‖ ≤ Real.exp (p.B 250) := by trop []
    fin_cases j
    · change ‖rSide * (Nscl ^ 3) ^ 2 * ratio⁻¹‖ ≤ _
      trop []
    · exact b
    · exact b

namespace Entry.Ok

variable {e : Entry} {l : Leg} {h : House} (ok : e.Ok l h) {t : Hyper ℝ} {s : AsymptoticVector3}

private lemma barRegular {g : AsymptoticVector3 → AsymptoticVector3} (hg : RegularOn g (abroad h)) :
    RegularOn (cradleBar h g) (abroad h) :=
  (RegularOn.const _).smul ((hg.jacobianWithin_univ (isOpen_abroad _)).matMul (.const _))

include ok

lemma arm_det (ht : t ∈ l.full) (hs : s ∈ abroad h) :
    (e.arm h t s).det = (pitch * magnify l) ^ 3 := by
  rw [Entry.arm, cradleBar, Matrix.det_smul, Matrix.det_mul, Matrix.det_nonsing_inv,
    ok.det t ht _ hs, slope_det, Ring.inverse_eq_inv,
    mul_inv_cancel_right₀ (charge_pos _).ne',
    Fintype.card_fin, mul_pow]

lemma det_pos (ht : t ∈ l.full) (hs : s ∈ abroad h) :
    0 < (e.arm h t s).det := by
  rw [arm_det ok ht hs]
  exact pow_pos (mul_pos pitch_pos (magnify_pos _)) _

lemma reg_arm (ht : t ∈ l.full) : RegularOn (e.arm h t) (abroad h) :=
  barRegular (ok.reg_pos ht)

lemma reg_speed (ht : t ∈ l.active) : RegularOn (e.speed h t) (abroad h) :=
  barRegular (ok.reg_vel ht)

lemma reg_inv (ht : t ∈ l.full) : RegularOn (fun x => (e.arm h t x)⁻¹) (abroad h) :=
  (ok.reg_arm ht).matInv (fun _ hs => (ok.det_pos ht hs).ne')

variable [Separated p]

private abbrev fare := toll ^ 8 * ‖ratio‖ * ‖pitch‖

omit ok in
private lemma fare_bound : fare ≤ ‖ratio‖ ^ 3 * ‖pitch‖ := by trop []

omit ok in
private lemma barJet {g : AsymptoticVector3 → AsymptoticVector3}
    (hg : JetBound (closedBall 0 toll⁻¹) g s toll) :
    JetBound (closedBall 0 berth⁻¹) (cradleBar h g) s fare := by
  have hj := hg.cjac (by trop []) Subset.rfl
  have inv : ‖(slope h)⁻¹‖ ≤ toll ^ 5 * ‖ratio‖ := by
    apply (norm_inv_matrix_le _).trans
    rw [slope_det]
    trop [charge_bound h, slope_bound h]
  exact (((JetBound.const pitch).smul (hj.matMul (.const (slope h)⁻¹))).mono
    (by trop [inv])).mono_set (closedBall_subset_closedBall (by trop []))

lemma jet_arm (ht : t ∈ l.full) (hs : s ∈ abroad h) :
    JetBound (closedBall 0 berth⁻¹) (e.arm h t) s (‖ratio‖ ^ 3 * ‖pitch‖) :=
  (barJet (ok.jet _ ht _ hs)).mono fare_bound

lemma jet_speed (ht : t ∈ l.active) (hs : s ∈ abroad h) :
    JetBound (closedBall 0 berth⁻¹) (e.speed h t) s (‖ratio‖ ^ 3 * ‖pitch‖) :=
  (barJet (ok.jet_vel _ ht _ hs)).mono fare_bound

lemma jet_inv (ht : t ∈ l.full) (hs : s ∈ abroad h) :
    JetBound (closedBall 0 berth⁻¹) (fun s => (e.arm h t s)⁻¹) s (‖ratio‖ ^ 3 / ‖pitch‖) := by
  have hj : JetBound (closedBall 0 berth⁻¹) (e.arm h t) s fare :=
    barJet (ok.jet t ht s hs)
  apply (hj.matInv_of_det
    ((JetBound.const ((pitch * magnify l) ^ 3)).congr ?_)
    (det_pos ok ht hs).ne' (arm_det ok ht hs ▸ le_rfl)).mono
  · trop [magnify_large l]
  · filter_upwards [(isOpen_abroad _).mem_nhds hs] with x hx using arm_det ok ht hx

/-- Plenty of room in the image to accommodate a pod at the site. -/
lemma image (ht : t ∈ l.full) (hs : s ∈ abroad h) :
    closedBall (e.pos t s) (‖ratio‖⁻¹ ^ 5) ⊆ e.pos t '' abroad h := by
  have sub : closedBall s (‖ratio‖⁻¹ ^ 2) ⊆ abroad h :=
    (closedBall_subset_closedBall (by trop [])).trans (abroad_wide h hs)
  have det : (jacobianWithin univ (e.pos t) s).det ≠ 0 := by
    rw [ok.det t ht _ hs]
    exact (mul_pos (pow_pos (magnify_pos _) _) (charge_pos _)).ne'
  intro x hx
  have hr : 0 < toll⁻¹ := by trop []
  apply image_mono sub
  apply (ok.reg_pos ht).fill_closedBall (K := toll ^ 8 * ‖ratio‖) (isOpen_abroad _)
    (ok.jet t ht) hr sub (by trop []) (surjective_dirDerivWithin det) _ (by trop [])
  · trop [mem_closedBall.mp hx]
  · apply (ok.jet t ht s hs).dirDerivWithin_lower hr det
    rw [ok.det t ht _ hs]
    trop [magnify_large l, charge_bound h]

end Entry.Ok
end PacketTravel
end StableCascade

end

end OAI.MathematicalPhysics.NavierStokes
