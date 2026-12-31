module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.EncoreSeal
import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Shine.ShineVertical
import OAI.NumberTheory.Langlands.BlochKato.TP.MixOps

/-!
# Parameters for bridge comparison on one seam, locally at one joint slot
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Light Slot Filter Pad ED
open Cap hiding Cost
open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {R : Rates K} {w : Widths} {z : ℕ}

structure Rail (R : Rates K) (w : Widths) (z : ℕ) where
  x : ℕ
  y : ℕ
  hx : Singing w z x
  hy : Singing w z y
  xy : x ≠ y
  e : Profile K
  τ : ℝ
  fair : Fair R e τ
  D : Costs K
  deck : Decked x y D
  nn : 0 ≤ D
  wide : OpenXY w x y τ D

structure Seat (R : Rates K) (w : Widths) (z : ℕ) extends Rail R w z where
  v : Place ℚ
  h : ℝ
  k : ℝ
  hh : 1 ≤ h
  hk : 1 ≤ k
  cover : Covered e (badge K v h) (badge K v k)

namespace Seat
variable (s : Seat R w z)

def box := tray s.D s.x s.y s.v s.h s.k s.e.moment

def peg := badge K s.v s.h

def air := wake K s.x s.y s.v

def back (t : ℝ) := s.box + t • s.air

def pin := badge K s.v (4*s.h)

def seam := (4 : ℝ≥0) • s.e

def crit := tandem K s.x s.y s.v (4*s.h) (4*s.e.moment)

def vol := (4*s.h) * (4*s.e.moment)

theorem air_nn : 0 ≤ s.air := wake_nonneg ..

theorem h₀ : 0 ≤ s.h := zero_le_one.trans s.hh

theorem k₀ : 0 ≤ s.k := zero_le_one.trans s.hk

theorem m₀ : 0 ≤ s.e.moment := Shine.moment_nn _

theorem h4 : 0 ≤ 4*s.h := mul_nonneg (by norm_num) s.h₀

theorem m4 : 0 ≤ 4*s.e.moment := mul_nonneg (by norm_num) s.m₀

theorem roll : KiteRoom s.D s.x s.y s.v s.h s.k s.e.moment :=
  KiteRoom.make s.nn s.h₀ s.k₀ s.m₀

theorem box_deck : Decked s.x s.y s.box := by
  rw [box,tray,wing,wing,← poi_badge,← poi_badge]
  exact (s.deck.add (.x_only _)).add (.y_only _)

theorem box_nn : 0 ≤ s.box := s.nn.trans s.roll.start

theorem crit_box : s.crit ≤ s.box := s.roll.port

theorem crit_fly : 0 ≤ s.crit + s.air :=
  tandem_fly K s.h4 s.m4

theorem slip : Slip s.peg (berth s.v) := Slip.away _ s.h₀

theorem slip4 : Slip s.pin (berth s.v) := Slip.away _ s.h4

theorem gently : Gentle s.e := s.fair.1.gentle

theorem peg_wide : OpenXY w s.x s.y s.τ (s.box - poi s.x s.peg) := by
  constructor
  · rw [spanAt,Chart.wide,map_sub,← add_sub_assoc,Chart.gw_poi,ite_eq_left rfl]
    change _ < spanAt w s.x _ - Pole.width s.peg
    rw [box,tray_first s.xy,peg,width_badge]
    exact s.wide.1.trans_le (by linarith only [s.h₀])
  · rw [spanAt,Chart.wide,map_sub,← add_sub_assoc,Chart.gw_poi,ite_eq_right (by simp [s.xy.symm]),sub_zero]
    change _ < spanAt w s.y _
    rw [box,tray_second s.xy]
    exact s.wide.2.trans_le (by linarith only [s.k₀,s.m₀])

theorem fair4 : Fair R s.seam (4*s.τ) :=
  ⟨by simpa only [NNReal.coe_ofNat,seam] using s.fair.1.smul 4,
    Narrow.smul s.fair.2 _⟩

theorem moment4 : s.seam.moment = 4*s.e.moment := by
  rw [seam,Shine.scale_moment,NNReal.coe_ofNat]

theorem peg4 : s.pin = (4 : ℝ) • s.peg := mul_smul ..

theorem vol4 : Pole.width s.pin * s.seam.moment = s.vol := by
  rw [s.moment4,pin,width_badge]
  rfl

theorem back_le (t) : 0 + t • s.air ≤ s.back t :=
  add_le_add s.box_nn le_rfl

end Seat

variable {d : Type} [Fintype d] {χ : Chime K d} {M : ℕ}
variable [Division] [TorsionData] [Quartic] [Package] [Code.Phases] [ActorLaws]
variable {W : World (Chart.little K) w χ.weight}

def Rail.turn (r : Rail R w z) (car : Carol W M z)
    (p : (d → GaussRat) × (d → GaussRat)) : Turn (d → GaussRat) :=
  ⟨r.x,r.y,z,p.1,p.2,car.p,r.xy,r.hx.1,r.hy.1⟩

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
theorem Rail.duet (r : Rail R w z) (car : Carol W M z) (p) : Duet w (r.turn car p) :=
  ⟨r.hx.2,r.hy.2,car.spare⟩

namespace Seat
variable (s : Seat R w z)

abbrev kernel (W : World (Chart.little K) w χ.weight) (M : ℕ) :=
  joint R W M s.x s.y s.e s.peg

def Reply (car : Carol W M z) (p : (d → GaussRat) × (d → GaussRat))
    (l : dial W M) (a : Pulse W.B (J M)) : Prop :=
  a ∈ queue W M s.box ∧ ∀ᶠ t : ℝ in atTop, ∀ k,
    a - offer W.B W.E k l ∈
      (s.kernel W M (s.back t) ⊔ noteWall W (s.turn car p) M (s.back t) k :
        Submodule W.E.R _)

def Proxy (W : World (Chart.little K) w χ.weight) (a b : Pulse W.B (J M)) : Prop :=
  a ∈ queue W M s.box ∧ ∀ᶠ t : ℝ in atTop,
    b ∈ queue W M (0 + t • s.air) ∧ a-b ∈ s.kernel W M (s.back t)

end Seat

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
