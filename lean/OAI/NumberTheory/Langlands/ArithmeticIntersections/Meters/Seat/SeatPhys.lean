module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Seat.SeatDivision
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Physical.LastAct
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Physical.PoseReady
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Physical.PoseDisplay
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Niche

/-!
# Physical T results at a seat
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Arith _root_.Filter Measurements Selection Lab Lantern
open scoped SG _root_.Topology

variable {rawFog : UFrame ℕ} [RawFree rawFog] [VerticalSystem]
variable {U : UFrame ℕ} {p : Nat.Primes} {T : PlaceTower}
variable {C : Ac.{0}} [Tensor C] [Rows C] {S : LMS C}

namespace Seat

open BX Digit
variable {stockN : Counts} [StackBook stockN]
variable {E : Finset Nat.Primes} (hp : p ∈ E) (s : Story.Schedule)

open Physical

variable {u : Basis} (r : Seat T u.U p S) (d : DialWeight u.single)

abbrev porch (t w) := ((r.performance (album d T).tailor t).niche w)

variable [PacketAPI] [CatalystAPI] [Pricing] [Digit.RowAPI]

include hp s

theorem south [S.Pure] (t w) : Daylight (r.porch d t w) rate (t.val * w.val) :=
  (r.daylight hp (Physical.ready (sch := s)) t).niche (u.rate_atlas w)

theorem terrace (t w) {F v} (sec : r.v F = v) :
    (r.porch d t w).GoodAt rate (t.val * w.val) (.sector F v) :=
  Casting.GoodAt.niche
    (fun _ _ _ _ test => r.correct hp (Physical.ready (sch := s)) t test sec)
    (u.rate_atlas w)

theorem southern_snow (t w) (D : ALab finiteKit) [PPower p D] {X Y}
    (x : (physical p D).valid X) (y : (physical p D).valid Y) :
    Snow (digit (r.porch d t w) D X) (digit (r.porch d t w) D Y) := by
  refine r.snow (r.plays_sample hp (Physical.ready (sch := s)) t (w,⟨D,X⟩))
    (r.plays_sample hp (Physical.ready (sch := s)) t (w,⟨D,Y⟩)) (r.sky ?_)
  filter_upwards [displayOften (T := T) d D t w x, displayOften (T := T) d D t w y,
    sky_shines u.U p] with j m n k
  rw [m.2,n.2]
  exact k.scans.display_gauss _ _ m.1 n.1

end Seat
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
