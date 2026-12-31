module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Matinee
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Show
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Squall
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Niche
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Physical.LastAct
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Physical.PoseDisplay
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Physical.PoseReady

/-!
# Physical conclusions at every measured prime
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog] {stockN : Counts} [StackBook stockN]

open Arith Measurements Reel Node _root_.Filter BLine
open scoped Ac PF.PrimeCentral _root_.Topology

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
variable [Full B.R] [HaveSun] [VerticalSystem]

open BX Selection

variable {E : Finset Nat.Primes} {g : Gala B E}
variable {u : Basis}

namespace Gala



namespace Valid

variable {s : Story.Schedule} {T : PlaceTower} {a : Archive B}
    {p : Nat.Primes} (hg : g.Valid s T a) (h : g.d.U = u.U)
open Digit

variable [EvalRank] [PacketAPI] [CatalystAPI] [Pricing] [Digit.RowAPI]
include hg

theorem matinee_phys (d) : Matinee (phys T h d).swatch E :=
  Physical.ready.matinee (hg.air h)

open Physical Lantern

variable (d : DialWeight u.single) (hp : p ∈ E)
include hp

theorem daylight (t w) : Daylight
    ((((phys T h d).swatch.tape.run t).casting p).niche w)
    rate (t.val * w.val) :=
  ((hg.matinee_phys h d).stage t hp).niche (u.rate_atlas w)

theorem seat (t w) (e : (g.A.prime p).Eval) : Daylight
    ((((phys T h d).swatch.tape.run t).castEval e).niche w)
    rate (t.val * w.val) :=
  ((hg.matinee_phys h d).seat t hp e).niche (u.rate_atlas w)

theorem seat_sector (t w) (e : (g.A.prime p).Eval) {N v} (hv : g.A.sectors e N = v) :
    ((((phys T h d).swatch.tape.run t).castEval e).niche w).GoodAt
      rate (t.val * w.val) (.sector N v) :=
  Casting.GoodAt.niche
    (fun _ _ _ _ test => (hg.matinee_phys h d).table.tape.correct t hp e test hv)
    (u.rate_atlas w)

theorem snow_phys (D : ALab finiteKit) [PPower p D] {X Y}
    (x : (physical p D).valid X) (y : (physical p D).valid Y) (t w : PosReal) :
    let c := (((phys T h d).swatch.tape.run t).casting p).niche w
    Squall (digit c D X) (digit c D Y) := by

  have b := hg.air h
  have q : (album d T).tailor.PaidUp E s := Physical.ready.toPaidUp
  apply squall
  · intro e
    let ch := b.channel hp e
    refine ch.snow ((q.sampled b hp (w,⟨D,X⟩) t).seen e)
      ((q.sampled b hp (w,⟨D,Y⟩) t).seen e) (ch.sky ?_)
    filter_upwards [displayOften (T := T) d D t w x, displayOften (T := T) d D t w y,
      sky_shines u.U p] with j m n k
    rw [m.2,n.2]
    exact k.scans.display_gauss _ _ m.1 n.1
  · intro e
    exact ((Physical.voice (hg.seat h d hp t w e) D).iso x y).trans
      ((Physical.voice (hg.daylight h d hp t w) D).iso x y).symm

end Valid
end Gala
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

