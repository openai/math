module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Matinee
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Show
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Squall
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Dawn
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Ordinary.LeafDisplay
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.LeafReady

/-!
# Ordinary conclusions at every measured prime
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

open ArithmeticGeometry.Langlands

variable {s : Story.Schedule} {T : PlaceTower} {a : Archive B}
    {p : Nat.Primes} (hg : g.Valid s T a) (h : g.d.U = u.U)
open Digit

variable [EvalRank] [PeriodAPI] [PacketAPI] [Digit.RowAPI] [ReadingGlow] [BoxBranchAPI]
include hg

theorem matinee_ord (o) : Matinee (ord s T h o) E :=
  Ordinary.ready.matinee (hg.air _)

open Ordinary Lantern

theorem snow_ord (o : Frame u) (hp : p ∈ E)
    (D : o.val.replica) [∀ i, PPower p (D.seq i)] {X Y}
    (x : (o.val.digit p D).valid X) (y : (o.val.digit p D).valid Y) (t : PosReal) :
    let c := ((ord s T h o).tape.run t).casting p
    Squall (digit c D X) (digit c D Y) := by
  have w := hg.matinee_ord h o
  have b := hg.air (h.trans o.prop.symm)
  have q : (album o.val T s E).tailor.PaidUp E s := Ordinary.ready.toPaidUp
  apply squall
  · intro e
    let ch := b.channel hp e
    refine ch.snow ((q.sampled b hp ⟨D,X⟩ t).seen e)
      ((q.sampled b hp ⟨D,Y⟩ t).seen e) (ch.sky ?_)
    filter_upwards [displayOften (T := T) (sch := s) (E := E) t x, displayOften (T := T) (sch := s) (E := E) t y, sky_shines o.val.U p] with j m n k

    rw [m.2.2,n.2.2]
    exact k.scans.display_gauss _ _ m.2.1 n.2.1
  · intro e
    exact ((Ordinary.voice (w.seat t hp e) D).iso x y).trans
      ((Ordinary.voice (w.stage t hp) D).iso x y).symm


set_option backward.isDefEq.respectTransparency.types false in
theorem shear (o : Frame u) (hp : p ∈ E) (r : Pan o p)
    (hc : Boxable E r.c)
    (e : (g.A.prime p).Eval) {n} (inc : r.c.F ≤ T.K n) (v : AbovePrime (T.K n) p)
    (sec : g.A.sectors e (T.K n) = v.1) (hi : branchEmb T inc v = r.ι)
    (t : PosReal) :
    let c := ((ord s T h o).tape.run t).castEval e
    let x := c.shot ⟨r.c,hc⟩ r.height
    let bottom := c.play.tens x (c.anchor r.c.tape.lab 0)
    let top := c.play.tens x (digit c r.label r.lattice)
    c.play.push (EN.shear r.c.tape (.id _)) bottom = bottom ∧
      c.play.push r.gate top = top := by
  intro c x bottom top
  constructor
  · exact ((hg.matinee_ord h o).seat t hp e).test
      (Or.inr (.low ⟨r.c,hc⟩ r.height r.pos))
  · have b := hg.air (h.trans o.prop.symm)
    have q : (album o.val T s E).tailor.Ready T E s := Ordinary.ready
    have k := (b.channel hp e).look.region inc v sec
    rw [hi] at k
    have z : dist (c.play.push r.gate top) top ^2 = t.val * 0 :=
      r.checked (q.toPaidUp.exhibit b q.on t hp e) hp hc k
    simpa using z

end Valid
end Gala
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

