module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Gala.Valid.Oak
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Troupe
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Pan.RemixCheck

/-!
# The socket at evaluations
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Arith Measurements Reel Node Selection _root_.NumberField

variable {rawFog : UFrame ℕ} [RawFree rawFog] {stockN : Counts} [StackBook stockN]
variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
variable [Full B.R] [HaveSun] [VerticalSystem]

namespace Gala
variable {E : Finset Nat.Primes} {g : Gala B E}
variable {T : PlaceTower} {s : Story.Schedule} {a : Archive B}

open BX Ordinary
open scoped Troupe NNReal

variable [Troupe] {u : Basis} (hg : g.Valid s T a)
    (full : g.FullHouse) (h : g.d.U = u.U)
variable {K : Type} [Fintype K]

include hg

set_option backward.isDefEq.respectTransparency.types false in
theorem socket {p : Nat.Primes} (o : Frame u) (hp : p ∈ E) (r : Pan o p)
    (hc : Boxable E r.c) (c : Module.Basis K ℤ (𝓞 r.c.F))
    (e : (g.A.prime p).Eval) {n} (inc : r.c.F ≤ T.K n) (v : AbovePrime (T.K n) p)
    (sec : g.A.sectors e (T.K n) = v.1) (hi : branchEmb T inc v = r.ι)
    (t : PosReal) :
    let d := ((ord s T h o).tape.run t).castEval e
    let x := d.shot ⟨r.c,hc⟩ r.height
    let top := d.play.tens x (digit d r.label r.lattice)
    d.play.push (r.socket c) top = top := by
  intro d x top
  have b := hg.air (h.trans o.prop.symm)
  have q : (album o.val T s E).tailor.Ready T E s := Ordinary.ready
  have k := (b.channel hp e).look.region inc v sec
  rw [hi] at k
  have z : dist (d.play.push (r.socket c) top) top ^2 = t.val * 0 :=
    r.socket_checked c (q.toPaidUp.exhibit b q.on t hp e) hp hc k
  simpa using z

end Gala
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
