module

public import OAI.NumberTheory.Langlands.CAT0RadialCalculus
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Wear
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.PreviewDress

/-!
# The exhibit
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Arith _root_.Filter Measurements Selection Lab Lantern
open scoped SG _root_.Topology

variable {U : UFrame ℕ} {K : LabelKit}
variable {p : Nat.Primes}

open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Rack
variable {o : Loom K} {c : Crown U o.proto} {σ : Script K} {E : Finset Nat.Primes}

variable {B : Base} [HaveSun] [Full B.R]
variable {d : Console U B} {T : PlaceTower} {sch : Story.Schedule}

namespace Console

@[instance_reducible] def Channel.look {e : (B.prime p).Eval} (h : d.Channel T e) : Look T U p :=
  ⟨d.f e, h.ne, h.sky, B.sectors e, h.level⟩

end Console

namespace Tailor
variable [VerticalSystem] [TestAPI] {a : Tailor o c σ}

namespace PaidUp
@[instance_reducible] def exhibit (g : a.PaidUp E sch) (b : d.Broadcasting E T sch) (on : c.On)
    (t : PosReal) (hp : p ∈ E) (e : (B.prime p).Eval) :
    Preview a (b.channel hp e).look t where
  X A := e.system ((d.mount E o c).row t A)
  dist _ := dist
  P := (((a.tape d E).run t).castEval e).play
  W x α := d.shows e α x
  sample i := (g.sampled b hp i t).seen e
  shot i h := (g.filmed b i t hp h h.2).seen e
  anchor A z := by
    have h := b.line (o := o) on (o.grid.part t A) z hp 1 (by norm_num)
    erw [one_mul,one_dilate] at h
    exact h.seen e
  congr h := (b.channel hp e).congr h
  length h k := (b.channel hp e).square h k
  gate g _ _ _ h k := (b.channel hp e).wire h (turn _ _ _ g) _ k

  prod h k m := by
    change d.shows e _ (e.system.act (((d.mount E o c).regs t).mulIso _ _) (e.system.mul _ _))
    erw [Console.mount_mix,LMS.act_trans]
    exact (b.channel hp e).wire ((b.channel hp e).couple h k) _ _ m

end PaidUp

lemma Ready.valid (g : a.Ready T E sch) (b : d.Broadcasting E T sch) :
    (a.wear d E).Valid E :=
  ⟨b.valid_mount g.on, g.toPaidUp.fired b,
    fun t _ hp e => g.OK hp t _ (g.toPaidUp.exhibit b g.on t hp e)⟩

end Tailor
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
