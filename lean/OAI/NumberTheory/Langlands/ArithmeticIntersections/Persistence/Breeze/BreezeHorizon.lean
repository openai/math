module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Breeze.BreezeNearest
public import OAI.NumberTheory.Langlands.EN.Print.PrintPull
public import OAI.NumberTheory.Langlands.EN.Pixels.PixelsFiber
import OAI.NumberTheory.Langlands.EN.Pixels.PixelsGood
import OAI.MeasureTheory.Langlands.Dense
import OAI.NumberTheory.Langlands.EN.Tables

/-! # Resulting horizon of transported states -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence
open Carry Arith EN Lab _root_.Filter

variable {I : Type} {U : UFrame I} {A : I → Base} {B : Base}
    [HaveSys] {r : Base.Relay U A B} {p : Nat.Primes}

namespace Breeze

open MeasureTheory.Langlands

variable (b : Breeze r p) {L M : Lab finiteKit}
    [Weather] [∀ i, Full (A i).R] [Full B.R]
    [EvalExtreme] [LMS.DichotomyAPI.{0}]

@[implicit_reducible]
def horizon : Horizon (B.prime p) b.G where
  loc := b.sub.geo
  fiber := b.pixels.fiber
  reg := b.pixels.Reg
  eval ω := b.pixels.eval ω
  rep := b.rail.stamp.precomp b.sub.embed
  image ω := (b.eval ω).stamp.precomp (b.pixels.embed ω)

lemma image_eval {x : State b.horizon.loc L} (hx : b.horizon.reg x) (ω) :
    b.horizon.image ω (b.pixels.eval ω x) = b.read x ω :=
  (congrArg (b.eval ω).stamp.app (b.pixels.embed_eval ω hx)).trans (b.read_eq hx ω).symm

attribute [local instance] control_finiteKit Place.Eval.pure

lemma valid : b.horizon.Valid where
  good :=
    letI := b.nearest.1
    b.pixels.evalGood b.nearest.2 fun L =>
      (b.dense L).mono (by rintro _ ⟨_,h⟩; exact h.regular)
  sections _ := b.smooth
  eval ω _ _ hx := (b.image_eval hx ω).symm
  regular := b.reg_iff
  law ω {L} x y := by
    suffices b.Normal ω (b.horizon.image ω x) (b.horizon.image ω y) from this
    refine by_dense₂ (b.pixels.dense_eval ω L) (b.pixels.dense_eval ω L) ?_ ?_ x y
    · have h := (b.horizon.image ω).continuous L
      exact (b.closed_normal L ω).preimage ((h.comp continuous_fst).prodMk (h.comp continuous_snd))
    · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
      rw [b.image_eval hx, b.image_eval hy]; exact b.normal hx hy ω

lemma line (L t) : b.horizon.rep.line L t = b.c L t := b.rail.stamp_anchor L t

end Breeze
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence
