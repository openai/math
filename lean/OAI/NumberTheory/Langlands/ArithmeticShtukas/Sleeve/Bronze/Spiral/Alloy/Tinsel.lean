module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Bronze.Spiral.Alloy.Rivet
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Bronze.Spiral.Alloy.Inlet
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Auric.Pole.OnAir
import OAI.NumberTheory.Langlands.RankBand

/-!
# The marked tapes
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve

open LatticeModifications Emission Reservoir _root_.CategoryTheory
open scoped Water CloudYears
variable [WaterLaw] {K : Ac.{0}} [Tensor K] {ι : Type} {S : Theme ι}
  {A : ι → Cloud} [∀ i, QLinear (A i).C] {U : UFrame ι}

open UpperHalfPlane (I)
open Sweep Cache Mountain
variable [MintLaw] [DG.RoofLaw] [Probe.PricingAPI]
variable {M : Type} [GeneralizedBooleanAlgebra M] [U.CI]
variable {b : Bronze K S A U M}

namespace Bronze.Spiral

namespace Alloy

open Supply PIT DG Probe

variable {a : b.Spiral} {p : b.Socket} (r : a.Alloy p) (w : Width)

variable (v : b.X.V)
abbrev root : (b.h w).seed := ⟨v.1.val, v.1.property⟩

variable (post : b.X.Post a.s v)
include post

lemma hot : (r.cart w).HotX (root w v) (r.packet w a.t) := by
  change Open (b.o.strait a.τ.a).left (v.1.val.width + (r.DX.sheet a.t).tag.width)
  rw [post.1, r.DX.tag]
  exact r.cool.mark

variable [Shuttle.TicketLaw]

abbrev tape : a.guard.Tape where
  v := v.1.val
  p := r.DX.sheet a.t
  moon := r.moon
  grownX := v.1.property
  grownY := (r.star a.w).1.property
  clear := (r.cargo a.w).some.k.clear
  bounded := ((r.amity a.w a.t).some.cord _ (r.hot a.w v post)).property
  width := (r.satellite a.w).2
  hot := r.hot a.w v post

lemma slender : a.guard.slim w ((r.op w a.t).tgt.h.obj ((r.tape v post).d.seedX w)) := by
  have left := r.cool.left.slim w (v.1, 0) post.1
  have tuned : (r.kite w).x.Tuned (r.packet w a.t) a.t :=
    (r.kite w).x.tuned (r.DX.rods w) a.t
  have motion := (r.flies w).motion tuned I (1/256) (by
    rw [sub_self]; exact r.cool.zero) ((r.tape v post).d.seedX w)
  exact Cuts.Icc.widen ⟨motion.lower left.1, motion.upper left.2⟩
    (by norm_num) (by norm_num)

abbrev pull (f : r.friend w a.t) : (r.tape v post).Pull w where
  ok := (r.packet w a.t).2
  s := r.op w a.t
  glad := f
  slender := r.slender w v post

lemma pulls : Nonempty ((r.tape v post).Pull w) :=
  (r.amity w a.t).map (r.pull w v post)
