module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Horizon
public import OAI.NumberTheory.Langlands.LMS.Rail.Guard.RailEval
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge.Local
public import OAI.NumberTheory.Langlands.Base.Transport
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SampleAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GoodAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
public import OAI.NumberTheory.Langlands.BT.AptAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge.LocalOps
import OAI.NumberTheory.Langlands.Frost
public import OAI.NumberTheory.Langlands.LabelFinite

/-! # Seed of transported states

At a prime-place and a junction of registers, assume line transport
and evaluated rails at the target. Unboundedly many source
states can be transported too: the regular states uniformly
bounded in every evaluation.
 -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence
open Carry Arith EN Lab Filter

variable {I : Type} {U : UFrame I} {A : I → Base} {B : Base}
    [HaveSys] {r : Base.Relay U A B} {p : Nat.Primes}

class Weather : Prop extends SampleAPI, GoodModelAPI, EvalRank,
  LMS.CenterAPI.{0}, BT.AptAPI.{0}

structure Breeze (r : Base.Relay U A B) (p : Nat.Primes) where
  F (i) : Regs finiteKit.groupoid (A i).R
  G : Regs finiteKit.groupoid B.R
  j : Junction r.p F G
  D (i) : Horizon ((A i).prime p) (F i)
  ok (i) : (D i).Valid
  c (L) : ℝ → (B.prime p).system (G.row L)
  d (ω : (B.prime p).Eval) (L) : ℝ → ω.system (G.row L)
  rail : (B.prime p).system.Rail G.toSGFun c
  eval (ω : (B.prime p).Eval) : ω.system.Rail G.toSGFun (d ω)
  guard : LMS.Rail.Guard (B.prime p).sections rail eval
  loc (L t) : (r.prime p).Loc (j.row L) (fun i => (D i).rep.line L t) (c L t)
  bound (L t) : ∃ C, ∀ i ω, dist (anchor ((D i).fiber ω) L t) 0 ≤ C

namespace Breeze
variable (b : Breeze r p) {L M : Lab finiteKit}

abbrev Sources (L) := ∀ i, State (b.D i).loc L

def src (x : b.Sources L) := fun i => (b.D i).rep (x i)

structure Small (x : b.Sources L) : Prop where
  reg (i) : (b.D i).reg (x i)
  bound : ∃ C, ∀ i ω, dist ((b.D i).eval ω (x i)) 0 ≤ C

lemma norm_eq (x : b.Sources L) (i) (hx : (b.D i).reg (x i)) (ω) :
    dist (((A i).prime p).sections.rep (b.src x i) ω) 0 =
      dist ((b.D i).eval ω (x i)) 0 := by
  rw [src,(b.ok i).eval ω _ hx, ← ((b.D i).image ω).map_zero, Print.dist_eq]
  simp

variable [Weather]

structure Sends (x : b.Sources L) (y : State b.rail.geo L) : Prop extends b.Small x where
  loc : (r.prime p).Loc (b.j.row L) (b.src x) (b.rail.stamp y)

def Seed (L) : Set (State b.rail.geo L) := {y | ∃ x, b.Sends x y}

variable {b} {x : b.Sources L} {y : State b.rail.geo L}
    [∀ i, Full (A i).R]

private lemma place (h : b.Small x) : ∃ z, (B.prime p).sections.Good z ∧
    (r.prime p).Placed (b.j.row L) (b.src x) z := by
  apply PlaceBridge.place_from_frost _ _ (SampleAPI.sample _) (fun _ _ _ _ _ hx hy => hx.tendsto_dist hy)
  obtain ⟨C,hC⟩ := h.bound
  refine frost_of_gaussian (M := C) (.of_forall fun i =>
    ⟨(b.ok i).sections _ (h.reg i), fun e => ?_⟩)
  dsimp only
  rw [b.norm_eq _ i (h.reg i)]
  refine ⟨hC i e, ?_⟩
  rw [src,(b.ok i).eval e _ (h.reg i), ← ((b.D i).image e).map_zero,
    (b.ok i).law, dist_comm 0]

lemma Small.sends (h : b.Small x) : ∃ y, b.Sends x y := by
  obtain ⟨z,-,hz⟩ := place h
  have hc : (B.prime p).system.Centered z :=
    tendsto_nhds_unique_of_eventuallyEq
      (((hz.loc.mul hz.loc).tendsto_dist (PlaceBridge.loc_zero _ _)).pow 2)
      (tendsto_const_nhds.mul ((hz.loc.tendsto_dist (PlaceBridge.loc_zero _ _)).pow 2))
      (.of_forall fun i => (b.D i).rep.centered (x i))
  have hp : GeoParallel (b.c L) z := by
    refine ((b.rail.line L).parallel_test z).mpr fun t => ?_
    have d (s) := (hz.loc.tendsto_dist (b.loc L s)).pow 2
    apply tendsto_nhds_unique_of_eventuallyEq ((d t).add (d (-t)))
      ((tendsto_const_nhds.mul (d 0)).add
        (tendsto_const_nhds.mul (((b.loc L 1).tendsto_dist (b.loc L 0)).pow 2)))
    exact .of_forall fun i => (((b.D i).rep.isLine L).parallel_test _).mp
      ((b.D i).rep.parallel (x i)) t
  exact ⟨b.rail.state z hc hp,h,hz.loc⟩

lemma Sends.good_placed (h : b.Sends x y) :
    (B.prime p).sections.Good (b.rail.stamp y) ∧
    (r.prime p).Placed (b.j.row L) (b.src x) (b.rail.stamp y) := by
  obtain ⟨z,hg,hz⟩ := place h.toSmall
  rw [h.loc.agree hz.loc (.of_forall fun _ => rfl)]
  exact ⟨hg,hz⟩

end Breeze
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence
