module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.RelayRuns
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Breeze.BreezeHorizon
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SolarEval
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge.Rays
import OAI.NumberTheory.Langlands.LMS.Sections.Convex
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.SunClear
import OAI.NumberTheory.Langlands.RailBasic

/-! # Transporting horizons through a relay -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence
open Carry Arith Selection Meters PhysSG

variable {I : Type} {U : UFrame I} {A : I → Base} {B : Base}
    [HaveSun] [∀ i, Full (A i).R] [Full B.R]
    {T : I → PlaceTower}

namespace Trunk
variable {r : Base.Relay U A B} {T' : PlaceTower} {P : ∀ i, Portable (A i) (T i)}
    [Season] [B.Regular] (d : Trunk r P T')

variable (w : PosReal) (p : Nat.Primes)

lemma dist_sun (L s t) :
    dist ((B.prime p).canSun ((d.run w).line L s))
      ((B.prime p).canSun ((d.run w).line L t)) =
        dist ((d.run w).line L s) ((d.run w).line L t) :=
  Enamel.clear B _ ((d.G.pull (slot w)).neutral L)
    ((d.fired w).lines.clear ..) ((d.fired w).lines.clear ..)

lemma rail :
    (B.prime p).system.Rail (d.G.pull (slot w)).toSGFun
      (fun L t => (B.prime p).canSun ((d.run w).line L t)) := by
  have h := (d.fired w).lines.rail
  refine h.map _ (fun L s t => ?_)
  rw [d.dist_sun,d.dist_sun]
  exact h.line L s t

lemma eval (e : (B.prime p).Eval) :
    e.system.Rail (d.G.pull (slot w)).toSGFun
      (fun L t => e.canSun ((d.run w).line L t)) := by
  have h := (d.fired w).lines.rail
  refine h.map _ (fun L s t => ?_)
  rw [e.dist_canSun_eq (d.dist_sun ..), e.dist_canSun_eq (d.dist_sun ..)]
  exact h.line L s t

lemma guard : LMS.Rail.Guard (B.prime p).sections (d.rail w p) (d.eval w p) where
  line L := ⟨(d.rail w p).line L, fun e => (d.eval w p e).line L,
    fun _ => (B.prime p).good_canSun _, fun _ e => (B.prime p).rep_canSun e _⟩
  speed _ _ := by rw [LMS.Solar.dist_zero,LMS.Solar.dist_zero]
  segment h k t := ⟨h.interp k t, h.rep_interp k t⟩

@[implicit_reducible]
def breeze : Breeze r p where
  F i := (P i).regs.pull (slot w)
  G := d.G.pull (slot w)
  j := d.j.pull (slot w)
  D i := (P i).states w p
  ok i := (d.ok i).states w p
  c L t := (B.prime p).canSun ((d.run w).line L t)
  d e L t := e.canSun ((d.run w).line L t)
  rail := d.rail w p
  eval := d.eval w p
  guard := d.guard w p
  loc L t := by
    simp_rw [← (d.ok _).line]
    exact ((r.prime p).sun_drawing ((d.link w).line L t)).loc
  bound L t := by
    refine ⟨dist ((d.run w).line L t) 0,fun i ω => ?_⟩
    rw [(d.ok i).anchor_dist]
    exact le_of_sq_le_sq (((d.link w).line L t).dist_sq i).le dist_nonneg

@[implicit_reducible]
def portable : Portable B T' where
  regs := d.G
  run := d.run
  states w p := (d.breeze w p).horizon

end Trunk
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence
