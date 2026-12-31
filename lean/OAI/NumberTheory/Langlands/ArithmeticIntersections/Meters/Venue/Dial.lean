module

public import OAI.NumberTheory.Langlands.RowFun.RowSGFunctor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Tour
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Console

/-!
# The console produced by a tour
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Arith Measurements Filter
open scoped Ac PF.PrimeCentral _root_.Topology

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]

open Node
variable [Full B.R] [HaveSun]
variable {E : Finset Nat.Primes} {d : Press B}

variable {b : Booth d E}

namespace Venue

variable (v : Venue b)

@[instance_reducible] def rig : Regs (Stock d.U) v.home.R where
  toSGFun := b.L.sensor.seq v.sol.F.asSGFun
  neutral := v.sol.neutral
  dim s := (v.sol.F.row_dim (b.L.sensorRow s)).trans (Row.dim_one (C := B.R.Bs))

variable {v} {p : E} {e : (v.hall p).Eval}

abbrev Reader.Sees (r : v.Reader p e)
    {s : Stock d.U} (x : Gleam p s) (y : e.system (v.rig.row s)) : Prop :=
  r.flue.Rel (r.sensor s) (d.draft p x) y

namespace Tour

variable (t : v.Tour)

@[instance_reducible] def dial : Console d.U v.home where
  rig := v.rig
  f {p} e := if hp : p ∈ E then Filter.map d.lamp (t.read ⟨p,hp⟩ e).filter else ⊤
  shows {p} e _ x y := ∀ hp : p ∈ E, Reader.Sees (t.read ⟨p,hp⟩ e) x y

lemma dial_f :
    t.dial.f e = Filter.map d.lamp (t.read p e).filter := dite_eq_left p.property

lemma shows {s : Stock d.U} {x : Gleam p s} {y : e.system (v.rig.row s)} :
    t.dial.shows e x y ↔ (t.read p e).Sees x y :=
  ⟨fun h => h p.property, fun h _ => h⟩

end Tour
end Venue
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
