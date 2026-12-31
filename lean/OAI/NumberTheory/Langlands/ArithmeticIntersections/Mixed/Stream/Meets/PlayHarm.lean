module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Cue
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Sound
import OAI.NumberTheory.Langlands.BLine.HarmBasic
import OAI.NumberTheory.Langlands.BLine.LineBasic

/-!
# Harmonic valuation at exact contact
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Arith Filter Topology BLine

variable [LMS.RevalueAPI.{0}] {p : Nat.Primes} {F : GField} {ι : F →+* Cp p}
  {r : Request F} {w : ℝ} {S : Study (Tilt p (Cp p))} {D : Set (BLine (Tilt p (Cp p)))}
  {c : Cue p} {a : Scope}

variable {R : Arith} {v : R.Place} {e : v.Eval} {X : R.Bundle} {pos : 0 < X.rank}
  {Y : Stream p v X} {q : Target F X}

theorem Stream.Meets.harm (h : Y.Meets e pos ι r q a 0) (dom : S.Domain D)
    (hc : c.Good S D a) : HarmOn D (fun z => rk (Y.play e pos c z)) := by
  refine (hc.harm.const_mul (q.mass / X.rank)).congr fun x hx => ?_
  filter_upwards [(tendsto_pt_cn x).eventually (dom.isOpen.eventually_mem hx)] with z hz
  have rank : X.rank * rk (Y.play e pos c z) = c.t z * q.mass :=
    h.rk_eq (hc.thick hz) (hc.height hz)
  rw [div_mul_eq_mul_div, mul_comm q.mass, ← rank, mul_div_cancel_left₀ _ pos.ne']

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
