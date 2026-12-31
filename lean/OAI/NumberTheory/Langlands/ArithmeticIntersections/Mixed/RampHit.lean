module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Fulfills
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Scope
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.LayerRamp.Good.RampLaw

/-!
# Ramp identification at contacts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Arith
variable {R : Arith} {X : R.Bundle} {F : GField} {q : Target F X}

def Target.ramp (q : Target F X) (k : ℤ) (h : F.G) : LayerRamp X :=
  ⟨q.mass, q.level k h⟩

theorem Target.Good.ramp (hq : q.Good) (k : ℤ) (h : F.G) :
    (q.ramp k h).Good where
  anti := hq.anti k h
  affine := by
    obtain ⟨b,hb⟩ := hq.affine
    exact ⟨b,hb k h⟩

variable [Full R] [HaveCanSpec] [LMS.RevalueAPI.{0}] [EvalRank]
  {v : R.Place} {e : v.Eval} {p : Nat.Primes} {ι : F →+* Cp p}
  {r : Request F} {s : Stream p v X} {y : AinfC p} {t : ℝ}

theorem Stream.Meets.hit {hx a} (hc : s.Meets e hx ι r q a 0) (hq : q.Good)
    {k h} (ht : a.Touch r ι k h y t) :
    s.act e hx y t = (q.ramp k h).pt e hx t := by
  symm
  apply eq_of_le_of_rk_ge
  · rw [(hq.ramp k h).pt_le_iff e hx ht.mem.1]
    exact fun _ hu => hc.touch ht hu
  · have h1 := hc.rk_eq ht.thick ht.mem
    rw [s.rk_display] at h1
    rw [act, e.rank_pt, (hq.ramp k h).rank e hx ht.mem.1, h1]
    exact le_rfl

theorem Stream.Fulfills.hit (hc : s.Fulfills e ι r q)
    {k h d} (hy : IsRoot y) (ht : 0 ≤ t)
    (hi : r.Hits ι k h y d) (hv : t ≤ r.rate p * d) :
    s.act e hc.pos y t = (q.ramp k h).pt e hc.pos t := by
  obtain ⟨a,hth,hk,ht'⟩ :=
    ((Scope.thick hy).and ((Scope.mem_ks k).and (Scope.mem_J ht))).exists
  exact (hc.meets a).hit hc.good ⟨hth,hk,ht',_,hi,hv⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
