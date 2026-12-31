module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Stream.Meets.PlayHarm
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.RampHit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Stream.Rise
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking.Canopy
public import OAI.NumberTheory.Langlands.Jensen.MarkOn
public import OAI.NumberTheory.Langlands.Rack.NatTransfer
import OAI.NumberTheory.Langlands.JensenMarks
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.RootBasic
import OAI.NumberTheory.Langlands.Tilt.TiltClosed
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.FlowTrial

/-!
# Criterion for exact contact and visibility at one evaluation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Stream
open Arith BLine Filter

variable [LMS.RevalueAPI.{0}] {B : Base} {p : Nat.Primes} {F : GField}
  {X : B.R.Bundle} {s : Stream p (B.prime p) X} {m : Marking B}
  {e : (B.prime p).Eval} {ι : F →+* Cp p} {r : Request F}
  {q : Target F X} {a b : Scope}

structure Shines (s : Stream p (B.prime p) X) (m : Marking B) (e : (B.prime p).Eval)
    (ι : F →+* Cp p) (r : Request F) (q : Target F X) (a : Scope) : Prop where
  pos : 0 < X.rank
  good : q.Good
  meets : s.Meets e pos ι r q a 0
  visible : s.Visible e pos a (m p e)

theorem Shines.steady (h : s.Shines m e ι r q a) : s.Steady e h.pos ι r a :=
  fun _ _ _ _ hy hy' hc ht hv => congrArg Weight.val (h.meets.close hy hy' hc ht hv)

variable [Full B.R] [HaveCanSpec] [EvalRank] [WithLine] [Rack.NatTransferWorks.{0,0}]

theorem shines (hm : m.CanopyAt p) (hw : Widen r ι a b)
    {hx} (hs : s.Steady e hx ι r b)
    (hsign : ∀ {S U} {c : Cue p}, Study.Domain S U → c.Good S U b →
      Jensen.SignedOn e.system U (m p e S U) .pos (s.play e hx c))
    (hq : q.Good)
    (hh : ∀ {k h y t}, b.Touch r ι k h y t →
      s.act e hx y t = (q.ramp k h).pt e hx t) :
    s.Shines m e ι r q a := by
  have hj := hm.joint
  have h : s.Meets e hx ι r q a 0 := by
    refine hw.contact _ ?_ (tests_display hs (fun hU hc =>
      (hsign hU hc).rank hU.isOpen (hj e hU)) _) ?_
    · intro _ _ _ _ hy hy' hc ht hv
      exact Weight.ext (hs (hy.mono hw.le.1) (hy'.mono hw.le.1) hc (Scope.sub hw.le ht) hv)
    · intro k g y t ht
      have hu := hq.ramp k g
      constructor
      · rw [display_rank, hh ht, hu.rank e hx ht.mem.1, mul_div_cancel₀ _ hx.ne']
        rfl
      · exact (hu.pt_le_iff e hx ht.mem.1).mp (hh ht).ge
  refine ⟨hx,hq,h,?_⟩
  intro S U hU c hc
  have max := hm e hU
  have back : Jensen.markedOn e.system U (m p e S U) ≤ m p e S U :=
    max.2 (max.1.markedOn hU.isOpen) (fun _ _ h => max.1.markOn h)
  exact back _ ((hsign hU (hc.mono hw.le)).markOn (Meets.harm h hU hc))

end Stream

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
