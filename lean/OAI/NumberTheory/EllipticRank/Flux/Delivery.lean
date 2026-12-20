module
public import OAI.NumberTheory.EllipticRank.Flux.Vertical
public import OAI.NumberTheory.EllipticRank.Flux.Template

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

open ScaleSeq
variable [Regime z] {m : Mill z}
namespace Job
variable {p : Job m} {I J : NSA.Obj.{0}} [z.G.Small I] [z.G.Small J]

open HX.Obj
namespace Menu
variable (d : Menu p)

/-- Sector in a compiled-size power with all required intermediate cuts.
The normalized sum (over this menu) of fee gains is controlled exactly. -/
def Delivery (t : Template m.C) :=
  ∃ (I : NSA.Obj.{0}) (_ : compileScale.Small I) (_ : z.G.Small I)
    (s : (p.V.pow I).Sector) (u : t.N → s.obj.Sub),
    Legal u ∧
    (p.deck I).Safe s.lo ∧
    (p.deck I).Safe s.hi ∧
    (∀ i, (p.deck I).Safe (s.up (t.emit u i))) ∧
    t.penalty u ≤ 0 ∧
    1 / tier z 7 ≤ s.obj.dim ∧
    d.D (p.deck I) s.hi - d.D (p.deck I) s.lo ≤ 2*s.obj.dim

namespace Band.Port

attribute [local instance] wire_small
variable {d} {b : d.Band} (w : b.Port)

/-- Template gives a trial on a window with signals Live;
  the aggregate price increase is limited by `Tight.cash` there. -/
theorem delivery (o : XTR.Output w.Deliver) (t : Template m.C) :
    d.Delivery t := by
  obtain ⟨V,P,u,q,l,a,f⟩ := t.lift w.Deliver o
  cases q with
  | @ok A _ r =>
    have lx : b.Tight r.L := r.tight_L
    have hx : b.Tight r.H := r.tight_H
    have v : ¬ XTR.ledgerD.Tiny (b.length r.H - b.length r.L).val := by
      rw [← w.dim_post A hx,← w.dim_post A lx]
      exact r.large
    have lt : b.length r.L < b.length r.H := by xrtrop only [lx.mono hx r.ord,v,coarse]
    refine ⟨A.ix,A.small,wire_small A,r.L.through r.H,u,l,lx.safe_hi,hx.safe_lo.sup lx.safe_hi,
      fun i => ?_,f,?_,?_⟩
    · obtain ⟨x,k,_,_,e⟩ := a i
      apply Eq.mp (congrArg (p.deck A.ix).Safe e)
      change b.Tight x at k
      exact (Tight.safe_lo k).sup lx.safe_hi
    · have h := lx.width hx
      unfold unit at h
      rw [Sector.through_dim]
      xrtrop only [v,h,lt,coarse]
    · rw [Sector.through_dim]
      exact lx.cash hx lt
