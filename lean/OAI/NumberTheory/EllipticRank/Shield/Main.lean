module

public import OAI.NumberTheory.EllipticRank.Shield.Split
public import OAI.NumberTheory.EllipticRank.Desk.History
public import OAI.NumberTheory.EllipticRank.Low.Cross

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Shield
open NSA Growth HX Pas
set_option synthInstance.maxSize 4096

open OAI.NumberTheory.EllipticRank Low

namespace Reduce
variable {z : Plates false} {s : Scope z.toParams} {b : KitParts s.drop} [HIdx z.L]

local instance (s : Scope z.toParams) (b : KitParts s.drop) : HIdx b.out.L :=
  inferInstanceAs (HIdx z.L)

variable (t : Deck b.out)

def up : Deck z := { t with }

variable (F : Render z s b)
variable (a : Stencil) [z.G.Small a.I] [b.out.G.Small a.I]

lemma cost : F.tune.Span ((up t).cost a) (t.cost a) := by
  rw [Deck.cost, Deck.cost, (up t).scan_rank, t.scan_rank]
  let : s.L.Small a.I := inferInstanceAs (b.out.G.Small a.I)
  refine Portal.pi_rank (a := F.Y t.s t.p .canon)
    (b := fun i => F.Y (t.out a i) t.p .canon) (fun i => ?_)
  exact (F.resY _ _ _ _).comp ((F.fly _ _ _ _ _).comp (F.fly _ _ _ _ _))

lemma fee : F.tune.Span ((up t).fee a) (t.fee a) := by
  rw [Deck.fee, Deck.fee, (up t).scan_rank, t.scan_rank]
  let : s.L.Small a.I := inferInstanceAs (b.out.G.Small a.I)
  refine Portal.pi_rank (a := F.Y t.s t.p .canon)
    (b := fun i => F.Y (t.out a i) t.p .canon) (fun i => ?_)
  exact (F.resY _ _ _ _).comp
    ((F.fly _ _ _ _ _).comp ((F.fly _ _ _ _ _).comp ((F.fly _ _ _ _ _).comp ((F.fly _ _ _ _ _).comp (F.fly _ _ _ _ _)))))

include F in
lemma balance (h : (up t).Balance) : t.Balance := by
  intro p lo hi i j below above
  have loS : z.G.Small lo.I := i.mono s.le
  have hiS : z.G.Small hi.I := j.mono s.le
  exact (fee t F lo).le (cost t F hi) (h p lo hi below above)

end Reduce

theorem wear {y : Trial true} (h : History y) : Wear y.toPlates := by
  obtain ⟨z,root,r,span,s,b,F,pages,rfl,gau,split,mod,test⟩ := h
  refine Deck.wear_of_balance (z := b.out) ⟨mod,test⟩ ?_
  intro idx t
  let : HIdx z.L := idx
  let : HIdx (r.trial span).L := idx
  apply Reduce.balance _ F
  exact Split.balance _ gau ⟨mod.mono s.le,test⟩ split
