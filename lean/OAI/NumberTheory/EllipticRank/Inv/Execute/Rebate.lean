module

public import OAI.NumberTheory.EllipticRank.Inv.Execute.Batch
public import OAI.NumberTheory.EllipticRank.Inv.Execute.Target

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E} {B : P.Book}

namespace Seal
variable {s : Seal W B} {x : State W}

variable (s) (r : B.Play) (k : ℕ) (pad : SlotList P.C.Tok) (v : Option P.K.V)

/-- Rebate probe up to block equivalence. -/
def testPile (q : P.Op) : Pile P.W.Sym (P.K.ports v) :=
  (q.b.proj 0 P.s.B).pile

theorem job_test (j : B.Job true) :
    testPile v (s.job j) = Pile.map s.mask.play (j.ask v).val.pile := by cases j; rfl

theorem heat_jobs :
    (s.heat (k • (r.row v).bag)).pile =
      k • (r.job true).total (fun j => testPile v (s.job j)) := by
  rw [heat,Block.map_pile,Book.scene_pile,map_nsmul,map_nsmul,Book.pile_bag,Block.pi_pile,map_sum]
  refine congrArg (k • ·) (Finset.sum_congr rfl (fun _ _ => ?_))
  exact (s.job_test v _).symm

/-- Reference contexts of padding. -/
def padding : Ctx P.W.Sym := .pi fun j => (s.carry (pad.slot j)).b.ctx

private theorem noop_pi {ι : Type} [Fintype ι] (c : ι → Ctx P.W.Sym) :
    Block.Same (P := P.K.ports v) (.pi (fun j => .noop (c j))) (.noop (.pi c)) := by
  refine Block.Same.of_eq (.refl (.pi c)) (fun _ => rfl) ?_
  change (∑ _j : ι, (0 : Test (P.K.ports v) (Ctx.pi c).Ω)) = 0
  simp

theorem pad_test :
    (Block.noop (s.padding pad)).pile = pad.total (fun t => testPile v (s.carry t)) := by
  rw [padding,← Block.pile_eq.mpr (noop_pi v _),Block.pi_pile]
  exact Finset.sum_congr rfl (fun _ _ => (Block.pile_eq.mpr (Bundle.proj_empty ..)).symm)

/-- Fast batch probe: juxtapose ray batch probes; padding slots idle (empty image). -/
theorem batch_test :
    ((s.batch r true k pad).b.proj 0 P.s.B).Same
      ((s.heat (k • (r.row v).bag)).prod (.noop (s.padding pad))) := by
  refine (Bundle.proj_fuse
    (fun j => (s.piece ((rack r true k pad).slot j)).b) P.s.B).trans ?_
  rw [← Block.pile_eq,Block.pi_pile,Block.prod_pile,heat_jobs,pad_test]
  exact SlotList.total_deck k (r.job true) pad (fun t => testPile v (s.piece t))

variable {s r}

/-- Fast: thus reference rebate meets scaled target. Slow: rebate nonnegative. -/
theorem Near.rebate (n : s.Near x) (t : r.Threat E) (fast : Bool)
    (lo : P.s.T^12 ≤ k) (hi : k ≤ P.s.T^30) (g : s.Frame (s.batch r fast k pad).b) :
    (if fast then k * s.target r x else 0) ≤
      x.w.q.rebate P.s.B (s.batch r fast k pad).b := by
  cases fast
  · exact x.sound.rebate_nn _ (g.has n) _
  · refine n.target_batch t lo hi _ (fun v => ?_)
    have eq := s.batch_test r k pad v
    exact (eq.cost x.sound.invariant).trans
      (x.sound.noop _ _ _ ((g.has n).of_bag eq.bag.symm))

end Seal
end OAI.NumberTheory.EllipticRank.Inv.Palette
