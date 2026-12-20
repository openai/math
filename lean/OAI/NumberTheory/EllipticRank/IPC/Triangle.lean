module

public import OAI.NumberTheory.EllipticRank.IPC.Mist

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.IPC
open Gems _root_.OAI.NumberTheory.EllipticRank.Inv LEX LEX.Env
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test Read)
open scoped Classical
open Inv.Palette Inv.Palette.Wallet
open Trace

namespace Expedition
variable {E : Env} {P : Palette} {D : Expedition E P}

lemma stamp_good {τ : E.Trace} {X Y : Exact E.Ω}
    (g : τ.Good X) (e : Y.stamp 0 = X.stamp 0) : τ.Good Y :=
  g.transfer (.blind e.le) (.blind e.ge)

lemma triangle {τ : E.Trace} {F : Type} [AddCommGroup F] {x y z : E.Ω → F}
    {A G : Exact E.Ω} (s : A.stamp 0 = A)
    (e : G = A + tap z) (g : τ.Good G) (lx : τ.Live A x) (ly : τ.Live A y) :
    τ.H G (x-y) ≤ τ.H G (z-x) + τ.H G (z-y) + τ.p (A + tap z (-1)) := by
  subst G
  have lz : τ.Live (A + tap z) z := .le Test.snd_le
  have p : τ.Live (A + tap z) (z-x) := Live.map₂ lz (lx.up Test.fst_le) (· - ·)
  have q : τ.Live (A + tap z) (z-y) := Live.map₂ lz (ly.up Test.fst_le) (· - ·)
  have r : τ.Live A (x-y) := Live.map₂ lx ly (· - ·)
  have L := (g.H_bid (Live.pair p q)).mono (g.H_pair p q)
  rw [Test.add_stamp,s] at L
  have N : τ.Bid none (A + tap z (-1)) _ :=
    (stamp_good g (by simp)).bid
  have N := N.free (Live.at_depth r 0) (s.le.trans Test.fst_le)

  have N := N.free (Live.at_depth p (-1)) (by
    simp only [Test.add_stamp,Test.exact_stamp]
    exact (add_le_add ((Test.stamp_le_stamp _ (by norm_num : (-1:ℝ) ≤ 0)).trans s.le)
      le_rfl).trans Test.fst_le)
  let J := A + tap (x-y) 1 + tap (z-x) 0
  have B := L.stitch (E := E) (v := none) (T := J) N (by
    refine Test.Stitch.add (.add (.retain_plain (by skim) (by rw [s]; skim)) ?_) ?_
    · refine Test.Stitch.tap 1 0 ?_ (by skim) (by norm_num)
      apply le_trans _ Test.snd_le
      refine Test.exact_le.mpr (fun _ _ t => ?_)
      rw [show x-y = (z-y) - (z-x) by abel]
      exact congrArg (fun p => p.2 - p.1) (t.eq le_rfl)
    · refine Test.Stitch.tap 1 (-1) ?_ Test.snd_le (by norm_num)
      apply le_trans _ Test.snd_le
      exact Test.exact_le.mpr (fun _ _ t => congrArg Prod.fst (t.eq le_rfl)))
  have B := B.free (Live.at_depth lx 0) (by rw [s]; unfold J; skim)
  refine (B.down ?_).boundH g (r.up Test.fst_le)
  rw [Test.add_stamp,s,Test.exact_stamp]
  unfold J
  exact Test.both (Test.both (by skim) (Test.tap_of_sub x (by skim) (by skim))) (by skim)

end Expedition
end OAI.NumberTheory.EllipticRank.IPC
