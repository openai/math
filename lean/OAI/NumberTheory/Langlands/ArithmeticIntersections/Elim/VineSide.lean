module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Vine
import OAI.NumberTheory.Langlands.RankLipScore
import OAI.NumberTheory.Langlands.RankedMoments

/-!
# Vine equations through kernels and quotients
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim

open scoped Ac
open MeasureTheory

private theorem equal {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
    (a b : Score2 L) (hc : a ≤ b ∨ b ≤ a) (hm : a.mean = b.mean) :
    a = b := by
  apply Score2.toScore_injective
  rcases hc with h|h
  · exact Score.eq_of_le_of_mean_ge a.l2.l1 b.l2.l1 h hm.ge
  · exact (Score.eq_of_le_of_mean_ge b.l2.l1 a.l2.l1 h hm.le).symm

open Tile

section
variable {O : Arith} {I : O.B → Type} {x : Run I} {h : Hub O} {H K : h.R.G}
  {s : Sheet h.F I H} {r : Reach x h @s} {A : O.B}

private theorem step (m : Mirrors r A)
    {t : Sheet h.F I K} (r' : Reach x h @t)
    (f : RankLip (Sb (H ⊗ₒ h.F A)) (Sb (K ⊗ₒ h.F A)))
    (hs : ∀ i : I A, f (s i) = t i)
    (hc : ∀ z w, f.mapScore2 (z + w) ≤ f.mapScore2 z + f.mapScore2 w ∨
      f.mapScore2 z + f.mapScore2 w ≤ f.mapScore2 (z + w))
    (hf : ∀ u : Vine x A, u.Safe →
      Flat h.F (f.mapScore2 (u.read r)) ∧ (f.mapScore2 (u.read r)).mean = 0) :
    Mirrors r' A := by
  have e {u : Vine x A} (hu : u.Safe) : f.mapScore2 (u.read r) = u.read r' := by
    induction hu with
    | atom a =>
      refine Score2.ext (funext fun b => ?_)
      rw [Vine.read, Vine.read, RankLip.toScore_mapScore2, RankLip.ge_mapScore,
        Leaf.ge_read, Leaf.ge_read, hs]
    | @add u v hu hv h ih jh =>
      have := (hf _ (.add hu hv h)).2
      rw [Vine.read] at this
      rw [Vine.read, Vine.read, ← ih, ← jh]
      refine equal _ _ (hc _ _) ?_
      rw [this, Score2.toScore_add,
        Score.mean_add (Score2.l2 _).l1 (Score2.l2 _).l1,
        (hf u hu).2, (hf v hv).2, add_zero]
  exact {
    flat hu := by rw [← e hu]; exact (hf _ hu).1
    eq hu hv hz := by rw [← e hu, ← e hv, m.eq hu hv hz] }

end

section
variable {C : Ac} [Abel C] [Measured C] {X Y : C} {g : Mor X Y}

private noncomputable def up (e : g.Epic) : RankLip (Sb X) (Sb Y) where
  toFun := g.push
  monotone := g.push_mono
  map_bot := g.push_bot
  map_top := g.push_top.trans e.range
  bound := by
    refine ⟨1, zero_le_one, fun p q le => ?_⟩
    have z := g.gap_push q p
    rw [one_mul]
    rwa [gap, gap, inf_eq_right.mpr (g.push_mono le), inf_eq_right.mpr le] at z

private noncomputable def down (m : g.Monic) : RankLip (Sb Y) (Sb X) where
  toFun := g.pull
  monotone := g.pull_mono
  map_top := g.pull_top
  map_bot := g.pull_bot.trans m.ker
  bound := by
    refine ⟨1, zero_le_one, fun p q le => ?_⟩
    have z := g.gap_pull q p
    rw [one_mul]
    rwa [gap, gap, inf_eq_right.mpr (g.pull_mono le), inf_eq_right.mpr le] at z

variable [LengthComplete C]

private theorem up_add (e : g.Epic) (z w : Score2 (Sb X)) :
    (up e).mapScore2 (z + w) ≤ (up e).mapScore2 z + (up e).mapScore2 w := by
  change (up e).mapScore (_ + _) ≤ (up e).mapScore _ + (up e).mapScore _
  apply Score.le_iff_gt.mpr
  intro t
  rw [RankLip.gt_mapScore, Score.gt_add, Score.gt_add]
  apply Mor.push_le_iff.mpr
  exact iSup₂_le fun p lt => Mor.push_le_iff.mp (((up e).map_inf_le _ _).trans
    (le_iSup₂_of_le p lt le_rfl))

private theorem down_add (m : g.Monic) (z w : Score2 (Sb Y)) :
    (down m).mapScore2 z + (down m).mapScore2 w ≤ (down m).mapScore2 (z + w) := by
  change (down m).mapScore _ + (down m).mapScore _ ≤ (down m).mapScore (_ + _)
  apply Score.le_iff_gt.mpr
  intro t
  rw [RankLip.gt_mapScore, Score.gt_add, Score.gt_add]
  refine iSup₂_le fun p lt => le_trans (g.pull_inf _ _).ge ?_
  exact g.pull_mono (le_iSup₂_of_le p lt le_rfl)

end

variable {O : Arith} {I : O.B → Type} {x : Run I} {h : Hub O} {H K : h.R.G}
  {s : Sheet h.F I H} {r : Reach x h @s} {A : O.B}

theorem Mirrors.back (m : Mirrors r A)
    (f : Mor K H) (mf : f.Monic) (hr : FitsRange s x.plan f) :
    Mirrors (r.back f mf hr) A := by
  let d := down (wr_monic h.F mf A)
  apply step m _ d (fun _ => rfl) (fun z w => .inr (down_add _ z w))
  intro u hu
  have te {B : O.B} (p : h.Cut K B) :
      test h.F (d.mapScore2 (u.read r)) p =
        test h.F (u.read r) (send h.F f p) := by
    rw [(test_density ..).2, (test_density ..).2]
    refine integral_congr_ae (.of_forall fun t => ?_)
    rw [density, density, ← send_rect_back, rk_send h.F mf, rk_send h.F mf]
    rfl
  rw [← test_unit h.F, te]
  refine ⟨fun p => ?_, m.equality hu (hr _)⟩
  rw [te]
  exact m.flat hu _

theorem Mirrors.send (m : Mirrors r A)
    (f : Mor H K) (ef : f.Epic) (hk : FitsKernel s x.plan f) :
    Mirrors (r.send f ef hk) A := by
  let d := up (wr_epic h.F ef A)
  apply step m _ d (fun _ => rfl) (fun z w => .inl (up_add _ z w))
  intro u hu
  have te {B : O.B} (p : h.Cut K B) :
      test h.F (d.mapScore2 (u.read r)) p =
        test h.F (u.read r) (Tile.back h.F f p) := by
    obtain ⟨i,e⟩ := test_density h.F (d.mapScore2 (u.read r)) p
    obtain ⟨j,e'⟩ := test_density h.F (u.read r) (Tile.back h.F f (A := B) ⊥)
    rw [← add_zero (test _ _ p), ← m.equality hu (hk B), e, e',
      ← integral_add i j, (test_density ..).2]
    refine integral_congr_ae (.of_forall fun t => ?_)
    dsimp only
    rw [density, density, density, ← send_rect_count h.F f _ p, rk_back h.F ef p, add_mul,
      sub_add_sub_comm, ite_add_ite, add_zero]
    rfl
  rw [← test_unit h.F, te, Tile.back, Mor.pull_top]
  refine ⟨fun p => ?_, m.equality hu r.good.top⟩
  rw [te]
  exact m.flat hu _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim
