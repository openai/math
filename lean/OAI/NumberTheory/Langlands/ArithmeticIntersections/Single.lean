module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.BenchSurvey
public import OAI.NumberTheory.Langlands.Generators
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Pave.Score
import OAI.NumberTheory.Langlands.RankHomScore
import OAI.NumberTheory.Langlands.Score.ScoreAffine

/-! # Single-color simplex of slope zero -/

set_option autoImplicit false
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open First Pave

namespace Bench.Valid

variable {F : GField} {L K S : Type}
    [CompleteLattice L] [Ranked L] [CutOK L]
    [CompleteLattice K] [Ranked K] [CutOK K]
    {r w : ℝ} {D : Reed F L} {g n : ℕ}
    {b : Bench g n S K} {d : Block}

public lemma single (hb : b.Valid (w * F.d)) (hr : D.Valid r w) (R : RankHom L K) (c : F.G)
    (he : ∀ d : Block, d.Weak (w * F.d) → b.P.rect d = R (D.slot (d.profile c)))
    (hd : d.Good (w * F.d)) (s) :
    b.P.simplex d s 0 = R.mapScore (D.ramp (d.profile c)) := by
  let f := R.mapScore (D.ramp (d.profile c))
  have ran : f.InRange 0 1 := hr.ramp_range.mapScore R
  have age {a u} (ha : 0 < a) (hu : u ∈ Set.Icc 0 d.h) (e : 1 - u / d.h = a) :
      b.P.rect (d.age u) = f.ge a := by
    unfold f
    rw [RankHom.ge_mapScore, hr.ge_ramp (Block.profile_step _) ha,
      he _ (hd.weak.age hu), ← e, sub_sub_cancel]
    congr 2
    ext z
    simp only [Block.profile,Block.age,Profile.smul_apply,Profile.colored,Profile.coe_bar,
      max_eq_left hu.1,max_eq_left hd.h_pos.le,
      Real.coe_toNNReal _ (div_nonneg hu.1 hd.h_pos.le),Set.indicator]
    split
    · exact (div_mul_cancel₀ _ hd.h_pos.ne').symm
    · rw [mul_zero]
  refine le_antisymm (b.P.simplex_le ran.1 ?_) ?_
  · intro u hu y _
    simp only [affine, Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero]
    rcases le_or_gt (1 - u / d.h) 0 with h | h
    · exact le_trans (by simp [h]) (ran.1 _)
    rw [← age h hu rfl]
    exact b.P.tile_le_rect ..
  · rw [hb.simplex_zero hd.weak]
    intro a
    rcases le_or_gt a 0 with ha | ha
    · exact le_trans (by simp [ha]) ((b.P.ramp_inRange _).1 _)
    rcases lt_or_ge 1 a with ha' | ha'
    · exact le_trans (ran.2 _) (by simp [ha'.not_ge])
    have hu : (1-a)*d.h ∈ Set.Icc 0 d.h := ⟨mul_nonneg (by linarith) hd.h_pos.le,
      mul_le_of_le_one_left hd.h_pos.le (by linarith)⟩
    have e : 1 - ((1-a)*d.h) / d.h = a := by field_simp [hd.h_pos.ne']; ring
    exact (age ha hu e).symm.trans_le ((b.P.rect_le_ramp hu).trans
      ((b.P.ramp d).ge_antitone e.ge))

end Bench.Valid
namespace First.Machine

noncomputable section

/-- Weight score normalized to unit duration. -/
@[expose] public def tone {o : OrdFrame} {T : PlaceTower} (M : Machine o T)
    (F : GField) (m : o.Axes) (W : o.Width) (p : Nat.Primes) :=
  ((M.reed F m W).weight p W.w).scale W.w⁻¹

end
end First.Machine

namespace Survey.Valid

variable {o : OrdFrame} {T : PlaceTower} {M : Machine o T} {F : GField}
    {m : o.Axes} {W : o.Width} {g : ℕ} {P : Survey M F m W g}

variable (t : P.Valid) (hr : (M.reed F m W).Valid (m.r F) W.w)
include t hr

public lemma ramp {d : Block} (hd : d.Good (W.w * F.d)) (c : F.G) :
    P.Tested ((M.reed F m W).ramp (d.profile c)) :=
  ⟨c,d,0,hd,le_rfl,t.plot.mono fun n hp =>
    ⟨((P n).b c).opp, ((hp.bench c).single hr _ _ (hp.rect c) hd _).symm⟩⟩

public lemma admits {N : Type} [CompleteLattice N] [Ranked N] [CutOK N]
    (Q : ScorePair (M.Slab F m W) N) (tests : ∀ f, P.Tested f → ∃ y, Q.rel f y)
    (tones : ∀ p, ∃ y, Q.rel (M.tone F m W p) y) :
    (M.reed F m W).Admits Q := by
  apply hr.admits_of_generators Q (d := 0.54) (by norm_num)
  · intro a ℓ v hℓ hs hv h c
    have hd : (Block.mk a ℓ v).Good (W.w * F.d) :=
      ⟨hℓ,hv,hs.le,h.le.trans (le_mul_of_one_le_right hr.w_pos.le
        (by exact_mod_cast F.d_pos))⟩
    exact tests _ (t.ramp hr hd c)
  · intro p
    obtain ⟨_,hy⟩ := tones p
    have e : (M.tone F m W p).scale W.w = (M.reed F m W).weight p W.w :=
      Score.ext (funext fun x => by
        rw [Machine.tone, Score.ge_scale _ hr.w_pos, Score.ge_scale _ (inv_pos.mpr hr.w_pos),
          div_div, mul_inv_cancel₀ hr.w_pos.ne', div_one])
    exact ⟨_, e ▸ hy.scale W.w⟩

end Survey.Valid
end OAI.NumberTheory.Langlands.ArithmeticIntersections
