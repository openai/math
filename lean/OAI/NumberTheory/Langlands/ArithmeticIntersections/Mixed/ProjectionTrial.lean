module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.TrialProject
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Stream.Shines.Screen
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Target.Good.Fee
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.PushLevel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Taper
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Hub.Rich.GoodTaper
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.LevelLaws
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Request.Shape

/-!
# Projection and taper removal
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Arith

variable [HaveCanSpec] [EvalRank]

theorem Offers.cut_taper [LMS.RevalueAPI.{0}] {B : Base} [Full B.R] {T : PlaceTower}
    {m : Marking B} {K w} {x : Hub B.R} (hx : x.Rich B.pal K 1 w)
    {p : Nat.Primes} {F : GField} (hF : F ∈ K) {ι : F →+* Cp p}
    {r : Request F} {u : Taper} (hu : u.Fits r p w) {a}
    (h : Offers m T ι r (x.taper p r u) a 0) :
    Offers m T ι r (x.target p r) a (u.fee r) := by
  have hz := Taper.Fits.zero.mpr hu.toFits
  have eq : x.taper p r 0 = x.target p r := by
    unfold Hub.taper Hub.target
    congr
    · rw [hz.mass_of_le_one (by norm_num : (1:ℝ)/2 ≤ 1)]
      change 0 + _*0 + (1 - _*0)*_ + _ = _
      unfold Request.mean
      ring
    · funext k g i
      exact x.zero_level hx.works.toValid r p k g i
  rw [← eq]
  obtain ⟨s,hs⟩ := h
  refine ⟨s,hs.pos,?_,hs.visible⟩
  intro e he
  rw [← hu.fee_eq]
  apply (hx.good_taper hF hu).switch (hx.good_taper hF hz) (hx.good_taper hF hu.filled)
    _ _ (hs.meets he)

  · exact fun k g i hi => sup_le_sup le_rfl
      ((hx.works.active hF).toIsSlots.mono (hu.piece_le_filled k g hi.1.le))
  · intro k g i _
    change x.level 0 r p k g i ≤ x.level _ _ _ _ _ _
    rw [Hub.zero_level hx.works.toValid, Hub.level, Taper.filled_piece]
    exact le_sup_right

theorem trialProject [WithLine] [Rack.NatTransferWorks.{0,0}] : TrialProject where
  project := by
    intro _ B _ _ T m hm W w K x hx i hi p F hF ι r _ u hu ht a b hw q
    have src := hu.source hi ht
    have tgt := hu.projected
    have hr := hx.child_rich hi
    refine Offers.cut_taper hr hF tgt ?_
    obtain ⟨s,hs⟩ := q
    let f := x.proj i
    have hz : 0 < (x.child i).X.rank := by
      rw [hr.works.rank, one_mul]
      exact tgt.toFits.width_pos
    have g {e} (he : B.Matches T e ι) :
        (s.push _ f).Shines m e ι r ((x.child i).taper p r u.dropped) a := by
      have h : s.Shines m e ι r (x.taper p r u) b :=
        ⟨hs.pos, hx.rich.good_taper hF src, hs.meets he, hs.visible he⟩
      have : ((Palettes.P B.pal).spec p).Good := by
        change (B.prime p).canSpec.Good
        infer_instance
      exact h.project hz f (hm p) hw (hr.good_taper hF tgt) fun k g _ ht' i h =>
        hx.push_sp_level hu hi ht k g hF ⟨h.1.le, h.2⟩ ht'
    exact ⟨s.push _ f, hz, fun he => (g he).meets, fun he => (g he).visible⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
