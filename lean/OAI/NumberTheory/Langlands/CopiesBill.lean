module

public import OAI.NumberTheory.Langlands.AR.Basic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Series
public import OAI.NumberTheory.Langlands.Resonant
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.AR.Maps
import OAI.NumberTheory.Langlands.AR.ARBill

/-!
# AR bills under repetition
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands
open scoped Ac

variable {J : Type} {n : J → ℝ}

namespace AR

variable (R : AR n) (v : J) {X Y : R.C}

/-- An integral arrow respects posts. -/
theorem post_le_map (H : ℝ) (f : Mor X Y) {x : Score (Sb (R.gen X))}
    {y : Score (Sb (R.gen Y))}
    (h : ∀ t, (R.gen.map f).push (x.ge t) ≤ y.ge t) :
    (((R.win v).map f).seg 0 H).push (R.post v X H x) ≤ R.post v Y H y := by
  rw [Mor.push_le_iff,post]
  refine iSup_le fun t => iSup_le fun ht => ?_
  rw [← Mor.push_le_iff, ← Mor.seq_push, Mor.seg_nat _ le_rfl ht.2, Mor.seq_push]
  exact le_trans (Mor.push_mono _ (R.sp_natural v f (h t) 0 t))
    (le_iSup₂_of_le t ht le_rfl)

theorem bill_iso (e : IsoA X Y) (x : Score (Sb (R.gen X))) (u : Sb (R.gen X)) :
    R.bill v Y ((R.gen.iso e).rankHom.mapScore x) ((R.gen.map e.hom).push u) =
      R.bill v X x u := by
  unfold bill
  congr 1
  funext H
  let E := ((R.winAt v 0 H).iso e).rankHom
  let y := (R.gen.iso e).rankHom.mapScore x
  have h : E (R.post v X H x) = R.post v Y H y := by
    refine le_antisymm ?_ ?_
    · refine R.post_le_map v H e.hom fun t => ?_
      rw [RankHom.ge_mapScore]
      exact le_rfl
    · change _ ≤ ((R.winAt v 0 H).iso e).hom.push _
      rw [IsoA.push_eq_pull,← Mor.push_le_iff]
      refine R.post_le_map v H e.inv fun t => ?_
      rw [RankHom.ge_mapScore]
      change (R.gen.map e.inv).push ((R.gen.map e.hom).push _) ≤ _
      rw [← Mor.seq_push,← AF.map_seq,e.hom_inv,AF.map_aid,Mor.aid_push]
  rw [← h,R.sp_iso]
  change rk (E _ ⊓ E _) = _
  rw [← map_inf,E.rk_apply]
  exact one_mul _

end AR

namespace ArithmeticIntersections.First.Series

variable {I : Type*} [Finite I] (R : AR n) (v : J) {X Y : R.C}

lemma sp_up (S : Series I X Y) (u) (a b) :
    R.sp v ((S.map R.gen).up u) a b =
      (S.map (R.winAt v a b)).up (R.sp v u a b) := by
  apply le_antisymm
  · rw [le_up]
    intro i
    rw [proj_map]
    apply R.sp_natural
    rw [← proj_map]
    exact le_up.mp le_rfl i
  · rw [up_le]
    intro i
    rw [incl_map]
    apply R.sp_natural
    rw [← incl_map]
    exact up_le.mp le_rfl i

lemma post_up (S : Series I X Y) (x : Score (Sb (R.gen X))) (H) :
    R.post v Y H ((S.map R.gen).up.mapScore x) =
      (S.map (R.winAt v 0 H)).up (R.post v X H x) := by
  apply le_antisymm
  · rw [le_up]
    intro i
    rw [proj_map]
    refine R.post_le_map v H (S.proj i) fun t => ?_
    rw [← proj_map,RankHom.ge_mapScore]
    exact le_up.mp le_rfl i
  · rw [up_le]
    intro i
    rw [incl_map]
    refine R.post_le_map v H (S.incl i) fun t => ?_
    rw [← incl_map,RankHom.ge_mapScore]
    exact up_le.mp le_rfl i

lemma bill_up (S : Series I X Y) {x : Score (Sb (R.gen X))} (hx : x.Bounded) (u) :
    R.bill v Y ((S.map R.gen).up.mapScore x) ((S.map R.gen).up u) =
      (Nat.card I : ℝ) * R.bill v X x u := by
  obtain ⟨H,hH,hx⟩ := hx.exists_inRange
  rw [R.bill_eq v X hH hx.2, R.bill_eq v Y hH ?_]
  rw [post_up, sp_up, ← map_inf, RankHom.rk_apply, scale]
  simpa using ((S.map R.gen).up.mapScore_mono hx.2)

end ArithmeticIntersections.First.Series
end OAI.NumberTheory.Langlands
