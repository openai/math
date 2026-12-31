module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Reel.Grade
public import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ReadChamber
import OAI.NumberTheory.Langlands.PP.TrackBasic

/-!
# Grades from chambers
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox


open ArithmeticIntersections Arith

variable {R : Ac.{0}} [Tensor R] {S : WireSys R}
    [RankQuotients.{0}] [ChamberGrade]
    {A : Arith} {v : Place A}

lemma chamber_strips (e : v.Eval) (s : Specialization v) [s.Good]
    {F : TFun R A.B} (f : S.Emb (A.wireOver F)) :
    Reel.Strips (WinRead.chamber e s f) where
  strip {d D a b} hd ha hb he U := by
    have wd : a + width (-d) 0 = b := by
      unfold width; rw [zero_sub,neg_neg,max_eq_left hd.le]; linarith
    have le : a + width (-d) 0 ≤ width (-D) 0 := by
      rw [wd,width,zero_sub,neg_neg]
      exact hb.trans (le_max_left ..)
    obtain ⟨T,i,h⟩ := e.exists_grade ha le
    let P := e.chamber (-d) 0
    let Q := e.chamber (-D) 0
    let m : LatticeHom (P.pred (F U)) (Q.pred (F U)) :=
      { toFun := fun x => (i x).val
        map_sup' := fun x y => congrArg (fun x : T.rankPP.pred (F U) => x.val) (i.app_sup x y)
        map_inf' := fun x y => congrArg (fun x : T.rankPP.pred (F U) => x.val) (i.app_inf x y) }
    have bot : m ⊥ = T.lo (F U) := congrArg (fun x : T.rankPP.pred (F U) => x.val) i.app_bot
    have top : m ⊤ = T.hi (F U) := congrArg (fun x : T.rankPP.pred (F U) => x.val) i.app_top
    have step (x : P.pred (F U)) (y) (hx : i x = T.grade y) :
        m x = m ⊤ ⊓ (y ⊔ m ⊥) := by
      rw [bot, top, inf_comm]
      exact (congrArg (fun x : T.rankPP.pred (F U) => x.val) hx).trans (T.val_grade' y)
    rw [h.hi] at top
    rw [h.lo,wd] at bot
    refine ⟨⟨m,bot,top,?_,fun x => step _ _ (h.atSp s (f x)),?_⟩⟩
    · intro x y
      have eq : gap (i x) (i y) = gap x y :=
        congrArg₂ (· - ·) (i.len_app x) (by rw [← i.app_inf]; exact i.len_app _)
      exact (T.length_gap Q.len (i x) (i y)).symm.trans eq
    · intro t
      rw [add_comm t a]
      exact step _ _ (h.mark t (F U))

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
