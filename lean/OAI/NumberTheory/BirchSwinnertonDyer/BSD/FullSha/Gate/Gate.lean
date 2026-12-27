module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.CoreDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Good
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.GateScore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.ChargeDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Output
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Sections
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Saturation

/-! # Passing gates through charge and tape -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.MonoidalCategory
open BSD.SharedCat BSD.P2 BSD.P2.H

namespace BSD.FullSha.Gate
variable {A : Arith} {V M : A.C} {u : Gate V M}

lemma preserves_level_hn [TensorSlope A] [Bundle V] [Neutral M]
    {ι : Type*} [Fintype ι] (R : Region A ι) {F : ι → SimpleScore (Cut V)}
    (hr : ∀ i, (F i).Rational) (h : ∀ i, u.Fixes (F i)) (s : ℝ) :
    u.Preserves ((R.hn F).level s) := by
  let G (i : ι) := (F i).cylL M
  have e : R.hn G = (R.hn F).leftCy M := by
    simpa only [G, SimpleScore.tensor_zero, Region.hn_zero, pitch_neutral, Score.boxtimes_zero]
      using R.hn_tensor hr (Y := M) (fun _ => SimpleScore.rational_zero)
  have hg (i) : (G i).Rational := (hr i).cylL _
  apply preserves_of_le
  rw [← Score.level_leftCy, ← e]
  exact R.push_hn_le hg hg u.hom (fun i t => (h i t).eq.le) s

lemma Preserves.Γ [Shifts A] [H.Good A] {T : Tape A} [T.Good]
    [Neutral V] [Neutral M] {K : Level} {X : Cut V}
    (h : u.Preserves X) (hx : T.Core K X) (a : ℝ) :
    (u.before _).Preserves (T.Γ a X) := by
  apply preserves_of_le
  let α := α_ (T.obj a) V M
  change pushCut (α.hom ≫ (_ ◁ u.hom) ≫ α.inv) (cylL _ M) ≤ _
  rw [pushCut_comp, pushCut_comp, ← hx.Γ_cylL]
  have h' : pullCut u.hom (cylL X M) = cylL X M := h.pull_eq
  have he : pushCut (_ ◁ u.hom) (T.Γ a (cylL X M)) ≤ T.Γ a (cylL X M) := by
    rw [pushCut_le_iff, ← (hx.cylL M).Γ_pull, h']
  refine (pushCut_mono _ he).trans ?_
  rw [hx.Γ_cylL, ← pushCut_comp, α.hom_inv_id, pushCut_id]
  exact le_rfl

end BSD.FullSha.Gate

end OAI.NumberTheory.BirchSwinnertonDyer
