module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Socket

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Ignite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Negative.Reveal

/-!
# Detection at finite stages
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P3.Raw.Sheet
open SharedCat Stars P4 Common Beacon

variable {C : Context} (D : Sheet C) {J : Finset ℝ}

lemma shines (e : Insertion (Valid C) J) (h : Plump D.width e) (M : FAb) :
    Light (D.sconce e M) := by
  let F := Log.RawOver.forget ⊤ ⋙ C.R.eval.obj M.obj
  have n := D.negative e h
  have val := D.flush_valid e
  let w := D.sconce e M
  let z := n.static val
  let b v k l : n.TagB val F (w.B v k l) v k l :=
    { tag := fun s => ⟨fun _ _ => trivial,D.evalB (e.stars.obj s).val M v k l⟩
      moves := fun _ _ g => ⟨fun _ _ => trivial,
        shift_evalB M ((z.fits g v).refl k) ((z.fits g v).refl l)⟩ }
  let hi a (ha : Wide.HighAt (D.cresset e M) a) s :=
    (D.high_iff (e.stars.obj s).val M a).mp (ha s)
  let t a ha : n.TagE val F (w.E a ha) a :=
    { hi := hi a ha
      tag := fun s => ⟨fun _ _ => trivial,D.evalE (e.stars.obj s).val M a⟩
      moves := fun _ _ g => ⟨fun _ _ => trivial,
        shift_evalE M (hi a ha _) (hi a ha _) ((z.fits g).refl a)⟩ }
  constructor
  · exact fun v k l i lt => ((b v k l).exact le_top i lt).exactAt.isZero_homology
  · exact fun a ha i lt => ((t a ha).exact le_top i lt).exactAt.isZero_homology
  · intro v a ha
    obtain ⟨l,d⟩ := (t a ha).detect le_top v
    refine ⟨l,d _ rfl (b ..) (w.read v l ha le_rfl) (fun s => ?_) _ le_rfl⟩
    exact ⟨fun _ _ => trivial,D.read_evalB (e.stars.obj s).val M v l (ha s) le_rfl⟩

end BSD.P3.Raw.Sheet

end OAI.NumberTheory.BirchSwinnertonDyer
