module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.ActAccess
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Prism
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Act

/-!
# Root-place projectors
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Raw

open P2 P4
variable {C : Context}

namespace Sheet

variable (D : Sheet C) (a : Spokes) (M : FAb)
    (v : Place ℚ) (U : Zones v) (k l : ℝ)

/-- The projector on Laurent expansions is given by the label action. -/
lemma act_spot (a : Wheel C (.laur v)) :
    D.act a (spot M v U a.val.root) = (D.eye a.val M v U).mapL := by
  rw [act_eq]; exact (D.says_words a (spot_label M v U a.val.root_mem)).unique (D.says_gaze a M U)


open Common

noncomputable abbrev shadeJ :=
  (D.eye a M v U).mapJ ((D.eye_fits a M v U).refl k)

@[reassoc] lemma shadeJ_π :
    D.shadeJ a M v U k ≫ ((D.wide a M).band v).jetπ k l =
      ((D.wide a M).band v).jetπ k l ≫ D.shade a M v U k l :=
  Wide.Band.Hom.mapJ_π _ _ _

@[reassoc] lemma shadeJ_ι (a : Wheel C (.laur v)) :
    D.shadeJ a.val M v U k ≫ ((D.wide a.val M).band v).jetι k =
      ((D.wide a.val M).band v).jetι k ≫ D.act a (spot M v U a.val.root) := by
  rw [act_spot]; exact (Wide.Band.Hom.jetι_mapL _ _).symm

lemma act_spot_disc {p} (a : Wheel C (.disc p))
    (U : Zones (.finite (ratPlace p)))
    (hf : (Node.disc p).Label a.val.face (spot M _ U a.val.root)) :
    D.act a (spot M _ U a.val.root) = D.shadeJ a.val M _ U 0 := by
  rw [← cancel_mono (((D.wide a.val M).band (.finite (ratPlace p))).jetι 0)]
  have e := act_move (a := a) (b := a.up (.incl p)) (le_refl D) (.incl p) le_rfl hf
  have w : (D.jump a.val (Node.incl p)).app M =
      ((D.wide a.val M).band _).jetι 0 := Node.jump_incl _ _
  rw [move_up,w] at e
  exact e.trans (D.shadeJ_ι M _ U 0 (a.up (.incl p))).symm

end Sheet

end BSD.P3.Raw

end OAI.NumberTheory.BirchSwinnertonDyer
