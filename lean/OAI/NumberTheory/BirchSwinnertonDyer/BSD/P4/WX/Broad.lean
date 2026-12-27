module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FrameG
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatRepr
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Virtual

/-!
# Broad twists and same-level inclusions
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 _root_.CategoryTheory CategoryTheory SharedCat

variable {C : Context}

namespace WX

variable (W : WX C) (g : Glass C.R) {w : W.α → Wrd W.I}

lemma broad_conc (hw : W.Valid w)
    {d : W.T} (hd : d.twist.WideWith (W.margins hw d.leg)) :
    Concentrated (W.XG g w) d :=
  (W.frameG g hw d.leg).toInertia.inZero hd

lemma mono_level (hw : W.Valid w) {d e : W.T} (h : d ≤ e) (he : d.leg = e.leg) :
    Mono ((Γ (W.XG g w)).map (homOfLE h)) := by
  let p := Cut.ofLE h.1
  let hp := (W.frameG g hw).reg_plain (W.isPMatG g hw).toIsSheaf p
  have := hp.mono_map (homOfLE h) (by
    simp [LegTwist.plainCut,p,Cut.ofLE]
    apply le_of_eq
    exact LegTwist.ext (by simp) (by simp [he]))
  change Mono ((sections _ _).map ((W.XG g w).map (homOfLE h)))
  infer_instance

lemma split_level (hw : W.Valid w) {d e : W.T} (h : d ≤ e) (he : d.leg = e.leg)
    (hc : Concentrated (W.XG g w) d) :
    IsSplitMono ((Γ (W.XG g w)).map (homOfLE h)) :=
  have := W.mono_level g hw h he
  have hx := W.isPMatG g hw
  hx.splitMono (hx.repr hc) _

lemma margins_one_zero (hw : W.Valid (fun _ => 1)) : W.margins hw 0 = 0 := by
  funext a
  ext
  simp [margins]

end WX
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
