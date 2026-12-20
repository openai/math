module
public import OAI.NumberTheory.BSD.RADCOM.C02.SepCasting
public import OAI.NumberTheory.BSD.RADCOM.C02.SepCast
public import OAI.NumberTheory.BSD.RADCOM.C02.SepMix
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.NeutralLinear

/-!
# Clear witness lifts to neutral separation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sep

open OAI.NumberTheory.HeckeWeil AR G Sheet

theorem ClearHas.has {W : Coh} [W.Strict] [W.C.Linear ℚ] [W.G.Linear ℚ]
    {r : Request} (h : ClearHas r W) : Has r W.N := by
  let : W.νη.StrictAdd := inferInstanceAs (W.η.comp W.NIncl).StrictAdd
  obtain ⟨B, x, hb, h, hx⟩ := h
  let A := B.narrow hb
  let R := (row A r.D).total
  have hr : R.widen = (row B r.D).total := W.NIncl.ob_stack _ (fun _ => W.NIncl.dom_all _)
  refine CatMeets.lift ⟨inferInstance⟩ ⟨inferInstance⟩ (W.νη.link A) (y := x) ?_ ?_
  · rw [W.νη.tgt_link (W.νη.dom_all _)]
    exact hx
  · intro i
    obtain ⟨U,hu,e⟩ := (W.clear_iff_νη R (x i)).mp (hr.symm ▸ h i)
    have hlink : W.νη.link R = rowLink (W.νη.link A) r.D :=
      W.νη.link_stack _ (fun _ => W.νη.dom_all _)
    refine ⟨U, ?_⟩
    rw [← hlink, W.νη.link_cut (W.νη.dom_all R) hu, e]

theorem casting_proof [RecognitionAPI.{1}] [CutAPI.{1}] [ScoreAPI.{1}] : Casting where
  catSep h s r hr := (h.clear_aux rowBridge s r hr).has

end OAI.NumberTheory.BSD.RADCOM.Sep
