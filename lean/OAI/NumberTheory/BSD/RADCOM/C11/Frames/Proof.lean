module
public import OAI.NumberTheory.BSD.RADCOM.C11.Frames.Album
import OAI.NumberTheory.BSD.RADCOM.C11.Score.PowerLemmas
import OAI.NumberTheory.BSD.RADCOM.C11.Frames.Cocycle
import OAI.NumberTheory.BSD.RADCOM.C11.GVal.Add
import OAI.NumberTheory.BSD.RADCOM.C06.Label.Tensor
import OAI.NumberTheory.BSD.RADCOM.C11.World.Iso

/-!
# Assembly: theta spectra to frames
-/

namespace OAI.NumberTheory.BSD.RADCOM.C11.Album

open Sheet OAI.NumberTheory.HeckeWeil.AR MeasureTheory Frames Dimension

set_option synthInstance.maxSize 1024

variable {C : Sheet} [C.Length] [C.Complete]

private theorem crossed {X Y : C.Ob} {α β γ δ : Type} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    {L : Label X.End ((α × β) × (γ × δ))} {M : Label Y.End ((α × β) × (γ × δ))}
    {f : C.Arr}
    (h : (L.map (Prod.map Prod.fst Prod.fst)).Intertwines
      (M.map (Prod.map Prod.fst Prod.fst)) f)
    (k : (L.map (Prod.map Prod.snd Prod.snd)).Intertwines
      (M.map (Prod.map Prod.snd Prod.snd)) f) :
    L.Intertwines M f := by
  let g (p : (α × β) × (γ × δ)) := ((p.1.1,p.2.1),(p.1.2,p.2.2))
  let g' (p : (α × γ) × (β × δ)) := ((p.1.1,p.2.1),(p.1.2,p.2.2))
  have m : Measurable g := by unfold g; fun_prop
  have m' : Measurable g' := by unfold g'; fun_prop
  have e : (L.map g).Intertwines (M.map g) f := by
    apply Label.intertwines_prod
    · simp only [Label.fst, Label.map_map _ measurable_fst m]; exact h
    · simp only [Label.snd, Label.map_map _ measurable_snd m]; exact k
  simpa only [Label.map_map _ m' m, show g' ∘ g = id from rfl, Label.map_id] using e.map m'

variable [C.Ab] [C.Tensor] [C.Rectangle] [C.ProductLength] [C.Linear KB]
variable {W : C.Ob} {j : Album W} {β : Beta}
variable {w : Plane β W} {P : WordOps W} {L : Label W.End GVal}

private def series (j : Album W) : Series := ⟨fun i => (j.spec i).law⟩

section

variable {I J K : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype J] [DecidableEq J] [Nonempty J] [Fintype K] [DecidableEq K] [Nonempty K]

private theorem profiles (h : j.Valid w P L) (hk : j.Coherent)
    (e : J ⊕ K ≃ I) :
    ((j.spec I).map (parts e)).Intertwines (((j.spec J).tensor (j.spec K)).map twoProfiles)
      (W.wordSplit e) := by
  apply crossed
  · rw [Label.map_map _ (measurable_fst.prodMap measurable_fst) (measurable_parts e),
      Label.map_map _ (measurable_fst.prodMap measurable_fst) measurable_twoProfiles]
    have he := hk e
    simp only [gram] at he
    rw [Label.map_map _ _ SVal.continuous_gram.measurable, ← Label.map_tensor _ _
      SVal.continuous_gram.measurable SVal.continuous_gram.measurable] at he
    · exact he
    · fun_prop
  · rw [Label.map_map _ (measurable_snd.prodMap measurable_snd) (measurable_parts e),
      Label.map_map _ (measurable_snd.prodMap measurable_snd) measurable_twoProfiles]
    have m := Word.measurable_splitLabel GVal e
    have he := (L.power_wordSplit e).map m
    rw [Label.map_map _ m (Word.measurable_splitLabel_symm _ _),
      Equiv.self_comp_symm, Label.map_id] at he
    rw [← h.tagged I, ← h.tagged J, ← h.tagged K] at he
    simp only [Label.snd] at he
    rw [Label.map_map _ _ measurable_snd,
      ← Label.map_tensor _ _ measurable_snd measurable_snd] at he
    · exact he
    · exact m

private theorem preserves_grade (h : j.Valid w P L) :
    MeasurePreserving Prod.snd (j.spec I).law (Measure.pi (fun _ : I => L.law)) := by
  refine ⟨measurable_snd,?_⟩
  rw [← Label.law_power, ← h.tagged I, Label.snd, Label.law_map _ measurable_snd]

end

private theorem series_valid (h : j.Valid w P L) (hk : j.Coherent) :
    (series j).Valid β where
  stat i := {
    expected := h.expected i
    mass := (h.correct i).mass
    grade := (h.grade.piSum i).comp (preserves_grade h)
  }
  marginal e := by
    have he := (profiles h hk e).law_eq (W.wordSplit_iso e)
    rw [Label.law_map _ (measurable_parts e), Label.law_map _ measurable_twoProfiles,
      Label.law_tensor] at he
    exact he

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

omit [C.Ab] [C.Linear KB] in
private theorem gram_marg (hk : j.Coherent)
    (s t : Set (HMat I)) (ms : MeasurableSet s) (mt : MeasurableSet t) :
    (j.spec (I ⊕ I)).law {x | x.gram.select Sum.inl ∈ s ∧ x.gram.select Sum.inr ∈ t} =
      (j.spec I).law (SVal.gram ⁻¹' s) * (j.spec I).law (SVal.gram ⁻¹' t) := by
  have he := (hk (.refl (I ⊕ I))).law_eq (W.wordSplit_iso _)
  simp only [gram, Function.comp_def, Equiv.refl_apply] at he
  have m : Measurable (fun H : HMat (I ⊕ I) => (H.select Sum.inl,H.select Sum.inr)) := by
    fun_prop
  rw [Label.law_map _ m, Label.law_map _ SVal.continuous_gram.measurable, Label.law_tensor,
    Label.law_map _ SVal.continuous_gram.measurable] at he
  have eq := congrArg (fun μ => μ (s ×ˢ t)) he
  rw [Measure.map_apply m (ms.prod mt), Measure.map_apply SVal.continuous_gram.measurable
    ((ms.prod mt).preimage m), Measure.prod_prod,
    Measure.map_apply SVal.continuous_gram.measurable ms,
    Measure.map_apply SVal.continuous_gram.measurable mt] at eq
  exact eq

variable [C.Biexact] [C.PureRects] [C.Compatible KB]

private theorem assemble [CylinderTheorem] [ThinTheorem] [Chart.FreeTheory] [Label.Scored.API]
    {a : ℕ} (ha : 0 < a) (hb : (β:ℝ) = (a:ℝ)⁻¹) (hw : w.Valid) (hP : P.Rich w.words)
    (h : j.Valid w P L) (hc : Fintype.card I = 4*a) :
    ∃ e : StageE W a I, e.Valid w.words P := by
  have hk : j.Coherent := CylinderTheorem.coherent hw hP h.correct
  have ht := ThinTheorem.thin ha hb hw hP h.correct
  have hcn : Nat.card I = 4*a := Nat.card_eq_fintype_card.trans hc
  obtain ⟨s,hs⟩ := Selector.positive hcn isOpen_full (gram_marg hk)
    ((series_valid h hk).fill ha hb hc) (ht _)
  have mp : MeasurableSet {H | (s.unary H).1 = true} :=
    (measurableSet_singleton true).preimage (measurable_fst.comp s.measurable_unary)
  have hp : j.Positive s := by
    rw [Positive, gram, Label.law_map _ SVal.continuous_gram.measurable,
      Measure.map_apply SVal.continuous_gram.measurable mp]
    exact hs
  exact ⟨_, stage_valid hw hP hcn h.correct hk ht hp (hk.cocycle s ht hcn)⟩

public theorem fromDToE [CylinderTheorem] [ThinTheorem] [Chart.FreeTheory]
    [Label.Scored.API] : DToE where
  exists_frames ha hb _ _ _ _ _ hw hP h _ _ _ _ hc := assemble ha hb hw hP h hc

end OAI.NumberTheory.BSD.RADCOM.C11.Album
