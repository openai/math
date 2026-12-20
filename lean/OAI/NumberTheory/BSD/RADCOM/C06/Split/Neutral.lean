module
public import OAI.NumberTheory.BSD.RADCOM.C06.Split.IntegralDefs
public import OAI.NumberTheory.BSD.RADCOM.C06.Split.LabelCuts
public import OAI.NumberTheory.BSD.RADCOM.C06.Label.Map
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Neutral
public import OAI.NumberTheory.BSD.RADCOM.C03.Clear.Basic

/-!
# Labels on neutral bundles

Through νη, labels on the neutral category correspond to integral labels on neutral bundles.
These can also be tested by clearness of all cuts.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM

open Sheet Coh Label OAI.NumberTheory.HeckeWeil.AR

variable {α : Type*} [MeasurableSpace α]

namespace Sheet.Map.Link

variable {C D : Sheet} [C.Length] [D.Length] [C.Ranked] [D.Ranked]
  {F : C.Map D} [F.PP] [F.LengthPreserving]

lemma liftLabel_of_cut (l : F.Link) {X : C.Ob} {Y : D.Ob} (hx : l.src = X) (hy : l.tgt = Y)
    {L : Label Y.End α} (h : ∀ s, ∃ u ≤ X.full, l.cut u = L.cut s) :
    ∃ K : Label X.End α, l.MapsLabel K L := by
  subst X Y
  have := F.reflects_of_length
  choose u hu he using h
  have d : CutData l.src L.law u := {
    top := (l.cut_inj (hu _) le_rfl).mp (by rw [he, cut_univ, cut_full])
    union := fun hs ht ↦
      (l.cut_inj (hu _) (sup_le (hu _) (hu _))).mp (by rw [cut_sup, he, he, he, cut_union _ hs ht])
    size := fun hs ↦ by rw [← l.len_cut (hu _), he, Label.len_cut, Label.len_proj _ hs] }
  have p := l.mapsLabel_post d.label
  have e : d.label.post l.mapEnd = L := ext_cut fun _ hs ↦ by rw [← p.cut, d.cut_label hs, he]
  exact ⟨_, e ▸ p⟩

end Sheet.Map.Link

variable {W : Coh} {A : W.C.Ob} {X : W.G.Ob} {L : Label X.End α} {P : W.N.Ob}

lemma Label.IntegralOn.clear (h : L.IntegralOn A) (ha : W.Neutral A) (s : Set α) :
    W.Clear A (L.cut s) :=
  (h.proj s).clear_im ha ha


lemma Sheet.Map.Link.MapsLabel.integralOn_νη {K : Label P.End α}
    (h : (W.νη.link P).MapsLabel K L) : L.IntegralOn P.widen where
  proj s := by
    rw [← h.proj, Map.link_arr _ (K.on_proj _) (W.νη.dom_all _) (W.νη.dom_all _), νη_arr]
    exact W.integral_eta (W.bundle_widen _) (W.bundle_widen _)
      ⟨congrArg Ob.widen (K.src_proj _), congrArg Ob.widen (K.tgt_proj _)⟩

lemma Coh.liftLabel_νη_of_clear (hx : X = W.νη.ob P)
    (h : ∀ s, W.Clear P.widen (L.cut s)) :
    ∃ K : Label P.End α, (W.νη.link P).MapsLabel K L := by
  subst X
  have d := W.νη.dom_all P
  refine (W.νη.link P).liftLabel_of_cut (W.νη.src_link d) (W.νη.tgt_link d) fun s ↦ ?_
  obtain ⟨u, hu, e⟩ := (W.clear_iff_νη P _).mp (h s)
  exact ⟨u, hu, (W.νη.link_cut d hu).trans e⟩

lemma Label.IntegralOn.liftLabel_νη (h : L.IntegralOn P.widen) :
    ∃ K : Label P.End α, (W.νη.link P).MapsLabel K L :=
  liftLabel_νη_of_clear h.obj (h.clear (W.neutral_widen _))

lemma Label.IntegralOn.of_clear (hx : X = W.η.ob A)
    (h : ∀ s, W.Clear A (L.cut s)) : L.IntegralOn A := by
  obtain ⟨_, k⟩ := liftLabel_νη_of_clear (P := A.narrow (h ∅).neutral) hx h
  exact k.integralOn_νη

lemma Label.IntegralOn.of_clear_measurable (hx : X = W.η.ob A)
    (h : ∀ s, MeasurableSet s → W.Clear A (L.cut s)) : L.IntegralOn A := by
  refine of_clear hx fun s ↦ ?_
  by_cases hs : MeasurableSet s
  · exact h s hs
  · rw [L.cut_nonmeas hs, ← L.cut_empty]
    exact h ∅ .empty

lemma Label.IntegralOn.of_clear_generator [W.Metric] (ha : W.Neutral A) (hx : X = W.η.ob A)
    {g : Set (Set α)} (hg : MeasurableSpace.generateFrom g = ‹MeasurableSpace α›)
    (h : ∀ s ∈ g, W.Clear A (L.cut s) ∧ W.Clear A (L.cut sᶜ)) : L.IntegralOn A :=
  of_clear hx (L.cut_induction hg (W.Clear A) (W.isClosed_clear A)
    (fun _ _ => Clear.sup) (fun _ _ => Clear.inf) ha.clear_bot (hx.symm ▸ ha.clear_full) h)

end OAI.NumberTheory.BSD.RADCOM
