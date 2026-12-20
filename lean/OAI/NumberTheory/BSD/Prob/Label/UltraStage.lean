module

public import OAI.NumberTheory.BSD.Prob.Label.Ultra
public import OAI.NumberTheory.BSD.Prob.Label.Stage

/-! Intertwining weak limits. -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj

namespace OAI.NumberTheory.BSD

open TopologicalSpace

variable {ι : Type*} {F : Filter ι}
variable {C : ι → ShaFiniteness.Stage} {D : ShaFiniteness.Stage} [∀ i, (C i).Full] [D.Full]
variable {X Y : ∀ i, (C i).Obj} {X' Y' : D.Obj}
variable {cX : (∀ i, (X i).Cut) → X'.Cut} {cY : (∀ i, (Y i).Cut) → Y'.Cut}
variable {f : ∀ i, X i ⟶ₒ Y i} {f' : X' ⟶ₒ Y'}

namespace Cell

lemma transfer_intertwines₀ (hcX : CutTransfer cX) (hcY : CutAlong F cY)
    (hf : ∀ u, f'.map (cX u) ≤ cY (fun i => (f i).map (u i)))
    {p : ∀ i, Cell (X i).Cut} {q : ∀ i, Cell (Y i).Cut}
    (hp : ∀ᶠ i in F, (p i).Intertwines (f i) (q i)) :
    (transfer cX p).Intertwines f' (transfer cY q) := by
  constructor
  · rw [hcX.transfer_yes, hcY.transfer_yes]
    exact (hf _).trans (hcY.le (hp.mono fun _ h => h.1))
  · rw [hcX.transfer_no, hcY.transfer_no]
    exact (hf _).trans (hcY.le (hp.mono fun _ h => h.2))

lemma transfer_intertwines (hcX : CutTransfer cX) (hcY : CutTransfer cY)
    (hf : ∀ u, f'.map (cX u) ≤ cY (fun i => (f i).map (u i)))
    {p : ∀ i, Cell (X i).Cut} {q : ∀ i, Cell (Y i).Cut}
    (hp : ∀ i, (p i).Intertwines (f i) (q i)) :
    (transfer cX p).Intertwines f' (transfer cY q) :=
  transfer_intertwines₀ hcX hcY.along_top hf (Eventually.of_forall hp)

lemma Intertwines.le_of_injective {p p' : Cell X'.Cut} {q q' : Cell Y'.Cut}
    (h : p.Intertwines f' q) (h' : p'.Intertwines f' q')
    (hf : Function.Injective f') (hle : q ≤ q') : p ≤ p' := by
  constructor
  · simpa [h.comap_yes, h'.comap_yes, Hom.ker_eq_bot.mpr hf] using f'.comap_mono hle.1
  · have hn : f'.comap q'ᶜ.yes ≤ f'.comap qᶜ.yes := f'.comap_mono hle.2
    rw [h'.compl.comap_yes, h.compl.comap_yes, Hom.ker_eq_bot.mpr hf,
      bot_sup_eq, bot_sup_eq] at hn
    exact hn

lemma Intertwines.le_of_surjective {p p' : Cell X'.Cut} {q q' : Cell Y'.Cut}
    (h : p.Intertwines f' q) (h' : p'.Intertwines f' q')
    (hf : Function.Surjective f') (hle : p ≤ p') : q ≤ q' := by
  constructor
  · simpa [h.map_yes, h'.map_yes, Hom.range_eq_top.mpr hf] using f'.map_mono hle.1
  · have hn : f'.map p'ᶜ.yes ≤ f'.map pᶜ.yes := f'.map_mono hle.2
    rw [h'.compl.map_yes, h.compl.map_yes, Hom.range_eq_top.mpr hf,
      top_inf_eq, top_inf_eq] at hn
    exact hn

end Cell

namespace Label

variable {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
  [PseudoMetrizableSpace α] [BorelSpace α]
variable {x : ∀ i, Label (X i).Cut α} {y : ∀ i, Label (Y i).Cut α}
variable {x' : Label X'.Cut α} {y' : Label Y'.Cut α}

lemma RelUltra.intertwines₀ (hx : RelUltra cX x x') (hy : RelUltra cY y y')
    (hcX : CutTransfer cX) (hcY : CutAlong F cY)
    (hf : ∀ u, f'.map (cX u) ≤ cY (fun i => (f i).map (u i)))
    (h : ∀ᶠ i in F, (x i).Intertwines (f i) (y i)) : x'.Intertwines f' y' :=
  intertwines_iff_rel.mpr (hx.rel hy hcX hcY.toCutTransfer (Cell.closed_intertwines f') fun s _ =>
    Cell.transfer_intertwines₀ hcX hcY hf (h.mono fun _ hi => hi.cell s))

lemma RelUltra.intertwines (hx : RelUltra cX x x') (hy : RelUltra cY y y')
    (hcX : CutTransfer cX) (hcY : CutTransfer cY)
    (hf : ∀ u, f'.map (cX u) ≤ cY (fun i => (f i).map (u i)))
    (h : ∀ i, (x i).Intertwines (f i) (y i)) : x'.Intertwines f' y' :=
  hx.intertwines₀ hy hcX hcY.along_top hf (Eventually.of_forall h)

/-- If the limiting arrow is mono, the source labels must also have a
weak limit, namely the induced label. -/
lemma RelUltra.mono₀ (hy : RelUltra cY y y')
    (hcX : CutTransfer cX) (hcY : CutAlong F cY)
    (hf : ∀ u, f'.map (cX u) ≤ cY (fun i => (f i).map (u i)))
    (h : ∀ᶠ i in F, (x i).Intertwines (f i) (y i))
    (hi : Function.Injective f') :
    RelUltra cX x (y'.viaMono f' hi) := by
  have he (s : Set α) := Cell.transfer_intertwines₀ hcX hcY hf
    (h.mono fun _ hi => hi.cell s)
  have hp : y'.Preserves f'.range :=
    hy.all hcY.toCutTransfer (Cell.closed_preserves _) fun s _ => (he s).preserves_range
  exact (relUltra_iff_open hcX).mpr fun s hs =>
    ((hp.viaMono hi).cell s).le_of_injective (he s) hi (hy.cell_open hcY.toCutTransfer hs)

lemma RelUltra.mono (hy : RelUltra cY y y')
    (hcX : CutTransfer cX) (hcY : CutTransfer cY)
    (hf : ∀ u, f'.map (cX u) ≤ cY (fun i => (f i).map (u i)))
    (h : ∀ i, (x i).Intertwines (f i) (y i))
    (hi : Function.Injective f') :
    RelUltra cX x (y'.viaMono f' hi) :=
  hy.mono₀ hcX hcY.along_top hf (Eventually.of_forall h) hi

lemma RelUltra.epi₀ (hx : RelUltra cX x x')
    (hcX : CutTransfer cX) (hcY : CutAlong F cY)
    (hf : ∀ u, f'.map (cX u) ≤ cY (fun i => (f i).map (u i)))
    (h : ∀ᶠ i in F, (x i).Intertwines (f i) (y i))
    (hi : Function.Surjective f') :
    RelUltra cY y (x'.viaEpi f' hi) := by
  have he (s : Set α) := Cell.transfer_intertwines₀ hcX hcY hf
    (h.mono fun _ hi => hi.cell s)
  have hp : x'.Preserves f'.ker :=
    hx.all hcX (Cell.closed_preserves _) fun s _ => (he s).preserves_ker
  exact (relUltra_iff_open hcY.toCutTransfer).mpr fun s hs =>
    ((hp.viaEpi hi).cell s).le_of_surjective (he s) hi (hx.cell_open hcX hs)

lemma RelUltra.epi (hx : RelUltra cX x x')
    (hcX : CutTransfer cX) (hcY : CutTransfer cY)
    (hf : ∀ u, f'.map (cX u) ≤ cY (fun i => (f i).map (u i)))
    (h : ∀ i, (x i).Intertwines (f i) (y i))
    (hi : Function.Surjective f') :
    RelUltra cY y (x'.viaEpi f' hi) :=
  hx.epi₀ hcX hcY.along_top hf (Eventually.of_forall h) hi

end Label
end OAI.NumberTheory.BSD
