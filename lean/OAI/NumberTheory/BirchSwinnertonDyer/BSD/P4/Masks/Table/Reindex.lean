module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks.Table.Admissible

/-!
# Local variation of tables

Cost payable locally (`FitsAt`) and reindexing facts. Used to give
criteria in which, at each absolute place, we can choose tables afresh,
with common index types. Local witnesses will patch by compactness.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks.Table
open P2 Filter

variable {P : Pencil} {a : ℚ} {I J : Type} (T : Table P a I)

def reindex (e : J ≃ I) : Table P a J := ⟨T.pt ∘ e, T.dep ∘ e⟩

def FitsAt [Fintype I] (y : AbsPlace) (d : ℝ) : Prop :=
  (∃ p : Pole, T.Admissible p) ∧ T.FullLocal y.abs d

variable {T} {V W : Type} {x : AbsoluteValue (AlgebraicClosure ℚ) ℝ}
  {K : Type} [NormedField K] {σ : AlgebraicClosure ℚ →+* K}
  {S : Set I} {c : ℝ}

lemma SelectorOver.reindex (h : T.SelectorOver σ S c) (e : J ≃ I) :
    (T.reindex e).SelectorOver σ (e ⁻¹' S) c := by
  intro t ht ε hε
  filter_upwards [h t ht ε hε]
  rintro n ⟨U, d, hU⟩
  refine ⟨U, d, fun z hz hn => ?_⟩
  obtain ⟨y, le, l, r⟩ := hU z hz hn
  exact ⟨y, le, fun i hi => l (e i) hi, fun i hi => r (e i) hi⟩

lemma Affordable.reindex (h : T.Affordable x S c) (e : J ≃ I) :
    (T.reindex e).Affordable x (e ⁻¹' S) c := by
  induction h with
  | selector σ hx hc hs => exact .selector σ hx hc (hs.reindex e)
  | empty => exact .empty
  | mono _ h ih => exact .mono ih h
  | compl _ ih => exact ih.compl
  | inter _ _ l r => exact l.inter r
  | union _ _ d l r =>
    exact l.union r (Set.disjoint_left.mpr fun _ hl hr => Set.disjoint_left.mp d hl hr)

lemma FullLocal.reindex (h : T.FullLocal x c) (e : J ≃ I) :
    (T.reindex e).FullLocal x c := by
  refine ⟨h.1, fun i => ?_⟩
  convert (h.2 (e i)).reindex e
  ext
  simp

variable {U : Table P a V} {D f r d η : ℝ} {R : Set V}

lemma Suppressed.reindex (h : T.Suppressed U σ D f S R r) (e : J ≃ I) (g : W ≃ V) :
    (T.reindex e).Suppressed (U.reindex g) σ D f (e ⁻¹' S) (g ⁻¹' R) r := by
  intro ε hε
  filter_upwards [h ε hε]
  rintro n ⟨Z, d, hZ⟩
  refine ⟨Z, d, fun z hz hn => ?_⟩
  obtain ⟨l, r⟩ := hZ z hz hn
  exact ⟨fun i hi => l (e i) hi, fun i hi => r (g i) hi⟩

lemma CoupledOver.reindex (h : T.CoupledOver U σ S R d c η) (e : J ≃ I) (g : W ≃ V) :
    (T.reindex e).CoupledOver (U.reindex g) σ (e ⁻¹' S) (g ⁻¹' R) d c η := by
  obtain ⟨D, hD, f, hf, lt, r, r', hrs, h, h'⟩ := h
  exact ⟨D, hD, f, hf, lt, r, r', hrs, h.reindex e g, h'.reindex e g⟩

lemma Coupled.reindex (h : T.Coupled U x S R d c η) (e : J ≃ I) (g : W ≃ V) :
    (T.reindex e).Coupled (U.reindex g) x (e ⁻¹' S) (g ⁻¹' R) d c η := by
  obtain ⟨K, i, j, σ, hσ, h⟩ := h
  exact ⟨K, i, j, σ, hσ, h.reindex e g⟩

variable [Fintype I] [Fintype J] {p : Pole} {y : AbsPlace}

lemma Full.reindex (h : T.Full) (e : J ≃ I) : (T.reindex e).Full :=
  ⟨h.pos, fun i => h.dep_pos (e i), (e.sum_comp T.dep).trans h.total⟩

lemma Rec.reindex {F E} (h : T.Rec F E p) (e : J ≃ I) : (T.reindex e).Rec F E p := by
  intro ε hε
  filter_upwards [h ε hε]
  rintro n ⟨A,hA,bd⟩
  refine ⟨A ∘ e, ⟨fun i => hA.kills (e i), ?_⟩, fun i => bd (e i)⟩
  simpa [e.sum_comp] using hA.loss

lemma Direct.reindex {n F E} (h : T.Direct n F E p) (e : J ≃ I) :
    (T.reindex e).Direct n F E p := by
  obtain ⟨S,sep,all⟩ := h
  refine ⟨(e ⁻¹' ·) '' S, ?_, ?_⟩
  · intro i
    obtain ⟨A,hA,eq⟩ := sep (e i)
    refine ⟨fun j => e ⁻¹' A j, fun j => ⟨_,hA j,rfl⟩, ?_⟩
    rw [← Set.preimage_iInter, eq]
    ext
    simp
  · rintro _ ⟨A,hA,rfl⟩ t ht
    obtain ⟨full,recov⟩ := all A hA t ht
    exact ⟨full.reindex e, recov.reindex e⟩

lemma Certified.reindex (h : T.Certified) (e : J ≃ I) : (T.reindex e).Certified := by
  cases h with
  | single hq pin hit cheap => exact .single hq pin (hit.reindex e) fun x => (cheap x).reindex e
  | direct hd hq pin hit => exact .direct hd hq pin (hit.reindex e)

lemma Admissible.reindex (h : T.Admissible p) (e : J ≃ I) : (T.reindex e).Admissible p :=
  ⟨h.pos, fun i => h.dep_pos (e i), (e.sum_comp T.dep).trans h.total, h.certified.reindex e,
    h.nonneg, h.pin, fun x => (h.full x).reindex e⟩

lemma Admissible.fitsAt (h : T.Admissible p) (y : AbsPlace) : T.FitsAt y (p (.inl y)) :=
  ⟨⟨_, h⟩, h.full y⟩

lemma FitsAt.mono (h : T.FitsAt y c) (le : c ≤ d) : T.FitsAt y d :=
  ⟨h.1, h.2.mono le⟩

lemma FitsAt.reindex (h : T.FitsAt y c) (e : J ≃ I) : (T.reindex e).FitsAt y c :=
  ⟨h.1.imp fun _ hp => hp.reindex e, h.2.reindex e⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks.Table
