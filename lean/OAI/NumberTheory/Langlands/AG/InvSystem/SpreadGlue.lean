module

public import OAI.NumberTheory.Langlands.AG.OpenPair
public import OAI.NumberTheory.Langlands.AG.InvSystem.SpreadOpen
public import OAI.NumberTheory.Langlands.AG.GlueBinary

/-! # Gluing models -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AG.InvSystem

open Langlands
open Space _root_.CategoryTheory Filter

variable {k : Type} [CommRing k] {X Y Z A B C L : Space k}
variable {ι : Type} [Preorder ι] {i j : ι} {s : InvSystem k ι}
variable {π : (i : ι) → L ⟶ s.obj i}

variable (P : RingProperty) [LocalRingProperty P] {l : X ⟶ Z} {r : Y ⟶ Z}

private lemma pair_locally [IsScheme Z] [IsScheme L]
    {u : A ⟶ X} {v : A ⟶ Y} (p : OpenPair l r u v) {f : Z ⟶ L}
    (hl : Locally P (l ≫ f)) (hr : Locally P (r ≫ f)) : Locally P f :=
  .of_local (representable _) fun z => (p.cover z).elim
    (fun h => ⟨_, _, p.left, h, hl⟩) (fun h => ⟨_, _, p.right, h, hr⟩)

variable [Nonempty ι] [IsDirectedOrder ι] [AffineLimitLaw]
variable (h : s.IsAffineLimit π)
include h

lemma desc_pair [QcqsScheme X] [QcqsScheme Y] [QcqsScheme Z] (g : Z ⟶ L)
    (ol : OpenImm l) (orr : OpenImm r)
    (cv : ∀ z, z ∈ Set.range (ptMap l) ∨ z ∈ Set.range (ptMap r))
    (dl : Descends s π (Locally P) (l ≫ g))
    (dr : Descends s π (Locally P) (r ≫ g)) : Descends s π (Locally P) g := by
  have p := OpenPair.mk ol orr (pb.isPullback l r) cv
  obtain ⟨i, T, _, _, fp, ⟨D, u, _, q, ml, fl, pl, ou, tu, eu⟩,
    E, v, _, q', mr, fr, pr, ov, tv, ev⟩ :=
    wings (Locally P) h dl (orr.pb_fst l) dr (ol.pb_snd r)
      (by rw [← Category.assoc, p.sq.w, Category.assoc])
  have := h.stage i
  have := h.law.qcqs
  have := h.source fp
  have := h.source fl
  have := h.source fr
  obtain ⟨C, x, y, zc, left, right, sq, cover⟩ := ou.glue ov
  have s := OpenPair.mk left right sq cover
  have := s.qcqs
  obtain ⟨f, rfl, rfl⟩ := s.desc q q' (eu.trans ev.symm)
  obtain ⟨_, m⟩ := p.model s ml mr tu tv
  exact ⟨_, _, _, _, m,
    ⟨pair_locally _ s fl.1 fr.1, (qcqsMap f).qc, (qcqsMap f).qs⟩, pair_locally _ s pl pr⟩

omit h [AffineLimitLaw] in
lemma open_empty_source [Zariski X] [Zariski Y] (f : X ⟶ Y) (hx : ∀ _ : X.Pt, False) :
    OpenImm f := by
  let U : Set Y.Pt := ∅
  have o : OpenImm (Cut.ι U) := Cut.openImm_ι isOpen_empty
  have sx : ZarJoint (fun _ : Empty => 𝟙 X) :=
    .of_open (fun i => i.elim) (fun x => (hx x).elim)
  have su : ZarJoint (fun _ : Empty => 𝟙 (Cut U)) :=
    .of_open (fun i => i.elim) (fun x => (show False from Cut.mem U x).elim)
  have : Zariski (Cut U) := o.relZariski.dom
  obtain ⟨a, rfl⟩ := o.exists_lift f (by rintro _ ⟨x, rfl⟩; exact (hx x).elim)
  obtain ⟨b, -⟩ := su.exists_desc (Y := X) (fun i => i.elim) (fun i => i.elim)
  have : IsIso a := ⟨b, sx.hom_ext (fun i => i.elim), su.hom_ext (fun i => i.elim)⟩
  exact (OpenImm.of_isIso a).comp o

lemma desc_local [QcqsScheme Z] (g : Z ⟶ L)
    (hl : ∀ z : Z.Pt, ∃ (X : Space k) (l : X ⟶ Z), OpenImm l ∧ QcqsScheme X ∧
      Descends s π (Locally P) (l ≫ g) ∧ z ∈ Set.range (ptMap l)) :
    Descends s π (Locally P) g := by
  have := h.law.qcqs
  let P' (U : Set Z.Pt) := ∃ (X : Space k) (l : X ⟶ Z), OpenImm l ∧ QcqsScheme X ∧
        Descends s π (Locally P) (l ≫ g) ∧ Set.range (ptMap l) = U
  suffices P' Set.univ by
    obtain ⟨_, l, ol, q, ⟨i, A, a, p, m, fp, hp⟩, eq⟩ := this
    have := ol.isIso (Set.range_eq_univ.mp eq)
    exact ⟨_, _, inv l ≫ a, _,
      m.of_iso (asIso l) (Iso.refl _) (Iso.refl _) (Iso.refl _)
        (by simp) (by simp) (by simp) (by simp),
      fp, hp⟩
  apply byCompact isCompact_univ P'
  · have hx := qcqs_onSet (X := Z) isOpen_empty isCompact_empty
    obtain ⟨_, _, _, _, m, f, o⟩ := h.descOpen
      (open_empty_source (Cut.ι ∅ ≫ g) (Cut.mem ∅))
    exact ⟨_, _, Cut.openImm_ι isOpen_empty, hx, ⟨_, _, _, _, m, f, o.locally P⟩, Cut.range_ι _⟩
  · rintro _ _ ⟨X, l, ol, q, d, rfl⟩ ⟨Y, r, orr, s', d', rfl⟩
    have hu := ol.isOpen.union orr.isOpen
    have o := Cut.openImm_ι hu
    have q' := qcqs_onSet hu ((isCompact_range (continuous_ptMap l)).union
      (isCompact_range (continuous_ptMap r)))
    obtain ⟨x, e⟩ := o.exists_lift l (by rw [Cut.range_ι]; exact Set.subset_union_left)
    obtain ⟨y, e'⟩ := o.exists_lift r (by rw [Cut.range_ι]; exact Set.subset_union_right)
    refine ⟨_, _, o, q', desc_pair P h _ (l := x) (r := y)
      (.of_comp (e.symm ▸ ol)) (.of_comp (e'.symm ▸ orr)) ?_
      (by rw [← Category.assoc, e]; exact d)
      (by rw [← Category.assoc, e']; exact d'), Cut.range_ι _⟩
    intro z
    rcases Cut.mem _ z with (⟨w, h⟩|⟨w, h⟩)
    · exact .inl ⟨w, o.injective (by rw [← ptMap_comp, e, h])⟩
    · exact .inr ⟨w, o.injective (by rw [← ptMap_comp, e', h])⟩
  · intro z _
    obtain ⟨_, _, ol, q, d, m⟩ := hl z
    exact ⟨_, ⟨_, _, ol, q, d, rfl⟩, Set.subset_univ _, ol.isOpen, m⟩

/-- Morphisms between affines come in universal families. -/
def Families (P : MorProp k) : Prop :=
  ∀ ⦃X Y : Space k⦄, IsAffine X → IsAffine Y → ∀ ⦃f : X ⟶ Y⦄, FinitePresentation f → P f →
    ∃ (A B : Space k) (x : X ⟶ A) (y : Y ⟶ B) (g : A ⟶ B),
      IsPullback x f g y ∧ LocallyFinitePresentation (toPt B) ∧ FinitePresentation g ∧ P g

lemma Families.desc_affine {Q : MorProp k} [BaseStable Q] (hfam : Families Q)
    (hx : IsAffine X) (hl : IsAffine L)
    {f : X ⟶ L} (hf : FinitePresentation f) (hp : Q f) :
    Descends s π Q f := by
  obtain ⟨_, _, _, y, g, m, fb, fg, hg⟩ := hfam hx hl hf hp
  obtain ⟨_, _, l, e, -⟩ := (h.law.approx_lfp fb).lift y (i := Classical.ofNonempty) (toPt _) rfl
  obtain ⟨_, _, _, r⟩ := takePB g l
  obtain ⟨_, t, -⟩ := splitPB m r _ e
  exact ⟨_, _, _, _, t, fg.base r, BaseStable.base (P := Q) hg r⟩

omit h [AffineLimitLaw] in
lemma chart [IsScheme X] (x : X.Pt) :
    ∃ (A : Space k) (i : A ⟶ X), IsAffine A ∧ OpenImm i ∧ x ∈ Set.range (ptMap i) := by
  obtain ⟨_, _, hx, m⟩ := IsScheme.exists_chart x
  rw [← range_ptMap_ofPoint] at m
  exact ⟨_, _, ⟨_, ⟨Iso.refl _⟩⟩, hx, m⟩

lemma Families.desc (hfam : Families (Locally (k := k) P))
    {f : X ⟶ L} (hf : FinitePresentation f) (hp : Locally P f) :
    Descends s π (Locally P) f := by
  have := h.law.qcqs
  have := hf.qcqsMap.scheme
  apply desc_local _ h
  intro x
  let i := Classical.ofNonempty (α := ι)
  have := h.stage i
  obtain ⟨_, g, ag, og, m⟩ := chart (ptMap (π i) (ptMap f x))
  have := ag.qcqs
  obtain ⟨_, _, p, sq⟩ := takePB g (π i)
  obtain ⟨t, ρ, u, ht, -, -, hs⟩ := h.branch ag.qcqs sq
  have a := ((h.law.affine i).base sq.flip).isAffine ag
  have := a.qcqs
  obtain ⟨_, v, q, r⟩ := takePB f p
  have := (hf.base r).qcqsMap.scheme
  obtain ⟨y, rfl⟩ : x ∈ Set.range (ptMap v) := by
    rw [r.range_ptMap, sq.flip.range_ptMap]
    exact m
  obtain ⟨_, l, al, ol, z, rfl⟩ := chart y
  have := al.qcqs
  obtain ⟨j, _, _, _, d, fd, pd⟩ := hfam.desc_affine ht al a ((openFP ol).comp (hf.base r))
    ((ol.locally _).comp (hp.base r))
  refine ⟨_, l ≫ v, ol.comp ((og.base sq).base r.flip), al.qcqs, ?_, z, ptMap_comp ..⟩
  rw [Category.assoc, r.w, ← Category.assoc]
  obtain ⟨_, s₀, s₁⟩ := hs j
  exact ⟨_, _, _, _, d.paste_vert s₁, fd.comp ((openFP og).base s₀),
    pd.comp ((og.base s₀).locally _)⟩

omit h in
lemma Families.spreads_locally (hfam : Families (Locally (k := k) P)) :
    Spreads k (Locally P) := by
  intro _ _ _ _ _ _ _ h _ _ _ hf _ _ _ m hg
  exact (hfam.desc P h (hf.base m) hg).ev h _ hf m

end OAI.NumberTheory.Langlands.AG.InvSystem
