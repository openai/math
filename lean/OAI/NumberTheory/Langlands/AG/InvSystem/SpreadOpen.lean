module

public import OAI.NumberTheory.Langlands.AG.InvSystem.Spreading
public import OAI.NumberTheory.Langlands.AG.Cut.Cut
public import OAI.NumberTheory.Langlands.AG.Spectral
public import OAI.NumberTheory.Langlands.AG.Locally

/-! # Descent of open immersions -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AG.InvSystem
open Space _root_.CategoryTheory Filter

variable {k : Type} [CommRing k] {X Y Z A B C L : Space k}
variable {ι : Type} [Preorder ι] {i j : ι} {s : InvSystem k ι}
variable {π : (i : ι) → L ⟶ s.obj i}

lemma openFP [QcqsScheme X] [QcqsScheme Y] {f : X ⟶ Y} (hf : OpenImm f) :
    FinitePresentation f :=
  ⟨hf.locally _, (qcqsMap f).qc, (qcqsMap f).qs⟩

lemma openPB {f : X ⟶ Y} {g : A ⟶ B} (hf : OpenImm f) (hg : OpenImm g)
    (p : B ⟶ Y) (h : Set.range (ptMap g) = ptMap p ⁻¹' Set.range (ptMap f)) :
    ∃ a, IsPullback a g f p := by
  have := hf.mono
  have := hg.mono
  obtain ⟨a, e⟩ := hf.exists_lift (g ≫ p) (by
    rintro - ⟨x, rfl⟩
    rw [ptMap_comp]
    exact h.subset (Set.mem_range_self _))
  refine ⟨a, .mk' e (fun _ _ _ _ eq => (cancel_mono g).mp eq) ?_⟩
  intro _ b c eq
  obtain ⟨d, rfl⟩ := hg.exists_lift c (by
    rw [h]
    rintro - ⟨x, rfl⟩
    exact ⟨ptMap b x, by rw [← ptMap_comp, eq, ptMap_comp]⟩)
  exact ⟨d, (cancel_mono f).mp (by rw [Category.assoc, e, eq, Category.assoc]), rfl⟩

lemma byCompact {α : Type*} [TopologicalSpace α] {s : Set α} (hs : IsCompact s)
    (P : Set α → Prop) (he : P ∅) (hu : ∀ ⦃u v⦄, P u → P v → P (u ∪ v))
    (hl : ∀ x ∈ s, ∃ u, P u ∧ u ⊆ s ∧ IsOpen u ∧ x ∈ u) : P s := by
  obtain ⟨u, h, h₁, h₂⟩ := hs.induction_on (p := fun v => ∃ u, P u ∧ u ⊆ s ∧ v ⊆ u)
    ⟨_, he, Set.empty_subset _, le_rfl⟩ (by
      rintro _ _ l ⟨u, a, b, c⟩; exact ⟨_, a, b, l.trans c⟩) (by
      rintro _ _ ⟨_, a, b, c⟩ ⟨_, a', b', c'⟩
      exact ⟨_, hu a a', Set.union_subset b b', Set.union_subset_union c c'⟩) (by
      intro x hx
      obtain ⟨_, a, b, c, d⟩ := hl x hx
      exact ⟨_, mem_nhdsWithin_of_mem_nhds (c.mem_nhds d), _, a, b, le_rfl⟩)
  rwa [h₂.antisymm h₁]

variable [AffineLimitLaw] [Nonempty ι] [IsDirectedOrder ι]

lemma IsAffineLimit.compactOpen (h : s.IsAffineLimit π) {U : Set L.Pt}
    (ho : IsOpen U) (hc : IsCompact U) :
    ∃ (i : ι) (V : Set (s.obj i).Pt), IsOpen V ∧ IsCompact V ∧ ptMap (π i) ⁻¹' V = U := by
  apply byCompact hc (fun U => ∃ (i : ι) (V : Set (s.obj i).Pt),
    IsOpen V ∧ IsCompact V ∧ ptMap (π i) ⁻¹' V = U)
  · exact ⟨Classical.ofNonempty, _, isOpen_empty, isCompact_empty, rfl⟩
  · rintro _ _ ⟨i, V, o, c, rfl⟩ ⟨j, W, o', c', rfl⟩
    have := h.stage i
    have := h.stage j
    obtain ⟨n, a, b⟩ := exists_ge_ge i j
    refine ⟨n, _, (o.preimage (continuous_ptMap (s.map a))).union
      (o'.preimage (continuous_ptMap (s.map b))),
      ((h.transition a).qcqsMap.qc.pt_preimage _ o c).union
        ((h.transition b).qcqsMap.qc.pt_preimage _ o' c'), ?_⟩
    rw [Set.preimage_union, ← Set.preimage_comp, ← ptMap_comp', h.comm,
      ← Set.preimage_comp, ← ptMap_comp', h.comm]
  · intro x hx
    obtain ⟨i, V, o, hx', sub⟩ := h.law.openBasis U ho x hx
    have := h.stage i
    obtain ⟨_, _, ch, m, t⟩ := IsScheme.exists_chart_subset o hx'
    have e := ch.point_isOpenEmbedding
    exact ⟨_, ⟨i, _, e.isOpen_range, isCompact_range e.continuous, rfl⟩,
      (Set.preimage_mono t).trans sub, e.isOpen_range.preimage (continuous_ptMap _), m⟩

lemma IsAffineLimit.descOpen (h : s.IsAffineLimit π) [QcqsScheme X]
    {f : X ⟶ L} (hf : OpenImm f) : Descends s π OpenImm f := by
  obtain ⟨i, V, o, c, e⟩ := h.compactOpen hf.isOpen (isCompact_range (continuous_ptMap _))
  have := h.stage i
  have := qcqs_onSet o c
  obtain ⟨_, m⟩ := openPB (Cut.openImm_ι o) hf (π i) (by rw [Cut.range_ι, e])
  exact ⟨_, _, _, _, m, openFP (Cut.openImm_ι o), Cut.openImm_ι o⟩

lemma spreads_open : Spreads k OpenImm := by
  intro _ _ _ _ _ _ _ h _ _ _ hf _ _ _ m hg
  have := h.law.qcqs
  have := (hf.base m).qcqsMap.scheme
  exact (h.descOpen hg).ev h _ hf m

section Wing

variable (P : MorProp k)

/-- A model of W compatible with an open embedding W→X. -/
def Wing (π : (i : ι) → L ⟶ s.obj i)
    {W : Space k} (g : X ⟶ L) (u : W ⟶ X) (a : W ⟶ A) (p : A ⟶ s.obj i) : Prop :=
  ∃ (B : Space k) (v : A ⟶ B) (b : X ⟶ B) (q : B ⟶ s.obj i),
    IsPullback b g q (π i) ∧ FinitePresentation q ∧ P q ∧
    OpenImm v ∧ IsPullback a u v b ∧ v ≫ q = p

variable {W : Space k} (h : s.IsAffineLimit π) {g : X ⟶ L} {u : W ⟶ X}
variable [BaseStable P]
include h

lemma Descends.wing (d : Descends s π P g) [QcqsScheme W] (hu : OpenImm u) :
    ∃ (i : ι) (A : Space k) (a : W ⟶ A) (p : A ⟶ s.obj i),
      IsPullback a (u ≫ g) p (π i) ∧ FinitePresentation p ∧ Wing P π g u a p := by
  obtain ⟨_, _, _, _, m, fp, hp⟩ := d
  obtain ⟨_, _, _, ht, -, -, hs⟩ := h.branch (h.source fp) m
  obtain ⟨j, _, _, _, r, f, o⟩ := ht.descOpen hu
  obtain ⟨_, r₀, r₁⟩ := hs j
  exact ⟨_, _, _, _, r.paste_vert r₁, f.comp (fp.base r₀), _, _, _, _,
    r₁, fp.base r₀, BaseStable.base (P := P) hp r₀, o, r, rfl⟩

omit [Nonempty ι] [IsDirectedOrder ι] [AffineLimitLaw] in
lemma Wing.advance {a : W ⟶ A} {p : A ⟶ s.obj i} (w : Wing P π g u a p)
    {c : W ⟶ C} {r : C ⟶ s.obj j} {l : C ⟶ A} {e : i ≤ j}
    (t : IsPullback c (u ≫ g) r (π j)) (n : IsPullback l r p (s.map e)) (eq : c ≫ l = a) :
    Wing P π g u c r := by
  obtain ⟨B, v, b, q, m, f, hp, o, sq, rfl⟩ := w
  obtain ⟨_, y, z, m'⟩ := takePB q (s.map e)
  obtain ⟨d, t', rfl⟩ := splitPB m m' _ (h.comm e)
  obtain ⟨v', ev, rfl⟩ := m'.exists_lift (l ≫ v) r (by rw [Category.assoc, n.w])
  exact ⟨_, _, _, _, t', f.base m', BaseStable.base (P := P) hp m',
    o.base (.of_bot n ev.symm m'),
    .of_bot t (m'.hom_ext
      (by rw [Category.assoc, ev, ← Category.assoc, eq, sq.w, Category.assoc])
      (by rw [Category.assoc, t.w, Category.assoc, Category.assoc, t'.w])) t', rfl⟩

lemma wings [QcqsScheme W] (d : Descends s π P g) (hu : OpenImm u)
    {g' : Y ⟶ L} {u' : W ⟶ Y} (d' : Descends s π P g') (hu' : OpenImm u')
    (w : u ≫ g = u' ≫ g') :
    ∃ (i : ι) (A : Space k) (a : W ⟶ A) (p : A ⟶ s.obj i),
      FinitePresentation p ∧ Wing P π g u a p ∧ Wing P π g' u' a p := by
  obtain ⟨_, _, _, _, m, f, b⟩ := d.wing P h hu
  obtain ⟨_, _, _, _, m', f', b'⟩ := d'.wing P h hu'
  rw [w] at m
  obtain ⟨_, _, _, _, _, _, _, _, n, n', t, e, e'⟩ := h.compare f f' m m'
  exact ⟨_, _, _, _, f.base n, b.advance P h (w.symm ▸ t) n e, b'.advance P h t n' e'⟩

end Wing
end OAI.NumberTheory.Langlands.AG.InvSystem
