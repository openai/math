module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Site.Location
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Family
public import OAI.NumberTheory.Langlands.AG.QcqsMap
import OAI.NumberTheory.Langlands.AG.Locally

/-! # Covering families and coherent charts -/

@[expose] public section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory NumberTheory.Langlands.AG Space

variable {S : Site} {X Y Z : Spc}

lemma Family.cover_of_range [S.Spatial] (Q : Family X) (hc : ∀ i, S.Chart (Q.u i))
    (h : ∀ x, ∃ i, x ∈ Set.range (ptMap (Q.u i))) : Q.Cover S where
  chart := hc
  lift p x := by
    obtain ⟨i, hi⟩ := h (⟨p, x⟩ : S.Pt X).loc
    obtain ⟨⟨p, y⟩, e⟩ := S.map_lift (hc i) _ hi
    cases e
    exact ⟨i, y, rfl⟩

namespace Site

open NumberTheory.Langlands

/-- A chart which is relatively a qcqs scheme. -/
structure QMap (S : Site) {X Y : Spc} (f : X ⟶ Y) : Prop where
  chart : S.Chart f
  qcqs : QcqsMap f

variable {f : X ⟶ Y}

lemma QMap.comp {g : Y ⟶ Z} (hf : S.QMap f) (hg : S.QMap g) : S.QMap (f ≫ g) :=
  ⟨S.comp hf.chart hg.chart, hf.qcqs.comp hg.qcqs⟩

instance : CompStable (@QMap S) :=
  ⟨fun _ => ⟨S.id _, CompStable.id _⟩, QMap.comp⟩

instance : BaseStable (@QMap S) :=
  ⟨fun h sq => ⟨S.base_change sq.flip h.chart, h.qcqs.base sq⟩⟩

variable [S.Spatial]

lemma chart_scheme (hc : S.Chart f) [IsScheme Y] : IsScheme X :=
  (Spatial.et hc).representable.scheme

lemma near_affine [IsScheme X] {P : ∀ {U}, (U ⟶ X) → Prop} {p : S.Pt X}
    (mono : ∀ {U V} {u : U ⟶ X}, P u → ∀ g : V ⟶ U, P (g ≫ u))
    (h : p.Near P) :
    p.Near (fun {U} u => IsAffine U ∧ P u) := by
  obtain ⟨U, u, hc, hu, q, rfl⟩ := h
  have := chart_scheme hc
  obtain ⟨c, h⟩ := AG.Chart.cover q.loc
  have hj := Spatial.chart (S := S) c.openImm
  rw [← c.range_ptMap] at h
  obtain ⟨r, rfl⟩ := S.map_lift hj q h
  exact ⟨_, _, S.comp hj hc, ⟨.spec _, mono hu _⟩, r, rfl⟩

lemma finite_cover [CompactSpace X.Pt] {P : ∀ {U}, (U ⟶ X) → Prop}
    (h : ∀ p : S.Pt X, p.Near P) :
    ∃ Q : Family X, Finite Q.I ∧ Q.Cover S ∧ ∀ i, P (Q.u i) := by
  choose U u hc hu lift using h
  let V p := Set.range (ptMap (u p))
  have hcov : Set.univ ⊆ ⋃ p, V p := by
    intro x _
    obtain ⟨p, rfl⟩ := S.loc_surjective X x
    obtain ⟨q, e⟩ := lift p
    exact Set.mem_iUnion.mpr ⟨p, _, (q.loc_map _).symm.trans (congrArg _ e)⟩
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover V
    (fun p => (S.isOpenMap_ptMap (hc p)).isOpen_range) hcov
  let Q : Family X := ⟨T, fun i => U i, fun i => u i⟩
  refine ⟨Q, inferInstanceAs (Finite T), Q.cover_of_range (fun i => hc _) (fun x => ?_),
    fun i => hu _⟩
  obtain ⟨p, hp, hx⟩ := Set.mem_iUnion₂.mp (hT (Set.mem_univ x))
  exact ⟨⟨p, hp⟩, hx⟩

lemma finite_qCover [QcqsScheme X] {P : ∀ {U}, (U ⟶ X) → Prop}
    (mono : ∀ {U V} {u : U ⟶ X}, P u → ∀ g : V ⟶ U, P (g ≫ u))
    (h : ∀ p : S.Pt X, p.Near P) :
    ∃ Q : Family X, Finite Q.I ∧ Q.Cover S ∧
      (∀ i, S.QMap (Q.u i)) ∧ ∀ i, P (Q.u i) := by
  obtain ⟨Q, f, hc, hx⟩ := finite_cover fun p => near_affine mono (h p)
  exact ⟨Q, f, hc, fun i =>
    have := (hx i).1.qcqs
    ⟨hc.chart i, qcqsMap _⟩, fun i => (hx i).2⟩

end Site
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
