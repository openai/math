module

public import OAI.NumberTheory.Langlands.AG.SchemeDefs
public import OAI.NumberTheory.Langlands.AG.SheafBasic
public import OAI.NumberTheory.Langlands.AG.SpaceBase

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open Langlands

open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {W X Y Z : Space k}
variable {A B : CommAlgCat.{0} k}

lemma isChart_id (A : CommAlgCat.{0} k) : IsChart (X := Spec A) (𝟙 A) :=
  OpenImm.of_isIso (𝟙 (Spec A))

instance (A : CommAlgCat.{0} k) : IsScheme (Spec A) where
  small := small_of_injective (ptSpec A).injective
  exists_chart p := ⟨_, _, isChart_id A, ptSpec A p,
    (ptSpec A).symm_apply_apply p⟩

lemma OpenImm.isChart_iff {f : X ⟶ Y} (h : OpenImm f) {x : X A} :
    IsChart (f.app x) ↔ IsChart x := by
  have := h.mono
  unfold IsChart
  rw [← ofPoint_comp]
  exact ⟨OpenImm.of_comp, fun h' => h'.comp h⟩

lemma OpenImm.scheme {f : X ⟶ Y} (h : OpenImm f) [IsScheme Y] : IsScheme X where
  toZariski := Zariski.of_openImm h
  small := small_of_injective h.injective
  exists_chart p := by
    obtain ⟨A, y, hy, q, e⟩ := IsScheme.exists_chart (ptMap f p)
    obtain ⟨s, hs, x, hx⟩ := (h.near ⟨p, e.symm⟩).exists_away
    obtain ⟨r, hr⟩ := exists_primeMap_toAway hs
    refine ⟨_, x, h.isChart_iff.mp ?_, r, h.injective ?_⟩
    · rw [hx, IsChart, ofPoint_map]
      exact (openImm_toAway _).comp hy
    · rw [ptMap_point, hx, point_map, hr, e]

lemma IsScheme.of_iso [IsScheme X] (e : X ≅ Y) : IsScheme Y :=
  (OpenImm.of_isIso e.inv).scheme

lemma IsAffine.scheme (h : IsAffine X) : IsScheme X := by
  obtain ⟨_, ⟨e⟩⟩ := h
  exact IsScheme.of_iso e

lemma IsAffine.pt : IsAffine (Space.pt k) :=
  ⟨_, ⟨(ptIso k).symm⟩⟩

instance : IsScheme (pt k) := IsAffine.pt.scheme

lemma IsChart.away {x : X A} (h : IsChart x) (s : A) :
    IsChart (X.map (toAway s) x) := by
  rw [IsChart, ofPoint_map]
  exact (openImm_toAway s).comp h

lemma IsChart.point_isOpenEmbedding {x : X A} (h : IsChart x) :
    Topology.IsOpenEmbedding (Space.point x) := by
  have e : Space.point x = ptMap (ofPoint x) ∘ (ptSpec A).symm :=
    funext fun _ => by simp [ptMap_ofPoint]
  rw [e]
  exact h.pt.comp (ptSpec A).symm.isOpenEmbedding

lemma chart_transition {x : X A} {y : X B}
    (hx : IsChart x) (hy : IsChart y)
    {φ : A ⟶ B} (e : X.map φ x = y) :
    OpenImm (Spec.map φ) := by
  have := hx.mono
  refine OpenImm.of_comp (g := ofPoint x) ?_
  rw [← ofPoint_map, e]
  exact hy

lemma IsChart.factor {x : X A} (h : IsChart x) (y : X B)
    (sub : Set.range (Space.point y) ⊆ Set.range (Space.point x)) :
    ∃ φ, X.map φ x = y :=
  h.exists_lift_point y (fun q => by rw [range_ptMap_ofPoint]; exact sub ⟨q, rfl⟩)

lemma IsChart.map_injective {x : X A} (h : IsChart x) :
    Function.Injective (fun φ : A ⟶ B => X.map φ x) :=
  letI := h.mono
  app_injective (ofPoint x)

lemma IsScheme.exists_chart_subset [IsScheme X]
    {S : Set X.Pt} (hS : IsOpen S) {p : X.Pt} (hp : p ∈ S) :
    ∃ (A : _) (x : X A), IsChart x ∧ p ∈ Set.range (point x) ∧ Set.range (point x) ⊆ S := by
  obtain ⟨A, x, hx, q, rfl⟩ := IsScheme.exists_chart p
  obtain ⟨s, hs, h⟩ := ((pt_isOpen_iff_near S).mp hS x q hp).exists_away
  obtain ⟨r, hr⟩ := exists_primeMap_toAway hs
  exact ⟨_, _, hx.away s, ⟨r, by rw [point_map, hr]⟩, Set.range_subset_iff.mpr h⟩

lemma Chart.joint [IsScheme X] : ZarJoint (Chart.ι (X := X)) := by
  refine .of_open Chart.openImm fun p => ?_
  simpa only [Chart.range_ptMap] using Chart.cover p

lemma zar_factors_chart [IsScheme X] (x : X A) :
    ZLocal A (fun φ => ∃ (B : _) (y : X B), IsChart y ∧ ∃ ψ, X.map ψ y = X.map φ x) :=
  (Chart.joint x).mono fun _ ⟨c, h⟩ => ⟨_, c.x, c.isChart, h⟩

lemma IsScheme.of_cover [Zariski X] {ι : Type*} [Small.{0} ι]
    {W : ι → Space k} {f : ∀ i, W i ⟶ X}
    (ho : ∀ i, OpenImm (f i))
    (hc : ∀ p, ∃ i, p ∈ Set.range (ptMap (f i)))
    (h : ∀ i, IsScheme (W i)) : IsScheme X where
  small := by
    refine small_of_surjective (f := fun t : Σ i, (W i).Pt => ptMap (f t.1) t.2) (fun p => ?_)
    obtain ⟨i, t, e⟩ := hc p
    exact ⟨⟨i, t⟩, e⟩
  exists_chart p := by
    obtain ⟨i, t, rfl⟩ := hc p
    obtain ⟨A, x, hx, q, rfl⟩ := IsScheme.exists_chart t
    exact ⟨_, _, (ho i).isChart_iff.mpr hx, q, rfl⟩

lemma IsScheme.of_base_cover [Zariski X] (f : X ⟶ Y)
    {ι : Type*} [Small.{0} ι] {W : ι → Space k} {a : ∀ i, W i ⟶ Y}
    (ho : ∀ i, OpenImm (a i)) (hc : ∀ p, ∃ i, p ∈ Set.range (ptMap (a i)))
    (h : ∀ i, IsScheme (pb f (a i))) :
    IsScheme X := by
  refine of_cover (fun i => (ho i).pb_fst f) (fun p => ?_) h
  obtain ⟨i, hi⟩ := hc (ptMap f p)
  exact ⟨i, by rw [(pb.isPullback ..).range_ptMap]; exact hi⟩

lemma IsScheme.of_base_chart [Zariski X] [IsScheme Y] (f : X ⟶ Y)
    (h : ∀ ⦃A⦄ (y : Y A), IsChart y → IsScheme (pb f (ofPoint y))) :
    IsScheme X := by
  choose c hc using Chart.cover (X := Y)
  exact of_base_cover f (fun p => (c p).openImm)
    (fun p => ⟨p, by rw [Chart.range_ptMap]; exact hc p⟩)
    (fun p => h _ (c p).isChart)

end OAI.NumberTheory.Langlands.AG
