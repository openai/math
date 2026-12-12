import OAI.Geometry.Manifold.PlanarMulticurve.Components

/-!
Diffeomorphisms of punctured pages preserve essential curves and transport their isotopy classes.
-/

namespace OAI.Geometry.Manifold.PlanarMulticurve

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing Set Function Filter
open Skein.FramedFamily PlanarIsotopy ExoticSphere.Pages.PlanarCurves Skein.FramedCurve
open scoped _root_.Topology

variable {n m : ℕ} {c d γ η u : Set ℂ} {x : ℂ} {k : CurveClass}
  {f g : ℂ → ℂ}

/-- The plane diffeomorphisms on page domains. -/
structure PageMap (n m : ℕ) (f : ℂ → ℂ) : Prop where
  localDiffeoAt : ∀ x ∈ puncturedPlane n, Skein.FramedFamily.LocalDiffeoAt ComplexPlane ComplexPlane f x
  bij : BijOn f (puncturedPlane n) (puncturedPlane m)

lemma smoothJordanCurve_image (o : IsOpen u) (hf : ∀ x ∈ u,
      Skein.FramedFamily.LocalDiffeoAt ComplexPlane ComplexPlane f x)
    (i : InjOn f u) (p : SmoothJordanCurve c) (s : c ⊆ u) :
    SmoothJordanCurve (f '' c) := by
  have : Nonempty ComplexPlane.X := ⟨(0 : ℂ)⟩
  exact p.chart (openPartialDiffeo (A := ComplexPlane) (B := ComplexPlane) (f := f) (s := u) o hf i)
    s

lemma innerRegion_eq (p : SmoothJordanCurve c) {K : Set ℂ}
    (compact : IsCompact K) (o : IsOpen (K \ c)) (e : (K \ c).Nonempty) :
    K \ c = innerRegion c := by
  classical
  have aux (t : Set ℂ) (h : IsPreconnected t) (s : t ⊆ cᶜ) :
      t ⊆ K \ c ∨ t ⊆ Kᶜ :=
    h.subset_or_subset o compact.isClosed.isOpen_compl
      (disjoint_left.mpr fun _ hx h => h hx.1)
      (fun x hx => if m : x ∈ K then Or.inl ⟨m, s hx⟩ else Or.inr m)
  have dl : outerRegion c ⊆ Kᶜ := by
    apply (aux _ p.connected_outerRegion.2 p.avoids).resolve_left
    intro s
    obtain ⟨x, hx, u⟩ := (Filter.nonempty_of_mem (inter_mem
      p.compact_closedRegion.compl_mem_cocompact compact.compl_mem_cocompact))
    exact u (s hx).1
  have i : K \ c ⊆ innerRegion c := by
    intro x hx
    refine ⟨?_, hx.2⟩
    by_contra n
    exact dl n hx.1
  apply i.antisymm
  apply (aux _ p.connected_innerRegion.2 (fun _ hx => hx.2)).resolve_right
  intro s; obtain ⟨x, hx⟩ := e; exact s (i hx) hx.1

lemma innerRegion_image (o : IsOpen u) (hf : ∀ x ∈ u, Skein.FramedFamily.LocalDiffeoAt ComplexPlane
      ComplexPlane f x)
    (i : InjOn f u) (p : SmoothJordanCurve c) (s : closedRegion c ⊆ u) :
    f '' innerRegion c = innerRegion (f '' c) := by
  have eq : f '' innerRegion c = f '' closedRegion c \ f '' c := by
    rw [innerRegion, (i.mono s).image_sdiff, inter_eq_self_of_subset_right p.subset_closedRegion]
  rw [eq]
  apply innerRegion_eq (smoothJordanCurve_image o hf i p (p.subset_closedRegion.trans s))
  · exact p.compact_closedRegion.image_of_continuousOn
      (fun x hx => (hf _ (s hx)).continuous.continuousWithinAt)
  · rw [←eq]
    exact LocalDiffeoAt.isOpen_image (A := ComplexPlane) (B := ComplexPlane)
      (f := f) _ p.open_innerRegion
      (fun x hx => hf x (s hx.1))
  · rw [←eq]
    exact p.connected_innerRegion.nonempty.image _

lemma closedRegion_image (o : IsOpen u) (hf : ∀ x ∈ u, Skein.FramedFamily.LocalDiffeoAt ComplexPlane
      ComplexPlane f x)
    (i : InjOn f u) (p : SmoothJordanCurve c) (s : closedRegion c ⊆ u) :
    f '' closedRegion c = closedRegion (f '' c) := by
  have q := smoothJordanCurve_image o hf i p (p.subset_closedRegion.trans s)
  rw [←sdiff_union_of_subset p.subset_closedRegion, image_union, ←innerRegion,
    innerRegion_image o hf i p s, innerRegion, sdiff_union_of_subset q.subset_closedRegion]

lemma Multicurve.image (p : Multicurve n γ)
    (o : IsOpen u) (hf : ∀ x ∈ u, Skein.FramedFamily.LocalDiffeoAt ComplexPlane ComplexPlane f x)
    (i : InjOn f u) (s : γ ⊆ u) (t : MapsTo f γ (puncturedPlane m)) :
    Multicurve m (f '' γ) := by
  have : Finite (components γ) := p.finite_components
  rw [←components_union_all γ, sUnion_eq_iUnion]
  rw [image_iUnion]
  apply Multicurve.iUnion
  · intro c
    exact multicurve_smoothJordanCurve (smoothJordanCurve_image o hf i (p.smoothJordanCurve c.2)
        ((component_sub c.2).trans s))
      ((image_mono (component_sub c.2)).trans t.image_subset)
  · intro c d e
    exact (component_sep c.2 d.2 (fun h => e (Subtype.ext h))).image i
      ((component_sub c.2).trans s) ((component_sub d.2).trans s)

/-! ## Page maps -/

namespace PageMap

variable (F : PageMap n m f)

include F

lemma maps : MapsTo f (puncturedPlane n) (puncturedPlane m) := F.bij.mapsTo

lemma inj : InjOn f (puncturedPlane n) := F.bij.injOn

lemma multicurve (p : Multicurve n γ) : Multicurve m (f '' γ) :=
  p.image (open_puncturedPlane n) F.localDiffeoAt F.inj p.sub (fun _ hx => F.maps (p.sub hx))

lemma smoothJordanCurve (p : SmoothJordanCurve c) (s : c ⊆ puncturedPlane n) :
    SmoothJordanCurve (f '' c) := smoothJordanCurve_image (open_puncturedPlane n) F.localDiffeoAt
      F.inj p s

lemma component (p : Multicurve n γ) (hc : c ∈ components γ) :
    f '' c ∈ components (f '' γ) :=
  (F.multicurve p).component_of (F.smoothJordanCurve (p.smoothJordanCurve hc)
      ((component_sub hc).trans p.sub))
    (image_mono (component_sub hc))

lemma components_eq (p : Multicurve n γ) :
    components (f '' γ) = image f '' components γ := by
  refine Subset.antisymm ?_ (image_subset_iff.mpr (fun _ => F.component p))
  intro d hd
  obtain ⟨_, hx⟩ := (component_connected hd).nonempty
  obtain ⟨x, h, rfl⟩ := component_sub hd hx
  obtain ⟨c, hc, y⟩ := component_exists h
  exact ⟨c, hc, component_unique (F.component p hc) hd (mem_image_of_mem f y) hx⟩

lemma left : LeftInvOn (invFunOn f (puncturedPlane n)) f (puncturedPlane n) :=
  F.inj.leftInvOn_invFunOn

lemma right : LeftInvOn f (invFunOn f (puncturedPlane n)) (puncturedPlane m) := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := F.bij.surjOn hy
  rw [F.left hx]

lemma symm : PageMap m n (invFunOn f (puncturedPlane n)) := by
  refine ⟨?_, F.bij.symm ⟨F.right, F.left⟩⟩
  intro y hy
  obtain ⟨x, hx, rfl⟩ := F.bij.surjOn hy
  exact (F.localDiffeoAt x hx).of_left
    (mem_of_superset ((open_puncturedPlane n).mem_nhds hx) fun _ hz => F.left hz)

lemma left_image (s : c ⊆ puncturedPlane n) :
    invFunOn f (puncturedPlane n) '' (f '' c) = c :=
  LeftInvOn.image_image (fun _ hx => F.left (s hx))

lemma right_image (s : c ⊆ puncturedPlane m) :
    f '' (invFunOn f (puncturedPlane n) '' c) = c :=
  LeftInvOn.image_image (fun _ hx => F.right (s hx))

lemma disk (p : SmoothJordanCurve c) (s : closedRegion c ⊆ puncturedPlane n) :
    closedRegion (f '' c) ⊆ puncturedPlane m := by
  rw [←closedRegion_image (open_puncturedPlane n) F.localDiffeoAt F.inj p s]
  exact (image_mono s).trans F.maps.image_subset

lemma essentialCurve (p : EssentialCurve n c) : EssentialCurve m (f '' c) := by
  by_contra t
  have q := F.smoothJordanCurve p.smoothJordanCurve p.sub
  have w : f '' c ⊆ puncturedPlane m := (image_mono p.sub).trans F.maps.image_subset
  have r := F.symm.disk q ((disk_iff q w).mp t)
  rw [F.left_image p.sub] at r
  exact (disk_iff p.smoothJordanCurve p.sub).mpr r p

lemma essentialCurve_iff (s : c ⊆ puncturedPlane n) :
    EssentialCurve m (f '' c) ↔ EssentialCurve n c := by
  refine ⟨fun p => ?_, F.essentialCurve⟩
  have := F.symm.essentialCurve p
  rwa [F.left_image s] at this

lemma essentialMulticurve (p : EssentialMulticurve n γ) : EssentialMulticurve m (f '' γ) := by
  refine ⟨F.multicurve p.toMulticurve, ?_⟩
  rw [F.components_eq p.toMulticurve]
  rintro _ ⟨c, hc, rfl⟩
  exact F.essentialCurve (p.essentialCurve hc)

lemma isotopicWithin (s : c ⊆ puncturedPlane n) (h : IsotopicWithin ComplexPlane
      (puncturedPlane n) c d) :
    IsotopicWithin ComplexPlane (puncturedPlane m) (f '' c) (f '' d) := by
  let : T2Space ComplexPlane.X := inferInstanceAs (T2Space ℂ)
  exact (h.go (open_puncturedPlane n) Subset.rfl F.localDiffeoAt F.inj s).mono F.maps.image_subset

end PageMap

lemma pageMap_ambientIsotopy {p : CompactIsotopy ComplexPlane} (w : p.Within (puncturedPlane n))
    (t : ℝ) :
    PageMap n n (p.f t) :=
  ⟨fun x _ => p.localDiffeoAt t x,
   w.maps t, (p.f t).injective.injOn, (w.image t).ge⟩

lemma isotopicWithin_sub (s : c ⊆ puncturedPlane n) (h : IsotopicWithin ComplexPlane
      (puncturedPlane n) c d) :
    d ⊆ puncturedPlane n := by
  obtain ⟨p, w, rfl⟩ := h
  exact (image_mono s).trans (w.maps 1).image_subset

lemma Multicurve.isotopicWithin (p : Multicurve n γ) (h : IsotopicWithin ComplexPlane
      (puncturedPlane n) γ η) :
    Multicurve n η := by
  obtain ⟨r, w, rfl⟩ := h
  exact (pageMap_ambientIsotopy w 1).multicurve p

lemma EssentialCurve.isotopicWithin (p : EssentialCurve n c)
    (h : IsotopicWithin ComplexPlane (puncturedPlane n) c d) :
    EssentialCurve n d := by
  obtain ⟨r, w, rfl⟩ := h
  exact (pageMap_ambientIsotopy w 1).essentialCurve p

lemma EssentialMulticurve.isotopicWithin (p : EssentialMulticurve n γ)
    (h : IsotopicWithin ComplexPlane (puncturedPlane n) γ η) :
    EssentialMulticurve n η := by
  obtain ⟨r, w, rfl⟩ := h
  exact (pageMap_ambientIsotopy w 1).essentialMulticurve p

lemma isotopyClass_self (n : ℕ) (c : Set ℂ) : c ∈ isotopyClass n c := IsotopicWithin.refl

lemma isotopyClass_eq :
    isotopyClass n c = isotopyClass n d ↔ IsotopicWithin ComplexPlane (puncturedPlane n) c d := by
  constructor
  · intro e
    change d ∈ isotopyClass n c
    rw [e]
    exact isotopyClass_self ..
  intro h
  exact Subset.antisymm (fun _ => h.symm.trans) (fun _ => h.trans)

lemma isotopyClass_ambientIsotopy {p : CompactIsotopy ComplexPlane}
    (w : p.Within (puncturedPlane n)) (c : Set ℂ) :
    isotopyClass n (p.f 1 '' c) = isotopyClass n c :=
  (isotopyClass_eq.mpr ⟨p, w, rfl⟩).symm

lemma EssentialClass.essentialCurve (t : EssentialClass n k) (m : c ∈ k) :
    EssentialCurve n c := by
  obtain ⟨d, p, rfl⟩ := t
  exact p.isotopicWithin m

lemma EssentialClass.isotopyClass_iff (t : EssentialClass n k) :
    isotopyClass n c = k ↔ c ∈ k := by
  obtain ⟨d, -, rfl⟩ := t
  rw [eq_comm, isotopyClass_eq]
  rfl

lemma essentialClass_isotopyClass : EssentialClass n (isotopyClass n c) ↔ EssentialCurve n c :=
  ⟨fun t => t.essentialCurve (isotopyClass_self ..), fun p => p.essentialClass⟩

def mapClass (f : ℂ → ℂ) (k : CurveClass) : CurveClass := image f '' k

def mapMultiplicity (f : ℂ → ℂ) (b : ClassMultiplicity) : ClassMultiplicity :=
  b.mapDomain (mapClass f)

lemma mapMultiplicity_zero (f : ℂ → ℂ) : mapMultiplicity f 0 = 0 := by simp [mapMultiplicity]

lemma mapMultiplicity_add (f : ℂ → ℂ) (a b : ClassMultiplicity) :
    mapMultiplicity f (a+b) = mapMultiplicity f a + mapMultiplicity f b := Finsupp.mapDomain_add

lemma mapMultiplicity_single (f : ℂ → ℂ) (k : CurveClass) (r : ℕ) :
    mapMultiplicity f (Finsupp.single k r) = Finsupp.single (mapClass f k) r :=
  Finsupp.mapDomain_single

namespace PageMap

variable (F : PageMap n m f)

include F

lemma mapClass_isotopyClass (s : c ⊆ puncturedPlane n) :
    mapClass f (isotopyClass n c) = isotopyClass m (f '' c) := by
  refine Subset.antisymm (image_subset_iff.mpr (fun _ => F.isotopicWithin s)) ?_
  intro d h
  have u := (image_mono s).trans F.maps.image_subset
  have h' := F.symm.isotopicWithin u h
  rw [F.left_image s] at h'
  exact ⟨_, h', F.right_image (isotopicWithin_sub u h)⟩

lemma label_mapMultiplicity (p : Multicurve n γ) :
    label m (f '' γ) = mapMultiplicity f (label n γ) := by
  refine Multicurve.induct (motive := fun γ => label m (f '' γ) = mapMultiplicity f (label n γ))
    (by rw [image_empty, label_empty, label_empty, mapMultiplicity_zero]) ?_ p
  intro γ c q hc s d ih
  rw [image_union, (F.multicurve q).label_union (F.multicurve (multicurve_smoothJordanCurve hc s))
      (d.image F.inj q.sub s),
    q.label_union (multicurve_smoothJordanCurve hc s) d, mapMultiplicity_add, ih,
    label_single m (F.smoothJordanCurve hc s).connected, label_single n hc.connected]
  by_cases t : EssentialCurve n c
  · simp [curveLabel, t, F.essentialCurve t, mapMultiplicity_single, F.mapClass_isotopyClass s]
  · simp [curveLabel, F.essentialCurve_iff s, t, mapMultiplicity_zero]

end PageMap

lemma Multicurve.label_essentialClass (p : Multicurve n γ) (h : k ∈ (label n γ).support) :
    EssentialClass n k := by
  obtain ⟨c, -, q, rfl⟩ := p.label_support.mp h
  exact q.essentialClass

lemma Multicurve.label_isotopicWithin (p : Multicurve n γ)
    (h : IsotopicWithin ComplexPlane (puncturedPlane n) γ η) :
    label n γ = label n η := by
  obtain ⟨r, w, rfl⟩ := h
  have F := pageMap_ambientIsotopy w 1
  rw [F.label_mapMultiplicity p]
  symm
  refine Eq.trans (Finsupp.mapDomain_congr (g := id) ?_) Finsupp.mapDomain_id
  intro k hk
  obtain ⟨c, q, rfl⟩ := p.label_essentialClass hk
  exact (F.mapClass_isotopyClass q.sub).trans (isotopyClass_ambientIsotopy w c)

lemma enclosedPunctures_isotopyClass (n : ℕ) (c : Set ℂ) :
    enclosedPunctures n (isotopyClass n c) = punctures n ∩ innerRegion c := by
  ext x
  constructor
  · rintro ⟨hx, d, ⟨p, w, rfl⟩, h⟩
    obtain ⟨y, hy, e⟩ := (diffeo_innerRegion (p.f 1) c).ge h
    have f : p.f 1 x = x := w.fixed 1 (fun t => t hx)
    have eq := (p.f 1).injective (e.trans f.symm)
    exact ⟨hx, eq ▸ hy⟩
  · exact fun ⟨hx, h⟩ => ⟨hx, c, isotopyClass_self .., h⟩

lemma Multicurve.insideParity_hole (p : Multicurve n γ) (hx : x ∈ punctures n) :
    insideParity γ x = classParity n (label n γ) x := by
  classical
  refine Multicurve.induct (motive := fun γ => insideParity γ x = classParity n (label n γ) x)
    (by rw [insideParity_empty, label_empty, classParity_zero]) ?_ p
  intro γ c q hc s d ih
  rw [q.insideParity_union (multicurve_smoothJordanCurve hc s) d,
      q.label_union (multicurve_smoothJordanCurve hc s) d, ih,
    classParity_add, insideParity_single hc.connected]
  by_cases t : EssentialCurve n c
  · rw [t.label_eq, classParity_single]
    simp [enclosedPunctures_isotopyClass, hx]
  have u : x ∉ innerRegion c := fun h => t ⟨hc, s, x, h, hx⟩
  rw [ite_eq_right u, label_single _ hc.connected, curveLabel, ite_eq_right t, classParity_zero]

lemma Multicurve.evenAtPunctures_iff (p : Multicurve n γ) :
    EvenAtPunctures n (label n γ) ↔ ∀ x ∈ punctures n, insideParity γ x = 0 := by
  unfold EvenAtPunctures
  exact forall₂_congr fun _ hx => by rw [p.insideParity_hole hx]

/-! ## Bridge for maps on subtype pages -/

open Classical in
/-- Underlying plane map, arbitrary off page. -/
def planeOf (a : (page n).X → (page m).X) (x : ℂ) : ℂ :=
  if h : x ∈ puncturedPlane n then (a ⟨x, h⟩).1 else x

lemma plane_val (a : (page n).X → (page m).X) (x : (page n).X) :
    planeOf a x.1 = (a x).1 := by rw [planeOf,dite_eq_left (show x.1 ∈ puncturedPlane n from x.2)]; rfl

lemma plane_localDiffeoAt {a : (page n).X → (page m).X} {x : (page n).X}
    (h : Skein.FramedFamily.LocalDiffeoAt (page n).toOpenManifold (page m).toOpenManifold a x) :
    Skein.FramedFamily.LocalDiffeoAt ComplexPlane ComplexPlane (planeOf a) x.1 := by
  have i : Skein.FramedFamily.LocalDiffeoAt (page n).toOpenManifold ComplexPlane Subtype.val x :=
    ((positive_val n).pointwise _).regular
  have j :
      Skein.FramedFamily.LocalDiffeoAt (page m).toOpenManifold ComplexPlane Subtype.val (a x) :=
    ((positive_val m).pointwise _).regular
  have t := j.comp h
  rw [← i.at_inv] at t
  apply (t.comp i.localDiffeoAt_inv).congr
  filter_upwards [i.right] with y hy
  exact (plane_val a (i.inv y)).symm.trans (congrArg (planeOf a) hy)

lemma pageMap_plane {a : (page n).X → (page m).X}
    (h : ∀ x, Skein.FramedFamily.LocalDiffeoAt (page n).toOpenManifold (page m).toOpenManifold a x)
      (bij : Bijective a) :
    PageMap n m (planeOf a) := by
  refine ⟨fun x hx => plane_localDiffeoAt (h ⟨x, hx⟩), ?_, ?_, ?_⟩
  · intro x hx
    rw [planeOf, dite_eq_left hx]; exact (a ⟨x, hx⟩).2
  · intro x hx y hy e
    rw [planeOf, dite_eq_left hx, planeOf, dite_eq_left hy] at e
    exact congrArg Subtype.val (bij.1 (Subtype.ext e))
  · intro y hy
    obtain ⟨x, e⟩ := bij.2 ⟨y, hy⟩
    exact ⟨x.1, x.2, (plane_val a x).trans (congrArg Subtype.val e)⟩

end

end OAI.Geometry.Manifold.PlanarMulticurve
