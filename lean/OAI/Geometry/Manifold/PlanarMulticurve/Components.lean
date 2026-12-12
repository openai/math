import OAI.Geometry.Manifold.PlanarMulticurve.CurveClasses

/-!
Components of an essential multicurve are smooth Jordan curves. Induction on components reduces
arguments to individual circles.
-/

namespace OAI.Geometry.Manifold.PlanarMulticurve

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing Set Function Filter
open Skein.FramedFamily PlanarIsotopy ExoticSphere.Pages.PlanarCurves Skein.FramedCurve
open scoped _root_.Topology

variable {n : ℕ} {x : ℂ} {γ η c d : Set ℂ}

lemma component_sub (hc : c ∈ components γ) : c ⊆ γ := by
  obtain ⟨x, -, rfl⟩ := hc
  exact connectedComponentIn_subset γ x

lemma component_exists (hx : x ∈ γ) : ∃ c ∈ components γ, x ∈ c :=
  ⟨_, ⟨x, hx, rfl⟩, mem_connectedComponentIn hx⟩

lemma components_union_all (γ : Set ℂ) : ⋃₀ components γ = γ :=
  Subset.antisymm (sUnion_subset fun _ => component_sub) fun _ hx =>
    mem_sUnion.mpr (component_exists hx)

lemma components_empty : components ∅ = ∅ := image_empty _

lemma component_connected (hc : c ∈ components γ) : IsConnected c := by
  obtain ⟨x, hx, rfl⟩ := hc
  exact isConnected_connectedComponentIn_iff.mpr hx

lemma component_eq (hc : c ∈ components γ) (hx : x ∈ c) :
    c = connectedComponentIn γ x := by
  obtain ⟨y, -, rfl⟩ := hc
  exact connectedComponentIn_eq hx

lemma component_unique (hc : c ∈ components γ) (hd : d ∈ components γ)
    (hx : x ∈ c) (hy : x ∈ d) : c = d :=
  (component_eq hc hx).trans (component_eq hd hy).symm

lemma component_sep (hc : c ∈ components γ) (hd : d ∈ components γ)
    (ne : c ≠ d) : Disjoint c d :=
  disjoint_left.mpr fun _ hx hy => ne (component_unique hc hd hx hy)

lemma component_fill (hc : c ∈ components γ) (h : IsPreconnected η)
    (s : η ⊆ γ) (hx : x ∈ c) (hy : x ∈ η) : η ⊆ c :=
  component_eq hc hx ▸ h.subset_connectedComponentIn hy s

lemma components_singleton (h : IsConnected c) : components c = {c} := by
  obtain ⟨x, hx⟩ := h.nonempty
  obtain ⟨d, hd, y⟩ := component_exists hx
  have f (e) (he : e ∈ components c) : e = c :=
    let ⟨_, z⟩ := (component_connected he).nonempty
    (component_sub he).antisymm (component_fill he h.2 Subset.rfl z (component_sub he z))
  exact Subset.antisymm (fun _ he => f _ he) (singleton_subset_iff.mpr
    (show c ∈ components c by simpa only [f d hd] using hd))

lemma multicurve_mk (h : IsCompact γ) (m : ∀ x ∈ γ, InteriorPoint ComplexPlane γ x)
    (s : γ ⊆ puncturedPlane n) :
    Multicurve n γ :=
  ⟨⟨h, fun x hx => .inl (m x hx)⟩, m, s⟩

lemma Multicurve.closed (h : Multicurve n γ) : IsClosed γ := h.compact.isClosed

lemma Multicurve.finite_components (h : Multicurve n γ) : (components γ).Finite := h.finite

lemma Multicurve.germ (h : Multicurve n γ) (hc : c ∈ components γ) (hx : x ∈ c) :
    γ =ᶠ[𝓝 x] c := by
  rw [component_eq hc hx]
  exact h.component_germ (component_sub hc hx)

lemma Multicurve.component_of (h : Multicurve n γ) (p : SmoothJordanCurve c) (s : c ⊆ γ) :
    c ∈ components γ := by
  let : T2Space ComplexPlane.X := inferInstanceAs (T2Space ℂ)
  obtain ⟨f, g, rfl⟩ := p.exists_loop
  obtain ⟨x, hx⟩ := p.connected.nonempty
  have eq : f '' CurveShape.loop.span = range f := image_univ
  refine ⟨x, s hx, Eq.symm ?_⟩
  rw [←eq]
  apply g.eq_of_sub (h.component (s hx)) isPreconnected_connectedComponentIn
  · rw [eq]; exact p.connected.2.subset_connectedComponentIn hx s
  · intro _ e; exact (show False from e).elim

lemma Multicurve.smoothJordanCurve (h : Multicurve n γ) (hc : c ∈ components γ) :
    SmoothJordanCurve c := by
  obtain ⟨R, -, p, -, e⟩ := smoothJordanCurves_of_curve h.compact h.mid
  obtain ⟨x, hx⟩ := (component_connected hc).nonempty
  obtain ⟨d, hd, y⟩ := mem_sUnion.mp (e.symm ▸ component_sub hc hx)
  have s : d ⊆ γ := by rw [←e]; exact subset_sUnion_of_mem hd
  rw [component_unique hc (h.component_of (p hd) s) hx y]
  exact p hd

lemma multicurve_smoothJordanCurve (p : SmoothJordanCurve c) (s : c ⊆ puncturedPlane n) :
    Multicurve n c := by
  let : T2Space ComplexPlane.X := inferInstanceAs (T2Space ℂ)
  refine multicurve_mk p.compact ?_ s
  obtain ⟨f, g, rfl⟩ := p.exists_loop
  rintro _ ⟨x, rfl⟩
  rw [←show f '' CurveShape.loop.span = range f from image_univ]
  exact g.interiorPoint (mem_univ x) id

lemma Multicurve.component_multicurve (h : Multicurve n γ) (hc : c ∈ components γ) :
    Multicurve n c :=
  multicurve_smoothJordanCurve (h.smoothJordanCurve hc) ((component_sub hc).trans h.sub)

lemma EssentialCurve.essentialMulticurve (p : EssentialCurve n c) : EssentialMulticurve n c := by
  refine ⟨multicurve_smoothJordanCurve p.smoothJordanCurve p.sub, ?_⟩
  rw [components_singleton p.smoothJordanCurve.connected]
  rintro d (rfl : d = c)
  exact p

lemma EssentialCurve.essentialClass (p : EssentialCurve n c) :
    EssentialClass n (isotopyClass n c) := ⟨c, p, rfl⟩

lemma Multicurve.components_mono (g : Multicurve n γ) (h : Multicurve n η) (s : γ ⊆ η) :
    components γ ⊆ components η :=
  fun _ hc => h.component_of (g.smoothJordanCurve hc) ((component_sub hc).trans s)

lemma Multicurve.subset_iff (g : Multicurve n γ) (h : Multicurve n η) :
    γ ⊆ η ↔ components γ ⊆ components η := by
  refine ⟨g.components_mono h, fun s => ?_⟩
  rw [←components_union_all γ, ←components_union_all η]
  exact sUnion_mono s

lemma Multicurve.essentialMulticurve_of (g : Multicurve n γ) (h : EssentialMulticurve n η)
    (s : γ ⊆ η) :
    EssentialMulticurve n γ :=
  ⟨g, fun _ hc => h.essentialCurve (g.components_mono h.toMulticurve s hc)⟩

lemma Multicurve.component_back (g : Multicurve n γ) (h : Multicurve n η) (s : γ ⊆ η)
    (hc : c ∈ components η) (hx : x ∈ c) (m : x ∈ γ) :
    c ∈ components γ := by
  obtain ⟨d, hd, hy⟩ := component_exists m
  rw [component_unique hc (g.components_mono h s hd) hx hy]
  exact hd

lemma Multicurve.empty (n : ℕ) : Multicurve n ∅ :=
  multicurve_mk isCompact_empty (by simp) (empty_subset _)

lemma EssentialMulticurve.empty (n : ℕ) : EssentialMulticurve n ∅ :=
  ⟨.empty n, by rw [components_empty]; simp⟩

section
variable {ι : Type} [Finite ι] {u : ι → Set ℂ}

lemma Multicurve.iUnion (h : ∀ i, Multicurve n (u i)) (d : Pairwise (Disjoint on u)) :
    Multicurve n (⋃ i, u i) := by
  refine multicurve_mk (isCompact_iUnion fun i => (h i).compact) ?_
    (iUnion_subset fun i => (h i).sub)
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  exact ((h i).mid x hi).congr (union_germ (fun j => (h j).closed) d hi).symm

lemma components_iUnion (h : ∀ i, Multicurve n (u i)) (d : Pairwise (Disjoint on u)) :
    components (⋃ i, u i) = ⋃ i, components (u i) := by
  have p := Multicurve.iUnion h d
  apply Subset.antisymm
  · intro c hc
    obtain ⟨x, hx⟩ := (component_connected hc).nonempty
    obtain ⟨i, hi⟩ := mem_iUnion.mp (component_sub hc hx)
    exact mem_iUnion.mpr ⟨i, (h i).component_back p (subset_iUnion _ _) hc hx hi⟩
  exact iUnion_subset fun i => (h i).components_mono p (subset_iUnion _ _)

lemma EssentialMulticurve.iUnion (h : ∀ i, EssentialMulticurve n (u i))
    (d : Pairwise (Disjoint on u)) :
    EssentialMulticurve n (⋃ i, u i) := by
  have p i := (h i).toMulticurve
  refine ⟨Multicurve.iUnion p d, ?_⟩
  rw [components_iUnion p d]
  intro c hc
  obtain ⟨i, hi⟩ := mem_iUnion.mp hc
  exact (h i).essentialCurve hi

end

lemma components_disjoint (d : Disjoint γ η) : Disjoint (components γ) (components η) := by
  rw [disjoint_left]
  intro c hc he
  obtain ⟨x, hx⟩ := (component_connected hc).nonempty
  exact disjoint_left.mp d (component_sub hc hx) (component_sub he hx)

lemma Multicurve.union (g : Multicurve n γ) (h : Multicurve n η) (d : Disjoint γ η) :
    Multicurve n (γ ∪ η) := by
  rw [union_eq_iUnion]
  apply Multicurve.iUnion
  · rintro (_|_) <;> assumption
  · rintro (_|_) (_|_) ne
    · contradiction
    · exact d.symm
    · exact d
    · contradiction

lemma Multicurve.components_union (g : Multicurve n γ) (h : Multicurve n η) (d : Disjoint γ η) :
    components (γ ∪ η) = components γ ∪ components η := by
  have p := g.union h d
  refine Subset.antisymm ?_ (union_subset (g.components_mono p subset_union_left)
    (h.components_mono p subset_union_right))
  intro c hc
  obtain ⟨x, hx⟩ := (component_connected hc).nonempty
  rcases component_sub hc hx with m|m
  · exact .inl (g.component_back p subset_union_left hc hx m)
  · exact .inr (h.component_back p subset_union_right hc hx m)

lemma EssentialMulticurve.union (g : EssentialMulticurve n γ) (h : EssentialMulticurve n η)
    (d : Disjoint γ η) :
    EssentialMulticurve n (γ ∪ η) := by
  refine ⟨g.toMulticurve.union h.toMulticurve d, ?_⟩
  rw [g.components_union h.toMulticurve d]
  rintro c (m|m)
  · exact g.essentialCurve m
  · exact h.essentialCurve m

variable {R : Set (Set ℂ)}

lemma Multicurve.portion (g : Multicurve n γ) (s : R ⊆ components γ) :
    Multicurve n (⋃₀ R) ∧ components (⋃₀ R) = R := by
  let : Finite R := g.finite_components.subset s
  rw [sUnion_eq_iUnion]
  have p : ∀ c : R, Multicurve n c := fun c => g.component_multicurve (s c.2)
  have d : Pairwise (Disjoint on (Subtype.val : R → Set ℂ)) :=
    fun _ _ e => component_sep (s (Subtype.property _)) (s (Subtype.property _))
      (fun h => e (Subtype.ext h))
  refine ⟨Multicurve.iUnion p d, ?_⟩
  rw [components_iUnion p d]
  have a : ∀ c : R, components c.val = {c.val} :=
    fun c => components_singleton (component_connected (s c.2))
  simp [a]

private lemma diff_info (g : Multicurve n γ) (h : Multicurve n η) (s : η ⊆ γ) :
    Multicurve n (γ \ η) ∧ components (γ \ η) = components γ \ components η := by
  have eq : γ \ η = ⋃₀ (components γ \ components η) := by
    ext y
    rw [mem_sUnion]
    constructor
    · rintro ⟨m, k⟩
      obtain ⟨c, hc, z⟩ := component_exists m
      exact ⟨c, ⟨hc, fun u => k (component_sub u z)⟩, z⟩
    · rintro ⟨c, ⟨hc, k⟩, z⟩
      exact ⟨component_sub hc z, fun m => k (h.component_back g s hc z m)⟩
  rw [eq]
  exact g.portion sdiff_subset

lemma Multicurve.sdiff (g : Multicurve n γ) (h : Multicurve n η) (s : η ⊆ γ) :
    Multicurve n (γ \ η) := (diff_info g h s).1

lemma Multicurve.components_sdiff (g : Multicurve n γ) (h : Multicurve n η) (s : η ⊆ γ) :
    components (γ \ η) = components γ \ components η := (diff_info g h s).2

lemma Multicurve.erase (g : Multicurve n γ) (hc : c ∈ components γ) :
    Multicurve n (γ \ c) := g.sdiff (g.component_multicurve hc) (component_sub hc)

lemma EssentialMulticurve.erase (g : EssentialMulticurve n γ) (hc : c ∈ components γ) :
    EssentialMulticurve n (γ \ c) :=
  (g.toMulticurve.erase hc).essentialMulticurve_of g sdiff_subset

lemma Multicurve.components_erase (g : Multicurve n γ) (hc : c ∈ components γ) :
    components (γ \ c) = components γ \ {c} := by
  rw [g.components_sdiff (g.component_multicurve hc) (component_sub hc),
    components_singleton (component_connected hc)]

lemma Multicurve.smaller (g : Multicurve n γ) (hc : c ∈ components γ) :
    (components (γ \ c)).ncard < (components γ).ncard := by
  rw [g.components_erase hc]
  exact ncard_lt_ncard ⟨sdiff_subset, fun s => (s hc).2 rfl⟩ g.finite_components

/-! ## Disk circles -/

lemma disk_iff (p : SmoothJordanCurve c) (s : c ⊆ puncturedPlane n) :
    ¬ EssentialCurve n c ↔ closedRegion c ⊆ puncturedPlane n := by
  constructor
  · intro f x hx u
    have h : x ∉ c := fun m => s m u
    exact f ⟨p, s, x, ⟨hx, h⟩, u⟩
  · intro i k
    obtain ⟨x, l, u⟩ := k.inside
    exact i l.1 u

lemma Multicurve.innermost (g : Multicurve n γ) (f : ¬ EssentialMulticurve n γ) :
    ∃ c ∈ components γ, closedRegion c ⊆ puncturedPlane n ∧ Disjoint (closedRegion c) (γ \ c) := by
  let R := {c ∈ components γ | closedRegion c ⊆ puncturedPlane n}
  have r : R ⊆ components γ := fun _ => And.left
  have e : R.Nonempty := by
    by_contra k
    apply f
    refine ⟨g, ?_⟩
    intro c hc
    by_contra l
    exact k ⟨c, hc, (disk_iff (g.smoothJordanCurve hc) ((component_sub hc).trans g.sub)).mp l⟩
  obtain ⟨c, ⟨hc, t⟩, min⟩ := (g.finite_components.subset r).exists_minimalFor closedRegion R e
  refine ⟨c, hc, t, disjoint_left.mpr ?_⟩
  rintro x hx ⟨m, k⟩
  obtain ⟨d, hd, y⟩ := component_exists m
  have sep := component_sep hd hc (fun e => k (e ▸ y))
  have l := (g.smoothJordanCurve hc).in_innerRegion (component_connected hd).2
    (fun _ h => disjoint_left.mp sep h) ⟨x, y, hx, k⟩
  have u := (g.smoothJordanCurve hd).closedRegion_le_innerRegion (g.smoothJordanCurve hc) l
  have i : closedRegion d ⊆ closedRegion c := u.trans sdiff_subset
  have rev : closedRegion c ⊆ closedRegion d := min ⟨hd, i.trans t⟩ i
  obtain ⟨z, hz⟩ := (component_connected hc).nonempty
  exact (u (rev ((g.smoothJordanCurve hc).subset_closedRegion hz))).2 hz

lemma label_empty (n : ℕ) : label n ∅ = 0 := by simp [label, components_empty]

lemma insideParity_empty (x : ℂ) : insideParity ∅ x = 0 := by simp [insideParity, components_empty]

lemma label_single (n : ℕ) (h : IsConnected c) :
    label n c = curveLabel n c := by
  rw [label, components_singleton h]
  exact finsum_mem_singleton

lemma EssentialCurve.label_eq (p : EssentialCurve n c) :
    label n c = Finsupp.single (isotopyClass n c) 1 := by
  rw [label_single n p.smoothJordanCurve.connected, curveLabel, ite_eq_left p]

lemma disk_label (p : SmoothJordanCurve c) (s : closedRegion c ⊆ puncturedPlane n) :
    label n c = 0 := by
  rw [label_single n p.connected, curveLabel]
  exact ite_eq_right ((disk_iff p (p.subset_closedRegion.trans s)).mpr s)

open Classical in
lemma insideParity_single (h : IsConnected c) (x : ℂ) :
    insideParity c x = if x ∈ innerRegion c then 1 else 0 := by
  rw [insideParity, components_singleton h]
  exact finsum_mem_singleton

lemma Multicurve.label_union (g : Multicurve n γ) (h : Multicurve n η) (d : Disjoint γ η) :
    label n (γ ∪ η) = label n γ + label n η := by
  rw [label, g.components_union h d]
  exact finsum_mem_union (components_disjoint d) g.finite_components h.finite_components

lemma Multicurve.insideParity_union (g : Multicurve n γ) (h : Multicurve n η) (d : Disjoint γ η)
    (x : ℂ) :
    insideParity (γ ∪ η) x = insideParity γ x + insideParity η x := by
  rw [insideParity, g.components_union h d]
  exact finsum_mem_union (components_disjoint d) g.finite_components h.finite_components

lemma label_iUnion {ι : Type} [Finite ι] {u : ι → Set ℂ}
    (h : ∀ i, Multicurve n (u i)) (d : Pairwise (Disjoint on u)) :
    label n (⋃ i, u i) = ∑ᶠ i, label n (u i) := by
  rw [label, components_iUnion h d]
  exact finsum_mem_iUnion (fun _ _ ne => components_disjoint (d ne))
    (fun i => (h i).finite_components)

lemma Multicurve.label_split (g : Multicurve n γ) (h : Multicurve n η) (s : η ⊆ γ) :
    label n γ = label n (γ \ η) + label n η := by
  rw [← (g.sdiff h s).label_union h disjoint_sdiff_self_left, sdiff_union_of_subset s]

lemma Multicurve.label_mono (g : Multicurve n γ) (h : Multicurve n η) (s : γ ⊆ η) :
    label n γ ≤ label n η := by
  rw [h.label_split g s]
  exact le_add_self

lemma EssentialMulticurve.label_component (g : EssentialMulticurve n γ) (hc : c ∈ components γ) :
    label n γ = label n (γ \ c) + Finsupp.single (isotopyClass n c) 1 :=
  (g.label_split (g.component_multicurve hc) (component_sub hc)).trans
    (congrArg _ (g.essentialCurve hc).label_eq)

lemma Multicurve.erase_disk (g : Multicurve n γ) (hc : c ∈ components γ)
    (s : closedRegion c ⊆ puncturedPlane n) : label n (γ \ c) = label n γ := by
  rw [g.label_split (g.component_multicurve hc) (component_sub hc),
      disk_label (g.smoothJordanCurve hc) s, add_zero]

lemma Multicurve.label_apply (g : Multicurve n γ) (k : CurveClass) :
    label n γ k = {c ∈ components γ | EssentialCurve n c ∧ isotopyClass n c = k}.ncard := by
  classical
  let p c := EssentialCurve n c ∧ isotopyClass n c = k
  let r := g.finite_components.toFinset
  have e : (r : Set (Set ℂ)) = components γ := g.finite_components.coe_toFinset
  have s : (↑(r.filter p) : Set (Set ℂ)) = {c ∈ components γ | EssentialCurve n c ∧ isotopyClass n c = k} := by
    ext c; simp [p, ←e]
  rw [←s, ncard_coe_finset, label, ←e, finsum_mem_coe_finset, Finsupp.finsetSum_apply]
  have eq (c) : curveLabel n c k = if p c then 1 else 0 := by
    by_cases h : EssentialCurve n c <;> simp [curveLabel, h, p, Finsupp.single_apply]
  simp only [eq]
  simpa only [Nat.cast_id] using (Finset.sum_boole (R := ℕ) p r)

lemma Multicurve.label_support (g : Multicurve n γ) {k : CurveClass} :
    k ∈ (label n γ).support ↔ ∃ c ∈ components γ, EssentialCurve n c ∧ isotopyClass n c = k := by
  rw [Finsupp.mem_support_iff, g.label_apply, ← Nat.pos_iff_ne_zero,
    ncard_pos (g.finite_components.subset (sep_subset _ _))]
  rfl

lemma EssentialMulticurve.support_of (g : EssentialMulticurve n γ) (hc : c ∈ components γ) :
    isotopyClass n c ∈ (label n γ).support :=
  g.label_support.mpr ⟨c, hc, g.essentialCurve hc, rfl⟩

lemma Multicurve.subbatch (g : Multicurve n γ) {b : ClassMultiplicity} (h : b ≤ label n γ) :
    ∃ η ⊆ γ, EssentialMulticurve n η ∧ label n η = b := by
  choose S hs hn using fun k => exists_subset_card_eq ((h k).trans_eq (g.label_apply k))
  let R := ⋃ k, S k
  have s : R ⊆ components γ := iUnion_subset fun k _ hc => (hs k hc).1
  obtain ⟨p, e⟩ := g.portion s
  refine ⟨_, (p.subset_iff g).mpr (e.symm ▸ s), ⟨p, ?_⟩, ?_⟩
  · rw [e]
    intro c hc
    obtain ⟨k, m⟩ := mem_iUnion.mp hc
    exact (hs k m).2.1
  ext k
  have eq : {c ∈ R | EssentialCurve n c ∧ isotopyClass n c = k} = S k := by
    ext c
    constructor
    · rintro ⟨t, -, u⟩
      obtain ⟨l, m⟩ := mem_iUnion.mp t
      exact ((hs l m).2.2.symm.trans u) ▸ m
    · exact fun m => ⟨mem_iUnion.mpr ⟨k, m⟩, (hs k m).2⟩
  rw [p.label_apply, e, eq, hn]

lemma EssentialMulticurve.empty_of_label_zero (g : EssentialMulticurve n γ) (e : label n γ = 0) :
    γ = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨c, hc, -⟩ := component_exists hx
  simpa [e] using g.support_of hc

lemma component_induct {motive : Set ℂ → Prop}
    (step : ∀ γ, (∀ η : Set ℂ, (components η).ncard < (components γ).ncard → motive η) → motive γ)
    (γ : Set ℂ) : motive γ :=
  (measure fun η : Set ℂ => (components η).ncard).wf.induction γ step

lemma Multicurve.induct {motive : Set ℂ → Prop}
    (emp : motive ∅)
    (add : ∀ γ c, Multicurve n γ → SmoothJordanCurve c → c ⊆ puncturedPlane n → Disjoint γ c →
      motive γ → motive (γ ∪ c))
    (g : Multicurve n γ) : motive γ := by
  induction γ using component_induct with
  | _ γ ih =>
    rcases γ.eq_empty_or_nonempty with e|⟨x,hx⟩
    · exact e ▸ emp
    obtain ⟨c, hc, -⟩ := component_exists hx
    rw [←sdiff_union_of_subset (component_sub hc)]
    exact add _ c (g.erase hc) (g.smoothJordanCurve hc) ((component_sub hc).trans g.sub)
      disjoint_sdiff_self_left (ih _ (g.smaller hc) (g.erase hc))

lemma Multicurve.disk_induct {motive : Set ℂ → Prop}
    (base : ∀ γ, EssentialMulticurve n γ → motive γ)
    (add : ∀ γ c, Multicurve n γ → SmoothJordanCurve c → closedRegion c ⊆ puncturedPlane n →
      Disjoint γ (closedRegion c) → motive γ → motive (γ ∪ c))
    (g : Multicurve n γ) : motive γ := by
  induction γ using component_induct with
  | _ γ ih =>
    by_cases k : EssentialMulticurve n γ
    · exact base _ k
    obtain ⟨c, hc, s, d⟩ := g.innermost k
    rw [←sdiff_union_of_subset (component_sub hc)]
    exact add _ c (g.erase hc) (g.smoothJordanCurve hc) s d.symm
      (ih _ (g.smaller hc) (g.erase hc))

end

end OAI.Geometry.Manifold.PlanarMulticurve
