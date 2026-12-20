module

public import Mathlib.AlgebraicGeometry.Sites.Representability

/-!
## Representability via explicit charts

Convenience wrappers for Mathlib's `Scheme.LocalRepresentability`.
-/

@[expose] public noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits Opposite

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.OpenAtlas

universe u
variable {F : Scheme.{u}ᵒᵖ ⥤ Type u} {X Y : Scheme.{u}}

/-- An open condition on a functor of points, given as an open
of each test scheme with a point in F. -/
structure Window (F : Scheme.{u}ᵒᵖ ⥤ Type u) where
  locus {X : Scheme.{u}} : F.obj (op X) → X.Opens
  natural {X Y : Scheme.{u}} (f : Y ⟶ X) (x : F.obj (op X)) :
    locus (F.map f.op x) = f ⁻¹ᵁ locus x

structure Chart (W : Window F) (x : F.obj (op X)) : Prop where
  lands : W.locus x = ⊤
  universal {Y : Scheme.{u}} (y : F.obj (op Y)) :
    W.locus y = ⊤ → ∃! f : Y ⟶ X, F.map f.op x = y

def Model (x : F.obj (op X)) : Prop :=
  ∀ {Y : Scheme.{u}} (y : F.obj (op Y)), ∃! f : Y ⟶ X, F.map f.op x = y

variable {W : Window F} {x : F.obj (op X)} {y : F.obj (op Y)}

lemma locus_map_eq_top (h : W.locus x = ⊤) (f : Y ⟶ X) :
    W.locus (F.map f.op x) = ⊤ := by rw [W.natural, h, Scheme.Hom.preimage_top]

lemma map_comp_apply {Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y) (x : F.obj (op X)) :
    F.map (g ≫ f).op x = F.map g.op (F.map f.op x) :=
  F.map_comp_apply ..

lemma Chart.of_affine (hF : Presieve.IsSheaf Scheme.zariskiTopology F)
    (hx : W.locus x = ⊤)
    (h : ∀ {Y : Scheme.{u}} [IsAffine Y] (y : F.obj (op Y)),
      W.locus y = ⊤ → ∃! f : Y ⟶ X, F.map f.op x = y) :
    Chart W x := by
  have uniq {Y : Scheme.{u}} (a b : Y ⟶ X) (e : F.map a.op x = F.map b.op x) : a = b := by
    apply Y.affineCover.hom_ext
    intro i
    exact (h _ (locus_map_eq_top hx (Y.affineCover.f i ≫ a))).unique rfl
      (by rw [map_comp_apply, map_comp_apply, e])
  refine ⟨hx, ?_⟩
  intro Y y hy
  let C := Y.affineCover
  choose f hf using fun i => (h _ (locus_map_eq_top hy (C.f i))).exists
  let g := C.glueMorphisms f fun i j =>
    uniq _ _ (by rw [map_comp_apply, map_comp_apply, hf, hf, ← map_comp_apply,
      ← map_comp_apply, pullback.condition])
  have hg : F.map g.op x = y := by
    apply (hF.isSheafFor _ C.mem_grothendieckTopology).isSeparatedFor.ext
    rintro - - ⟨i⟩
    unfold g
    rw [← map_comp_apply, C.ι_glueMorphisms, hf]
  exact ⟨g, hg, fun a ha => uniq _ _ (ha.trans hg.symm)⟩

lemma Chart.ext (hx : Chart W x) {a b : Y ⟶ X}
    (e : F.map a.op x = F.map b.op x) : a = b :=
  (hx.universal _ (locus_map_eq_top hx.lands b)).unique e rfl

lemma Model.ext (hx : Model x) {a b : Y ⟶ X}
    (e : F.map a.op x = F.map b.op x) : a = b :=
  (hx _).unique e rfl

lemma Window.locus_ι (W : Window F) (y : F.obj (op Y)) :
    W.locus (F.map (W.locus y).ι.op y) = ⊤ := by simp [W.natural]

lemma Window.lift (W : Window F) {y : F.obj (op Y)} (g : X ⟶ Y)
    (h : W.locus (F.map g.op y) = ⊤) : ∃ i, i ≫ (W.locus y).ι = g := by
  rw [W.natural] at h
  have : Set.range g ⊆ Set.range (W.locus y).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    change x ∈ g ⁻¹ᵁ W.locus y
    rw [h]; trivial
  exact ⟨_, IsOpenImmersion.lift_fac _ _ this⟩

lemma Chart.relative (h : Chart W x) :
    IsOpenImmersion.presheaf (yonedaEquiv.symm x) := by
  apply MorphismProperty.relative.of_exists
  intro Y g
  obtain ⟨y, rfl⟩ := yonedaEquiv.symm.surjective g
  obtain ⟨i, hi, -⟩ := h.universal _ (W.locus_ι y)
  refine ⟨_, yoneda.map i, (W.locus y).ι, ?_, inferInstance⟩
  apply IsPullback.of_forall_isPullback_app
  rintro ⟨Z⟩
  rw [Types.isPullback_iff]
  refine ⟨?_, ?_, ?_⟩
  · ext a
    change F.map (a ≫ i).op x = F.map (a ≫ (W.locus y).ι).op y
    rw [map_comp_apply, map_comp_apply, hi]
  · rintro a b ⟨-,e⟩; exact (cancel_mono (W.locus y).ι).mp e
  · intro a b e
    change F.map a.op x = F.map b.op y at e
    obtain ⟨w, hw⟩ := W.lift (y := y) b (by rw [← e]; exact locus_map_eq_top h.lands a)
    refine ⟨w, show w ≫ i = a from h.ext ?_, hw⟩
    rw [map_comp_apply, hi, ← map_comp_apply, hw, e]

theorem exists_model {ι : Type u} (W : ι → Window F)
    (hF : Presieve.IsSheaf Scheme.zariskiTopology F)
    (cover : ∀ {Y : Scheme.{u}} (y : F.obj (op Y)) (t : Y), ∃ i, t ∈ (W i).locus y)
    (charts : ∀ i, ∃ (X : Scheme.{u}) (x : F.obj (op X)), Chart (W i) x) :
    ∃ (X : Scheme.{u}) (x : F.obj (op X)), Model x := by
  choose X x hx using charts
  let f := fun i => yonedaEquiv.symm (x i)
  have : Presheaf.IsLocallySurjective Scheme.zariskiTopology (Sigma.desc f) := by
    constructor
    intro Y y
    let C := Y.openCoverOfIsOpenCover (fun i => (W i).locus y)
      (top_unique fun t _ => TopologicalSpace.Opens.mem_iSup.mpr (cover y t))
    refine GrothendieckTopology.superset_covering _ ?_ C.mem_grothendieckTopology
    rw [Sieve.generate_le_iff]
    rintro - - ⟨i⟩
    obtain ⟨a, ha, -⟩ := (hx i).universal _ ((W i).locus_ι y)
    refine ⟨(Sigma.ι (fun j : ι => yoneda.obj (X j)) i).app _ a, ?_⟩
    have eq := congrArg (fun g : yoneda.obj (X i) ⟶ F => g.app (op (C.X i)) a)
      (Sigma.ι_comp_desc f i)
    exact eq.trans ha
  let S : Sheaf Scheme.zariskiTopology (Type u) :=
    ⟨F, (isSheaf_iff_isSheaf_of_type _ _).mpr hF⟩
  have h : F.IsRepresentable :=
    Scheme.LocalRepresentability.isRepresentable (F := S) (f := f) (fun i => (hx i).relative)
  let e := F.representableBy
  refine ⟨_, e.homEquiv (𝟙 _), ?_⟩
  intro Y y
  simp only [← e.homEquiv_comp, Category.comp_id]
  exact (Function.bijective_iff_existsUnique _).mp e.homEquiv.bijective _

lemma Model.iso (h : Model x) (k : Chart W y) :
    ∃ i : (W.locus x : Scheme) ≅ Y, F.map i.hom.op y = F.map (W.locus x).ι.op x := by
  obtain ⟨a, ha, -⟩ := k.universal _ (W.locus_ι x)
  obtain ⟨b, hb, -⟩ := h y
  obtain ⟨c, rfl⟩ := W.lift (y := x) b (by rw [hb]; exact k.lands)
  refine ⟨⟨a, c, ?_, ?_⟩, ha⟩
  · rw [← cancel_mono (W.locus x).ι, Category.assoc, Category.id_comp]
    exact h.ext (by rw [map_comp_apply, hb, ha])
  · apply k.ext
    rw [map_comp_apply, ha, ← map_comp_apply, hb]
    simp

end OAI.AlgebraicGeometry.FunctionFieldBSD.OpenAtlas
