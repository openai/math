module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QProj
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SectionExtend
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Criterion

/-!
# Covering by affine basic opens
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common AlgebraicGeometry CategoryTheory Limits

namespace BSD.Plate

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
open Filter Sch LineBundle
variable {I J : Type} {X Y Z : Sch R} {L M : LineBundle X} {a : R →+* S}

/-- Covered by affine basic opens of sections of L. See also
`LineBundle.AffineCover` in ProjectiveSaw (more imports). -/
def Positive (L : LineBundle X) : Prop :=
  ∀ p : X.scheme.left, ∃ s : L.Section,
    p ∈ s.basicOpen.opens ∧ IsAffineOpen s.basicOpen.opens

namespace Positive

lemma pull (h : Positive L) (u : Y ⟶ X) [IsAffineHom u.scheme.left] :
    Positive (L.pull u) := by
  intro p
  obtain ⟨s,hp,ha⟩ := h (u.scheme.left p)
  refine ⟨s.pull u,?_⟩
  rw [Section.basicOpen_pull, OpenSub.opens_pull]
  exact ⟨hp,ha.preimage _⟩

lemma pow (h : Positive L) (n : ℕ) (hn : 0 < n) : Positive (L ^ n) := by
  intro p
  obtain ⟨s,hs⟩ := h p
  exact ⟨s.pow n, by rwa [s.basicOpen_pow_pos n hn]⟩

lemma ofVeryAmple (h : L.IsVeryAmpleClosed) : Positive L := by
  obtain ⟨_,s,hs⟩ := h.exists_separates
  intro p
  obtain ⟨i,hi⟩ := generated_iff_cover.mp hs.generated p
  exact ⟨s i,hi,h.isAffineOpen _⟩

lemma finite [QuasiCompact X.scheme.hom] (h : Positive L) :
    ∃ (I : Type) (_ : Finite I) (s : I → L.Section),
      Generated s ∧ ∀ i, IsAffineOpen (s i).basicOpen.opens := by
  choose s hs ha using h
  have := QuasiCompact.compactSpace_of_compactSpace X.scheme.hom
  obtain ⟨I,hI⟩ := isCompact_univ.elim_finite_subcover _
    (fun p => (s p).basicOpen.opens.isOpen) (fun p _ => Set.mem_iUnion.mpr ⟨p,hs p⟩)
  refine ⟨I,inferInstance,fun p => s p,generated_iff_cover.mpr fun p => ?_,fun p => ha p⟩
  obtain ⟨i,hi,hp⟩ := Set.mem_iUnion₂.mp (hI (Set.mem_univ p))
  exact ⟨⟨i,hi⟩,hp⟩


abbrev Scalar (X : Sch R) := (1 : LineBundle X).Section

lemma refine_scalar [IsAffine X.scheme.left] (p : X.scheme.left)
    (V : X.scheme.left.Opens) (hp : p ∈ V) :
    ∃ t : Scalar X, p ∈ t.basicOpen.opens ∧ t.basicOpen.opens ≤ V := by
  obtain ⟨V,rfl⟩ := (OpenSub.orderIso X).surjective V
  obtain ⟨_,_,_,_,x,rfl⟩ := exists_support_ac p
  have : X.Aff := ⟨inferInstance⟩
  obtain ⟨f,hf,le⟩ := V.ι.exists_unit X.gpt _ (eval_over x)
    (by rw [map_eval_gpt, V.range_ι_app]; exact (V.contains_local _).mpr hp)
  let s : Scalar X := {
    app y := X.eval y f
    naturality := by
      rintro _ _ _ _ _ _ y _ i w rfl
      rw [eval_map]
      rfl
  }
  refine ⟨s, (s.basicOpen.contains_local _).mp ((s.mem_basicOpen_one x).mpr hf), ?_⟩
  change s.basicOpen ≤ V
  refine OpenSub.le_of_field ?_
  intro _ _ _ y hy
  have := le _ (eval_over y) ((s.mem_basicOpen_one _).mp hy)
  rwa [map_eval_gpt, V.range_ι_app] at this

variable [QuasiCompact X.scheme.hom] [IsSeparated X.scheme.hom]


lemma extend_scalar (s : L.Section) (t : Scalar s.basicOpen.obj) :
    ∀ᶠ n : ℕ in atTop, ∃ w : (L ^ n).Section,
      w.basicOpen ≤ s.basicOpen ∧ w.basicOpen.pull s.basicOpen.ι = t.basicOpen ∧
      ∀ {S} [CommRing S] {a : R →+* S} (x : s.basicOpen.obj.pt a),
        w.app x.val = (t.app x : S) • (s.pow n).app x.val := by
  rw [← map_add_atTop_eq_nat 1, eventually_map]
  filter_upwards [s.eventually_extend (M := 1) t, eventually_gt_atTop 0] with n h hn
  obtain ⟨u,hu⟩ := h
  let v := (Iso.lid (L ^ n)).sections u
  refine ⟨v.mul s, ?_, ?_, ?_⟩
  · erw [Section.basicOpen_mul]
    exact inf_le_right
  · have ht : s.basicOpen.pull s.basicOpen.ι = ⊤ := s.isFrame_basicOpen
    change ((v.pull s.basicOpen.ι).mul (s.pull s.basicOpen.ι)).basicOpen = _
    erw [Section.basicOpen_mul, Section.basicOpen_pull, Section.basicOpen_pull, ht, inf_top_eq,
      Section.basicOpen_sections, ← Section.basicOpen_pull, hu, Section.basicOpen_mul,
      Section.basicOpen_pull, s.basicOpen_pow_pos n hn, ht, inf_top_eq]
  · intro S _ a x
    have hv : v.app x.val = (t.app x : S) • (s.pow n).app x.val := by
      have hx : u.app x.val = LineMod.tmul (t.app x) ((s.pow n).app x.val) :=
        congrArg (fun z => z.app x) hu
      rw [Iso.sections_app, hx]
      exact LineMod.lid_tmul _ _
    change LineMod.tmul (v.app x.val) (s.app x.val) = _
    rw [hv]
    exact (TensorProduct.smul_tmul' _ _ _).symm


/-- The opens that are basic for sections of every sufficiently large power
(threshold depending on the open) form a basis. -/
lemma basis (h : Positive L) (p : X.scheme.left) (V : X.scheme.left.Opens) (hp : p ∈ V) :
    ∃ W : X.scheme.left.Opens, p ∈ W ∧ W ≤ V ∧
      ∀ᶠ n : ℕ in atTop, ∃ t : (L ^ n).Section, t.basicOpen.opens = W := by
  obtain ⟨s,hps,ha⟩ := h p
  let i := s.basicOpen.ι.scheme.left
  obtain ⟨q,rfl⟩ : p ∈ Set.range i := by rwa [OpenSub.range_ι]
  have := s.basicOpen.isAffineOpen_opens.mp ha
  obtain ⟨t,hq,le⟩ := refine_scalar q (i ⁻¹ᵁ V) hp
  refine ⟨i ''ᵁ t.basicOpen.opens, ⟨q,hq,rfl⟩, Set.image_subset_iff.mpr le, ?_⟩
  filter_upwards [extend_scalar s t] with n hn
  obtain ⟨w,le,e,-⟩ := hn
  refine ⟨w,?_⟩
  rw [← e, OpenSub.opens_pull]
  apply SetLike.coe_injective
  exact (Set.image_preimage_eq_of_subset (by rw [OpenSub.range_ι]; exact le)).symm

end Positive

namespace QProj


lemma positive_pow [QuasiCompact Y.scheme.hom]
    (i : Y ⟶ X) [hi : IsImmersion i.scheme.left] (h : L.IsVeryAmpleClosed) :
    ∀ᶠ n : ℕ in atTop, Positive ((L ^ n).pull i) := by
  have := h.isProper
  obtain ⟨_,j,k,_,_,e⟩ := IsImmersion.isImmersion_iff_exists.mp hi
  have localize (p : Y.scheme.left) :
      ∃ W : Y.scheme.left.Opens, p ∈ W ∧
        ∀ᶠ n : ℕ in atTop, ∃ s : ((L ^ n).pull i).Section,
          s.basicOpen.opens = W ∧ IsAffineOpen s.basicOpen.opens := by
    obtain ⟨V,hp,le,H⟩ := (Positive.ofVeryAmple h).basis (i.scheme.left p) k.opensRange
      (by rw [← e]; exact ⟨_,rfl⟩)
    refine ⟨i.scheme.left ⁻¹ᵁ V,hp,?_⟩
    filter_upwards [H, eventually_gt_atTop 0] with n hn hn'
    obtain ⟨s,hs⟩ := hn
    refine ⟨s.pull i,?_⟩
    rw [Section.basicOpen_pull, OpenSub.opens_pull, ← hs, ← e]
    exact ⟨rfl, (((h.pow n hn').isAffineOpen s).preimage_of_isOpenImmersion k
      (hs.le.trans le)).preimage j⟩
  choose W hW spec using localize
  have := QuasiCompact.compactSpace_of_compactSpace Y.scheme.hom
  obtain ⟨D,hD⟩ := isCompact_univ.elim_finite_subcover _
    (fun p => (W p).isOpen) (fun p _ => Set.mem_iUnion.mpr ⟨p,hW p⟩)
  filter_upwards [eventually_all.mpr (fun d : D => spec d)] with n hn

  intro p
  obtain ⟨d,hd,hp⟩ := Set.mem_iUnion₂.mp (hD (Set.mem_univ p))
  obtain ⟨s,hs,ha⟩ := hn ⟨d,hd⟩
  exact ⟨s,hs.symm ▸ hp,ha⟩

lemma positive [QuasiCompact X.scheme.hom] (h : QProj X) :
    ∃ L : LineBundle X, Positive L := by
  obtain ⟨I,_,i,_⟩ := h
  obtain ⟨_,hn⟩ := (positive_pow i (PS.isVeryAmpleClosed R I)).exists
  exact ⟨_,hn⟩

end QProj


namespace GeoOps

lemma immersion_local (u : X ⟶ Y)
    (h : ∀ p : X.scheme.left, ∃ (V : X.OpenSub) (W : Y.OpenSub),
      p ∈ V.opens ∧ W.pull u = V ∧ IsImmersion (V.ι ≫ u).scheme.left) :
    IsImmersion u.scheme.left := by
  have : MorphismProperty.RespectsRight (@IsImmersion.{0}) @IsOpenImmersion :=
    ⟨fun _ _ _ _ => inferInstance⟩
  have : MorphismProperty.HasOfPostcompProperty (@IsImmersion.{0}) @IsOpenImmersion :=
    ⟨fun f g _ _ => IsImmersion.of_comp f g⟩
  refine IsZariskiLocalAtTarget.of_forall_source_exists_preimage (P := @IsImmersion) _ ?_
  intro p
  obtain ⟨V,W,hp,e,hi⟩ := h p
  have eq : u.scheme.left ⁻¹ᵁ W.opens = V.opens := by rw [← OpenSub.opens_pull, e]
  refine ⟨W.opens, (show p ∈ u.scheme.left ⁻¹ᵁ W.opens by rwa [eq]), ?_⟩
  rw [scheme_comp, Over.comp_left] at hi
  have le : Set.range V.opens.ι ⊆ Set.range V.ι.scheme.left := by
    rw [OpenSub.range_ι]; simp
  rw [eq, ← IsOpenImmersion.lift_fac _ _ le, Category.assoc]
  infer_instance

def ratios (s : L.Section) (t : J → L.Section) :
    s.basicOpen.obj ⟶ affineSpace R J where
  app _ x j := (s.isFrame_basicOpen.frame x).coord (((t j).pull s.basicOpen.ι).app x)
  naturality i w x := funext fun j =>
    (by rw [← s.isFrame_basicOpen.frame_map i w rfl,
      ← ((t j).pull s.basicOpen.ι).naturality i w rfl, ← LineMod.Trans.coord]
        rfl)


variable {s : I → L.Section}

lemma coord_value (h : Generated s) (i : I) (x : X.pt a) :
    h.iso.app x ((PS.coord R i).app (h.toPS.app a x)) = (s i).app x :=
  congrArg (·.app x) (h.iso_coord i)

lemma ps_immersion (h : Generated s)
    (crit : ∀ p : X.scheme.left,
      ∃ (V : X.OpenSub) (i : I) (J : Type) (f : J → I)
        (v : V.obj ⟶ affineSpace R J),
        p ∈ V.opens ∧ (s i).basicOpen = V ∧ IsImmersion v.scheme.left ∧
        ∀ {S} [CommRing S] {a : R →+* S} (x : V.obj.pt a) (j : J),
          (s (f j)).app x.val = v.app a x j • (s i).app x.val) :
    IsImmersion h.toPS.scheme.left := by
  apply immersion_local
  intro p
  obtain ⟨V,i,J,f,v,hp,e,hv,val⟩ := crit p
  let W := (PS.coord R i).basicOpen
  have E : W.pull h.toPS = V := by
    rw [← e, ← h.iso_coord, Section.basicOpen_sections]
    rfl
  refine ⟨V,W,hp,E,?_⟩

  let l := W.lift (V.ι ≫ h.toPS) fun x =>
    (show (W.pull h.toPS).contains x.val by rw [E]; exact x.property)
  let w : W.obj ⟶ affineSpace R J := ratios (PS.coord R i) (fun j => PS.coord R (f j))
  have ev : l ≫ w = v := by
    ext S _ a x : 1
    refine funext fun j => ?_
    let y := h.toPS.app _ x.val
    let d : ((PS.hyperplane R I).fiber y).Frame :=
      (PS.coord R i).isFrame_basicOpen.frame (l.app _ x)
    change d.coord ((PS.coord R (f j)).app y) = _
    have e' : (PS.coord R (f j)).app y = v.app a x j • (PS.coord R i).app y := by
      apply (h.iso.app x.val).injective
      rw [map_smul, coord_value, coord_value, val]
    rw [e', map_smul, show d.coord ((PS.coord R i).app y) = 1 by exact d.coord_val,
      smul_eq_mul, mul_one]
  rw [← ev, scheme_comp, Over.comp_left] at hv
  have := IsImmersion.of_comp l.scheme.left w.scheme.left
  change IsImmersion (l ≫ W.ι).scheme.left
  rw [scheme_comp, Over.comp_left]
  infer_instance

end GeoOps


namespace Positive

def affineCoord (u : X ⟶ affineSpace R J) (j : J) : Scalar X where
  app x := u.app _ x j
  naturality _ _ e := congrFun (point_naturality u e) j

variable [QuasiCompact X.scheme.hom] [IsSeparated X.scheme.hom]
  [LocallyOfFiniteType X.scheme.hom]

lemma eventually_embed (h : Positive L) :
    ∀ᶠ n : ℕ in atTop,
      ∃ (I : Type) (_ : Finite I) (s : I → (L ^ n).Section) (g : Generated s),
        IsImmersion g.toPS.scheme.left := by
  obtain ⟨I,_,s,hs,ha⟩ := h.finite
  let V (i : I) := (s i).basicOpen
  have ex (i) : ∃ (m : ℕ) (v : (V i).obj ⟶ affineSpace R (Fin m)),
      IsClosedImmersion v.scheme.left := by
    have := (V i).isAffineOpen_opens.mp (ha i)
    have : LocallyOfFiniteType (V i).obj.scheme.hom := by
      rw [← Over.w (V i).ι.scheme]
      infer_instance
    exact GeoOps.exists_affine_closed _
  choose m v hv using ex
  let J := Σ i, Fin (m i)
  filter_upwards [eventually_gt_atTop 0, eventually_all.mpr (fun j : J =>
      extend_scalar (s j.1) (affineCoord (v j.1) j.2))] with n hn H
  choose w _ _ hw using H
  let t : I ⊕ J → (L ^ n).Section := Sum.elim (fun i => (s i).pow n) w
  have E (i) : (t (.inl i)).basicOpen = V i :=
    (s i).basicOpen_pow_pos n hn

  have ht : Generated t := by
    refine generated_iff_cover.mpr (fun p => ?_)
    obtain ⟨i,hi⟩ := generated_iff_cover.mp hs p
    exact ⟨.inl i, by rw [E]; exact hi⟩
  refine ⟨_,inferInstance,t,ht,GeoOps.ps_immersion ht fun p => ?_⟩
  obtain ⟨i,hi⟩ := generated_iff_cover.mp hs p
  have := hv i
  exact ⟨V i, .inl i, _, fun j => .inr ⟨i,j⟩, v i, hi, E i, inferInstance,
    fun x j => hw ⟨i,j⟩ x⟩

lemma qProj (h : Positive L) : QProj X := by
  obtain ⟨_,_,_,_,g,hg⟩ := h.eventually_embed.exists
  exact ⟨_,inferInstance,g.toPS,hg⟩

end Positive

theorem QProj.of_affineHom [QuasiCompact X.scheme.hom] (h : QProj X) (u : Y ⟶ X)
    [IsAffineHom u.scheme.left] [LocallyOfFiniteType u.scheme.left] : QProj Y := by
  have := h.separated
  have := h.lft
  have : QuasiCompact Y.scheme.hom := by rw [← Over.w u.scheme]; infer_instance
  have : IsSeparated Y.scheme.hom := by rw [← Over.w u.scheme]; infer_instance
  have : LocallyOfFiniteType Y.scheme.hom := by rw [← Over.w u.scheme]; infer_instance
  obtain ⟨_,h⟩ := h.positive
  exact (h.pull u).qProj

end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
