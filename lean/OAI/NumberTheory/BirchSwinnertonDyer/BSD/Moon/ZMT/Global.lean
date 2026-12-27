module
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-!
# Global Zariski Main Theorem

Here we need finite compactification (`finite_compactification`),
not just factorization through relative normalization.
All arguments over arbitrary qcqs base, no excellence hypothesis.

* Affine base: use Mathlib's ZMT to factor X → Spec R through
  Spec S for a possibly infinite integral R-algebra S.
  X is open and covered by finitely many D(s).
  Retain finitely many elements of S: these s and numerators
  for R-algebra generators of S[1/s]. Thus X is still open in
  Spec of the subalgebra (`chart_small`, `find_window`, `shrink`).
* Arbitrary base Y: replace X by successively larger separated
  quasi-finite objects, X still a dense open, over Y.
  For each affine V in a finite cover in turn, use the affine
  result over V to obtain W finite over V and glue X to W
  along X|V (`grow`). The result really is separated:
  its square over Y is covered by the squares of X and W over Y
  (each fiber lies in one of the two patches); check closed
  diagonal there (`separated`). We've made it finite over V,
  and finiteness automatically persists over every open where
  previously true: the dense open immersion there is finite so
  also closed (`persists`).
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits AlgebraicGeometry

namespace BSD.Moon.ZMT

universe u
variable {X Y Z : Scheme.{u}}

def Compactifiable (f : X ⟶ Y) : Prop :=
  ∃ (S : Scheme) (j : X ⟶ S) (p : S ⟶ Y),
    IsOpenImmersion j ∧ IsDominant j ∧ IsFinite p ∧ j ≫ p = f

section Algebra

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]

lemma chart_small (s : S) (h : Algebra.FiniteType R (Localization.Away s)) :
    ∃ I : Set S, I.Finite ∧ s ∈ I ∧ ∀ (A : Subalgebra R S) (_ : I ⊆ A),
      ∀ (s' : A), (s' : S) = s → IsLocalization.Away s' (Localization.Away s) := by
  obtain ⟨T,hT⟩ := h.out
  choose n b hb using fun x : Localization.Away s => IsLocalization.Away.surj s x
  refine ⟨insert s (b '' T), (T.finite_toSet.image b).insert _, .inl rfl, ?_⟩
  rintro A hA t rfl
  refine IsLocalization.Away.mk _ (IsLocalization.Away.algebraMap_isUnit (t:S)) (fun z => ?_) ?_
  · have hz : z ∈ Algebra.adjoin R (T : Set _) := hT.ge (Algebra.mem_top)
    induction hz using Algebra.adjoin_induction with
    | mem x hx => exact ⟨n x,⟨b x,hA (.inr ⟨x,hx,rfl⟩)⟩,hb x⟩
    | algebraMap r =>
        refine ⟨0,algebraMap R A r,?_⟩
        rw [pow_zero,mul_one,IsScalarTower.algebraMap_apply R A _ r]
    | add _ _ _ _ i j =>
        obtain ⟨m,x,hx⟩ := i
        obtain ⟨k,y,hy⟩ := j
        refine ⟨m+k,x*t^k+y*t^m,?_⟩
        rw [map_add,map_mul,map_mul,map_pow,map_pow,←hx,←hy,pow_add]
        ring
    | mul _ _ _ _ i j =>
        obtain ⟨m,x,hx⟩ := i
        obtain ⟨k,y,hy⟩ := j
        exact ⟨m+k,x*y,by rw [map_mul,←hx,←hy,pow_add]; ring⟩
  · intro x y h
    change (algebraMap S _ x) = algebraMap S _ y at h
    obtain ⟨k,hk⟩ := IsLocalization.Away.exists_of_eq (t:S) h
    exact ⟨k,Subtype.ext hk⟩

end Algebra

def Window (f : X ⟶ Y) (x : X) : Prop :=
  ∃ (U : Scheme) (i : U ⟶ X), IsOpenImmersion i ∧ IsOpenImmersion (i ≫ f) ∧
    ∀ y, f y = f x → y ∈ Set.range i

lemma open_window (f : X ⟶ Y) (h : ∀ x, Window f x) : IsOpenImmersion f := by
  apply IsOpenImmersion.of_forall_source_exists
  · intro y x h'
    obtain ⟨U,i,_,_,e⟩ := h x
    obtain ⟨u,rfl⟩ := e y h'
    obtain ⟨v,rfl⟩ := e x rfl
    exact congrArg i ((i ≫ f).isOpenEmbedding.injective h')
  · intro x
    obtain ⟨U,i,hi,ho,e⟩ := h x
    exact ⟨U,i,hi,e x rfl,ho⟩

section Affine

variable {R S : CommRingCat.{u}} [Algebra R S]

abbrev SpecAlg (R S : CommRingCat.{u}) [Algebra R S] : Spec S ⟶ Spec R :=
  Spec.map (CommRingCat.ofHom (algebraMap R S))

abbrev cut (A : Subalgebra R S) := SpecAlg (.of A) S

lemma seq (R S T : CommRingCat.{u}) [Algebra R S] [Algebra S T] [Algebra R T]
    [IsScalarTower R S T] :
    SpecAlg S T ≫ SpecAlg R S = SpecAlg R T := by
  rw [SpecAlg,SpecAlg,SpecAlg,←Spec.map_comp,IsScalarTower.algebraMap_eq R S T]
  rfl

lemma find_window (j : X ⟶ Spec S) [IsOpenImmersion j]
    [LocallyOfFiniteType (j ≫ SpecAlg R S)] (x : X) :
    ∃ (U : X.Opens) (I : Set S), x ∈ U ∧ I.Finite ∧
      ∀ A : Subalgebra R S, I ⊆ A → ∀ y ∈ U, Window (j ≫ cut A) y := by
  obtain ⟨_,⟨s,rfl⟩,hx,hs⟩ :=
    (PrimeSpectrum.isTopologicalBasis_basic_opens (R := S)).exists_subset_of_mem_open
      (show j x ∈ (j.opensRange : Set _) from ⟨x,rfl⟩) j.opensRange.2
  let T := CommRingCat.of (Localization.Away s)
  let l := SpecAlg S T
  have : IsOpenImmersion l := Scheme.isOpenImmersion_SpecMap_localizationAway s
  have e : l.opensRange = PrimeSpectrum.basicOpen s := Scheme.Hom.opensRange_localizationAway s
  let i := IsOpenImmersion.lift j l (e.le.trans hs)
  have hi : i ≫ j = l := IsOpenImmersion.lift_fac ..
  have : IsOpenImmersion i := by unfold i; infer_instance
  have h : LocallyOfFiniteType (SpecAlg R T) := by
    rw [← seq _ S,show SpecAlg S T = _ from hi.symm, Category.assoc]
    infer_instance
  obtain ⟨I,hI,hs,h⟩ := chart_small s
    (RingHom.finiteType_algebraMap.mp (HasRingHomProperty.Spec_iff.mp h))
  refine ⟨j ⁻¹ᵁ (PrimeSpectrum.basicOpen s),I,hx,hI,fun A hA y hy => ?_⟩
  let a : A := ⟨s,hA hs⟩
  have := h A hA a rfl
  refine ⟨Spec T,i,inferInstance,?_,fun z hz => ?_⟩
  · rw [←Category.assoc,hi, cut,show l = SpecAlg S T from rfl,seq]
    exact IsOpenImmersion.of_isLocalization a
  · have k : (j ≫ cut A) z ∈ PrimeSpectrum.basicOpen a := hz.symm ▸ hy
    have : j z ∈ l.opensRange := e.ge k
    obtain ⟨w,hw⟩ := this
    exact ⟨w,j.isOpenEmbedding.injective (by rw [←Scheme.Hom.comp_apply,hi,hw])⟩

lemma shrink (j : X ⟶ Spec S) [IsOpenImmersion j] [IsDominant j]
    [hf : IsIntegralHom (SpecAlg R S)]
    [LocallyOfFiniteType (j ≫ SpecAlg R S)] [CompactSpace X] :
    Compactifiable (j ≫ SpecAlg R S) := by
  choose U I hx hI w using find_window (R := R) j
  obtain ⟨D,hD⟩ := isCompact_univ.elim_finite_subcover (fun x => (U x : Set X))
    (fun x => (U x).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x,hx x⟩)
  let A := Algebra.adjoin R (⋃ x ∈ D, I x)
  have : IsDominant (cut A) := by
    refine ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical
      (f := algebraMap A S)).mpr ?_⟩
    rw [(RingHom.injective_iff_ker_eq_bot (algebraMap A S)).mp Subtype.val_injective]
    exact bot_le
  refine ⟨_,j ≫ cut A,SpecAlg R _,open_window _ (fun y => ?_),inferInstance,?_,?_⟩
  · obtain ⟨x,hx,hy⟩ := Set.mem_iUnion₂.mp (hD (Set.mem_univ y))
    exact w x A (fun _ h => Algebra.subset_adjoin (Set.mem_iUnion₂.mpr ⟨x,hx,h⟩)) y hy
  · exact (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr
      (Algebra.finite_adjoin_of_finite_of_isIntegral
        (D.finite_toSet.biUnion (fun x _ => hI x))
        (fun x _ => IsIntegralHom.SpecMap_iff.mp hf x)))
  · rw [Category.assoc,cut,seq]

end Affine

lemma through_spec {R S : CommRingCat.{u}} (j : X ⟶ Spec S)
    (p : Spec S ⟶ Spec R) [IsOpenImmersion j] [IsDominant j] [IsIntegralHom p]
    [LocallyOfFiniteType (j ≫ p)] [CompactSpace X] :
    Compactifiable (j ≫ p) := by
  obtain ⟨φ,rfl⟩ := Spec.map_surjective p
  let := φ.hom.toAlgebra
  exact shrink (R := R) j

lemma affine (f : X ⟶ Y) [IsSeparated f] [LocallyQuasiFinite f]
    [LocallyOfFiniteType f] [QuasiCompact f] [IsAffine Y] :
    Compactifiable f := by
  have := QuasiCompact.compactSpace_of_compactSpace f
  have := isAffine_of_isAffineHom f.fromNormalization
  let j := f.toNormalization ≫ f.normalization.isoSpec.hom
  let p := f.normalization.isoSpec.inv ≫ f.fromNormalization ≫ Y.isoSpec.hom
  have e : j ≫ p = f ≫ Y.isoSpec.hom := by simp [j,p]
  have : LocallyOfFiniteType (j ≫ p) := by rw [e]; infer_instance
  obtain ⟨S,i,q,_,_,_,h⟩ := through_spec j p
  exact ⟨S,i,q ≫ Y.isoSpec.inv,inferInstance,inferInstance,inferInstance,
    by rw [←Category.assoc,h,e,Category.assoc,Iso.hom_inv_id,Category.comp_id]⟩

lemma transfer (P : MorphismProperty Scheme) [P.RespectsIso]
    (f : X ⟶ Y) {W : Scheme} (g : Z ⟶ W)
    (i : Z ⟶ X) (k : W ⟶ Y) [IsOpenImmersion i] [IsOpenImmersion k]
    (e : g ≫ k = i ≫ f)
    (r : f ⁻¹ᵁ k.opensRange ≤ i.opensRange)
    (h : P g) : P (f ∣_ k.opensRange) := by
  have r' : i.opensRange ≤ f ⁻¹ᵁ k.opensRange := by
    rintro _ ⟨x,rfl⟩
    exact ⟨g x,by rw [←Scheme.Hom.comp_apply,e]; rfl⟩
  let b := (IsOpenImmersion.isPullback _ _ _ _ e.symm (le_antisymm r r')).flip
  rw [P.arrow_mk_iso_iff (morphismRestrictOpensRange _ _),
    ← P.cancel_left_of_respectsIso b.isoPullback.hom]
  simpa

lemma separated (f : X ⟶ Y)
    (h : ∀ y : Y, ∃ (U : Scheme) (i : U ⟶ X), IsOpenImmersion i ∧ IsSeparated (i ≫ f) ∧
      ∀ x, f x = y → x ∈ Set.range i) :
    IsSeparated f := by
  constructor
  refine IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict
    (P := @IsClosedImmersion) fun z => ?_
  obtain ⟨U,i,_,_,r⟩ := h (f (pullback.fst f f z))
  let k := pullback.map (i ≫ f) (i ≫ f) f f i i (𝟙 Y)
    (Category.comp_id _) (Category.comp_id _)
  have range (x) : x ∈ k.opensRange ↔
      pullback.fst f f x ∈ i.opensRange ∧ pullback.snd f f x ∈ i.opensRange := by
    change x ∈ Set.range k ↔ _
    unfold k
    rw [Scheme.Pullback.range_map]
    rfl
  refine ⟨k.opensRange,(range z).mpr ⟨r _ rfl,r _ ?_⟩,
    transfer _ _ (pullback.diagonal (i ≫ f)) i k ?_ ?_ inferInstance⟩
  · rw [←Scheme.Hom.comp_apply,←pullback.condition]; rfl
  · apply pullback.hom_ext
    · unfold k; erw [Category.assoc,pullback.lift_fst,pullback.diagonal_fst_assoc]; simp
    · unfold k; erw [Category.assoc,pullback.lift_snd,pullback.diagonal_snd_assoc]; simp
  · intro x hx
    obtain hx := ((range _).mp hx).1
    rwa [← Scheme.Hom.comp_apply,pullback.diagonal_fst] at hx

lemma glue {W : Scheme} (i : X ⟶ Y) (j : X ⟶ Z)
    [IsOpenImmersion i] [IsOpenImmersion j]
    (f : Y ⟶ W) (g : Z ⟶ W) (e : i ≫ f = j ≫ g) :
    ∃ (S : Scheme) (a : Y ⟶ S) (b : Z ⟶ S) (p : S ⟶ W),
      IsOpenImmersion a ∧ IsOpenImmersion b ∧
      i ≫ a = j ≫ b ∧ a ≫ p = f ∧ b ≫ p = g ∧
      ∀ s, s ∈ Set.range a ∨ s ∈ Set.range b := by
  have : ∀ {u v} (m : u ⟶ v), IsOpenImmersion ((span i j).map m) := by
    intro u v m
    cases m with
    | id => simp; infer_instance
    | init u =>
        cases u
        · exact inferInstanceAs (IsOpenImmersion i)
        · exact inferInstanceAs (IsOpenImmersion j)
  have : HasColimit (span i j) := inferInstance
  have h (u) : IsOpenImmersion (colimit.ι (span i j) u) := inferInstance
  refine ⟨pushout i j,pushout.inl i j,pushout.inr i j,pushout.desc f g e,
    h .left,h .right,pushout.condition,pushout.inl_desc ..,
    pushout.inr_desc ..,fun s => ?_⟩
  obtain ⟨u,x,rfl⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective (span i j) s
  cases u
  · left
    exact ⟨i x,congrArg (fun m : X ⟶ pushout i j => m x)
      (colimit.w (span i j) WalkingSpan.Hom.fst)⟩
  · rename_i u
    cases u
    · exact .inl ⟨x,rfl⟩
    · exact .inr ⟨x,rfl⟩

lemma persists (j : X ⟶ Z) [IsOpenImmersion j] [IsDominant j]
    (g : Z ⟶ Y) [IsSeparated g] (V : Y.Opens)
    (h : IsFinite ((j ≫ g) ∣_ V)) :
    IsFinite (g ∣_ V) := by
  let i := j ∣_ (g ⁻¹ᵁ V)
  have : IsDominant i := IsZariskiLocalAtTarget.restrict (P := @IsDominant)
    (inferInstanceAs (IsDominant j)) _
  rw [morphismRestrict_comp] at h
  have : IsFinite (i ≫ g ∣_ V) := h
  have : IsFinite i := .of_comp i (g ∣_ V)
  have : Surjective i := inferInstance
  have : IsIso i := (isIso_iff_isOpenImmersion_and_surjective _).mpr ⟨inferInstance,inferInstance⟩
  exact (MorphismProperty.cancel_left_of_respectsIso @IsFinite i _).mp h

lemma pair (P : MorphismProperty Scheme) [IsZariskiLocalAtSource P]
    {W : Scheme} (p : Z ⟶ W)
    (a : X ⟶ Z) (b : Y ⟶ Z) [IsOpenImmersion a] [IsOpenImmersion b]
    (h : ∀ z, z ∈ Set.range a ∨ z ∈ Set.range b)
    (ha : P (a ≫ p)) (hb : P (b ≫ p)) : P p := by
  let U : Bool → Scheme | true => X | false => Y
  let k : ∀ i, U i ⟶ Z
    | true => a
    | false => b
  have hk (i) : IsOpenImmersion (k i) := by
    cases i
    · exact inferInstanceAs (IsOpenImmersion b)
    · exact inferInstanceAs (IsOpenImmersion a)
  have cov (z) : ∃ i, z ∈ Set.range (k i) :=
    (h z).elim (fun hz => ⟨true,hz⟩) (fun hz => ⟨false,hz⟩)
  let c : Z.OpenCover := ⟨⟨Bool,U,k⟩,by simpa using cov,by simpa using hk⟩
  refine IsZariskiLocalAtSource.of_openCover c ?_
  change ∀ i, P (k i ≫ p)
  rintro (_ | _)
  · exact hb
  · exact ha

variable [CompactSpace Y] [QuasiSeparatedSpace Y]

lemma grow (f : X ⟶ Y) [IsSeparated f] [LocallyQuasiFinite f]
    [LocallyOfFiniteType f] [QuasiCompact f]
    (V : Y.Opens) [IsAffine V] :
    ∃ (S : Scheme) (a : X ⟶ S) (p : S ⟶ Y), IsOpenImmersion a ∧ IsDominant a ∧
      a ≫ p = f ∧ IsSeparated p ∧ LocallyQuasiFinite p ∧
      LocallyOfFiniteType p ∧ QuasiCompact p ∧ IsFinite (p ∣_ V) := by
  obtain ⟨W,j,g,_,_,_,e⟩ := affine (f ∣_ V)
  obtain ⟨S,a,b,p,_,_,eq,ha,hb,h⟩ :=
    glue (f ⁻¹ᵁ V).ι j f (g ≫ V.ι) (by rw [←Category.assoc,e,morphismRestrict_ι])
  have hr : p ⁻¹ᵁ V ≤ b.opensRange := by
    intro z hz
    rcases h z with ⟨x,rfl⟩ | k
    · have hx : f x ∈ V := by rw [←ha]; exact hz
      exact ⟨j ⟨x,hx⟩,by rw [←Scheme.Hom.comp_apply,←eq]; rfl⟩
    · exact k
  refine ⟨S,a,p,inferInstance,?_,ha,separated p ?_,?_,?_,?_,?_⟩
  · constructor
    intro z
    rcases h z with k | ⟨w,rfl⟩
    · exact subset_closure k
    · refine closure_mono ?_ (image_closure_subset_closure_image b.continuous ⟨w,j.denseRange w,rfl⟩)
      rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
      rw [←Scheme.Hom.comp_apply,←eq]
      exact ⟨_,rfl⟩
  · intro y
    by_cases hy : y ∈ V
    · exact ⟨W,b,inferInstance,by rw [hb]; infer_instance,fun z hz => hr (show p z ∈ V from hz ▸ hy)⟩
    · refine ⟨X,a,inferInstance,by rw [ha]; infer_instance,?_⟩
      rintro z rfl
      rcases h z with k | ⟨w,rfl⟩
      · exact k
      · exfalso
        apply hy
        rw [←Scheme.Hom.comp_apply,hb]
        exact (g w).property
  · exact pair (@LocallyQuasiFinite) p a b h (by rw [ha]; infer_instance)
      (by rw [hb]; infer_instance)
  · exact pair (@LocallyOfFiniteType) p a b h (by rw [ha]; infer_instance)
      (by rw [hb]; infer_instance)
  · have := QuasiCompact.compactSpace_of_compactSpace f
    have := QuasiCompact.compactSpace_of_compactSpace g
    have : CompactSpace S := ⟨by
      rw [←Set.eq_univ_of_forall (s := Set.range a ∪ Set.range b) h]
      exact (isCompact_range a.continuous).union (isCompact_range b.continuous)⟩
    infer_instance
  · rw [← Scheme.Opens.opensRange_ι V]
    exact transfer (@IsFinite) p g b V.ι hb.symm (by simpa) inferInstance

lemma iterate (f : X ⟶ Y) [IsSeparated f] [LocallyQuasiFinite f]
    [LocallyOfFiniteType f] [QuasiCompact f]
    (D : Finset Y.affineOpens) :
    ∃ (S : Scheme) (a : X ⟶ S) (p : S ⟶ Y), IsOpenImmersion a ∧ IsDominant a ∧
      a ≫ p = f ∧ IsSeparated p ∧ LocallyQuasiFinite p ∧
      LocallyOfFiniteType p ∧ QuasiCompact p ∧ ∀ V ∈ D, IsFinite (p ∣_ V.1) := by
  classical
  induction D using Finset.induction_on with
  | empty =>
      exact ⟨X,𝟙 X,f,inferInstance,inferInstance,Category.id_comp _,inferInstance,
        inferInstance,inferInstance,inferInstance,by simp⟩
  | @insert V D _ ih =>
      obtain ⟨S,a,p,_,_,ha,_,_,_,_,h⟩ := ih
      obtain ⟨T,b,q,_,_,hb,_,_,_,_,k⟩ := grow p V.1
      refine ⟨T,a ≫ b,q,inferInstance,inferInstance,by rw [Category.assoc,hb,ha],
        inferInstance,inferInstance,inferInstance,inferInstance,fun W hW => ?_⟩
      rcases Finset.mem_insert.mp hW with rfl | hW
      · exact k
      · exact persists b q W.1 (hb.symm ▸ h W hW)

/-- Global finite compactification for separated quasi-finite finite-type morphisms
over a qcqs base. -/
public theorem finite_compactification (f : X ⟶ Y) [IsSeparated f] [LocallyQuasiFinite f]
    [LocallyOfFiniteType f] [QuasiCompact f] :
    ∃ (S : Scheme) (j : X ⟶ S) (p : S ⟶ Y),
      IsOpenImmersion j ∧ IsDominant j ∧ IsFinite p ∧ j ≫ p = f := by
  have cov (y : Y) : ∃ U : Y.affineOpens, y ∈ U.1 := by
    obtain ⟨_,⟨V,hV,rfl⟩,hy,_⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ y) isOpen_univ
    exact ⟨⟨V,hV⟩,hy⟩
  obtain ⟨D,hD⟩ := isCompact_univ.elim_finite_subcover (fun V : Y.affineOpens => (V.1 : Set Y))
    (fun V => V.1.2) (by intro y _; rw [Set.mem_iUnion]; exact cov y)
  obtain ⟨S,a,p,_,_,ha,_,_,_,_,h⟩ := iterate f D
  refine ⟨S,a,p,inferInstance,inferInstance,
    IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := @IsFinite) (fun y => ?_),ha⟩
  obtain ⟨V,hV,hy⟩ := Set.mem_iUnion₂.mp (hD (Set.mem_univ y))
  exact ⟨V.1,hy,h V hV⟩

end BSD.Moon.ZMT

end OAI.NumberTheory.BirchSwinnertonDyer
