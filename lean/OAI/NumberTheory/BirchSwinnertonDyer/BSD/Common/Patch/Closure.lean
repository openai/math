module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SchematicImage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SpreadHom
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DescentProps

/-!
# Two-window closure

Given a global ambient scheme, glue compatible closed subschemes.
-/

set_option autoImplicit false
public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry

namespace BSD.Common.Patch

variable {R A B F : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing F]
variable {a : R →+* A} {b : R →+* B} {c : A →+* F} {d : B →+* F}

structure Square (a : R →+* A) (b : R →+* B) (c : A →+* F) (d : B →+* F) : Prop where
  left : Flat (spMap a)
  open_left : Mono (spMap a)
  dense_left : IsSchemeTheoreticallyDominant (spMap a)
  right : Flat (spMap b)
  comm : c.comp a = d.comp b
  pb : IsPullback (spMap c) (spMap d) (spMap a) (spMap b)
  cover (p) : p ∈ Set.range (spMap a) ∨ p ∈ Set.range (spMap b)

open Sch

lemma closure {P : Scheme} {Y : Sch R} (i : P ⟶ Y.scheme.left) :
    ∃ (X : Sch R) (q : P ⟶ X.scheme.left) (j : X ⟶ Y),
      IsSchemeTheoreticallyDominant q ∧ IsClosedImmersion j.scheme.left ∧
      q ≫ j.scheme.left = i := by
  let Z := Over.mk (i.imageι ≫ Y.scheme.hom)
  let k : Z ⟶ Y.scheme := Over.homMk i.imageι rfl
  let X := (toOver R).objPreimage Z
  let e : X.scheme ≅ Z := (toOver R).objObjPreimageIso Z
  let j := (toOver R).preimage (e.hom ≫ k)
  have hj : j.scheme = e.hom ≫ k := (toOver R).map_preimage _
  let q : P ⟶ Z.left := i.toImage
  have : IsSchemeTheoreticallyDominant q := sd_toImage i
  refine ⟨X,q ≫ e.inv.left,j,inferInstance,?_,?_⟩
  · rw [hj,Over.comp_left]
    have : IsClosedImmersion k.left := (inferInstance : IsClosedImmersion i.imageι)
    infer_instance
  · rw [hj,Category.assoc,← Over.comp_left,e.inv_hom_id_assoc]
    exact i.toImage_imageι

variable {X Y Z : Sch R}

lemma identify (j : X ⟶ Z) (k : Y ⟶ Z)
    [IsClosedImmersion j.scheme.left] [IsClosedImmersion k.scheme.left]
    (eq : j.scheme.left.ker = k.scheme.left.ker) :
    ∃ e : X ≅ Y, e.hom ≫ k = j := by
  let t := IsClosedImmersion.lift _ _ eq.ge
  have p : t ≫ k.scheme.left = j.scheme.left := by simp [t]
  let u : X.scheme ⟶ Y.scheme := Over.homMk t
    (by rw [← Over.w k.scheme,← Category.assoc,p,Over.w])
  let w := (toOver R).preimage u
  have hw : w.scheme = u := (toOver R).map_preimage _
  have : IsIso w := (isIso_scheme_iff w).mp (by
    rw [hw]
    exact IsClosedImmersion.isIso_of_ker_eq _ _ _ p eq)
  refine ⟨asIso w, (toOver R).map_injective ?_⟩
  change (w ≫ k).scheme = j.scheme
  rw [scheme_comp,hw]
  ext1
  exact p

lemma ker_dense {P Q T : Scheme.{0}} (p : P ⟶ Q) [IsSchemeTheoreticallyDominant p] (q : Q ⟶ T) :
    (p ≫ q).ker = q.ker := by
  rw [Scheme.Hom.ker_comp,p.ker_eq_bot,Scheme.IdealSheafData.map_bot]

lemma closed_bc (i : X ⟶ Y) [IsClosedImmersion i.scheme.left] (a : R →+* A) :
    IsClosedImmersion (i.bc a).scheme.left :=
  MorphismProperty.of_isPullback (P := @IsClosedImmersion) (isPullback_bcProj i a).flip
    inferInstance

lemma qc_proj (Y : Sch R) (a : R →+* A) : QuasiCompact (Y.bcProj a) :=
  MorphismProperty.of_isPullback (P := @QuasiCompact) (Y.isPullback_bc a).flip inferInstance

lemma factor_dense {P Q T : Scheme.{0}} (q : P ⟶ Q) (f : Q ⟶ T)
    [Mono f] [Flat f] [QuasiCompact (q ≫ f)]
    (h : IsSchemeTheoreticallyDominant (q ≫ f)) :
    IsSchemeTheoreticallyDominant q ∧ IsSchemeTheoreticallyDominant f := by
  have pb : IsPullback (𝟙 P) q (q ≫ f) f :=
    .mk' (by simp) (by simp) (fun _ p _ e => ⟨p,by simp,(cancel_mono f).mp (by rwa [Category.assoc])⟩)
  exact ⟨.of_isPullback pb,
    ⟨bot_unique ((Scheme.Hom.le_ker_comp q f).trans h.ker_eq_bot.le)⟩⟩

lemma closure_left {U : Sch A} (i : U ⟶ Y.bc a)
    [IsClosedImmersion i.scheme.left] (flat : Flat (spMap a)) (mono : Mono (spMap a)) :
    ∃ (X : Sch R) (j : X ⟶ Y) (e : U ≅ X.bc a),
      IsClosedImmersion j.scheme.left ∧ e.hom ≫ j.bc a = i ∧
      IsSchemeTheoreticallyDominant (X.bcProj a) := by
  obtain ⟨X,q,j,sd,hj,w⟩ := closure (i.scheme.left ≫ Y.bcProj a)
  obtain ⟨k,hk,rfl⟩ := (isPullback_bcProj j a).exists_lift _ _ w.symm
  have : Flat (X.bcProj a) := MorphismProperty.of_isPullback (P := @Flat)
    (X.isPullback_bc a).flip flat
  have : Mono (X.bcProj a) := MorphismProperty.of_isPullback (P := .monomorphisms _)
    (X.isPullback_bc a).flip mono
  have : QuasiCompact (k ≫ X.bcProj a) := by
    have := qc_proj Y a
    have : QuasiCompact ((k ≫ X.bcProj a) ≫ j.scheme.left) := by rw [w]; infer_instance
    exact .of_comp _ j.scheme.left
  obtain ⟨_,sd⟩ := factor_dense _ _ sd
  have := closed_bc j a
  obtain ⟨e,he⟩ := identify i (j.bc a) (by rw [← hk, ker_dense])
  exact ⟨X,j,e,hj,he,sd⟩

variable (h : Square a b c d)
include h

lemma dense_right (X : Sch R) (sd : IsSchemeTheoreticallyDominant (X.bcProj a)) :
    IsSchemeTheoreticallyDominant ((X.bc b).bcProj d) := by
  let l := d.comp b
  let p := X.bcProjMap c h.comm
  let q := X.bcProjMap d (show d.comp b = l from rfl)
  have hx := X.isPullback_bcProjMap d (show d.comp b = l from rfl)
  have ha := X.isPullback_bc a
  have hb := X.isPullback_bc b
  have pb : IsPullback p q (X.bcProj a) (X.bcProj b) := by
    refine IsPullback.of_right ?_ ?_ ha.flip
    · rw [bcProjMap_hom,hb.w]
      exact hx.flip.paste_horiz h.pb
    · rw [bcProjMap_proj,bcProjMap_proj]
  have := qc_proj X a
  have : Flat (X.bcProj b) :=
    MorphismProperty.of_isPullback (P := @Flat) hb.flip h.right
  exact IsSchemeTheoreticallyDominant.of_isPullback pb

/-- The canonical identification in the overlap. -/
@[expose] def Square.step (X : Sch R) : (X.bc a).bc c ≅ (X.bc b).bc d :=
  X.bcEq h.comm

omit h in
lemma cast_naturality (u : X ⟶ Y) {r s : R →+* F} (e : r = s) :
    (X.bcEq e).hom ≫ u.bc s = u.bc r ≫ (Y.bcEq e).hom := by
  subst s
  rfl

lemma step_naturality (u : X ⟶ Y) :
    (h.step X).hom ≫ (u.bc b).bc d = (u.bc a).bc c ≫ (h.step Y).hom :=
  cast_naturality _ _

omit h in
lemma comp_bc (u : X ⟶ Y) (v : Y ⟶ Z) (a : R →+* A) :
    (u ≫ v).bc a = u.bc a ≫ v.bc a := rfl

omit h in
lemma identify_bc (i : X ⟶ Z) (j : Y ⟶ Z)
    [IsClosedImmersion i.scheme.left] [IsClosedImmersion j.scheme.left]
    (a : R →+* A)
    (sx : IsSchemeTheoreticallyDominant (X.bcProj a))
    (sy : IsSchemeTheoreticallyDominant (Y.bcProj a))
    (e : X.bc a ⟶ Y.bc a) [IsIso e] (he : e ≫ j.bc a = i.bc a) :
    ∃ f : X ≅ Y, f.hom ≫ j = i ∧ f.hom.bc a = e := by
  have ker : i.scheme.left.ker = j.scheme.left.ker := by
    have := (isIso_scheme_iff e).mpr inferInstance
    rw [← ker_dense (X.bcProj a), ← bcProj_naturality, ← he,
      scheme_comp, Over.comp_left, Category.assoc, ker_dense, bcProj_naturality, ker_dense]
  obtain ⟨f,m⟩ := identify i j ker
  have := closed_bc j a
  have := (mono_scheme_iff (j.bc a)).mp inferInstance
  exact ⟨f,m,(cancel_mono (j.bc a)).mp (by rw [he,← comp_bc,m])⟩

lemma glue {U : Sch A} {V : Sch B} (i : U ⟶ Y.bc a) (j : V ⟶ Y.bc b)
    [IsClosedImmersion i.scheme.left] [IsClosedImmersion j.scheme.left]
    [Flat V.scheme.hom]
    (e : V.bc d ≅ U.bc c)
    (eq : e.hom ≫ i.bc c ≫ (h.step Y).hom = j.bc d) :
    ∃ (X : Sch R) (e₁ : U ≅ X.bc a) (e₂ : V ≅ X.bc b) (k : X ⟶ Y),
      e.hom ≫ e₁.hom.bc c ≫ (h.step X).hom = e₂.hom.bc d ∧
      IsClosedImmersion k.scheme.left ∧
      e₁.hom ≫ k.bc a = i ∧ e₂.hom ≫ k.bc b = j := by
  obtain ⟨X,k,e₁,hk,he,sd⟩ := closure_left i h.left h.open_left
  have : IsSchemeTheoreticallyDominant (spMap d) := by
    have := h.dense_left
    have := h.right
    exact .of_isPullback h.pb
  have := closed_bc k b
  have : IsIso (e₁.hom.bc c) := (inferInstance : IsIso ((baseChange c).map e₁.hom))
  obtain ⟨e₂,m,t⟩ := identify_bc j (k.bc b) d
    (.of_isPullback (V.isPullback_bc d).flip) (dense_right h X sd)
    (e.hom ≫ e₁.hom.bc c ≫ (h.step X).hom)
    (by rw [Category.assoc,Category.assoc,step_naturality,
          ← Category.assoc (e₁.hom.bc c), ← comp_bc,he,eq])
  exact ⟨X,e₁,e₂,k,t.symm,hk,he,m⟩

/-! ## Descent of properties -/

section
omit h
open CategoryTheory.Limits

lemma binary_descent (P : MorphismProperty Scheme)
    [P.DescendsAlong fpqcMap] [IsZariskiLocalAtTarget P]
    {T W U V X Y : Scheme} {l : U ⟶ T} {r : V ⟶ T} {f : W ⟶ T}
    {u : X ⟶ U} {x : X ⟶ W} {v : Y ⟶ V} {y : Y ⟶ W}
    [Flat l] [IsAffineHom l] [Flat r] [IsAffineHom r]
    (cover : ∀ p, p ∈ Set.range l ∨ p ∈ Set.range r)
    (s : IsPullback u x l f) (t : IsPullback v y r f) (hu : P u) (hv : P v) : P f := by
  have ff : fpqcMap (coprod.desc l r) := by
    refine ⟨⟨⟨fun p => ?_⟩,?_⟩,inferInstance⟩
    · rcases cover p with (⟨q,rfl⟩ | ⟨q,rfl⟩)
      · exact ⟨(coprod.inl : U ⟶ U ⨿ V) q,by rw [← Scheme.Hom.comp_apply,coprod.inl_desc]⟩
      · exact ⟨(coprod.inr : V ⟶ U ⨿ V) q,by rw [← Scheme.Hom.comp_apply,coprod.inr_desc]⟩
    · refine IsZariskiLocalAtSource.of_openCover (P := @Flat) (coprodOpenCover.{0,0} U V) ?_
      rintro (_ | _)
      · change Flat (coprod.inl ≫ coprod.desc l r)
        rw [coprod.inl_desc]; infer_instance
      · change Flat (coprod.inr ≫ coprod.desc l r)
        rw [coprod.inr_desc]; infer_instance
  apply P.of_pullback_fst_of_descendsAlong ff
  refine IsZariskiLocalAtTarget.of_openCover (coprodOpenCover.{0,0} U V) ?_
  have aux {D Z : Scheme} (i : D ⟶ U ⨿ V) {j : D ⟶ T} (e : i ≫ coprod.desc l r = j)
      {g : Z ⟶ D} {z : Z ⟶ W} (sq : IsPullback g z j f) (hg : P g) :
      P (pullback.snd (pullback.fst (coprod.desc l r) f) i) := by
    subst j
    have q := (IsPullback.of_hasPullback _ i).flip.paste_vert
      (IsPullback.of_hasPullback (coprod.desc l r) f)
    rw [← q.isoIsPullback_hom_fst _ _ sq,P.cancel_left_of_respectsIso]
    exact hg
  rintro (_ | _)
  · exact aux _ (coprod.inl_desc ..) s hu
  · exact aux _ (coprod.inr_desc ..) t hv

end

lemma cover_proj (Y : Sch R) (p) :
    p ∈ Set.range (Y.bcProj a) ∨ p ∈ Set.range (Y.bcProj b) := by
  rcases h.cover (Y.scheme.hom p) with (⟨q,e⟩|⟨q,e⟩)
  · obtain ⟨t,m,-⟩ := Scheme.exists_preimage_of_isPullback (Y.isPullback_bc a) p q e.symm
    exact .inl ⟨t,m⟩
  · obtain ⟨t,m,-⟩ := Scheme.exists_preimage_of_isPullback (Y.isPullback_bc b) p q e.symm
    exact .inr ⟨t,m⟩

lemma descend (P : MorphismProperty Scheme) [P.DescendsAlong fpqcMap]
    [IsZariskiLocalAtTarget P]
    (u : X ⟶ Y) (l : P (u.bc a).scheme.left) (r : P (u.bc b).scheme.left) :
    P u.scheme.left := by
  have : Flat (Y.bcProj a) := MorphismProperty.of_isPullback (P := @Flat)
    (Y.isPullback_bc a).flip h.left
  have : Flat (Y.bcProj b) := MorphismProperty.of_isPullback (P := @Flat)
    (Y.isPullback_bc b).flip h.right
  have : IsAffineHom (Y.bcProj a) := MorphismProperty.of_isPullback (P := @IsAffineHom)
    (Y.isPullback_bc a).flip inferInstance
  have : IsAffineHom (Y.bcProj b) := MorphismProperty.of_isPullback (P := @IsAffineHom)
    (Y.isPullback_bc b).flip inferInstance
  exact binary_descent P (cover_proj h Y) (isPullback_bcProj u a) (isPullback_bcProj u b) l r

lemma descend_hom (P : MorphismProperty Scheme) [P.DescendsAlong fpqcMap]
    [IsZariskiLocalAtTarget P]
    (X : Sch R) (l : P (X.bc a).scheme.hom) (r : P (X.bc b).scheme.hom) :
    P X.scheme.hom := by
  have := h.left
  have := h.right
  exact binary_descent P h.cover (X.isPullback_bc a).flip (X.isPullback_bc b).flip l r

lemma iso_descend (u : X ⟶ Y) (l : IsIso (u.bc a)) (r : IsIso (u.bc b)) : IsIso u :=
  (isIso_scheme_iff u).mp (descend h (.isomorphisms _) u
    ((isIso_scheme_iff _).mpr l) ((isIso_scheme_iff _).mpr r))

/-! ## Closure of graphs -/

omit h in
lemma graph_closed (f : X ⟶ Y) [IsSeparated Y.scheme.hom] :
    IsClosedImmersion (prodLift (𝟙 X) f).scheme.left := by
  have : IsSeparated (prodFst X Y).scheme.left := prodFst_prop (@IsSeparated) inferInstance
  have : IsClosedImmersion ((prodLift (𝟙 X) f).scheme.left ≫ (prodFst X Y).scheme.left) := by
    rw [← Over.comp_left, ← scheme_comp,
      show prodLift (𝟙 X) f ≫ prodFst X Y = 𝟙 X from rfl,scheme_id,Over.id_left]
    infer_instance
  exact .of_comp _ (prodFst X Y).scheme.left

variable {T : Type} [CommRing T]

omit h in
lemma cast_pair {u v : R →+* F} (e : u = v) (s : F →+* T)
    (x : (X.bc u).pt s) (y : (Y.bc u).pt s) :
    ((X.prod Y).bcEq e).hom.app s (x,y) =
      ((X.bcEq e).hom.app s x,(Y.bcEq e).hom.app s y) := by subst v; rfl

lemma step_pair (s : F →+* T)
    (x : ((X.bc a).bc c).pt s) (y : ((Y.bc a).bc c).pt s) :
    (h.step (X.prod Y)).hom.app s (x,y) =
      ((h.step X).hom.app s x,(h.step Y).hom.app s y) :=
  cast_pair _ _ _ _

lemma glue_hom [Flat X.scheme.hom] [IsSeparated Y.scheme.hom]
    (f : X.bc a ⟶ Y.bc a) (g : X.bc b ⟶ Y.bc b)
    (agree : (h.step X).hom ≫ g.bc d = f.bc c ≫ (h.step Y).hom) :
    ∃ u : X ⟶ Y, u.bc a = f ∧ u.bc b = g := by
  have : IsSeparated (Y.bc a).scheme.hom :=
    MorphismProperty.of_isPullback (P := @IsSeparated) (Y.isPullback_bc a) inferInstance
  have : IsSeparated (Y.bc b).scheme.hom :=
    MorphismProperty.of_isPullback (P := @IsSeparated) (Y.isPullback_bc b) inferInstance
  let i : X.bc a ⟶ (X.prod Y).bc a := prodLift (𝟙 _) f
  let j : X.bc b ⟶ (X.prod Y).bc b := prodLift (𝟙 _) g
  have : IsClosedImmersion i.scheme.left := graph_closed f
  have : IsClosedImmersion j.scheme.left := graph_closed g
  have : Flat (X.bc b).scheme.hom :=
    MorphismProperty.of_isPullback (P := @Flat) (X.isPullback_bc b) inferInstance

  have t : (h.step X).symm.hom ≫ i.bc c ≫ (h.step (X.prod Y)).hom = j.bc d := by
    rw [← cancel_epi (h.step X).hom,Iso.symm_hom,Iso.hom_inv_id_assoc]
    refine hom_ext fun s x => (step_pair h s x ((f.bc c).app s x)).trans ?_
    exact Prod.ext rfl (congr(($agree).app s x)).symm
  obtain ⟨Z,α,β,k,-,-,mi,mj⟩ := glue h i j _ t
  let p := k ≫ prodFst X Y
  let q := k ≫ prodSnd X Y
  have pa : α.hom ≫ p.bc a = 𝟙 _ := by
    rw [comp_bc, ← Category.assoc,mi]
    rfl
  have pb : β.hom ≫ p.bc b = 𝟙 _ := by
    rw [comp_bc, ← Category.assoc,mj]
    rfl
  have : IsIso p := by
    apply iso_descend h p
    · rw [show p.bc a = α.inv from (cancel_epi α.hom).mp (by rw [pa,α.hom_inv_id])]
      infer_instance
    · rw [show p.bc b = β.inv from (cancel_epi β.hom).mp (by rw [pb,β.hom_inv_id])]
      infer_instance
  obtain ⟨u,hu⟩ : ∃ u, p ≫ u = q := ⟨inv p ≫ q,by simp⟩
  refine ⟨u,?_,?_⟩
  · rw [← Category.id_comp (u.bc a),← pa,Category.assoc,← comp_bc,hu,
      comp_bc,← Category.assoc,mi]
    rfl
  · rw [← Category.id_comp (u.bc b),← pb,Category.assoc,← comp_bc,hu,
      comp_bc,← Category.assoc,mj]
    rfl

omit h in
lemma equalizer_test (f g : X ⟶ Y) :
    f = g ↔ IsIso (fiberFst (prodLift f g) Y.diagonal) := by
  rw [isIso_iff_app]
  constructor
  · rintro rfl T _ r
    refine ⟨?_, fun x => ⟨⟨(x,f.app _ x),rfl⟩,rfl⟩⟩
    rintro ⟨⟨x,y⟩,he⟩ ⟨⟨x',y'⟩,he'⟩ (rfl : x = x')
    exact Subtype.ext (Prod.ext rfl (Prod.mk.inj (he.symm.trans he')).1)
  · intro b
    refine hom_ext fun r x => ?_
    obtain ⟨⟨⟨w,y⟩,m⟩,rfl⟩ := (b r).surjective x
    exact (Prod.mk.inj m).1.trans (Prod.mk.inj m).2.symm

lemma descend_eq (f g : X ⟶ Y) (l : f.bc a = g.bc a) (r : f.bc b = g.bc b) : f = g :=
  (equalizer_test ..).mpr (iso_descend h _ ((equalizer_test ..).mp l)
    ((equalizer_test ..).mp r))

end BSD.Common.Patch

end OAI.NumberTheory.BirchSwinnertonDyer
