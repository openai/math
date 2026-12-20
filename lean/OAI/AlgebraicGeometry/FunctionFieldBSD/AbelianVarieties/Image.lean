module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.Product
public import OAI.NumberTheory.Transcendence.Geo.Point.Density
import OAI.NumberTheory.Transcendence.Geo.Point.ProdProperty
import OAI.NumberTheory.Transcendence.Geo.Point.Sub

/-!
# Schemetheoretic image in algebraic groups
-/

open CategoryTheory _root_.AlgebraicGeometry

noncomputable section
namespace OAI.NumberTheory.Transcendence.AGp

variable {k : Type} [Field k]
variable {G H : AGp (Sp k)}
variable {X : SchFT k} {q : G.alg ⟶ X} {i : X ⟶ H.alg}

public lemma _root_.AlgebraicGeometry.SFT.schemeDominant_prodMap
    {X Y Z W : SchFT k} (f : X ⟶ Y) (g : Z ⟶ W)
    [IsSchemeTheoreticallyDominant f.hom] [IsSchemeTheoreticallyDominant g.hom] :
    IsSchemeTheoreticallyDominant (SFT.prodMap f g).hom := by
  have : Flat (SFT.fst Y Z).hom :=
    MorphismProperty.of_isPullback (SFT.prod_pb Y Z).flip inferInstance
  have : Flat (SFT.snd Y W).hom :=
    MorphismProperty.of_isPullback (SFT.prod_pb Y W) inferInstance
  have := IsSchemeTheoreticallyDominant.of_isPullback
    (SFT.isPullback_prodMap_id f Z).flip
  have := IsSchemeTheoreticallyDominant.of_isPullback
    (SFT.isPullback_id_prodMap Y g).flip
  rw [← Category.comp_id f, ← Category.id_comp g, SFT.prodMap_comp, SFT.comp_hom]
  infer_instance

private def diff (G : AGp (Sp k)) : G.alg.prod G.alg ⟶ G.alg :=
  (fst G G - snd G G).alg

private lemma diff_nat (f : G ⟶ H) :
    SFT.prodMap f.alg f.alg ≫ diff H = diff G ≫ f.alg := by
  unfold diff
  erw [← prodMap_alg, ← comp_alg, ← comp_alg, Preadditive.comp_sub,
    prodMap_fst, prodMap_snd, Preadditive.sub_comp]

private lemma image_sub (f : G ⟶ H) (e : q ≫ i = f.alg)
    [IsSchemeTheoreticallyDominant q.hom] [IsClosedImmersion i.hom]
    {R : Type} [CommRing R] {s : (Sp k).pt R} (x y : X.pt s) :
    ∃ z : X.pt s, H.run i z = H.run i x - H.run i y := by
  let r := SFT.prodMap i i ≫ diff H
  have w : SFT.prodMap q q ≫ r = (diff G ≫ q) ≫ i := by
    rw [show r = _ ≫ _ from rfl, ← Category.assoc, ← SFT.prodMap_comp, Category.assoc,
      e, diff_nat]
  have := SFT.schemeDominant_prodMap q q
  obtain ⟨j,hj⟩ := IsSchemeTheoreticallyDominant.exists_lift (SFT.prodMap q q).hom
    r.hom (diff G ≫ q).hom i.hom (congrArg SFT.Hom.hom w)
  let d : X.prod X ⟶ X := ⟨j,by rw [← i.over, ← Category.assoc, hj, r.over]⟩
  have hr : d ≫ i = r := SFT.Hom.ext hj
  refine ⟨d.pt (SFT.pairPt x y), ?_⟩
  rw [← run_comp, hr]
  erw [run_comp_alg _ (fst H H - snd H H)]
  erw [sub_pt, AddMonoidHom.sub_apply, ← run_comp_alg, ← run_comp_alg, fst_alg, snd_alg,
    SFT.prodMap_fst, SFT.prodMap_snd, run_comp, run_comp]
  simp

public lemma IsAdditive.of_comp {S : Scheme.{0}} {G K H : AGp S}
    (q : G.alg ⟶ K.alg) (i : K.alg ⟶ H.alg) [Mono i.hom]
    (hi : K.IsAdditive H i) (h : G.IsAdditive H (q ≫ i)) :
    G.IsAdditive K q := by
  intro R _ s x y
  have inj : Function.Injective (K.act H i s) :=
    fun _ _ e => pt.ext (i.hom.pt_injective (congrArg pt.val e))
  apply inj
  rw [hi, ← act_comp, ← act_comp, ← act_comp]
  exact h ..

private lemma finish {K : AGp (Sp k)} {q : G.alg ⟶ K.alg} {i : K.alg ⟶ H.alg}
    (f : G ⟶ H) (e : q ≫ i = f.alg) (h : K.IsAdditive H i)
    (hq : IsSchemeTheoreticallyDominant q.hom) (hi : IsClosedImmersion i.hom) :
    ∃ (K : AGp (Sp k)) (p : G ⟶ K) (j : K ⟶ H),
      p ≫ j = f ∧ IsSchemeTheoreticallyDominant p.alg.hom ∧ IsClosedImmersion j.alg.hom := by
  have h' : G.IsAdditive K q :=
    IsAdditive.of_comp q i h (by rw [e]; exact alg_isAdditive f)
  refine ⟨K, G.ofAlg K q h', K.ofAlg H i h, alg_injective ?_, ?_, ?_⟩
  · exact (comp_alg ..).trans ((congrArg₂ (· ≫ ·)
      (ofAlg_alg q h') (ofAlg_alg i h)).trans e)
  · exact (ofAlg_alg q h').symm ▸ hq
  · exact (ofAlg_alg i h).symm ▸ hi

private lemma image_aux (f : G ⟶ H) (e : q ≫ i = f.alg)
    [IsSchemeTheoreticallyDominant q.hom] [IsClosedImmersion i.hom] :
    ∃ (K : AGp (Sp k)) (p : G ⟶ K) (j : K ⟶ H),
      p ≫ j = f ∧ IsSchemeTheoreticallyDominant p.alg.hom ∧ IsClosedImmersion j.alg.hom := by
  let D {R : Type} [CommRing R] (s : (Sp k).pt R) : AddSubgroup (H.pt s) :=
    .ofSub (Set.range (H.run i)) ⟨_,q.pt (G.rawEquiv s 0), rfl⟩ <| by
      rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
      rw [← sub_eq_add_neg]
      exact image_sub f e x y
  have hinj {R : Type} [CommRing R] (s : (Sp k).pt R) :
      Function.Injective (H.run (s := s) i) :=
    fun _ _ h => Subtype.ext (i.hom.pt_injective (congrArg pt.val h))
  let P : Presentation X := {
    fiber := fun s => D s
    grp := fun _ => inferInstance
    coord := fun s => Equiv.ofInjective _ (hinj s)
    act := fun {R R' _ _ s s'} φ w => ((H.map φ w).comp (D s).subtype).codRestrict (D s') (by
      rintro ⟨_,x,rfl⟩; exact ⟨_,run_transferPt i φ w x⟩)
    naturality := fun φ w x => Subtype.ext (run_transferPt i φ w x) }
  let K := P.obj
  have add : K.IsAdditive H i := by
    intro R _ s x y
    exact congrArg (fun t : D s => t.val) (map_add (P.equiv s) x y)
  exact finish (K := K) (q := q) (i := i) f e add
    (inferInstanceAs (IsSchemeTheoreticallyDominant q.hom))
    (inferInstanceAs (IsClosedImmersion i.hom))

/-- Factor a hom of group schemes over a field through its
scheme-theoretic image. -/
public lemma Hom.factor_image (f : G ⟶ H) :
    ∃ (K : AGp (Sp k)) (p : G ⟶ K) (j : K ⟶ H),
      p ≫ j = f ∧ IsSchemeTheoreticallyDominant p.alg.hom ∧ IsClosedImmersion j.alg.hom := by
  let i := H.alg.closedImm f.alg.hom.ker
  let q : G.alg ⟶ H.alg.closedSub f.alg.hom.ker := ⟨f.alg.hom.toImage, by
    erw [Scheme.Hom.toImage_imageι_assoc]
    exact f.alg.over⟩
  have : IsSchemeTheoreticallyDominant q.hom :=
    inferInstanceAs (IsSchemeTheoreticallyDominant f.alg.hom.toImage)
  exact image_aux (q := q) (i := i) f (SFT.Hom.ext f.alg.hom.toImage_imageι)

end OAI.NumberTheory.Transcendence.AGp
