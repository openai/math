module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Construction.Model
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Spec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Resolution.Spec
import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Construction.Mapping
import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Construction.Initial
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.FlatMono
import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.DivConnected
import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Group
import OAI.NumberTheory.Transcendence.Geo.Proj.BaseChange
import OAI.NumberTheory.Transcendence.MixedTate.AV.Lift

/-! Reduce the Néron model theorem to constructing a single
projective model such that all horizontal maps from smooth schemes
extend into the smooth locus. -/

open CategoryTheory Limits _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Neron

variable {B : Base} {A : AGp (Sp B.K)} {Y : SFT B.X}

@[expose] public def Target (Y : SFT B.X) : Prop :=
  ∀ (S : SFT B.X) [Smooth S.π] (f : Hor S Y) (x : S.X),
    ∃ y, f.Match (osPt x) y ∧ Y.π.SmoothAt (loc y)

@[expose] public def HasTarget (A : AGp (Sp B.K)) : Prop :=
  ∃ (Y : SFT B.X) (_ : Model A Y), IsProjective Y.π ∧ Target Y

lemma full (t : Target Y) : HFull (sm Y) := by
  apply hFull_of_regular
  intro S _ f x
  obtain ⟨y,h,hy⟩ := t S (f.seq (Hor.ofHom (inc Y))) x
  obtain ⟨z,rfl⟩ := lift_inc y hy
  refine ⟨z,?_⟩
  intro _ _ _ _ φ k u
  have e := h φ k u
  rw [← pt_mv] at e
  exact Subtype.ext ((inc Y).hom.pt_injective (congrArg Subtype.val e))

lemma neron_sm (a : A.AbVar) (m : Model A Y) (t : Target Y) :
    ∃ N : NeronModel B.η.hom A, N.G.alg = sm Y := by
  have := a.smooth
  have : Smooth (sm Y).π := smooth_sm
  obtain ⟨n,_⟩ := m.exists_sm
  exact (full t).mapping.build n.toCart

lemma embedded (a : A.AbVar) (m : Model A Y) (t : Target Y)
    (N : NeronModel B.η.hom A) :
    ∃ j : N.G.alg ⟶ Y, IsOpenImmersion j.hom ∧
      ∀ y, Y.π y = genericPoint B.X → y ∈ Set.range j.hom := by
  have := a.smooth
  obtain ⟨M,hM⟩ := neron_sm a m t
  obtain ⟨e,-⟩ := N.mapping.isoGp M.mapping N.cart M.cart (Iso.refl _)
  let d : N.G.alg ≅ sm Y := AGp.isoAlg e ≪≫ eqToIso hM
  refine ⟨d.hom ≫ inc Y,?_,?_⟩
  · rw [SFT.comp_hom]; infer_instance
  · intro y h
    obtain ⟨x,hx⟩ := d.hom.hom.surjective ⟨y,(m.smooth_horizontal h).formal⟩
    exact ⟨x,congrArg (inc Y).hom hx⟩

lemma proj_dense [hY : IsProjective Y.π] {G : AGp B.X} (j : G.alg ⟶ Y)
    [IsOpenImmersion j.hom]
    (h : ∀ y, Y.π y = genericPoint B.X → y ∈ Set.range j.hom) :
    ∃ U : B.X.Opens, genericPoint B.X ∈ U ∧ IsProjective (G.baseChange U.ι).alg.π := by
  have := IsProjective.isProper Y.π
  let U : B.X.Opens := ⟨_,(Y.π.isClosedMap _ j.hom.opensRange.2.isClosed_compl).isOpen_compl⟩
  refine ⟨U,?_,?_⟩
  · rintro ⟨y,hy,e⟩
    exact hy (h y e)
  let c := (G.cart U.ι).alg
  have : IsOpenImmersion c.hom := MorphismProperty.of_isPullback c.pb.flip inferInstance
  have eq : (c.hom ≫ j.hom) ≫ Y.π = (G.baseChange U.ι).alg.π ≫ U.ι := by
    rw [Category.assoc,j.over,c.pb.w]
  refine IsProjective.of_isPullback
    (IsOpenImmersion.isPullback _ _ _ _ eq ?_).flip hY
  ext y
  change Y.π y ∈ Set.range U.ι ↔ y ∈ Set.range (c.hom ≫ j.hom)
  constructor
  · rintro ⟨b,hb⟩
    obtain ⟨x,rfl⟩ : y ∈ Set.range j.hom :=
      of_not_not fun e => b.property ⟨y,e,hb.symm⟩
    obtain ⟨z,rfl,_⟩ := Scheme.exists_preimage_of_isPullback c.pb x b
      ((over_apply ..).symm.trans hb.symm)
    exact ⟨z,rfl⟩
  · rintro ⟨z,rfl⟩
    rw [← Scheme.Hom.comp_apply,eq]
    exact ⟨_,rfl⟩

lemma proj_good (N : NeronModel B.η.hom A)
    (mul : ∀ n : ℕ, n ≠ 0 → Surjective (n • 𝟙 A).alg.hom)
    {U : B.X.Opens} (hU : genericPoint B.X ∈ U)
    (p : IsProjective (N.G.baseChange U.ι).alg.π) :
    (N.G.baseChange U.ι).AbVar := by
  let H := N.G.baseChange U.ι
  have sm : Smooth H.alg.π :=
    MorphismProperty.of_isPullback (N.G.cart U.ι).alg.pb inferInstance
  have : IsProper H.alg.π := IsProjective.isProper _
  let u := IsOpenImmersion.lift U.ι B.η.hom
    (Set.range_subset_iff.mpr fun x => ⟨⟨_,hU⟩,(B.η_apply x).symm⟩)
  have e : u ≫ U.ι = B.η.hom := IsOpenImmersion.lift_fac ..
  obtain ⟨c,-⟩ := N.cart.exists_factor (N.G.cart U.ι) e
  have : IsDominant (u ≫ U.ι) := by
    rw [e]
    exact B.η.hom.isDominant_of_flat
  have := IsDominant.of_comp_of_isOpenImmersion u U.ι
  exact ⟨⟨sm, AGp.geom_conn_of_dom H.alg.π.isOpenMap c mul⟩,p⟩

variable [Resolution.Available]

lemma weak (a : A.AbVar) (N : NeronModel B.η.hom A) : Weak N.G.alg := by
  obtain ⟨X,m,_,wx,-⟩ := initial_model a
  let n : Model A N.G.alg := ⟨N.cart.alg⟩
  obtain ⟨g,e⟩ := hFull_of_mapping N.mapping X (m.self.land n)
  intro _ _ _ _ _ _ _ _ _ _ he h y
  have u := horiz_dvr he h
  obtain ⟨x,hx⟩ := wx he h ((m.rd u).symm (n.rd u y))
  refine ⟨g.pt x,(n.rd u).injective ?_⟩
  rw [← pt_mv,hx, ← Hor.ofHom_app _ u, e,AH.rd_land,
    Model.self_app,Equiv.apply_symm_apply]

public lemma of_target
    (mul : ∀ (B : Base) (A : AGp (Sp B.K)), A.AbVar →
      ∀ n : ℕ, n ≠ 0 → Surjective (n • 𝟙 A).alg.hom)
    (tgt : ∀ (B : Base) (A : AGp (Sp B.K)), A.AbVar → HasTarget A) :
    Neron where
  exists_model B A a := by
    obtain ⟨_,m,_,t⟩ := tgt B A a
    exact ⟨(neron_sm a m t).choose⟩
  qp B {A} a N := by
    obtain ⟨Y,m,_,t⟩ := tgt B A a
    obtain ⟨j,_,-⟩ := embedded a m t N
    have := IsProjective.isQuasiProjective Y.π
    rw [← j.over]
    exact IsQuasiProjective.comp_isImmersion ..
  ab_var B {A} a N := by
    obtain ⟨_,m,_,t⟩ := tgt B A a
    obtain ⟨j,_,h⟩ := embedded a m t N
    obtain ⟨U,hU,p⟩ := proj_dense j h
    exact ⟨U,hU,proj_good N (mul B A a) hU p⟩
  dvr _ _ a N _ _ _ _ _ _ _ _ v φ he _ _ hs ht :=
    ⟨mv_injective _ (IsFractionRing.injective ..) ht (X := N.G.alg),
      weak a N (by rw [← hs]; exact maximalExact_of_ptOs v.x φ he) ht⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Neron
