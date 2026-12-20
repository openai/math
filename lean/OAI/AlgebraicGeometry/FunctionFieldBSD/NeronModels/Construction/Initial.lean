module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Construction.Weak
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Resolution.Spec
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Motive
import OAI.AlgebraicGeometry.FunctionFieldBSD.Resolution.Relative
import OAI.AlgebraicGeometry.FunctionFieldBSD.Resolution.Image
import OAI.NumberTheory.Transcendence.Geo.Proj.BaseChange
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.GenericFlat

/-! Supply of models: by closure and by resolution. -/

open CategoryTheory Limits _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Neron

variable {B : Base} {A : AGp (Sp B.K)} {X : SFT B.X}
variable {ι : Type}

-- cf. CodeRigidity
public lemma av_integral (a : A.AbVar) : IsIntegral A.alg.X := by
  have := a.geo
  have := a.smooth
  have := GeometricallyConnected.connectedSpace_of_subsingleton A.alg.π
  exact A.alg.π.isIntegral_of_smooth

lemma model_flat (a : A.AbVar) [IsIntegral X.X] (m : Model A X) : Flat X.π := by
  have := av_integral a
  have := m.pb.toCommSq.isDominant_generic
  exact X.π.flat_over_smooth_curve B.π (by
    rw [← Scheme.topologicalKrullDim_eq, ← B.π.rdim_eq_dim (genericPoint B.X), B.rdim]
    exact le_rfl)

-- As in Resolution.Relative.projective_closure (adapted there
/-- Projective model extending a given embedding. -/
public lemma closure_model (a : A.AbVar) [Finite ι]
    (g : A.alg.X ⟶ PSpace ι) (h : IsClosedImmersion (prod.lift A.alg.π g)) :
    ∃ (Y : SFT B.X) (m : Model A Y) (p : Y.X ⟶ PSpace ι), Flat Y.π ∧
      IsClosedImmersion (prod.lift Y.π p) ∧ m.hom ≫ p = g := by
  let b := prod.lift (A.alg.π ≫ B.η.hom) g
  let f : B.X ⨯ PSpace ι ⟶ B.X := prod.fst
  have e : b ≫ f = _ := prod.lift_fst ..
  have := av_integral a
  have : QuasiCompact (b ≫ f) := by rw [e]; infer_instance
  have := QuasiCompact.of_comp b f
  have pb := b.isPullback_toImage_of_lift_closed _ _ _ e
    (IsClosedImmersion.of_comp_sep _
      (prod.lift (pullback.snd f B.η.hom) (pullback.fst f B.η.hom ≫ prod.snd)) _ _
      (prod.lift_fst ..)
      (by simpa [b, pullback.lift_fst_assoc, pullback.lift_snd, prod.lift_snd] using h))
  have : IsProper f := inferInstance
  have : IsSFT (b.imageι ≫ f) := {}
  let Y : SFT B.X := ⟨_, b.imageι ≫ f⟩
  let m : Model A Y := ⟨⟨_,pb⟩⟩
  have : IsIntegral Y.X := Resolution.integral_image b
  refine ⟨Y,m,b.imageι ≫ prod.snd,model_flat a m,?_,?_⟩
  · change IsClosedImmersion (prod.lift (b.imageι ≫ prod.fst) _)
    rw [← prod.comp_lift, prod.lift_fst_snd, Category.comp_id]
    infer_instance
  · change b.toImage ≫ _ = g
    rw [Scheme.Hom.toImage_imageι_assoc]
    exact prod.lift_snd ..

/-- Initial smooth model and embedding. -/
public lemma initial_model [Resolution.Available] (a : A.AbVar) :
    ∃ (X : SFT B.X) (m : Model A X), Smooth X.π ∧ Weak X ∧
      ∃ (Z : SFT B.X) (j : X ⟶ Z) (ι : Type) (_ : Finite ι) (p : Z.X ⟶ PSpace ι),
        IsOpenImmersion j.hom ∧ IsClosedImmersion (prod.lift Z.π p) ∧
        IsClosedImmersion (prod.lift A.alg.π (m.hom ≫ j.hom ≫ p)) := by
  have := a.projective
  have := a.smooth
  have := av_integral a
  obtain ⟨Y,f,u,_,pf,sf,pb⟩ := Resolution.smooth_model
    (by rw [ringChar.eq B.k B.p]; exact B.prime.pos) B.π B.η.hom A.alg.π
  have := IsProjective.isProper f
  have : IsSFT f := {}
  let Z : SFT B.X := ⟨Y,f⟩
  let n : Model A Z := ⟨⟨u,pb⟩⟩
  have : IsProper Z.π := ‹IsProper f›
  have : Smooth (Z.π ≫ B.π) := sf
  obtain ⟨m,e⟩ := n.exists_sm
  obtain ⟨ι,_,p,h⟩ := pf.embedding
  exact ⟨_,m,smooth_sm,weak_sm,Z,inc Z,ι,inferInstance,p,inferInstance,h,
    by
      rw [← Category.assoc,e]
      exact MorphismProperty.of_isPullback
        (isPullback_prodLift_of_isPullback n.pb p) h⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Neron
