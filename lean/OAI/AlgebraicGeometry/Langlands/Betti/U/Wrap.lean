module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.AffCoeff

/-! Restriction-reextension. -/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti.U
open EtaleTheory CategoryTheory NumberTheory.Langlands.AG Space

open AffCoeff

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  (A : Coeff (spec R)) {X : Spc}

abbrev slice : AffCoeff R where
  val σ := A.val (sp σ)
  r σ f := A.r (sp σ) (sp f)
  r_id σ := A.r_id (sp σ)
  r_r σ f g := A.r_r (sp σ) (sp f) (sp g)

lemma slice_res {σ : R →+* S} {τ : R →+* T} (f : S →+* T) (e : f.comp σ = τ) :
    (slice A).res f e = A.res (sp f) (show sp f ≫ sp σ = sp τ from congrArg sp e) := by
  subst τ; rfl

abbrev wrap := (slice A).extend

def packAt (u : X ⟶ spec R) (x : spec S ⟶ X) :
    (A.val u).Hom ((slice A).val (ring (x ≫ u))) :=
  A.res x (sp_ring _).symm

def bundle (u : X ⟶ spec R) (i) (a : (A.val u).X i) : ((wrap A).val u).X i :=
  (slice A).build _ _ (fun x => (packAt A u x).f i a) (by
    intro S T _ _ x g
    unfold packAt
    rw [slice_res,Coeff.res_res,Coeff.res_congr _ (congrArg (· ≫ x) (sp_ring g))])

lemma pt_bundle (u : X ⟶ spec R) (x : spec S ⟶ X) (i a) :
    ((slice A).atPt u x).f i (bundle A u i a) = (packAt A u x).f i a := by
  rw [bundle,at_build]

def pack : A.Hom (wrap A) where
  app u := {
    f i := {
      toFun := bundle A u i
      map_zero' := (slice A).ext_pt _ _ fun _ => by rw [pt_bundle,map_zero,map_zero]
      map_add' _ _ := (slice A).ext_pt _ _ fun _ => by
        rw [map_add,pt_bundle,pt_bundle,pt_bundle,map_add]
    }
    comm i a := by
      change ((wrap A).val u).d i (bundle A u i a) = bundle ..
      exact (slice A).ext_pt _ _ fun _ => by
        rw [← Cx.Hom.comm,pt_bundle,pt_bundle,Cx.Hom.comm]
  }
  natural u f i a := by
    change ((wrap A).r u f).f i (bundle A u i a) = bundle ..
    apply (slice A).ext_pt
    intro S _ x
    rw [at_r_apply,pt_bundle,pt_bundle]
    exact (A.res_res f x rfl (sp_ring _).symm i a).symm

lemma pt_pack (u : X ⟶ spec R) (x : spec S ⟶ X) (i a) :
    ((slice A).atPt u x).f i (((pack A).app u).f i a) = (packAt A u x).f i a :=
  pt_bundle ..

lemma qi_pack (x : spec S ⟶ spec R) : ((pack A).app x).QI := by
  rw [← sp_ring x]
  apply ((slice A).ev_qi (ring x)).of_comp
  apply Cx.Hom.qi_of_bijective
  intro i
  suffices ∀ (f : ((slice A).val (ring x)).X i → _), (∀ a, f a = a) → Function.Bijective f from
    this _ (fun a => (pt_pack A (sp (ring x)) (𝟙 _) i a).trans (A.res_id ..))
  intro f h
  rw [show f = id from funext h]
  exact Function.bijective_id

variable {A} {B C : Coeff (spec R)} {D E : AffCoeff R}

abbrev sliceMap (f : A.Hom B) : (slice A).Hom (slice B) where
  app σ := f.app (sp σ)
  natural σ t := f.natural (sp σ) (sp t)

abbrev slicePair (p : A.Pair B C) : (slice A).Pair (slice B) (slice C) where
  app σ := p.app (sp σ)
  natural σ t := p.natural (sp σ) (sp t)

abbrev send (f : D.Hom E) : D.extend.Hom E.extend := f.extend

lemma pt_send (f : D.Hom E) (u : X ⟶ spec R) (x : spec S ⟶ X) (i a) :
    (E.atPt u x).f i (((send f).app u).f i a) =
      (f.app (ring (x ≫ u))).f i ((D.atPt u x).f i a) :=
  f.at_app u x i a

lemma map_pack (f : A.Hom B) : (send (sliceMap f)).comp (pack A) = (pack B).comp f := by
  ext X u i a
  change ((send _).app _).f i _ = ((pack _).app _).f i _
  apply (slice B).ext_pt
  intro S _ x
  rw [pt_send,pt_pack,pt_pack]
  exact (f.res x (sp_ring _).symm i a).symm

lemma pair_pack (p : A.Pair B C) :
    p.Comm (slicePair p).extend (pack A) (pack B) (pack C) := by
  intro X u i j k e a b
  apply (slice C).ext_pt
  intro S _ x
  rw [pt_pack,(slicePair p).at_cup _ _ e,pt_pack,pt_pack]
  exact p.res x (sp_ring _).symm e a b

lemma square_send {F G : AffCoeff R} (f : D.Hom E) (g : F.Hom G)
    (u : D.Hom F) (v : E.Hom G)
    (h : ∀ {S : Type} [CommRing S] (x : R →+* S) (i a),
      (v.app x).f i ((f.app x).f i a) = (g.app x).f i ((u.app x).f i a)) :
    (send v).comp (send f) = (send g).comp (send u) := by
  ext X w i a
  apply G.ext_pt
  intro S _ x
  simp only [Coeff.Hom.comp_app, Cx.Hom.comp_f, AddMonoidHom.coe_comp, Function.comp_apply]
  rw [pt_send,pt_send,pt_send,pt_send]
  exact h ..

end OAI.AlgebraicGeometry.Langlands.Betti.U
