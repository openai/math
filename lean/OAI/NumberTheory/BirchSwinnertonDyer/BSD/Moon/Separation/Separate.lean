module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Base
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.LandSections
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Idem

/-!
# Geometric fiber separation for integral maps

Pass to an affine base, then use the separating idempotents from
FiberCut.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Moon


open AlgebraicGeometry TensorProduct Land

variable {X Y : Land}

namespace Separation

def Split (f : Y ⟶ X) (y z : Y.Pt) : Prop :=
  ∃ (V W : Land) (a : W ⟶ Y) (g : W ⟶ V) (b : V ⟶ X),
    PB a g f b ∧ Et b ∧
    ∃ (U : Set W.scm) (u v : W.Pt), a u = y ∧ a v = z ∧ g u = g v ∧
      IsClopen U ∧ u.top ∈ U ∧ v.top ∉ U

theorem mem_basic (x : X.Pt) (s : X.Sec) :
    x.top ∈ X.scm.basicOpen s ↔ x.eval s ≠ 0 := by
  change IsLocalRing.closedPoint _ ∈ x.asArrow.scm ⁻¹ᵁ X.scm.basicOpen s ↔ _
  rw [Scheme.Hom.preimage_basicOpen]
  change IsLocalRing.closedPoint _ ∈ (spec (Ω x.color)).scm.basicOpen (x.asArrow.res s) ↔
    specEquiv _ (x.asArrow.res s) ≠ 0
  constructor
  · intro h j
    rw [(map_eq_zero_iff _ (specEquiv _).injective).mp j, Scheme.basicOpen_zero] at h
    exact h
  · intro j
    rw [Scheme.basicOpen_of_isUnit _ ((isUnit_map_iff (specEquiv _) _).mp (isUnit_iff_ne_zero.mpr j))]
    trivial

theorem clopen_of_idem {s : X.Sec} (h : IsIdempotentElem s) :
    IsClopen (X.scm.basicOpen s : Set X.scm) := by
  refine ⟨isOpen_compl_iff.mp ?_, (X.scm.basicOpen s).isOpen⟩
  convert (X.scm.basicOpen (1-s)).isOpen using 1
  ext p
  obtain ⟨x,rfl⟩ := X.top_surjective p
  change x.top ∉ X.scm.basicOpen s ↔ x.top ∈ X.scm.basicOpen (1-s)
  rw [mem_basic, mem_basic, map_sub, map_one]
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp (h.map x.eval) with e|e <;> simp [e]

variable {R : Type} [CommRing R] [Countable R] [IsNoetherianRing R]

open FiberCut

theorem split_spec {f : Y ⟶ spec R} (hf : IntMap f) {c : Color}
    (y z : spec (Ω c) ⟶ Y) (ne : y ≠ z) (eq : y ≫ f = z ≫ f) :
    Split f ⟨c,y⟩ ⟨c,z⟩ := by
  have : IsAffine (spec R).scm := inferInstanceAs (IsAffine (Spec _))
  have : IsAffine Y.scm := isAffine_of_isAffineHom f.scm
  let : Algebra R Y.Sec := f.resSpec.toAlgebra
  have : Algebra.IsIntegral R Y.Sec := by
    rw [← algebraMap_isIntegral_iff]
    exact RingHom.IsIntegral.trans (specEquiv R).symm.toRingHom f.res
      (.of_finite (.of_surjective _ (specEquiv R).symm.surjective))
      (isIntegral_appTop_of_universallyClosed f.scm)
  let : Algebra R (Ω c) := (y ≫ f).ring.toAlgebra
  obtain ⟨b,hb⟩ : ∃ b, z.eval b ≠ y.eval b := by
    by_contra! h
    exact ne (ext_eval (RingHom.ext h).symm)
  obtain ⟨T,_,_,_,g,i,hi,picking⟩ := Cut.basic (A := R) b (y.eval b)
  have : IsNoetherianRing T := Algebra.FiniteType.isNoetherianRing R T
  have : Countable T := countable_of_finiteType (algebraMap R T)
    (RingHom.finiteType_algebraMap.mpr inferInstance)
  let t := specMap (algebraMap R T)
  have ht : Et t := by
    rw [Et, specMap_scm]
    exact (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
      (RingHom.etale_algebraMap.mpr inferInstance)
  let w := specMap g.toRingHom
  have hw : w ≫ t = y ≫ f := by
    refine ext_ring (RingHom.ext fun r ↦ ?_)
    rw [comp_ring_apply, specMap_ring, specMap_ring]
    exact g.commutes r
  obtain ⟨W,j,a,p⟩ := ht.ft.pb f
  let : Algebra R W.Sec := (a ≫ f).resSpec.toAlgebra
  let A : Y.Sec →ₐ[R] W.Sec := ⟨a.res, fun _ ↦ (comp_resSpec a f _).symm⟩
  let J : T →ₐ[R] W.Sec := ⟨j.resSpec, fun r ↦ by
    change _ = (a ≫ f).resSpec r
    rw [← p.w, resSpec_comp_specMap]
    rfl⟩
  let s := Algebra.TensorProduct.lift J A (fun _ _ ↦ Commute.all ..)
  let U := W.scm.basicOpen (s i)
  have atU (k : spec (Ω c) ⟶ Y) (h : y ≫ f = k ≫ f) :
      ∃ u : W.Pt, a u = ⟨c,k⟩ ∧ j u = ⟨c,w⟩ ∧
        (u.top ∈ U ↔ k.eval b = y.eval b) := by
    obtain ⟨u,hu,hk⟩ := p.exists_lift w k (hw.trans h)
    let K : Y.Sec →ₐ[R] Ω c := ⟨k.eval,fun r ↦ by
      change k.eval (f.resSpec r) = (y ≫ f).ring r
      rw [eval_resSpec, h]⟩
    have det (x) : u.eval (s x) = FiberCut.read g K x := by
      induction x with
      | add _ _ e d => rw [map_add,map_add,map_add,e,d]
      | tmul t d =>
        rw [read_tmul, Algebra.TensorProduct.lift_tmul, map_mul]
        change u.eval (j.resSpec t) * u.eval (a.res d) = _
        rw [eval_resSpec, hu, specMap_ring, ← comp_eval, hk]
        rfl
    refine ⟨⟨c,u⟩,congrArg (Pt.mk c) hk,congrArg (Pt.mk c) hu,(mem_basic ..).trans ?_⟩
    change u.eval (s i) ≠ 0 ↔ _
    rw [det]
    exact picking K
  obtain ⟨u,ua,uj,up⟩ := atU y rfl
  obtain ⟨v,va,vj,vp⟩ := atU z eq
  exact ⟨_,_,_,_,_,p.flip,ht,U,u,v,ua,va,uj.trans vj.symm,clopen_of_idem (hi.map s),
    up.mpr rfl, fun e ↦ hb (vp.mp e)⟩

theorem split_spec_pt {f : Y ⟶ spec R} (hf : IntMap f) (y z : Y.Pt)
    (ne : y ≠ z) (eq : f y = f z) : Split f y z := by
  obtain ⟨c,y⟩ := y
  obtain ⟨d,z⟩ := z
  have : c = d := congrArg Pt.color eq
  subst d
  refine split_spec hf y z (fun e ↦ ne (congrArg _ e)) ?_
  change Pt.mk c (y ≫ f) = Pt.mk c (z ≫ f) at eq
  injection eq

theorem spec_nbhd (x : X.Pt) :
    ∃ (A : Type) (_ : CommRing A) (_ : Countable A) (_ : IsNoetherianRing A)
      (b : spec A ⟶ X), Op b ∧ x ∈ Set.range b := by
  obtain ⟨U,hx,hU,_⟩ := X.modest x.top
  have : IsNoetherianRing Γ(X.scm,U) := IsLocallyNoetherian.component_noetherian ⟨U,hU⟩
  have hb : Op (arrow hU.fromSpec : spec Γ(X.scm,U) ⟶ X) := by
    rw [Op, arrow_scm]
    infer_instance
  refine ⟨_,_,_,_,_,hb,(hb.ft.mem_range x).mpr ?_⟩
  erw [arrow_scm, hU.range_fromSpec]
  exact hx

theorem split {f : Y ⟶ X} (hf : IntMap f) (y z : Y.Pt)
    (ne : y ≠ z) (eq : f y = f z) : Split f y z := by
  obtain ⟨A,_,_,_,b,hb,x,hx⟩ := spec_nbhd (f y)
  obtain ⟨W,g,a,p⟩ := hb.ft.pb f
  obtain ⟨u,ug,rfl⟩ := p.exists_pt x y hx
  obtain ⟨v,vg,rfl⟩ := p.exists_pt x z (hx.trans eq)
  obtain ⟨_,_,a',_,_,p',ht,U,u',v',i,j,k,l⟩ :=
    split_spec_pt (hf.bc p.flip) u v (fun e ↦ ne (congrArg _ e)) (ug.trans vg.symm)
  exact ⟨_,_,_,_,_,p'.paste_horiz p.flip,ht.comp hb.et,U,u',v',
    congrArg (a ·) i,congrArg (a ·) j,k,l⟩

end Separation
end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
