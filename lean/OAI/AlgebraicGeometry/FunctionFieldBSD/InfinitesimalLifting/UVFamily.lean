module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.FFree
public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.UVConstruct
public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.HopProof

import OAI.NumberTheory.Transcendence.MixedTate.AV.BaseChange
import OAI.NumberTheory.Transcendence.Geo.Smooth.Rdim
import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion
import OAI.NumberTheory.Transcendence.Geo.QC.BaseChangeExact

/-! # Cohomology in AV families -/

@[expose] public section
noncomputable section

open CategoryTheory _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Lift

variable {R : Type} [CommRing R] {X : Scheme.{0}} (f : X ⟶ Sp R)

structure GoodDegree (i : ℤ) : Prop where
  finite : letI := f.osc; Module.Finite R (X.OH i)
  flat : letI := f.osc; Module.Flat R (X.OH i)
  bc {S : Type} [CommRing S] {σ : R →+* S} {Y : Scheme.{0}} {p : Y ⟶ X} {q : Y ⟶ Sp S}
    (sq : IsPullback p q f (Sp.map σ)) :
    letI := f.osc; letI := q.osc
    IsBC σ (p.pullO i)

class UVBC : Prop where
  good {R : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R] {X : Scheme.{0}}
    (f : X ⟶ Sp R) [IsProjective f] [Smooth f] (i : ℤ) (n : ℕ)
    (const : ∀ {k : Type} [Field k] (σ : R →+* k),
      ∃ (Y : Scheme.{0}) (p : Y ⟶ X) (q : Y ⟶ Sp k),
        IsPullback p q f (Sp.map σ) ∧ Y.𝒪.self.h q i = n) :
    GoodDegree f i

end OAI.AlgebraicGeometry.FunctionFieldBSD.Lift

namespace OAI.NumberTheory.Transcendence.AGp

open OAI.AlgebraicGeometry.FunctionFieldBSD.Lift

variable {R k : Type} [CommRing R] [IsDomain R]
  {A : AGp (Sp R)} (a : A.AbVar)

/- Constant dimension over an integral ring. -/
include a in
lemma AbVar.constant_rdim (x y : A.alg.X) :
    A.alg.π.rdim x = A.alg.π.rdim y := by
  have := a.smooth
  have := a.geo
  have := GeometricallyConnected.connectedSpace A.alg.π A.alg.π.isOpenMap
  exact A.alg.π.isLocallyConstant_rdim.apply_eq_of_preconnectedSpace x y

lemma av_nonempty (A : AGp (Sp R)) : Nonempty A.alg.X :=
  ⟨A.zeroHom.hom (Classical.arbitrary (Sp R))⟩

namespace AbVar

variable [IsNoetherianRing R] [RigidTheory]
include a

omit [IsDomain R] in
lemma scalar (x : A.alg.X.OH 0) :
    letI := A.alg.π.osc
    ∃ r : R, x = r • A.alg.X.ohOne := by
  let := A.alg.π.osc
  obtain ⟨x,rfl⟩ := A.alg.X.𝒪.self.hZero.surjective x
  obtain ⟨r,rfl⟩ :=
    (A.alg.π.spSections_bijective_iff.mpr (RigidTheory.appTop a)).2 x
  refine ⟨r,?_⟩
  rw [Scheme.ohOne, ← ModSh.hZero_smul A.alg.X.𝒪.self A.alg.π.spSections]
  congr 1
  exact (mul_one _).symm

lemma h_zero :
    letI := A.alg.π.osc
    Module.finrank R (A.alg.X.OH 0) = 1 := by
  let := A.alg.π.osc
  let := A.alg.π.spSections.toAlgebra
  have bij := A.alg.π.spSections_bijective_iff.mpr (RigidTheory.appTop a)
  rw [← (A.alg.X.𝒪.self.hZeroLinear A.alg.π.spSections).finrank_eq]
  rw [← (LinearEquiv.ofBijective (Algebra.linearMap R A.alg.X.𝒪.Sections) bij).finrank_eq]
  simp

variable [UVBC]

lemma good_zero : GoodDegree A.alg.π 0 := by
  have := a.smooth
  have := a.projective
  exact UVBC.good _ _ 1 fun σ => ⟨_,_,_,(A.cart _).alg.pb,(a.baseChange _).h_zero⟩

lemma rigid : UVBase.Rigid A := by
  intro S _ σ e
  let := A.alg.π.osc
  let := e.q.osc
  have bc := a.good_zero.bc e.pb
  have sca (x : e.X.OH 0) : ∃ s : S, x = s • e.X.ohOne := by
    refine bc.induction _ ?_ ?_ x
    · intro s y
      obtain ⟨r,rfl⟩ := a.scalar y
      exact ⟨s * σ r,by rw [bc.map_smul,mul_smul,Scheme.Hom.pullO_ohOne]⟩
    · rintro x y ⟨s,rfl⟩ ⟨t,rfl⟩; exact ⟨_,(add_smul s t _).symm⟩
  intro x
  obtain ⟨s,h⟩ := sca (e.X.𝒪.self.hZero x)
  rw [Scheme.ohOne, ← ModSh.hZero_smul e.X.𝒪.self e.q.spSections] at h
  exact ⟨s,(mul_one _).symm.trans (e.X.𝒪.self.hZero.injective h).symm⟩

variable [AVLower]

omit [IsNoetherianRing R] [UVBC] in
lemma h_fiber [Field k] (σ : R →+* k) (x : A.alg.X) :
    let B := A.baseChange (Sp.map σ)
    B.alg.X.𝒪.self.h B.alg.π 1 = A.alg.π.rdim x := by
  have := a.smooth
  intro B
  obtain ⟨y⟩ := av_nonempty B
  rw [(a.baseChange _).h_one y,Scheme.Hom.rdim_baseChange (A.cart _).alg.pb y]
  exact a.constant_rdim ..

lemma good_one : GoodDegree A.alg.π 1 := by
  have := a.smooth
  have := a.projective
  obtain ⟨x⟩ := av_nonempty A
  exact UVBC.good _ _ _ fun σ => ⟨_,_,_,(A.cart _).alg.pb,a.h_fiber σ x⟩

private lemma inj {k : Type} [Field k] [Algebra R k] [FaithfulSMul R k] {B : AGp (Sp k)}
    (c : Cart (Sp.map (algebraMap R k)) B A) :
    Function.Injective (c.alg.hom.pullO 1) := by
  let := A.alg.π.osc
  let := B.alg.π.osc
  have := a.good_one.flat
  have bc := a.good_one.bc c.alg.pb
  intro x y h
  apply Module.Flat.tensorProduct_mk_injective R _ k
  apply bc.equiv.injective
  erw [bc.equiv_apply,bc.equiv_apply,h]

lemma primitive (x : A.alg.X.OH 1) :
    (copair (𝟙 A) (𝟙 A)).alg.hom.pullO 1 x =
      (A.fst A).alg.hom.pullO 1 x + (A.snd A).alg.hom.pullO 1 x := by
  let σ := Sp.map (algebraMap R (FractionRing R))
  let B := A.baseChange σ
  let c := A.cart σ
  have push (f : B.prod B ⟶ B) (g : A.prod A ⟶ A) (h : (c.prod c).Comm c f g) :
      (c.prod c).alg.hom.pullO 1 (g.alg.hom.pullO 1 x) =
        f.alg.hom.pullO 1 (c.alg.hom.pullO 1 x) := by
    rw [← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply (f.alg.hom.pullO 1),
        ← Scheme.Hom.pullO_comp, ← Scheme.Hom.pullO_comp]
    congr 2
    exact Eq.symm h
  apply (a.prod a).inj (c.prod c)
  rw [map_add,push _ _ (c.comm_fst c),push _ _ (c.comm_snd c),
      push _ _ (c.comm_id.copair c.comm_id)]
  exact (a.baseChange σ).table.primitive _

lemma nonempty_uve (free : FFree R) : Nonempty A.UVE := by
  let := A.alg.π.osc
  have := a.good_one.finite
  have := a.good_one.flat
  have := free (A.alg.X.OH 1)
  let b := Module.finBasis R (A.alg.X.OH 1)
  exact UVBase.Criteria.outcome {
    abVar := a
    n := Module.finrank R (A.alg.X.OH 1)
    dim := fun x => by
      let σ := algebraMap R (FractionRing R)
      let B := A.baseChange (Sp.map σ)
      let := B.alg.π.osc
      rw [← a.h_fiber σ x]
      exact (Module.finrank_eq_card_basis ((a.good_one.bc (A.cart _).alg.pb).basis b)).trans
        (Fintype.card_fin _)
    rigid := a.rigid
    prim := a.primitive
    v := b
    basis := fun e => by
      let := e.q.osc
      have h := a.good_one.bc e.pb
      simp_rw [← h.basis_apply, ← Module.Basis.equivFun_symm_apply]
      exact (h.basis b).equivFun.symm.bijective
  }

end AbVar
end OAI.NumberTheory.Transcendence.AGp
