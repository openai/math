module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.AlongDia
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Betti
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Artin.TopLift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Artin.Spread
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Artin.Geometry
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Lifting over arithmetic families

Turn the topological lifting into an arithmetic lifting. Start at
an Artin neighborhood after base extension to an algebraic closure.
Use RET over that closure. Descend a neighborhood to a finite extension.
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Artin

open Common Sch Sing CategoryTheory
open scoped Analytic

variable {R : Type} [CommRing R]
  {M : Type} [AddCommGroup M] {D : Dia (QP R)}
  {r : R →+* ℂ}
  {B C : Type} [TopologicalSpace B] [TopologicalSpace C]

private def Lifts (x : (D.pt r).B M) (τ : Param R C) (c : C) : Prop :=
  ∃ h y, (D.ptIncl' τ c (r := r) h).B M y = x

private lemma Lifts.pull {x : (D.pt r).B M} {τ : Param R C} {c : C}
    (h : Lifts x τ c) (σ : Param R B) (g : B → C) (hg : Continuous g)
    (eq : ∀ t, σ t = τ (g t)) (b : B) (e : g b = c) :
    Lifts x σ b := by
  subst c
  obtain ⟨h,y,rfl⟩ := h
  refine ⟨h.trans (eq b).symm,(D.mapTotal g (.id ℂ) eq hg continuous_id).B M y,?_⟩
  unfold Dia.Hom.B
  rw [← DG.Hom.composeRight_apply,← Dia.Hom.ev_post,
    D.ptIncl'_mapTotal _ _ _ _ _ _ _ rfl rfl _ h,D.ptMap_id]
  simp

variable {k K : Type} [Field k] [CharZero k]
  {a : k →+* R}

/-- It suffices to prove a property of a fiber class when the class
is the restriction from the total diagram over an étale neighborhood. -/
theorem lift_induction [Field K] [Algebra k K] [Algebra.IsAlgebraic k K]
    [IsAlgClosed K] (ha : a.Smooth)
    (hw : D.Woven) (fin : ∀ i r, Finite (Betti ((D.X i).pt r) M))
    (P : ∀ r, (D.pt r).B M → Prop)
    (total : ∀ (F : IntermediateField k K) [FiniteDimensional k F]
        (S : Type) [CommRing S] (i : R →+* S) (_ : i.Etale)
        (a' : F →+* S) (ha' : a'.Smooth)
        (t : S →+* ℂ) (y),
      P (t.comp i) ((((D.bc i).restrictIncl a' ha').pt t).B M y))
    (x : (D.pt r).B M) :
    P r x := by
  let := (r.comp a).toAlgebra
  let emb : K →ₐ[k] ℂ := IsAlgClosed.lift
  let σ := emb.toRingHom
  let X := (QP.spec a ha).bc (algebraMap k K)
  let p : X.space.pt σ := ⟨r,(RingHom.ext emb.commutes).symm⟩
  obtain ⟨V,j,hj,⟨b,eb⟩,_,er⟩ := neighborhood X σ p
  let τ := (Param.spec a (σ.comp (algebraMap k K))).pull _ (j.hom.continuous_app σ)
  obtain ⟨C,_,q,hq,c,hc,z,_,hz⟩ := topLift hw fin er τ b (congrArg (·.val) eb.symm) x
  have lift : Lifts x (τ.pull q hq.continuous) c := ⟨hc,z,hz⟩
  obtain ⟨Y,u,e,hu,he⟩ := realize V σ hq
  have := et hu hj
  obtain ⟨F,_,S,_,a',i,g,ha',hi,hg,⟨b',eb'⟩,w⟩ :=
    refine_neighborhood ha (u ≫ j).hom σ (e.symm c)
  have L := lift.pull ((Param.spec a' _).pre i) (e ∘ g) (e.continuous.comp hg)
    (fun t => ((congrArg τ (congrFun he (g t))).trans (w t)).symm)
    b' ((congrArg e eb').trans (e.apply_symm_apply _))
  suffices ∀ (σ' : F →+* ℂ) (t : (spec a').pt σ') (s : R →+* ℂ) (x' : (D.pt s).B M),
      Lifts x' ((Param.spec a' σ').pre i) t → P s x' from this _ b' _ x L
  rintro _ ⟨t,rfl⟩ _ _ ⟨rfl,y,rfl⟩
  rw [Dia.ptIncl'_rfl]
  exact total F S i hi a' ha' t y

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Artin
