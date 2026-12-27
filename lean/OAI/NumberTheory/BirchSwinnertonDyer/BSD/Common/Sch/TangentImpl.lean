module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.TangentChart
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.TangentEtale
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Order
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.OpenSub

/-!
# Ramification and the tangent criterion for étaleness.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Filter BSD.Common

namespace BSD.Common

namespace Sch

variable {K : Type} [Field K]
variable {X Y : Sch K}


open PowerSeries SplitSq

def tangentCoeff (R : Type) [CommRing R] : R⟦X⟧ →+* TrivSqZeroExt R R where
  toFun f := ⟨f.constantCoeff, f.coeff 1⟩
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' := by intros; ext <;> simp
  map_mul' := by
    intro f g
    ext
    · simp
    · simp [coeff_mul, Finset.Nat.antidiagonal_succ]

lemma tangentCoeff_over (R : Type) [CommRing R] :
    (tangentCoeff R).comp (algebraMap R _) = (incl R R).comp (algebraMap R R) := by
  ext x
  · exact constantCoeff_C _
  · exact coeff_succ_C ..

def tangentArc (X : Sch K) {x : X.pts K} (c : X.Arc) (hc : X.center c = x) :
    X.Tangent x :=
  ⟨X.map _ (tangentCoeff_over K) c, by
    rw [map_map]
    exact hc⟩

lemma tangentCoeff_factor (R : Type) [CommRing R] :
    let I := Ideal.span {(PowerSeries.X : R⟦X⟧)^2}
    ∃ g : TrivSqZeroExt R R →+* R⟦X⟧ ⧸ I,
      g.comp (tangentCoeff R) = Ideal.Quotient.mk I := by
  intro I
  let e (x : TrivSqZeroExt R R) := C x.fst + C x.snd * PowerSeries.X
  have he : Function.RightInverse e (tangentCoeff R) := by
    intro x
    ext
    · change constantCoeff _ = _
      simp [e]
    · change coeff 1 _ = _
      simp [e]
  have hk : RingHom.ker (tangentCoeff R) ≤ RingHom.ker (Ideal.Quotient.mk I) := by
    rintro f (hf : tangentCoeff R f = 0)
    rw [RingHom.mem_ker,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton,X_pow_dvd_iff]
    intro i hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · rw [coeff_zero_eq_constantCoeff]
      exact congrArg TrivSqZeroExt.fst hf
    · exact congrArg TrivSqZeroExt.snd hf
  exact ⟨_, (tangentCoeff R).liftOfRightInverse_comp _ he ⟨_,hk⟩⟩


lemma tangentArc_ne {x : X.pts K} (c : X.Arc) (hc : X.center c = x)
    (hr : X.RegularArc c) : X.tangentArc c hc ≠ 0 := by
  intro h
  apply hr
  rw [hc]
  let i := Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : K⟦X⟧)^2})
  obtain ⟨g, hg : _ = i⟩ := tangentCoeff_factor K
  have hj : g.comp ((incl K K).comp (algebraMap K K)) = i.comp (algebraMap K K⟦X⟧) := by
    rw [← tangentCoeff_over, ← RingHom.comp_assoc,hg]
  have he : X.map _ (tangentCoeff_over K) c =
      X.map _ (tangentCoeff_over K) (X.constArc x) := by
    calc
      _ = X.map (incl K K) rfl x := congrArg Subtype.val h
      _ = _ := (X.map_map_eq (tangentCoeff_over K) x).symm
  have := congrArg (X.map g hj) he
  rwa [map_map_eq X (hij := rfl) hg,map_map_eq X (hij := rfl) hg] at this


namespace NatHom

lemma tangent_tangentArc (f : X ⟶ Y) {x : X.pts K} (c : X.Arc) (hc : X.center c = x) :
    f.tangent x (X.tangentArc c hc) =
      Y.tangentArc (f.onPts _ c) (by rw [center_app,hc]) :=
  Subtype.ext (f.naturality _ (tangentCoeff_over K) c)

lemma injective_tangent_prod {V : Sch K} (f : X ⟶ Y) (x : X.pts K)
    (h : Function.Injective (f.tangent x))
    (v : V.pts K) (g : V.prod X ⟶ Y)
    (he : ∀ {A} [CommRing A] [Algebra K A] (y : X.pts A),
      g.onPts A (V.extend K A v, y) = f.onPts A y) :
    Function.Injective ((prodLift (V.prodFst X) g).tangent (show (V.prod X).pts K from (v,x))) := by
  rw [injective_iff_map_eq_zero]
  intro t ht
  let A := TrivSqZeroExt K K
  have hp : (t.val.1,g.onPts A t.val) =
      (V.extend K A v, Y.extend K A (g.onPts K (v,x))) := congrArg Subtype.val ht
  have hv : t.val.1 = V.extend K A v := congrArg Prod.fst hp
  have hy : g.onPts A t.val = _ := congrArg Prod.snd hp
  have eq : g.onPts K (v,x) = f.onPts K x := by simpa using he x
  let sx := (V.prodSnd X).tangent _ t
  suffices sx = 0 from Subtype.ext (Prod.ext hv (congrArg Subtype.val this))
  apply h
  rw [map_zero]
  apply Subtype.ext
  change f.onPts A t.val.2 = Y.extend K A (f.onPts K x)
  rw [← he, ← hv, ← eq]
  exact hy


variable [SmoothOfRelativeDimension 1 X.scheme.hom]
  [SmoothOfRelativeDimension 1 Y.scheme.hom]

lemma injective_tangent_of_ramification (f : X ⟶ Y) (x : X.pts K) (h : f.ramification x = 1) :
    Function.Injective (f.tangent x) := by
  obtain ⟨p⟩ := X.nonempty_param x
  let v := X.tangentArc p.arc p.center
  have hv : v ≠ 0 := tangentArc_ne _ _ p.regular
  have hw : f.tangent x v ≠ 0 := by
    rw [f.ramification_eq p] at h
    rw [tangent_tangentArc]
    exact tangentArc_ne _ _ ((arcOrder_eq_one _).mp h)
  rw [injective_iff_map_eq_zero]
  intro t
  have ht : t ∈ K ∙ v := by
    rw [(finrank_eq_one_iff_of_nonzero v hv).mp (X.finrank_tangent 1 x)]
    trivial
  obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp ht
  rw [map_smul, smul_eq_zero]
  exact fun he => (he.resolve_right hw) ▸ zero_smul _ _


lemma exists_etale_open_impl (f : X ⟶ Y) (x : X.pts K) (h : f.ramification x = 1) :
    ∃ U : X.OpenSub, U.contains x ∧ Etale (U.ι ≫ f).scheme.left :=
  (f.injective_tangent_iff 1 x).mp (f.injective_tangent_of_ramification x h)

lemma etale_of_ramification_impl [IsAlgClosed K] (f : X ⟶ Y)
    (h : ∀ x, f.ramification x = 1) : Etale f.scheme.left :=
  (f.etale_iff_injective_tangent_ac 1).mpr fun x => f.injective_tangent_of_ramification x (h x)

lemma exists_etale_prod_impl (f : X ⟶ Y) (x : X.pts K) (h : f.ramification x = 1)
    {V : Sch K} (n : ℕ) [SmoothOfRelativeDimension n V.scheme.hom]
    (v : V.pts K) (g : V.prod X ⟶ Y)
    (he : ∀ {A} [CommRing A] [Algebra K A] (y : X.pts A),
      g.onPts A (V.extend K A v, y) = f.onPts A y) :
    ∃ U : (V.prod X).OpenSub, U.contains (a := algebraMap K K) (v,x) ∧
      Etale (U.ι ≫ prodLift (V.prodFst X) g).scheme.left := by
  have := smooth_dim_prod (X := V) (Y := X) n 1
  have := smooth_dim_prod (X := V) (Y := Y) n 1
  exact (injective_tangent_iff _ (n + 1) _).mp (f.injective_tangent_prod x
    (f.injective_tangent_of_ramification x h) v g he)

end NatHom
end Sch
end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
