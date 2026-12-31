module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.BAPI
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.RingSpec
import OAI.NumberTheory.Langlands.AG.Affine

/-! # Finite probe fibers -/

@[expose] public section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory Function Site NumberTheory.Langlands.AG Space

variable {X Y : Spc} {f : X ⟶ Y}

lemma finite_sections (K : Type) [Field K] {g : X ⟶ spec K} (h : FiniteMap g) :
    Finite {s // s ≫ g = 𝟙 _} := by
  obtain ⟨R, _, ⟨i⟩⟩ := spec.aff (h.affine.isAffine (.spec _))
  let r := ringOfSpec (i.hom ≫ g)
  let := r.toAlgebra
  have : Module.Finite K R := by
    change r.Finite
    change (ofRingMap (A := aff K) (B := aff R) r).hom.toRingHom.Finite
    rw [← finiteMap_spec, ← sp_eq_ofRingMap, sp_ringOfSpec]
    exact FiniteMap.comp (.of_isIso _) h
  let e (s : {s // s ≫ g = 𝟙 _}) : R →ₐ[K] K :=
    { ringOfSpec (s.val ≫ i.inv) with
      commutes' := DFunLike.congr_fun (show (ringOfSpec (s.val ≫ i.inv)).comp r =
          RingHom.id K by
        rw [← ringOfSpec_comp, Category.assoc, i.inv_hom_id_assoc, s.property, ringOfSpec_id]) }
  apply Finite.of_injective e
  intro s t eq
  have := congrArg (fun p : R →ₐ[K] K => sp p.toRingHom) eq
  change sp (ringOfSpec _) = sp (ringOfSpec _) at this
  rw [sp_ringOfSpec, sp_ringOfSpec, cancel_mono] at this
  exact Subtype.ext this

lemma finite_lifts (K : Type) [Field K] (h : FiniteMap f) (y : spec K ⟶ Y) :
    Finite {x // x ≫ f = y} := by
  have := finite_sections K (h.pb_snd y)
  let e (x : {x // x ≫ f = y}) : {s // s ≫ pb.snd f y = 𝟙 _} :=
    ⟨pb.lift x.val _ x.property, pb.lift_snd ..⟩
  refine Finite.of_injective e (fun x y' eq => ?_)
  have := congrArg (fun s => s.val ≫ pb.fst f y) eq
  exact Subtype.ext (by simpa only [e, pb.lift_fst] using this)

namespace Site.Pt

variable {S : Site}

abbrev Lifts (q : S.Pt Y) (f : X ⟶ Y) := {p : S.Pt X // p.map f = q}

def fromLift (q : S.Pt Y) (f : X ⟶ Y) (x : {x // x ≫ f = q.x}) : q.Lifts f :=
  ⟨⟨q.probe, x.val⟩, congrArg (mk q.probe) x.property⟩

lemma bijective_fromLift (q : S.Pt Y) (f : X ⟶ Y) :
    Bijective (fromLift q f) := by
  constructor
  · intro x y e
    exact Subtype.ext (eq_of_heq (mk.inj (congrArg Subtype.val e)).2)
  · rintro ⟨p, rfl⟩
    exact ⟨⟨p.x, rfl⟩, rfl⟩

lemma finite_Lifts (q : etale.Pt Y) (h : FiniteMap f) : Finite (q.Lifts f) :=
  letI := finite_lifts q.F h q.x
  Finite.of_surjective _ (q.bijective_fromLift f).2

end Site.Pt

noncomputable def Sh.reviews {S : Site} (A : Sh S X) (f : X ⟶ Y) (q : S.Pt Y) :
    (A.image f 0).pt q →+ ∀ p : q.Lifts f, A.pt p.1 :=
  AddMonoidHom.pi fun p => A.reviewAt f p.1 p.2

namespace IntegralBC

variable [IntegralBC] [IsScheme Y]

lemma reviews_injective (h : IntegralMap f) (A : Sh etale X) (q) :
    Injective (A.reviews f q) :=
  fun _ _ e => detect h A fun p hp => congrFun e ⟨p, hp⟩

lemma reviews_bijective (h : IntegralMap f) (A : Sh etale X) (q : etale.Pt Y)
    [Finite (q.Lifts f)] :
    Bijective (A.reviews f q) :=
  ⟨reviews_injective h A q, interpolate h A _ Subtype.val_injective Subtype.property⟩

lemma reviews_finite (h : FiniteMap f) (A : Sh etale X) (q : etale.Pt Y) :
    Bijective (A.reviews f q) :=
  letI := q.finite_Lifts h
  reviews_bijective h.integralMap A q

end IntegralBC

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
