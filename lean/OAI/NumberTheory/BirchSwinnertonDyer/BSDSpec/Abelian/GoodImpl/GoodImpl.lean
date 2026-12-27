module

public import OAI.NumberTheory.BirchSwinnertonDyer.Conversion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.Good
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Model
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Proper
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Existence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Completion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalInt
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalValuation
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.PlaceIndex

/-!
# Good reduction

For the predicate in `Good` we use extension over the integers in
the completion, for some completion. Here:
* Extension is insensitive to the choice of completion
  (just base change).
* Extension is equivalent to internal good reduction:
  Néron model proper with abelian special fibre. We use that a
  proper smooth group model is already Néron in this setting.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.GoodImpl
open BSD BSD.Common AlgebraicGeometry CategoryTheory

variable {K : Type} [Field K] [NumberField K] [Places K]

section
variable {F R : Type} [Field F] [CommRing R] [IsLocalRing R] [Algebra R F]

open IsLocalRing

lemma extends_iff (A : GS F) :
    A.spec.Extends R ↔
    ∃ X : GS R, X.IsSmooth ∧ IsProper X.scheme.hom ∧ (X.bc (residue R)).IsAV ∧
      Nonempty (X.bc (algebraMap R F) ≅ A) := by
  constructor
  · rintro ⟨X,m,hg,hp,hc,η,hη⟩
    let G := X.gs ⟨m⟩
    let u := Points.homEquiv (G.bc (algebraMap R F)) A η
    have : IsIso u := (GS.isIso_iff_app _).mpr hη
    exact ⟨G, ⟨X.modelEquiv m,hg⟩,
      (Sch.prop_model_iff (@IsProper) (X.modelEquiv m) G.model).mp hp, hc.av.isAV, ⟨asIso u⟩⟩
  · rintro ⟨G,hg,hp,hc,⟨η⟩⟩
    exact ⟨G.spec, G.spec.modelEquiv.symm G.model,
      inferInstanceAs (Smooth G.scheme.hom), hp,
      AV.spec_isAV ⟨G.bc (residue R),hc⟩, (Points.homEquiv _ _).symm η.hom,
      (GS.isIso_iff_app η.hom).mp inferInstance⟩

lemma extends_bc {F' R' : Type} [Field F'] [CommRing R'] [IsLocalRing R'] [Algebra R' F']
    {A : GS F} (h : A.spec.Extends R)
    (a : F →+* F') (b : R →+* R') [IsLocalHom b]
    (e : (algebraMap R' F').comp b = a.comp (algebraMap R F)) :
    (A.bc a).spec.Extends R' := by
  obtain ⟨X,hg,hp,hc,⟨η⟩⟩ := (extends_iff _).mp h
  refine (extends_iff _).mpr ⟨X.bc b,inferInstance,
    MorphismProperty.of_isPullback (P := @IsProper) (X.space.isPullback_bc b) hp,?_,?_⟩
  · have w : (residue R').comp b = (ResidueField.map b).comp (residue R) :=
      RingHom.ext fun x => (ResidueField.map_residue b x).symm
    change (X.bc ((residue R').comp b)).IsAV
    rw [w]
    exact inferInstanceAs ((X.bc (residue R)).bc (ResidueField.map b)).IsAV
  change Nonempty (X.bc ((algebraMap R' F').comp b) ≅ A.bc a)
  rw [e]
  exact ⟨(GS.baseChange a).mapIso η⟩

end

lemma extends_iff_good {F : Type} [NontriviallyNormedField F] [LocalFld F] (A : AV F) :
    A.spec.Extends (LocalInt F) ↔ A.Good := by
  rw [extends_iff]
  constructor
  · rintro ⟨X,hg,hp,hc,⟨η⟩⟩
    let M : GroupModel (LocalInt F) A.toGS := ⟨X,η.hom⟩
    have h₁ : M.scheme.IsSmooth := hg
    have h₂ : IsProper M.scheme.scheme.hom := hp
    have h₃ : IsIso M.generic := inferInstanceAs (IsIso η.hom)
    let e : A.localNeron.scheme ≅ X :=
      A.localNeron_spec.mapIso M.isNeron_of_proper (.refl _)
    exact ⟨GS.IsAV.of_iso ((GS.baseChange _).mapIso e),
      (Sch.prop_model_iff (@IsProper) (GS.modelOfIso e X.model)
        A.localNeron.scheme.model).mp hp⟩
  intro h
  have := A.localNeron_spec.iso
  exact ⟨A.localNeron.scheme,A.localNeron_spec.smooth,h.proper,h.isAV,
    ⟨asIso A.localNeron.generic⟩⟩

lemma supplied_norm (v : FPlace K) (L : FiniteLocal (FPlace.equivPrime v)) (x : K) :
    v.abs x = ‖algebraMap K L.F x‖ := by
  exact (L.norm_algebraMap (v := v) x).symm

def standard (v : FPlace K) : FiniteLocal (FPlace.equivPrime v) :=
  ⟨v.Completion, v.p, v.dense, v.norm_le_one_iff⟩

public lemma supplied (A : AV K) (v : FPlace K)
    (L : FiniteLocal (FPlace.equivPrime v)) :
    (A.spec.over L.F).Extends (integers L.F) ↔ A.GoodAt v := by
  rw [AV.GoodAt,← extends_iff_good]
  constructor
  · intro h
    change (A.toGS.bc (algebraMap K L.F)).spec.Extends (LocalInt L.F) at h
    obtain ⟨f,hf,eq⟩ := exists_extend_norm _ L.dense (algebraMap K v.Completion) (supplied_norm v L)
    have w := extends_bc (R := LocalInt L.F) (A := A.toGS.bc (algebraMap K L.F))
      h f (LocalInt.map f hf) rfl
    change (A.toGS.bc (f.comp _)).spec.Extends _ at w
    rw [show f.comp (algebraMap K L.F) = algebraMap K _ from RingHom.ext eq] at w
    exact w
  intro h
  let : CompleteSpace L.F := FiniteDimensional.complete ℚ_[L.p] L.F
  obtain ⟨f,hf,eq⟩ := exists_extend_norm _ v.dense (algebraMap K L.F)
    (fun x => (supplied_norm v L x).symm)
  have w := extends_bc h f (LocalInt.map f hf) rfl
  change (A.toGS.bc (f.comp (algebraMap K v.Completion))).spec.Extends _ at w
  rw [show f.comp (algebraMap K _) = algebraMap K _ from RingHom.ext eq] at w
  exact w

public lemma good_spec (A : AV K) (v : FPlace K) :
    A.spec.Good (FPlace.equivPrime v) ↔ A.GoodAt v :=
  ⟨fun ⟨_,h⟩ => (supplied ..).mp h, fun h => ⟨standard v, (supplied ..).mpr h⟩⟩

lemma characteristic (v : FPlace K) (p : Nat.Primes) :
    p.val ∣ q (FPlace.equivPrime v) ↔ p = v.p := by
  rw [show q (FPlace.equivPrime v) = v.q from v.q_eq.symm, v.q_eq_p_pow]
  constructor
  · intro h; exact Subtype.ext
      ((Nat.prime_dvd_prime_iff_eq p.prop v.p.prop).mp (p.prop.dvd_of_dvd_pow h))
  · rintro rfl
    apply dvd_pow_self
    intro e
    have := v.one_lt_q
    rw [v.q_eq_p_pow,e,pow_zero] at this
    exact lt_irrefl _ this

public lemma goodOutside_spec (A : AV K) (S) :
    A.spec.GoodOutside S ↔ ∀ v : FPlace K, v.p ∉ S → A.GoodAt v := by
  rw [Points.GoodOutside, ← FPlace.equivPrime.forall_congr_right]
  simp_rw [good_spec, characteristic]
  refine forall_congr' fun v => imp_congr ?_ Iff.rfl
  exact ⟨fun h m => h _ m rfl, fun n _ m e => n (e ▸ m)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.GoodImpl
