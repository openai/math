module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.Height.PuncturedPlane
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.TorsorFibers
import all OAI.AlgebraicGeometry.ZilberPink.Tangent.RootCover
import Mathlib.Data.Finsupp.Encodable

/-!
Healing torsors on a punctured plane.
Builds on Tangent.Heal, MarkedSystems.Puiseux.MildAll including adaptations;
cf. PuiseuxBounds.Room.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Transport.Port

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Tangent
open scoped TensorProduct

variable {E : IntermediateField ℚ ℂ} {P : Plane E}
  (p : Port P) (d : ℕ+) {G : Type} [Group G] (F : Torsor P.A G)

@[expose] public section

abbrev T := p.O d ⊗[P.A] F

structure Cap where
  J : Type
  [ring : CommRing J]
  [alg : Algebra (p.B d) J]
  [fin : Module.Finite (p.B d) J]
  [et : Algebra.Etale (p.B d) J]
  [map : Algebra J (p.T d F)]
  [tow : IsScalarTower (p.B d) J (p.T d F)]
  [away : IsLocalization.Away (algebraMap (p.B d) J (p.key d)) (p.T d F)]

attribute [instance] Cap.ring Cap.alg Cap.fin Cap.et Cap.map Cap.tow Cap.away

end

variable [FiniteDimensional ℚ E]

public lemma plainCountable {ι : Type} [Finite ι] (Q : Plain E ι) : Countable Q.A := by
  -- adapt CompositeHeights.Hold/countable_cage
  obtain ⟨σ, _, _, surj⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial'.mp
    (Algebra.FiniteType.trans (S := Q.H.E) inferInstance inferInstance : Algebra.FiniteType ℚ Q.H.A)
  have : Countable (MvPolynomial σ ℚ) := AddMonoidAlgebra.coeffEquiv.injective.countable
  exact surj.countable

attribute [local instance] plainCountable

open Puiseux
open scoped LaurentSeries

lemma kills (b : P.A →+* ℂ⸨X⸩) (he : Nat.card G ∣ d.val) :
    spin b F wheel ^ (d:ℕ) = 1 := by
  rw [← map_pow]
  refine Equiv.ext fun x => ?_
  obtain ⟨g,hg⟩ := (F.unique_pushSol _ x (spin b F wheel x)).exists
  have comm (g r) : spin b F r (F.pushSol g x) = F.pushSol g (spin b F r x) :=
    Sol.ext fun _ => rfl
  have eq (n : ℕ) : F.pushSol (g ^ n) x = spin b F (wheel ^ n) x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,pow_succ',map_mul,Equiv.Perm.mul_apply,F.pushSol_mul,← ih,comm,hg]
  obtain ⟨n,hn⟩ := he
  rw [← eq,hn,pow_mul,pow_card_eq_one',one_pow,F.pushSol_one]
  rfl

lemma healed_aux {A : Type} [CommRing A] [Algebra ℚ A] [Algebra A P.A] {t : A}
    (h : Clear t) [IsLocalization.Away t P.A] (he : Nat.card G ∣ d.val)
    {B : Type} [CommRing B] [Algebra (Root t d) B] [IsLocalization.Away (Root.u t d) B]
    (f : P.A →+* B)
    (hf : ∀ a, f (algebraMap A P.A a) = algebraMap _ B (Root.base t d a)) :
    Healed F (Root t d) f := by
  obtain ⟨D,rfl,hD⟩ := Sweep.exists_finite (L := P.A) h inferInstance
  have := (Root.clear D.w d h).smooth
  obtain ⟨W,hW⟩ := D.round_exists d B f hf
  let := f.toAlgebra
  apply W.heal
  intro x
  obtain ⟨y,hy⟩ := hW x
  exact splits_pull _ (splits _ _ d (kills d F _ he) hy)

public theorem capExists (he : p.cusp → Nat.card G ∣ d.val) :
    Nonempty (p.Cap d F) := by
  by_cases h : p.cusp
  · let := p.i.toAlgebra
    have : IsLocalization.Away p.t P.A := p.away h
    have cl : Clear p.t := by
      rw [t,p.cusp_eq h]
      exact BoundaryPair.smooth_X _
    let : Algebra (Root p.t d) (p.O d) := inferInstanceAs (Algebra (p.B d) _)
    have : IsLocalization.Away (Root.u p.t d) (p.O d) := by
      change IsLocalization.Away (p.u d) _
      rw [show p.u d = p.key d by simp [key,h]]
      exact inferInstanceAs (IsLocalization.Away (p.key d) (p.O d))
    let J := integralClosure (p.B d) (p.T d F)
    obtain ⟨fin,et,push⟩ :
        Module.Finite (p.B d) J ∧ Algebra.Etale (p.B d) J ∧
          Algebra.IsPushout (p.B d) (p.O d) J (p.T d F) :=
      healed_aux d F cl (he h) (p.α d) (p.α_i d)
    refine ⟨{ J := J, away := ?_ }⟩
    have := (Algebra.isLocalization_iff_isPushout (Submonoid.powers (p.key d)) (p.O d)).mpr
      (Algebra.IsPushout.symm push)
    simpa [Algebra.algebraMapSubmonoid] using this
  · have one : p.key d = 1 := ite_eq_right h
    have loc (R : Type) [CommRing R] : IsLocalization.Away (1 : R) R := by
      rw [IsLocalization.Away, Submonoid.powers_one]
      exact IsLocalization.self (by simp)
    have : IsLocalization.Away (1 : p.B d) (p.B d) := loc _
    have bij : Function.Bijective (p.o d) := by
      have : IsLocalization.Away (1 : p.B d) (p.O d) := one ▸ inferInstance
      exact IsLocalization.bijective (Submonoid.powers (1 : p.B d)) _ rfl

    have : Module.Finite (p.B d) (p.O d) :=
      .of_surjective (Algebra.linearMap _ _) bij.surjective
    have : Algebra.Etale (p.B d) (p.O d) :=
      RingHom.etale_algebraMap.mp (RingHom.Etale.of_bijective bij)
    refine ⟨{ J := p.T d F
              fin := .trans (p.O d) _
              et := .comp _ (p.O d) _
              away := ?_ }⟩
    rw [one,map_one]
    exact loc _

end OAI.AlgebraicGeometry.ZilberPink.Transport.Port
