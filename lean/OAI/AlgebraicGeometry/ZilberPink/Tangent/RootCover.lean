module

public import OAI.AlgebraicGeometry.ZilberPink.Tangent.RootLift
import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative.Cost.Duality
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
Healing after root base change. Based on MarkedSystems.Puiseux.Root,
Purity, MildProof. Includes direct adaptations.
-/

noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Tangent

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open scoped LaurentSeries TensorProduct

variable {A L : Type} [CommRing A] [CommRing L]

variable {F : Type} [CommRing F] [Algebra L F]

open Puiseux LaurentSeries

local instance : Algebra ℂ (LaurentSeries ℂ) := HahnSeries.instAlgebra

lemma splits [Module.Finite L F] (s s' : L →+* ℂ⸨X⸩) (e : ℕ+)
    (he : spin s F wheel ^ (e:ℕ) = 1)
    (hs : s' = (expand e).toRingHom.comp s) (p : formalFiber s' F) :
    ∃ u : Sol s' F, ∀ a, p a = Series.send 1 (u a) := by
  obtain ⟨d,f,rep⟩ := exists_rep p
  have b := (Rep_branch f).mp ⟨p,rep⟩
  obtain ⟨q,r⟩ := (Rep_branch (e := e*d) (base := s) f).mpr (fun a => by
    rw [b,hs,mul_comm,expand_mul]
    rfl)
  obtain ⟨g,rg⟩ := (spin_pow_fixed generator_wheel e q).mp (by rw [map_pow,he]; rfl)
  refine ⟨⟨g,fun a => ?_⟩,fun a => ?_⟩
  · rw [(Rep_branch g).mp ⟨q,rg⟩ a,hs]; rfl
  · have : f a = expand d (g a) := (Series.send (e*d)).injective (by
      rw [r a,Series.send_expand,rg])
    rw [← rep a,this,Series.send_base]
    rfl

lemma splits_pull {B : Type} [CommRing B] [Algebra L B] (s : B →+* ℂ⸨X⸩)
    (h : ∀ p : formalFiber (s.comp (algebraMap L B)) F,
      ∃ u : Sol (s.comp (algebraMap L B)) F, ∀ a, p a = Series.send 1 (u a))
    (p : formalFiber s (B ⊗[L] F)) :
    ∃ u : Sol s (B ⊗[L] F), ∀ a, p a = Series.send 1 (u a) := by
  obtain ⟨u,hu⟩ := h (Sol.tensorEquiv p)
  obtain ⟨v,rfl⟩ := (Sol.tensorEquiv (σ := s)).surjective u
  have eq : p = v.map (Series.send 1) :=
    Sol.tensorEquiv.injective (Sol.ext hu)
  exact ⟨v, fun a => by rw [eq]; rfl⟩

variable (F)

@[expose] public def Healed (A : Type) [CommRing A]
    {B : Type} [CommRing B] [Algebra A B] (f : L →+* B) : Prop :=
  letI := f.toAlgebra
  let C := integralClosure A (B ⊗[L] F)
  Module.Finite A C ∧ Algebra.Etale A C ∧ Algebra.IsPushout A B C (B ⊗[L] F)

variable [Algebra A L] [Module.Finite L F]

lemma kills (D : Sweep A L) [Finite D.Idx] :
    ∃ e : ℕ+, ∀ x, spin (D.mer x) F wheel ^ (e:ℕ) = 1 := by
  have : ∀ x, Finite (formalFiber (D.mer x) F) :=
    fun _ => OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative.Cost.finite_sol _
  let w x := spin (D.mer x) F wheel
  exact ⟨⟨orderOf w,orderOf_pos w⟩,fun x => congrFun (pow_orderOf_eq_one w) x⟩

/-- Root healing for one affine finite étale cover. -/
public lemma heal_root [Algebra.Etale L F] [Algebra ℚ A] {t : A}
    (h : Clear t) [IsLocalization.Away t L] :
    ∃ e : ℕ+, ∀ {B : Type} [CommRing B] [Algebra (Root t e) B] [IsLocalization.Away (Root.u t e) B]
      (f : L →+* B),
      (∀ a, f (algebraMap A L a) = algebraMap _ B (Root.base t e a)) → Healed F (Root t e) f := by
  obtain ⟨D,rfl,hD⟩ := Sweep.exists_finite (L := L) h inferInstance
  obtain ⟨e,he⟩ := kills F D
  refine ⟨e, ?_⟩
  intro B _ _ _ f hf
  have := (Root.clear D.w e h).smooth
  obtain ⟨P,hP⟩ := D.round_exists e B f hf
  let := f.toAlgebra
  apply P.heal
  intro x
  obtain ⟨y,hy⟩ := hP x
  exact splits_pull _ (splits _ _ e (he y) hy)

end OAI.AlgebraicGeometry.ZilberPink.Tangent
