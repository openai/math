module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Plus
import Mathlib.RingTheory.Ideal.GoingUp

/-!
# Lifting to integral extensions
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon

open Function

variable {A B L : Type} [CommRing A] [CommRing B] [Algebra A B] [Algebra.IsIntegral A B]

theorem lift_ac_over [Field L] [IsAlgClosed L]
    (u : A →+* L) (I : Ideal B)
    (h : I.comap (algebraMap A B) ≤ RingHom.ker u) :
    ∃ v : B →+* L, I ≤ RingHom.ker v ∧ v.comp (algebraMap A B) = u := by
  let p := RingHom.ker u
  have : p.IsPrime := RingHom.ker_isPrime u
  obtain ⟨q, iq, qp, qp'⟩ := Ideal.exists_ideal_over_prime_of_isIntegral p I h
  have : q.LiesOver p := ⟨qp'.symm⟩
  let : Algebra (A ⧸ p) L := u.kerLift.toAlgebra
  have : FaithfulSMul (A ⧸ p) L :=
    (faithfulSMul_iff_algebraMap_injective ..).mpr u.kerLift_injective
  let j : B ⧸ q →ₐ[A ⧸ p] L := IsAlgClosed.lift
  refine ⟨j.toRingHom.comp (Ideal.Quotient.mk _), fun b hb => ?_, RingHom.ext fun a => ?_⟩
  · change j _ = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (iq hb), map_zero]
  · exact j.commutes (Ideal.Quotient.mk p a)

theorem lift_ac [Field L] [IsAlgClosed L] (h : Injective (algebraMap A B)) (u : A →+* L) :
    ∃ v : B →+* L, v.comp (algebraMap A B) = u := by
  obtain ⟨v, -, e⟩ := lift_ac_over (B := B) u ⊥ fun _ hz => by
    have := h (Eq.trans hz (map_zero _).symm)
    rw [this]
    exact Ideal.zero_mem _
  exact ⟨v, e⟩

theorem through_ring {B S T : Type} [CommRing B] [CommRing S] [CommRing T]
    (v : B →+* T) (i : S →+* T) (hi : Injective i) (h : ∀ b, ∃ x, i x = v b) :
    ∃ w : B →+* S, i.comp w = v := by
  choose f e using h
  exact ⟨{
    toFun := f
    map_one' := hi (by simp [e])
    map_mul' a b := hi (by simp [e])
    map_zero' := hi (by simp [e])
    map_add' a b := hi (by simp [e])
  }, RingHom.ext e⟩

open Polynomial in
theorem lift_absolute {S : Type} [CommRing S] [IsDomain S]
    (hs : ∀ p : Polynomial S, p.Monic → p.Splits)
    (h : Injective (algebraMap A B)) (u : A →+* S) :
    ∃ v : B →+* S, v.comp (algebraMap A B) = u := by
  let T := AlgebraicClosure (FractionRing S)
  have hi := Plus.ac_injective S (FractionRing S)
  obtain ⟨v, e⟩ := lift_ac h ((algebraMap S T).comp u)
  have : ∀ b, ∃ x, algebraMap S T x = v b := by
    intro b
    obtain ⟨p, m, hp⟩ := IsIntegral.map_of_comp_eq u v e.symm (Algebra.IsIntegral.isIntegral b)
    have : v b ∈ (p.map (algebraMap S T)).roots :=
      (mem_roots (m.map _).ne_zero).mpr (by rw [IsRoot, eval_map]; exact hp)
    rw [(hs p m).roots_map_of_injective hi] at this
    obtain ⟨x, -, e⟩ := Multiset.mem_map.mp this
    exact ⟨x, e⟩
  obtain ⟨w, rfl⟩ := through_ring v _ hi this
  exact ⟨w, RingHom.ext fun a => hi (DFunLike.congr_fun e a)⟩

theorem Plus.lift (K : Type) [Field K] [Algebra A K] [IsFractionRing A K]
    [Field L] [IsAlgClosed L] (u : A →+* L) :
    ∃ v : Plus A K →+* L, v.comp (algebraMap A _) = u :=
  lift_ac (Plus.injective ..) u

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon
