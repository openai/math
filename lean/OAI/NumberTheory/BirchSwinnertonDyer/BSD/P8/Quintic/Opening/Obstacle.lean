module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Opening.Letters
import OAI.NumberTheory.BirchSwinnertonDyer.QuinticComparator
import OAI.NumberTheory.BirchSwinnertonDyer.Polarization
import OAI.NumberTheory.BirchSwinnertonDyer.Cassels

/-!
# Pairing obstruction
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Opening

open Common _root_.CategoryTheory CategoryTheory BSDSpec.Quintic.Theta
open P6.Three89 (F1 R)

attribute [local instance] field

abbrev stamp := setup.visible
abbrev τ := stamp traceCode

lemma size : Nat.card A.Sha = 80 := (Fiber.exact_size c).1

lemma many : Function.Surjective stamp := (Fiber.exact_size c).2

lemma τ_ne : τ ≠ 0 := fun h =>
  (by decide : ¬(5:ℤ) ∣ 1) ((setup.visible_zero _).mp h).1

lemma multiples (z : ℤ) : z • τ = stamp (z,0) := by
  rw [τ, ←map_zsmul]
  simp [traceCode]

lemma τ_five : (5:ℤ) • τ = 0 := by
  rw [multiples]
  exact (setup.visible_zero _).mpr ⟨dvd_refl _, fun _ => by simp⟩

lemma twice (x : A.Sha) : ∃ z : ℤ, (2:ℤ) • x = z • τ := by
  obtain ⟨⟨z,w⟩,rfl⟩ := many x
  use 2*z
  rw [multiples, ←map_zsmul, ←sub_eq_zero, ←map_sub]
  exact (setup.visible_zero _).mpr (by simp [Fiber.Binary.level, ←mul_sub])

open CRep BSDSpec.Abelian

def pushZ (g : End A.toGS) (v) := g.onGalPts.Z1 (setup.z v)

lemma basis (g) (v) :
    H1.mk (pushZ g v) = (g.onSha (stamp v)).val := rfl

lemma clean (g : End A.toGS) (v) :
    BSDSpec.Quintic.Boundary b.A (push g.spec (T.z v)) ↔
      g.onSha (stamp v) = 0 :=
  (Fiber.Bridge.boundary A.toGS (pushZ g v)).trans (by
    rw [basis,Subtype.ext_iff]; rfl)

private lemma clear {Q : Type} [AddCommGroup Q] {r : Q}
    (h2 : (2:ℤ) • r = 0) (h5 : (5:ℤ) • r = 0) : r = 0 := calc
  _ = (5 - 2 * 2:ℤ) • r := (one_smul ℤ _).symm
  _ = _ := by rw [sub_smul,mul_smul,h5,h2,smul_zero,sub_zero]

private lemma perfect {y : A.Sha} (hy : (5:ℤ) • y = 0)
    (h : PA.ct τ y = 0) : y = 0 := by
  have radical (x : A.Sha) : PA.ct x y = 0 := by
    obtain ⟨z,hz⟩ := twice x
    apply clear
    · change ((2:ℤ) • PA.ct x) y = _
      rw [←map_zsmul,hz,map_zsmul, AddMonoidHom.smul_apply,h,smul_zero]
    · rw [←map_zsmul, hy,map_zero]
  obtain ⟨z,hz⟩ := PA_dual.divisible y radical 80
  rw [←hz, ←size]
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard z)

private lemma pairing (x y) : PA.ct x y = A.poincare.ct x (PA.linear.onSha y) := by
  have e := PA.linear_isAdjoint.ct_eq x y
  symm
  rwa [GS.onSha_id] at e

private lemma kill (g : End A.toGS) (hg : AV.IsPolarization (g ≫ PA.linear)) :
    g.onSha τ = 0 := by
  have h : (5:ℤ) • g.onSha τ = 0 := by rw [←map_zsmul,τ_five,map_zero]
  apply perfect h
  apply clear
  · rw [two_smul, pairing, ← AddMonoidHom.comp_apply _ _ τ, ← GS.onSha_comp]
    have e := hg.symmetric.ct_eq τ τ
    rw [Biext.ct_flip] at e
    exact eq_neg_iff_add_eq_zero.mp e
  · rw [←map_zsmul,h,map_zero]

lemma obstacle : Obstacle b PA.spec T where
  cost C := by
    refine ⟨_,PA.specPairing_ok C, ?_⟩
    have e : Sel.toSha A.toGS C (tau b T C) = τ :=
      Subtype.ext (Sel.toSha_shaCl _ C (setup.z traceCode) (T.locally C traceCode))
    change PA.ct _ _ ≠ _
    erw [e]
    exact fun h => τ_ne (perfect τ_five h)
  kills g hg := by
    obtain ⟨g,rfl⟩ := GS.spec_surjective (X:=A.toGS) (Y:=A.toGS) g
    exact (clean ..).mpr (kill g ((PA.spec_isPolarization_linear g PA.linear_isAdjoint).mp hg))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Opening
