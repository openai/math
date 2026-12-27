module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Grain
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Kummer

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Gm

/-!
# Units for slant comparison

Presenting a Kummer class by a combination of markings,
and reading its value in Betti and p-adic coefficients.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray

open Common Plate Esis Filter CategoryTheory
open scoped Analytic

section Weave

variable {k : Type} [Field k] {B : Vista k}
variable {X : QP k} {P : Canopy B X}
variable {I : Type} [Fintype I] {w : I → ℤ}
variable {n : ℕ} [NeZero n]

open Scint

/-- A product identity gives a combined Kummer representative on a canopy.
We multiply the root choices there with the same multiplicities. -/
lemma Bud.mark_product [CharZero k] {u : I → (X ⟶ QP.gm k)} {v : X ⟶ QP.gm k}
    (h : ∀ x, gmVal B.emb (B.map v x) = ∏ i, gmVal B.emb (B.map (u i) x) ^ w i)
    (s : ∀ i, Bud P n (u i)) :
    (kum B n v).Mark P (∑ i, w i • (s i).stroke) := by
  let r : Bud P n v :=
    { val := fun x ↦ ∏ i, (s i).val x ^ w i
      pow := by
        intro x
        rw [← Finset.prod_pow]
        refine Eq.trans (Finset.prod_congr rfl (fun i _ ↦ ?_)) (h (P.map x)).symm
        rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, (s i).pow]
        rfl
      eqv := by intro t x; simp [Rad.eqv, map_zpow₀]
      cont := continuous_finsetProd _ (fun i _ ↦ (s i).cont.zpow₀ _ (fun x ↦ .inl ((s i).ne x))) }
  suffices r.stroke = ∑ i, w i • (s i).stroke by rw [← this]; exact r.mark
  refine Vet.ext_V₁ _ _ r.deg (DG.deg_sum (fun i _ ↦ (s i).deg.smul _)) ?_
  intro x a b
  apply ZMod.injective_stdAddChar
  rw [r.V₁, Vet.V₁, Net.val_sum]
  change (∏ i, (s i).sap b ^ w i) / (∏ i, (s i).sap a ^ w i) = _
  rw [← Finset.prod_div_distrib, stdAddChar_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← div_zpow, ← (s i).V₁, Net.val_zsmul, AddChar.map_zsmul_eq_zpow]
  rfl

lemma Scint.kum_power [CharZero k] (B : Vista k) (n : ℕ) [NeZero n]
    (m : ℕ) (u : X ⟶ QP.gm k) :
    kum B n (u ≫ gmPower k m) = iscale m (kum B n u) := by
  obtain ⟨P, ⟨s⟩⟩ := (Bud.eventually_nonempty B n u).exists
  have h (x) : gmVal B.emb (B.map (u ≫ gmPower k m) x) =
      ∏ _ : Unit, gmVal B.emb (B.map u x) ^ (m : ℤ) := by simp; rfl
  have ha := Bud.mark_product h (fun _ ↦ s)
  rw [Fintype.sum_unique] at ha
  exact Scint.ext rfl rfl ha (s.mark.iscale _)

end Weave

open Scint Sing
variable {W : QP ℚ}

def antiwind (u : W ⟶ QP.gm ℚ) (A : Type) [CommRing A] : W.B here A :=
  -u.B here A ((QP.gmMark here).winding A)

lemma bCoeff_antiwind {A A' : Type} [CommRing A] [CommRing A']
    (u : W ⟶ QP.gm ℚ) (f : A →+* A') :
    bCoeff _ f.toAddMonoidHom (antiwind u A) = antiwind u A' := by
  rw [antiwind, map_neg, ← QP.Hom.B_bCoeff, CircleMark.bCoeff_winding, antiwind]

variable (q : Nat.Primes)

lemma print_self (a : W.B here ℤ_[q]) :
    Print W q a (fun j ↦ bCoeff _ (PadicInt.toZModPow j).toAddMonoidHom a) := by
  intro n
  filter_upwards [tintHigh n] with j hj
  refine ⟨hj, ?_⟩
  change _ = (Dia.extB _ _) ((Dia.red ((Dia.of W).pt here) q j) a)
  rw [Dia.red, Dia.red, Dia.extB_extB, GalTag.probes ((tintMap q hj).comp (PadicInt.toZModPow j))
    (PadicInt.toZModPow n)]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray
