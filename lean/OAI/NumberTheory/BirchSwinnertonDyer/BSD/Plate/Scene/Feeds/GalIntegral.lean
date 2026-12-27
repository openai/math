module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.Pour
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.ToScene
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.EtaleGal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cycl

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Brim
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.Wet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Exact

/-!
# Integral and finite Galois compatibility from the field case
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open Sing CategoryTheory AlgebraicGeometry
open scoped Common.Analytic

variable {k : Type} [Field k]
variable {X E : QP k} {f : X ⟶ E} {t : ℕ}

variable {Ω : Type} [Field Ω] [IsAlgClosed Ω]
  {r : k →+* Ω} {σ τ : Ω →+* ℂ}
  {e : E.space.pt (σ.comp r)} {e' : E.space.pt (τ.comp r)}

namespace Scene.Feeds
variable (h : (X.scene (σ.comp r)).Feeds (E.scene (σ.comp r)) t e (f.pt (σ.comp r)))
  (h' : (X.scene (τ.comp r)).Feeds (E.scene (τ.comp r)) t e' (f.pt (τ.comp r)))

private def g (X : QP k) (r : k →+* Ω) (σ τ : Ω →+* ℂ) (A : Type) [CommRing A] [GalTag A] :
    (Betti (X.space.pt (σ.comp r)) A).Hom (Betti (X.space.pt (τ.comp r)) A) :=
  (Dia.of X).gal A r σ τ

variable {A B : Type} [CommRing A] [CommRing B]

private def δ [GalTag A] (x : Betti (X.space.pt (σ.comp r)) A) :
    Betti (E.space.pt (τ.comp r)) A :=
  g E r σ τ A (h.pour A x) -
    (cycl A (swapGal σ τ)).val ^ t • h'.pour A (g X r σ τ A x)

private lemma deg_δ [GalTag A] (x : Betti (X.space.pt (σ.comp r)) A) :
    (Betti _ _).Deg 1 (δ h h' x) :=
  ((g ..).deg₀ (h.deg_pour x)).sub ((h'.deg_pour _).smul _)

private lemma δ_part [GalTag A] (x : Betti (X.space.pt (σ.comp r)) A) :
    δ h h' ((Betti _ _).part (2*t+1) x) = δ h h' x := by
  unfold δ
  rw [pour_part, ← DG.Hom.part_apply₀, pour_part]

private lemma δ_coeff [GalTag A] [GalTag B] (q : A →+ B)
    (G : ∀ (Y : QP k) x, bCoeff _ q (g Y r σ τ A x) =
      g Y r σ τ B (bCoeff _ q x))
    (H : ∀ x : Betti (E.space.pt (τ.comp r)) A,
      bCoeff _ q ((cycl A (swapGal σ τ)).val ^ t • x) =
      (cycl B (swapGal σ τ)).val ^ t • bCoeff _ q x)
    (x : Betti (X.space.pt (σ.comp r)) A) :
    bCoeff _ q (δ h h' x) = δ h h' (bCoeff _ q x) := by
  unfold δ
  rw [map_sub, G,H, ← pour_bCoeff, ← pour_bCoeff, G]


private lemma bCoeff_of {U V : Type} [AddCommGroup U] [AddCommGroup V]
    (X : QP k) (s : k →+* ℂ) (q : U →+ V) :
    bCoeff (X.space.pt s) q = ((Dia.of X).pt s).coeff q :=
  (Dia.coeff_of (X.pt s) q).symm

private lemma δ_ring [GalTag A] [GalTag B] (q : A →+* B)
    (x : Betti (X.space.pt (σ.comp r)) A) :
    bCoeff _ q.toAddMonoidHom (δ h h' x) = δ h h' (bCoeff _ q.toAddMonoidHom x) := by
  refine δ_coeff h h' q.toAddMonoidHom (fun Y => by
    rw [bCoeff_of, bCoeff_of]; exact (Dia.of Y).extB_gal r σ τ q) (fun a => ?_) x
  rw [bCoeff_semilinear _ q.toAddMonoidHom q (fun _ _ => map_mul q _ _), map_pow, map_cycl]

private lemma δ_finite [Finite A] [Finite B] (q : A →+ B)
    (x : Betti (X.space.pt (σ.comp r)) A) :
    bCoeff _ q (δ h h' x) = δ h h' (bCoeff _ q x) := by
  refine δ_coeff h h' q (fun Y => by
    rw [bCoeff_of, bCoeff_of]; exact (Dia.of Y).coeff_gal r σ τ q) (fun a => ?_) x
  let n := ringChar A * ringChar B
  have := neZero_ringChar A
  have := neZero_ringChar B
  have : NeZero n := by unfold n; infer_instance
  let i : ZMod n →+* A := ZMod.castHom (dvd_mul_right _ _) A
  let j : ZMod n →+* B := ZMod.castHom (dvd_mul_left _ _) B
  rw [← map_cycl i, ← map_cycl j, ← map_pow, ← map_pow]
  obtain ⟨k,hk⟩ := ZMod.intCast_surjective ((cycl (ZMod n) (swapGal σ τ)).val ^ t)
  rw [← hk,map_intCast,map_intCast,Int.cast_smul_eq_zsmul,Int.cast_smul_eq_zsmul,map_zsmul]

variable {p : ℕ} [Fact p.Prime]

private lemma lift_penultimate (X : QP k) (s : k →+* ℂ)
    (d : ∀ y, (X.scene s).cdim y = t+1) {n : ℕ} {x}
    (hx : (Betti (X.space.pt s) (ZMod (p^n))).Deg (2*t+1) x) :
    ∃ y, bCoeff _ (PadicInt.toZModPow n).toAddMonoidHom y = x := by
  obtain ⟨a,ha,e⟩ := compatible_lift_of_inj (by
    intro _ _ _ hi _ deg
    exact bCoeff_top_inj d ZMod.intCast_surjective hi (deg.cast (by omega))) hx
  simp only [bCoeff_of] at e ⊢
  obtain ⟨y,hy⟩ := ((Et.ft (Dia.of X) s).adic p).red_lift a e
  exact ⟨y,(hy n).trans ha⟩

private lemma δ_int
    (H : ∀ x : Betti (X.space.pt (σ.comp r)) ℚ_[p], δ h h' x = 0)
    (x : Betti (X.space.pt (σ.comp r)) ℤ_[p]) : δ h h' x = 0 := by
  let q : ℤ_[p] →+* ℚ_[p] := PadicInt.Coe.ringHom
  have i := bCoeff_one_injective (E.space.pt (τ.comp r)) q.toAddMonoidHom
    (fun _ _ e => Subtype.ext e)
  have e : bCoeff _ q.toAddMonoidHom (δ h h' x) = 0 := by rw [δ_ring,H]
  have eq := i (a₁ := ⟨_,deg_δ h h' x⟩) (a₂ := 0) (by rw [map_zero]; exact Subtype.ext e)
  exact congrArg Subtype.val eq

private lemma δ_all
    (H : ∀ p : ℕ, [Fact p.Prime] →
      ∀ x : Betti (X.space.pt (σ.comp r)) ℚ_[p], δ h h' x = 0)
    [tag : GalTag A] (x : Betti (X.space.pt (σ.comp r)) A) : δ h h' x = 0 := by
  cases tag with
  | q p => exact H p x
  | z p => exact δ_int h h' (H p) x
  | fin =>
    refine bCoeff_joint_primePow _ _ (fun p _ n q => ?_)
    rw [map_zero, δ_finite, ← δ_part]
    obtain ⟨y,e⟩ := lift_penultimate X (σ.comp r) h.source
      (n := n) (DG.deg_part _ _ (bCoeff _ q x))
    rw [← e, ← δ_ring, δ_int h h' (H p), map_zero]

/-- Galois compatibility at these embeddings. -/
@[expose] def GalPour
    (h : (X.scene (σ.comp r)).Feeds (E.scene (σ.comp r)) t e (f.pt (σ.comp r)))
    (h' : (X.scene (τ.comp r)).Feeds (E.scene (τ.comp r)) t e' (f.pt (τ.comp r)))
    (A : Type) [CommRing A] [GalTag A] : Prop :=
  ∀ x : Betti (X.space.pt (σ.comp r)) A,
    (Dia.of E).gal A r σ τ (h.pour A x) =
      (cycl A (swapGal σ τ)).val ^ t • h'.pour A ((Dia.of X).gal A r σ τ x)

theorem galPour_of_padic (H : ∀ p : ℕ, [Fact p.Prime] → GalPour h h' ℚ_[p])
    [GalTag A] : GalPour h h' A :=
  fun x => sub_eq_zero.mp (δ_all h h' (fun p _ x => sub_eq_zero.mpr (H p x)) x)

end Scene.Feeds
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
