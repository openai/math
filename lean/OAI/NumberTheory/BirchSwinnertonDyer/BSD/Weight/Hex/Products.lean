module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Hex.Tuning
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ProductTopology
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.BettiPair
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.QPFinite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.FiniteType.FiniteCoeffs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Kunneth

/-!
# Products

Sound of a product includes products of sounds (Künneth).
Some finiteness facts for later.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry Filter Function
open BSD.Plate
open BSD.Common hiding Test
open scoped Analytic

namespace BSD.Weight.Hex

open Spread Sing

variable {A : Type} [CommRing A]
  {ℓ : ℕ} [Fact ℓ.Prime]

open TensorProduct

section

variable (X Y : QP A) (u : X ⟶ Y) (b : A →+* ℂ) (L : Type) [Field L]

lemma b_finite : Module.Finite L (X.B b L) :=
  (X.finiteType_pt b).finite L L

private lemma outer_inj :
    Injective (lift (bOuter_bilinear (X.space.pt b) (Y.space.pt b) L).map) :=
  ((Y.finiteType_pt b).kunneth _ L).bijective_tensor.injective

lemma relB_finite : Module.Finite L (u.relB b L) := by
  have := b_finite X b L; have := b_finite Y b L
  exact Module.Finite.of_exact (f := (bRelIn_linear (u.cont b) L L).map)
    (fun x => Subtype.ext_iff.trans ((rel_les _ L).left x))
    (bRelOut_linear (u.cont b) L L).map.surjective_rangeRestrict

private lemma inj {V W : Type} [TopologicalSpace V] [TopologicalSpace W] (e : V ≃ₜ W) :
    Injective (bPull e.continuous L) := by
  apply LeftInverse.injective (g := bPull e.symm.continuous L)
  intro x
  rw [bPull_bPull, bPull_congr (e.continuous.comp e.symm.continuous) continuous_id L
    (fun x => e.apply_symm_apply x), bPull_id, DG.id_apply]

private lemma exists_tensor :
    ∃ p : X.B b L ⊗[L] Y.B b L →ₗ[L] (X.prod Y).B b L, Injective p ∧
      ∀ x y, p (x ⊗ₜ y) = bCup _ L ((X.prodFst Y).B b L x) ((X.prodSnd Y).B b L y) := by
  let e := Sch.prodHomeo X.space Y.space b
  refine ⟨(bPull_linear e.continuous L L).map ∘ₗ lift (bOuter_bilinear _ _ L).map,
    (inj L e).comp (outer_inj X Y b L), fun x y => ?_⟩
  rw [LinearMap.comp_apply, lift.tmul]
  exact bPull_bOuter e.continuous x y

end

variable {X Y : QP A} {t : Test A} [Algebra ℚ_[ℓ] ℂ] {i j : ℤ} {z w : ℂ}

lemma Sound.prod (h : Sound ℓ X t i z) (h' : Sound ℓ Y t j w) :
    Sound ℓ (X.prod Y) t (i+j) (z*w) := by
  obtain ⟨p,ip,hp⟩ := exists_tensor (X.bc t.gen) (Y.bc t.gen) cx ℚ_[ℓ]
  apply Note.combine h h' p ip
  · intro x y dx dy; rw [hp]
    exact (bCup _ _).deg (DG.Hom.deg₀ _ dx) (DG.Hom.deg₀ _ dy)
  · intro x y; rw [hp, hp]
    refine (act_bCup _ _ _ _ _).trans ?_
    exact congrArg₂ (bCup _ _ · ·)
      (act_B _ _ (t.symm_over (X.prodFst Y)) x) (act_B _ _ (t.symm_over (X.prodSnd Y)) y)

abbrev Panel (X : QP A) (r : ℕ) := QP.pi (fun _ : Fin r ↦ X)

def panelSucc (X : QP A) (r : ℕ) : Panel X (r+1) ≅ X.prod (Panel X r) :=
  let e : Option (Fin r) ≃ Fin (r+1) := Fintype.equivOfCardEq (by simp)
  QP.isoMk (GeoOps.piReindex (fun _ => X.space) e ≪≫ GeoOps.piOption _)

lemma Sound.panel (h : Sound ℓ X t i z) {r : ℕ} (hr : 0 < r) :
    Sound ℓ (Panel X r) t (i*r) (z^r) := by
  induction r,hr using Nat.le_induction with
  | base =>
    rw [pow_one, Nat.cast_one, mul_one]
    refine h.pull (QP.piπ _ 0) (fun x _ hx => ?_)
    have e := QP.Hom.B_B (cx.comp t.gen) ℚ_[ℓ]
      (QP.piLift (fun _ : Fin 1 => 𝟙 X)) (QP.piπ _ 0) x
    rw [hx, map_zero, QP.piLift_π, QP.Hom.B_id] at e
    exact e.symm
  | succ r _ ih =>
    rw [pow_succ', Nat.cast_succ, mul_add, mul_one, add_comm (i * _)]
    let e := panelSucc X r
    exact (h.prod ih).pull e.hom (fun _ _ hx =>
      (e.hom.B_bijective _ _).injective (hx.trans (map_zero _).symm))

end BSD.Weight.Hex

end OAI.NumberTheory.BirchSwinnertonDyer
