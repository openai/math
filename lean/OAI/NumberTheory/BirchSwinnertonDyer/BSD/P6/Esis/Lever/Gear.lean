module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Lever.Core
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.Drops
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Lever.Movement

/-!
# Device of correspondences for a one-prime step
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Lever

open CategoryTheory Plate Common Garden Spray Polar Edge
open scoped Common.Analytic
variable {D L ℓ : ℕ} [Tall D] [Tall L] {E : EC ℚ} {φ : PoseD D E} {ψ : PoseD L E}

theorem gears (h : L = D*ℓ) (pr : ℓ.Prime) (d : D ∣ L) (e : ℓ ∣ L)
    (hψ : down d 0 ≫ φ.f = ψ.f)
    (a : ℤ) (ha : ¬ ℓ ∣ D → Eigen φ ℓ a)
    (t : ℕ) :
    Nonempty (Device d ℓ e t φ ψ a) := by
  let : Fact ℓ.Prime := ⟨pr⟩
  exact gearsProof h d e hψ a ha t

open Filter

private abbrev renumber (T : Label D) (t) :=
  TopCat.homeoOfIso ((QP.ptFunctor here).mapIso (asIso (deck T t)))
private lemma degree_deck {t} (T : Label D) :
    ((vine D t).scene here).DegreeWitness ((vine D t).scene here) ((deck T t).pt here) 1 := by
  let e := renumber T t
  rintro x
  refine ⟨x, mem_connectedComponent, ?_⟩
  change (e ⁻¹' {x}).Finite ∧ (e ⁻¹' {x}).ncard = 1 ∧ _
  rw [show e ⁻¹' {x} = {e.symm x} by ext; exact e.eq_symm_apply.symm, Set.ncard_singleton]
  refine ⟨Set.finite_singleton _, rfl, fun y _ ↦ ?_⟩
  apply Stage.LocalIso.bijective (g := e.symm)
  exact ⟨⟨Eventually.of_forall e.left_inv, Eventually.of_forall e.right_inv⟩,
    ((deck T t).hol_pt here).smooth y, ((inv (deck T t)).hol_pt here).smooth _⟩

theorem pour_deck {d : D ∣ L} (hψ : down d 0 ≫ φ.f = ψ.f)
    (g : (redLabel d).ker) {R : Type} [AddCommGroup R]
    {t} (x : (vine L t).B here R) :
    pour ψ t R ((deck g.val t).B here R x) = pour ψ t R x := by
  have eq : deck g.val t ≫ ψ.high t = ψ.high t := by
    rw [PoseD.high, ← Category.assoc, deck_foot, Category.assoc, ← hψ,
      ← Category.assoc (deck g.val 0), deck_down, show redLabel d g.val = 1 from g.prop,
      deck_one, Category.comp_id]
  have h := (ψ.feedsHigh t here).pour_bPull (ψ.feedsHigh t here)
    (renumber _ _).isProperMap ((deck _ _).hol_pt here) (degree_deck g.val)
    (fun y ↦ congrArg (fun f ↦ f.pt here y) eq) x
  rwa [one_smul] at h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Lever
