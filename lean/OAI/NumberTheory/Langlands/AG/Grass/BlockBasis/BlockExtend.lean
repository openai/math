module

import OAI.NumberTheory.Langlands.AG.QC.Free
import OAI.NumberTheory.Langlands.AG.QC.IsIsoOf

public import OAI.NumberTheory.Langlands.AG.Grass.BlockBasis.BlockCell
public import OAI.NumberTheory.Langlands.AG.QCTest

/-! # Extending cell axes from perfect tests -/

public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.Grass
open QC

variable (p : ℕ) [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]
    [PerfectRing k p] {X : Space k} [PerfectLocal p X] {ι : Type}
    {M : QC X}

lemma BlockBasis.extend
    (b : ∀ {A : CommAlgCat.{0} k} [PerfectRing A p] (x : X A),
      Module.Basis ι A (M.obj x))
    (hb : ∀ {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p]
      (φ : A ⟶ B) (x : X A) (i : ι), M.map φ rfl (b x i) = b (X.map φ x) i) :
    ∃ e : BlockBasis M ι, ∀ (A : CommAlgCat.{0} k) [PerfectRing A p]
      (x : X A), e.val x = b x := by
  let f {A : CommAlgCat.{0} k} [PerfectRing A p] (x : X A) :
      (free X ι).obj x ≃ₗ[A] M.obj x :=
    (freeBasis ι x).equiv (b x) (Equiv.refl ι)
  have h {A : CommAlgCat.{0} k} [PerfectRing A p] (x : X A) (i : ι) :
      (f x).toLinearMap (freeBasis ι x i) = b x i := by simp [f]
  obtain ⟨g,hg⟩ := exists_perfectHom p (fun x => (f x).toLinearMap) (by
    intro A B _ _ x y φ e
    suffices (f y).toLinearMap.comp ((free X ι).mapL φ e) =
        (M.mapL φ e).comp (f x).toLinearMap from DFunLike.congr_fun this
    subst y
    refine (freeBasis ι x).ext (fun i => ?_)
    rw [LinearMap.comp_apply,LinearMap.comp_apply,h,mapL_apply,mapL_apply,hb,
        freeBasis_apply, Sec.naturality,← freeBasis_apply,h])
  have : IsIso g := isIso_of_perfect p _ fun _ _ x =>
    (show g.app x = f x from funext (hg x)) ▸ (f x).bijective
  exact ⟨⟨fun x => (freeBasis ι x).map (appEquiv (asIso g) x), by
    intro A B φ x i
    rw [Module.Basis.map_apply,Module.Basis.map_apply]
    change M.map φ rfl (g.app x _) = g.app _ _
    rw [← Hom.naturality,freeBasis_apply,Sec.naturality,freeBasis_apply]⟩,
    fun _ _ x => by
      ext i
      dsimp only
      rw [Module.Basis.map_apply]
      exact (hg x _).trans (h x _)⟩

end OAI.NumberTheory.Langlands.AG.Grass
