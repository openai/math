module

public import OAI.NumberTheory.Langlands.AG.Bund
public import OAI.NumberTheory.Langlands.AG.SpaceRed

import OAI.NumberTheory.Langlands.AG.QC.DualIso
import OAI.NumberTheory.Langlands.AG.MorphismsClosed
import OAI.NumberTheory.Langlands.AG.QC.Linear
import OAI.NumberTheory.Langlands.AG.ClosedReduced
import OAI.NumberTheory.Langlands.AG.QC.Image

/-!
# Dense detection of identities
-/

@[expose] public section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.QC

open Space

variable {k : Type} [CommRing k] {X : Space k} {M N : QC X}

/- A map into the trivial bundle is determined on a dense set of tests. -/
set_option backward.isDefEq.respectTransparency.types false in
private lemma hom_zero_unit_dense (h : Reduced X) {f : M ⟶ unit X}
    (hd : Dense {t | ∃ (A : CommAlgCat.{0} k) (x : X A) (p : PrimeSpectrum A),
      point x p = t ∧ ∀ m, f.app x m = 0}) : f = 0 := by
  let I := imageIdeal f
  obtain ⟨u,hu⟩ := I.closedImm_zeros.exists_lift_of_dense h (𝟙 X) (hd.mono (by
    rintro _ ⟨A,x,p,rfl,e⟩
    have : I.zeros.mem x := by
      apply (I.mem_zeros x).mpr
      refine le_bot_iff.mp ?_
      rintro _ ⟨m,rfl⟩
      exact e m
    exact ⟨point (⟨x,this⟩ : I.zeros.space A) p, by simp⟩))
  ext A x m
  have : I.zeros.mem x := by
    have : (u.app x).val = x := congrArg (fun f => f.app x) hu
    exact this ▸ (u.app x).property
  have hm : f.app x m ∈ I.val x := ⟨m,rfl⟩
  rw [(I.mem_zeros x).mp this] at hm
  exact hm

lemma hom_ext_dense {f g : M ⟶ N} (h : Reduced X) (hN : N.IsBundle)
    (hd : Dense {t | ∃ (A : CommAlgCat.{0} k) (x : X A) (p : PrimeSpectrum A),
      point x p = t ∧ ∀ m, f.app x m = g.app x m}) :
    f = g := by
  let D : Bund X := ⟨N,hN⟩
  apply (cancel_mono (bidualIso D).hom).mp
  let a := f ≫ (bidualIso D).hom
  let b := g ≫ (bidualIso D).hom
  suffices uncurry a = uncurry b from by
    simpa only [curry_uncurry] using! congrArg (curry D.dual) this
  refine sub_eq_zero.mp (hom_zero_unit_dense h (hd.mono ?_))
  rintro _ ⟨A,x,p,rfl,e⟩
  refine ⟨A,x,p,rfl,fun t => ?_⟩
  induction t using TensorProduct.inductionOn with
  | add _ _ i j => rw [Hom.app_add,i,j,zero_add]
  | tmul m n =>
    have : a.app x m = b.app x m := congrArg ((bidualIso D).hom.app x) (e m)
    rw [sub_app, uncurry_tmul, uncurry_tmul, this, sub_self]

end OAI.NumberTheory.Langlands.AG.QC
