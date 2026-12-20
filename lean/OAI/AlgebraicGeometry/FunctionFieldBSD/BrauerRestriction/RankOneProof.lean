module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.BrauerRestriction.RankOne
import OAI.AlgebraicGeometry.FunctionFieldBSD.BrauerRestriction.CutRank
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.CutDetect
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Negative
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.BoundTensor
import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.SheafTensor

/-!
# Rank-one threshold

We apply `genericLine_cut`. Choose C large enough for:

* On D, negative vanishing for E,F on layers k ≥ d/2. Thus the
  tensor of the two sections stays nonzero (`CutDetect`).
* On X, negative vanishing H¹ of P and H⁰ of P ⊗ P twisted by −dD.
  Bounding P ⊗ P uses regularity tensor subadditivity up to a constant.
-/

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open _root_.AlgebraicGeometry.Scheme

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Slab

variable {X : Scheme.{0}}

open scoped TensorProduct

private lemma tVec_ne {i j : Type} [Fintype i] [Fintype j] [DecidableEq i] [DecidableEq j]
    {E : X.TB i} {F : X.TB j} (hE : E.Neutral) (hF : F.Neutral)
    {s : E.sheaf.Sections} {t : F.sheaf.Sections} (x : X)
    (h : s x () ⊗ₜ[X.Os x] t x () ≠ 0) :
    tVec (E.vec s) (F.vec t) ≠ 0 := by
  intro e
  rw [← hE.vec_tensorSheaf hF] at e
  let w := (E.sheaf.tmul F.sheaf).sections s t
  have q : (hE.tensorSheaf hF).toHom.sections w = 0 :=
    (hE.tensor hF).vec_injective (e.trans (map_zero _).symm)
  apply h
  change w x () = 0
  apply (hE.tensorSheaf hF x).injective
  rw [map_zero]
  exact congrArg (fun z => z x ()) q

public instance : RankOne where
  exists_threshold {X} _ {L s} _ {k} _ f _ ha hs hn {dimX dimD} hX hD hx hy := by
    obtain ⟨ct, ht, ten⟩ := (ha.polarized f).bound_tensor
    obtain ⟨cx, hc, neg⟩ := hX.negative_bound f ha
    obtain ⟨cd, hd, negD⟩ := hD.negative_bound (X.thickι s 1 ≫ f)
      (ha.pull_affine (X.thickι s 1))
    refine ⟨2*cd + 2*cx + ct, by omega, ⟨?_⟩⟩
    intro d b i j _ _ _ _ A B g E F h1 hb hA hB hE hF eq bd bdE bdF neE neF
    have h : (A.tensor B).Neutral := by simpa using hA.tensor hB
    obtain ⟨u, hu⟩ := exists_ne (0 : E.sheaf.Sections)
    obtain ⟨v, hv⟩ := exists_ne (0 : F.sheaf.Sections)
    refine genericLine_cut hA h (hs.thick d) (hs.pow d)
      (fun x => isRegular_iff_mem_nonZeroDivisors.mp ((hn x).pow d)) ?_ ?_
      (eq.symm ▸ (hE.reg_vec u).tensor (hF.reg_vec v)) ?_ (minors_tVec _ _)
    · rw [← zpow_natCast, ← zpow_neg]
      exact neg bd (by omega) 1 (by omega)
    · rw [← zpow_natCast, ← zpow_neg]
      exact neg ((ten bd bd).of_equiv (h.tensorSheaf h)) (by omega) 0 (by omega)
    · let y : X.thick s 1 := Classical.ofNonempty
      have van {M : (X.thick s 1).Mod}
          (hM : M.HasBound ((X.thickι s 1).lineMap L) b)
          (l : ℕ) (hl : d ≤ 2*l) (_ : l < d) :
          Subsingleton (M.twist ((X.thickIncl s h1).lineMap ((X.thickι s d).lineMap L)
            ^ (-(l:ℤ)))).Sections := by
        rw [thickIncl_lineMap]
        have := negD (n := -(l:ℤ)) hM (by omega) 0 (by omega)
        exact (ModSh.hZero _).injective.subsingleton
      exact tVec_ne hE hF (X.thickIncl s h1 y)
        ((hE.vb.powFlat (hs.thick d) hn).tmul_ne_zero (hF.vb.powFlat (hs.thick d) hn)
          (hs.pull _) (hs.thickIncl_one h1)
          (hE.isBC_pull _) (hF.isBC_pull _) hE.vb hF.vb
          (van bdE) (van bdF) hu hv y)

end OAI.AlgebraicGeometry.FunctionFieldBSD.Slab
