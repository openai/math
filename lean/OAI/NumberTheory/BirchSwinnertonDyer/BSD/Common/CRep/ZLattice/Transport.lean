module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Tau
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DMap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Reduction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ZWeight.Weight
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Exp

/-!
# Transport of the local index with de Rham basis
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.ZLattice
open _root_.CategoryTheory CategoryTheory Module Hodge

variable {p : Nat.Primes}
    {V W : CRep ℚ_[p] (Gp p)}
    (L : V.ZLattice p) (M : W.ZLattice p)

private lemma square (e : V ≅ W) (d : L.T ≅ M.T)
    (h : ∀ x, M.inc (d.hom x) = e.hom (L.inc x)) (x : L.T.H1) :
    M.inc.H1 (h1Congr d x) = h1Congr e (L.inc.H1 x) := by
  cases x
  rw [h1Congr_apply, Hom.H1_mk, SHom.H1_mk, SHom.H1_mk, h1Congr_apply, Hom.H1_mk]
  congr 1
  ext g
  exact h _

private lemma card (d : L.T ≅ M.T) :
    alog p (M.T.H 2) = alog p (L.T.H 2) := by
  let f : L.T.H 2 ≅ M.T.H 2 := {
    hom := d.hom.H 2
    inv := d.inv.H 2
    hom_inv_id := by rw [← Hom.H_comp, d.hom_inv_id, Hom.H_id]
    inv_hom_id := by rw [← Hom.H_comp, d.inv_hom_id, Hom.H_id]
  }
  exact (alog_congr p f.toLinearEquiv.toEquiv).symm

variable [IsModuleTopology ℚ_[p] V] {ι : Type} [Fintype ι]

lemma tau_isomorphic (e : V ≅ W) (d : L.T ≅ M.T)
    (h : ∀ x, M.inc (d.hom x) = e.hom (L.inc x))
    (u : Basis ι ℚ_[p] V.H1) :
    M.tau (u.map (h1Congr e)) = L.tau u := by
  have := L.T.fg_H1_nonarch
  rw [tau, card L M d, tau]
  congr 1
  have hu := ZWeight.based L.invertsP_H1 u
  have v : ((h1Congr e).toLinearMap ∘ u) = (u.map (h1Congr e) : ι → W.H1) :=
    funext fun i => (Basis.map_apply ..).symm
  rw [← v]
  exact hu.weight_transport (h1Congr d) _ (square L M e d h)
    (by rw [v]; exact Basis.linearIndependent _)


lemma tau_reindex {κ : Type} [Fintype κ]
    (u : Basis ι ℚ_[p] V.H1) (e : ι ≃ κ) :
    L.tau (u.reindex e) = L.tau u := by
  have := L.T.fg_H1_nonarch
  rw [tau, tau, Basis.coe_reindex, (ZWeight.based L.invertsP_H1 u).weight_reindex]

variable [DecidableEq ι] [IsModuleTopology ℚ_[p] W]
local notation "K" => base p

/-- Transport the index of an exponential basis. -/
lemma tau_exp (e : V ≅ W) (d : L.T ≅ M.T)
    (h : ∀ x, M.inc (d.hom x) = e.hom (L.inc x))
    {u : Basis ι ℚ_[p] V.H1}
    {b : Basis ι ℚ_[p] (DR K V)}
    (hk : ∀ i, bkExp K V (Tangent.mk K V (b i)) = u i)
    (c : ι → DR K W)
    (hd : (b.map (D.mapIso .dr K e)).det c = 1) :
    M.tau (fun i => bkExp K W (Tangent.mk K W (c i))) = L.tau u := by
  rw [← tau_isomorphic L M e d h u]
  let a : Basis ι ℚ_[p] (DR K W) := b.map (D.mapIso .dr K e)
  let z := u.map (h1Congr e)
  let f : DR K W →ₗ[ℚ_[p]] W.H1 := (bkExp K W).comp (Tangent.mk K W)
  have := L.invertsP.finite
  have := M.invertsP.finite
  have hz (i) : f (a i) = z i := by
    rw [show a i = DR.map K e.hom (b i) from by unfold a; rw [Basis.map_apply]; rfl,
      show z i = e.hom.H1 (u i) from by unfold z; rw [Basis.map_apply]; rfl]
    unfold f
    rw [LinearMap.comp_apply, ← Tangent.map_mk, bkExp_map, hk i]

  let A := a.toMatrix c
  have one : A.det = 1 := (a.det_apply c).symm.trans hd
  have ha (j) : (f ∘ c) j = ∑ i, A i j • z i := by
    rw [Function.comp_apply]
    conv_lhs => rw [← a.sum_repr (c j), map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, hz]
    rfl
  have := M.T.fg_H1_nonarch
  have hw := (ZWeight.based M.invertsP_H1 z).change_matrix A ha
    (by rw [one]; exact one_ne_zero) |>.2
  rw [one, Padic.valuation_one, add_zero] at hw
  exact congrArg (· - (alog p (M.T.H 2) : ℤ)) hw

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.ZLattice
