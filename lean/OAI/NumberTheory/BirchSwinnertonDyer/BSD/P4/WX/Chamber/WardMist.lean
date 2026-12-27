module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.ReadMatrices
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Chamber
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WardBeta
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Ward.WardJet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.GJet.GJetT
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Primary.BetaCoeff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.GeoMap.DRFormula

/-!
# Chamber scalars and column laws

`res_mist` shows that the scalar action respects restriction.
Note `jet_geo` is the geometric formula for a given expansion
of the conjugate de Rham vectors.
`small`: neighborhood of zero acts integrally at p.
See WardCrystal for integrality.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory P2 SharedCat Log Common Hodge
open scoped ObjLinear

variable {C : Context} {W : WX C}
variable {ps qs : List (Cut W.T)} {x : W.I} {a b : ℝ} {τ : ℕ}

namespace Chamber

noncomputable def mist (h : W.Chamber ps x a b τ) (p : Nat.Primes) :
    GJet p τ →ₐ[ℚ_[p]] End (W.stageF p ps 1) := by
  exact h.drizzle p

variable (h : W.Chamber ps x a b τ) (V : Primary) (p : Nat.Primes)

lemma res_mist {υ : ℕ} (l : υ ≤ τ) (k : W.Chamber qs x a b υ)
    (r : W.station.Restr ps qs) (z : GJet p τ) :
    (h.mist p z).coeHom ≫ QSlot.res _ _ _ (k.orderly.restrG r W.one_ok (.towerPlus _ p)) =
      QSlot.res _ _ _ (k.orderly.restrG r W.one_ok (.towerPlus _ p)) ≫
        (k.mist p (GJet.trunc l z)).coeHom := by
  exact h.res_drizzle p l k r z

lemma beta_jet (i : V.obj.ι) (l : Module.Dual ℚ_[p] (V.dR p)) :
    h.toHolster.beta x a V p i ≫
    W.evalG0 (.towerPlus _ p) ps (fun _ => WOp.cutoff (.plus V) x a b) ≫
    (h.ward.jet V p).row l =
      (h.mist p (V.betaCoeff p τ l i)).coeHom := by
  exact h.beta_drizzle p V i l

lemma jet_geo (A : Primary) (f : Coeff.GeoMap V.obj A.obj) (u : V.dR p)
    {ι : Type*} [Fintype ι] (z : ι → AlgebraicClosure ℚ)
    (v : ι → A.dR p) (d : f.DRFormula u z v) :
    (h.ward.jet V p).col u ≫
      W.evalG0 (.towerPlus _ p) ps (fun _ =>
        (WAtom.coeff (.ins (.plus V) x b) (.ins (.plus A) x b) f.matrix).op) =
    ∑ i, (h.mist p (GJet.embed p τ (z i))).coeHom ≫ (h.ward.jet A p).col (v i) := by
  exact h.geo_drizzle p V A f u z v d

open Filter Topology in
lemma small :
    ∀ᶠ z in 𝓝 (0 : GJet p τ),
      (W.shelf ps 1).PaidFi (W.shelf ps 1) p (h.mist p z).coeHom := by
  exact h.small_drizzle p

end Chamber
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
