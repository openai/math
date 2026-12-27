module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.WeilDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WrdCoeff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.GeoMap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.FrobTrace.Lift

/-!
# A Frobenius pairing lift

Pair through a transported wire W and a spectator wire Y.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WW

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open P3
open scoped Kronecker

theorem pair_frob
    (W Y : WW Unit) (pos : W.All (fun a _ => a.neg = false))
    (p : Nat.Primes) (H : OpenSubgroup (GalAbs ℚ))
    (h : GalAbs ℚ) (w : WeilGroup p) (deg : 0 < w.deg)
    (σ : GalAbs ℚ) (route : σ = h * (ratPlace p).loc (WeilGroup.gal w) * h⁻¹)
    (mem : σ ∈ H)
    (L : Coeff.GeoMap (1 : WW Unit).coeff (W * Y).coeff)
    (N : Coeff.GeoMap (W * Y).coeff (1 : WW Unit).coeff)
    (unram : ∀ ℓ ≠ p, ∀ i : WeilGroup p, i.deg = 0 →
      ∀ g ∈ H, g = h * (ratPlace p).loc (WeilGroup.gal i) * h⁻¹ →
        (W.coeff.act ℓ g ⊗ₖ 1) * L.matrix.castInt _ = L.matrix.castInt _ ∧
        N.matrix.castInt _ * (W.coeff.act ℓ g ⊗ₖ 1) = N.matrix.castInt _) :
    ∃ z : ℤ, ∀ ℓ ≠ p,
      (N.matrix.castInt ℤ_[ℓ] *
        ((W.coeff.act ℓ σ ⊗ₖ (1 : Matrix Y.ι Y.ι ℤ_[ℓ])) * L.matrix.castInt ℤ_[ℓ])) () () =
        (z : ℤ_[ℓ]) := by
  exact FrobTrace.pair_frob W Y pos p H h w deg σ route mem L N unram

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WW
