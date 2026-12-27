module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.Visit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.Far
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo.Packet

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.Sketch.Pins.Arc

/-!
# Price of chart evaluations
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard

open PowerSeries BSD.Common P2 Filter Geo

variable {O : Type} [CommRing O] {n g : ℕ} {M : Sketch O n} {K : Level} {i : O →+* K}

namespace Sketch.Pins

variable (P : M.Pins g)

/-- Quantitative adelic bounds for columns and ratio powers in a single comparison.
A visit provides moving center, an `m`-th power of a ratio provides the archimedean
meromorphic comparison. -/
structure Prices {s : ℕ} {I menu : Type} (H : Grid M i s I menu) (u : Visit M i)
    (δ : ℝ) (k : ℕ) (F : Set K) (h : Tariff K) : Prop where
  ink : ∀ᶠ j in atTop, ∀ d : Word n s k j → K, (∀ w, d w ∈ F) →
    ∀ (t : I) (a : Idx g j) (b : ℕ) (v : Place K),
      v.abs (∑ w, d w * coeff b (MvPowerSeries.coeff a.val
        (P.taylor (C ∘ H.b) w (u.loc (H.site t))))) ≤
        Real.exp (((j : ℝ) + b) * h v)
  sharp (t : I) (v : IPlace K) (L B : Fin n → K)
    (hL : ∀ r, v.abs (L r) ≤ 3) (hB : ∀ r, v.abs (B r) ≤ 3)
    (hS : Sharp v δ (M.ps (H.site t + u.center)) L B)
    (m : ℕ) (a : Fin g →₀ ℕ) (b : ℕ) :
    v.abs (coeff b (MvPowerSeries.coeff a ((P.lens (C ∘ L) (C ∘ B)
      (u.loc (H.site t))) ^ m))) ≤
      Real.exp (((a.degree : ℝ) + b) * h (.infinite v) - m)
  moderate (L B : Fin n → K)
    (hS : ∀ t, SafeForm B (M.ps (H.site t + u.center))) :
    ∃ H' : Tariff K, 0 ≤ H' ∧
      ∀ (t : I) (m : ℕ) (a : Fin g →₀ ℕ) (b : ℕ) (v : Place K),
        v.abs (coeff b (MvPowerSeries.coeff a
          ((P.lens (C ∘ L) (C ∘ B) (u.loc (H.site t))) ^ m))) ≤
          Real.exp (((a.degree : ℝ) + b + m) * H' v)

/-- The recipe for estimates. -/
def Estimates (i : O →+* K) (ht : M.G.pt i → ℝ) (D : ℝ) : Prop :=
  ∀ {s : ℕ} {I menu : Type} [Finite I] (H : Grid M i s I menu)
    {T : Set (FPlace K)}, H.Sound P T →
    ∀ (u : Visit M i) {w : M.G.pt i}, P.Cheap w u →
    ∀ (m : menu), u.center = H.z m →
    ∀ (δ : ℝ), 0 < δ → δ ≤ 1 →
    ∀ (k : ℕ) (F : Set K), F.Finite →
    ∃ h : Tariff K, 0 ≤ h ∧
      h.total ≤ D * (1 + s + (-Real.log δ) + (stride s : ℝ)^2 * ht u.center + ht w) ∧
      P.Prices H u δ k F h


lemma exists_walk {v : FPlace K} (hv : Fits i v)
    (π : ringAt v) (hπ : res v π = 0)
    (z z' : M.G.pt i) (hc : M.Congr hv π z z') :
    ∃ u u' : Visit M hv.base,
      u.center = M.lift hv z ∧
      u'.center = M.lift hv z' ∧
      P.Cheap (z'-z) (u.map (inc v) hv.compat (inc v π)) ∧
      P.Cheap (z'-z) (u'.map (inc v) hv.compat (inc v π)) ∧
      u.Drifts u' π := by
  exact P.exists_walk_impl hv π hπ z z' hc

end Sketch.Pins
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard
