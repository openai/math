module

public import OAI.NumberTheory.BSD.C02.Rot.NA
public import OAI.NumberTheory.BSD.C02.Rot.General
public import OAI.NumberTheory.BSD.C02.Base
public import OAI.NumberTheory.RankCircuits.Mean

/-!
## Invariant prices with a product formula

Auxiliary archimedean prices use ℓ² norms, which helps control the archimedean column
and row gauges. The product formula need only be stated on integral tensors.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C02.Rot

open RankCircuits Transcendence.Tensor HeckeWeil.T
open scoped Classical

def tariff (t : ℕ+) : Tariff ℂ where
  abv := NormedField.toAbsoluteValue _
  arch := True
  ultra h := (h trivial).elim
  lam := (t : ℝ)⁻¹
  pos := by positivity

lemma tariff_c (t) : (tariff t).c = (t : ℝ)⁻¹ / 2 := by
  simp [Tariff.c, tariff]

structure Warm (t : ℕ+) extends Book Site ℂ where
  perfect : Perfect rho (tariff t) toBook
  pair (x y : Base) : toBook.rate {loc x,loc y} = dist x y + (tariff t).c
  val_rot {X : Type} [Finite X] (R : Base ≃ₗᵢ[ℝ] Base) (L : Layout Site X) (T) :
    val (L.map (rot R)) T = val L T

/-- An invariant system of prices, at inverse temperatures indexed by `t`. -/
structure PF (F : NF) where
  cold : Cold F
  ζ (t : ℕ+) (v : F.Pl) : Type
  hot (t : ℕ+) (v : F.Pl) : ζ t v → Hot v.1 t
  fin (t : ℕ+) (v : F.Pl) : Mean (ζ t v)
  η (t : ℕ+) (σ : Arch F) : Type
  warm (t : ℕ+) (σ : Arch F) : η t σ → Warm t
  arch (t : ℕ+) (σ : Arch F) : Mean (η t σ)

  hot_dom {X : Type} [Finite X] (L : Layout Site X) (T : X → F) (t : ℕ+) (v : F.Pl) (i)
      (hint : ∀ x, ‖v.2 (T x)‖ ≤ 1) :
    (hot t v i).price.val L (v.2 ∘ T) ≤ cold.price.val L T
  warm_dom {X : Type} [Finite X] (L : Layout Site X) (T : X → F) (t : ℕ+) (σ : Arch F) (i) :
    (warm t σ i).val L (σ ∘ T) ≤
      cold.price.val L T + (tariff t).charge ((tariff t).F (σ ∘ T))

  pf {X : Type} [Finite X] (L : Layout Site X) (T : X → F)
      (hint : ∀ x, IsIntegral ℤ (T x)) (t : ℕ+) (s : Finset F.Pl) :
    ∑ v ∈ s, (cold.price.real L T -
        (fin t v).avg (fun i => (hot t v i).price.real L (v.2 ∘ T))) ≤
      ∑ σ : Arch F, ((arch t σ).avg (fun i => (warm t σ i).real L (σ ∘ T)) -
        cold.price.real L T)

end OAI.NumberTheory.BSD.C02.Rot
