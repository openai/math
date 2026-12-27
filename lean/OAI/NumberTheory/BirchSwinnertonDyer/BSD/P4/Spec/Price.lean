module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Price
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.GenericBoard
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Det.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Det.API

/-!
# Validity of the capacity determinant limit
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory BSDSpec Laurent Filter Opposite
open scoped Topology ENNReal

namespace BSD.P4.Spec

open Ports

open P3 Det Vol _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {𝕜 : Type} [RCLike 𝕜]
variable {P : Probe.{0}} [P.Saturated] {B : P.Stone} (q : B.Privacy)
variable {X : Ban 𝕜 P} {f : X ⟶ X}

theorem logDet_eq (f : X ⟶ X) :
    (gBoard q 𝕜).logDet f = D f := rfl

theorem nuclear_iff :
    (gBoard q 𝕜).Nuclear f ↔ Det.Nuclear f := by
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨(2 + Growth.id)^n, fun s hs => by simpa [hs] using hn s hs⟩
  · rintro ⟨g, hg⟩
    obtain ⟨n, hn⟩ := g.power
    exact ⟨n, fun s hs => (hg s hs).trans (ENNReal.ofReal_le_ofReal (hn s hs))⟩

theorem priceable_iff :
    (gBoard q 𝕜).Priceable f ↔ Pivot f := by
  refine ⟨fun h => (nuclear_iff q).mp h.perturbation, fun h => ?_⟩
  exact {
    perturbation := (nuclear_iff q).mpr h
    finite t := lt_top_iff_ne_top.mpr (Nuclear.ocost_ne_top h t)
    finite_inv t := lt_top_iff_ne_top.mpr (Nuclear.ocost_ne_top h.inv t)
    limit := by intro _; exact refAvg_tendsto h
  }

end BSD.P4.Spec

end OAI.NumberTheory.BirchSwinnertonDyer
