module

public import OAI.NumberTheory.Langlands.AG.SpaceRed
import Mathlib.RingTheory.LocalProperties.Reduced

/-! # Refining a Zariski cover by a reduced cover -/

public section
namespace OAI.NumberTheory.Langlands.AG
open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {X Y : Space k} {f : X ⟶ Y}

lemma ZarSurj.red_cover (h : ZarSurj f) (r : Reduced Y) :
    FpqcSurj ((X.red Set.univ).ι ≫ f) := by
  intro A y
  refine ((mem_red _).mp (r y)).bind ?_
  rintro B φ ⟨C,rC,z,-,ψ,e⟩
  apply ZLocal.fpqc
  intro p
  obtain ⟨s,hs,g⟩ := h z (primeMap ψ p)
  obtain ⟨x,b⟩ := g (toAway s) (isUnit_toAway s)
  have : IsReduced (AwayAlg s) := inferInstanceAs (IsReduced (Localization.Away s))
  have i : (X.red Set.univ).mem x := (mem_red_iff _).mpr fun _ => trivial
  refine ⟨ψ s, hs, ?_⟩
  intro D a ha
  obtain ⟨b',e'⟩ := exists_liftAway s (ψ ≫ a) ha
  refine ⟨⟨_,(X.red _).map b' i⟩, ?_⟩
  change f.app (X.map b' x) = _
  rw [f.naturality,b,← Y.map_comp,e',Y.map_comp,e,← Y.map_comp]

end OAI.NumberTheory.Langlands.AG
