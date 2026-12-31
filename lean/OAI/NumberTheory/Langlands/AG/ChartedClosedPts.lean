module

public import OAI.NumberTheory.Langlands.AG.DimAPI
public import OAI.NumberTheory.Langlands.AG.MorphismsClosedPts
import OAI.NumberTheory.Langlands.AG.PerfectionPoint
import OAI.NumberTheory.Langlands.AG.DimensionBasic
import OAI.NumberTheory.Langlands.AG.ClosedReduced
import OAI.NumberTheory.Langlands.AG.Immersion

/-! # Closed points and rational points -/

public section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG
open Space

variable {k : Type} [Field k] {X Y : Space k}

lemma Charted.ratPt_injective (hx : Charted X) : Function.Injective (ratPt (X := X)) := by
  intro x y e
  have hi : Immersion (ofPoint y) :=
    Diag.cancel Immersion (Immersion.of_isIso (ptIso k).inv) hx.diagonal
  obtain ⟨f, hf⟩ := hi.exists_lift (by
    intro A z
    rw [mem_red]
    exact FLocal.of_forall (fun φ => ⟨_, inferInstance, 𝟙 _, fun _ => trivial, z ≫ φ, rfl⟩))
    (ofPoint x) (by
      rw [range_ptMap_ofPoint, range_ptMap_ofPoint]
      rintro _ ⟨p, rfl⟩
      exact ⟨⊥, by rw [Subsingleton.elim p ⊥]; exact e.symm⟩)
  have ex := congrArg (·.app (𝟙 _)) hf.symm
  have ef : f.app (𝟙 (baseAlg k)) = 𝟙 _ := (fromBase_unique _).symm
  erw [ofPoint_id, comp_app, ef, ofPoint_id] at ex
  exact ex

lemma Charted.isClosed_ratPt [ChartDimAPI k] (hx : Charted X) (x : X (.of k k)) :
    IsClosed {ratPt x} := by
  obtain ⟨_, _, hu, -⟩ := hx.atlas
  obtain ⟨p, _, _, _, -⟩ := hu.domain
  have hb := Charted.of_iso (ptIso k).symm (PerfectQP.pt p).charted
  have := hx.t0
  have := hb.t0
  rw [← isMax_iff_closed, ← dimCl_eq_zero]
  refine nonpos_iff_eq_zero.mp ?_
  have h := hb.dimCl_map_le hx (ofPoint x) (ratPt (𝟙 _))
  erw [ptMap_ratPt, ofPoint_id] at h
  refine h.trans (le_of_eq ?_)
  rw [dimCl_eq_zero, isMax_iff_closed]
  exact AG.isClosed_ratPt _

variable [IsAlgClosed k]

lemma PerfectQP.exists_ratPt (hx : PerfectQP X) {S : Set X.Pt}
    (hs : IsLocallyClosed S) (hne : S.Nonempty) : ∃ x, ratPt x ∈ S := by
  obtain ⟨p, _, _, _, Y, _, ⟨e⟩⟩ := hx
  have h := (PerfectEquiv.of_isIso p e.hom).comp (.proj p Y)
  have a := h.isHomeomorph
  obtain ⟨y, u, hu, ey⟩ := (QP.finiteType Y).locallyFiniteType.exists_ratPt
    (hs.image a.isInducing (by rw [a.surjective.range_eq]; exact isOpen_univ.isLocallyClosed))
    (hne.image _)
  obtain ⟨x, rfl⟩ := (h (.of k k)).surjective y
  obtain rfl := a.injective (ey.trans (ptMap_ratPt _ x).symm)
  exact ⟨x, hu⟩

lemma Charted.exists_ratPt (hx : Charted X) {S : Set X.Pt}
    (hs : IsLocallyClosed S) (hne : S.Nonempty) : ∃ x, ratPt x ∈ S := by
  obtain ⟨_, f, hf, surj⟩ := hx.atlas
  obtain ⟨x, h⟩ := hf.domain.exists_ratPt (hs.preimage (continuous_ptMap f))
    (hne.preimage surj)
  exact ⟨_, h⟩

variable [ChartDimAPI k]

lemma Charted.isClosed_singleton_iff (hx : Charted X) (x : X.Pt) :
    IsClosed {x} ↔ x ∈ Set.range ratPt :=
  ⟨fun h => hx.exists_ratPt h.isLocallyClosed (Set.singleton_nonempty _),
   by rintro ⟨_, rfl⟩; exact hx.isClosed_ratPt _⟩

lemma Charted.exists_ratPt_lift (hx : Charted X) (hy : Charted Y) {f : X ⟶ Y} {y : Y (.of k k)}
    (h : ratPt y ∈ Set.range (ptMap f)) :
    ∃ x, f.app x = y := by
  obtain ⟨x, hx⟩ := hx.exists_ratPt ((hy.isClosed_ratPt y).preimage
    (continuous_ptMap f)).isLocallyClosed h
  exact ⟨x, hy.ratPt_injective hx⟩

end OAI.NumberTheory.Langlands.AG
