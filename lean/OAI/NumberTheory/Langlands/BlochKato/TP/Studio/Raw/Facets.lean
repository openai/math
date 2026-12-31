module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Raw.Clear.SheetContact
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Packets.Gales
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Bar.Cast

/-!
# Diamonds for seam pairs
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Function Filter
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
variable {E : ℕ → Point} {s : ℕ → ℝ≥0∞} {κ : ℕ → Cardinal.{0}}
variable {P : Packets K} {b : ℕ → ℝ} {T : Point.Transfer E Scale.uf.ultra s κ}
variable {U : Raw P b T} {I : ℕ → Type}

namespace Raw

open Envelope

local notation "t" => P.hbar I b

/-- Uniform contact for all sheets, after null enlargement. -/
def Facet (U : Raw P b T) (a c : HD I K) : Prop :=
  ∃ v ≥ a, ∃ w ≥ c, (t).Null v ∧ (t).Null w ∧
    ∀ g : Grid.Gauge U.system, g.RectRule → Diamond t U.w (U.sheet I g) v w

namespace Clear

private theorem nseam {i j} (ne : i ≠ j) {x : HS I K} (hx : x ∈ (t).null) :
    (t).Null (seam i j x) := by
  rcases ne.lt_or_gt with lt | gt
  · rw [seam_of_lt lt]
    exact ((t).null_stitch ..).mpr hx
  · rw [seam_of_gt gt]
    exact ((t).null_stitch ..).mpr (P.hturn hx)

variable [Grid.Theory] (h : U.Clear I)
include h

theorem facet_cross {i j} (ne : i ≠ j) {a : HP I K} {x : HS I K} (ha : 0 ≤ a) (hx : 0 ≤ x) :
    U.Facet (mark i a) (seam i j x) := by
  obtain ⟨p,hp,np⟩ := h.bar.extend x
  exact ⟨_,le_rfl,_,(seam_le_seam ne).mpr hp,(t).null_mark i a,nseam ne np,
    fun _ hg ↦ h.diamond_cross hg h.bar ne ha (hx.trans hp) np (nseam ne np)⟩

theorem facet_arcs {i j} (ne : i ≠ j) {x y p q : HS I K}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (xp : x ≤ p) (yq : y ≤ q)
    (np : p ∈ (t).null) (nq : q ∈ (t).null)
    (hs : ∀ᶠ n in Scale.uf.f, ∀ k, (P.space b).sep (reps p n k) (reps q n k)) :
    U.Facet (seam i j x) (seam i j y) := by
  refine ⟨_,(seam_le_seam ne).mpr xp,_,(seam_le_seam ne).mpr yq,
    nseam ne np,nseam ne nq,fun _ hg ↦ ?_⟩
  have hp := hx.trans xp
  have hq := hy.trans yq
  apply h.diamond hg h.bar (seam_nonneg hp) (seam_nonneg hq) (nseam ne np) (nseam ne nq) ne
  filter_upwards [((draw p).seam i j).eventually, ((draw q).seam i j).eventually,
    (draw_zero.le (draw p)).mp hp, (draw_zero.le (draw q)).mp hq,
    ((draw p).hnull P).mp np, ((draw q).hnull P).mp nq, hs] with n e f hp hq np nq hs k
  refine ⟨_, _, 0, 0, ⟨hq k, nq k⟩, ⟨hp k, np k⟩, fun z ↦ ?_, le_rfl, le_rfl,
    inf_idem _, ?_, ?_⟩
  · rw [min_comm]; exact hs k z
  · rw [map_zero, add_zero, f k]
  · rw [map_zero, add_zero, e k]

end Clear

end Raw

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
