module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.High
import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Gauge.Algebra

/-!
# The sheet of a grid gauge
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

/-- Bundle conditions for a working high batch. -/
structure Clear (U : Raw P b T) (I : ℕ → Type) : Prop where
  ok : U.OK
  system : U.system.OK
  batch : QBatch I
  bar : (P.hbar I b).OK
  good {d} : (P.hbar I b).High d → (P.space b).Good (reps d)
  uniform (d : HD I K) : ∃ v, (P.hbar I b).High v ∧ d ≤ v ∧
    ∀ᶠ n in Scale.uf.f, ∀ i j, reps v n i = reps v n j
  up (d e : HD I K) : ∃ v, (P.hbar I b).High v ∧ d ≤ v ∧ e ≤ v

namespace Clear

variable [Grid.Theory] (h : U.Clear I) {d e : HD I K} {g : Grid.Gauge U.system}
include h

local notation "t" => P.hbar I b

theorem val_le (hg : g.RectRule) (hd : (t).High d) :
    g.lift.val (reps d) ≤ U.w d :=
  Grid.Gauge.lift_le h.system hg (h.good hd)

theorem val_full (hd : (t).High d) :
    U.full.lift.val (reps d) = U.w d :=
  Grid.Gauge.lift_w h.system (U.full_rectRule) (fun _ ↦ rfl) (h.good hd)

theorem val_restrict (hg : g.RectRule) (hd : (t).High d) (he : (t).High e) (hle : d ≤ e) :
    g.lift.val (reps d) = U.w d ⊓ g.lift.val (reps e) :=
  (Grid.Gauge.sound h.system hg).squares.restrict (h.good hd) (h.good he)
    (((draw d).le (draw e)).mp hle)

theorem val_mono (hg : g.RectRule) (hd : (t).High d) (he : (t).High e) (hle : d ≤ e) :
    g.lift.val (reps d) ≤ g.lift.val (reps e) :=
  (h.val_restrict hg hd he hle).le.trans inf_le_right

theorem mem_sheet (hg : g.RectRule) {z : U.ambient I} :
    z ∈ U.sheet I g ↔ ∃ d, (t).High d ∧ z ∈ g.lift.val (reps d) := by
  obtain ⟨e, he, -⟩ := h.up 0 0
  have : Nonempty {d // (t).High d} := ⟨⟨e, he⟩⟩
  rw [sheet, iSup_subtype', Submodule.mem_iSup_of_directed]
  · simp only [Subtype.exists, exists_prop]
  · rintro ⟨a, ha⟩ ⟨b', hb⟩
    obtain ⟨v, hv, hav, hbv⟩ := h.up a b'
    exact ⟨⟨v, hv⟩, h.val_mono hg ha hv hav, h.val_mono hg hb hv hbv⟩

theorem inf_sheet (hg : g.RectRule) (hd : (t).High d) :
    U.w d ⊓ U.sheet I g = g.lift.val (reps d) := by
  refine le_antisymm ?_ (le_inf (h.val_le hg hd) (val_le_sheet g hd))
  rintro z ⟨hz, hzg⟩
  obtain ⟨e, he, hze⟩ := (h.mem_sheet hg).mp hzg
  obtain ⟨v, hv, hdv, hev⟩ := h.up d e
  rw [h.val_restrict hg hd hv hdv]
  exact ⟨hz, h.val_mono hg he hv hev hze⟩

theorem mem_sheet_full {z : U.ambient I} :
    z ∈ U.sheet I U.full ↔ ∃ d, (t).High d ∧ z ∈ U.w d := by
  rw [h.mem_sheet U.full_rectRule]
  exact exists_congr fun d ↦ and_congr_right fun hd ↦ by rw [h.val_full hd]

theorem w_le_sheet_full (hd : (t).High d) : U.w d ≤ U.sheet I U.full :=
  fun _ hz ↦ h.mem_sheet_full.mpr ⟨d, hd, hz⟩

theorem sheet_le_full (hg : g.RectRule) : U.sheet I g ≤ U.sheet I U.full :=
  iSup₂_le fun _ hd ↦ (h.val_le hg hd).trans (h.w_le_sheet_full hd)

theorem sheet_mono {k : Grid.Gauge U.system} (hg : g.RectRule) (hk : k.RectRule)
    (hle : ∀ {J} {d}, (P.space b).rectDomain J d → g.val d ≤ k.val d) :
    U.sheet I g ≤ U.sheet I k :=
  iSup₂_le fun _ hd ↦ (Grid.Gauge.lift_mono h.system hg hk hle (h.good hd)).trans
    (val_le_sheet k hd)

end Clear
end Raw

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
