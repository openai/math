module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Raw.Clear.Sheet
public import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Hyperinteger

/-!
# Sheet operations
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Function Filter Scale
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
variable {E : ℕ → Point} {s : ℕ → ℝ≥0∞} {κ : ℕ → Cardinal.{0}}
variable {P : Packets K} {b : ℕ → ℝ} {T : Point.Transfer E Scale.uf.ultra s κ}
variable {U : Raw P b T} {I : ℕ → Type}

namespace Raw

/-- Hyperintegers acting on a batch of the raw ambient. -/
abbrev number (U : Raw P b T) (I : ℕ → Type) :
    HZ →+* Module.End T.target.R (U.ambient I) :=
  U.system.hz

theorem w_number (U : Raw P b T) (d : HD I K) (a : HZ) :
    U.w d ≤ (U.w d).comap (U.number I a) :=
  fun _ ↦ Grid.System.hz_mem (A := U.system) (d := reps d) a

namespace Clear

variable [Grid.Theory] (h : U.Clear I) {g k : Grid.Gauge U.system} {d : HD I K}
include h

local notation "t" => P.hbar I b

theorem sheet_nil : U.sheet I (.nil _) = ⊥ :=
  bot_unique (iSup₂_le fun _ hd ↦ (Grid.Gauge.nil_lift h.system (h.good hd)).le)

theorem sheet_meet (hg : g.RectRule) (hk : k.RectRule) :
    U.sheet I (g.meet k) = U.sheet I g ⊓ U.sheet I k := by
  have hm := Grid.Gauge.meet_rectRule hg hk
  refine le_antisymm (le_inf (h.sheet_mono hm hg fun _ ↦ inf_le_left)
    (h.sheet_mono hm hk fun _ ↦ inf_le_right)) ?_
  rintro z ⟨hz, hzk⟩
  obtain ⟨d, hd, hz⟩ := (h.mem_sheet hg).mp hz
  apply val_le_sheet _ hd
  rw [Grid.Gauge.meet_lift h.system hg hk (h.good hd), ← h.inf_sheet hk hd]
  exact ⟨hz, h.val_le hg hd hz, hzk⟩

theorem sheet_join (hg : g.RectRule) (hk : k.RectRule) :
    U.sheet I (g.join k) = U.sheet I g ⊔ U.sheet I k := by
  have hj := Grid.Gauge.join_rectRule h.system hg hk
  refine le_antisymm (iSup₂_le fun d hd ↦ ?_) (sup_le
    (h.sheet_mono hg hj fun _ ↦ le_sup_left)
    (h.sheet_mono hk hj fun _ ↦ le_sup_right))
  rw [Grid.Gauge.join_lift h.system hg hk (h.good hd)]
  exact sup_le_sup (val_le_sheet _ hd) (val_le_sheet _ hd)

theorem sheet_split (hg : g.RectRule) (hk : k.RectRule) (hd : (t).High d) :
    U.w d ⊓ (U.sheet I g ⊔ U.sheet I k) =
      U.w d ⊓ U.sheet I g ⊔ U.w d ⊓ U.sheet I k := by
  rw [← h.sheet_join hg hk, h.inf_sheet (Grid.Gauge.join_rectRule h.system hg hk) hd,
    h.inf_sheet hg hd, h.inf_sheet hk hd]
  exact Grid.Gauge.join_lift h.system hg hk (h.good hd)

theorem sheet_image (hg : g.RectRule) (a : HZ) :
    U.sheet I (g.image a) = (U.sheet I g).map (U.number I a) := by
  rw [sheet, sheet, Submodule.map_iSup]
  refine iSup_congr fun d ↦ ?_
  rw [Submodule.map_iSup]
  exact iSup_congr fun hd ↦ Grid.Gauge.image_lift h.system hg a (h.good hd)

theorem sheet_strict (hg : g.RectRule) (a : HZ) (hd : (t).High d) :
    U.w d ⊓ (U.sheet I g).map (U.number I a) =
      (U.w d ⊓ U.sheet I g).map (U.number I a) := by
  rw [← h.sheet_image hg a, h.inf_sheet (Grid.Gauge.image_rectRule h.system hg a) hd,
    h.inf_sheet hg hd]
  exact Grid.Gauge.image_lift h.system hg a (h.good hd)

theorem sheet_preimage (hg : g.RectRule) (a : HZ) :
    U.sheet I (g.preimage a) =
      U.sheet I U.full ⊓ (U.sheet I g).comap (U.number I a) := by
  refine le_antisymm (iSup₂_le fun d hd ↦ ?_) ?_
  · rw [Grid.Gauge.preimage_lift h.system hg a (h.good hd)]
    exact inf_le_inf (h.w_le_sheet_full hd) (Submodule.comap_mono (val_le_sheet _ hd))
  rintro z ⟨hz, ha⟩
  obtain ⟨d, hd, hz⟩ := h.mem_sheet_full.mp hz
  apply val_le_sheet _ hd
  rw [Grid.Gauge.preimage_lift h.system hg a (h.good hd), ← h.inf_sheet hg hd]
  exact ⟨hz, U.w_number d a hz, ha⟩


/-- If a kernel restricts at high twists to the image of a scalar, the same
holds at the full sheet. -/
theorem sheet_kernel (p : Submodule T.target.R (U.ambient I)) (a : HZ)
    (hk : ∀ d, (t).High d → U.w d ⊓ p = (U.w d).map (U.number I a)) :
    U.sheet I U.full ⊓ p = (U.sheet I U.full).map (U.number I a) := by
  apply le_antisymm
  · rintro z ⟨hz, hp⟩
    obtain ⟨d, hd, hz⟩ := h.mem_sheet_full.mp hz
    exact Submodule.map_mono (h.w_le_sheet_full hd) ((hk d hd).le ⟨hz, hp⟩)
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨d, hd, hz⟩ := h.mem_sheet_full.mp hz
    exact inf_le_inf_right p (h.w_le_sheet_full hd) ((hk d hd).ge ⟨z, hz, rfl⟩)

end Clear
end Raw

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
