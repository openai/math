module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Raw.Dust
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RawPortal
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Woven
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Raw.Clear.SheetContact

/-!
# The folded collective is OK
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

open Scale Bar Envelope Grid.Gauge

theorem spindle_goes (U : Raw P b T) (I : ℕ → Type) (a : HZ) :
    (U.F I).Goes (U.F I) (U.spindle I a) :=
  goes_paint _ _ (fun d _ ↦ U.w_number d a)

namespace Clear

variable [Grid.Theory] [RawPortal] (h : U.Clear I) (ha : U.Air I)
include h ha

theorem crew_ok : (U.crew I).OK where
  goes := U.spindle_goes I
  cover := (P.woven I b).cover (h.ok.fueled ha h.batch) (fun _ hd ↦ h.w_le_sheet_full hd)
  bot := ⟨_, nil_rectRule h.system, h.fold_nil⟩
  root := elig_fold U.full_rectRule
  le := by
    rintro _ ⟨g,hg,rfl⟩
    exact h.fold_le_full hg
  inf := by
    rintro _ _ ⟨g,hg,rfl⟩ ⟨l,hl,rfl⟩
    exact ⟨_, meet_rectRule hg hl, h.fold_meet hg hl⟩
  sup := by
    rintro _ _ ⟨g,hg,rfl⟩ ⟨l,hl,rfl⟩
    exact ⟨_, join_rectRule h.system hg hl, h.fold_join hg hl⟩
  map := by
    rintro a _ ⟨g,hg,rfl⟩
    exact ⟨_, image_rectRule h.system hg a, h.fold_image hg _⟩
  comap := by
    rintro a _ ⟨g,hg,rfl⟩
    exact ⟨_, preimage_rectRule hg a, h.fold_preimage hg _⟩
  split := by
    rintro _ _ ⟨g,hg,rfl⟩ ⟨l,hl,rfl⟩
    exact (P.woven I b).split (h.ok.fueled ha h.batch)
      (by rw [← h.sheet_join hg hl]; exact h.prism (join_rectRule h.system hg hl) h.bar)
      (fun _ hd ↦ h.sheet_split hg hl hd)
  strict := by
    rintro a _ ⟨g,hg,rfl⟩
    exact (P.woven I b).strict (h.ok.fueled ha h.batch) (U.number I a)
      (fun d _ ↦ U.w_number d a)
      (by rw [← h.sheet_image hg]; exact h.prism (image_rectRule h.system hg _) h.bar)
      (fun _ hd ↦ h.sheet_strict hg a hd)

theorem dust_ok {g} (hv : U.Velvet g) : (U.dust I g).OK where
  toCollectiveOK := h.crew_ok ha
  ruler := h.reading_fold.ruler h.system hv
  cloud r := elig_fold (hv.rect r)

end Clear
end Raw

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
