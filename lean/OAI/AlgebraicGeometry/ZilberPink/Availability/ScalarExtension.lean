module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.FlagCalculus
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Comparison

/-! Tape controls for field extensions. -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups Matrix
open scoped Kronecker

open Function PeriodBounds
open FlagInterpolation MarkedSystems.FormalFlags

variable {K L : Type} [Field K] [Field L]
variable {i j : Type} {F : ModuleFlag K i} {m : ℕ}

lemma good_of_fits (h : Fits m F) : F.Good :=
  ⟨h.anti,⟨_,h.lo⟩,⟨_,h.hi⟩⟩

lemma finite_flag (h : F.Good) : OAI.NumberTheory.PadicHodge.FiniteFiltration F :=
  ⟨h.anti,h.bot,h.top⟩

lemma fits_of_good (h : F.Good) : ∃ m, Fits m F := by
  obtain ⟨a,ha⟩ := h.top
  obtain ⟨b,hb⟩ := h.bot
  refine ⟨a.natAbs + b.natAbs,h.anti,?_,?_⟩
  · apply top_unique; rw [← ha]; exact h.anti (by omega)
  · apply bot_unique; rw [← hb]; exact h.anti (by omega)

variable [Fintype i] [Fintype j] (σ : K →+* L)

-- As scale_good
lemma fits_scale : Fits m (F.vecScale σ) ↔ Fits m F := by
  constructor
  · intro h
    exact ⟨fun _ _ e => (vecSpan_le_vecSpan_iff σ).mp (h.anti e),
      vecSpan_injective σ (h.lo.trans (vecSpan_top σ).symm),
      vecSpan_injective σ (h.hi.trans (vecSpan_bot σ).symm)⟩
  · intro h
    refine ⟨fun _ _ e => vecSpan_mono σ (h.anti e),?_,?_⟩ <;>
      simp [ModuleFlag.vecScale,h.lo,h.hi]

lemma maps_scale {G : ModuleFlag K j} {f : Matrix j i K} :
    Maps (F.vecScale σ) (G.vecScale σ) (f.map σ) ↔ Maps F G f := by
  rw [← push_le, ← push_le]
  change ModuleFlag.map _ _ ≤ _ ↔ _
  rw [← ModuleFlag.scale_map]
  exact forall_congr' fun _ => vecSpan_le_vecSpan_iff σ

lemma shows_scale [DecidableEq i] {A : Matrix i i K} {d} (h : Shows F d A) :
    Shows (F.vecScale σ) d (A.map σ) := by
  obtain ⟨u,e⟩ := h
  refine ⟨u.map σ.mapMatrix,?_⟩
  rw [← e]
  exact (ModuleFlag.scale_frame ..).symm

lemma ht_scale (h : F.Good) : ht (F.vecScale σ) = ht F := by
  classical
  obtain ⟨_,_,a⟩ := exists_shows (finite_flag h)
  rw [(shows_scale σ a).ht, a.ht]

end OAI.AlgebraicGeometry.ZilberPink.Availability
