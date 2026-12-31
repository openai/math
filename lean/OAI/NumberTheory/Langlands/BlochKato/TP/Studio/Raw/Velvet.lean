module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Raw.SheetOps
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Ruler

/-!
# The envelope ruler condition
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Function Scale
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
variable {E : ℕ → Point} {s : ℕ → ℝ≥0∞} {κ : ℕ → Cardinal.{0}}
variable {P : Packets K} {b : ℕ → ℝ} {T : Point.Transfer E Scale.uf.ultra s κ}
variable {U : Raw P b T} {I : ℕ → Type}

namespace Raw

/-- Ruler laws are asked only on rectangular grid gauges. -/
structure Velvet (U : Raw P b T) (g : HR → Grid.Gauge U.system) : Prop where
  rect (r) : (g r).RectRule
  ruler {I d} : (P.space b).rectDomain I d →
    Ruler (U.number I) (U.system.w d) (fun r ↦ (g r).val d)

/-- Interpretation preserving the rectangular gauge calculus. -/
structure Reading (U : Raw P b T) {V : Type} [AddCommGroup V] [Module T.target.R V]
    (hz : HZ →+* Module.End T.target.R V)
    (f : Grid.Gauge U.system → Submodule T.target.R V) : Prop where
  mono {g l : Grid.Gauge U.system} : g.RectRule → l.RectRule →
    (∀ {I d}, (P.space b).rectDomain I d → g.val d ≤ l.val d) → f g ≤ f l
  meet {g l : Grid.Gauge U.system} : g.RectRule → l.RectRule → f (g.meet l) = f g ⊓ f l
  join {g l : Grid.Gauge U.system} : g.RectRule → l.RectRule → f (g.join l) = f g ⊔ f l
  image {g : Grid.Gauge U.system} : g.RectRule → ∀ a, f (g.image a) = (f g).map (hz a)
  preimage {g : Grid.Gauge U.system} : g.RectRule → ∀ a,
    f (g.preimage a) = f U.full ⊓ (f g).comap (hz a)

theorem Reading.ruler {V : Type} [AddCommGroup V] [Module T.target.R V]
    {hz : HZ →+* Module.End T.target.R V} {f}
    (h : U.Reading hz f) (ok : U.system.OK)
    {g} (v : U.Velvet g) : Ruler hz (f U.full) (fun r ↦ f (g r)) where
  hz_mem a z hz' := by
    have hm := h.mono (Grid.Gauge.image_rectRule ok U.full_rectRule a) U.full_rectRule
      (fun hd ↦ Submodule.map_le_iff_le_comap.mpr (fun _ hx ↦ (v.ruler hd).hz_mem a hx))
    rw [h.image U.full_rectRule] at hm
    exact hm ⟨_, hz', rfl⟩
  le r := h.mono (v.rect _) U.full_rectRule fun hd ↦ (v.ruler hd).le r
  clip r := le_antisymm
    (h.mono (v.rect _) (v.rect _) (fun hd ↦ ((v.ruler hd).clip r).le))
    (h.mono (v.rect _) (v.rect _) (fun hd ↦ ((v.ruler hd).clip r).ge))
  small {r s' c a} _ hr hs hc hb hx := by
    have hm := h.mono (Grid.Gauge.image_rectRule ok (v.rect r) a) (v.rect s')
      (fun hd ↦ Submodule.map_le_iff_le_comap.mpr (fun _ hy ↦
        (v.ruler hd).small hr hs hc hb hy))
    rw [h.image (v.rect _)] at hm
    exact hm ⟨_, hx, rfl⟩
  reflect {a} ha r hr _ hx hx' := by
    have hm := h.mono (Grid.Gauge.preimage_rectRule (v.rect (a.intReal * r)) a) (v.rect r)
      (fun hd _ hy ↦ (v.ruler hd).reflect ha hr hy.1 hy.2)
    rw [h.preimage (v.rect _)] at hm
    exact hm ⟨hx, hx'⟩
  cover {a} ha x hx := by
    have he := Grid.Gauge.image_rectRule ok U.full_rectRule a
    have hm : f U.full ≤ f (g a.intReal) ⊔ (f U.full).map (hz a) := by
      rw [← h.image U.full_rectRule, ← h.join (v.rect _) he]
      apply h.mono U.full_rectRule (Grid.Gauge.join_rectRule ok (v.rect _) he)
      intro _ _ hd z hz'
      obtain ⟨y, hy, hzy⟩ := (v.ruler hd).cover ha hz'
      exact Submodule.mem_sup.mpr ⟨_, hzy, _, ⟨y, hy, rfl⟩, sub_add_cancel ..⟩
    obtain ⟨z, hz', _, ⟨y, hy, rfl⟩, rfl⟩ := Submodule.mem_sup.mp (hm hx)
    exact ⟨y, hy, by simpa⟩
  gap {p} hp := by
    have he := Grid.Gauge.image_rectRule ok U.full_rectRule (Level p)
    rw [levelImage, ← h.image U.full_rectRule, ← h.meet (v.rect _) he]
    exact h.mono (Grid.Gauge.meet_rectRule (v.rect _) he) (v.rect _) (fun hd ↦ (v.ruler hd).gap hp)
  sync {p q} hp hq := by
    have he := Grid.Gauge.image_rectRule ok U.full_rectRule (Level p)
    rw [levelImage, levelImage, ← h.image U.full_rectRule, ← h.image U.full_rectRule,
      ← h.meet (v.rect _) he]
    exact h.mono (Grid.Gauge.meet_rectRule (v.rect _) he)
      (Grid.Gauge.image_rectRule ok U.full_rectRule _) (fun hd ↦ (v.ruler hd).sync hp hq)

theorem Clear.reading_sheet [Grid.Theory] (h : U.Clear I) :
    U.Reading (U.number I) (U.sheet I) where
  mono := h.sheet_mono
  meet := h.sheet_meet
  join := h.sheet_join
  image := h.sheet_image
  preimage := h.sheet_preimage

end Raw

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
