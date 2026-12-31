module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Raw.Clear.Sheet

/-!
# Naturality for common batch changes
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

variable {V : Raw P b T}

theorem full_rows (x : ℕ) (L : U.system.License V.system) :
    U.full.Rows V.full (P.space b).rectDomain x L := by
  intro I d e hd _ δ f h z w hz heq
  refine Grid.System.mem_w.mpr ?_
  filter_upwards [(P.world b T).pull hd.1.high, (P.world b T).pull h,
    Grid.System.mem_w.mp hz, heq] with ω hhigh hf hz heq i
  rw [heq i, (hf i).1]
  exact (hf i).2.2 _ (hhigh i).1 (hz i)

theorem full_sums (U : Raw P b T) (k) :
    U.full.Sums U.full (P.space b).rectDomain k := by
  intro I J d e hd _ q h z w hz heq
  refine Grid.System.mem_w.mpr ?_
  filter_upwards [(P.world b T).pull h, Grid.System.mem_w.mp hz, heq]
    with ω h hz heq j
  have := hd.1.finite (T.idx ω)
  let := Fintype.ofFinite (I (T.idx ω))
  rw [heq j, finsum_eq_sum_of_fintype]
  apply Submodule.sum_mem
  intro i _
  by_cases hq : q _ j i = 0
  · rw [hq, zero_smul]; exact Submodule.zero_mem _
  rw [← (h j).2 i hq]
  exact zsmul_mem (hz i) _

namespace Clear

variable [Grid.Theory] (h : U.Clear I) {g : Grid.Gauge U.system}
include h

theorem sheet_rows (hV : V.Clear I) (hg : g.RectRule)
    {l : Grid.Gauge V.system} (hl : l.RectRule) {x L}
    (hr : g.Rows l (P.space b).rectDomain x L)
    {a : HP I K} {δ} (ha : 0 ≤ a) (hδ : Draw a δ)
    {f : ∀ n, I n → (U.M n →ₗ[(E n).R] V.M n)}
    (hf : ∀ᶠ n in Scale.uf.f, ∀ i, L n (δ n i) (f n i) ∧
      U.system.Carries V.system n x (δ n i) (f n i)) :
    U.sheet I g ≤ (V.sheet I l).comap
      (T.flock (M := fun n _ ↦ U.M n) (N := fun n _ ↦ V.M n) f) := by
  intro z hz
  obtain ⟨d, hd, hz⟩ := (h.mem_sheet hg).mp hz
  have he := hd.mark (i := x) h.bar ha
  refine val_le_sheet l he ?_
  refine (Grid.Theory.results _).rows h.system hV.system hg hl hr (h.good hd) (h.good he)
    δ f ?_ hz (T.rep_flock f z)
  filter_upwards [((draw d).add (hδ.mark x)).eventually, hf] with n h hf i
  exact ⟨h i, hf i⟩

theorem sheet_mult (hg : g.RectRule) {l : Grid.Gauge U.system}
    {L} (hm : g.lift.Mult l.lift L)
    {r : ∀ n, I n → ℤ} (hr : ∀ᶠ n in Scale.uf.f, ∀ i, L n (r n i))
    {z w : U.ambient I} (hz : z ∈ U.sheet I g)
    (hw : ∀ᶠ ω in T.env, ∀ i, T.rep w ω i = r _ i • T.rep z ω i) :
    w ∈ U.sheet I l := by
  obtain ⟨d, hd, hz⟩ := (h.mem_sheet hg).mp hz
  exact val_le_sheet l hd (hm (h.good hd) r hr hz hw)

theorem sheet_sums (hg : g.RectRule) {l : Grid.Gauge U.system} (hl : l.RectRule)
    {k} (hs : g.Sums l (P.space b).rectDomain k)
    {q : ∀ n, I n → I n → ℤ}
    (hq : ∀ᶠ n in Scale.uf.f, ∀ j, (∑ᶠ i, |q n j i|) ≤ k n)
    {z w : U.ambient I} (hz : z ∈ U.sheet I g)
    (hw : ∀ᶠ ω in T.env, ∀ j, T.rep w ω j = ∑ᶠ i, q _ j i • T.rep z ω i) :
    w ∈ U.sheet I l := by
  obtain ⟨d, hd, hz⟩ := (h.mem_sheet hg).mp hz
  obtain ⟨e, he, hde, eq⟩ := h.uniform d
  refine val_le_sheet l he ((Grid.Theory.results _).sums h.system hg hl hs (h.good he)
    (h.good he) q ?_ (h.val_mono hg hd he hde hz) hw)
  filter_upwards [hq, eq] with n hq eq j
  exact ⟨hq j, fun i _ ↦ eq i j⟩

end Clear

end Raw

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
