module

public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.ReelCrop
public import OAI.NumberTheory.Langlands.BlochKato.World.HighFlat
import OAI.NumberTheory.Langlands.MegaLaws
import OAI.NumberTheory.Langlands.RawPP.Height.CutHeight
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotPack
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Chart.ChartReindex
import OAI.NumberTheory.Langlands.BlochKato.Inset.InsetGen
import OAI.NumberTheory.Langlands.BlochKato.Convolution.Grammar

/-!
# Labeled sample journeys
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace World.Booth

open scoped Pointwise
open Descent Section Fam

open ArithmeticIntersections Packet Mark Section

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} {W : World C k B E r s} [HaveMarker]
  {T : Surface (C.G k)}

variable (b : W.Booth T) (i : Bool)

local notation "G" => C.G k
local notation "J" => Chart G Early
local notation "X" => Cut W.fresh.space

namespace ReelFilm

variable {b i} {u : Set Wire} {d c : ℝ} {x : b.F}
  {v : Chart (C.G k) Early → Cut W.fresh.space} {a : W.mega.space.pred Mat.one}
  (f : b.ReelFilm i u d c x v a)
include f

variable (p : T.Bad) {t : ℝ} (ht : 0 ≤ t)
include ht

local notation "ℓ" => logPrime p.val
local notation "D" => T.far i p
local notation "B₀" => b.spines.solid p.val (t*ℓ)
local notation "v₀" => fun P => v P ⊓ B₀ P
local notation "M" => negativeStrip i D x t
local notation "d₀" => (t*ℓ + d)

variable [W.slots.DetectionLaws] [W.slots.DivisorAlgebra]
  [b.F.Sound] [BasicAPI] [AxisAPI] [OrdinaryAPI]

theorem path :
    ∃ s, u ⊆ s ∧ b.FilmPath i s d₀ (T.solid p.val d₀) M (v₀) := by
  obtain ⟨w,l,q⟩ := b.studio.loc.model M
  have j : u ⊆ u ∪ w := Set.subset_union_left
  have n := f.near.union l
  have m := q.mono (Set.subset_union_right (s := u))
  have h := (T.solid p.val).monotone (le_add_of_nonneg_right (a := t*ℓ) f.nonneg)
  have g := f.glass p ht
  rw [Cube, far_solid] at g
  have z := mul_nonneg ht (logPrime_pos p.val).le
  have d' : d ≤ d₀ := le_add_of_nonneg_left z
  refine ⟨_, j, {
    near := n
    base := m
    nonneg := (T.solid _).nonneg (f.nonneg.trans d')
    small := by simp
    glass := g.mono ((T.axis i).monotone h) (by simp)
    cap := fun _ => inf_le_right.trans (Slots.Divisor.monotone _ (b.spines.mono h))
    eval := fun r₁ r₂ => f.cut_eval p ht
      (FilmPath.restrict j le_rfl r₁) (FilmPath.restrict j le_rfl r₂)
      (FilmPath.apart r₁.1 r₂.1 n (FilmPath.base_val m))
    gen := ?_ }⟩
  intro P Q r₁ r₂
  simp only [Cut.map_inf]
  refine Convolution.Generated.inf
    ((f.gen (FilmPath.restrict j d' r₁) (FilmPath.restrict j d' r₂)).mono j) ?_
  rw [Spines.solid, ← b.extends_axis, ← b.extends_axis]
  exact Inset.gen_divisor ..

theorem visit [LMS.CompletionTheory.{0}] :
    b.Visits i p M (W.mega.sun (W.spec p.val) a (t*ℓ)) := by
  obtain ⟨s,j,h⟩ := f.path p ht
  have z := mul_nonneg ht (logPrime_pos p.val).le
  refine ⟨s, d₀, v₀, (W.spec p.val).strip 0 (t*ℓ) _ (W.mega.repCut a),
    ⟨h, ?_⟩, by rw [Mega.pt_sun, Mega.sunPt, max_eq_left z]⟩
  intro P H x' l g
  constructor
  · simp only [high_inf]
    have e : W.high (B₀ P.chart) = b.ambient.solid p.val (t*ℓ) P.chart := by
      rw [high, Spines.solid, ← b.extends_axis, Chart.reindex_chart]; rfl
    rw [e]
    have p₁ := FilmPath.restrict j (le_add_of_nonneg_left z) x'
    have mh := b.stagePayload.mds.obj_chart P
    apply Data.AxLabel.strip z ((le_add_of_nonneg_right f.nonneg).trans l)
    · have q := W.high_has _ (f.has p₁)
      rw [Chart.reindex_chart, mh] at q
      exact Cut.le_axis.mp q.2
    · have q := (b.ambient.solid p.val (t*ℓ)).has P.chart
      rw [mh] at q
      exact Cut.le_axis.mp q.2
    exact Data.AxLabel.scans (f.spark p₁) (W.high_flat _) (Cut.place_le_place.mpr le_top)
  · rw [h.high_rank x', negativeStrip_cost (T.far_nonneg i p) (T.deg_far_pos i p) ht,
      f.generic, far_solid, Surface.deg_axis, wp_self, Surface.mass_solid,
      Arith.Specialization.rank_strip, min_eq_left z]
    simp [Arith.width, max_eq_left z, W.full.rank_repCut]

omit ht in
theorem samples [LMS.CompletionTheory.{0}] :
    b.Samples i p (b.Visits i p) x a := fun _ h => f.visit p h

end ReelFilm
end World.Booth
end OAI.NumberTheory.Langlands.BlochKato
