module

public import OAI.NumberTheory.BSD.C09.Relax.Defs

/-!
# Compatibility at a limit

The map of rank lattices need not be surjective here. This is useful
to share arguments about various kinds of limits.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD
open HeckeWeil.AR Filter
open scoped Topology

variable {I : Type*} {L : I → Type*} {M : Type*}
  [∀ i, RankLat (L i)] [RankLat M]
  (U : Ultrafilter I) (k : I → ℝ)
  (D : ∀ i, Degree (L i)) (E : Degree M)
  (q : (∀ i, L i) → M)

/-- Rank only. See `RLim` when surjective. -/
structure RankCompat : Prop where
  nonneg : ∀ᶠ i in (U : Filter I), 0 ≤ k i
  lim_bot : q (fun _ => ⊥) = ⊥
  lim_top : q (fun _ => ⊤) = ⊤
  lim_inf (x y) : q (fun i => x i ⊓ y i) = q x ⊓ q y
  lim_sup (x y) : q (fun i => x i ⊔ y i) = q x ⊔ q y
  tendsto_len (x) : Tendsto (fun i => k i * len (x i)) U (𝓝 (len (q x)))

/-- Also upper bound for degree. -/
structure Degree.UpperLim : Prop extends RankCompat U k q where
  upper {x : ∀ i, L i} {t : ℝ} : Pays U k D x t → ↑t ≤ E.extd (q x)

variable {U k D E q} {r : RLim U k L M}

lemma RLim.rankCompat (r : RLim U k L M) : RankCompat U k r.lim :=
  ⟨r.nonneg, r.lim_bot, r.lim_top, r.lim_inf, r.lim_sup, r.tendsto_len⟩

lemma RLim.Relax.upperLim (h : r.Relax D E) : Degree.UpperLim U k D E r.lim :=
  ⟨r.rankCompat, h.upper⟩

namespace RankCompat

variable (h : RankCompat U k q)
include h

lemma tendsto_gap (x y) : Tendsto (fun i => k i * gap (x i) (y i)) U
    (𝓝 (gap (q x) (q y))) := by
  simp only [gap_eq, ← h.lim_inf, mul_sub]
  exact (h.tendsto_len x).sub (h.tendsto_len _)

lemma tendsto_total : Tendsto (fun i => k i * total (L i)) U (𝓝 (total M)) := by
  simpa [h.lim_top] using h.tendsto_len (fun _ => ⊤)

lemma lim_mono {x y} (he : ∀ᶠ i in (U : Filter I), x i ≤ y i) : q x ≤ q y := by
  rw [← gap_eq_zero]
  apply tendsto_nhds_unique (h.tendsto_gap ..)
  refine tendsto_const_nhds.congr' (he.mono fun i hi => ?_)
  change 0 = _ * _
  rw [gap_of_le hi, mul_zero]

lemma lim_congr {x y} (he : ∀ᶠ i in (U : Filter I), x i = y i) : q x = q y :=
  le_antisymm (h.lim_mono (he.mono fun _ => le_of_eq))
    (h.lim_mono (he.mono fun _ => ge_of_eq))

end RankCompat
end OAI.NumberTheory.BSD
