module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Swatch
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Chart

/-!
# Costs of the arithmetic slice
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pad

open Studio

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
variable [MeasurableSpace K] [BorelSpace K]

/-- Axis-slice embedding (additive). -/
def bench : (ℕ →₀ Pole K) →+ Cost (Pole K) := AddMonoidHom.inl _ _

lemma bench_single (x) (a : Pole K) : bench (Finsupp.single x a) = poi x a := rfl

namespace Chart

variable (w : Widths) {A : Chart (Pole K)}
variable (ha : A.width = Pole.width) (d : ℕ →₀ Pole K)

include ha

lemma wide_bench (i) : A.wide w (.inl i) (bench d) = boxWidth w.b d i := by
  rw [wide, gw_inl, ha]; rfl

lemma vol_bench : A.vol w (bench d) = boxVol w.b d := by
  unfold vol boxVol
  trans ∏ᶠ i ∈ Set.range Sum.inl, A.factor w i (bench d)
  · rw [finprod_mem_def]
    apply finprod_congr
    rintro (i | i)
    · rw [Set.mulIndicator_of_mem (Set.mem_range_self i)]
    · rw [Set.mulIndicator_of_notMem (by simp), factor, wide, gw_inr]
      change max (w.l i.2 + (0 + 0)) 0 / w.l i.2 = 1
      rw [add_zero, add_zero, max_eq_left (w.l_pos _).le, div_self (w.l_pos _).ne']
  · rw [finprod_mem_range Sum.inl_injective]
    exact finprod_congr fun i => by rw [factor, wide_bench w ha]; rfl

end Chart

end OAI.NumberTheory.Langlands.BlochKato.TP.Pad
