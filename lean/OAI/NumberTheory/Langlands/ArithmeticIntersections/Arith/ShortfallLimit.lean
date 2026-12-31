module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Options

/-! # Shortfall tends to zero -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open Filter Topology

variable {R : Arith} [Coherent R]

private theorem shortfall_bundle (L : R.Bundle) :
    Tendsto (fun t => R.shortfall t L.obj) atBot (𝓝 0) := by
  have hr : Ranked.rk (⊤ : L.Cut) = R.rk L.obj :=
    ((len _).sb_top _).trans (R.rank_iso L.iso.symm)
  have hd : L.degree.total = R.deg L.obj := by
    change (L.d ⊤).toReal = L.deg
    simp
  have h := L.degree.tendsto_profit_atBot.sub_const (R.deg L.obj)
  rw [hd,sub_self] at h
  refine h.congr' (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [hr, shortfall, L.call_eq_profit, net]
  ring

theorem tendsto_shortfall (X : R.C) : Tendsto (fun t => R.shortfall t X) atBot (𝓝 0) := by
  obtain ⟨Y,f,b,hf⟩ := R.cover' X
  have : IsBundle Y := ⟨b⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (shortfall_bundle (Bundle.of Y)) (fun _ => R.shortfall_nonneg ..)
    (fun _ => R.shortfall_epi _ hf)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
