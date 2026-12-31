module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Shine

/-!
# Data for ghost pieces
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Pad Light
open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
variable [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable (χ : Rates K)
variable (v : Place ℚ)

variable (a b : ℝ)
variable {σ : Type}
variable (e : σ → Echo K)

structure Tales : Prop where
  ha : 0 ≤ a
  hb : 0 ≤ b
  chamber (j) : (e j).Chamber χ v
  plateau (j) : MaxPlateau (e j).P v a b

abbrev Role := ∀ j, (e j).I

/-- Extra seams. -/
abbrev thread {T : Type} (f : Profile K → T) (i : Role e) (n : ℕ) (j : σ) :=
  f ((e j).deep (i j) n)

namespace Tales

variable {χ v a b e} (g : Tales χ v a b e)
include g

lemma restrict {a' b' : ℝ} (ha : 0 ≤ a') (hb : 0 ≤ b') (wa : a' ≤ a) (wb : b' ≤ b) :
    Tales χ v a' b' e := by
  refine ⟨ha, hb, g.chamber, fun j => ?_⟩
  obtain ⟨hp, r, hr⟩ := g.plateau j
  exact ⟨hp, r, fun c hc => (max_le_max wa
    (div_le_div_of_nonneg_right wb (TimeGroup.scale_pos c).le)).trans (hr c hc)⟩

variable [Finite σ]

lemma split {E : Point} {G : Type} [AddCommGroup G] [Module E.R G]
    {D : Type} [AddCommGroup D] {p : Film K E G D} (hp : p.Ghost χ) :
    p.Split v (coin K v a) (coin K v b) e :=
  hp.split g.ha g.hb g.chamber g.plateau

lemma stretch (i : Role e) (n : ℕ) (δ : ℝ≥0) (hδ : 0 < δ) :
    ∃ m, ∀ j, (e j).deep (i j) n ≤ δ • (e j).deep (i j) m := by
  choose l hl using fun j => (g.chamber j).stretch (i j) n (δ⁻¹)
  obtain ⟨m, hm⟩ := (Set.finite_range l).bddAbove
  refine ⟨m, fun j x => ?_⟩
  have ht := (hl j).trans ((g.chamber j).mono (i j) (hm (Set.mem_range_self j))) x
  rw [Profile.smul_apply, NNReal.coe_inv] at ht
  rw [Profile.smul_apply]
  exact (inv_mul_le_iff₀ (by exact_mod_cast hδ)).mp ht

end Tales

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
