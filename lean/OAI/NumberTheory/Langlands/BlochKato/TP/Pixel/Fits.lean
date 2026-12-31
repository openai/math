module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.LiftObs

/-!
# Pixel: stock allocation

P9 TP.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pixel

set_option linter.unusedSectionVars false

open Real TimeGroup Set Filter _root_.Topology
open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]


variable {B : Type} [Fintype B]

structure Fits (l : LieQuotient K) (A T : ℝ) (P : Profile K)
    (α : B → TimeGroup K → ℝ) : Prop where
  high : 100 ≤ T
  bound : Bound l A A T P
  cost : Fintype.card B * (P.mass + P.moment) ≤ exp T
  cap (b) : ∃ C, Readable l C (α b) ∧ capObs C A ≤ exp T

variable {l : LieQuotient K} {A T : ℝ} {P : Profile K} {α : B → TimeGroup K → ℝ}

def Fits.stock (h : Fits l A T P α) (o : Option ℝ) : Stock K B where
  T := T
  high := h.high
  P := P
  l := l
  A := A
  bound := h.bound
  f x b := tint o (α b) x
  cont := continuous_pi fun b => continuous_tint (h.cap b).choose_spec.1.continuous _
  cost := h.cost
  rate x y X e px py := by
    refine (dist_pi_le_iff (by positivity)).mpr fun b => ?_
    obtain ⟨_,r,c⟩ := h.cap b
    exact (r.tint_rate _ _ _ _ e (h.bound.region _ px) (h.bound.region _ py)).trans
      (mul_le_mul_of_nonneg_right c (by positivity))

lemma fits_large (h : GentleAt l P) (a : ∀ b, Letter l (α b)) :
    ∃ A, ∀ᶠ T in atTop, Fits l A T P α := by
  obtain ⟨a₀,H,L,p⟩ := h
  let A := max a₀ H
  have cap : ∀ᶠ T in atTop, ∀ b, ∃ C,
      Readable l C (α b) ∧ capObs C A ≤ exp T := by
    refine eventually_all.mpr fun b => ?_
    obtain ⟨C,r⟩ := a b
    filter_upwards [tendsto_exp_atTop.eventually (eventually_ge_atTop (capObs C A))]
      with T hT using ⟨_,r,hT⟩
  refine ⟨A,?_⟩
  filter_upwards [eventually_ge_atTop 100, eventually_ge_atTop L,
    tendsto_exp_atTop.eventually (eventually_ge_atTop
      (Fintype.card B * (P.mass + P.moment))), cap]
    with T t u c d
  exact ⟨t,p.mono (le_max_left ..) (le_max_right ..) u,c,d⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Pixel
