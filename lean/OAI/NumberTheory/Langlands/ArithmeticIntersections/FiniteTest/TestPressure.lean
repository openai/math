module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.FiniteTest.TestPair
public import OAI.NumberTheory.Langlands.Degree.ProfitLeft
public import OAI.NumberTheory.Langlands.Degree.OptCharges

/-!
# Additional pressure at a probe
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.FiniteTest

open scoped Ac


open TimeGroup Arith Filter
open scoped NNReal

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G]
  {R : Arith} {P : PrimePlaces R} {s : Sample P G} {m : ℝ}
  {k : KernelSource R G} {A : R.Bundle} {w : ℝ}

variable [R.Ambient] [T2Space G] [SecondCountableTopology G] [KernelAPI] (hk : k.Good s m) (ha : A.Neutral) (hw : 0 ≤ w) {e : Request G A → ℝ}
  (h : Estimates k s A e)

include hw ha h hk

/-- Near-max bounds for the sample, including two fixed probe variants. -/
theorem probe (he : Small s e)
    {J : CutTilt A.Cut} (hJ : J.Uses (s.Core A))
    {x : A.Cut} (hx : s.Core A x) (opt : (A.degree + J.charges).IsOpt (-w) x)
    (f : Profile G) {δ : ℝ} (hδ : 0 < δ) :
    let D := A.degree + J.charges
    ∃ p : Placement G A, p.trial.Splits J ∧
      rk (p.cut k s w) / k.mult < D.profit (-w) + 3*δ ∧
      rk (p.cut k s w ⊓ k.test s w A ⊥ f 1) / k.mult <
        D.profit (-w + f.mass) + 3*δ ∧
      D.profit (-w) - δ - f.mass * e ⟨x,f⟩ ≤
        rk (p.cut k s w ⊓ k.test s w A x f 1) / k.mult := by
  dsimp only
  obtain ⟨q,hq,h₀,h₁,-⟩ := he.subdivide_small hJ univ_mem A.rank hδ
  let i : Request G A := ⟨⊥,f⟩
  obtain ⟨p,hp,b,c⟩ := h.upper_pair hk ha hw (hq.valid hJ) i
    (hk.sample.action.core_bot ha) hδ
  subst q
  refine ⟨p,hq,?_,?_,?_⟩
  · refine lt_of_lt_of_le b ?_
    rw [Trial.bound,Trial.value,hq.charges]
    linarith only [h₀,h₁]
  · refine lt_of_lt_of_le c ?_
    have zero : e i = 0 := he.clear i A.d_bot
    rw [Trial.bound,Trial.value,Trial.tilt_cons,Degree.add_charges_penalize,
      hq.charges, Trial.error_cons, zero, mul_zero, zero_add, Trial.squares_cons,
      ite_eq_left (show i.target = ⊥ from rfl),zero_add]
    change (Degree.penalize _ ⊥ i.mass).profit _ + _ + _ + _ ≤ _
    rw [Degree.profit_penalize_bot, show (i.mass : ℝ) = f.mass from rfl]
    linarith only [h₀,h₁]
  · let j : Request G A := ⟨x,f⟩
    have l := h.lower hw (⟨j,1⟩ :: p) (Trial.Valid.cons_iff.mpr ⟨hx,hq.valid hJ⟩)
    rw [inf_comm]
    refine le_trans ?_ l
    rw [Placement.trial_cons,Trial.value,Trial.error_cons,Trial.tilt_cons,
      Degree.add_charges_penalize,hq.charges]
    rw [show j.target = x from rfl,show (j.mass : ℝ) = f.mass from rfl]
    exact (by linarith only [h₀, Degree.profit_le_penalize_of_opt opt j.mass])

end OAI.NumberTheory.Langlands.ArithmeticIntersections.FiniteTest
