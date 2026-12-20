module
public import OAI.NumberTheory.BSD.RADCOM.Pressure.TensorTask
import OAI.NumberTheory.BSD.RADCOM.Pressure.TensorEst
import OAI.NumberTheory.BSD.RADCOM.Pressure.PinLimit
import OAI.NumberTheory.BSD.RADCOM.Pressure.Hard
import OAI.NumberTheory.BSD.RADCOM.Pressure.Cap
import OAI.NumberTheory.BSD.RADCOM.Pressure.Reindex
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.CohLaw
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.BundleLaw
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Slope
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawConv

/-!
# Reducing the tensor pressure formula to slopes

In fact we need only an operator on pressures, with an acting slope law;
it need not come from a geometric tensor product.
-/

namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet OAI.NumberTheory.HeckeWeil.AR MeasureTheory Filter
open scoped Topology

public section
/-- Input to PCylinder. -/
structure PSlopeAction (W : Coh) (S A B : W.C.Ob) (f : W.G.Cut → W.G.Cut) : Prop where
  spectator : W.Bundle S
  source : W.Bundle A
  target : W.Bundle B
  len_apply {X} (hx : X ≤ (W.η.ob A).full) : len (f X) = W.r S * len X
  slope_fin {n : ℕ} {p : Pens (Fin n) W.G.Cut} (hp : p.Nonneg)
    (hle : ∀ i, p.tgt i ≤ (W.η.ob A).full) :
    ((W.D B).penalize (p.map f)).slope = W.slope S * ((W.D A).penalize p).slope
end

variable {W : Coh} [W.Metric] {S A B : W.C.Ob} {f : W.G.Cut → W.G.Cut}
  {ι : Type*} [Fintype ι] {p : Pens ι W.G.Cut}


private lemma integralNeutral (h : W.Neutral S) (F : ℝ → ℝ) :
    ∫ z, F z ∂(W.slope S).μ = W.r S * F 0 := by
  rw [h.slope_eq, SLaw.μ_scale, SLaw.μ_one, integral_smul_nnreal_measure, integral_dirac,
    NNReal.smul_def, Real.coe_toNNReal _ (show 0 ≤ W.r S from LenZero.nonneg _), smul_eq_mul]

namespace PSlopeAction
variable (c : W.PSlopeAction S A B f)
include c

section
variable (hp : p.Nonneg) (hle : ∀ i, p.tgt i ≤ (W.η.ob A).full)
include hp hle

omit [W.Metric] in
private lemma slope :
    ((W.D B).penalize (p.map f)).slope = W.slope S * ((W.D A).penalize p).slope := by
  have := c.slope_fin (hp.reindex (Fintype.equivFin ι).symm) (fun _ => hle _)
  rwa [Pens.map_reindex, Deg.penalize_reindex_equiv, Deg.penalize_reindex_equiv] at this

private lemma whole (t : ℝ) :
    (W.D B).P (p.map f) t = ∫ z, (W.D A).P p (t + z) ∂(W.slope S).μ := by
  rw [Deg.P, ← (c.target.fullOn.penalize (hp.map f)).call,
    c.slope hp hle, SLaw.call_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  change _ = (W.D A).P p (t + z)
  rw [Deg.P, ← (c.source.fullOn.penalize hp).call]
  rw [neg_add']

private lemma hard {X} (hx : X ≤ (W.η.ob A).full) (t : ℝ) :
    ((W.D B).restrict (· ≤ f X)).P (p.map f) t =
      ∫ z, ((W.D A).restrict (· ≤ X)).P p (t + z) ∂(W.slope S).μ := by
  refine tendsto_nhds_unique (c.target.good.closedLaw.tendsto_P_push (hp.map f)
    ⟨_, c.target.good.bot, bot_le⟩ t)
    ((c.source.good.tendsto_integral_P_push _ hp X t).congr' ?_)
  filter_upwards [eventually_ge_atTop 0] with w hw
  rw [← Pens.map_push]
  exact (c.whole (hp.push hw X) (by rintro (i|i); exact hle i; exact hx) t).symm

private lemma formula : W.PFormula S A B f p where
  slope := c.slope hp hle
  whole := c.whole hp hle
  neutral h t := by rw [c.whole hp hle, integralNeutral h, add_zero]
  le t u := by
    rw [c.whole hp hle, ← c.spectator.slope_mass, ← c.spectator.slope_call]
    exact c.source.good.feasible.integral_P_le
      (fun _ h => c.source.fullOn.le h) _ _ _ _
  dev t x := by
    rw [c.whole hp hle, ← c.spectator.slope_mass]
    exact c.source.good.feasible.dev_integral_P
      (fun _ h => c.source.fullOn.le h) _ _ _ _
  hard := c.hard hp hle
  hard_neutral h _ hx t := by rw [c.hard hp hle hx, integralNeutral h, add_zero]

end

section
variable {X : W.G.Cut} (hx : X ≤ (W.η.ob A).full)
include hx

private lemma single {w : ℝ} (hw : 0 ≤ w) :
    W.PFormula S A B f (.single w X) :=
  c.formula ((Pens.single_nonneg ..).mpr hw) (fun _ => hx)

private lemma pin_dev (t : ℝ) (ht : 0 ≤ t) :
    |(W.D B).pinCost (f X) t t - W.r S * (W.D A).pinCost X t t| ≤
      W.r A * (W.slope S).dev 0 := by
  have := (c.single hx (add_nonneg ht ht)).dev t 0
  rw [Pens.map_single, add_zero, abs_sub_comm] at this
  rw [Deg.pinCost, Deg.pinCost, c.len_apply hx]
  convert this using 2
  ring

private lemma reg_iff (h : 0 < W.r S) : W.Reg B (f X) ↔ W.Reg A X := by
  let K := W.r A * (W.slope S).dev 0
  constructor
  · intro r
    refine ((c.source.good.closedLaw.pinCost_diag_le_iff
      (c := (-(W.D B).deg (f X) + K) / W.r S)).mp ?_).1
    intro t ht
    rw [le_div_iff₀' h]
    dsimp only [K]
    linarith [(abs_le.mp (c.pin_dev hx t ht)).1,
      c.target.good.feasible.pinCost_le_neg r t t]
  · intro r
    refine ((c.target.good.closedLaw.pinCost_diag_le_iff
      (c := K + W.r S * (-(W.D A).deg X))).mp ?_).1
    intro t ht
    exact (sub_le_iff_le_add.mp (abs_le.mp (c.pin_dev hx t ht)).2).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (c.source.good.feasible.pinCost_le_neg r t t) h.le))

private lemma facts : W.CylinderFacts S A B f X where
  pinCost h t s hts := by
    have := (c.single hx hts).neutral h t
    rw [Pens.map_single] at this
    rw [Deg.pinCost, Deg.pinCost, this, c.len_apply hx]
    ring
  reg_iff := c.reg_iff hx
  cap t := by
    simpa only [Coh.cap, Deg.cap_eq_P, Pens.map_empty] using
      c.hard Pens.empty_nonneg (by simp) hx t
  cap_neutral h t := by
    simpa only [Coh.cap, Deg.cap_eq_P, Pens.map_empty] using
      (c.formula Pens.empty_nonneg (by simp)).hard_neutral h hx t

end

public lemma cylinder : W.PCylinder S A B f where
  formula_fin := c.formula
  facts := c.facts

end PSlopeAction
end OAI.NumberTheory.BSD.RADCOM.Coh
