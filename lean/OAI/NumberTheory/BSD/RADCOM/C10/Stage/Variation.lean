module

public import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Pressure
public import OAI.NumberTheory.BSD.RADCOM.C10.PP.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10

open Filter Topology MeasureTheory
open scoped RealInnerProductSpace

variable {s : Kit} {Ω : Samples} {D C : Type} {a : D → C}

namespace Stage

variable (S : Stage s Ω a)

/-- Regular first variation at Z: probe degrees are a Hermitian
quadratic form and give rank derivatives in positive directions. -/
structure Slope (Z : HMat D) (U : S.Tpl) (Q : HMat D) : Prop where
  quad (x) : S.h Z x U = Q.quad x
  deriv {Y : HMat D} (hY : 0 ≤ Y) :
    HasDerivWithinAt (fun t : ℝ => S.ρ (Z + t • Y) U)
      ⟪Q, Y⟫ (Set.Ici 0) 0

/-- Two-step approximation hypothesis of the secant lift.

`U` is the reference term and `j` is a permitted distance from `U`.
`k i` is the target *cost* (minus degree) on the `i`th basis vector.

The lower penalty `t` securing the lower bound is fixed given slack `η`.
Then for each accuracy `δ`, choose `V` within `j` of `U`.
After any higher penalty `r` is specified,
find a further approximation `V'` within `δ` of `V` witnessing
agreement in the two tests.
-/
def Ready (U : S.Tpl) (j : ℝ) (k : D → ℝ) : Prop :=
  ∀ η > (0 : ℝ), ∃ t > (0 : ℝ), ∀ δ > (0 : ℝ),
    ∃ (T : Stage s Ω a) (e : S.Ext T) (V : T.Tpl), T.dist 0 V (e.lift U) ≤ j ∧
      ∀ r > t, ∃ (T' : Stage s Ω a) (e' : T.Ext T') (V' : T'.Tpl),
        T'.dist 0 V' (e'.lift V) ≤ δ ∧
        (∀ i, k i - η ≤ T'.F 0 (QMat.unitCol i) V' t t) ∧
        (∀ i, T'.F 0 (QMat.unitCol i) V' r r ≤ k i + η)

end Stage

namespace Kit

/-- Term and template degrees are genuine (finite penalty limit). -/
class CostLimit (s : Kit) : Prop where
  tendsto_F_term {I : Type} [Fintype I] {P : Pins I} {Y : s.N.Ob}
      (U : Term s P Y) {X : HMat I} (hX : P.Legal X) (z : QCol I) :
    Tendsto (fun t => U.F X z t t) atTop (𝓝 (-U.h X z))
  tendsto_F {Ω : Samples} {D C : Type} {a : D → C}
      (S : Stage s Ω a) {Z : HMat D} (hZ : Z ∈ S.dom) (x : QCol D) (U : S.Tpl) :
    Tendsto (fun t => S.F Z x U t t) atTop (𝓝 (-S.h Z x U))
  integrable_h {Ω : Samples} {D C : Type} {a : D → C}
      (S : Stage s Ω a) {Z : HMat D} (hZ : Z ∈ S.dom) (z : QCol S.I) (U : S.Tpl) :
    Integrable (fun ω => U.h (S.cov Z ω) z) Ω.μ

class FirstVar (s : Kit) : Prop extends CostLimit s where
  slope_upper {Ω : Samples} {D C : Type} [Fintype D] {a : D → C}
      (S : Stage s Ω a) {Z : HMat D} (hZ : Z ∈ S.dom) (U : S.Tpl)
      {ι : Type} [Fintype ι] (x : ι → QCol D)
      {r : ℝ} (hr : ∑ i, S.h Z (x i) U < r) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      S.ρ (Z + t • ∑ i, (x i).cov) U - S.ρ Z U ≤ t * r
  slope_ker {Ω : Samples} {D C : Type} [Fintype D] {a : D → C}
      (S : Stage s Ω a) {Z : HMat D} (hZ : Z ∈ S.dom) (U : S.Tpl)
      (hU : ∀ᶠ Z' in 𝓝 Z, S.ρ Z' U = S.ρ Z U)
      {P R : Pins S.I} (t : PinSplit P R S.P) (α : R.J ↪ ℕ)
      {f : s.N.Arr} (hf : f.src = s.plate R (pinTint α)) :
    ∃ Q, S.Slope Z (U.ker t α f) Q

/-- Lift to a template with the right secant. -/
class WingLift (s : Kit) : Prop where
  exists_wing {Ω : Samples} {D C : Type} [Fintype D] {a : D → C}
      (S : Stage s Ω a) (U : S.Tpl) {j : ℝ} {k : D → ℝ}
      (hj : 0 ≤ j) (hk : ∀ i, 0 ≤ k i)
      (h : S.Ready U j k) {ε : ℝ} (hε : 0 < ε) :
    ∃ (T : Stage s Ω a) (e : S.Ext T) (V : T.Tpl),
      T.dist 0 V (e.lift U) ≤ j + ε ∧
      ∃ t ∈ Set.Ioo 0 ε,
        -t * ((∑ i, k i) + ε) ≤ T.ρ (t • 1) V - T.ρ 0 V

end Kit

namespace Stage
export Kit.CostLimit (tendsto_F integrable_h)
export Kit.FirstVar (slope_upper slope_ker)
export Kit.WingLift (exists_wing)
end Stage

namespace Term
export Kit.CostLimit (tendsto_F_term)
end Term

end OAI.NumberTheory.BSD.RADCOM.C10
