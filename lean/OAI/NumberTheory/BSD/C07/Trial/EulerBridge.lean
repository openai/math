module
public import OAI.NumberTheory.BSD.C07.Trial.Rig
public import OAI.NumberTheory.BSD.C07.Trial.Ctx
public import OAI.NumberTheory.BSD.C07.Melt.Coin
public import OAI.NumberTheory.BSD.C07.Pair.Length
public import OAI.NumberTheory.BSD.C12.Test.Defs
public import OAI.NumberTheory.BSD.C06.LexCut.Width
public import OAI.NumberTheory.BSD.Cat.Qlen
import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07.Trial

open ShaFiniteness Stage MeasureTheory
open HeckeWeil.AR RankCircuits.EC
open scoped HeckeWeil.AR.DualLen
open scoped Quaternion RealInnerProductSpace

def Dial.frac (d : Dial) (g : Option ℝ) (a c : ℝ) : ℝ × ℝ → ℝ :=
  g.elim (fun _ => 1) (diagFrac a c d.ell)

class EulerBridge : Prop where
  single {E : Geo} {C : Stage} {s : Scope}
    {F : LexMod (widthChart E s) C} (X : F.Cut)
    (r : Rig) (d : Dial) (g : Option ℝ)
    (μ : Measure (ℝ × ℝ))
    (hint : ∀ {f : ℝ × ℝ → ℝ}, Continuous f → Integrable f μ)
    (hdiag : ∀ (a c x y : ℚ), d.aq ≤ a → d.cq ≤ c → 0 < x → 0 < y →
      let W := r.diag a c + r.tip x y
      F.Good W ∧ X.Good W ∧
      len (OrderDual.toDual (X.eval W)) =
        ((a : ℝ) / d.a * c * ((x : ℝ) + y)) * ∫ z, d.frac g a c z ∂μ) :
    ∑ σ, (F.volEuler - X.sub.volEuler) (r.diag d.a d.c + r.step d σ) =
      2 * (64 * d.c) * ∫ z, d.pulse g z ∂μ

  /-- The signed one-trial calculation for an Euler difference. -/
  cal {E : Geo} {C : Stage} [C.Tensor] [C.TensorFlat] [C.TensorVol]
    {P : Probes E C} {k : C.KLin Kalg}
    {s : Scope} {F : LexMod (widthChart E s) C} {X : F.Cut}
    (r : Rig) (d : Dial)
    (hs : s = r.base)
    (hP : P.Good k) (hF : F.Regular k) (hX : X.sub.Regular k)
    (q : Fin 4) :
    ∑ σ, sign σ * (P.read F (r.test q) - P.read X.sub (r.test q))
        (r.diag d.a d.c + r.step d σ) =
      4 * (δ : ℝ)^2 * d.r * d.s * ⟪qb q, (P.H F 0 - P.H X.sub 0).entry r.y r.z⟫

  pair {E : Geo} {C : Stage} [C.Tensor] [C.TensorFlat] [C.TensorVol]
    {P : Probes E C} {k : C.KLin Kalg}
    {s : Scope} {F : LexMod (widthChart E s) C} {X : F.Cut}
    (r r' : Rig) (d d' : Dial) (e e' : ℝ) (K : ℝ) (B : Box)
    (hs : s = r.base ∪ r'.base) (hd : Disjoint r.scope r'.scope)
    (hP : P.Good k) (hF : F.Regular k) (hX : X.sub.Regular k)
    (hdiag : ∀ (a c a' c' : ℚ), d.aq ≤ a → d.cq ≤ c → d'.aq ≤ a' → d'.cq ≤ c' →
      let W := r.diag a c + r'.diag a' c'
      F.Good W ∧ X.Good W ∧
      len (OrderDual.toDual (X.eval W)) =
        (K * a * a' * c * c') * ∫ z, diagFrac a c d.ell e z * diagFrac a' c' d'.ell e' z ∂B.vol)
    (hmix : ∀ t : ℤˣ,
      (EP.u (((t : ℤ) : ℂ) • r.y.row + r'.y.row) * EP.u (((t : ℤ) : ℂ) • r.z.row + r'.z.row))
        • (F.volEuler - X.sub.volEuler) = 0) :
    PairEq d e d' e' (K * d.a * d'.a * d.c * d'.c * 64 * 64) B
      (fun s s' =>
        (P.xp k F - P.xp k X.sub) {r.test s.1, r'.test s'.1}
          (r.diag d.a d.c + r'.diag d'.a d'.c + r.step d s.2 + r'.step d' s'.2))

/-- For the integrability premise. As in `Dial.pulse_integrable`. -/
lemma integrable_of_box {B : Box} {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ z ∂μ, z ∈ B.Ioc) {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    Integrable f μ := by
  have hμ' : ∀ᵐ z ∂μ, z ∈ (Set.Icc B.band.lo B.band.hi ×ˢ Set.Icc 0 B.h) :=
    hμ.mono fun _ hz => ⟨Set.Ioc_subset_Icc_self hz.1, Set.Ioc_subset_Icc_self hz.2⟩
  rw [← Measure.restrict_eq_self_of_ae_mem hμ']
  exact hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

end OAI.NumberTheory.BSD.C07.Trial
