module

public import OAI.Analysis.IncompressibleFlow.Vorticity.Chamber.Viscous
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Base
import OAI.Analysis.IncompressibleFlow.Vorticity.Algebra
import OAI.Analysis.NormEstimates.Triangle
import OAI.Analysis.VectorCalculus.LieDerivative
import OAI.Analysis.PotentialTheory.BiotSavart.Newton

/-!
# Taking real parts

Preservation of `RealVF` and transferring estimates.

Conversion at chamber interfaces, including for ledgers where it
is a *correction* and not the vorticity itself which has a time
derivative. We only use reality of vorticity on the interval. For
example, the correction is not required to be real.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.RightDerivative
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.NormEstimates OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LocalizedVorticity

open Set Chamber
open scoped FastNormed FastVector ContDiff

section
variable {f g : VF}

namespace RealVF

theorem zero : RealVF 0 :=
  fun _ => map_zero _

theorem add (hf : RealVF f) (hg : RealVF g) : RealVF (f + g) := by
  intro x
  rw [Pi.add_apply, map_add, hf, hg, add_zero]

theorem sum {ι : Type*} {s : Finset ι} {f : ι → VF} (h : ∀ i ∈ s, RealVF (f i)) :
    RealVF (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

theorem smul (hf : RealVF f) {c : ℂ} (hc : c.im = 0) : RealVF (c • f) := by
  intro x
  have e : (c.re : ℂ) = c := by apply Complex.ext <;> simp [hc]
  rw [Pi.smul_apply, ← e, Complex.coe_smul, map_smul, hf, smul_zero]

theorem periodize (hf : RealVF f) (L) : RealVF (periodize L f) := by
  intro x
  unfold Analysis.Fourier.RectangularTorus.periodize
  by_cases h : Summable (fun k => f (x + perShift L k))
  · rw [(imVec ℂ).map_tsum h]; simp only [hf _, tsum_zero]
  rw [tsum_eq_zero_of_not_summable h, map_zero]

end RealVF

end

def reVF (f : VF) : R3 → R3 := fun x => reVec ℂ (f x)

variable {L : ℝ} {f : VF} {w : ℝ → VF} {I : Set ℝ}

theorem RealVF.reVF (hf : RealVF f) : complexify (LocalizedVorticity.reVF f) = f :=
  funext fun x => ofRealVec_reVec (hf x)

theorem real_complexify (g : R3 → R3) : RealVF (complexify g) :=
  fun _ => imVec_ofRealVec _

section

variable {z : R3 → R3}

theorem sol_complexify (hz : ContDiff ℝ ∞ z) (hd : coordDivergence z = 0) :
    Sol (complexify z) where
  smooth := (ofRealVec ℂ).contDiff.comp hz
  div := by
    funext x
    simp [complexify, Function.comp_def, coordDivergence_ofRealVec, hd]

theorem well_complexify (hz : SpatiallyPeriodic ∞ L z) (hd : coordDivergence z = 0) :
    WellField L (complexify z) where
  toSol := sol_complexify hz.smooth hd
  per := fun i x => congrArg (ofRealVec ℂ) (hz.per i x)

theorem complexify_le {x y} (h : ‖z x‖ ≤ y) : ‖complexify z x‖ ≤ y := by
  simpa [complexify]

theorem jet_complexify {k σ r A} (h : JetBoundOn k σ r z univ A) :
    JetBoundOn k σ r (complexify z) univ A :=
  fun _ hx => (h _ hx).map_of_le_one (ofRealVec ℂ) norm_ofRealVec_le_one

end

theorem reVF_complexify (g : R3 → R3) : reVF (complexify g) = g :=
  funext fun _ => reVec_ofRealVec _

theorem reVF_divg (hf : ContDiff ℝ ∞ f)
    (hd : coordDivergence f = 0) : coordDivergence (reVF f) = 0 := by
  funext x
  have hx := congrArg Complex.re (congrFun hd x)
  rw [coordDivergence, Complex.re_sum] at hx
  unfold reVF
  simp only [coordDivergence, partialDeriv_clm _ _ (hf.differentiable (by decide) x)]
  exact hx

theorem reVF_reg (hL : 0 < L) (hw : CxPer ∞ L w I) :
    CxPer ∞ L (reVF ∘ w) I :=
  hw.lin0 hL (.map (reVec ℂ))

theorem reVF_rreg (hL : 0 < L) (hw : CxRPer ∞ L w I) :
    CxRPer ∞ L (reVF ∘ w) I :=
  hw.lin0 hL (.map (reVec ℂ))

theorem jet_reVF {k σ r A} (h : JetBoundOn k σ r f univ A) :
    JetBoundOn k σ r (reVF f) univ A :=
  fun _ hx => (h _ hx).map_of_le_one (reVec ℂ) (opNorm_le_one_iff.mpr norm_reVec_le)

theorem reVF_le (f : VF) (x) : ‖reVF f x‖ ≤ ‖f x‖ := norm_reVec_le _

theorem RealVF.bs_from_reVF (hf : RealVF f) (L) :
    complexify (biotSavart L (LocalizedVorticity.reVF f)) =
      biotSavart L f := by
  refine Eq.trans (b := biotSavart L
    (complexify (LocalizedVorticity.reVF f))) ?_ (by rw [hf.reVF])
  funext x
  exact (biotSavart_ofRealVec _ _ _ _).symm

theorem RealVF.bs (h : RealVF f) (L) : RealVF (biotSavart L f) := by
  rw [← h.bs_from_reVF]
  exact real_complexify _

theorem induced_reVF {D : ℝ → VF} {H : ℝ → R3 → R3}
    (hr : ∀ t ∈ I, RealVF (w t)) (hd : EqOn D (complexify ∘ H) I) (L) :
    EqOn (induced L D w) (complexify ∘ induced L H (reVF ∘ w)) I := by
  intro t ht
  funext x
  rw [induced, hd ht, ← (hr t ht).bs_from_reVF]
  simp [induced, complexify]

theorem hasDt_reVF {a b : ℝ} {K : ℝ → VF} {D : ℝ → VF}
    {H : ℝ → R3 → R3} {ν : ℝ → ℝ} {μ : ℝ → ℂ}
    (hr : ∀ t ∈ Ico a b, RealVF (w t))
    (hd : EqOn D (complexify ∘ H) (Ico a b))
    (hn : EqOn μ (Complex.ofReal ∘ ν) (Ico a b))
    (h : HasDtR K (fun t x =>
        μ t • coordLaplacian (w t) x - lieTwo (D t) (w t) x) (Icc a b)) :
    HasDtR (reVF ∘ K) (fun t x =>
      ν t • coordLaplacian (reVF (w t)) x - lieTwo (H t) (reVF (w t)) x)
      (Icc a b) := by
  apply (h.map (reVec ℂ)).congr_Ico (eqOn_refl ..)
  intro t ht
  have ed : D t = complexify (H t) := hd ht
  funext x
  have eμ : μ t = (ν t : ℂ) := hn ht
  dsimp only
  rw [map_sub, eμ, Complex.coe_smul, map_smul, ed, ← (hr t ht).reVF, reVF_complexify]
  simp only [complexify, Function.comp_def, coordLaplacian,
    funext (partialDeriv_ofRealVec ℂ _ _), lieTwo_ofRealVec,
    map_sum, reVec_ofRealVec]

theorem vorts_reVF {a b : ℝ} {D : ℝ → VF} {H : ℝ → R3 → R3} {ν : ℝ → ℝ}
    (hr : ∀ t ∈ Icc a b, RealVF (w t))
    (hd : EqOn D (complexify ∘ H) (Icc a b))
    (h : VorticityEquation (Complex.ofReal ∘ ν) D 0 w (Icc a b)) :
    VorticityEquation ν H 0 (reVF ∘ w) (Icc a b) := by
  simp only [VorticityEquation, TransportEquation, Pi.zero_apply, add_zero] at h ⊢
  exact hasDt_reVF (fun t ht => hr t (Ico_subset_Icc_self ht))
    (hd.mono Ico_subset_Icc_self) (eqOn_refl ..) h

end VorticityPreparation.LocalizedVorticity

end

end OAI.MathematicalPhysics.NavierStokes
