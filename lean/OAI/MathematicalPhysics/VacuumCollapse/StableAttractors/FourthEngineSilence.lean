module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.JetEst.FourthEngineStarJet
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.WTest.EngineElliptic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEnginePeelAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.WTest.EngineWaveAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDComplex
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Componentwise oscillatory tests

Tools shared by Blind (no sensor response) and Hits
(no second long launch). Connect the scalar tests to
jet inputs and multilinear operations on them:

* through derivatives, hence through slots like second derivatives
  of the metric;
* slow linear maps preserve Mic (quantitative pairing bounds)
  and Span;
* slow bilinear interaction is quiet at φ if one input is
  spanned by ψ waves and the other is tame and quiet at summed phases;
* the nominal coefficients are indeed slow at clear spots.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open scoped Accelerate FastAdditive

public section
noncomputable section

section
namespace Fourth.WTest
open Ep (K)
open Filter Topology

variable [Epoch] {x : ℋ (X 4)} {P : (ℋ (X 4 → ℝ)) → Prop}
variable {ι κ : Type} [Fintype ι] [Fintype κ]

section
variable {r s : ℋ (X 4 → ℝ)}

private lemma germ_null (e : ∀ y : ℋ (X 4), (spot x).has y → Ev (r =ᶠ[𝓝 y] s)) :
    (spot x).Null (fun y => Complex.ofReal (s y) - Complex.ofReal (r y)) :=
  View.Null.zero.germ fun y hy => (e y hy).mono fun e => e.mono fun z ez => by
    simp only [ez, sub_self]

lemma Span.ofReal_germ (h : Span x P (fun y => r y))
    (e : ∀ y : ℋ (X 4), (spot x).has y → Ev (r =ᶠ[𝓝 y] s)) :
    Span x P (fun y => s y) :=
  h.congr (germ_null e)

end

variable {u : ℋ (X 4 → ι → ℝ)}
variable {φ : ℋ (X 4 → ℝ)}

private lemma Smooth.germ_pd (h : Smooth x u) (i : ι) (j : Fin 4)
    (y : ℋ (X 4)) (hy : (spot x).has y) :
    Ev (StableAttractors.pd j (fun z => u z i) =ᶠ[𝓝 y] fun z => StableAttractors.pd j u z i) := by
  evt [h y hy 1 le_top] with c
  exact (c.eventually (by decide)).mono fun _ d =>
    pd_clm j (ContinuousLinearMap.proj i) (CAt.diff1 d)

private lemma Span.eval_pd (hs : Smooth x u) {i : ι} (h : Span x P (fun y => u y i)) (j : Fin 4) :
    Span x P (fun y => StableAttractors.pd j u y i) :=
  (h.ofReal_pd j).ofReal_germ (hs.germ_pd i j)

private lemma Quiet.eval_pd (hs : Smooth x u) {i : ι} (h : Quiet x φ (fun y => u y i))
    (j : Fin 4) : Quiet x φ (fun y => StableAttractors.pd j u y i) :=
  (h.ofReal_pd j).congr (germ_null (hs.germ_pd i j))

lemma Mic.eval_pd {b m : ℝ} (hp : Freq x φ m) (hs : Smooth x u) {i : ι}
    (h : Mic x φ b (fun y => u y i)) (j : Fin 4) :
    Mic x φ (b + m) (fun y => StableAttractors.pd j u y i) := by
  have k := h.pd hp j
  simp_rw [pd_ofReal] at k
  simpa only [add_sub_cancel] using k.add
    (Quiet.of_null (germ_null (hs.germ_pd i j))).mic

open ER

lemma Span.input {u : ℋ TenF} {s : ℋ Frozen}
    (hs : Smooth x u) (h : ∀ i, Span x P (fun y => u y i))
    (hd : (spot x).Null s.data) :
    ∀ i, Span x P (fun y => s.input u y i)
  | .g i => h i
  | .p j i => (h i).eval_pd hs j
  | .q j k i => ((h i).eval_pd hs k).eval_pd (hs.pd k) j
  | .data i => .ofReal_null (hd.eval i)

lemma Quiet.input {v : ℋ TenF} {s : ℋ Frozen}
    (hs : Smooth x v) (h : ∀ i, Quiet x φ (fun y => v y i))
    (hd : ∀ i, Quiet x φ (fun y => s.data y i)) :
    ∀ i, Quiet x φ (fun y => s.input v y i)
  | .g i => h i
  | .p j i => (h i).eval_pd hs j
  | .q j k i => ((h i).eval_pd hs k).eval_pd (hs.pd k) j
  | .data i => hd i

omit [Epoch] [Fintype κ] in
private lemma eval_expansion [DecidableEq ι] (L : (ι → ℝ) →L[ℝ] κ → ℝ) (u : ι → ℝ) (i : κ) :
    L u i = ∑ j, L (axis _ j) i * u j := by
  conv_lhs => rw [← Axes.expansion u]
  rw [map_sum, Finset.sum_apply]
  simp_rw [map_smul]
  exact Finset.sum_congr rfl fun j _ => mul_comm (u j) _

lemma Span.eval_map (h : ∀ i, Span x P (fun y => u y i))
    {L : ℋ (X 4 → (ι → ℝ) →L[ℝ] κ → ℝ)} (k : Amp x L) (i : κ) :
    Span x P (fun y => L y (u y) i) := by
  classical
  conv => enter [3, _, y]; rw [eval_expansion, Complex.ofReal_sum]
  refine Span.sum fun j _ => ?_
  conv => enter [3, _, y]; rw [mul_comm]
  exact (h j).ofReal_mul ((k.cap.map (ContinuousLinearMap.apply ℝ _ (axis _ j))).eval i)

lemma Mic.eval_map {b : ℝ} (h : ∀ i, Mic x φ b (fun y => u y i))
    {L : ℋ (X 4 → (ι → ℝ) →L[ℝ] κ → ℝ)} (k : (spot x).Band 0 rate 0 L) (i : κ) :
    Mic x φ b (fun y => L y (u y) i) := by
  classical
  conv => enter [4, _, y]; rw [eval_expansion, Complex.ofReal_sum]
  refine Mic.sum _ fun j _ => ?_
  have q := (k.map (ContinuousLinearMap.apply ℝ _ (axis _ j))).eval i
  simpa only [Complex.ofReal_mul, add_zero] using! (h j).mul q.complex

variable {ρ : Type} [Fintype ρ]

lemma bilinear_quiet {v : ℋ (X 4 → κ → ℝ)}
    (h : ∀ i, Span x P (fun y => u y i)) (hv : Tame x v)
    (hp : ∀ ψ : ℋ (X 4 → ℝ), P ψ → ∀ i, Quiet x (φ + ψ) (fun y => v y i))
    {L : ℋ (X 4 → (ι → ℝ) →L[ℝ] (κ → ℝ) →L[ℝ] ρ → ℝ)}
    (hk : Amp x L) (i : ρ) : Quiet x φ (fun y => L y (u y) (v y) i) := by
  classical
  obtain ⟨m, hv⟩ := hv
  conv => enter [3, _, y]; rw [eval_expansion, Complex.ofReal_sum]
  refine Quiet.sum fun j _ => ?_
  -- On the j-th axis of the second input, still amplitude coefficients:
  let post := ContinuousLinearMap.compL ℝ (ι → ℝ) _ _
    (ContinuousLinearMap.apply ℝ (ρ → ℝ) (axis (κ → ℝ) j))
  have k := hk.cap.map post
  have s := Span.eval_map h k i
  simp_rw [Complex.ofReal_mul]
  exact s.quiet_product ⟨_, (hv.eval j).complex⟩ fun ψ hψ => hp ψ hψ j

end Fourth.WTest
end

namespace Ep.Spot
open scoped Price
open Fourth.WTest ER Filter Topology

open JetEst
open ER.Inp hiding p q r

variable [Epoch] [Lab] {x : ℋ (X 4)} [Ladder]

omit [Lab] in
lemma soft_le : Region.interior.soft ≤ Fourth.WTest.slow := by
  unfold Fourth.WTest.slow Region.soft Region.mesh Region.base
  dsimp; price only

lemma spot_band {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (h : ClearIn x) {f : Inp ℝ → F} (hf : VReg f) :
    (spot x).Band 0 Fourth.WTest.slow 0 (fun y => f (jetStar y)) :=
  (Lab.clearBand hf (fun _ => h.of_spot)).widen soft_le

end Ep.Spot

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
