module

public import OAI.Analysis.AsymptoticField.VectorRepresentatives
public import OAI.Analysis.AsymptoticField.SmoothRepresentative.Euclid
import OAI.Analysis.Calculus.JetBounds.Taylor
import OAI.Analysis.AsymptoticField.NI

/-!
# Descent with Euclidean vector representatives

A convenience for transferring Jacobians etc. on open sets
when using `VRep` (so external vectors are in coordinates).

We also prove a version for curl using just finite-order bounds.
-/

open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

public section

namespace AsymptoticField

open Set
open scoped FastCol FastVector

variable [Scale]

variable {d e : ℕ}

/-- Smooth representatives with vectors on the real side and
coordinates on the Col side. Just notation for `SMRepOn` with
the Euclidean models, so all the same operations apply. -/
abbrev SMVOn (g : RepresentativeSequence (V d → V e))
    (f : AsymptoticVector d → AsymptoticVector e) (S : Set (AsymptoticVector d)) : Prop :=
  SMRepOn (X := CEu d) (Y := CEu e) g f S

namespace SMVOn

section
variable {g : RepresentativeSequence (V d → V e)}
  {f : AsymptoticVector d → AsymptoticVector e} {S : Set (AsymptoticVector d)}
  {x₀ : RepresentativeSequence (V d)} {x : AsymptoticVector d}

theorem rep (h : SMVOn g f S) (hx : x ∈ S) (hr : VRep x₀ x) :
    VRep (fun i => g i (x₀ i)) (f x) :=
  h.repOn hx hr

/-- Regularity in coordinates (contrast `h.regOn`, which uses the
Euclidean models also for `RegularOn`). -/
theorem regMax (h : SMVOn g f S) : RegularOn f S :=
  (CEu.toVc_smooth.comp_univ (h.comp (CEu.ofVc_smooth.mono (subset_univ S))
    (fun _ hx => hx))).regOn

theorem partialDeriv (h : SMVOn g f S) (hS : IsOpen S) (j : Fin d) :
    SMVOn (fun i => partialDeriv j (g i)) (dirDerivWithin univ (asymptoticUnitVec j) f) S :=
  SMRepOn.partialDeriv h hS j

open scoped Matrix.Norms.Elementwise

theorem jacobian_open (h : SMVOn g f S) (hS : IsOpen S) :
    SMRepOn (fun i x => matEquiv.symm (fderiv ℝ (g i) x))
      (fun x : CEu d => jacobianWithin univ f x) S :=
  (h.jacobian (hS.uniqueDiffOn : UniqueDiffOn 𝓡 S)).congr fun _ hx => by
    simp only [jacobianWithin, dirDerivWithin, fderivWithin_univ,
      fderivWithin_of_mem_nhds (hS.mem_nhds hx)]

theorem fderiv (h : SMVOn g f S) (hS : IsOpen S) (hx : x ∈ S) (hr : VRep x₀ x) :
    MRep (fun i => fderiv ℝ (g i) (x₀ i)) (jacobianWithin univ f x) :=
  (h.jacobian_open hS).repOn hx hr

end

theorem curl {g : RepresentativeSequence (R3 → R3)} {f : AsymptoticVector3 → AsymptoticVector3} {S}
    (h : SMVOn g f S) (hS : IsOpen S) :
    SMVOn (fun i => curl (g i)) (ccurl univ f) S :=
  SMRepOn.curl h hS

end SMVOn

/-! ## Finite-order curl descent

Sometimes we need a jet bound only through order 2;
tameness, as defined for all orders, wouldn't apply.
-/

open scoped Topology

section
variable {X : Type} {E : ℕ → Type} [Model X E]
variable [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
variable [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelNorm X E]
variable {Y : Type} {F : ℕ → Type} [Model Y F]
variable [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelNorm Y F]
variable [∀ i, CompleteSpace (F i)]

/-- Transfer differentiability through a uniform second-order representative jet.
Finite-order counterpart of `SMRepOn.hasFDerivWithinAt`; use the global
bound to pass a Taylor remainder directly. -/
theorem RepOn.fderiv_of_jetNorm {g : ∀ i, E i → F i} {f : X → Y} {A : RepresentativeSequence ℝ}
    (h : RepOn g f univ)
    (hA : PolyGrowth A) (hg : Ev i, JetBoundOn 2 1 1 (g i) univ (A i))
    {x z} (hx : Represents x z) :
    ∃ L, Represents (fun i => fderiv ℝ (g i) (x i)) L ∧ HasFDerivAt f (actCLM X Y L) z := by
  obtain ⟨b, hb⟩ := (poly_iff_represents (X := 𝓡)).mp hA
  have p : PolyGrowth (fun i => fderiv ℝ (g i) (x i)) := by
    refine hA.mono ?_
    filter_upwards [hg] with i j
    simpa only [div_one, Real.norm_eq_abs] using
      ((j (x i) trivial).fderiv_le one_pos (by decide)).trans (le_abs_self _)
  obtain ⟨L, hL⟩ := (poly_iff_represents (X := DCol (fun i => E i →L[ℝ] F i))).mp p
  refine ⟨L, hL, ?_⟩
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have small : ∀ᶠ w in 𝓝 z, ‖b‖ * ‖w - z‖ ≤ c :=
    (continuous_const.mul (continuous_id'.sub continuous_const).norm).continuousAt.eventually
      (ge_mem_nhds (by simpa))
  filter_upwards [small] with w hw
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hw (norm_nonneg _))
  obtain ⟨y, hy⟩ := exists_represents w
  have d := hy.sub hx
  suffices cmag (f w - f z - actCLM X Y L (w - z)) ≤ b * cmag (w - z) ^ 2 by
    simpa only [norm_mul, norm_pow, norm_cmag, sq, mul_assoc] using norm_mono_cmag this
  have m := ((h trivial hy).sub (h trivial hx)).sub (hL.actCLM Y d)
  refine m.cmag.le (hb.mul (d.cmag.pow 2)) ?_
  filter_upwards [hg] with i j
  have ht := (j.subset (subset_univ _)).taylor_le (x := x i) (y := y i - x i) one_pos
  rw [taylorApprox_one, add_sub_cancel, div_one, ← sub_sub] at ht
  exact ht

end

theorem vrep_curl_of_partialDeriv {g : RepresentativeSequence (R3 → R3)}
    {f : AsymptoticVector3 → AsymptoticVector3} {x : RepresentativeSequence R3} {z}
    (h : ∀ j, VRep (fun i => partialDeriv j (g i) (x i))
      (dirDerivWithin univ (asymptoticUnitVec j) f z)) :
    VRep (fun i => curl (g i) (x i)) (ccurl univ f z) := by
  have sub j k := ((h j).comp k).sub ((h k).comp j)
  intro i
  fin_cases i
  · exact sub 1 2
  · exact sub 2 0
  · exact sub 0 1

/-- Curl descent at a point from a finite-order representative. -/
theorem vrep_curl_of_jetNorm {g : RepresentativeSequence (R3 → R3)}
    {f : AsymptoticVector3 → AsymptoticVector3} {A : RepresentativeSequence ℝ}
    (h : ∀ ⦃x z⦄, VRep x z → VRep (fun i => g i (x i)) (f z))
    (hA : PolyGrowth A) (hg : Ev i, JetBoundOn 2 1 1 (g i) univ (A i))
    {x z} (hx : VRep x z) :
    DifferentiableAt 𝓡 f z ∧ VRep (fun i => curl (g i) (x i)) (ccurl univ f z) := by
  let f' : CEu 3 → CEu 3 := f
  have hf : RepOn g f' univ := fun _ _ _ hv => h hv
  obtain ⟨L, hL, df⟩ := hf.fderiv_of_jetNorm hA hg (show Represents x (CEu.ofVc z) from hx)
  refine ⟨df.differentiableAt, ?_⟩
  have step j : VRep (fun i => partialDeriv j (g i) (x i))
      (dirDerivWithin univ (CEu.ofVc (asymptoticUnitVec j)) f' (CEu.ofVc z)).toVc := by
    rw [dirDerivWithin, fderivWithin_univ, df.fderiv]
    exact hL.actCLM (CEu 3) (SMRepOn.represents_unitVec j)
  exact vrep_curl_of_partialDeriv step

end AsymptoticField

end

end OAI.Analysis
