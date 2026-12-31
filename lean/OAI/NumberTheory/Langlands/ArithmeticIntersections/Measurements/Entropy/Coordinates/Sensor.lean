module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Print
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.ProfileAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Coordinates.Orientation
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.ProfileTools

/-!
# Apartment independence for an axial sensor

Consider physical tests against a continuous axial request,
nonpositive at zero (under `ProfileAPI`). This covers the nonnegative
multiples of tents used with the construction for Measurements K.

To check a requested positive depth, take any strictly smaller positive depth:
choose a whole axial band (open; endpoints nonzero) on which this smaller
depth is exceeded by the request. Given the symbol is held, meeting this constant
threshold on the band can be expressed as a condition on a projection, and
this projection does not depend on the apartment.
-/

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Coordinates

open Reading Filter
open scoped RealInnerProductSpace Topology

variable [ProfileAPI] {p : ℕ} [Fact p.Prime] {N L X : Type} [Finite X]
  {holds : Book N → Set L → Prop}

lemma accepts_axial {S : Spectrum p holds} {t : ℝ} {x : L → X}
    {y : X → unitBall (Cp p)} {a b : Apt N}
    {v : Plane} (hv : v.re = 0) {f : ℝ → ℝ} (hf : Continuous f) (h₀ : f 0 ≤ 0)
    (h : S.Accepts a t x (physical y) (fun q => f ⟪v, q⟫)) :
    S.Accepts b t x (physical y) (fun q => f ⟪v, q⟫) := by
  refine ⟨h.1, fun q _ => ?_⟩
  refine DigitRing.ofReal_le_by_lt fun d _ hd => ?_
  obtain ⟨r, s, hq, hsub⟩ :=
    exists_band v q (hf.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hd))
  refine (S.physical_cell h.1 b y _ d).mp ?_ q hq
  rw [axial_band S t b a hv, S.physical_cell h.1]
  intro z hz
  have lt : d < f ⟪v, z⟫ := hsub z hz
  apply (ENNReal.ofReal_le_ofReal lt.le).trans
  rcases eq_or_ne z 0 with rfl | hne
  · simp [ENNReal.ofReal_of_nonpos h₀]
  · exact h.2 z hne

variable [VerticalSystem] [Nontrivial N] (c : LocalScene p N) (a b : Apt N)
    (t : ℝ) (y : X → unitBall (Cp p))

theorem test_axial {v : Plane} (hv : v.re = 0) {f : ℝ → ℝ}
    (hf : Continuous f) (h₀ : f 0 ≤ 0) :
    c.test a t (physical y) (fun q => f ⟪v, q⟫) = c.test b t (physical y) (fun q => f ⟪v, q⟫) := by
  rw [LocalScene.test_def, LocalScene.test_def]
  refine iInf_congr fun s => ?_
  let ok (e : Apt N) :=
    ∀ _ : Nonempty X, (c.spectrum s).Accepts e t id (physical y) (fun q => f ⟪v, q⟫)
  have eq : ok a = ok b :=
    propext ⟨fun h i => accepts_axial hv hf h₀ (h i), fun h i => accepts_axial hv hf h₀ (h i)⟩
  change (⨅ (_ : ok a), s) = (⨅ (_ : ok b), s)
  rw [eq]

theorem test_tent (B : Desk.Band) (o : Pole) (u : ℝ) :
    c.test a t (physical y) (fun q => u⁺ * B.tent o q) =
    c.test b t (physical y) (fun q => u⁺ * B.tent o q) := by
  let f (w : ℝ) := u⁺ * min (w - B.a) (B.b - w)
  have hf : Continuous f := by unfold f; fun_prop
  have h₀ : f 0 ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (posPart_nonneg _)
      ((min_le_left _ _).trans (sub_nonpos.mpr B.ha.le))
  simpa only [f, Pole.inner_axis, Desk.Band.tent] using test_axial c a b t y o.axis_re hf h₀

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Coordinates
