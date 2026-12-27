module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalGalois
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.EnergyUpper
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.FourierTransform
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Inflate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BV


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open MeasureTheory Common P1
open scoped Matrix Matrix.Norms.Frobenius

variable {K L : Type}
  [Field K] [NumberField K] [IsGalois ℚ K]
  [Field L] [NumberField L] [IsGalois ℚ L]



theorem spectralEnergy_inflate (φ : Gal(L/ℚ) →* Gal(K/ℚ)) (hφ : Function.Surjective φ)
    (i : K →ₐ[ℚ] L) (h : ∀ σ x, i (φ σ x) = σ (i x)) (f : Gal(K/ℚ) → ℝ → ℝ) :
    spectralEnergy K f = spectralEnergy L (f ∘ φ) := by
  unfold spectralEnergy
  congr 1
  let t (y : ℝ) g := laplace (fun x => f g x) (center y - 1/2)
  apply Fintype.sum_of_injective (Irr.inflate φ hφ) (Irr.inflate_injective _ _)
  · intro r hr
    refine Eq.trans (tsum_congr ?_) tsum_zero
    intro y
    change _ * ‖r.fourier (t y ∘ φ)‖ ^ 2 = 0
    simp [Irr.fourier_new _ _ (t y) hr]
  · intro r
    apply tsum_congr
    intro y
    rw [mult_inflate _ _ i h, matrix_norm_sq, matrix_norm_sq]
    exact congrArg (fun x : ℂ => (mult r y : ℝ) * x.re)
      (Irr.pairing_inflate _ hφ r (t y) (t y)).symm

/-! ## Lift embeddings to a level -/

namespace Level

variable (j : K →ₐ[ℚ] Qbar)


theorem exists_over :
    ∃ (F : Level) (i : K →ₐ[ℚ] F) (φ : F.G →* Gal(K/ℚ)),
      Function.Surjective φ ∧ (∀ g x, i (φ g x) = g (i x)) ∧
      (∀ g, φ (F.res g) = GalAbs.quotient j g) := by
  obtain ⟨x,hx⟩ := Field.exists_primitive_element ℚ K
  obtain ⟨F,hf⟩ := exists_mem (j x)
  have hs : ⊤ ≤ F.toIntermediateField.comap j := by
    rw [← hx, IntermediateField.adjoin_simple_le_iff]
    exact hf
  let i : K →ₐ[ℚ] F :=
    j.codRestrict F.toIntermediateField.toSubalgebra fun _ => hs trivial
  let : Algebra K F := i.toAlgebra
  let φ : F.G →* Gal(K/ℚ) := AlgEquiv.restrictNormalHom K
  have h (g : F.G) (x : K) : i (φ g x) = g (i x) := AlgEquiv.restrictNormal_commutes g K x
  refine ⟨F, i, φ, AlgEquiv.restrictNormalHom_surjective _, h, fun g => ?_⟩
  ext x
  apply (show Function.Injective j from j.injective)
  rw [GalAbs.quotient_apply]
  change (i (φ (F.res g) x) : Qbar) = _
  rw [h, coe_res]
  rfl

theorem exists_factors_quotient :
    ∃ F : Level, Function.FactorsThrough (GalAbs.quotient j) F.res := by
  obtain ⟨F,_,φ,-,-,hφ⟩ := exists_over j
  exact ⟨F, fun _ _ h => by rw [← hφ, ← hφ, h]⟩

end Level

namespace Profile

/-- Balanced seam is the given signal. -/
def Modulates (p : Profile) (j : K →ₐ[ℚ] Qbar) (f : Gal(K/ℚ) → ℝ → ℝ) : Prop :=
  ∀ z, p.bal z = f (GalAbs.quotient j z.g) z.t

variable {p : Profile} {j : K →ₐ[ℚ] Qbar} {f : Gal(K/ℚ) → ℝ → ℝ}

lemma Modulates.atLevel {F : Level} (h : p.Modulates j f)
    (hF : Function.FactorsThrough (GalAbs.quotient j) F.res) : p.AtLevel F := by
  intro z w e
  have e₁ : z.t = w.t := by simpa using congrArg TimeType.t e
  have e₂ : F.res z.g = F.res w.g := congrArg TimeType.g e
  have : p.bal z = p.bal w := by rw [h, h, e₁, hF e₂]
  simpa only [bal,e₁, mul_right_inj' (Real.exp_pos _).ne'] using this

theorem Modulates.energy (h : p.Modulates j f) :
    p.energy = spectralEnergy K f := by
  obtain ⟨F,i,φ,hφ,he,hr⟩ := Level.exists_over j
  have hF : p.AtLevel F := h.atLevel fun _ _ e => by rw [← hr, ← hr, e]
  have hs : p.signalDown F = f ∘ φ := by
    ext g t
    obtain ⟨g,rfl⟩ := F.surjective_res g
    rw [hF.signalDown_res, h, Function.comp_apply, hr]
  rw [hF.energy_eq_spectral, hs, ← spectralEnergy_inflate φ hφ i he f]

lemma Modulates.eq (h : p.Modulates j f) (g : GQ) :
    f (GalAbs.quotient j g) = (fun t => p.bal ⟨t,g⟩) := funext fun t => (h ⟨t,g⟩).symm

lemma Modulates.integrable (h : p.Modulates j f) (g) : Integrable (f g) := by
  obtain ⟨g,rfl⟩ := GalAbs.quotient_surjective j g
  rw [h.eq]; exact integrable_bal_slice ..

lemma Modulates.bvSignal (h : p.Modulates j f) (hp : p.BV) : BVSignal f := by
  refine ⟨h.integrable, fun g => ?_⟩
  obtain ⟨g,rfl⟩ := GalAbs.quotient_surjective j g
  rw [h.eq]; exact hp g

end Profile


/-! ## Formula in thickness units -/

namespace Seam

/-- Weil spectral coefficient, with inverse and averaging built into
`Irr.fourier`. Thus the squared norm here is exactly the ordinary
(not normalized) squared Hilbert-Schmidt norm. -/
def energyTerm (p : Gal(K/ℚ) → ℝ → ℝ) (r : Irr Gal(K/ℚ)) (y : ℝ) : ℝ :=
  mult r y * ‖r.fourier (fun g => ∫ t : ℝ, Complex.exp (center y * t) * p g t)‖ ^ 2

/-- Energy formula with convergence. Applies in particular at each
level `F` of a seam; also if it descends to a smaller field.
For `mult` as all positive orders of the completed Artin function,
see `P1.zeros_irr`. -/
theorem energy_formula (s : Seam) (j : K →ₐ[ℚ] Qbar) (p : Gal(K/ℚ) → ℝ → ℝ)
    (hp : ∀ z, s z = p (GalAbs.quotient j z.g) z.t) :
    s.energy = (∑ r, ∑' y, energyTerm p r y) / 2 ∧
    (∀ r, Summable (energyTerm p r)) ∧
    (∀ g y, Integrable (fun t : ℝ => Complex.exp (center y * t) * p g t)) := by
  let f g t := Real.exp (t/2) * p g t
  have h : s.Modulates j f := by
    intro z; simp [Profile.bal, hp, f]
  have w (g y) : (fun t : ℝ => Complex.exp (center y * t) * p g t) =
      fun t : ℝ => Complex.exp ((center y - 1/2) * t) * f g t := by
    funext t
    dsimp [f]
    push_cast
    rw [← mul_assoc, ← Complex.exp_add]
    ring_nf
  have e (r : Irr Gal(K/ℚ)) : energyTerm p r = fun y =>
      mult r y * ‖P1.fourier r f (center y)‖ ^ 2 := by
    funext y; simp only [energyTerm,w]; rfl
  refine ⟨?_, ?_, fun g y => ?_⟩
  · simp_rw [h.energy, e]; rfl
  · intro r; rw [e]; exact (h.bvSignal s.bv).fourier_summable r
  · rw [w]
    exact integrable_laplace_of_re_zero (h.integrable g).ofReal (by simp)

lemma quotient_eq_res (F : Level) (g : GQ) :
    GalAbs.quotient F.toIntermediateField.val g = F.res g := by
  apply AlgEquiv.ext; intro x
  apply Subtype.ext; exact (GalAbs.quotient_apply F.toIntermediateField.val g x).trans
    (Level.coe_res g x).symm

lemma hp_level {s : Seam} {F : Level} (hs : s.AtLevel F) (z) :
    s z = s.down F ⟨z.t, GalAbs.quotient F.toIntermediateField.val z.g⟩ := by
  rw [quotient_eq_res]
  exact (hs.down_resTime z).symm

end Seam
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
